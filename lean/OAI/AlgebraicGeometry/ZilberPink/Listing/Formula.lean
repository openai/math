module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.Code
public import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ
public import OAI.AlgebraicGeometry.ZilberPink.Codes

/-!
# Coverage by equations

Coded sets in affine space admit polynomial formulas over qbar;
we can enumerate such formulas, and evaluate them effectively
(as semialgebraic descriptions).

We also translate the `FormulaCode` format.

Cf. the related (different normal form, allows arbitrary sets of
equations here and there) `exists_condition_iff` in
`OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Constructible`. Here it's easiest
to use the Zilber–Pink `AG` API directly (induction style adapted from
`OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Constructible`).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

open MvPolynomial

abbrev Form (ι : Type) := List (List (MvPolynomial ι qbar × Bool))

variable {ι : Type}

def variety (l : Form ι) : Set (ι → ℂ) :=
  {x | ∃ c ∈ l, ∀ t ∈ c, aeval x t.1 = 0 ↔ t.2 = true}

private lemma variety_or (a b : Form ι) :
    variety (a ++ b) = variety a ∪ variety b := by
  ext; simp only [variety, mem_ofPred, List.mem_append, or_and_right, exists_or, mem_union]

private lemma variety_and (a b : Form ι) :
    variety (a.flatMap fun c => b.map (c ++ ·)) = variety a ∩ variety b := by
  ext
  simp [variety, or_imp, forall_and]
  grind

variable [Finite ι]

lemma Coded.exists_form {s : Set (ι → ℂ)} (h : Coded s) : ∃ l, variety l = s := by
  rw [← h.defined.preimage_qsch]
  suffices ∀ t : Set (qmodel (ι → ℂ)).X, Topology.IsConstructible t →
      ∃ a b, variety a = qsupp ⁻¹' t ∧ variety b = qsupp ⁻¹' tᶜ by
    obtain ⟨a,b,ha,_⟩ := this _ (h.zk.qsch_constr h.defined)
    exact ⟨_,ha⟩
  intro t ht
  induction ht using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact t ht _ =>
    have c : ZC (qsupp ⁻¹' tᶜ) := zc_preimage_qsupp.mpr ht.isClosed_compl
    obtain ⟨p,hp⟩ := c.equations_q (defined_preimage_qsupp _) Imm.id QMorph.id
    refine ⟨p.toList.map (fun f => [(f, false)]), [p.toList.map (fun f => (f, true))], ?_, ?_⟩
    · rw [← compl_compl t, preimage_compl, hp]; ext; simp [variety]
    · rw [hp]; ext; simp [variety]
  | union t u _ _ ih jh =>
    obtain ⟨a,b,ha,hb⟩ := ih
    obtain ⟨c,d,hc,hd⟩ := jh
    rw [compl_union, preimage_union, preimage_inter, ← ha, ← hc, ← hb, ← hd]
    exact ⟨_, _, variety_or a c, variety_and b d⟩
  | compl t _ ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    rw [compl_compl]
    exact ⟨_,_,hb,ha⟩

lemma coded_variety (l : Form ι) : Coded (variety l) := by
  have : variety l = ⋃ c : {c // c ∈ l}, ⋂ t : {t // t ∈ c.1},
      {x | aeval x t.1.1 = 0 ↔ t.1.2 = true} := by
    ext; simp [variety, Subtype.exists, Subtype.forall]
  rw [this]
  have : Finite {c // c ∈ l} := List.finite_toSet l
  refine coded_iUnion fun c => ?_
  have : Finite {t // t ∈ c.1} := List.finite_toSet _
  refine coded_iInter fun t => ?_
  have h := coded_equal (QMorph.aeval QMorph.id.apply t.1.1)
    (qmorph_const (show QPt (0 : ℂ) by intro; simp))
  by_cases e : t.1.2 = true
  · simp only [e, iff_true]; exact h
  · simp only [e, Bool.false_eq_true, iff_false]; exact h.compl

section
variable [ERep ι] [Easy ι]

@[scoped effect]
lemma eff_variety : Eff (variety (ι := ι)) := by
  eff_intro l
  eff_apply eff_affine _ (coded_variety l)
  simp only [variety, mem_ofPred]
  esa_eff

lemma Coded.eff_affine {s : Set (ι → ℂ)} (h : Coded s) : Eff s := by
  obtain ⟨l,rfl⟩ := h.exists_form
  have : Eff l := Can.of_enumerate (by eff) _
  eff

end

lemma Coded.can {s : Set (ι → ℂ)} [ERep ι] [Easy ι] (h : Coded s) :
    Can (esa (fun v => v ∈ s)) := eff_mem.input h.eff_affine

lemma coded_iff {X : Type} [Var X] [QForm X] [Code X] {s : Set X} : Coded s ↔ Eff s :=
  ⟨fun h => eff_set_iff.mpr ⟨h, h.stamp.can⟩, fun h => (eff_set_iff.mp h).1⟩

lemma Coded.eff {X : Type} [Var X] [QForm X] [Code X] {s : Set X} : Coded s → Eff s :=
  coded_iff.mp

/-! ## Statement format -/

def parse (n : ℕ) (p : FormulaCode) : Form (Fin n) :=
  p.map (List.map (fun t => (decodePoly decodeComplex n t.1, t.2)))

lemma affine_parse (n : ℕ) (p : FormulaCode) :
    p.affine n = variety (parse n p) := by
  ext
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨_, List.mem_map_of_mem hc, List.forall_mem_map.mpr h⟩
  · rintro ⟨_,hc',h⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hc'
    exact ⟨c,hc,List.forall_mem_map.mp h⟩

lemma parse_surj (n : ℕ) : Function.Surjective (parse n) := by
  apply Function.Surjective.list_map
  apply Function.Surjective.list_map
  rintro ⟨f,b⟩
  obtain ⟨p,hp⟩ := surjective_decodePoly _ n surjective_decodeComplex f
  exact ⟨(p,b), Prod.ext hp rfl⟩

lemma Coded.exists_affine {n : ℕ} {s : Set (Fin n → ℂ)} (h : Coded s) :
    ∃ p : FormulaCode, p.affine n = s := by
  obtain ⟨l,rfl⟩ := h.exists_form
  obtain ⟨p,rfl⟩ := parse_surj n l
  exact ⟨p,affine_parse n p⟩

@[scoped effect]
lemma eff_formula_affine (n : ℕ) : Eff (FormulaCode.affine n) := by
  eff_intro p
  rw [affine_parse]
  unfold parse
  eff

end OAI.AlgebraicGeometry.ZilberPink.Listing
