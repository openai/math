module

public import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ
public import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps

/-!
# Denominators on immersed subvarieties

A scalar-valued function is regular at a point iff given by a
polynomial fraction on the domain of its denominator,
nonvanishing there. Also in the Galois-equivariant version.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] {s : Set X} {x : X}

section
attribute [local instance high] zar

lemma Imm.zc_range_diff {f : X → Y} (i : Imm f) (hs : ZO s) :
    ZC (zcl (range f) \ f '' s) := by
  have e : ZC (zcl (range f) \ range f) :=
    isOpen_compl_iff.mp ((show IsLocallyClosed _ from i.zlc_range).isOpen_coborder)
  have eq : zcl (range f) \ f '' s =
      (zcl (range f) \ range f) ∪ zcl (f '' sᶜ) := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro y ⟨hy,h⟩
      by_cases k : y ∈ range f
      · obtain ⟨z,rfl⟩ := k
        exact Or.inr (subset_zcl ⟨z, fun hz => h ⟨z,hz,rfl⟩, rfl⟩)
      · exact Or.inl ⟨hy,k⟩
    · exact sdiff_subset_sdiff Subset.rfl (image_subset_range ..)
    · refine subset_inter (zcl_mono (image_subset_range ..)) ?_
      rintro _ hy ⟨x,hx,rfl⟩
      rw [← mem_preimage,i.preimage_zcl_image,hs.compl.zcl_eq] at hy
      exact hy hx
  exact eq.symm ▸ e.union zc_zcl

end

variable {ι : Type} [Finite ι] {f : X → ι → ℂ}

/-- On the nonvanishing set, all points in the closure are already
in the image, and even come from s. -/
def Clean (f : X → Y) (s : Set X) (r : Y → ℂ) : Prop :=
  zcl (range f) ∩ nz r ⊆ f '' s

lemma Clean.subset {a : X → Y} {r : Y → ℂ} (h : Clean a s r) (i : Imm a) :
    nz (fun x => r (a x)) ⊆ s := by
  intro x hx
  obtain ⟨x',hx',e⟩ := h ⟨subset_zcl (mem_range_self x),hx⟩
  exact i.injective e ▸ hx'

omit [Var X] in
lemma Clean.mono {a : X → Y} {r r' : Y → ℂ} {t : Set X} (h : Clean a s r)
    (hr : nz r' ⊆ nz r) (hst : s ⊆ t) : Clean a t r' :=
  (inter_subset_inter_right _ hr).trans (h.trans (image_mono hst))

lemma Imm.clean_poly (i : Imm f) (hs : ZO s) (hx : x ∈ s) :
    ∃ p : MvPolynomial ι ℂ, MvPolynomial.eval (f x) p ≠ 0 ∧
      Clean f s (fun y => MvPolynomial.eval y p) := by
  obtain ⟨p,hp,k⟩ := Imm.id.sep_poly (i.zc_range_diff hs)
    (x := f x) (fun h => h.2 ⟨_,hx,rfl⟩)
  exact ⟨p,hp,fun _ ⟨hy,hn⟩ => by by_contra h; exact hn (k _ ⟨hy,h⟩)⟩

lemma Imm.clean_poly_q [QForm X] (i : Imm f) (hf : QMorph f)
    (hs : ZO s) (d : Defined s) (hx : x ∈ s) :
    ∃ p : MvPolynomial ι qbar, MvPolynomial.aeval (f x) p ≠ 0 ∧
      Clean f s (fun y => MvPolynomial.aeval y p) := by
  obtain ⟨p,hp,k⟩ := Imm.id.sep_poly_q QMorph.id (i.zc_range_diff hs)
    (hf.defined_range.zcl.sdiff (d.image hf)) (x := f x) (fun h => h.2 ⟨_,hx,rfl⟩)
  exact ⟨p,hp,fun _ ⟨hy,hn⟩ => by by_contra h; exact hn (k _ ⟨hy,h⟩)⟩

/-- Enlarge the embedding by adjoining the inverse. -/
def adjoinInvCoord (r : (ι → ℂ) → ℂ) (y : ι → ℂ) : Option ι → ℂ
  | none => (r y)⁻¹
  | some j => y j

def adjoinInv (f : X → ι → ℂ) (r : (ι → ℂ) → ℂ)
    (x : nz (fun x => r (f x))) : Option ι → ℂ :=
  adjoinInvCoord r (f x)

variable {r : (ι → ℂ) → ℂ}

section
variable [Fact (ZLC (nz (fun x => r (f x))))]

lemma Clean.closedImm_adjoinInv (h : Clean f s r) (i : Imm f) (hr : Morph r) :
    ClosedImm (adjoinInv f r) := by
  let π (z : Option ι → ℂ) (j : ι) := z (some j)
  have mπ : Morph π := .pi (fun _ => morph_apply _)
  have mf : Morph (adjoinInv f r) := by
    apply Morph.pi
    rintro (_|j)
    · exact ((hr.comp i.morph).comp morph_val).inv (fun x => x.2)
    · exact (i.morph.comp morph_val).apply j
  apply (Imm.of_comp mπ mf (i.comp imm_val)).closedImm
  have e : range (adjoinInv f r) =
      (π ⁻¹' zcl (range f)) ∩ {z | r (π z) * z none = 1} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x,rfl⟩
      exact ⟨subset_zcl (mem_range_self x.val), mul_inv_cancel₀ x.2⟩
    · rintro z ⟨hy, eq : r (π z) * z none = 1⟩
      have nz : r (π z) ≠ 0 := left_ne_zero_of_mul (eq ▸ one_ne_zero)
      obtain ⟨x,_,ex⟩ := h ⟨hy,nz⟩
      refine ⟨⟨x, show r (f x) ≠ 0 by rwa [ex]⟩,?_⟩
      show adjoinInvCoord r (f x) = z
      rw [ex]
      ext (_|j)
      · exact (eq_inv_of_mul_eq_one_right eq).symm
      · rfl
  rw [e]
  exact (zc_zcl.preimage mπ).inter (zc_eq ((hr.comp mπ).mul (morph_apply _)) (.const _))

lemma QMorph.adjoinInv [QForm X] [Fact (Defined (nz (fun x => r (f x))))]
    (hf : QMorph f) (hr : QMorph r) : QMorph (adjoinInv f r) := by
  apply QMorph.pi
  rintro (_|j)
  · exact ((hr.comp hf).comp qmorph_val).inv (fun x => x.2)
  · exact (hf.comp qmorph_val).apply j

end

omit [Finite ι] in
private lemma clear_poly {K : Type} [Field K] [Algebra K ℂ]
    (q : MvPolynomial ι K) (p : MvPolynomial (Option ι) K) :
    ∃ (n : ℕ) (a : MvPolynomial ι K), ∀ (y : ι → ℂ), MvPolynomial.aeval y q ≠ 0 →
      MvPolynomial.aeval y q ^ (n + 1) *
        MvPolynomial.aeval (adjoinInvCoord (fun z => MvPolynomial.aeval z q) y) p =
      MvPolynomial.aeval y a := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,q * MvPolynomial.C c, by simp⟩
  | add p p' ih jh =>
    obtain ⟨n,a,ha⟩ := ih
    obtain ⟨m,b,hb⟩ := jh
    refine ⟨n+m, q^m * a + q^n * b, fun y h => ?_⟩
    simp only [map_add,map_mul,map_pow, ← ha y h, ← hb y h]
    ring
  | mul_X p j ih =>
    obtain ⟨n,a,ha⟩ := ih
    cases j with
    | some j =>
      exact ⟨n,a * MvPolynomial.X j,fun y h => by
        rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← mul_assoc, ha y h]
        rfl⟩
    | none =>
      refine ⟨n+1,a,fun y h => ?_⟩
      rw [map_mul,MvPolynomial.aeval_X,adjoinInvCoord,pow_succ, mul_assoc, mul_left_comm (MvPolynomial.aeval y q),
        mul_inv_cancel₀ h, mul_one, ha y h]

lemma Imm.extend_pow {g : X → ℂ} (i : Imm f)
    (q : MvPolynomial ι ℂ)
    (hc : Clean f s (fun y => MvPolynomial.aeval y q))
    (hg : ∀ x ∈ s, MorphAt g x) :
    ∃ (n : ℕ) (p : MvPolynomial ι ℂ), ∀ x, MvPolynomial.aeval (f x) q ≠ 0 →
      MvPolynomial.aeval (f x) q ^ (n+1) * g x = MvPolynomial.aeval (f x) p := by
  let r (y : ι → ℂ) := MvPolynomial.aeval y q
  let t := nz (fun x => r (f x))
  have mr : Morph r := Morph.aeval morph_apply _
  have : Fact (ZLC t) := ⟨(mr.comp i.morph).zo_nz.zlc⟩
  have mg : Morph (t.domRestrict g) := morph_restrict (fun x hx => hg _ (hc.subset i hx))
  obtain ⟨p,hp⟩ := mg.exists_poly (hc.closedImm_adjoinInv i mr)
  obtain ⟨n,a,ha⟩ := clear_poly q p
  refine ⟨n,a,fun x hx => ?_⟩
  have k : MvPolynomial.aeval (adjoinInvCoord r (f x)) p = g x := hp ⟨x,hx⟩
  rw [← ha _ hx, ← k]

lemma Imm.morphAt_iff {g : X → ℂ} (i : Imm f) :
    MorphAt g x ↔
    ∃ p q : MvPolynomial ι ℂ, MvPolynomial.aeval (f x) q ≠ 0 ∧
      ∀ y, MvPolynomial.aeval (f y) q ≠ 0 →
        g y = MvPolynomial.aeval (f y) p / MvPolynomial.aeval (f y) q := by
  constructor
  · intro h
    obtain ⟨q,hq,hc⟩ := i.clean_poly zo_morphAt h
    obtain ⟨n,p,hp⟩ := i.extend_pow q hc (g := g) (fun _ hy => hy)
    refine ⟨p,q^(n+1),by rw [map_pow]; exact pow_ne_zero _ hq,fun y hy => ?_⟩
    rw [eq_div_iff hy,map_pow,mul_comm]
    exact hp y (fun hz => hy (by rw [map_pow,hz,zero_pow (by simp)]))
  · rintro ⟨p,q,hq,e⟩
    have mq := Morph.aeval i.morph.apply q
    have mp := Morph.aeval i.morph.apply p
    exact ((mp.morphAt x).div (mq.morphAt x) hq).congr
      (Filter.eventually_of_mem (mq.zo_nz.mem_znhds hq) (fun y hy => (e y hy).symm))

variable [QForm X]

lemma Imm.extend_pow_q {g : X → ℂ} (i : Imm f) (hf : QMorph f)
    (q : MvPolynomial ι qbar)
    (hc : Clean f s (fun y => MvPolynomial.aeval y q))
    (hg : ∀ x ∈ s, QMorphAt g x) :
    ∃ (n : ℕ) (p : MvPolynomial ι qbar), ∀ x, MvPolynomial.aeval (f x) q ≠ 0 →
      MvPolynomial.aeval (f x) q ^ (n+1) * g x = MvPolynomial.aeval (f x) p := by
  let r (y : ι → ℂ) := MvPolynomial.aeval y q
  let t := nz (fun x => r (f x))
  have mr : QMorph r := QMorph.aeval qmorph_apply _
  have : Fact (ZLC t) := ⟨(mr.comp hf).morph.zo_nz.zlc⟩
  have : Fact (Defined t) := ⟨(mr.comp hf).defined_nz⟩
  have mg : QMorph (t.domRestrict g) := qmorph_restrict (fun x hx => hg _ (hc.subset i hx))
  obtain ⟨p,hp⟩ := mg.exists_poly (hf.adjoinInv mr) (hc.closedImm_adjoinInv i mr.morph)
  obtain ⟨n,a,ha⟩ := clear_poly q p
  refine ⟨n,a,fun x hx => ?_⟩
  have k : MvPolynomial.aeval (adjoinInvCoord r (f x)) p = g x := hp ⟨x,hx⟩
  rw [← ha _ hx, ← k]

lemma Imm.qmorphAt_iff {g : X → ℂ} (i : Imm f) (hf : QMorph f) :
    QMorphAt g x ↔
    ∃ p q : MvPolynomial ι qbar, MvPolynomial.aeval (f x) q ≠ 0 ∧
      ∀ y, MvPolynomial.aeval (f y) q ≠ 0 →
        g y = MvPolynomial.aeval (f y) p / MvPolynomial.aeval (f y) q := by
  constructor
  · intro h
    obtain ⟨q,hq,hc⟩ := i.clean_poly_q hf zo_qmorphAt defined_qmorphAt h
    obtain ⟨n,p,hp⟩ := i.extend_pow_q hf q hc (g := g) (fun _ hy => hy)
    refine ⟨p,q^(n+1),by rw [map_pow]; exact pow_ne_zero _ hq,fun y hy => ?_⟩
    rw [eq_div_iff hy,map_pow,mul_comm]
    exact hp y (fun hz => hy (by rw [map_pow,hz,zero_pow (by simp)]))
  · rintro ⟨p,q,hq,e⟩
    have mq := QMorph.aeval hf.apply q
    have mp := QMorph.aeval hf.apply p
    exact ((mp.qmorphAt x).div (mq.qmorphAt x) hq).congr
      (Filter.eventually_of_mem (mq.morph.zo_nz.mem_qnhds mq.defined_nz hq) (fun y hy => (e y hy).symm))

end OAI.AlgebraicGeometry.ZilberPink.AG
