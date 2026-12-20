module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Legal
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Const
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Hull
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cap
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic

/-! Domain API for legal widths. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Cones
open Filter Topology

variable {Λ : Type*} {p : Pairing Λ} {B : Box} {s Y Z : Finset ℕ}
variable {A : HMat ℕ}

lemma Rect.pdOpen_legal (r : Rect Λ) (s) : Pen.PDOpen s r.Legal :=
  Pen.PDOpen.forall_finset fun _ _ => .lt_diag _ _

lemma Pairing.Valid.union (hp : p.Valid Y Z) : p.Valid (Y ∪ Z) (Y ∪ Z) where
  left := hp.left.trans Finset.subset_union_left
  right _ hi := Finset.subset_union_right (hp.right _ hi)
  inj := hp.inj

private lemma scale_level {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {P : Price} {I : Band} (hP : P.Valid I) (h : ∀ t ∈ I.cc, P.level t < cap a c t) :
    ∀ᶠ r : ℝ in 𝓝 1, ∀ t ∈ I.cc, P.level t < cap (r * a) (r * c) t := by
  have cp := cap_pos ha hc
  have cf : Continuous fun t => P.level t / cap a c t :=
    hP.level.div (continuous_cap ha hc) fun t => (cp t).ne'
  obtain ⟨u, hu, hm⟩ := (show IsCompact I.cc from isCompact_Icc).exists_isMaxOn
    (Set.nonempty_Icc.mpr I.lo_lt_hi.le) cf.continuousOn

  have hlu : P.level u / cap a c u < 1 := (div_lt_one (cp _)).mpr (h _ hu)
  filter_upwards [lt_mem_nhds hlu] with r hr t ht
  rw [cap_mul, ← div_lt_iff₀ (cp _)]
  exact (hm ht).trans_lt hr

namespace Test

variable {q : Test}

lemma Valid.pdOpen_legal (hq : q.Valid B p.s) (hp : p.Valid s s) :
    Pen.PDOpen s (q.Legal B p) where
  upper ha h _ hl i hi t ht := (h i hi t ht).trans_le <| cap_mono
    (ha.pos (hp.left (hq.sub hi))) (ha.pos (hp.right _ (hq.sub hi)))
    (HMat.diagonal_mono hl _) (HMat.diagonal_mono hl _) le_rfl
  scale ha h := by
    unfold Legal
    rw [eventually_all_finset]
    intro i hi
    simp_rw [HMat.diagonal_smul]
    exact scale_level (ha.pos (hp.left (hq.sub hi))) (ha.pos (hp.right _ (hq.sub hi))) hq.price
      (h i hi)

lemma Legal.level (h : q.Legal B p A) {i} (hi : i ∈ q.s) {t} (ht : t ∈ B.cc) :
    q.price.level t < cap (A.diagonal i) (A.diagonal (p.j i)) t :=
  h i hi t ht

lemma Legal.level_left (h : q.Legal B p A) {i} (hi : i ∈ q.s) :
    q.price.level B.lo < harm (B.nuLo * A.diagonal i) (A.diagonal (p.j i)) :=
  h i hi _ (Set.left_mem_Icc.mpr B.lo_lt_hi.le)

end Test

lemma Atom.Valid.pdOpen_legal {v : Atom} (hv : v.Valid B p.s) (hp : p.Valid s s) :
    Pen.PDOpen s (v.Legal B p) := by
  cases v with
  | cone q => exact Test.Valid.pdOpen_legal (q := q) hv hp
  | box _ => exact .const _

namespace Event

variable {e f : Event}

lemma Valid.pdOpen_legal (he : e.Valid B p.s) (hp : p.Valid s s) :
    Pen.PDOpen s (e.Legal B p) :=
  Pen.PDOpen.forall_mem e.finite_vars <| fun _ h => (he _ h).pdOpen_legal hp

lemma Valid.domain (he : e.Valid B p.s) (hp : p.Valid Y Z) :
    Pen.Domain (Y ∪ Z) (e.tail (Y ∪ Z) B p) :=
  (he.pdOpen_legal hp.union).domain

lemma Valid.legal (he : e.Valid B p.s) (hp : p.Valid Y Z)
    (ha : A ∈ e.tail (Y ∪ Z) B p) : e.Legal B p A :=
  (he.pdOpen_legal hp.union).holds ha

lemma Legal.mem_tail (h : e.Legal B p A) (ha : A.DP s) : A ∈ e.tail s B p :=
  ha.mem_dpHull h

lemma tail_mono (h : e.vars ⊆ f.vars) : f.tail s B p ⊆ e.tail s B p :=
  Pen.dpHull_mono fun _ _ hf v hv => hf v (h hv)

lemma tail_subset_var {v : Atom} (h : v ∈ e.vars) :
    e.tail s B p ⊆ tail (.var v) s B p :=
  tail_mono (by simpa)

@[simp] lemma legal_var {v : Atom} : Legal (.var v) B p A ↔ v.Legal B p A := by
  simp [Legal]

@[simp] lemma legal_box {C : Box} : (box C).Legal B p A :=
  legal_var.mpr trivial

@[simp] lemma legal_cone {q : Test} : (cone q).Legal B p A ↔ q.Legal B p A :=
  legal_var

@[simp] lemma legal_coneConst {u : Finset ℕ} {t l : ℝ} :
    (coneConst u t l).Legal B p A ↔ (Test.const u t l).Legal B p A :=
  legal_cone

@[simp] lemma legal_sup :
    Legal (.sup e f) B p A ↔ e.Legal B p A ∧ f.Legal B p A := by
  simp [Legal, or_imp, forall_and]

@[simp] lemma legal_inf :
    Legal (.inf e f) B p A ↔ e.Legal B p A ∧ f.Legal B p A := by
  simp [Legal, or_imp, forall_and]

@[simp] lemma legal_top : Legal .top B p A := by simp [Legal]
@[simp] lemma legal_bot : Legal .bot B p A := by simp [Legal]

lemma legal_const {u : Finset ℕ} {t l : ℝ} (h1 : ∀ i ∈ u, 0 < A.diagonal i)
    (h2 : ∀ i ∈ u, 0 < A.diagonal (p.j i))
    (h : ∀ i ∈ u, t < cap (A.diagonal i) (A.diagonal (p.j i)) B.lo) :
    (coneConst u t l).Legal B p A :=
  legal_cone.mpr fun i hi _ hx =>
    (h i hi).trans_le (cap_mono (h1 i hi) (h2 i hi) le_rfl le_rfl hx.1)

lemma tail_sup_left : tail (.sup e f) s B p ⊆ e.tail s B p :=
  tail_mono Set.subset_union_left

lemma tail_sup_right : tail (.sup e f) s B p ⊆ f.tail s B p :=
  tail_mono Set.subset_union_right

lemma tail_inf_left : tail (.inf e f) s B p ⊆ e.tail s B p :=
  tail_mono Set.subset_union_left

lemma tail_inf_right : tail (.inf e f) s B p ⊆ f.tail s B p :=
  tail_mono Set.subset_union_right

end Event

lemma Rect.Legal.mem_tail {r : Rect Λ} (h : r.Legal A) (ha : A.DP s) : A ∈ r.tail s :=
  ha.mem_dpHull h

lemma Rect.legal_of_mem_tail {r : Rect Λ} (ha : A ∈ r.tail s) : r.Legal A :=
  (r.pdOpen_legal s).holds ha

lemma Rect.domain_tail (r : Rect Λ) (s : Finset ℕ) : Pen.Domain s (r.tail s) :=
  (r.pdOpen_legal s).domain

end OAI.NumberTheory.BSD.RADCOM.Cones
