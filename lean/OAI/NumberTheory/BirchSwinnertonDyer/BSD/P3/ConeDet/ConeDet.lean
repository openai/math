module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ConeDet.Grid
import OAI.NumberTheory.BirchSwinnertonDyer.Augment
import Mathlib.Tactic.LinearCombination

/-!
# Cone determinant identity: costs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ConeDet

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex SharedCat Filter BSDSpec.Volumes

variable {I : Type} [AddCommGroup I] [One I]
variable {R : Type*} [Category* R] [Abelian R] {P : ObjectProperty R}
variable {C D E : CochainComplex R I} {f : C ⟶ D}

section
variable {ε : I → ℝ}

/-- Alternating sum. -/
def alt (ε f : I → ℝ) : ℝ := ∑' i, ε i * f i

omit [AddCommGroup I] [One I] in
lemma hasSum_alt {a : I → ℝ} (ha : ∀ᶠ i in cofinite, a i = 0) :
    HasSum (fun i => ε i * a i) (alt ε a) := by
  apply Summable.hasSum
  apply summable_of_hasFiniteSupport
  change ∀ᶠ i in cofinite, ε i * a i = 0
  exact ha.mono fun i hi => by rw [hi, mul_zero]

lemma telescope (he : Signs ε) (m : I → ℝ) {a b : I → ℝ}
    (hm : ∀ᶠ i in cofinite, m i = 0)
    (hb : ∀ᶠ i in cofinite, b i = 0)
    (h : ∀ i, a i - b i = m i + m (i+1)) :
    alt ε a = alt ε b := by
  have hw := hasSum_alt (ε := ε) hm
  have t := ((hasSum_alt (ε := ε) hb).add hw).sub
    ((Equiv.addRight (1 : I)).hasSum_iff.mpr hw)
  rw [add_sub_cancel_right] at t
  refine (t.congr_fun (g := fun i => ε i * a i) fun i => ?_).tsum_eq
  change _ = ε i * b i + ε i * m i - ε (i+1) * m (i+1)
  rw [(he.2 i).2]
  linear_combination ε i * h i

omit [AddCommGroup I] [One I] in
lemma distribute {V : Type*} (a : V → I → ℝ) (b : I → ℝ)
    (ha : ∀ᶠ i in cofinite, ∀ v, a v i = 0)
    (h : ∀ i, HasSum (fun v => a v i) (b i)) :
    HasSum (fun v => alt ε (a v)) (alt ε b) := by
  unfold alt
  classical
  change Set.Finite {i | ¬ ∀ v, a v i = 0} at ha
  have hz i (hi : i ∉ ha.toFinset) : ∀ v, a v i = 0 :=
    by_contra fun hn => hi (ha.mem_toFinset.mpr hn)
  rw [tsum_eq_sum (s := ha.toFinset)]
  · refine (hasSum_sum (s := ha.toFinset) fun i _ =>
        (h i).mul_left (ε i)).congr_fun fun v => ?_
    exact tsum_eq_sum fun i hi => by rw [hz i hi, mul_zero]
  · intro i hi
    rw [← (h i).tsum_eq]
    simp [hz i hi]

end

/-! Costs normalized on zero objects. -/

def Normal (L : SharedCat.Det P) : Prop :=
  ∀ X, IsZero X → L.zero X = 0

namespace Normal

variable {L : SharedCat.Det P} (n : Normal L) {X Y Z : R}
include n

lemma iso {a : X ⟶ Y} (g : P.GoodIso a) (hx : IsZero X) : L.iso a = 0 := by
  have := g.isIso
  rw [L.toPreDet.iso_of_isZero g hx, n X hx, n Y (.of_epi a hx), sub_zero]

variable {a : X ⟶ Y} {b : Y ⟶ Z} (s : P.SES a b)
include s

lemma right (hz : IsZero Z) : L.ses a b = L.iso a := by
  rw [L.toPreDet.ses_of_isZero_right s hz, n Z hz, sub_zero]

lemma left (hx : IsZero X) : L.ses a b = -L.iso b := by
  rw [L.toPreDet.ses_of_isZero_left s hx, n X hx, sub_zero]

lemma middle (hy : IsZero Y) : L.ses a b = 0 := by
  have := s.mono
  have hx : IsZero X := .of_mono a hy
  rw [n.left s hx, n.iso (s.goodIso_g hx) hy, neg_zero]

end Normal

namespace Locus
variable (x : Locus P C) (L : SharedCat.Det P) (i : I)

/-- Cost of the two sequences (Head+Core). -/
def head := L.ses (x.z i) (x.p i)
def core := L.ses (x.j i) (x.q i)
def cost := x.head L i + x.core L i

variable {L i}

lemma zero_core (n : Normal L) (hc : IsZero (C.X i)) : x.core L i = 0 :=
  n.middle (x.inner i) (x.zero_Z i hc)

lemma zero_cost (n : Normal L) (hc : IsZero (C.X i)) : x.cost L i = 0 := by
  rw [cost, x.zero_core n hc, add_zero]
  exact n.middle (x.outer i) hc

lemma single_cost (n : Normal L) (hs : Steps I) (a : Single C i) (j) :
    x.cost L j = L.iso (x.z j) - L.iso (x.q j) := by
  rw [cost, head, core, n.right (x.outer j) (x.zero_boundary hs a _),
    n.left (x.inner j) (x.zero_boundary hs a _)]
  rfl

end Locus

namespace Frame

variable (w : Frame P f E) (L : SharedCat.Det P) (m m' : I → ℝ) (i : I)

def fee :=
  (m' i + w.y.cost L i) - (m i + w.x.cost L i) + L.iso (w.h i)

def base :=
  m' i + m (i+1) - L.ses (w.u i) (w.v i)

variable {L m m' i}
variable (n : Normal L)
variable [hh : ∀ j, IsIso (w.h j)]

include n

lemma zero_fee (hc : IsZero (C.X i)) (hd : IsZero (D.X i))
    (hm : m i = 0) (hm' : m' i = 0) :
    w.fee L m m' i = 0 := by
  rw [fee, hm', hm, w.y.zero_cost n hd, w.x.zero_cost n hc,
    n.iso (w.good_h i) (w.x.zero_H i hc)]
  norm_num

lemma finite_fee (hc : Bounded C) (hd : Bounded D)
    (hm : ∀ᶠ i in cofinite, m i = 0) (hm' : ∀ᶠ i in cofinite, m' i = 0) :
    ∀ᶠ i in cofinite, w.fee L m m' i = 0 := by
  filter_upwards [hc, hd, hm, hm'] with i using w.zero_fee n

omit hh in
lemma finite_torsion (he : Bounded E)
    (hm : ∀ᶠ i in cofinite, m i = 0) (hm' : ∀ᶠ i in cofinite, m' i = 0) :
    ∀ᶠ i in cofinite, w.base L m m' i + w.z.cost L i = 0 := by
  have h : ∀ᶠ i in cofinite, m (i+1) = 0 :=
    (Equiv.addRight 1).injective.tendsto_cofinite.eventually hm
  filter_upwards [he, h, hm'] with i hi h₁ h₂
  rw [w.z.zero_cost n hi, base, h₂, h₁, n.middle (w.side i) hi]
  norm_num

lemma single_fee (hs : Steps I) (a : Single C i) (b : Single D i)
    (m m' : I → ℝ) :
    w.fee L m m' i = L.iso (f.f i) + m' i - m i := by
  have hf : P.GoodIso (f.f i) :=
    ⟨(w.x.outer _).mid, (w.y.outer _).mid,
      (w.iso_h_iff hs a b i).mp (hh i)⟩
  have hg : P.GoodIso (w.g i) :=
    ⟨(w.x.outer _).left, (w.y.outer _).left,
      (w.iso_g_iff hs a b i).mpr hf.isIso⟩
  have h₁ := congrArg L.iso (w.gz i)
  rw [L.iso_comp hg (w.y.good_z hs b i), L.iso_comp (w.x.good_z hs a i) hf] at h₁
  have h₂ := congrArg L.iso (w.gq i)
  rw [L.iso_comp hg (w.y.good_q hs b i),
    L.iso_comp (w.x.good_q hs a i) (w.good_h i)] at h₂
  rw [fee, w.y.single_cost n hs b i, w.x.single_cost n hs a i]
  linear_combination h₁ - h₂

omit n

variable (L) (i)

def gap (m : I → ℝ) (i : I) :=
  w.y.core L i - w.x.cost L i + L.iso (w.h i) +
    L.ses (w.c i) (w.k i) - w.z.core L i - m i

lemma left_neg_cost :
    L.ses (w.c i) (-w.k i) = L.ses (w.c i) (w.k i) := by
  have s := w.left_col i
  have eq := L.ses_post s (good_neg s.right)
  simpa [L.toPreDet.iso_neg_id s.right] using eq

variable {L} [P.IsClosedUnderBinaryProducts]

include n

lemma out_cost :
    L.ses (w.z.z i) (w.out i) = w.z.head L i - w.z.core L (i+1) := by
  have s := w.z.inner (i+1)
  have hz := w.acyclic (i+1)
  rw [out, L.ses_post (w.z.outer i) (s.goodIso_f hz), Locus.core, n.right s hz]
  rfl

lemma balance (m m' : I → ℝ) :
    w.fee L m m' i - (w.base L m m' i + w.z.cost L i) =
      w.gap L m i + w.gap L m (i+1) := by
  have grid := L.grid (w.y.outer i) (w.mid_row i)
    ((w.x.inner _).post (w.good_h _))
    (w.left_col i) (w.mid_col i) (w.y.inner (i+1))
    (w.c_e i) (w.inl_r i) (w.k_j i) (w.r_q i)
  rw [L.ses_post (w.x.inner _) (w.good_h _)] at grid
  have flag₁ := L.assoc (w.mid_col i) (w.tail i) (w.side i) (w.x.outer (i+1))
    (w.inl_A i) (w.A_v i) rfl
  have flag₂ := L.assoc (w.mid_row i) (w.tail i) (w.acyclic_row i) (w.left_col_neg _)
    (w.e_A i) (w.A_out i) (w.out_k i)
  rw [w.out_cost i n, Locus.head, Locus.core, w.left_neg_cost] at flag₂
  unfold fee base gap Locus.cost Locus.head Locus.core
  linear_combination -grid - flag₁ + flag₂

theorem formula {ε : I → ℝ} (he : Signs ε) (hc : Bounded C) (hd : Bounded D)
    (hm : ∀ᶠ i in cofinite, m i = 0) (hm' : ∀ᶠ i in cofinite, m' i = 0) :
    alt ε (w.fee L m m') =
      alt ε (fun i => w.base L m m' i + w.z.cost L i) := by
  have hb := w.toCof.bounded hc hd
  refine telescope he (w.gap L m) ?_ (w.finite_torsion n hb hm hm')
    (fun i => w.balance i n m m')
  filter_upwards [hc, hd, hb, hm] with j h₁ h₂ h₃ h₄
  rw [gap, w.y.zero_core n h₂, w.x.zero_cost n h₁, w.z.zero_core n h₃,
    n.iso (w.good_h j) (w.x.zero_H j h₁),
    n.middle (w.left_col j) (w.z.zero_Z j h₃), h₄]
  norm_num

end Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ConeDet
