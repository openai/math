module

public import OAI.NumberTheory.BSD.C05.Grid.Split.Spec
public import OAI.NumberTheory.BSD.C05.Grid.Vol.Width
public import OAI.NumberTheory.BSD.C04.Herm.Norm
import OAI.NumberTheory.BSD.C04.Herm.Topology
import OAI.NumberTheory.BSD.C05.Grid.Sect.Limit

/-!
# Good diagrams and visible volumes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Vol

open ShaFiniteness Filter Topology

/-- A good diagram on paired axes (no padding required). -/
structure GD (M : MarkAlg) {C : Stage} (k : C.Scalars Kalg)
    {ι : Bool → Type} [∀ b, Finite (ι b)] (p : DPairing ι) where
  d : GDiag M ι C
  m : ℝ
  good : d.Good k m p

variable {M : MarkAlg} {C : Stage} {k : C.Scalars Kalg}
variable {ι : Bool → Type} [∀ b, Finite (ι b)] {p : DPairing ι}

namespace GD

variable (X : GD M k p)

/-- Mass-normalized volume. -/
def val (U) := X.d.vol ⊥ U / X.m

/-- Relative volume normalized to [0,1]. -/
def rel (U) := X.d.rvol ⊥ U / X.m

lemma m_nn : 0 ≤ X.m := X.good.nonneg

lemma val_nn (U) : 0 ≤ X.val U := div_nonneg (X.d.vol_nonneg _ U) X.m_nn

structure Facts : Prop where
  sections : X.d.HasSections
  cont : Continuous (X.d.vol ⊥)
  mono : Monotone (X.d.vol ⊥)
  rmono {U V : DWidth ι} : U.PD → V.PD → U ≤ V → X.d.rvol ⊥ U ≤ X.d.rvol ⊥ V
  bound (U) : X.d.vol ⊥ U ≤ X.m * U.delta

end GD

/-- Local inputs needed from compatible sections and the capacity geometry. -/
class Light : Prop where
  cap {ι : Bool → Type} [∀ b, Finite (ι b)] (U : DWidth ι) :
    (⊥ : DFace ι).cap U = U.delta
  cap_one {α : Type} [Finite α] : (⊥ : Face α ℝ).cap 1 = 1
  b_pos {ι : Bool → Type} [∀ b, Finite (ι b)] {f : DFace ι} : f.Point → 0 < f.b
  point {A : Type} [Finite A] {v : A → ℚ} (hv : ∀ i, 0 < v i) :
    ∃ f : DFace (Ax A), f.Point ∧ f.cost = diag v ∧ f.b = (diag v).det
  facts {M : MarkAlg} {C : Stage} [C.Full] {k : C.Scalars Kalg}
    {ι : Bool → Type} [∀ b, Finite (ι b)] {p : DPairing ι}
    (X : GD M k p) : X.Facts

lemma det_pos {U : DWidth ι} (h : U.PD) : 0 < U.det :=
  mul_pos (h false).det_pos (h true).det_pos

namespace GD

variable [Light] (X : GD M k p) {U V : DWidth ι}

lemma val_pd (h : U.PD) : X.val U = X.rel U * U.det := by
  rw [val, rel, Rep.rvol, Light.cap, h.delta, div_right_comm,
    div_mul_cancel₀ _ (det_pos h).ne']

lemma rel_nn (h : U.PD) : 0 ≤ X.rel U :=
  nonneg_of_mul_nonneg_left ((X.val_pd h).symm ▸ X.val_nn _) (det_pos h)

variable [C.Full]

lemma sections : X.d.HasSections := (Light.facts X).sections

lemma val_mono (h : U ≤ V) : X.val U ≤ X.val V :=
  div_le_div_of_nonneg_right ((Light.facts X).mono h) X.m_nn

lemma rel_mono (hu : U.PD) (h : U ≤ V) : X.rel U ≤ X.rel V :=
  div_le_div_of_nonneg_right ((Light.facts X).rmono hu (fun i => (hu i).mono (h i)) h) X.m_nn

lemma val_nonPD (h : ¬ U.PD) : X.val U = 0 := by
  have h0 := (Light.facts X).bound U
  rw [DWidth.delta_of_not h, mul_zero] at h0
  rw [val, le_antisymm h0 (X.d.vol_nonneg _ _), zero_div]

lemma val_mul (U) : X.val U * X.m = X.d.vol ⊥ U := by
  by_cases h : X.m = 0
  · have h0 := (Light.facts X).bound U
    rw [h, zero_mul] at h0
    rw [h, mul_zero]
    exact (X.d.vol_nonneg _ _).antisymm h0
  exact div_mul_cancel₀ _ h

lemma rvol_bound (h : U.PD) : X.d.rvol ⊥ U ≤ X.m := by
  rw [Rep.rvol, Light.cap]
  exact (div_le_iff₀ (h.delta.symm ▸ det_pos h)).mpr ((Light.facts X).bound U)

lemma rel_le (h : U.PD) : X.rel U ≤ 1 := by
  rcases X.m_nn.eq_or_lt with hm|hm
  · rw [rel, ← hm, div_zero]
    exact zero_le_one
  · exact (div_le_one hm).mpr (X.rvol_bound h)

lemma rel_cont (h : U.PD) : ContinuousAt X.rel U := by
  have hc : Continuous (⊥ : DFace ι).cap := by
    rw [funext Light.cap]
    exact (Herm.continuous_delta.comp (continuous_apply false)).mul
      (Herm.continuous_delta.comp (continuous_apply true))
  exact ((Light.facts X).cont.continuousAt.div hc.continuousAt
    (by rw [Light.cap,h.delta]; exact (det_pos h).ne')).div_const _

lemma m_le (Y : GD M k p) (hd : X.d = Y.d) : X.m ≤ Y.m := by
  by_contra! h
  obtain ⟨U,hU,_,hv⟩ := X.good.grows 1 (fun _ => Herm.pd_one) false _ (sub_pos.mpr h)
  rw [sub_sub_cancel, hd] at hv
  exact hv.not_ge (Y.rvol_bound hU)

lemma m_eq {X Y : GD M k p} (hd : X.d = Y.d) : X.m = Y.m :=
  (X.m_le Y hd).antisymm (Y.m_le X hd.symm)

lemma ext {X Y : GD M k p} (hd : X.d = Y.d) : X = Y := by
  have hm := m_eq hd
  cases X; cases Y
  cases hd
  cases hm
  rfl

omit [C.Full] in
lemma val_empty [∀ b, IsEmpty (ι b)] (h : 0 < X.m) (U) : X.val U = 1 := by
  have : U = 1 := funext fun _ => Subsingleton.elim _ _
  have hp : p = 0 := Subsingleton.elim _ _
  rw [this, val, X.good.ortho ⊥ (hp ▸ DFace.ortho_zero _), Light.cap]
  simp [DWidth.delta,Herm.delta_one, h.ne']

variable {a b : Bool → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
variable {l : DPairing a}

lemma tail (m : ℝ)
    {s : DSplit a b ι} (sc : s.scale = 1) {Y : GD M k l}
    (vis : Visible X.rel s Y.rel)
    {V : DWidth a} (h : V.PD) :
    Tendsto (fun U => X.d.vol ⊥ (s.joinWidth V U) / (m * U.det))
      (ceiling b) (𝓝 (X.m / m * Y.val V)) := by
  rw [Y.val_pd h]
  apply (((vis.limit h).mul_const V.det).const_mul _).congr'
  filter_upwards [ceiling_pd] with U hU
  rw [← X.val_mul, X.val_pd (s.pd_joinWidth.mpr ⟨h,hU⟩),
    DIso.det_joinWidth, sc, one_mul, ← mul_assoc _ V.det, mul_right_comm _ U.det,
    mul_div_mul_right _ _ (det_pos hU).ne', mul_div_assoc, mul_comm _ (_*_)]

end GD

variable {a b : Bool → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
variable {l : DPairing a} {r : DPairing b} {s : DSplit a b ι}

/-- Data for freezing. -/
structure Spot (b : Bool → Type) [∀ i, Finite (b i)] where
  f : DFace b
  pt : f.Point
  w : DWidth b

def Spot.base : Spot b :=
  ⟨_, DFace.point_coord (t := 1) |>.mpr (fun _ _ => zero_lt_one), 0⟩

def Spot.join (s : DSplit a b ι) (u : Spot a) (v : Spot b) : Spot ι :=
  ⟨s.joinFace u.f v.f, s.point_joinFace.mpr ⟨u.pt,v.pt⟩, s.joinWidth u.w v.w⟩

lemma factor_pos [Light] (s : DSplit a b ι) (z : Spot b) : 0 < s.factor z.f :=
  mul_pos s.scale_pos (Light.b_pos z.pt)

omit [∀ i, Finite (ι i)] in
lemma swapped (hs : s.joinPair l r = p) : s.swap.joinPair r l = p :=
  (s.swap_joinPair ..).trans hs

namespace GD

variable [C.Full] [CanSplit] (X : GD M k p)

lemma split (hs : s.joinPair l r = p) : X.d.SplitProps k X.m s l :=
  CanSplit.good s (Q := r) (by rw [hs]; exact X.good)

def atSpot (hs : s.joinPair l r = p) (z : Spot b) : GD M k l where
  d := X.d.freeze s z.pt z.w
  m := X.m * s.factor z.f
  good := (X.split hs).good z.pt z.w

section

variable (hs : s.joinPair l r = p) (z : Spot b)

lemma at_m : (X.atSpot hs z).m = X.m * s.factor z.f := rfl

lemma frozen (U) : X.d.frozen s U = (X.atSpot hs z).d.rvol ⊥ U / s.factor z.f :=
  (X.split hs).frozen_eq U z.pt z.w

lemma at_rel (U) : (X.atSpot hs z).rel U = X.d.frozen s U / X.m := by
  rw [rel, at_m, X.frozen hs z, div_div, mul_comm]

lemma at_test (z' : Spot b) (t : DTest a) (U) :
    t.vol (X.atSpot hs z).d U / (X.atSpot hs z).m =
    t.vol (X.atSpot hs z').d U / (X.atSpot hs z').m := by
  rw [at_m, at_m, mul_comm X.m, mul_comm X.m, ← div_div, ← div_div]
  congr 1
  exact (X.split hs).test t U z.pt z.w z'.pt z'.w

variable [Light]

lemma at_pos (hx : 0 < X.m) : 0 < (X.atSpot hs z).m :=
  mul_pos hx (factor_pos s z)

lemma frozen_delta (hx : 0 < X.m) {U : DWidth a} (h : U.PD) :
    X.d.frozen s U * U.delta = X.m * (X.atSpot hs z).val U := by
  rw [h.delta, val_pd _ h, at_rel, ← mul_assoc, mul_div_cancel₀ _ hx.ne']

include hs in
private lemma frozen_near (i : Bool) {W : DWidth a} (hw : W.PD) {ε : ℝ} (he : 0 < ε) :
    ∃ V, DWidth.PD V ∧ V i = W i ∧ X.m - ε < X.d.frozen s V := by
  have hp := factor_pos s .base
  obtain ⟨V,hv,hvi,h⟩ := (X.atSpot hs .base).good.grows W hw (!i) _ (mul_pos he hp)
  refine ⟨_,hv,by cases i <;> exact hvi,?_⟩
  rwa [X.frozen hs .base, lt_div_iff₀ hp, sub_mul]

lemma visible : Visible X.rel s (X.atSpot hs z).rel where
  mono := X.rel_mono
  cont {U} h A := by
    have ht : Tendsto (fun r : ℝ => U + r • A) (𝓝[>] 0) (𝓝 (U + (0:ℝ) • A)) :=
      tendsto_const_nhds.add ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul tendsto_const_nhds)
    rw [zero_smul, add_zero] at ht
    exact ((X.atSpot hs z).rel_cont h).tendsto.comp ht
  upper h h' := by
    rw [at_rel]
    exact div_le_div_of_nonneg_right ((X.split hs).upper h h') X.m_nn
  near {U} hu i {W} hw {d} hd := by
    rw [at_rel] at hd
    rcases X.m_nn.eq_or_lt with hm|hm
    · exact ⟨_,hw,rfl,by simpa [rel, ← hm] using hd⟩
    rw [lt_div_iff₀ hm] at hd
    obtain ⟨V,hv,hvi,h⟩ := X.frozen_near (swapped hs) i hw (sub_pos.mpr hd)
    refine ⟨_,hv,hvi,(lt_div_iff₀ hm).mpr (lt_of_lt_of_le ?_ ((X.split hs).lower hu hv))⟩
    rw [lt_sub_iff_add_lt, add_comm, add_comm (X.d.frozen s U),
      ← sub_lt_iff_lt_add, ← sub_sub_eq_add_sub]
    exact h

end

end GD

/-!
## Conditioning inequalities
-/

namespace GD

structure Mix (c : ℝ) (X Y Z : GD M k p) : Prop where
  pos : 0 < X.m
  left : Y.m = c * X.m
  right : Z.m = (1-c) * X.m
  exact : ∃ (i : Y.d ⟶ᵣ X.d) (π : X.d ⟶ᵣ Z.d), i.LExact π

lemma test_mul (X : GD M k p) (t : DTest ι) (U) :
    t.vol X.d U / X.m * X.m = t.vol X.d U := by
  by_cases h : X.m = 0
  · rw [h,mul_zero]
    exact (t.vol_eq_zero (fun _ => by rw [X.good.vol, h, zero_mul])).symm
  exact div_mul_cancel₀ _ h

variable {X Y Z : GD M k p} {c : ℝ}

lemma Mix.nn (h : Mix c X Y Z) : 0 ≤ c :=
  nonneg_of_mul_nonneg_left (h.left ▸ Y.m_nn) h.pos

lemma Mix.le (h : Mix c X Y Z) : c ≤ 1 :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_left (h.right ▸ Z.m_nn) h.pos)

lemma Mix.ineq (h : Mix c X Y Z) {x y z : ℝ}
    (h' : x * X.m ≤ y * Y.m + z * Z.m) : x ≤ c*y + (1-c)*z := by
  rw [h.left, h.right, ← mul_assoc, ← mul_assoc, mul_comm y c, mul_comm z (1-c),
    ← add_mul] at h'
  exact le_of_mul_le_mul_right h' h.pos

lemma Mix.test (h : Mix c X Y Z) (t : DTest ι) (U) :
    t.vol X.d U / X.m ≤ c * (t.vol Y.d U / Y.m) + (1-c) * (t.vol Z.d U / Z.m) := by
  apply h.ineq
  rw [test_mul,test_mul,test_mul]
  obtain ⟨_,_,hi⟩ := h.exact
  exact t.vol_le hi U

variable [Light] [C.Full]

lemma Mix.val (h : Mix c X Y Z) (U) :
    X.val U ≤ c * Y.val U + (1-c) * Z.val U := by
  apply h.ineq
  rw [val_mul,val_mul,val_mul]
  obtain ⟨_,_,hi⟩ := h.exact
  exact Y.sections.vol_le_add X.sections Z.sections hi _ _

lemma Mix.rel (h : Mix c X Y Z) {U : DWidth ι} (hu : U.PD) :
    X.rel U ≤ c * Y.rel U + (1-c) * Z.rel U := by
  apply le_of_mul_le_mul_right _ (det_pos hu)
  rw [add_mul, mul_assoc, mul_assoc (1-c), ← X.val_pd hu, ← Y.val_pd hu, ← Z.val_pd hu]
  exact h.val U

variable [CanSplit]

lemma Mix.atSpot (h : Mix c X Y Z) (hs : s.joinPair l r = p) (z : Spot b) :
    Mix c (X.atSpot hs z) (Y.atSpot hs z) (Z.atSpot hs z) where
  pos := X.at_pos _ _ h.pos
  left := by rw [at_m, at_m, h.left, mul_assoc]
  right := by rw [at_m, at_m, h.right, mul_assoc]
  exact := by
    obtain ⟨i,π,h⟩ := h.exact
    let f := (s.freeze z.pt z.w).shape M
    exact ⟨i.pre f, π.pre f, fun _ => h _⟩

end GD
end OAI.NumberTheory.BSD.C05.Vol
