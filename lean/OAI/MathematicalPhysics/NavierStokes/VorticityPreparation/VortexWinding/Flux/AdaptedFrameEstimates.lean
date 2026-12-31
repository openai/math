module

public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.IteratedDistortion
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Gevrey
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.SingleBasic
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Adapted-frame estimates for winding chains

Take the endpoint of one motion, then repeat at geometrically increasing
sizes. In body coordinates every step uses the same normalized map.

The space has three strata (rank 0/1/2) and trajectories can only go upwards.
On each stratum we know, in a certain moving frame, the derivative
on both horizontal directions when succeeding itself; it scales them
separately. Shear from the vertical is uncontrolled (can be huge
depending on the model). Pinching the frames once (enlarge
horizontal frame vectors relative to vertical) removes this cost.
Thus it suffices to control the diagonal rates on transitions within
a stratum. We use `IncompressibleFlow.VolumePreserving.Motion.warp_strata`, which also takes care of
getting past the exceptional transitions that jump between strata.

On the top stratum we ask additionally for strong horizontal contraction.
We get a cone estimate with respect to points there provided their rear
rate stays below the forward rate of the test point. Here `IncompressibleFlow.VolumePreserving.Motion.cone_chain`
uses an estimate transporting covectors along the top trajectory: given control at both endpoints,
we propagate the horizontal components backwards and the vertical one
forwards (`row_chain`). See `Rates` for the input and `Rates.estimates`
for the output.
-/

open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Flux

open Set Filter
open scoped Real Topology FastVector

open Motion.Frames

/-! ## Triangular frame estimates -/

section

/-- An SL(3) matrix which preserves both horizontal axes. -/
structure Panel (A : Mat 3 3) (a b c : ℝ) : Prop where
  det : A.det = 1
  prod : a * b * c = 1
  fst : A (unitVec 0) = a • unitVec 0
  snd : A (unitVec 1) = b • unitVec 1

variable {A : Mat 3 3} {a b c : ℝ}

theorem Panel.ab_ne (h : Panel A a b c) : a * b ≠ 0 :=
  left_ne_zero_of_mul (h.prod.symm ▸ one_ne_zero : a * b * c ≠ 0)

theorem Panel.third (h : Panel A a b c) : mentry A 2 2 = c := by
  apply mul_left_cancel₀ h.ab_ne
  rw [h.prod]
  have e := h.det
  rw [det_eq, Matrix.det_fin_three] at e
  simp only [matEquiv_symm_apply] at e
  simpa [mentry, h.fst, h.snd] using e

theorem eigen_inverse (h : A.det = 1) {x : V 3} (ha : a ≠ 0) (hx : A x = a • x) :
    A.inverse x = a⁻¹ • x := by
  rw [eq_inv_smul_iff₀ ha, ← map_smul, ← hx, ← mul_apply_eq_comp,
    mat_inverse_mul (by simp [h])]
  rfl

theorem Panel.inv (h : Panel A a b c) : Panel A.inverse a⁻¹ b⁻¹ c⁻¹ :=
  ⟨by simp [h.det], by rw [← mul_inv, ← mul_inv, h.prod, inv_one],
    eigen_inverse h.det (left_ne_zero_of_mul h.ab_ne) h.fst,
    eigen_inverse h.det (right_ne_zero_of_mul h.ab_ne) h.snd⟩

/-- Last column shear is tiny. -/
def Mild (A : Mat 3 3) : Prop := ∀ i, i ≠ 2 → |mentry A i 2| ≤ 1 / 24

theorem Panel.column (h : Panel A a b c) (hm : Mild A) :
    ‖A (unitVec 2)‖ ≤ |c| + 1 / 12 := by
  apply (norm_le_sum_coord _).trans
  change ∑ i, |mentry A i 2| ≤ _
  rw [Fin.sum_univ_three, h.third]
  linarith only [hm 0 (by decide), hm 1 (by decide)]

theorem Panel.bound (h : Panel A a b c) (hm : Mild A) {H} (hH : 1 ≤ H)
    (ha : |a| ≤ H) (hb : |b| ≤ H) (hc : |c| ≤ H) : ‖A‖ + 2 ≤ 8 * H := by
  have he := h.column hm
  have hg := norm_clm_le_sum A
  rw [Fin.sum_univ_three, h.fst, h.snd] at hg
  simp only [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs] at hg
  linarith

/-- Forward horizontal entries of a pulled row use the forward small
diagonal factors only. The vertical entry can be estimated in the
opposite direction provided the inverse column is small. -/
def Pin (A : Mat 3 3) : Prop :=
  (∀ i : Fin 3, i ≠ 2 → ∃ a : ℝ, |a| ≤ 1 ∧ A (unitVec i) = a • unitVec i) ∧
  ‖A.inverse (unitVec 2)‖ ≤ 1 / 3

theorem Panel.pin (h : Panel A a b c) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) (hm : Mild A.inverse) :
    Pin A := by
  constructor
  · intro i hi
    fin_cases i
    · exact ⟨a, ha.trans (by norm_num), h.fst⟩
    · exact ⟨b, hb.trans (by norm_num), h.snd⟩
    · exact (hi rfl).elim
  · apply (h.inv.column hm).trans
    rw [inv_eq_of_mul_eq_one_left h.prod, abs_mul]
    linarith only [mul_le_mul ha hb (abs_nonneg _) (by norm_num)]

abbrev Row := R3 →L[ℝ] ℝ

variable {R : ℝ}

/-- Interior rows along a pinned sequence are controlled by the endpoints. -/
theorem row_chain {w : ℕ → Row} {J}
    (h₀ : ‖w 0‖ ≤ R) (h₁ : ‖w J‖ ≤ R)
    (h : ∀ j < J, ∃ A : Mat 3 3, A.det = 1 ∧ Pin A ∧ w j = (w (j + 1)).comp A)
    {j} (hj : j ≤ J) : ‖w j‖ ≤ 3 * R := by
  have norm {j} (g : ∀ i, ‖w j (unitVec i)‖ ≤ R) : ‖w j‖ ≤ 3 * R := by
    simpa using norm_clm_le g
  have bound {j} (hj : ‖w j‖ ≤ R) i : ‖w j (unitVec i)‖ ≤ R :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by rwa [norm_unitVec, mul_one])
  have hh {i : Fin 3} (hi : i ≠ 2) {j} (hj : j ≤ J) : ‖w j (unitVec i)‖ ≤ R := by
    induction hj using Nat.decreasingInduction with
    | self => exact bound h₁ i
    | of_succ j hj ih =>
      obtain ⟨A, -, hp, hw⟩ := h j hj
      obtain ⟨a, ha, he⟩ := hp.1 i hi
      rw [hw, ContinuousLinearMap.comp_apply, he, map_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans ih
  have hj' : ∀ i, ‖w j (unitVec i)‖ ≤ R := by
    induction j with
    | zero => exact bound h₀
    | succ j ih =>
      intro i
      obtain rfl | hi := eq_or_ne i 2
      swap; · exact hh hi hj
      obtain ⟨A, ha, hp, hw⟩ := h j hj
      have he : w j (A.inverse (unitVec 2)) = w (j + 1) (unitVec 2) := by
        rw [hw, ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp, mat_mul_inverse (by simp [ha])]
        rfl
      rw [← he]
      calc
        _ ≤ ‖w j‖ * ‖A.inverse (unitVec 2)‖ := (w j).le_opNorm _
        _ ≤ 3 * R * (1 / 3) := mul_le_mul (norm (ih (Nat.le_of_succ_le hj))) hp.2
          (norm_nonneg _) (by have := (norm_nonneg _).trans h₀; positivity)
        _ = R := by ring
  exact norm hj'

variable {B D : Mat 3 3} {P Q K l r : ℝ}

theorem mul_through (A D) (hb : Framed B P) : B * through A B D = D * A := by
  rw [through, ← mul_assoc, ← mul_assoc, mat_mul_inverse hb.ne, one_mul]

theorem eigen_through (hb : Framed B P) {x} (h : D (A x) = a • B x) :
    through A B D x = a • x := by
  change B.inverse (D (A x)) = _
  rw [h, map_smul, ← mul_apply_eq_comp, mat_inverse_mul hb.ne]
  rfl

def Between (K l r v : ℝ) : Prop := |v| ≤ K * l ∧ |v⁻¹| ≤ K * r

/-- Derivative test for a transition with declared rates.

Frames have determinant one, but for convenience the test takes
the rates for the determinant constraint explicitly.
-/
def Test (K l r : ℝ) (top : Prop) (A B D : Mat 3 3) : Prop :=
  ∃ a b c : ℝ, a * b * c = 1 ∧ Between K l r a ∧ Between K l r b ∧ Between K l r c ∧
    (top → |a| ≤ 1 / 2 ∧ |b| ≤ 1 / 2) ∧
    D (A (unitVec 0)) = a • B (unitVec 0) ∧ D (A (unitVec 1)) = b • B (unitVec 1)

/-- Strong norm and row bounds resulting from tuning the frames. -/
structure Caps (K l r : ℝ) (top : Prop) (A : Mat 3 3) : Prop where
  det : A.det = 1
  fwd : ‖A‖ + 2 ≤ K * l
  bwd : ‖A.inverse‖ + 2 ≤ K * r
  pin : top → Pin A

/-- Enlarge horizontal relative to vertical coordinates in frames. -/
def pinch (T : ℝ) := matDiag ![T, T, (T ^ 2)⁻¹]

variable {T : ℝ}

theorem framed_pinch (ht : 1 ≤ T) : ∃ P, Framed (pinch T) P := by
  refine ⟨_, ?_, le_max_left .., le_max_right ..⟩
  simp [pinch, det_matDiag, Fin.prod_univ_three, ← sq, (one_pos.trans_le ht).ne']

theorem mild_pinch (ht : 1 ≤ T) (ha : 24 * ‖A‖ ≤ T) :
    Mild (through (pinch T) (pinch T) A) := by
  intro i hi
  have ht' := one_pos.trans_le ht
  obtain ⟨_, g⟩ := framed_pinch ht
  have e := mul_through (pinch T) A g
  have he := congrArg (fun B : Mat 3 3 => B (unitVec 2) i) e
  dsimp only at he
  rw [mul_apply_eq_comp, mul_apply_eq_comp, pinch, matDiag_apply, matDiag_unitVec, map_smul,
    show ![T, T, (T ^ 2)⁻¹] i = T by fin_cases i; rfl; rfl; exact (hi rfl).elim] at he
  change T * mentry (through (pinch T) (pinch T) A) i 2 = (T ^ 2)⁻¹ * mentry A i 2 at he
  apply le_of_mul_le_mul_left _ ht'
  nth_rw 1 [← abs_of_pos ht']
  rw [← abs_mul, he, abs_mul, abs_of_pos (by positivity)]
  have hb : |mentry A i 2| ≤ ‖A‖ := by simpa using norm_mentry_le A i 2
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ ht))).trans
    (hb.trans (by linarith))

theorem Test.caps {top} (h : Test K l r top A B D)
    (hk : 1 ≤ K) (hl : 1 ≤ l) (hr : 1 ≤ r)
    (ha : Framed A P) (hb : Framed B P) (hd : Framed D Q)
    (ht : 1 ≤ T) (ht' : 24 * (P * Q * P) ≤ T) :
    Caps (8 * K) l r top (through (A * pinch T) (B * pinch T) D) := by
  rw [through_mul]
  let F := through A B D
  have hg : Framed F (P * Q * P) := (hb.inv.mul hd).mul ha
  obtain ⟨_, hp⟩ := framed_pinch ht
  have ez {v : ℝ} {i} (h : D (A (unitVec i)) = v • B (unitVec i)) :
      through (pinch T) (pinch T) F (unitVec i) = v • unitVec i := by
    have hx : F (unitVec i) = v • unitVec i := eigen_through hb h
    apply eigen_through hp
    rw [pinch, matDiag_unitVec, map_smul, hx, smul_comm]
  obtain ⟨a, b, c, he, hr₁, hr₂, hr₃, htop, hx, hy⟩ := h
  have g : Panel (through (pinch T) (pinch T) F) a b c :=
    ⟨((hp.inv.mul hg).mul hp).1, he, ez hx, ez hy⟩
  have hm := mild_pinch ht ((mul_le_mul_of_nonneg_left hg.2.1 (by norm_num)).trans ht')
  have hm' : Mild (through (pinch T) (pinch T) F).inverse := by
    rw [through_inv _ _ hp]
    exact mild_pinch ht ((mul_le_mul_of_nonneg_left hg.2.2 (by norm_num)).trans ht')
  refine ⟨g.det, ?_, ?_, fun ht => g.pin (htop ht).1 (htop ht).2 hm'⟩
  · rw [mul_assoc]
    exact g.bound hm (one_le_mul_of_one_le_of_one_le hk hl) hr₁.1 hr₂.1 hr₃.1
  · rw [mul_assoc]
    exact g.inv.bound hm' (one_le_mul_of_one_le_of_one_le hk hr) hr₁.2 hr₂.2 hr₃.2

/-- Transported covector bound using moving frames. -/
theorem row_frame {w : ℕ → Row} {A : ℕ → Mat 3 3} {J}
    (hA : ∀ j, Framed (A j) P)
    (h₀ : ‖w 0‖ ≤ R) (h₁ : ‖w J‖ ≤ R)
    (h : ∀ j < J, ∃ D : Mat 3 3,
      (through (A j) (A (j + 1)) D).det = 1 ∧ Pin (through (A j) (A (j + 1)) D) ∧
      w j = (w (j + 1)).comp D)
    {j} (hj : j ≤ J) : ‖w j‖ ≤ (3 * P ^ 2) * R := by
  have hr := (norm_nonneg _).trans h₀
  have hp := (hA 0).nonneg
  let v i := (w i).comp (A i)
  have bound {i} (hi : ‖w i‖ ≤ R) : ‖v i‖ ≤ R * P :=
    (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul hi (hA _).2.1 (norm_nonneg _) hr)
  have hv : ‖v j‖ ≤ 3 * (R * P) := by
    refine row_chain (bound h₀) (bound h₁) ?_ hj
    intro i hi
    obtain ⟨D, hd, hp, he⟩ := h i hi
    refine ⟨_, hd, hp, ?_⟩
    unfold v
    rw [he]
    ext x
    change (w _) ((D * A i) x) = (w _) ((A _ * through ..) x)
    rw [mul_through _ _ (hA _)]
  have e : w j = (v j).comp (A j).inverse := by
    ext x
    change w j x = w j ((A j * (A j).inverse) x)
    rw [mat_mul_inverse (hA j).ne]
    rfl
  rw [e]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans ((mul_le_mul hv (hA j).2.2
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

end

/-! ## Strata for winding chains -/

section

open Motion

structure Rules (M : Motion) (L k : ℝ) (rank : R3 → ℕ) (l r : R3 → ℝ) : Prop where
  one_le_L : 1 ≤ L
  one_le_k : 1 ≤ k
  fore x : 1 ≤ l x
  rear x : 1 ≤ r x
  max x : rank x ≤ 2
  mono x : rank x ≤ rank (next M L x)

structure Rates (M : Motion) (L k : ℝ) (rank : R3 → ℕ) (l r : R3 → ℝ) : Prop
    extends Rules M L k rank l r where
  tame : ∃ Q, M.Tame 1 Q
  test : ∃ (A : R3 → Mat 3 3) (P : ℝ),
    (∀ x, Framed (A x) P) ∧
    ∀ x, rank x = rank (next M L x) →
      Test k (l x) (r x) (rank x = 2) (A x) (A (next M L x)) (M.D 1 x)

def tariff (k : ℝ) := 2 * (8 * k) ^ 85

/-- Consequences for arbitrary prefixes at overhead C·tariff(k)^j. -/
structure Estimates (M : Motion) (L k : ℝ) (rank : R3 → ℕ) (l r : R3 → ℝ)
    (C : ℝ) : Prop where
  warp (j : ℕ) (t : ℝ) (x : R3) :
    (rollPlain M L j).Warp t x (C * tariff k ^ j) (accum M L l j x) (accum M L r j x)
  cone (j : ℕ) (t : ℝ) (x y : R3) (hy : rank y = 2)
      (hc : ∀ i : ℕ, r ((next M L)^[i] y) ≤ l ((next M L)^[i] x)) :
    (rollPlain M L j).Cone t x y (C * tariff k ^ j) (accum M L l j x)

variable {M : Motion} {L k t C P : ℝ} {rank : R3 → ℕ} {l r f : R3 → ℝ}
  {i j J : ℕ} {x y : R3}

theorem one_le_eight (hk : 1 ≤ k) : 1 ≤ 8 * k := by linarith

theorem one_le_tariff (hk : 1 ≤ k) : 1 ≤ tariff k :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one_le_eight hk))

@[simp] theorem accum_zero : accum M L f 0 x = 1 := by simp [accum]

theorem accum_succ :
    accum M L f (i + 1) x = accum M L f i x * f ((next M L)^[i] x) :=
  Finset.prod_range_succ ..

theorem one_le_accum (hf : ∀ x, 1 ≤ f x) : 1 ≤ accum M L f j x :=
  Finset.one_le_prod₀ (fun _ _ => hf _)

theorem accum_pos (hf : ∀ x, 1 ≤ f x) : 0 < accum M L f j x :=
  one_pos.trans_le (one_le_accum hf)

theorem accum_mono (hf : ∀ x, 1 ≤ f x) : Monotone (fun j => accum M L f j x) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rw [accum_succ]
  exact le_mul_of_one_le_right (accum_pos hf).le (hf _)

theorem accum_ratio (hf : ∀ x, 1 ≤ f x) :
    accum M L f (i + 1) x / accum M L f i x = f ((next M L)^[i] x) := by
  rw [accum_succ, mul_div_cancel_left₀ _ (accum_pos hf).ne']

theorem accum_compare (hr : ∀ x, 1 ≤ r x) (hl : ∀ x, 1 ≤ l x)
    (h : ∀ i : ℕ, r ((next M L)^[i] y) ≤ l ((next M L)^[i] x)) (hij : i ≤ j) :
    accum M L r j y / accum M L r i y ≤ accum M L l j x / accum M L l i x := by
  induction j, hij using Nat.le_induction with
  | base => simp [(accum_pos hr).ne', (accum_pos hl).ne']
  | succ j _ ih =>
    rw [accum_succ, accum_succ, mul_div_right_comm, mul_div_right_comm _ (l _)]
    exact mul_le_mul ih (h j) (zero_le_one.trans (hr _))
      (div_nonneg (accum_pos hl).le (accum_pos hl).le)

theorem accum_le_pow {l : R3 → ℝ} {a}
    (hl : ∀ x, 1 ≤ l x) (h : ∀ x, l x ≤ a) (j) (x) : accum M L l j x ≤ a ^ j := by
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (hl _)) (fun _ _ ↦ h _)).trans ?_
  simp

theorem accum_mul (l r : R3 → ℝ) (j x) :
    accum M L l j x * accum M L r j x = accum M L (fun x => l x * r x) j x := by
  simp [accum, Finset.prod_mul_distrib]

theorem accum_paired {l r : R3 → ℝ} {a} (h : ∀ x, l x * r x = a) (j x) :
    accum M L l j x * accum M L r j x = a ^ j := by rw [accum_mul]; simp [accum, h]

theorem Rules.rank_stay {rank l r} (h : Rules M L k rank l r) (hx : rank x = 2) (i : ℕ) :
    rank ((next M L)^[i] x) = 2 := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact le_antisymm (h.max _) (ih.symm.trans_le (h.mono _))

theorem Rules.accum_top {rank l r} (h : Rules M L k rank l r) (hx : rank x = 2)
    {m : ℝ} (ht : ∀ x, rank x = 2 → l x = m) (i : ℕ) : accum M L l i x = m ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [accum_succ, ih, ht _ (h.rank_stay hx i), pow_succ]

theorem rollPlain_eq (hL : L ≠ 0) :
    rollPlain M L j t x = L ^ j • (next M L)^[j] x := by
  induction j with
  | zero => simp [rollPlain, endpoints]
  | succ j ih =>
    change (M.dilate (L ^ j)) 1 (rollPlain M L j t x) = _
    rw [dilate_apply _ (pow_ne_zero _ hL), ih, inv_smul_smul₀ (pow_ne_zero _ hL),
      Function.iterate_succ_apply', next, smul_smul, pow_succ, mul_assoc,
      mul_inv_cancel₀ hL, mul_one]

theorem roll_step :
    bridge (rollPlain M L) i (i + 1) = (M.dilate (L ^ i)).freeze 1 :=
  Motion.ext fun _ _ => by simp [bridge, rollPlain, endpoints]

theorem roll_step_D (hL : L ≠ 0) :
    (bridge (rollPlain M L) i (i + 1)).D t (rollPlain M L i t x) =
      M.D 1 ((next M L)^[i] x) := by
  rw [roll_step, rollPlain_eq hL]
  change (M.dilate (L ^ i)).D 1 _ = _
  rw [D_dilate _ _ _ (pow_ne_zero _ hL), inv_smul_smul₀ (pow_ne_zero _ hL)]

theorem warp_dilate {Q l r c : ℝ} (hc : 1 ≤ c) (h : M.Warp t (c⁻¹ • x) Q l r) :
    (M.dilate c).Warp t x Q l r := by
  have hc' := one_pos.trans_le hc
  simpa [smul_inv_smul₀ hc'.ne'] using h.dilate le_rfl hc'.ne'
    (by rw [abs_of_pos (inv_pos.mpr hc')]; exact inv_le_one_of_one_le₀ hc)

theorem roll_step_tame (hL : 1 ≤ L) (h : M.Tame 1 P) :
    (bridge (rollPlain M L) i (i + 1)).Tame t P := by
  rw [roll_step]
  exact fun _ => (warp_dilate (one_le_pow₀ hL) (h _)).congr rfl

/-- The certificate after pinching, in terms of the norm tests. -/
structure Tuned (M : Motion) (L k : ℝ) (rank : R3 → ℕ) (l r : R3 → ℝ)
    (A : R3 → Mat 3 3) (P : ℝ) : Prop extends Rules M L k rank l r where
  large : 3 ≤ P
  tame : M.Tame 1 P
  frame x : Framed (A x) P
  caps x (h : rank x = rank (next M L x)) :
    Caps (8 * k) (l x) (r x) (rank x = 2) (through (A x) (A (next M L x)) (M.D 1 x))

theorem Rates.tune (h : Rates M L k rank l r) : ∃ A P, Tuned M L k rank l r A P := by
  obtain ⟨Q, hq⟩ := h.tame
  obtain ⟨A, R, ha, hb⟩ := h.test
  let T := max 1 (24 * (R * Q * R))
  have ht : 1 ≤ T := le_max_left ..
  obtain ⟨S, hs⟩ := framed_pinch ht
  refine ⟨fun x => A x * pinch T, max (max 3 Q) (R * S), h.toRules,
    le_max_of_le_left (le_max_left ..),
    hq.mono (le_max_of_le_left (le_max_right ..)), fun x => ((ha x).mul hs).mono (le_max_right ..),
    fun x hx => ?_⟩
  exact (hb x hx).caps h.one_le_k (h.fore x) (h.rear x) (ha x) (ha _)
    ⟨det_D .., hq.norm_D _, by rw [inverse_D]; exact hq.norm_B _⟩
    ht (le_max_right ..)

namespace Tuned

variable {A : R3 → Mat 3 3} (h : Tuned M L k rank l r A P)
include h

theorem one_le : 1 ≤ P := le_trans (by norm_num) h.large

theorem enlarge {Q} (hp : P ≤ Q) : Tuned M L k rank l r A Q :=
  ⟨h.toRules, h.large.trans hp, h.tame.mono hp, fun x => (h.frame x).mono hp, h.caps⟩

theorem caps_step (hi : rank ((next M L)^[i] x) = rank ((next M L)^[i + 1] x)) :
    Caps (8 * k) (l ((next M L)^[i] x)) (r ((next M L)^[i] x)) (rank ((next M L)^[i] x) = 2)
      (through (A ((next M L)^[i] x)) (A ((next M L)^[i + 1] x))
        ((bridge (rollPlain M L) i (i + 1)).D t (rollPlain M L i t x))) := by
  rw [roll_step_D (one_pos.trans_le h.one_le_L).ne']
  rw [Function.iterate_succ_apply'] at *
  exact h.caps _ hi

theorem warp_bridge (hp : (8 * k) ^ J ≤ P) (hij : i ≤ j) (hj : j ≤ J) :
    (bridge (rollPlain M L) i j).Warp t (rollPlain M L i t x) (P ^ 17)
      (accum M L l j x / accum M L l i x)
      (accum M L r j x / accum M L r i x) := by
  refine warp_strata (fun z => A ((next M L)^[z] x)) (fun z => rank ((next M L)^[z] x))
    (le_trans (by norm_num) h.large) (one_le_eight h.one_le_k) hp (fun _ => h.frame _)
    (fun _ => accum_pos h.fore) (fun _ => accum_pos h.rear)
    (accum_mono h.fore) (accum_mono h.rear) (fun _ => roll_step_tame h.one_le_L h.tame)
    ?_ (fun _ => h.max _) ?_ hij hj
  · intro z
    rw [Function.iterate_succ_apply']
    exact h.mono _
  intro z hz
  have g := h.caps_step (t := t) hz
  rw [accum_ratio h.fore, accum_ratio h.rear]
  exact ⟨g.fwd,g.bwd⟩

omit h in
theorem bridge_zero : bridge (rollPlain M L) 0 j = rollPlain M L j :=
  Motion.ext fun _ _ => rfl

theorem warp (hp : (8 * k) ^ J ≤ P) (hj : j ≤ J) :
    (rollPlain M L j).Warp t x (P ^ 17) (accum M L l j x) (accum M L r j x) := by
  have g := h.warp_bridge (t := t) (x := x) hp (Nat.zero_le _) hj
  rw [bridge_zero, accum_zero, accum_zero, div_one, div_one] at g
  exact g

theorem row (hy : rank y = 2) (hi : i ≤ J) (v : Row) :
    ‖v.comp ((bridge (rollPlain M L) i J).D t (rollPlain M L i t y))‖ ≤
      (3 * P ^ 2) * max ‖v‖ ‖v.comp ((rollPlain M L J).D t y)‖ := by
  refine row_frame (A := fun j => A ((next M L)^[j] y))
    (w := fun i => v.comp ((bridge (rollPlain M L) i J).D t (rollPlain M L i t y)))
    (fun _ => h.frame _) ?_ ?_ ?_ hi
  · rw [bridge_zero]
    exact le_max_right ..
  · rw [bridge_self, D_refl]
    exact le_max_left ..
  have hr := h.rank_stay hy
  intro j _
  have g := h.caps_step (t := t) ((hr j).trans (hr (j + 1)).symm)
  refine ⟨_, g.det, g.pin (hr j), ?_⟩
  rw [← bridge_trans (rollPlain M L) j (j + 1), D_trans, bridge_apply]
  rfl

theorem cone (hp : (8 * k) ^ J ≤ P) (hy : rank y = 2)
    (hc : ∀ i : ℕ, r ((next M L)^[i] y) ≤ l ((next M L)^[i] x)) :
    (rollPlain M L J).Cone t x y (2 * (P ^ 17) ^ 5 * J) (accum M L l J x) := by
  have hp' := one_pos.trans_le h.one_le
  refine cone_chain (r := fun i => accum M L l i x)
    (one_le_pow₀ h.one_le) rfl (fun _ _ => accum_pos h.fore)
    (fun _ _ => (roll_step_tame h.one_le_L h.tame).mono
      (le_self_pow₀ h.one_le (by norm_num)))
    (fun _ hi => (h.warp hp hi).norm_D) ?_ ?_
  · intro i hi
    have g := (h.warp_bridge (t := t) (x := y) hp hi.le le_rfl).min_dist_le_back
      (rollPlain M L i t x)
    rw [bridge_apply, bridge_apply] at g
    exact g.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (accum_compare h.rear h.fore hc hi.le) (by positivity)) dist_nonneg)
  · intro i hi v
    refine (h.row hy hi v).trans (mul_le_mul_of_nonneg_right ?_
      ((norm_nonneg _).trans (le_max_left ..)))
    rw [show P ^ 17 = P ^ 15 * P ^ 2 from pow_add _ 15 2]
    exact mul_le_mul_of_nonneg_right (h.large.trans (le_self_pow₀ h.one_le (by norm_num)))
      (sq_nonneg _)

end Tuned

theorem Rates.estimates (h : Rates M L k rank l r) :
    ∃ C ≥ 1, Estimates M L k rank l r C := by
  obtain ⟨A, P, hp⟩ := h.tune
  let Q (j : ℕ) := P * (8 * k) ^ j
  have hk (j : ℕ) : 1 ≤ (8 * k) ^ j := one_le_pow₀ (one_le_eight h.one_le_k)
  have hq j : Tuned M L k rank l r A (Q j) :=
    hp.enlarge (le_mul_of_one_le_right (zero_le_one.trans hp.one_le) (hk _))
  have htop j : (8 * k) ^ j ≤ Q j := le_mul_of_one_le_left (zero_le_one.trans (hk j)) hp.one_le
  have e j : 2 * P ^ 85 * tariff k ^ j = 2 * ((Q j) ^ 17) ^ 5 * (2 : ℝ) ^ j := by
    simp only [tariff, Q, mul_pow, ← pow_mul]
    rw [Nat.mul_comm 85 j, show j * 85 = j * 17 * 5 by ring]
    ring
  refine ⟨_, one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)
    (one_le_pow₀ (n := 85) hp.one_le), ?_, ?_⟩
  · intro j t x
    rw [e]
    refine ((hq j).warp (htop _) le_rfl).mono ?_
    have hqa := one_le_pow₀ (n := 17) (hq j).one_le
    exact (le_self_pow₀ hqa (by decide : 5 ≠ 0)).trans (by
      rw [mul_comm 2, mul_assoc]
      exact le_mul_of_one_le_right (zero_le_one.trans (one_le_pow₀ hqa))
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))
  · intro j t x y hy hc
    rw [e]
    have hq' := one_pos.trans_le (hq j).one_le
    exact ((hq j).cone (htop _) hy hc).mono (accum_pos h.fore).le (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le) (by positivity))

/-! ### Testing in pieces -/

structure Tag where
  rank : ℕ
  fore : ℝ
  rear : ℝ
  frame : Mat 3 3

/-- Test locally on an arrow from a point tagged `a` to one tagged `b`. -/
structure Valid (k P : ℝ) (a b : Tag) (D : Mat 3 3) : Prop where
  fore : 1 ≤ a.fore
  rear : 1 ≤ a.rear
  max : a.rank ≤ 2
  frame : Framed a.frame P
  mono : a.rank ≤ b.rank
  test : a.rank = b.rank → Test k a.fore a.rear (a.rank = 2) a.frame b.frame D

theorem Rates.of_valid {u : R3 → Tag} (hL : 1 ≤ L) (hk : 1 ≤ k) (ht : ∃ Q, M.Tame 1 Q)
    (hv : ∀ x, Valid k P (u x) (u (next M L x)) (M.D 1 x)) :
    Rates M L k (fun x => (u x).rank) (fun x => (u x).fore) (fun x => (u x).rear) :=
  ⟨⟨hL, hk, fun x => (hv x).fore, fun x => (hv x).rear, fun x => (hv x).max,
    fun x => (hv x).mono⟩, ht, fun x => (u x).frame, P, fun x => (hv x).frame, fun x => (hv x).test⟩

theorem Valid.enlarge {a b : Tag} {D} (h : Valid k P a b D) (hp : P ≤ C) :
    Valid k C a b D :=
  { h with frame := h.frame.mono hp }

open scoped Pointwise

variable {U : Set R3} {g : R3 → R3} {d m : ℝ}

/-- If next outside body, movement even in a germ is impossible. -/
theorem still (h : BodyMove U L g M) (hL : L ≠ 0) (hy : next M L x ∉ U) :
    M.D 1 x = 1 := by
  obtain ⟨S, hS, hs, hM⟩ := h.supp
  refine hM.D hS.isClosed 1 (fun hx => hy ?_)
  obtain ⟨y, hy', he⟩ := interior_subset (hs (hM.mapsTo 1 hx))
  rwa [next, ← he, inv_smul_smul₀ hL]

def stillTag (d m : ℝ) : Tag := ⟨0, d, m, 1⟩

theorem between_one (hk : 1 ≤ k) (hd : 1 ≤ d) (hm : 1 ≤ m) : Between k d m 1 := by
  simp only [Between, abs_one, inv_one]
  exact ⟨one_le_mul_of_one_le_of_one_le hk hd, one_le_mul_of_one_le_of_one_le hk hm⟩

theorem valid_outside (h : BodyMove U L g M) (hL : L ≠ 0) (hk : 1 ≤ k)
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hp : 1 ≤ P)
    (b : Tag) (hb : b.rank = 0 → b = stillTag d m ∧ next M L x ∉ U) :
    Valid k P (stillTag d m) b (M.D 1 x) := by
  refine ⟨hd, hm, Nat.zero_le _, .one hp, Nat.zero_le _, fun he => ?_⟩
  obtain ⟨rfl, hy⟩ := hb he.symm
  rw [still h hL hy]
  have he := between_one hk hd hm
  exact ⟨1, 1, 1, by simp, he, he, he, (fun h => by cases h),
    (one_smul ..).symm, (one_smul ..).symm⟩

end

/-! ## Rates in a winding disk -/

/-- Frame for the fast part of the model: physical point to the columns of
`D volumeCoordinates` at that point's lift (independent of lift choice off-axis). -/
def circFrame (x : R3) : Mat 3 3 := fderiv ℝ volumeCoordinates (exists_volumeCoordinates x).choose

theorem circFrame_eq {p : R3} (hp : -π < p 1) :
    circFrame (volumeCoordinates p) = fderiv ℝ volumeCoordinates p := by
  obtain ⟨k, hk⟩ := rel_volumeCoordinates_lift hp
  rw [circFrame, hk, ← fderiv_comp_add_right]
  simp only [volumeCoordinates_add_period]

theorem frame_bound {U} {A : R3 → Mat 3 3} (hu : IsCompact U) (ha : ContinuousOn A U)
    (hd : ∀ x ∈ U, (A x).det = 1) :
    ∃ P ≥ 1, ∀ x ∈ U, Framed (A x) P := by
  have hi : ContinuousOn (fun x => (A x).inverse) U := by
    intro x hx
    have g : (A x).IsInvertible := mat_isInvertible.mpr (by simp [hd x hx])
    exact (g.contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt (ha x hx)
  obtain ⟨P, hp⟩ := hu.bddAbove_image (ha.norm.sup hi.norm)
  refine ⟨max 1 P, le_max_left .., fun x hx => ?_⟩
  exact ⟨hd x hx, max_le_iff.mp ((hp ⟨x, hx, rfl⟩).trans (le_max_right ..))⟩

theorem circFrame_bound : ∃ P ≥ 1, ∀ x ∈ room, Framed (circFrame x) P := by
  obtain ⟨P, hp, h⟩ := frame_bound isCompact_cell
    (fun _ hx => (gAt_volumeCoordinates (unit_radius (cell_subset_ctube hx))).fderiv_right
      |>.continuousAt.continuousWithinAt)
    (fun _ hx => det_volumeCoordinates (unit_radius (cell_subset_ctube hx)))
  refine ⟨P, hp, fun x hx => ?_⟩
  obtain ⟨p, hpm, rfl⟩ := room_eq_image ▸ hx
  obtain ⟨k, hk⟩ := exists_add_period_mem_cell' hpm
  rw [← volumeCoordinates_add_period p k, circFrame_eq (unit_radius (cell_subset_ctube hk))]
  exact h _ hk

open Classical in
def diskTag (d e : ℝ) (x : R3) : Tag :=
  if x ∈ room then ⟨2, d * e, d, circFrame x⟩ else ⟨1, d, d * e, 1⟩

/-- Overhead for the diagonal bounds. Independent of the winding degrees. -/
def diskCost (b B : ℝ) := max 1 (b * B) ^ 2

theorem diskCost_ge (b B) : 1 ≤ diskCost b B :=
  one_le_pow₀ (le_max_left ..)

variable {b B L k : ℝ}

variable {d e : ℕ} {x : R3} {c : ℝ → R2} {f : R3 → R3}
  (hf : SingleRaw b B d e c f)

include hf in
/-- Thus in-frame horizontal rates on a room → room transition are the
two narrow coil-width rates, times physical scale factor `L`. -/
theorem horizontal (hx : x ∈ room) (L : ℝ) :
    let D := L • fderiv ℝ f x
    D (circFrame x (unitVec 0)) = (L / (b * d)) • circFrame (f x) (unitVec 0) ∧
    D (circFrame x (unitVec 1)) = (L / (b * e)) • circFrame (f x) (unitVec 1) := by
  obtain ⟨p, hp, rfl⟩ := room_eq_image ▸ hx
  have ha {i : Fin 3} {a : ℝ} (he : fderiv ℝ (coil b d e c) p (unitVec i) = a⁻¹ • unitVec i) :
      (L • fderiv ℝ f (volumeCoordinates p)) (circFrame (volumeCoordinates p) (unitVec i)) =
        (L / a) • circFrame (f (volumeCoordinates p)) (unitVec i) := by
    have hp' := unit_radius hp
    have hy' := hf.coil_radius (sub_tube hp)
    rw [circFrame_eq hp', smul_apply, ← ContinuousLinearMap.comp_apply,
      (hf.fderiv_wind hp).self_of_nhds, ContinuousLinearMap.comp_apply, he, map_smul, smul_smul,
      hf.wind_eq hp, circFrame_eq hy', div_eq_mul_inv]
  constructor <;> apply ha <;> rw [fderiv_coil hf.gev_c] <;>
    ext i <;> fin_cases i <;> simp

include hf in
/-- Tag all of `disk`: rank two, circular frames, rates `d*e / d` in
the room; rank one, ordinary frames, rates `d / d*e` elsewhere --
notation `forward / rear`. All transitions are valid; in the second
case, unless we're entering the room, the map is a bar map. -/
theorem valid_disk (hL : 10 ≤ L) (hs : L ^ 3 = b ^ 2) (hed : e ≤ d) :
    ∃ P ≥ 1, ∀ x ∈ disk,
      Valid (diskCost b B) P (diskTag d e x) (diskTag d e (f x)) (L • fderiv ℝ f x) := by
  obtain ⟨P, hp, ha⟩ := circFrame_bound
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast hf.d_pos
  have he : 1 ≤ (e : ℝ) := by exact_mod_cast hf.e_pos
  have hed' : (e : ℝ) ≤ d := by exact_mod_cast hed
  have hm := one_le_mul_of_one_le_of_one_le hd he
  refine ⟨P, hp, fun x hx => ?_⟩
  have hb := hf.b_ge
  have hB := hf.B_ge
  rw [diskCost, max_eq_right (by pay [hb, hB])]
  rw [diskTag, diskTag]
  by_cases hr : x ∈ room
  · rw [ite_eq_left hr, ite_eq_left (hf.mapsTo_room hr)]
    obtain ⟨he₁, he₂⟩ := horizontal hf hr L
    refine ⟨hm, hd, le_rfl, ha x hr, le_rfl, fun _ =>
      ⟨_, _, L * (d * e), ?_, ?_, ?_, ?_, fun _ => ?_, he₁, he₂⟩⟩
    all_goals (try apply And.intro) <;> pay [hL, hs, hd, he, hed', hb, hB]
  rw [ite_eq_right hr]
  split
  · exact ⟨hd, hm, Nat.le_succ _, .one hp, Nat.le_succ _, fun h => by cases h⟩
  rename_i hr'
  have hy : level (f x) ≤ -1 := by
    by_contra! hy
    exact hr' ⟨(hf.maps x hx).1.le, abs_le.mpr ⟨hy.le, (hf.maps x hx).2.le⟩⟩
  rw [(hf.fderiv_bar hx hy).self_of_nhds]
  refine ⟨hd, hm, Nat.le_succ _, .one hp, le_rfl, fun _ =>
    ⟨L / (b ^ 2 * B ^ 2 * (d * e)), L * B * d, L * B * e, ?_, ?_, ?_, ?_, (by simp), ?axes⟩⟩
  case axes =>
    constructor <;> simp [barCLM, matDiag_unitVec, smul_smul, div_eq_mul_inv, mul_assoc]
  all_goals (try apply And.intro) <;> pay [hL, hs, hd, he, hed', hb, hB]

variable {M : Motion} {U : Set R3}

theorem next_eq (h : BodyMove U L f M) (hL : L ≠ 0) (hx : x ∈ U) :
    next M L x = f x := by
  rw [next, h.endpoint.self_of_nhdsSet x hx, inv_smul_smul₀ hL]

theorem D_eq (h : BodyMove U L f M) (hx : x ∈ U) :
    M.D 1 x = L • fderiv ℝ f x := by
  have he : M 1 =ᶠ[𝓝 x] fun y => L • f y := h.endpoint.filter_mono (nhds_le_nhdsSet hx)
  rw [Motion.D, he.fderiv_eq]
  exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) L) x

theorem Rates.of_body (h : BodyMove U L f M)
    (hL : 1 ≤ L) (hk : 1 ≤ k) (u : R3 → Tag) {α β P : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hp : 1 ≤ P)
    (h0 : ∀ x, x ∉ U → u x = stillTag α β)
    (hpos : ∀ x ∈ U, 0 < (u x).rank)
    (hv : ∀ x ∈ U, Valid k P (u x) (u (f x)) (L • fderiv ℝ f x)) :
    Rates M L k (fun x => (u x).rank) (fun x => (u x).fore) (fun x => (u x).rear) := by
  refine Rates.of_valid (P := P) hL hk ?_ ?_
  · obtain ⟨S, hS, -, hs⟩ := h.supp
    obtain ⟨_, hb⟩ := h.move.exists_bound h.gev hS hs
    exact ⟨_, hb.tame _⟩
  intro x
  have hl := (one_pos.trans_le hL).ne'
  by_cases hx : x ∈ U
  · rw [next_eq h hl hx, D_eq h hx]
    exact hv x hx
  · rw [h0 x hx]
    refine valid_outside h hl hk hα hβ hp _ (fun he => ?_)
    have hn : next M L x ∉ U := fun h => (hpos _ h).ne' he
    exact ⟨h0 _ hn, hn⟩

theorem diskTag_pos (d e x) : 0 < (diskTag d e x).rank := by
  rw [diskTag]; split <;> simp

include hf in
/-- Strata for the simple winding, with paired rates exchanging roles
inside/outside the top stratum. -/
theorem disk_rates (hl : 10 ≤ L) (hs : L ^ 3 = b ^ 2) (hed : e ≤ d)
    (hm : BodyMove disk L f M) :
    ∃ rank l r, Rates M L (diskCost b B) rank l r ∧
      (∀ x, d ≤ l x ∧ l x ≤ d * e ∧ l x * r x = d * e * d) ∧
      (∀ x, rank x = 2 → l x = d * e ∧ r x = d) ∧
      (∀ x ∈ room, rank x = 2) := by
  classical
  have h : 1 ≤ L := le_trans (by norm_num) hl
  obtain ⟨P, hp, hv⟩ := valid_disk hf hl hs hed
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast hf.d_pos
  have he : 1 ≤ (e : ℝ) := by exact_mod_cast hf.e_pos
  have hle := le_mul_of_one_le_right (zero_le_one.trans hd) he
  let u x := if x ∈ disk then diskTag d e x else stillTag d (d * e)
  have g : Rates M L (diskCost b B) (fun x => (u x).rank)
      (fun x => (u x).fore) (fun x => (u x).rear) := by
    refine Rates.of_body hm h (diskCost_ge ..) u hd (hd.trans hle) hp
      (fun _ hx => ite_eq_right hx)
        (fun _ hx => by simpa only [u, ite_eq_left hx] using diskTag_pos ..) ?_
    intro x hx
    simpa only [u, ite_eq_left hx, ite_eq_left (hf.mapsTo_disk hx)] using hv x hx
  refine ⟨_, _, _, g, ?_, ?_, ?_⟩
  · intro x
    unfold u diskTag
    split_ifs <;> simp [stillTag, hle] <;> exact mul_comm ..
  · intro x
    unfold u diskTag
    split_ifs <;> simp [stillTag]
  · intro x hx
    simp [u, diskTag, hx, room_subset_disk hx]

end VorticityPreparation.VortexWinding.Flux

end

end OAI.MathematicalPhysics.NavierStokes
