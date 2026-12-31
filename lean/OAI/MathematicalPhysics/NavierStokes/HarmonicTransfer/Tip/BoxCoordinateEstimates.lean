module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.LocalCoordinatesAndGeometricData
public import OAI.Analysis.AsymptoticField.JetTactic
public import OAI.Analysis.AsymptoticField.ElemJet
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic
public import OAI.Analysis.AsymptoticField.Length
public import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Box coordinate estimates

* The signed gaps to the guides; their product `gapScale` (vertical
  length scale `K`).
* The smooth gauge computing a floored version of this gap product
  for the near/far velocity cutoff.
* Estimates in box coordinates, invariance of cells and packing.
* Uniform geometry from the entrance bend conditions.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip
open Analysis.AsymptoticField Set
open scoped FastCol
variable [Scale]

/-! ## The vertical coordinate -/

@[simp] lemma K_act (g : O2) (x) : K (g.act x) = K x := rfl

lemma topZ_pos : 0 < topZ := by norm_num [topZ]

@[trop_rule] lemma norm_topZ : ‖topZ‖ = 1 := by
  rw [show (topZ : 𝓡) = 97 / 100 by norm_num [topZ]]
  trop

@[trop_rule] lemma norm_guideZ (b) : ‖guideZ b‖ = 1 := by
  cases b <;> simp [guideZ, norm_topZ]

lemma K_pos_iff (x : AsymptoticVector3) : 0 < K x ↔ |x 2| < topZ := by
  rw [K, gapScale, mul_comm, ← sq_sub_sq, sub_pos, sq_lt_sq, abs_of_pos topZ_pos]

lemma gapScale_unit (z : 𝓡) : ‖gapScale z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  unfold gapScale
  exact ⟨fun h => by trop, fun h => by trop⟩

lemma norm_K_unit (x : AsymptoticVector3) : ‖K x‖ ≤ 1 ↔ ‖x 2‖ ≤ 1 := gapScale_unit _

lemma norm_K_le_one (x : AsymptoticVector3) (hx : ‖x‖ ≤ 1) : ‖K x‖ ≤ 1 :=
  (norm_K_unit x).mpr ((norm_le_pi_norm x 2).trans hx)

lemma norm_K_sub {x y : AsymptoticVector3} (hx : ‖x 2‖ ≤ 1) (hy : ‖y 2‖ ≤ 1) :
    ‖K x - K y‖ ≤ ‖x 2 - y 2‖ := by
  rw [show K x - K y = - (x 2 + y 2) * (x 2 - y 2) by unfold K gapScale; ring]
  trop

lemma norm_K_sub_left {x y : AsymptoticVector3} (hx : ‖x 2‖ ≤ 1) (h : ‖x 2 - y 2‖ ≤ 1) :
    ‖K x - K y‖ ≤ ‖x 2 - y 2‖ := norm_K_sub hx (by trop)

namespace Turn

lemma gap_eq (b z) : gap b z = inward b * (z - guideZ b) := by
  cases b <;> simp [gap, inward, guideZ] <;> ring

lemma inward_twice (b : Bool) (z : 𝓡) : inward b * (inward b * z) = z := by
  cases b <;> simp [inward]
lemma sub_guide (b z) : z - guideZ b = inward b * gap b z := by rw [gap_eq, inward_twice]
lemma abs_inward (b) : |inward b| = 1 := by cases b <;> simp [inward]
@[trop_rule] lemma norm_inward (b) : ‖inward b‖ = 1 := by cases b <;> simp [inward]
lemma abs_gap (b z) : |gap b z| = |z - guideZ b| := by
  rw [gap_eq, abs_mul, abs_inward, one_mul]
lemma abs_guide (b) : |guideZ b| = topZ := by
  cases b <;> simp [guideZ, abs_of_pos topZ_pos]
lemma gap_guide (b) : gap b (guideZ b) = 0 := by rw [gap_eq, sub_self, mul_zero]

lemma norm_gap (b z) : ‖gap b z‖ = ‖z - guideZ b‖ := by
  rw [gap_eq, norm_mul, norm_inward, one_mul]

lemma inside_n {z} (hz : |z| < topZ) : ‖z‖ ≤ 1 :=
  by ctrop (mode := fine) [hz]

lemma thick_gap (z b) : gapScale z = gap b z * gap (!b) z := by
  cases b <;> simp [gapScale, gap, inward, sub_eq_add_neg, mul_comm]

lemma gap_pos {z} (hz : |z| < topZ) (b) : 0 < gap b z := by
  cases b <;> simp [gap, inward] <;> linarith [(abs_lt.mp hz).1, (abs_lt.mp hz).2]

lemma abs_gap_pos {z} (hz : |z| < topZ) (b) :
    |z - guideZ b| = gap b z := by rw [← abs_gap, abs_of_pos (gap_pos hz b)]

/-- Choose the closer guide (`side` holds for both if level is zero). -/
def side (b : Bool) (z : 𝓡) := gap b z ≤ topZ

lemma side_iff (b z) : side b z ↔ if b then 0 ≤ z else z ≤ 0 := by
  cases b <;> simp [side, gap, inward]

lemma side_eq {b z} (h : side b z) : gap b z = topZ - |z| := by
  rw [side_iff] at h
  cases b
  · simp [gap, inward, abs_of_nonpos (show z ≤ 0 from h)]
  · simp [gap, inward, abs_of_nonneg (show 0 ≤ z from h), sub_eq_add_neg]

lemma choose_side (z) : ∃ b, side b z := by
  rcases le_total z 0 with h | h
  · exact ⟨false, (side_iff ..).mpr h⟩
  · exact ⟨true, (side_iff ..).mpr h⟩

lemma side_far {b z} (h : side b z) : topZ ≤ gap (!b) z := by
  cases b <;> simpa [side, gap, inward] using h

lemma side_thick {b z} (h : side b z) (hz : ‖z‖ ≤ 1) :
    ‖gapScale z‖ = ‖gap b z‖ := by
  have e : ‖gap (!b) z‖ = 1 := le_antisymm (by unfold gap; trop)
    (norm_topZ.ge.trans (norm_mono topZ_pos.le (side_far h)))
  rw [thick_gap z b, norm_mul, e, mul_one]

lemma side_dist {b z} (h : side b z) (hz : ‖z‖ ≤ 1) :
    ‖gapScale z‖ = ‖z - guideZ b‖ := (side_thick h hz).trans (norm_gap ..)

lemma far_dist {b z} (h : side b z) : topZ ≤ |z - guideZ (!b)| := by
  rw [← abs_gap]
  exact (side_far h).trans (le_abs_self _)

lemma side_of_dist {b z} (l : |z - guideZ b| ≤ topZ) : side b z :=
  (le_abs_self _).trans ((abs_gap ..).trans_le l)

end Turn

lemma norm_K_gap (x : AsymptoticVector3) (b : Bool) :
    ‖K x‖ = ‖x 2 - guideZ b‖ * ‖x 2 - guideZ (!b)‖ := by
  rw [K, Turn.thick_gap _ b, norm_mul, Turn.norm_gap, Turn.norm_gap]

lemma norm_K_gap_of_lt {x : AsymptoticVector3} (b : Bool) (hx : ‖x 2 - guideZ b‖ < 1) :
    ‖K x‖ = ‖x 2 - guideZ b‖ := by
  have g := col_abs_lt topZ_pos.le (hx.trans_eq norm_topZ.symm)
  exact Turn.side_dist (Turn.side_of_dist g.le) (by trop)

lemma exists_norm_K_gap {x : AsymptoticVector3} (hx : ‖K x‖ ≤ 1) :
    ∃ b : Bool, ‖K x‖ = ‖x 2 - guideZ b‖ := by
  obtain ⟨b, h⟩ := Turn.choose_side (x 2)
  exact ⟨b, Turn.side_dist h ((norm_K_unit _).mp hx)⟩

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 X] [NormedSpace 𝓡 Y]
  [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X]

lemma jet_affine (a : Y) (M : X →L[𝓡] Y) {P : Set X} {x : X} {A : ℝ}
    (hx : ‖a + M x‖ ≤ A) (hv : ∀ v ∈ P, ‖M v‖ ≤ A) :
    JetBound P (fun y => a + M y) x A :=
  (JetBound.id_box hx).comp_affine a M fun _ => hv _

end

lemma jet_K {x : AsymptoticVector3} {P : Set AsymptoticVector3} {A : ℝ} (ha : A ≤ 1)
    (hx : ‖K x‖ ≤ A) (hv : ∀ v ∈ P, ‖v 2‖ ≤ A) : JetBound P K x A := by
  let M : AsymptoticVector3 →L[𝓡] 𝓡 := ContinuousLinearMap.proj 2
  have h₁ : JetBound P (fun y => topZ - y 2) x (max A ‖topZ - x 2‖) := by
    simp only [sub_eq_add_neg]
    refine jet_affine topZ (-M) (le_max_right ..) fun v h => ?_
    rw [neg_apply, norm_neg]
    exact (hv v h).trans (le_max_left ..)
  have h₂ : JetBound P (fun y => topZ + y 2) x (max A ‖topZ + x 2‖) :=
    jet_affine topZ M (le_max_right ..) fun v h => (hv v h).trans (le_max_left ..)
  refine (h₁.mul h₂).mono ?_
  unfold K gapScale at hx
  trop

@[fun_prop] lemma regular_K : Regular K := by unfold Regular K gapScale; fun_prop

/-! ## The gauge -/
namespace Shape

lemma gauge_eq_one {s : Shape} (h : s.m = 1) (x) : s.gauge x = 1 := by
  simp [gauge, h]

lemma norm_gauge' (s : Shape) (x : AsymptoticVector3) :
    ‖s.gauge x‖ = max ‖s.m‖ (‖1 - s.m‖ * ‖K x‖) := by
  unfold gauge
  rw [norm_csqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    norm_add_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  trop

/-- Nearly internal even for varying shape, once we know `m`. -/
lemma niOn_gauge {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
    {s : X → Shape} {f : X → AsymptoticVector3}
    (hm : NearlyInternalOn (fun i => (s i).m) S) (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun i => (s i).gauge (f i)) S := by
  unfold gauge K gapScale
  fun_prop

lemma norm_gauge (s : Shape) {x : AsymptoticVector3} (h : ‖x‖ ≤ 1) :
    ‖s.gauge x‖ = s.height x := by
  rw [norm_gauge', height]
  trop [norm_K_le_one x h]

variable [Params] {s : Shape}
namespace Good

lemma height_pos (hs : s.Good) (x) : 0 < s.height x :=
  lt_of_lt_of_le (norm_pos_iff.mpr hs.m_pos.ne') (le_max_right ..)

lemma height_le (hs : s.Good) {x} (h : ‖x‖ ≤ 1) : s.height x ≤ 1 :=
  max_le (norm_K_le_one x h) hs.m_le

lemma gauge_pos (hs : s.Good) (x) : 0 < s.gauge x :=
  csqrt_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos hs.m_pos _) (sq_nonneg _))

lemma regular_gauge (hs : s.Good) : Regular s.gauge := by
  unfold Regular gauge K gapScale
  exact RegularOn.csqrt (by fun_prop) fun x _ => csqrt_pos.mp (hs.gauge_pos x)

lemma jet_gauge (hs : s.Good) {x : AsymptoticVector3} (h : ‖x‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ s.height x} s.gauge x ‖s.gauge x‖ := by
  have hk := jet_K (x := x) (P := {v | ‖v‖ ≤ s.height x}) (hs.height_le h) (le_max_left ..)
    fun v hv => (norm_le_pi_norm v 2).trans hv
  unfold gauge
  refine JetBound.csqrt (A := s.height x ^ 2) ?_ (csqrt_pos.mp (hs.gauge_pos x)) ?_
  · jets
    unfold height
    trop [hs.m_le]
  · rw [← s.norm_gauge h, ← norm_pow, gauge, sq_csqrt (csqrt_pos.mp (hs.gauge_pos x)).le]

end Good

omit [Params] in
lemma height_stable {x y : AsymptoticVector3} (hx : s.height x ≤ 1)
    (h : ‖y - x‖ < s.height x) : s.height y = s.height x := by
  have hi : ‖x 2‖ ≤ 1 := (norm_K_unit _).mp ((le_max_left ..).trans hx)
  have hj : ‖x 2 - y 2‖ < s.height x := by
    rw [norm_sub_rev]
    exact lt_of_le_of_lt (norm_le_pi_norm (y - x) 2) h
  have := norm_K_sub_left hi (hj.le.trans hx)
  unfold height at *
  trop

end Shape

/-! ## Coordinates -/

section

variable {x y : AsymptoticVector3}

lemma L_nonneg (x : AsymptoticVector3) : 0 ≤ L x := clen_nonneg _
lemma norm_L (x : AsymptoticVector3) : ‖L x‖ = ‖hor x‖ := norm_clen _

lemma L_sq_dot (x : AsymptoticVector3) : L x ^ 2 = hor x ⬝ᵥ hor x := sq_clen _

lemma L_sq (x : AsymptoticVector3) : L x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [L_sq_dot, dotProduct, Fin.sum_univ_two, sq, sq]; rfl

lemma L_area (x : AsymptoticVector3) : L x ^ 2 = 2 * area x := by
  rw [L_sq, area, mul_div_cancel₀ _ two_ne_zero]

lemma shortLen_nonneg (x : AsymptoticVector3) :
    0 ≤ shortLen x := le_min (norm_nonneg _) (norm_nonneg _)
lemma longLen_nonneg (x : AsymptoticVector3) : 0 ≤ longLen x :=
  (norm_nonneg _).trans (le_max_left ..)
lemma shortLen_le (x : AsymptoticVector3) : shortLen x ≤ longLen x :=
  (min_le_left ..).trans (le_max_left ..)

lemma le_norm_len (x : AsymptoticVector3) (i) : shortLen x ≤ ‖len x i‖ := by
  unfold len
  split
  · exact min_le_right ..
  · exact min_le_left ..

lemma hor_S (x v : AsymptoticVector3) : hor (S x v) = L x • hor v :=
  funext fun i => by fin_cases i <;> rfl
lemma hor_Sinv (x v : AsymptoticVector3) : hor (Sinv x v) = (L x)⁻¹ • hor v :=
  funext fun i => by fin_cases i <;> rfl

lemma norm_S (x v : AsymptoticVector3) :
    ‖S x v‖ = max (‖L x‖ * ‖hor v‖) (‖K x‖ * ‖v 2‖) := by
  rw [norm_asymptoticVector3, hor_S, norm_smul, S_apply, len_2, norm_mul]

lemma norm_Sinv (x v : AsymptoticVector3) :
    ‖Sinv x v‖ = max (‖hor v‖ / ‖L x‖) (‖v 2‖ / ‖K x‖) := by
  rw [norm_asymptoticVector3, hor_Sinv, norm_smul, Sinv_apply, len_2, norm_mul]
  simp only [norm_inv, inv_mul_eq_div]

lemma norm_S_le (x : AsymptoticVector3) : ‖S x‖ ≤ longLen x := by
  apply (S x).opNorm_le_bound (longLen_nonneg x)
  intro v
  rw [norm_S, norm_asymptoticVector3 v]
  trop

@[simp] lemma pos_sub_self (x v : AsymptoticVector3) : pos x v - x = S x v := by simp [pos]

lemma pos_apply (x v : AsymptoticVector3) (i) : pos x v i = x i + len x i * v i := rfl

lemma norm_coord (x y : AsymptoticVector3) :
    ‖coord x y‖ = max (‖hor y - hor x‖ / ‖L x‖) (‖y 2 - x 2‖ / ‖K x‖) := by
  rw [coord, norm_Sinv, map_sub]
  rfl

lemma regular_pos (x : AsymptoticVector3) : Regular (pos x) := by
  unfold Regular pos
  fun_prop

lemma regular_coord (x : AsymptoticVector3) : Regular (coord x) := by
  unfold Regular coord
  fun_prop

@[simp] lemma fderiv_pos (x v : AsymptoticVector3) : fderiv 𝓡 (pos x) v = S x :=
  ((S x).hasFDerivAt.const_add x).fderiv

lemma coord_eq (x : AsymptoticVector3) : coord x = fun y => Sinv x y - Sinv x x :=
  funext fun _ => map_sub ..

@[simp] lemma fderiv_coord (x y : AsymptoticVector3) : fderiv 𝓡 (coord x) y = Sinv x := by
  rw [coord_eq]
  exact ((Sinv x).hasFDerivAt.sub_const _).fderiv

@[simp] lemma dirDerivWithin_pos (x u v : AsymptoticVector3) :
    dirDerivWithin univ u (pos x) v = S x u := by simp [dirDerivWithin]

@[simp] lemma dirDerivWithin_coord (x u y : AsymptoticVector3) :
    dirDerivWithin univ u (coord x) y = Sinv x u := by simp [dirDerivWithin]

@[simp] lemma mem_small {v : AsymptoticVector3} : v ∈ small ↔ ‖v‖ < 1 := by simp [small]

@[simp] lemma mem_cell_self (x : AsymptoticVector3) : x ∈ cell x := by simp [cell]

lemma isOpen_cell (x : AsymptoticVector3) : IsOpen (cell x) := by
  apply isOpen_lt
  · unfold coord
    fun_prop
  · fun_prop

namespace Spot

lemma short_pos (hx : Spot x) : 0 < shortLen x :=
  lt_min (norm_pos_iff.mpr hx.horiz.ne') (norm_pos_iff.mpr hx.vert.ne')

lemma long_pos (hx : Spot x) : 0 < longLen x :=
  hx.short_pos.trans_le (shortLen_le _)

lemma guarded (hx : Spot x) : |x 2| < topZ := (K_pos_iff x).mp hx.vert

lemma two_le (hx : Spot x) : ‖x 2‖ ≤ 1 := Turn.inside_n hx.guarded

lemma vert_le (hx : Spot x) : ‖K x‖ ≤ 1 := (norm_K_unit _).mpr hx.two_le

lemma long_le (hx : Spot x) : longLen x ≤ 1 := max_le hx.horiz_le hx.vert_le

lemma short_le (hx : Spot x) : shortLen x ≤ 1 :=
  (shortLen_le _).trans hx.long_le

lemma norm_le (hx : Spot x) : ‖x‖ ≤ 1 := by
  rw [norm_asymptoticVector3, ← norm_L]
  exact max_le hx.horiz_le hx.two_le

lemma norm_Sinv_le (hx : Spot x) : ‖Sinv x‖ ≤ (shortLen x)⁻¹ := by
  apply (Sinv x).opNorm_le_bound (inv_nonneg.mpr hx.short_pos.le)
  intro v
  rw [norm_Sinv, norm_asymptoticVector3 v]
  trop [hx.short_pos]

lemma coord_lt (hx : Spot x) :
    ‖coord x y‖ < 1 ↔ ‖hor y - hor x‖ < ‖L x‖ ∧ ‖y 2 - x 2‖ < ‖K x‖ := by
  rw [norm_coord, max_lt_iff, div_lt_one (norm_pos_iff.mpr hx.horiz.ne'),
    div_lt_one (norm_pos_iff.mpr hx.vert.ne')]

lemma dist_lt (hx : Spot x) (h : y ∈ cell x) : ‖y - x‖ < longLen x := by
  rw [norm_asymptoticVector3, map_sub, Pi.sub_apply]
  obtain ⟨l, k⟩ := hx.coord_lt.mp h
  exact max_lt (l.trans_le (le_max_left ..)) (k.trans_le (le_max_right ..))

lemma dist_one (hx : Spot x) (h : y ∈ cell x) : ‖y - x‖ < 1 :=
  (hx.dist_lt h).trans_le hx.long_le

lemma L_close (hx : Spot x) (h : y ∈ cell x) : ‖L x - L y‖ < ‖L x‖ :=
  um_symm_lt ((norm_clen_sub_le ..).trans_lt (hx.coord_lt.mp h).1)

lemma norm_L_eq (hx : Spot x) (h : y ∈ cell x) : ‖L y‖ = ‖L x‖ :=
  um_eq_of_near (um_symm_lt (hx.L_close h))

private lemma K_close (hx : Spot x) (h : y ∈ cell x) : ‖K x - K y‖ < ‖K x‖ := by
  have hh := (hx.coord_lt.mp h).2
  rw [norm_sub_rev] at hh
  exact (norm_K_sub_left hx.two_le (hh.le.trans hx.vert_le)).trans_lt hh

lemma norm_K_eq (hx : Spot x) (h : y ∈ cell x) : ‖K y‖ = ‖K x‖ :=
  um_eq_of_near (um_symm_lt (hx.K_close h))

lemma of_cell (hx : Spot x) (h : y ∈ cell x) : Spot y where
  horiz := (sub_lt_self_iff _).mp (col_lt hx.horiz.le (hx.L_close h))
  vert := (sub_lt_self_iff _).mp (col_lt hx.vert.le (hx.K_close h))
  horiz_le := (hx.norm_L_eq h).trans_le hx.horiz_le

lemma cell_add (hx : Spot x) (hy : y ∈ cell x) {z} (hz : z ∈ cell y) :
    z ∈ cell x := by
  have h₁ := hx.coord_lt.mp hy
  have h₂ := (hx.of_cell hy).coord_lt.mp hz
  rw [hx.norm_L_eq hy, hx.norm_K_eq hy] at h₂
  exact hx.coord_lt.mpr ⟨um_trans_lt h₂.1 h₁.1, um_trans_lt h₂.2 h₁.2⟩

lemma cell_symm (hx : Spot x) (hy : y ∈ cell x) : x ∈ cell y := by
  apply (hx.of_cell hy).coord_lt.mpr
  rw [norm_sub_rev, norm_sub_rev (x 2), hx.norm_L_eq hy, hx.norm_K_eq hy]
  exact hx.coord_lt.mp hy

lemma mem_cell_of_dist_lt (hx : Spot x) (h : ‖y - x‖ < shortLen x) : y ∈ cell x := by
  apply hx.coord_lt.mpr
  rw [norm_asymptoticVector3, map_sub, Pi.sub_apply] at h
  obtain ⟨l, k⟩ := max_lt_iff.mp h
  exact ⟨l.trans_le (min_le_left ..), k.trans_le (min_le_right ..)⟩

lemma jet_pos (hx : Spot x) {v : AsymptoticVector3}
    (hv : ‖v‖ < 1) : JetBound {w | ‖w‖ ≤ 1} (pos x) v 1 :=
  jet_affine x (S x) (hx.of_cell (hx.pos_mem_cell.mpr hv)).norm_le fun w hw =>
    ((S x).le_opNorm w).trans
      (ProductBound.le_one ((norm_S_le x).trans hx.long_le) (norm_nonneg _) hw)

end Spot

lemma jet_hor_pos (x : AsymptoticVector3) {v} (hv : ‖v‖ < 1) :
    JetBound {v | ‖v‖ ≤ 1} (fun w => hor (pos x w)) v ‖L x‖ := by
  simp only [pos, map_add, hor_S]
  have j := (JetBound.id_box hv.le).clm_same opNorm_hor_le
  exact ((JetBound.const _).add ((JetBound.const (L x)).smul j)).mono (by trop [norm_L x])

@[simp] lemma L_act (g : O2) (x) : L (g.act x) = L x := by
  simp [L, clen]

/-! ## Stability and packing -/

variable [Params]
namespace Shape.Good

variable {s : Shape}

lemma mark_cell (hs : s.Good) (hx : s.mark x) (hy : y ∈ cell x) : s.mark y :=
  (hs.box hx).pos_coord y ▸ hs.full hx hy

lemma norm_le (hs : s.Good) (hx : s.mark x) : ‖x‖ ≤ 1 := (hs.box hx).norm_le

lemma guarded (hs : s.Good) (hx : s.mark x) : |x 2| < topZ :=
  (hs.box hx).guarded

lemma cap_cell (hs : s.Good) (hx : s.mark x) (hy : y ∈ cell x) :
    s.cap y ↔ s.cap x :=
  (hs.star hx (hs.mark_cell hx hy) ((hs.box hx).dist_lt hy)).2.2

lemma cap_pos (hs : s.Good) (hx : s.mark x) {v} (hv : ‖v‖ < 1) :
    s.cap (pos x v) ↔ s.cap x :=
  hs.cap_cell hx ((hs.box hx).pos_mem_cell.mpr hv)

lemma short_ge (hs : s.Good) (hx : s.mark x) : de (-120) ≤ shortLen x := by
  -- avoid exponent separation: consistency of the shape bounds
  have h := (hs.L_ge hx).trans (hs.box hx).horiz_le
  trop [h, hs.L_ge hx, hs.K_ge hx]

lemma mark_of_dist_lt (hs : s.Good) (hx : s.mark x) (hy : ‖y - x‖ < de (-120)) :
    s.mark y :=
  hs.mark_cell hx ((hs.box hx).mem_cell_of_dist_lt (hy.trans_le (hs.short_ge hx)))

lemma open_mark (hs : s.Good) : IsOpen {x | s.mark x} :=
  isOpen_iff_forall_mem_open.mpr fun x hx =>
    ⟨cell x, fun _ => hs.mark_cell hx, isOpen_cell _, mem_cell_self _⟩

lemma open_unmark (hs : s.Good) : IsOpen {x | ¬s.mark x} := by
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨de (-120), Real.exp_pos _, fun y hy h => hx (hs.mark_of_dist_lt h ?_)⟩
  rwa [← dist_eq_norm_sub, dist_comm]

/-- A version of the local packing bound. The isolation hypothesis on
lengths suffices even though the neighborhood is isotropic. -/
lemma orbit (hs : s.Good) (hx : s.mark x) (hy : s.mark y) (g : O2)
    (h : ‖g.act y - x‖ < longLen x) :
    ‖L y‖ = ‖L x‖ ∧ ‖K y‖ = ‖K x‖ ∧ (s.cap y ↔ s.cap x) ∧ ‖coord x y‖ ≤ 1 := by
  have e := hs.star hx (hs.equiv hy g) h
  rw [L_act, K_act, hs.cap_equiv hy g] at e
  obtain ⟨hl, hk, c⟩ := e
  refine ⟨hl, hk, c, ?_⟩
  have d : ‖y 2 - x 2‖ < 1 :=
    (norm_le_pi_norm (g.act y - x) 2).trans_lt (h.trans_le (hs.box hx).long_le)
  have k : ‖y 2 - x 2‖ ≤ ‖K x‖ := by
    rcases (hs.box hx).vert_le.eq_or_lt with h1 | h1
    · exact h1.symm ▸ d.le
    obtain ⟨b, hb⟩ := exists_norm_K_gap h1.le
    have gy := norm_K_gap_of_lt b (um_trans_lt d (hb.symm.trans_lt h1))
    exact um_trans' (gy.symm.trans hk).le hb.symm.le
  rw [norm_coord]
  trop [k, hl, norm_L x, norm_L y]

end Shape.Good

end

/-! ## Horizontal size at entrance -/

namespace Turn

namespace Good

variable {T : Turn} (h : T.Good)
include h

lemma rp : 0 < T.R := zero_lt_one.trans_le h.one_le
lemma rn : ‖T.R‖ = 1 := by ctrop (mode := fine) [h.one_le, h.limited]
lemma hn : ‖T.h‖ = 1 := by
  ctrop (mode := fine) [h.h_arch, h.h_pos,
    show T.h ≤ 1 from h.h_le.trans (by norm_num)]
lemma radius_one : 1 ≤ T.radius := by
  unfold radius; linarith only [h.one_le]

lemma radius_pos : 0 < T.radius := zero_lt_one.trans_le h.radius_one
lemma radius_arch : T.radius ≼ₐ 1 := by unfold radius; ctrop [h.limited]
lemma radius_n : ‖T.radius‖ = 1 := by unfold radius; trop [h.rn]
lemma radius_sq_one : 1 ≤ T.radius ^ 2 := one_le_pow₀ h.radius_one

lemma radius_sq : T.radius ≤ T.radius ^ 2 :=
  le_self_pow₀ h.radius_one (by decide)

end Good

variable [Params]

/-- Sizing through the horizontal stretches: radius order one,
and a floor on the gap. -/
structure Seat (T : Turn) (x : AsymptoticVector3) : Prop extends Spot x where
  lower : (10 * T.R)⁻¹ ≤ L x
  upper : L x ≤ 10 * T.R
  unit : ‖L x‖ = 1
  K_ge : de (-120) ≤ ‖K x‖

namespace Good

variable {T : Turn} (h : T.Good)
include h

lemma seat_of_bounds (y : AsymptoticVector3) (l : T.R⁻¹ / 2 ≤ area y) (u : area y ≤ 2 * T.R)
    (iy : |y 2| < topZ) (k : de (-120) ≤ ‖K y‖) : T.Seat y := by
  have lp := L_nonneg y
  have rp := h.rp
  have r2 : T.R ≤ T.R ^ 2 := le_self_pow₀ h.one_le (by decide)
  have a : (10 * T.R)⁻¹ ≤ L y := by
    apply le_of_sq_le_sq _ lp
    rw [L_area, inv_pow, mul_pow]
    exact le_trans (inv_anti₀ rp (by linarith only [r2, rp])) (by linarith)
  have b : L y ≤ 10 * T.R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [L_area, mul_pow]
    linarith
  have m : ‖L y‖ = 1 := by ctrop (mode := fine) [a, b, rp, h.rn]
  exact ⟨⟨lt_of_lt_of_le (by positivity) a, (K_pos_iff y).mpr iy, m.le⟩, a, b, m, k⟩

end Good

namespace Bend

variable {T : Turn} {x : AsymptoticVector3} {da dz : 𝓡} (m : T.Bend (area x) (x 2) da dz)
include m

omit [Params] in
lemma norm_gap (b) : ‖gap b (x 2)‖ = 1 := by
  have l := m.depth b
  unfold gap at *
  ctrop (mode := fine) [inside_n m.inside, l, norm_inward b]

omit [Params] in
lemma norm_K : ‖K x‖ = 1 := by
  change ‖gapScale (x 2)‖ = _
  rw [thick_gap _ true, norm_mul, m.norm_gap, m.norm_gap, one_mul]

end Bend

lemma Seat.long {T : Turn} {x} (s : T.Seat x) : longLen x = 1 := by
  rw [longLen, s.unit, max_eq_left s.vert_le]

lemma Seat.bound {T : Turn} {x} (s : T.Seat x) (h : T.Good) :
    L x ≤ T.radius / 100 := by
  unfold radius
  linarith only [h.one_le, s.upper]

lemma Good.entry_seat [FarApart] {T : Turn} (h : T.Good)
    {x : AsymptoticVector3} {da dz : 𝓡} (m : T.Bend (area x) (x 2) da dz) :
    T.Seat x :=
  h.seat_of_bounds x ((half_le_self (inv_pos.mpr h.rp).le).trans m.lower)
    (m.upper.trans (by linarith only [h.rp])) m.inside (by trop [m.norm_K])

end Turn

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
