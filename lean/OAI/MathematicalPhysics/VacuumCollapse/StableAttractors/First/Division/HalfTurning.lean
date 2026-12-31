module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.HalfScalarSlot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Fast angle and its shear cancellation

Part of angular division.

Work on a triple-root cone patch. Orienting each root to the future,
we consider two directions:
the spatial normalized covector and the root frequency normalized by its
height. We will use the spatial one in the fast angle, because it does not
depend on the metric (and is thus allowed even in a fast test). The two
directions are interchangeable over this angle.

* `optic` = spatial unit direction. `turn` = difference (slot 1 vs 2).
* `tip` and `front` = root frequencies normalized respectively
  by spatial length and height.
* `chord` and `opening` = lifts of differences of these,
  scaled to unit size on the fast angle piece where `turn` = O(θ).
* `tangent`: the shear field admits the required lift.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division

set_option autoImplicit false

open Semi Parametrix
open Filter Topology
open Torus hiding Slow D
open scoped Accelerate
attribute [local instance] Run.curr
set_option synthInstance.maxSize 512 -- for the finite product spaces

variable [Run]

variable {b : Board}

def Board.pair (b : Board) [Cur] (z : Desk) : X 4 →ₗ[ℝ] X 4 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (b.metric z).inv.bil
    (fun _ _ _ => Mat.bil_add_left ..) (fun _ _ _ => Mat.bil_smul_left ..)
    (fun _ _ _ => Mat.bil_add_right ..) (fun _ _ _ => Mat.bil_smul_right ..)

namespace Cone
open scoped Dominance Est
variable (c : Cone b)

def distance (i : Port) (z : Desk) := len (c.ζ i z).tail

def optic (i : Port) (z : Desk) := (c.distance i z)⁻¹ • (c.ζ i z).tail

def turn (z : Desk) := c.optic 1 z - c.optic 2 z

section
variable [Cur]

def tip (i : Port) (z : Desk) := (c.distance i z)⁻¹ • c.w i z

def peak (i : Port) (z : Desk) := b.pair z τ (c.w i z)

def beat (i : Port) (z : Desk) := b.pair z τ (c.tip i z)

def front (i : Port) (z : Desk) := (c.peak i z)⁻¹ • c.w i z

/-- Lift given by orthogonality to sum of two tips. -/
def chord (q : Lift) : X 4 :=
  X.cons 0 q.2 -
    (b.pair q.1 (X.cons 0 q.2) (c.tip 1 q.1 + c.tip 2 q.1) /
      (c.beat 1 q.1 + c.beat 2 q.1)) • τ

/-- Lift via difference of fractions from chord; still of height zero. -/
def opening (q : Lift) : X 4 :=
  (c.beat 1 q.1)⁻¹ • (c.chord q - b.pair q.1 τ (c.chord q) • c.front 2 q.1)

lemma tip_tail (i : Port) (z : Desk) : (c.tip i z).tail = c.optic i z :=
  congrArg ((c.distance i z)⁻¹ • ·) (root_tail ..)

lemma peak_eq (i : Port) (z : Desk) :
    c.peak i z = speed (b.metric z) (c.ζ i z) :=
  Mat.bil_axis_left ..

lemma beat_eq (i : Port) (z : Desk) :
    c.beat i z = (c.distance i z)⁻¹ * c.peak i z := by
  rw [beat, tip, map_smul]
  rfl

namespace Lit
variable {c} {z : Desk} (h : c.Lit z)
include h

lemma temp : Temporal (b.metric z) := (h.chart 0).temp

lemma symm (x y : X 4) : b.pair z x y = b.pair z y x :=
  h.temp.isMetric.inv.symm.bil x y

variable (i : Port)

lemma distance_pos : 0 < c.distance i z := len_pos.mpr (h.chart i).tail

lemma optic_unit : len (c.optic i z) = 1 := len_ang (h.chart i).tail

lemma turn_le : len (c.turn z) ≤ 2 :=
  (len_sub_le ..).trans (by rw [h.optic_unit, h.optic_unit]; norm_num)

lemma peak_pos : 0 < c.peak i z := by
  rw [peak_eq]
  exact (h.chart i).speed_pos

lemma beat_pos : 0 < c.beat i z := by
  rw [beat_eq]
  exact mul_pos (inv_pos.mpr (h.distance_pos i)) (h.peak_pos i)

lemma null : b.pair z (c.w i z) (c.w i z) = 0 := (h.chart i).char.null

lemma tip_null : b.pair z (c.tip i z) (c.tip i z) = 0 := by
  simp [tip, h.null]

lemma front_null : b.pair z (c.front i z) (c.front i z) = 0 := by
  simp [front, h.null]

lemma front_peak : b.pair z τ (c.front i z) = 1 := by
  rw [front, map_smul]
  exact inv_mul_cancel₀ (h.peak_pos i).ne'

lemma front_w : c.peak i z • c.front i z = c.w i z :=
  smul_inv_smul₀ (h.peak_pos i).ne' _

lemma front_tip : c.beat i z • c.front i z = c.tip i z := by
  rw [beat_eq, mul_smul, h.front_w]; rfl

lemma front_tail : (c.front i z).tail = (c.beat i z)⁻¹ • c.optic i z := by
  rw [← tip_tail, ← h.front_tip]
  exact (inv_smul_smul₀ (h.beat_pos i).ne' _).symm

lemma opening_peak (w : X 3) : b.pair z τ (c.opening (z, w)) = 0 := by
  simp [opening, h.front_peak]

lemma chord_eq (r : ℝ) :
    c.chord (z, r • c.turn z) = r • (c.tip 1 z - c.tip 2 z) := by
  let v := r • (c.tip 1 z - c.tip 2 z)
  have hv : v.tail = r • c.turn z :=
    congrArg₂ (fun a b => r • (a - b)) (tip_tail ..) (tip_tail ..)
  have he : X.cons 0 (r • c.turn z) = v - v 0 • τ := by
    rw [← hv]
    funext k
    cases k using Fin.cases <;> simp [X.tail, axis_apply]
  have hp : b.pair z v (c.tip 1 z + c.tip 2 z) = 0 := by
    simp [v, h.tip_null, h.symm (c.tip 1 z)]
  dsimp only [chord]
  rw [he, map_sub, LinearMap.sub_apply, hp, map_smul, LinearMap.smul_apply, map_add,
    smul_eq_mul]
  change v - _ - ((0 - v 0 * (c.beat 1 z + c.beat 2 z)) / _) • _ = v
  rw [zero_sub, neg_div, mul_div_cancel_right₀ _ (add_pos (h.beat_pos _) (h.beat_pos _)).ne']
  module

lemma opening_eq (r : ℝ) :
    c.opening (z, r • c.turn z) = r • (c.front 1 z - c.front 2 z) := by
  dsimp only [opening]
  rw [h.chord_eq, map_smul, map_sub, smul_eq_mul]
  change _ • (_ - (r * (c.beat 1 z - c.beat 2 z)) • _) = _
  rw [← h.front_tip, ← h.front_tip, inv_smul_eq_iff₀ (h.beat_pos 1).ne']
  module

end Lit
end

/-! ### Symbol estimates -/

section
variable {z : ℋ Desk} (hz : Terrain True z) (i : Port)
include hz

lemma tail_f : Fresh z (fun y => (c.ζ i y).tail) :=
  (hz.lens b (c.signs i) i).cov.tail

lemma distance_mag : N.Mag 0 (c.distance i z) := by
  have h := (hz.tail trivial i).len
  change N.Mag 0 (len (sign (c.signs i) • (freqAt i z.2).tail))
  cases c.signs i <;> simpa [sign]

lemma inv_distance_f : Fresh z (fun y => (c.distance i y)⁻¹) := by
  have hm : N.Mag 0 (len (c.ζ i z).tail) := c.distance_mag hz i
  refine ((c.tail_f hz i).thenDo (k := len) ?_).inv hm.2
  apply ((N.g.sym_lenX (hm.2.ne_zero.mono fun h => len_ne_zero.mp h)).mono
    (Scale.Bd.zero_iff.mp hm.1)).cost
  intro j
  dominance only [hm]

lemma optic_f : Fresh z (c.optic i) :=
  (c.inv_distance_f hz i).smul (c.tail_f hz i)

end

lemma w_f (i : Port) : c.Paint (c.w i) := fun _ hz => (c.eastern hz i).root_f

lemma tip_f (i : Port) : c.Paint (c.tip i) := fun z hz =>
  (c.inv_distance_f (c.terrain hz) i).smul (c.w_f i z hz)

lemma peak_f (i : Port) : c.Paint (c.peak i) := by
  intro z hz
  change Fresh z (fun y => c.peak i y)
  simp only [peak_eq]
  exact (c.eastern hz i).speed_f

lemma beat_f (i : Port) : c.Paint (c.beat i) := by
  intro z hz
  change Fresh z (fun y => c.beat i y)
  simp only [beat_eq]
  exact (c.inv_distance_f (c.terrain hz) i).mul (c.peak_f i z hz)

lemma peak_lo {z : ℋ Desk} (hz : Live z c.mask) (i : Port) :
    N.Lo 0 (c.peak i z) := by
  simp only [peak_eq]
  exact (c.eastern hz i).speed_lo

lemma beat_lo {z : ℋ Desk} (hz : Live z c.mask) (i : Port) :
    N.Lo 0 (c.beat i z) := by
  simp only [beat_eq]
  dominance only [c.peak_lo hz i, c.distance_mag (c.terrain hz) i]

lemma lo_sum {a b : ℋ ℝ} (ha : N.Lo 0 a) (h : Ev (0 ≤ a ∧ 0 ≤ b)) :
    N.Lo 0 (a + b) := by
  apply ha.mono_left
  evt [h]
  rw [Real.norm_of_nonneg h.1, Real.norm_of_nonneg (add_nonneg h.1 h.2)]
  exact le_add_of_nonneg_right h.2

lemma front_f (i : Port) : c.Paint (c.front i) := by
  intro z hz
  unfold front
  exact ((c.peak_f i z hz).inv (c.peak_lo hz i)).smul (c.w_f i z hz)

lemma inverse_f : c.Paint (fun z => (b.metric z).inv) :=
  fun _ hz => (c.eastern hz 0).inv

namespace Surface
variable {c} {q : ℋ Lift} (h : c.Surface q)
include h

lemma variable_f : Fresh q (fun y => y.2) :=
  (Fresh.id h.soft).snd

lemma pair_f {x y : ℋ (Lift → X 4)} (hx : Fresh q x) (hy : Fresh q y) :
    Fresh q (fun z => b.pair z.1 (x z) (y z)) := by
  change Fresh q (fun z => (b.metric z.1).inv.bil (x z) (y z))
  unfold Mat.bil
  est [h.paint c.inverse_f]

lemma chord_f : Fresh q c.chord := by
  have he : Fresh q (fun y => X.cons 0 y.2) :=
    ((Fresh.fixed (0 : ℝ)).pair h.variable_f).clm
      (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  have hsum := (h.paint (c.tip_f 1)).add (h.paint (c.tip_f 2))
  unfold chord
  est [h.pair_f he hsum, h.paint (c.beat_f 1), h.paint (c.beat_f 2)]
  exact lo_sum (c.beat_lo h.base 1)
    ((c.lit h.base).mono fun hy => ⟨(hy.beat_pos 1).le, (hy.beat_pos 2).le⟩)

lemma opening_f : Fresh q c.opening := by
  unfold opening
  est [h.paint (c.beat_f 1), c.beat_lo h.base 1, h.chord_f,
    h.pair_f (.fixed τ) h.chord_f, h.paint (c.front_f 2)]

end Surface

/-! ### Shear cancellation

Compute a base antiderivative here in the elementary sense:
the shear has an index for the base derivative; for each such index,
we find a good coefficient whose derivative yields that summand.
-/

def project (i : Port) (z : Desk) (v : X 4) :=
  v.tail - (c.optic i z ⬝ᵥ v.tail) • c.optic i z

def projectDiff (v : X 4) (q : Lift) :=
  -((q.2 ⬝ᵥ v.tail) • c.optic 1 q.1 +
    (c.optic 2 q.1 ⬝ᵥ v.tail) • q.2)

/-- Primitive for tangency estimate. Take projected vector times negative
time component of tip. Divide its jump by the angle scale, using
the lifted chord and projector difference. -/
def primitive [Cur] (v : X 4) (q : Lift) :=
  -(c.chord q 0 • c.project 1 q.1 v + c.tip 2 q.1 0 • c.projectDiff v q)

lemma Surface.primitive_f {c : Cone b} {q : ℋ Lift} (h : c.Surface q) (v : X 4) :
    Fresh q (c.primitive v) := by
  have ho (i : Port) : Fresh q (fun y => c.optic i y.1) :=
    h.paint fun _ hz => c.optic_f (c.terrain hz) i
  unfold primitive project projectDiff
  est [ho 1, ho 2, h.variable_f, h.chord_f, h.paint (c.tip_f 2)]

lemma projectDiff_eq (z : Desk) (r : ℝ) (v : X 4) :
    c.projectDiff v (z, r • c.turn z) = r • (c.project 1 z v - c.project 2 z v) := by
  simp only [projectDiff, turn, smul_dotProduct, sub_dotProduct, project, smul_eq_mul]
  module

def tangentVec (i : Port) (z : Desk) (v : X 4) :=
  ((c.distance i z)⁻¹ * c.σ i) • c.project i z v

namespace Lit
variable [Cur] {c} {z : Desk} (h : c.Lit z)
include h

lemma optic_deriv (i j : Port) (v : X 4) :
    DifferentiableAt ℝ (c.optic i) z ∧
    fderiv ℝ (c.optic i) z (shove j v) = if i = j then c.tangentVec i z v else 0 := by
  let L := (X.tailL 3).comp (c.σ i • freqAtL i)
  have he : L (shove j v) = if i = j then c.σ i • v.tail else 0 := by
    rw [shove_eq]
    change c.σ i • (freqAt i (move j v)).tail = _
    funext k
    by_cases he : i = j <;> simp [X.tail, freqAt, move, he]
  have hn : L z ≠ 0 := (h.chart i).tail
  have hd := (differentiableAt_ang hn).hasFDerivAt.comp z L.hasFDerivAt
  refine ⟨hd.differentiableAt, (DFunLike.congr_fun hd.fderiv _).trans ?_⟩
  rw [ContinuousLinearMap.comp_apply, he]
  split
  · rw [map_smul, fderiv_ang hn, tangentVec, mul_smul,
      smul_comm (c.σ i)]
    rfl
  · rw [map_zero]

lemma sweep (d : Port → ℝ) (v : X 4) :
    ∑ i, d i • fderiv ℝ c.turn z (shove i v) =
      d 1 • c.tangentVec 1 z v - d 2 • c.tangentVec 2 z v := by
  rw [show c.turn = c.optic 1 - c.optic 2 from rfl,
    fderiv_sub (h.optic_deriv 1 0 v).1 (h.optic_deriv 2 0 v).1]
  simp [fun i j => (h.optic_deriv i j v).2, smul_sub, Finset.sum_sub_distrib]

omit h in
lemma drift_eq (c : Cone b) (z : Desk) (i : Port) (v : X 4) :
    (c.slip i z - freqAt i z.2 0) • c.tangentVec i z v =
      -(c.tip i z 0 • c.project i z v) := by
  have he := congrFun (c.root_slip i z) 0
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, axis_apply, ↓reduceIte, mul_one] at he
  simp only [tangentVec, tip, Pi.smul_apply, smul_eq_mul, smul_smul]
  rw [← neg_sub, ← he, ← neg_smul]
  congr 1
  linear_combination - c.w i z 0 * (c.distance i z)⁻¹ * c.σ_sq i

lemma primitive_eq (r : ℝ) (v : X 4) :
    c.primitive v (z, r • c.turn z) =
      r • ((c.slip 1 z - freqAt 1 z.2 0) • c.tangentVec 1 z v -
        (c.slip 2 z - freqAt 2 z.2 0) • c.tangentVec 2 z v) := by
  rw [drift_eq, drift_eq, primitive, h.chord_eq, projectDiff_eq]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  module

end Lit

lemma primitive_deriv [Cur] {z : Desk} (h : ∀ᶠ y in 𝓝 z, c.Lit y)
    (r : ℝ) (v : X 4) (hd : DifferentiableAt ℝ (c.primitive v) (z, r • c.turn z))
    (h₁ : DifferentiableAt ℝ (c.slip 1) z) (h₂ : DifferentiableAt ℝ (c.slip 2) z)
    (n : D) :
    r • (∑ i, pd (.inl n) (c.slip i) z • fderiv ℝ c.turn z (shove i v)) =
      pd (.inl (.inl n)) (c.primitive v) (z, r • c.turn z) := by
  have hz := (hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk
    (hasFDerivAt_const z.2 z.1)
  have hl := hd.hasFDerivAt.comp z.1 (hz.prodMk (hasFDerivAt_const (r • c.turn z) z.1))
  let L (i : Port) := (ContinuousLinearMap.id ℝ ℝ).smulRight (c.tangentVec i z v)
  have hterm (i : Port) (hi : DifferentiableAt ℝ (c.slip i) z) :=
    (L i).hasFDerivAt.comp z.1 ((hi.hasFDerivAt.comp z.1 hz).sub_const (freqAt i z.2 0))
  have hr := ((hterm 1 h₁).sub (hterm 2 h₂)).const_smul r
  rw [h.self_of_nhds.sweep]
  exact DFunLike.congr_fun
    ((hr.congr_of_eventuallyEq ((hz.continuousAt.eventually h).mono
      fun _ hy => hy.primitive_eq r v)).unique hl)
    (axis (X 4) n)

lemma tangent {θ : ℋ ℝ} (hs : Soft θ) (hl : N.Lo (-(low b.p)/2) θ) :
    c.Tangent c.turn θ := by
  refine ⟨⟨hs, hl, fun _ hz => (c.optic_f hz 1).sub (c.optic_f hz 2), ?_⟩,
    fun q => ∑ n : D, pd (Sum.inl (Sum.inl n)) (c.primitive (axis (X 4) n)) q,
    fun _ hq => Fresh.sum _ fun n =>
      (hq.primitive_f (axis (X 4) n)).word [.inl (.inl n)], ?_⟩
  · let d (i : Port) (x : X 3) := (len (c.σ i • x))⁻¹ • c.σ i • x
    exact Ev.all ⟨d 1, -d 2, fun _ => sub_eq_add_neg ..⟩
  intro z h
  have hz := h.base
  have hd : Ev (∀ n, DifferentiableAt ℝ (c.primitive (axis (X 4) n))
      (z, θ⁻¹ • c.turn z)) :=
    eventually_all.mpr fun n => (h.primitive_f (axis (X 4) n)).uc.diff le_top
  evt [hd, c.region hz, (c.slip_f 1 z hz).uc.diff le_top, (c.slip_f 2 z hz).uc.diff le_top]
    with hd hr h₁ h₂
  rw [shear, Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ => c.primitive_deriv hr _ _ (hd n) h₁ h₂ n

end Cone

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division
