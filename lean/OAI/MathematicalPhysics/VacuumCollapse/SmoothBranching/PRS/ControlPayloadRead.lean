module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathWayData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Foundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WKB
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorProjection

/-!
# Phase readings in the pinned macro solve

Through-focus WKB expansion of PRS III.E. We need to read an increment
of the slow metric field on each incoming segment all the way to the
vertex (possibly even for fields singular on a timelike axis).

Here we give conventions and linearity at the chamber scale. Metric
increments are in the reduced code; `Signal.receive` includes conversion
to the actual metric variation. Readings vary the incoming phase in
**proper-time** units. Fast phases at each vertex packet use zoom units
instead, so for their increments we divide readings by the packet's
zoom length.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Way

open Filter Set Stab.Laser Stab.Laser.Ray EAlg Ultra MeasureTheory
open scoped FastInstances Topology ContDiff

variable (W : Way) (i : UnitID)

/-- Integrand for the forced phase increment, on the incoming leg. -/
def rate (w : V 4 → Ten ℝ) (l : Label) (t : ℝ) : ℝ :=
  let z := W.sky i.origin i l t
  Signal.receive (W.met i.origin) z ⬝ᵥ w z.1

/-- Phase increment along a segment. -/
def read (w : V 4 → Ten ℝ) (l : Label) (a b : ℝ) :=
  ∫ t in a..b, W.rate i w l t

def Edible (w : V 4 → Ten ℝ) (l : Label) (a b : ℝ) : Prop :=
  IntervalIntegrable (W.rate i w l) volume a b

/-- Incoming increment from an exterior section near the rim. -/
def long (w : V 4 → Ten ℝ) (l : Label) :=
  W.read i w l (W.kick i.origin i) (W.clock i l.1)

/-- Incoming increment from the local seam. -/
def short (w : V 4 → Ten ℝ) (l : Label) :=
  W.read i w l (W.seam i .back) (W.clock i l.1)

/-- Local singular subtraction. In the vertex chart, this field is of
polylog size on approach to the axis. -/
structure Pole (W : Hy Way) (i : Hy UnitID) (β : Budget)
    (p : Hy (V 4 → Ten ℝ)) : Prop where
  axis : Polar.Axis β (15 * L) (p ∘ W.chart i)
  support : Ev (Function.support p ⊆ W.hole i)
  tiny (x : Hy (V 4)) : Ev (p x ≠ 0) → Near (𝓝 0) (W.loc i x)
  smooth : Ev (∀ ξ, Polar.punct (15 * L) ξ → ContDiffAt ℝ ∞ p (W.chart i ξ))
  edible : Ev (∀ l ∈ W.labels i, W.Edible i p l (W.seam i .back) (W.clock i l.1))

lemma rate_zero (l t) : W.rate i 0 l t = 0 := by
  simp only [rate, Pi.zero_apply, dotProduct_zero]

lemma rate_add (w v : V 4 → Ten ℝ) (l t) :
    W.rate i (w + v) l t = W.rate i w l t + W.rate i v l t := by
  simp only [rate, Pi.add_apply, dotProduct_add]

lemma rate_smul (c : ℝ) (w : V 4 → Ten ℝ) (l t) :
    W.rate i (c • w) l t = c * W.rate i w l t := by
  simp only [rate, Pi.smul_apply, dotProduct_smul, smul_eq_mul]

lemma Edible.zero (l a b) : W.Edible i 0 l a b := by
  unfold Edible
  rw [show W.rate i 0 l = fun _ => 0 from funext fun t => W.rate_zero i l t]
  exact intervalIntegrable_const

lemma read_zero (l a b) : W.read i 0 l a b = 0 := by
  simp only [read, rate_zero, intervalIntegral.integral_zero]

lemma read_smul (c : ℝ) (w : V 4 → Ten ℝ) (l a b) :
    W.read i (c • w) l a b = c * W.read i w l a b := by
  simp only [read, rate_smul, intervalIntegral.integral_const_mul]

variable {W i} {w v : V 4 → Ten ℝ} {l : Label} {a b c : ℝ}

lemma rate_congr {t}
    (h : w (W.sky i.origin i l t).1 = v (W.sky i.origin i l t).1) :
    W.rate i w l t = W.rate i v l t := by simp only [rate, h]

lemma Edible.smul (hw : W.Edible i w l a b) (c : ℝ) : W.Edible i (c • w) l a b := by
  unfold Edible
  rw [show W.rate i (c • w) l = _ from funext (W.rate_smul i c w l)]
  exact IntervalIntegrable.const_mul hw c

lemma Edible.add (hw : W.Edible i w l a b) (hv : W.Edible i v l a b) :
    W.Edible i (w + v) l a b := by
  unfold Edible
  rw [show W.rate i (w + v) l = _ from funext (W.rate_add i w v l)]
  exact IntervalIntegrable.add hw hv

lemma read_add (hw : W.Edible i w l a b) (hv : W.Edible i v l a b) :
    W.read i (w + v) l a b = W.read i w l a b + W.read i v l a b := by
  simp only [read, rate_add]
  exact intervalIntegral.integral_add hw hv

lemma rate_sum {ι : Type} (s : Finset ι) (f : ι → V 4 → Ten ℝ) (t : ℝ) :
    W.rate i (∑ j ∈ s, f j) l t = ∑ j ∈ s, W.rate i (f j) l t := by
  rw [rate, Finset.sum_apply, dotProduct_sum]
  rfl

lemma Edible.sum {ι : Type} {s : Finset ι} {f : ι → V 4 → Ten ℝ}
    (hf : ∀ j ∈ s, W.Edible i (f j) l a b) :
    W.Edible i (∑ j ∈ s, f j) l a b := by
  unfold Edible
  have e : W.rate i (∑ j ∈ s, f j) l = ∑ j ∈ s, W.rate i (f j) l := by
    funext t; rw [Finset.sum_apply, rate_sum]
  rw [e]
  exact IntervalIntegrable.sum s hf

lemma read_sum {ι : Type} {s : Finset ι} {f : ι → V 4 → Ten ℝ}
    (hf : ∀ j ∈ s, W.Edible i (f j) l a b) :
    W.read i (∑ j ∈ s, f j) l a b = ∑ j ∈ s, W.read i (f j) l a b := by
  simp only [read, rate_sum]
  exact intervalIntegral.integral_finsetSum hf

lemma Edible.trans (h : W.Edible i w l a b) (h' : W.Edible i w l b c) :
    W.Edible i w l a c :=
  IntervalIntegrable.trans h h'

lemma read_trans (h : W.Edible i w l a b) (h' : W.Edible i w l b c) :
    W.read i w l a b + W.read i w l b c = W.read i w l a c :=
  intervalIntegral.integral_add_adjacent_intervals h h'

private lemma ae_rate
    (he : ∀ t ∈ uIoo a b, w (W.sky i.origin i l t).1 = v (W.sky i.origin i l t).1) :
    ∀ᵐ t ∂volume, t ∈ uIoc a b → W.rate i w l t = W.rate i v l t := by
  filter_upwards [Measure.ae_ne volume (max a b)] with t hne ht
  exact rate_congr (he t ⟨ht.1, ht.2.lt_of_ne hne⟩)

lemma Edible.congr (hw : W.Edible i w l a b)
    (he : ∀ t ∈ uIoo a b, w (W.sky i.origin i l t).1 = v (W.sky i.origin i l t).1) :
    W.Edible i v l a b :=
  IntervalIntegrable.congr_ae hw ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_rate he))

lemma read_congr
    (he : ∀ t ∈ uIoo a b, w (W.sky i.origin i l t).1 = v (W.sky i.origin i l t).1) :
    W.read i w l a b = W.read i v l a b :=
  intervalIntegral.integral_congr_ae (ae_rate he)

end Way
end

namespace Control.Payload
open scoped VacuumCollapse.Extensions.Matrix

open Matrix Stab.Port EAlg EAlg.Reduced WJ
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Hamiltonian variation at a chamber point

Compare `Stab.Laser.GlobalK.Key.Core.rhs_eq`. We isolate a metric form
of the ratio on any null covector; this facilitates changing frames
between chamber and zoom.
-/

private lemma src_tensor (x : V 4) (y : Ten ℝ) :
    dualTen (vecMulVec x x) ⬝ᵥ y = bil (mat y) x x := by
  rw [dualTen_dot]
  simp only [bil, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (mul_assoc (x i) (x j) _).trans (congrArg _ (mul_comm ..))

lemma receive_physical (g : Bichar.Met) (z : Sky) (w : Ten ℝ) :
    Signal.receive g z ⬝ᵥ w =
      let v := z.nullVec g
      let h := fderiv ℝ decode (encode (g z.1)) w;
      -(2 * v 0)⁻¹ * bil h v v := by
  simp only [Signal.receive, Sky.src, neg_dotProduct, smul_dotProduct, ← dot_mv, src_tensor,
    fderiv_decode, smul_bil, smul_eq_mul, neg_mul]
  rw [mul_left_comm]

lemma ratio_physical (P : LC SymIx ℝ) {u : Ten ℝ} {k : V 4} (hu : Good u)
    (hP : P.a = psym u) (hnull : bil (decode u)⁻¹ k k = 0) (w : Ten ℝ) :
    symb (fderiv ℝ psym u w) k / P.tc k =
      let v := -((decode u)⁻¹ *ᵥ k);
      -(2 * v 0)⁻¹ * bil (fderiv ℝ decode u w) v v := by
  have he (A : Mat 4 4) : symb A k = bil A k k := by
    simp only [symb, boxJet, bil, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      mul_left_comm (A i j) (k i) (k j)
  let r := Real.exp (2 * size u)
  have hr : r ≠ 0 := Real.exp_ne_zero _
  have hm : (decode u)⁻¹ = r⁻¹ • invG u := mat_inv_real_smul _ _
  rw [hm, smul_bil] at hnull
  have hz := (mul_eq_zero.mp hnull).resolve_left (inv_ne_zero hr)
  have hs : P.a.IsSymm := hP.symm ▸ psym_sym _
  rw [he, fderiv_psym_null hu hz, LC.tc, LC.vec_eq _ hs, hP, psym, smul_mulVec, hm,
    smul_mulVec, ← neg_smul]
  simp only [Pi.smul_apply, smul_eq_mul, fderiv_decode, smul_bil, bil_smul_left, bil_smul_right]
  have e (d t y : ℝ) (hd : d ≠ 0) :
      -d⁻¹ * y / (-2 * (d⁻¹ * t)) = -(2 * (-r⁻¹ * t))⁻¹ * (-r⁻¹ * (-r⁻¹ * (r * y))) := by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_neg, inv_inv]
    field_simp
  exact e _ _ _ hu.den_pos.ne'

lemma receive_ratio (P : LC SymIx ℝ) {g : Bichar.Met} {z : Sky} {u : Ten ℝ} {k : V 4}
    (hu : Good u) (hu' : u = encode (g z.1)) (hm : decode u = g z.1) (hk : k = z.cov g)
    (hP : P.a = psym u) (hnull : bil (g z.1)⁻¹ k k = 0) (w : Ten ℝ) :
    Signal.receive g z ⬝ᵥ w = symb (fderiv ℝ psym u w) k / P.tc k := by
  rw [←hm] at hnull
  rw [receive_physical, ratio_physical _ hu hP hnull, hm, hk, hu']
  rfl

end Control.Payload

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
