module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisRing

/-!
# Change of frame

Pixel algebra after stripping the phase, in the two coordinate systems.
An API for the metric input `Window.enter`, labels, and emitters. Kept here
so that users of these transformations need not go through the proofs
about ruling integrals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Window

set_option autoImplicit false

@[expose] public section
noncomputable section

open DSL ZoomCalc Raw

variable [Zoom]

open SW

/-- To boosted coordinates. -/
def enter (w : Window) (z : K4) (m : KM) : KM :=
  (w.e z)⁻¹ • (w.pixel z).Y m

theorem Y_enter (w : Window) (y : MF) (z : K4) :
    w.Y y z = w.enter z (y (w.chart z)) := rfl

theorem lin_enter (w : Window) (z : K4) : IsLinearMap KC (w.enter z) :=
  linear_smul (w.pixel z).linear_Y _

theorem load_F (w : Window) (f : MF) (z : K4) :
    (w.e z)⁻¹ • (w.pixel z).load (f (w.chart z)) = (w.vol z)⁻¹ • w.F f z := by
  dsimp only [pixel, Pixel.load, F]
  rw [div_eq_mul_inv, smul_smul, smul_smul, ← mul_assoc, mul_comm _ (w.vol z)⁻¹]

theorem label_pixel (w : Window) (y : MF) (z : K4) :
    (w.e z)⁻¹ • (w.pixel z).label (y (w.chart z)) = w.label y z := by
  rw [Pixel.label, smul_comm, ← (lin_readTT _ _).map_smul]
  rfl

theorem make_pixel (w : Window) (f : MF) (z : K4) :
    (w.e z)⁻¹ • (w.pixel z).make (f (w.chart z)) = w.make f z := by
  funext j
  rw [Pi.smul_apply, Pixel.make, ← mul_smul_comm,
    ← (lin_pair _).map_smul, load_F, (lin_pair _).map_smul, smul_eq_mul]
  simp only [make, pixel, EE.half, map_inv₀, map_ofNat, mul_inv]
  ring

namespace Good

variable {w : Window} {z : K4} (h : w.Good) (hz : z ∈ w.S)
include h hz

theorem enter_back (m : KM) : w.enter z ((w.pixel z).back m) = (w.e z)⁻¹ • m := by
  have hd := Matrix.nonsing_inv_mul _ (h.jac_good z hz).isUnit
  dsimp only [enter, pixel, Pixel.Y, Pixel.back]
  rw [mul_smul_comm, smul_mul_assoc, smul_inv_smul₀ h.scale,
    ← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, hd, Matrix.transpose_one,
    one_mul, mul_assoc, hd, mul_one]

theorem enter_emit (t : SW.Lane KC) :
    w.enter z ((w.pixel z).emit t) = (w.e z)⁻¹ • w.render z t :=
  h.enter_back hz _

theorem enter_slice (y : MF) :
    w.enter z ((w.pixel z).slice (y (w.chart z))) = w.slice y z := by
  rw [Pixel.slice, h.enter_back hz, ← (lin_cut _ _).map_smul]
  rfl

omit h hz in
private theorem n2 (w : Window) (z : K4) :
    (w.pixel z).n2 * (w.vol z)⁻¹ = w.fine z * (w.n ^ 2 * w.vol z)⁻¹ := by
  simp only [pixel, div_eq_mul_inv, mul_inv, mul_assoc]

theorem enter_invert (hs : w.secular = false) (f : MF) :
    w.enter z ((w.pixel z).invert (f (w.chart z))) = w.principal f z := by
  rw [Pixel.invert, (w.lin_enter z).map_smul, h.enter_back hz,
    ← (lin_virtual ..).map_smul, load_F, (lin_virtual ..).map_smul,
    smul_smul, n2, principal, ite_eq_right (by simp [hs])]
  rfl

theorem enter_comp (hs : w.secular = true) (f : MF) :
    w.enter z ((w.pixel z).comp (f (w.chart z))) = w.principal f z := by
  rw [Pixel.comp, (w.lin_enter z).map_smul, h.enter_back hz,
    ← (lin_complement ..).map_smul, load_F, (lin_complement ..).map_smul,
    smul_smul, n2, principal, ite_eq_left hs]
  rfl

theorem enter_toned (q : KC) (t : SW.Lane KC) :
    w.enter z ((w.toned z q).emit t) = w.render z (q⁻¹ • t) := by
  dsimp only [toned, Pulse.tone, Pi.smul_apply, Pixel.along]
  rw [(w.lin_enter z).map_smul, h.enter_emit hz, div_eq_mul_inv, mul_comm (w.e z),
    mul_smul, smul_inv_smul₀ (h.e z hz), (w.lin_render z).map_smul]

theorem enter_injective : Function.Injective (w.enter z) := by
  apply (LinearMap.injective_iff_surjective (f := (w.lin_enter z).mk' _)).mpr
  intro x
  exact ⟨_, (h.enter_back hz (w.e z • x)).trans (inv_smul_smul₀ (h.e z hz) x)⟩

theorem pixel_label (y : MF) :
    (w.pixel z).label (y (w.chart z)) = w.e z • w.label y z := by
  rw [← w.label_pixel, smul_inv_smul₀ (h.e z hz)]

theorem pixel_emit (y : MF) (t : SW.Lane KC) :
    y (w.chart z) = (w.pixel z).emit t ↔ w.e z • w.Y y z = w.render z t := by
  rw [← (h.enter_injective hz).eq_iff, ← Y_enter, h.enter_emit hz,
    ← (smul_right_injective _ (h.e z hz)).eq_iff, smul_inv_smul₀ (h.e z hz)]

theorem label_emit (hs : w.secular = true) (t : SW.Lane KC) :
    (w.pixel z).label ((w.pixel z).emit t) = t := by
  have hY : (w.pixel z).Y ((w.pixel z).emit t) = w.render z t :=
    smul_right_injective _ (inv_ne_zero (h.e z hz)) (h.enter_emit hz t)
  rw [Pixel.label, hY]
  dsimp only [pixel]
  rw [render, (lin_readTT _ _).map_smul, (h.frame hs z hz).read_write,
    inv_smul_smul₀ (h.amp_ne hs z hz)]

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Window
