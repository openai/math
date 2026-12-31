module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.BridgeTime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot

/-!
# Behavior of screw frames

`Screw.Theory` gives the transformation rules:

* calculus, including Ricci in these coordinates,
* identities and symmetries (e.g. `pull` preserves reversal),
* width control and prices,
* fit and stability of the fit,
* transfer between raw and zoom.

Use e.g. `Screw.Theory.real.map_polar` or `Screw.Theory.zoom.map_polar`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Screw

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra
open scoped Matrix Matrix.Norms.Elementwise ContDiff

section
variable {F : Type} [Field F] [Rot F]
local notation "V4" => Vector4 F
local notation "M4" => Matrix4 F

structure Behavior
    (srad : V4 → F)
    (polar : V4 → V4) (polarJac : V4 → M4)
    (shiftT rot : F → V4 → V4)
    (rev : V4 → V4)
    (rotM : F → M4)
    (revM : M4) : Prop where
  time (c : Screw F) (x : V4) : c.map x 0 = c.a * x 0
  height (c : Screw F) (x : V4) : c.map x 3 = x 3
  move (c : Screw F) (x : V4) :
    c.map x = rot (c.b * x 0) (shiftT ((c.a - 1) * x 0) x)
  radius (c : Screw F) (x : V4) : srad (c.map x) = srad x
  det (c : Screw F) (x : V4) : (c.jet x).det = c.a

  map_polar (c : Screw F) (q : V4) : c.map (polar q) = polar (c.polarMap q)
  map_comp (c d : Screw F) (x : V4) :
    (c.comp d).map x = c.map (d.map x)
  map_one (x : V4) : (1 : Screw F).map x = x
  map_rev (c : Screw F) (x : V4) : c.map (rev x) = rev (c.map x)
  map_rot (c : Screw F) (z : F) (x : V4) : c.map (rot z x) = rot z (c.map x)
  map_shift (c : Screw F) (t : F) (x : V4) :
    c.map (shiftT t x) = rot (c.b * t) (shiftT (c.a * t) (c.map x))

  jet_polar (c : Screw F) (q : V4) :
    c.jet (polar q) * polarJac q = polarJac (c.polarMap q) * c.polarJet
  jet_comp (c d : Screw F) (x : V4) :
    (c.comp d).jet x = c.jet (d.map x) * d.jet x
  jet_one (x : V4) : (1 : Screw F).jet x = 1
  jet_rev (c : Screw F) (x : V4) :
    c.jet (rev x) * revM = revM * c.jet x
  jet_rot (c : Screw F) (z : F) (x : V4) :
    c.jet (rot z x) * rotM z = rotM z * c.jet x
  jet_shift (c : Screw F) (t : F) (x : V4) :
    c.jet (shiftT t x) = rotM (c.b * t) * c.jet x
  jet_roll (c : Screw F) (x : V4) :
    c.jet x = rotM (c.b * x 0) * c.roll x

  rot_left (z : F) : (rotM z)ᵀ * rotM z = 1
  rot_right (z : F) : rotM z * (rotM z)ᵀ = 1
  rev_self : revMᵀ = revM
  rev_mul : revM * revM = 1

end

open Ax in
abbrev BehaviorReal :=
  Behavior srad polar polarJac shiftT rot rev rotM revM

open AxK in
abbrev BehaviorZoom [Zoom] :=
  Behavior srad polar polarJac shiftT rot rev rotM revM

class Theory : Prop where
  real : BehaviorReal
  zoom [Zoom] : BehaviorZoom

  nice_real (c : Screw ℝ) (x : V 4) : Cal.niceV c.map x
  smooth {k : ℕ∞ω} (c : Screw ℝ) : ContDiff ℝ k c.map
  jac_real (c : Screw ℝ) (x : V 4) : Cal.Jac c.map x = c.jet x
  jacmat_eq (c : Screw ℝ) (x : V 4) : jacmat c.map x = c.jet x
  ricci_real (c : Screw ℝ) (hc : c.a ≠ 0) {g : V 4 → Mat 4 4} {x : V 4} :
    EE.Spot.IsMetricAt g (c.map x) →
    EE.Spot.ricci (c.pull g) x = c.pull (EE.Spot.ricci g) x

  nice [Zoom] (c : Screw K) (x : KV 4) : Cal.niceV c.map x
  jac [Zoom] (c : Screw K) (x : KV 4) : Cal.Jac c.map x = c.jet x
  dif [Zoom] (c : Screw K) (x v : KV 4) : difZ c.map x v = c.jet x *ᵥ v
  ricci [Zoom] (c : Screw K) (hc : c.a ≠ 0) {g : KV 4 → KMat 4 4} {x : KV 4} :
    EE.Spot.IsMetricAt g (c.map x) →
    EE.Spot.ricci (c.pull g) x = c.pull (EE.Spot.ricci g) x

  hol_map [Zoom] {c : Screw K} (hb : Price 0 c.b) (x : KV 4) : Hol c.map (disc 0 x)
  hol_jet [Zoom] {c : Screw K} (hb : Price 0 c.b) (x : KV 4) : Hol c.jet (disc 0 x)
  hol_roll [Zoom] (c : Screw K) : Hol c.roll Set.univ

  jet_price [Zoom] {c : Screw K} {x : KV 4}
    (hc : c.Mild) (hx : Price 0 (ksp x)) :
    Price 0 (c.jet x)
  roll_price [Zoom] {c : Screw K} {x : KV 4}
    (hc : c.Mild) (hx : Price 0 (ksp x)) :
    Price 0 (c.roll x)
  roll_close [Zoom] {c d : Screw K} {x : KV 4} {p : ℝ}
    (h : Close p c d) (hx : Price 0 (ksp x)) :
    Price p (c.roll x - d.roll x)
  map_price [Zoom] (c : Screw K) {x : KV 4} (hx : Price 0 (ksp x)) :
    Price 0 (ksp (c.map x))
  map_disc [Zoom] {c : Screw K} {x : KV 4} {p : ℝ}
    (hp : 0 ≤ p) (hc : c.Mild) (hx : Price 0 (ksp x)) :
    Set.MapsTo c.map (disc p x) (disc p (c.map x))

  mild [Zoom] {c : Screw K} {p : ℝ} (hp : 0 < p) (h : Close p c 1) : c.Mild
  unwind_mild [Zoom] {c : Screw K} (h : c.Mild) : c.unwind.Mild
  unwind_close [Zoom] {c d : Screw K} {p : ℝ}
    (hc : c.Mild) (hd : d.Mild) (h : Close p c d) :
    Close p c.unwind d.unwind

  fit_close [Zoom] {f m ν : Fin 2 → K} {c : Screw K} {p q : ℝ}
    (hf : Price q f) (hm : Price q m) (hd : ExactPrice (q+q) (wedge f m))
    (h : ∀ i, Price (p+q) (ν i - c.freq (f i) (m i))) :
    Close p (fit f m ν) c

  models_map [Zoom] {c : Screw K} {r : Hy (Screw ℝ)} (h : Reads c @r) :
    ModelsOn c.map r.map Set.univ
  models_jet [Zoom] {c : Screw K} {r : Hy (Screw ℝ)} (h : Reads c @r) :
    ModelsOn c.jet r.jet Set.univ
  models_roll [Zoom] {c : Screw K} {r : Hy (Screw ℝ)} (h : Reads c @r) :
    ModelsOn c.roll r.roll Set.univ
  tame_map [Zoom] {c : Screw K} {r : Hy (Screw ℝ)} (h : Reads c @r) :
    TameZ r.map (Set.univ : Set (KV 4))
  tame_jet [Zoom] {c : Screw K} {r : Hy (Screw ℝ)} (h : Reads c @r) :
    TameZ r.jet (Set.univ : Set (KV 4))

/-! ## Algebra -/

section
variable {F : Type} [Field F]
local notation "V4" => Vector4 F
local notation "M4" => Matrix4 F
variable {c : Screw F}

lemma unwind_a : c.unwind.a = c.a⁻¹ := rfl
lemma unwind_ne (hc : c.a ≠ 0) : c.unwind.a ≠ 0 := inv_ne_zero hc

lemma unwind_comp (hc : c.a ≠ 0) : c.unwind.comp c = 1 :=
  Screw.ext (inv_mul_cancel₀ hc) (show -(c.b * c.a⁻¹) * c.a + c.b = 0 by
    rw [neg_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one, neg_add_cancel])

lemma comp_unwind (hc : c.a ≠ 0) : c.comp c.unwind = 1 :=
  Screw.ext (mul_inv_cancel₀ hc) (add_neg_cancel _)

lemma unwind_unwind (hc : c.a ≠ 0) : c.unwind.unwind = c :=
  Screw.ext (inv_inv _) (show -(-(c.b * c.a⁻¹) * c.a⁻¹⁻¹) = _ by
    rw [inv_inv, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hc, mul_one])

lemma fit_freq {f m ν : Fin 2 → F} (hd : wedge f m ≠ 0) (i : Fin 2) :
    (fit f m ν).freq (f i) (m i) = ν i := by
  simp only [freq, fit]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
  unfold wedge
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl <;> ring

variable [Rot F]

lemma pull_add (c : Screw F) (g f : V4 → M4) : c.pull (g + f) = c.pull g + c.pull f := by
  funext x; rw [Pi.add_apply, pull, pull, pull, Pi.add_apply, mul_add, add_mul]

lemma pull_sub (c : Screw F) (g f : V4 → M4) : c.pull (g - f) = c.pull g - c.pull f := by
  funext x; rw [Pi.sub_apply, pull, pull, pull, Pi.sub_apply, mul_sub, sub_mul]

lemma pull_symm (c : Screw F) {g : V4 → M4} {x : V4}
    (h : (g (c.map x)).IsSymm) : (c.pull g x).IsSymm := by
  rw [pull, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, h,
    Matrix.transpose_transpose, mul_assoc]

namespace Behavior

variable {srad : Vector4 F → F}
  {polar : Vector4 F → Vector4 F} {polarJac : Vector4 F → Matrix4 F}
  {shiftT rot : F → Vector4 F → Vector4 F}
  {rev : Vector4 F → Vector4 F}
  {rotM : F → Matrix4 F}
  {revM : Matrix4 F}
  (H : Behavior srad polar polarJac shiftT rot rev rotM revM)

include H

lemma map_left (hc : c.a ≠ 0) (x) : c.unwind.map (c.map x) = x := by
  rw [← H.map_comp, unwind_comp hc, H.map_one]

lemma map_right (hc : c.a ≠ 0) (x) : c.map (c.unwind.map x) = x := by
  rw [← H.map_comp, comp_unwind hc, H.map_one]

lemma pull_one (g : V4 → M4) : (1 : Screw F).pull g = g := by
  funext x
  rw [pull, H.jet_one, Matrix.transpose_one, H.map_one, one_mul, mul_one]

lemma pull_comp (c d : Screw F) (g) :
    (c.comp d).pull g = d.pull (c.pull g) := by
  funext x
  rw [pull, H.jet_comp, H.map_comp, Matrix.transpose_mul, pull, pull]
  simp only [mul_assoc]

lemma unwind_pull (hc : c.a ≠ 0) (g) :
    c.unwind.pull (c.pull g) = g := by
  rw [← H.pull_comp, comp_unwind hc, H.pull_one]

lemma pull_unwind (hc : c.a ≠ 0) (g) :
    c.pull (c.unwind.pull g) = g := by
  rw [← H.pull_comp, unwind_comp hc, H.pull_one]

omit H [Rot F] in
private lemma drop {R : M4} (h : Rᵀ * R = 1) (J g : M4) :
    (R * J)ᵀ * (R * g * Rᵀ) * (R * J) = Jᵀ * g * J := by
  have can (X : M4) : Rᵀ * (R * X) = X := by rw [← mul_assoc, h, one_mul]
  simp only [Matrix.transpose_mul, mul_assoc, can]

omit H [Rot F] in
private lemma intertwine {R J J' : M4} (h : Rᵀ * R = 1) (h' : R * Rᵀ = 1)
    (hJ : J' * R = R * J) (g : M4) :
    J'ᵀ * (R * g * Rᵀ) * J' = R * (Jᵀ * g * J) * Rᵀ := by
  have hj : J' = R * (J * Rᵀ) := by rw [← mul_assoc, ← hJ, mul_assoc, h', mul_one]
  rw [hj, drop h, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [mul_assoc]

lemma pull_rot (c : Screw F) {g : V4 → M4} {x : V4} {z : F}
    (h : g (rot z (c.map x)) = rotM z * g (c.map x) * (rotM z)ᵀ) :
    c.pull g (rot z x) = rotM z * c.pull g x * (rotM z)ᵀ := by
  rw [pull, H.map_rot, h]
  exact intertwine (H.rot_left z) (H.rot_right z) (H.jet_rot c z x) _

lemma pull_rev (c : Screw F) {g : V4 → M4} {x : V4}
    (h : g (rev (c.map x)) = revM * g (c.map x) * revM) :
    c.pull g (rev x) = revM * c.pull g x * revM := by
  have hr : revMᵀ * revM = 1 := by rw [H.rev_self, H.rev_mul]
  have hr' : revM * revMᵀ = 1 := by rw [H.rev_self, H.rev_mul]
  rw [pull, H.map_rev, h, pull]
  simpa only [H.rev_self] using intertwine hr hr' (H.jet_rev c x) (g (c.map x))

/-- For a discrete time period it suffices that the physical tensor have
the matching screw symmetry. -/
lemma pull_shift (c : Screw F) {g : V4 → M4} {x : V4} {t : F}
    (h : g (rot (c.b * t) (shiftT (c.a * t) (c.map x))) =
      rotM (c.b * t) * g (c.map x) * (rotM (c.b * t))ᵀ) :
    c.pull g (shiftT t x) = c.pull g x := by
  rw [pull, H.map_shift, h, H.jet_shift]
  exact drop (H.rot_left _) _ _

lemma pull_toro (c : Screw F) {g : V4 → M4} {x : V4}
    (h : ∀ z t, g (rot z (shiftT t x)) = rotM z * g x * (rotM z)ᵀ) :
    c.pull g x = c.pullToro g x := by
  rw [pull, H.move, h, H.jet_roll]
  exact drop (H.rot_left _) _ _

end Behavior

end

/-! ## Usage with zoom scalars -/

section
open AxK
variable [Theory] [Zoom] (c : Screw K) {x : KV 4}
  {g : KV 4 → KMat 4 4}

lemma pull_rev (h : ReversibleAt g (c.map x)) :
    ReversibleAt (c.pull g) x :=
  Theory.zoom.pull_rev c h

omit [Theory] in
private lemma toric (h : ToricAt g x) (h' : ∀ t, ToricAt g (shiftT t x)) (z t : K) :
    g (rot z (shiftT t x)) = rotM z * g x * (rotM z)ᵀ := by
  rw [(h' t).axial, h.time]

lemma pull_toro (h : ToricAt g x) (h' : ∀ t, ToricAt g (shiftT t x)) :
    c.pull g x = c.pullToro g x :=
  Theory.zoom.pull_toro c (toric h h')

lemma pull_toric (h : ToricAt g (c.map x))
    (h' : ∀ t, ToricAt g (shiftT t (c.map x))) :
    ToricAt (c.pull g) x :=
  ⟨fun _ => Theory.zoom.pull_shift c (toric h h' ..),
    fun z => Theory.zoom.pull_rot c (h.axial z)⟩

end

section

variable [Zoom] {c d e : Screw K} {p q : ℝ}

lemma Mild.ne_zero (h : c.Mild) : c.a ≠ 0 := h.a.ne_zero

lemma Close.refl (c : Screw K) : Close p c c :=
  ⟨by rw [sub_self]; exact .zero, by rw [sub_self]; exact .zero⟩

lemma Close.mono (h : Close p c d) (hp : q ≤ p) : Close q c d :=
  ⟨h.1.mono hp, h.2.mono hp⟩

lemma Close.symm (h : Close p c d) : Close p d c :=
  ⟨(neg_sub c.a d.a) ▸ h.1.neg, (neg_sub c.b d.b) ▸ h.2.neg⟩

lemma Close.trans (h : Close p c d) (g : Close p d e) : Close p c e := by
  constructor
  · rw [← sub_add_sub_cancel c.a d.a e.a]
    exact h.1.add g.1
  · rw [← sub_add_sub_cancel c.b d.b e.b]
    exact h.2.add g.2

lemma reads_unwind {r : Hy (Screw ℝ)} (h : Reads c @r) (hc : c.a ≠ 0) :
    Reads c.unwind r.unwind :=
  ⟨h.1.inv hc, (h.2.mul (h.1.inv hc)).neg⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Screw
