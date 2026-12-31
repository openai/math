module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumTuned
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact

/-!
# Clean short waves

On a ticket, the `Master` formulas provide the short-wave building blocks
for programming. See Ch6, Ci.

* `story`: geometry, symbol estimates and echo symmetry.
* `swatch`: scaled amplitude including variation associated to a normalized
  field. We make this affine, rather than exponentiating even the first
  variation of phase: in particular, its leading term is the unperturbed
  ray transport with a multiplier 1+i`brush`.
* `brush`: variation of phase, i.e. minus ray action.

Here we state the properties at a single station (always in absolute
time), and compare stations that differ by tilt settings. Comparison
with actual waves, and execution, are addressed separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Param Ultra
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open scoped Topology
open EAlg.Reduced (body decode den)

/-! ## Conformal dictionary -/

/-- Region of conformity: clipping does not affect the principal symbol. -/
def strip : Set (V 4) := {z | rad (sp z) < 0.1327}

lemma isOpen_strip : IsOpen strip :=
  isOpen_lt (continuous_rad.comp continuous_id.sp) continuous_const

/-- Body metric. -/
abbrev costume (u : Fld) : Met := fun z => mat (body (u z))

/-- Decoded metric. -/
abbrev picture (u : Fld) : Met := fun z => decode (u z)

/-- The field `u` behind the ray metric. -/
structure Carrier (g : Met) (u : Fld) : Prop where
  good {z} : z ∈ strip → Reduced.Good (u z)
  normalized {z} : z ∈ strip → g z = den (u z) • costume u z
  reg {z} : z ∈ strip → Bichar.Regular g z
  reg_costume {z} : z ∈ strip → Bichar.Regular (costume u) z
  reg_picture {z} : z ∈ strip → Bichar.Regular (picture u) z

namespace Carrier

variable {g : Met} {u : Fld} (h : Carrier g u) {z : V 4} {s t : ℝ} {e : Phase}
include h

lemma costume_rel (hz : z ∈ strip) :
    ∃ r : ℝ, 0 < r ∧ costume u z = r • g z :=
  ⟨_, inv_pos.mpr (h.good hz).den_pos, by
    rw [h.normalized hz, inv_smul_smul₀ (h.good hz).den_pos.ne']⟩

lemma picture_rel (hz : z ∈ strip) :
    ∃ r : ℝ, 0 < r ∧ picture u z = r • g z := by
  obtain ⟨r, hp, hr⟩ := h.costume_rel hz
  exact ⟨_, mul_pos (Real.exp_pos _) hp, by rw [mul_smul, ← hr]; rfl⟩

lemma costume_iff :
    Through (costume u) strip s e t ↔ Through g strip s e t :=
  through_conformal isOpen_strip (fun _ => h.reg) (fun _ => h.reg_costume)
    (fun _ => h.costume_rel)

lemma ray_costume (ht : Through g strip s e t) :
    ray (costume u) s e t = ray g s e t :=
  (ht.conformal isOpen_strip (fun _ => h.reg_costume) (fun _ => h.costume_rel)).2

lemma wav_costume (hz : z ∈ strip) (p : V 3) :
    wav (costume u z) p = wav (g z) p := by
  obtain ⟨r, hp, hr⟩ := h.costume_rel hz
  rw [hr, wav_scale hp]

lemma picture_iff :
    Through (picture u) strip s e t ↔ Through g strip s e t :=
  through_conformal isOpen_strip (fun _ => h.reg) (fun _ => h.reg_picture)
    (fun _ => h.picture_rel)

lemma ray_picture (ht : Through g strip s e t) :
    ray (picture u) s e t = ray g s e t :=
  (ht.conformal isOpen_strip (fun _ => h.reg_picture) (fun _ => h.picture_rel)).2

lemma wav_picture (hz : z ∈ strip) (p : V 3) :
    wav (picture u z) p = wav (g z) p := by
  obtain ⟨r, hp, hr⟩ := h.picture_rel hz
  rw [hr, wav_scale hp]

end Carrier

/-! ## The clean formulas -/

open Stab

section
variable [Bench] [Stock] [Scope]

/-- Unclipped periodic coefficient used with `Master`. -/
abbrev clean : Hy (Trial → Coeff) :=
  fun τ => linT (factory τ.req)

/-- Underlying periodic field. -/
abbrev blank : Hy (Trial → Fld) :=
  fun τ => uT (factory τ.req)

variable [Master]

/-- Scaled master amplitude in a unit-cost direction. -/
def swatch : Hy (Trial → ℝ → Fld → Bool → Args → Mtx) :=
  fun τ h m => aScale h⁻¹ (amp penDepth (clean τ) (h • dlinT (factory τ.req) m))

/-- Phase response at reference scale, used inside the mark aperture. -/
def brush : Hy (Trial → Fld → Args → ℝ) :=
  fun τ m (s,t,x,k) =>
    -action (picture (blank τ)) (fun z => fderiv ℝ decode (blank τ z) (m z))
      s ((front (clean τ)).y s t x k, k) t

/-- Marked leading symbol, used inside the mark aperture. -/
def wash : Hy (Trial → Fld → Bool → Args → Mtx) :=
  fun τ m imp z => (1 + Complex.I * ↑(brush τ m z)) • lead (clean τ) imp z

lemma brush_zero [UIdx] (τ : Trial) : brush τ 0 = 0 := by
  funext z
  simp only [brush, Pi.zero_apply, map_zero]
  rw [show (fun _ : V 4 => (0 : Mat 4 4)) = (0 : Met) from rfl, action_zero, neg_zero]

lemma wash_zero [UIdx] (τ : Trial) : wash τ 0 = lead (clean τ) := by
  funext imp z
  simp [wash, brush_zero]

end

attribute [irreducible] brush swatch

/-! ## Properties -/

section
variable [Bench] [Stock] [Scope] [Cal.Device] [Cal.Program] [Gait] [Master]

/-- Symbol estimates in the clean formulas. -/
structure PigmentTest [Scale] (τ : Hy Trial) (h : Hy ℝ) (imp : Hy Bool)
    (s t : Hy ℝ) (x k : Hy (V 3)) : Prop where
  jet {m : Hy Fld} : ReadCost 0 m →
    Jet penOrd 0 0 (swatch τ h m imp) (s,t,x,k)
  compare {m : Hy Fld} : ReadCost 0 m → Ev (rad x ≤ 0.13) →
    Jet penOrd 0 1 (swatch τ h m imp - wash τ m imp) (s,t,x,k)
  affine {m n : Hy Fld} : ReadCost 0 m → ReadCost 0 n → ∀ r : Hy ℝ,
    Ev (swatch τ h (r • m + n) imp =ᶠ[𝓝 (s,t,x,k)]
      r • (swatch τ h m imp - swatch τ h 0 imp) + swatch τ h n imp)
  poly : ReadPoly (fun m => swatch τ h m imp (s,t,x,k))

/-- Geometry, echo and estimates for a clean station. -/
structure Story [Scale] (τ : Hy Trial) : Prop where
  ok : Scale.Ok
  tiny : IsTiny τ.req
  echo : Ev (∀ i, Bichar.shift (cal.time i) (clip (clean τ)) = clip (clean τ))
  art (o : Hy ℝ) : Art o (clean τ)
  recess (o : Hy ℝ) : Recess o (metric (clean τ))
  carrier : Ev (Carrier (metric (clean τ)) (blank τ))
  along : Ev (∀ s e t, e.2 ≠ 0 → WJ.LC.Along (clip (clean τ)) s e t)
  test {s t : Hy ℝ} {x k : Hy (V 3)} {h : Hy ℝ} :
    Asking s t x k → Ev (0 < h) → h ≐[sub] hh →
      ∀ imp : Hy Bool, PigmentTest τ h imp s t x k
  brush_jet {s t : Hy ℝ} {x k : Hy (V 3)} {m : Hy Fld} :
    Asking s t x k → ReadCost 0 m → Ev (rad x ≤ 0.13) →
      Jet penOrd 0 0 (brush τ m) (s,t,x,k)

class CartoonAPI [Built] : Prop where
  story [Scale] {τ : Hy Trial} : Scale.Ok → IsTiny τ.req → Story τ
  story_twist [Scale] {τ υ : Hy Trial} :
    Trial.Live τ → Trial.Live υ → Ev (τ.Twist υ (hh ^ (0.98 : ℝ))) →
    ∀ o : Hy ℝ, ArtNear o (clean τ) (clean υ) 0.7

export CartoonAPI (story story_twist)

variable [Scale] {τ : Hy Trial}

lemma live_story [Built] [CartoonAPI] (h : Trial.Live τ) : Story τ :=
  story h.ok h.tiny

namespace Story

variable (h : Story τ)
include h

lemma lives : Ev (∀ s e t, e.2 ≠ 0 → Lives (metric (clean τ)) s e t) :=
  h.along.mono fun a s e t he => by rw [metric]; exact (a s e t he).lives

variable [MasterSym]

lemma echo_phase :
    Ev (∀ i s t, phase (clean τ) (s + cal.time i) (t + cal.time i) =
      phase (clean τ) s t) :=
  h.echo.mono fun a i _ _ => phase_echo (a i)

lemma echo_lead :
    Ev (∀ i s t x k imp, k ≠ 0 →
      lead (clean τ) imp (s + cal.time i,t + cal.time i,x,k) =
        lead (clean τ) imp (s,t,x,k)) := by
  filter_upwards [h.echo, h.along] with _ E A i s t x k imp hk
  exact lead_echo (E i) (A _ _ _ hk)

end Story
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch
