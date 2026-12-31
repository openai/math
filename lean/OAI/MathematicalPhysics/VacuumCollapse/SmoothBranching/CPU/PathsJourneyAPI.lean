module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Msg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkStyle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeTiming

/-!
# Kernel specification on a powered wire

`JourneyOK` describes `Journey` data (the actual through-passage kernels of
Ci) for a route starting with emission on the schedule. Besides amplitude
jets for comparison against spectral formulas, this includes the key
estimates on intermediate messages:

* transverse jets at each label;
* a sharper through-lens estimate when operating outside a train width;
* a resulting tail estimate after the last passage, for logic destinations.

Constants in the choice of apertures have some slack. Small apertures will
mean that only fields in tiny patches matter for computing the final output.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Paths
open scoped Ultra.LocalTactic
open Ultra Param Cal Code Pass
open scoped ContDiff Matrix.Norms.Elementwise

def Journey.last [Built] [UIdx] (J : Journey) (p : Route) : CFld →ₗ[ℂ] Msg :=
  J.progress (layout.len p.wire - 1)

/-- All scheduled routes from an emitter copy to a receiving terminal copy. -/
def routes [Built] [Schedule] : Hy (Gate → ℤ → Terminal → ℤ → ℕ → Finset Route) :=
  fun g i t j y => layout.paths.filter fun p =>
    p.wire.src = g ∧ p.wire.dst = t ∧ recv p.wire j = some (i, y)

/-- Closed lens aperture. -/
def InAperture [UIdx] (h : ℝ) (z : V 3) : Prop :=
  |z 0| ≤ 2 * h ^ apertureU ∧ ‖sp z‖ ≤ 2 * h ^ apertureY

/-- Order in transverse bounds. -/
@[upar_def] def pathDepth : Hy ℕ := giant 1400

section
variable [Built] [Device]

/-- Cycle at the input of passage r. -/
def inputCycle : Hy (Route → ℤ → ℕ → ℕ → ℤ) :=
  fun p i y r => i + r * (cal.slip (p.wire.src.nextY y) : ℤ)

/-- Reader, normalized at destination-bank wavelength. -/
def routeReader : Hy (Route → ℤ → ℕ → Fld →ₗ[ℝ] Fld) :=
  fun p i y => wireRead (cal.h (p.wire.src.nextY y)) (cal.time i)
    (cal.time (arrive p.wire i y))

variable [Annual] [Ink] [Ribbons] [Scale]

/-- The lens bound may give this extra gain when the output label is not small. -/
def TrainBonus (m : Hy ℕ) (v d : Hy ℝ) : Prop :=
  Ev (d = 0) ∨ ∃ c : Hy ℝ, Std YY c ∧ Ev (0 ≤ c) ∧ hh ^ c ≲[sub] |v| ∧
    Ev (d = 1 - 2 * ι - 2 * (m : ℝ) * c)

/-- Lens input control for a test at output label v.

* Through the aperture, broad bounds at some moderate cost.
* Needed only when the input label is microscopically near v: better cost d.

Here "input label" is after switching the labels on the junction.
-/
def LensTest (h : Hy ℝ) (Ψ : Hy (V 3 → ℝ)) (g : Hy Msg) (v d : Hy ℝ) : Prop :=
  ∃ b : Hy ℝ, Std YY b ∧ ∀ z : Hy (V 3), Ev (InAperture h z) →
    Jet 1 0 b (g (z 0 + Ψ z)) (tx 0 (sp z)) ∧
    (Mic 0.88 v (z 0) → Jet 1 0 d (g (z 0 + Ψ z)) (tx 0 (sp z)))

/-- Specification for a powered Journey. -/
@[mk_iff]
structure JourneyOK (n : Hy Fld) (i : Hy ℤ) (y : Hy ℕ) (p : Hy Route) (J : Hy Journey) :
    Prop where
  src : Ev (J.src = outFace p.wire.src i)
  wave : Ev (J.h = cal.h (p.wire.src.nextY y))

  cut : Ev (Continuous J.cut ∧ ∀ z, |J.cut z| ≤ 1)
  cut_support {z : Hy (V 4)} : Ev (J.cut z ≠ 0) → Mic (0.5 * σ0) 0 z
  cut_one {z : Hy (V 4)} : Mic (0.6 * σ0) 0 z → Ev (J.cut z = 1)

  spool {r : Hy ℕ} : Ev (r < layout.len p.wire) → SpoolOK (J.spool r)
  /-- Jets at the mark compared to clean coefficients, using the single ticket
  at emission, around the whole route. -/
  ink {r : Hy ℕ} : Ev (r < layout.len p.wire) →
    ∀ {s : Hy (Multiset Arg)}, Ev (s.card ≤ inkDepth) →
      ‖(J.spool r).coeff s - Ink.jet (actual (cal.label i)) (layout.span p r)
        (inputCycle p i y r) (routeReader p i y n) s‖ ≲[sub] hh ^ (1.995 * (A : ℝ))

  phase {r : Hy ℕ} : Ev (r + 1 < layout.len p.wire) →
    ∀ {z : Hy (V 3)}, Ev (InAperture J.h z) →
      Ev (ContDiffAt ℝ 1 (J.phase r) z) ∧
      Jet 1 0 (100 * (A : ℝ))
        (J.phase r - ((actual (cal.label i)).focus (layout.link p r)).poly) z

  step_smooth {r : Hy ℕ} : Ev (r + 1 < layout.len p.wire) →
    ∀ {g : Hy Msg}, Ev (ContDiff ℝ 1 (Function.uncurry g)) →
      Ev (ContDiff ℝ ∞ (Function.uncurry (J.step r g)))
  step_cost {r : Hy ℕ} : Ev (r + 1 < layout.len p.wire) →
    ∀ {g : Hy Msg}, Ev (ContDiff ℝ 1 (Function.uncurry g)) →
    ∀ {v d : Hy ℝ}, Std YY d → LensTest J.h (J.phase r) g v d →
    ∀ {b : Hy ℝ}, TrainBonus (apM (layout.lens (layout.link p r))) v b →
    ∀ Y : Hy (V 3), Jet pathDepth 0 (d + b) (J.step r g v) Y

  smooth {r : Hy ℕ} : Ev (r < layout.len p.wire) →
    ∀ {F : Hy CFld}, Ev (Continuous F) → Ev (ContDiff ℝ ∞ (Function.uncurry (J.progress r F)))
  cost {r : Hy ℕ} : Ev (r < layout.len p.wire) →
    ∀ {F : Hy CFld}, Ev (Continuous F) →
    ∀ {d : Hy ℝ}, Std YY d → (∀ x : Hy (V 4), ‖F x‖ ≲[sub] hh ^ (4 * a + d)) →
    ∀ (v : Hy ℝ) (Y : Hy (V 3)), Jet pathDepth 0 (d - 2) (J.progress r F v) Y

  tail : Ev (p.wire.dst.gate.kind ≠ .write) →
    ∀ {F : Hy CFld}, Ev (Continuous F) →
    ∀ {d : Hy ℝ}, Std YY d → (∀ x : Hy (V 4), ‖F x‖ ≲[sub] hh ^ (4 * a + d)) →
    ∀ {v : Hy ℝ}, hh ^ (liftσ (layout.aperture p.wire.dst)) ≲[sub] |v| →
    ∀ Y : Hy (V 3), Jet pathDepth 0 (d + 8 * (A : ℝ)) (J.last p F v) Y

end

attribute [mk_iff _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.spoolOK_iff] Pass.SpoolOK

@[local_rule] theorem local_spoolOK :
    Local YY (fun x : Hy (ℝ × Spool) =>
      letI : Scale := ⟨x.1⟩
      SpoolOK x.2) := by
  simp only [spoolOK_iff]
  show_local

@[local_rule] theorem local_journeyOK [Built] [Device] [Annual] [Ink] [Ribbons] :
    Local YY (fun x : Hy (ℝ × Fld × ℤ × ℕ × Route × Journey) =>
      letI : Scale := ⟨x.1⟩
      JourneyOK x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  simp only [journeyOK_iff]
  show_local

variable [Built] [Device] [Annual] [Ink] [Ribbons] [Scale]

namespace JourneyOK

variable {n : Hy Fld} {i : Hy ℤ} {y : Hy ℕ} {p : Hy Route} {J : Hy Journey}
  (h : JourneyOK n i y p J) {F : Hy CFld} {d : Hy ℝ}
include h

theorem first_smooth (hF : Ev (Continuous F)) :
    Ev (ContDiff ℝ ∞ (Function.uncurry (J.first F))) := by
  have H := h.smooth (.of_forall (layout.len_pos _)) hF
  simpa only [Journey.progress_zero] using H

theorem first_cost (hF : Ev (Continuous F)) (sd : Std YY d)
    (hc : ∀ x : Hy (V 4), ‖F x‖ ≲[sub] hh ^ (4 * a + d))
    (v : Hy ℝ) (Y : Hy (V 3)) :
    Jet pathDepth 0 (d - 2) (J.first F v) Y := by
  have H := h.cost (.of_forall (layout.len_pos _)) hF sd hc v Y
  simpa only [Journey.progress_zero] using H

theorem last_smooth (hF : Ev (Continuous F)) :
    Ev (ContDiff ℝ ∞ (Function.uncurry (J.last p F))) :=
  h.smooth (.of_forall (Nat.sub_lt (layout.len_pos _) (by decide))) hF

theorem last_cost (hF : Ev (Continuous F)) (sd : Std YY d)
    (hc : ∀ x : Hy (V 4), ‖F x‖ ≲[sub] hh ^ (4 * a + d))
    (v : Hy ℝ) (Y : Hy (V 3)) :
    Jet pathDepth 0 (d - 2) (J.last p F v) Y :=
  h.cost (.of_forall (Nat.sub_lt (layout.len_pos _) (by decide))) hF sd hc v Y

end JourneyOK

end Paths

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
