module

public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.MotionJet.GermDictionary.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Picard
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall


open OAI.Analysis.AsymptoticField AnalyticDisc
open Flow MotionJet
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Asymptotic.CW.Patch

open Set Metric Function
open scoped FastCol

open TwoRegionControl (Active)

section

variable [Scale]

abbrev I : Set 𝓡 := Icc 0 1
abbrev B : Set AsymptoticVector3 := ball 0 1
abbrev E : Set AsymptoticVector3 := closedBall 0 1

abbrev Low := Col (VJet 2)

abbrev Pulse := 𝓡 → Low

/-- The velocity error of replacing low-degree commands with the actual ones
(the simultaneous interpolation), in piece coordinates. -/
abbrev Leak := Low →ₗ[𝓡] (AsymptoticVector3 → AsymptoticVector3)

structure SmallVec (u : AsymptoticVector3 → AsymptoticVector3) (A : ℝ) : Prop where
  reg : RegularOn u E
  jet (x) (hx : x ∈ E) : JetBound E u x A
  div (x) (hx : x ∈ E) : cdiv univ u x = 0

/-- Leak hypotheses. `d` (less than one) also controls budget of the solver. -/
structure Good (err : Leak) (d : ℝ) : Prop where
  pos : 0 < d
  small : d < 1
  spec (w) : SmallVec (err w) (d^2 * ‖w‖)
  ni : NearlyInternalOn (uncurry (⇑err)) (univ ×ˢ E)

/-- External velocity data (can vary roughly in time). -/
structure Background (b : Tiny.Wind) (d : ℝ) : Prop where
  spec (t) (ht : t ∈ I) : SmallVec (b t) (d^2)
  ni : NearlyInternalOn (uncurry b) (I ×ˢ E)

/-- Total velocity: low-degree command, leak, background. -/
def velocity (err : Leak) (b : Tiny.Wind) (c : Pulse) : Tiny.Wind :=
  fun t x => VJet.ceval (c t) x + err (c t) x + b t x

/-- Geometry of one slice of a chart. -/
structure Plate (f : AsymptoticVector3 → AsymptoticVector3) :
    Prop extends GermDictionary.Germ f 1 where
  det (x) (hx : x ∈ B) : (jacobianWithin univ f x).det = 1

section

variable {f g : AsymptoticVector3 → AsymptoticVector3} {z : AsymptoticVector3}

theorem Plate.into (hf : Plate f) : MapsTo f B E :=
  fun x hx => mem_closedBall_zero_iff.mpr (hf.jetNorm x hx).norm

theorem Plate.atPoint (hf : Plate f) (hz : z ∈ B) : RegularAt f z :=
  hf.reg.regAt (isOpen_ball.mem_nhds hz)

theorem Plate.maps (hf : Plate f) (hz : z ∈ B) : PositiveOrderJetBound E f z E :=
  (hf.jetNorm _ hz).map.mono fun _ => mem_closedBall_zero_iff.mpr

theorem Plate.comp (hf : Plate f) (hg : Plate g) (hm : MapsTo g B B) :
    Plate (f ∘ g) where
  reg := hf.reg.comp hg.reg hm
  jetNorm _ hz := (hf.jetNorm _ (hm hz)).comp (hg.maps hz)
  det _ hz := det_jacobianWithin_comp_one (hf.det _ (hm hz)) (hg.det _ hz)

theorem Plate.rigid (hf : Plate f) : RigOn f B :=
  rigOn_ball_of_cjet zero_lt_one hf.reg fun _ hz =>
    (hf.jetNorm _ hz).mono_set (fun _ => mem_closedBall_zero_iff.mpr)

theorem Plate.iso (hf : Plate f) {x y} (hx : x ∈ B) (hy : y ∈ B) :
    ‖f x - f y‖ = ‖x - y‖ :=
  unit_iso_det hf.reg
    (fun u hu => (hf.jetNorm u hu).mono_set fun _ => mem_closedBall_zero_iff.mpr)
    (by rw [hf.det 0 GermDictionary.zero_mem_B, norm_one]) hy hx

end

theorem plate_step_of_superset {v : Tiny.Wind} {J U a}
    (hv : Tiny.Good J U 1 a v) (hd : ∀ t ∈ J, ∀ x ∈ U, cdiv univ (v t) x = 0)
    (hu : B ⊆ U) {s t} (hs : s ∈ J) (ht : t ∈ J) :
    Plate (Tiny.step v s t) where
  reg := (hv.step_reg hs ht).mono hu
  jetNorm x hx := by
    have hid : JetBound E (fun z => z) x 1 :=
      .id (mem_ball_zero_iff.mp hx).le fun _ => mem_closedBall_zero_iff.mp
    simpa only [sub_add_cancel, max_eq_right hv.small.le] using
      (hv.step_jet hs ht (hu hx)).add hid
  det _ hx := hv.det_step hd hs ht (hu hx)

theorem plate_step {v : Tiny.Wind} {J a}
    (hv : Tiny.Good J B 1 a v) (hd : ∀ t ∈ J, ∀ x ∈ B, cdiv univ (v t) x = 0)
    {s t} (hs : s ∈ J) (ht : t ∈ J) :
    Plate (Tiny.step v s t) :=
  plate_step_of_superset hv hd Subset.rfl hs ht

/-- Path of maps out of the strict unit ball, preserving volume with unit CJet control. -/
structure Chart (F : Tiny.Wind) : Prop where
  ni : NearlyInternalOn (uncurry F) (I ×ˢ B)
  start : EqOn (F 0) id B
  plate (t) (ht : t ∈ I) : Plate (F t)

/-! ### Steering -/

/-- Target for micro steering, in particular close to identity. -/
structure Target (f : AsymptoticVector3 → AsymptoticVector3) (d : ℝ) : Prop where
  reg : RegularOn f B
  small (x) (hx : x ∈ B) : JetBound E (fun y => f y - y) x (d^2)
  volume (x) (hx : x ∈ B) : (jacobianWithin univ f x).det = 1

/-- The chosen pulse realizes the target as endpoint, via trajectories of total velocity. -/
structure Realizes (err : Leak) (b : Tiny.Wind) (f : AsymptoticVector3 → AsymptoticVector3)
    (c : Pulse) (G : Tiny.Wind) : Prop where
  pulse : Active 0 1 c 1
  chart : Chart G
  tracks (x) (hx : x ∈ B) : CTraj (velocity err b c) (fun t => G t x) I
  end_eq : EqOn (G 1) f B

/-- Micro solver; for given leak, works for any suitable background and target. -/
structure Steering (err : Leak) (d : ℝ) where
  control : Tiny.Wind → (AsymptoticVector3 → AsymptoticVector3) → Pulse
  solves {b f} : Background b d → Target f d →
    ∃ G, Realizes err b f (control b f) G
  lip {b f b' f' A} : Background b d → Target f d → Background b' d → Target f' d →
    (∀ t ∈ I, ∀ x ∈ E, ‖b t x - b' t x‖ ≤ A) →
    (∀ x ∈ B, ‖f x - f' x‖ ≤ A) →
    ∀ t, ‖control b f t - control b' f' t‖ ≤ A / d^2
  disc (b : 𝓡 → Tiny.Wind) (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) :
    (∀ z, ‖z‖ < 1 → Background (b z) d ∧ Target (f z) d) →
    (∀ t ∈ I, ∀ x ∈ E, Disc (fun z => b z t x)) →
    (∀ x ∈ B, Disc (fun z => f z x)) →
    ∀ t, Disc (fun z => control (b z) (f z) t)

/-! ### Upgrade of low-degree motion -/

/-- Nominal low-degree command to be replaced. -/
structure Input (p : Pulse) (M : ℝ) : Prop where
  ni : NearlyInternalOn p I
  amp (t) (ht : t ∈ I) : ‖p t‖ ≤ M

/-- Postmap carries nominal trajectories to actual ones, agrees at endpoints. -/
structure Replaces (err : Leak) (b : Tiny.Wind) (p : Pulse)
    (N : ℝ) (c : Pulse) (G : Tiny.Wind) : Prop where
  pulse : Active 0 1 c N
  chart : Chart G
  tracks {J : Set 𝓡} : J ⊆ I → J.OrdConnected →
    ∀ y, MapsTo y J B → CTraj (fun t => VJet.ceval (p t)) y J →
      CTraj (velocity err b c) (fun t => G t (y t)) J
  end_eq : EqOn (G 1) id B

/-- Macro solver; given leak, replace any suitable command (also accommodate background). -/
structure Upgrader (err : Leak) (d M : ℝ) where
  control : Tiny.Wind → Pulse → Pulse
  solves {b p} : Background b d → Input p M →
    ∃ G, Replaces err b p (M / d^2) (control b p) G
  lip {b p b' p' A} : Background b d → Input p M → Background b' d → Input p' M →
    (∀ t ∈ I, ∀ x ∈ E, ‖b t x - b' t x‖ ≤ A) →
    (∀ t ∈ I, ‖p t - p' t‖ ≤ A) →
    ∀ t, ‖control b p t - control b' p' t‖ ≤ A / d^2
  disc (b : 𝓡 → Tiny.Wind) (p : 𝓡 → Pulse) :
    (∀ z, ‖z‖ < 1 → Background (b z) d ∧ Input (p z) M) →
    (∀ t ∈ I, ∀ x ∈ E, Disc (fun z => b z t x)) →
    (∀ t ∈ I, Disc (fun z => p z t)) →
    ∀ t, Disc (fun z => control (b z) (p z) t)

end

end HarmonicTransfer.Asymptotic.CW.Patch

end

end OAI.MathematicalPhysics.NavierStokes
