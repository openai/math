module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.TrimInput
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Rotary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI

-- internal

/-!
# Velocity via the trace

Smoothness on the trace arena, including the coefficients in the
affine voice system. Shared by trim estimates and their applications.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg.Trace

set_option autoImplicit false

@[expose] public section
noncomputable section

open Function Source Cyl ER
open scoped Accelerate

variable {c : Config}

section
variable (b : Rates) (z : Cfg.Trace c)

def rate : Slots c := velocityTape z.2.2 z.2.1 b z.1
def output (v : Voices c) : Voices c := (rate b ((z.1.1, v), z.2)).2
def linear : Voices c →L[ℝ] Voices c := fderiv ℝ (output b z) 0
def source : Voices c := output b z 0

theorem arena_open : IsOpen (Cfg.arena c) := /-impl-/
  Wheel.Lens.open_valid.preimage
    (show Continuous (fun z : Cfg.Trace c ↦ (z.1.1.1, z.2.1)) by fun_prop)

variable {b} (hb : Source.Good c b)
include hb

lemma rate_reg : COn ⊤ (rate b) (Cfg.arena c) := /-impl-/
  fun z h ↦ (smooth_velocityTape z.2.2 hb h.2 h.1).comp z
    (contDiffAt_snd.snd.prodMk
      (contDiffAt_snd.fst.prodMk (contDiffAt_const.prodMk contDiffAt_fst)))

variable {z}
lemma output_reg (hz : z ∈ Cfg.arena c) : CAt ⊤ (uncurry (output b)) (z, 0) := /-impl-/
  ((rate_reg hb ((z.1.1, 0), z.2) hz).comp (z, 0)
    ((contDiffAt_fst.fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd)).snd

lemma linear_reg : COn ⊤ (linear b) (Cfg.arena c) := /-impl-/
  fun _ h ↦ (output_reg hb h).fderiv contDiffAt_const (by simp)

lemma source_reg : COn ⊤ (source b) (Cfg.arena c) := /-impl-/
  fun z h ↦ (output_reg hb h).comp (f := fun x ↦ (x, 0)) z (contDiffAt_id.prodMk contDiffAt_const)

end

section
variable {v : Rates} {g : TenF} {f : Frozen} {t : ℝ} {s : Slots c}
  (h : Usable c.arity f g v t s)
include h

theorem voiceVel_output :
    (fun w ↦ voiceVel f g v t (s.1, w)) = output v
      (s, tape _ g (s.pose.event t), tape _ f.data (s.pose.event t)) := /-impl-/
  funext fun w ↦ congrArg Prod.snd (velocity_eq (h.change w))

theorem voiceLin_linear :
    voiceLin f g v t s.1 = linear v
      (s, tape _ g (s.pose.event t), tape _ f.data (s.pose.event t)) := /-impl-/
  congrArg (fun f ↦ fderiv ℝ f 0) (voiceVel_output h)
end

variable {x : Cfg c} {b : Rates} {f : Frozen} {v : ℝ → Voices c} {t : ℝ}
    (h : Usable c.arity f x.lab b t (x.tune v t))
include h

theorem rhs : x.rhs b f t = output b (x.trace f v t) := /-impl-/
  voiceVel_output h

theorem sys : x.system b f t = linear b (x.trace f v t) := /-impl-/
  voiceLin_linear h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg.Trace
