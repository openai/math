module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear

/-!
# Dependence of slot velocity on finite jets

Definitions for [V] F3; see `VelocityAPI` for results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl ER

/-- Order budget to evaluate velocity. -/
def Config.arity (c : Config) : ℕ := 20 * c.D

abbrev DTape (n : ℕ) := Tape (Fin 4) (Data ℝ) n
abbrev GTape (n : ℕ) := Tape (Fin 4) (Ten ℝ) n

variable {c : Config}

/-- Good point of evaluation of a velocity at specified regularity. -/
structure Usable (k : ℕ∞) (f : Frozen) (g : TenF) (v : Rates) (t : ℝ)
    (s : Slots c) : Prop where
  good : Good c v
  valid : s.Valid
  temporal : Temporal (tensor g (s.pose.event t))
  reg : CAt k g (s.pose.event t)
  data : CAt k f.data (s.pose.event t)

/-- Specification of a model for velocity. -/
structure VelSpec (V : DTape c.arity → GTape c.arity → Rates → Slots c → Slots c) : Prop where
  eq : ∀ {f g v t s}, Usable c.arity f g v t s →
    velocity f g v t s =
      V (tape _ f.data (s.pose.event t)) (tape _ g (s.pose.event t)) v s
  smooth : ∀ (a : DTape c.arity) {b : GTape c.arity} {v} {s : Slots c}, Good c v →
    Temporal (unpack b.value) → s.Valid →
    CAt ⊤ (fun x => V x.1 x.2.1 x.2.2.1 x.2.2.2) (a, b, v, s)

/-- Model for velocity. -/
def velocityTape : DTape c.arity → GTape c.arity → Rates → Slots c → Slots c :=
  Classical.epsilon VelSpec

/-- Linear voice coefficient. -/
def voiceLin (f : Frozen) (g : TenF) (v : Rates) (t : ℝ) (z : Frame c) :
    Voices c →L[ℝ] Voices c :=
  fderiv ℝ (fun w => voiceVel f g v t (z, w)) 0

/-- Linearization of velocity. -/
def linVelocity (f : Frozen) (g dg : TenF) (v dv : Rates) (t : ℝ) (s ds : Slots c) :
    Slots c :=
  deriv (fun a : ℝ => velocity f (g + a • dg) (v + a • dv) t (s + a • ds)) 0

namespace VelJet

variable {n : ℕ}

/-- Inputs at the event: settings and metric tapes, rates, slots. -/
abbrev Bundle (c : Config) (n : ℕ) := DTape n × GTape n × Rates × Slots c

def truncate {m : ℕ} (hn : n ≤ m) (b : Bundle c m) : Bundle c n :=
  (b.1.trunc hn, b.2.1.trunc hn, b.2.2)

/-- Variation inputs: field variations at fixed point; rates, time, slots. -/
abbrev Dir (c : Config) (n : ℕ) := DTape n × GTape n × Rates × ℝ × Slots c

/-- Ray-event variation. -/
def jump (z : Frame c) (u : ℝ × Slots c) :=
  X.cons u.1 (fderiv ℝ Pose.center z.1 u.2.1.1)

def tapeSlope {E : Type} [AddCommMonoid E] [Module ℝ E]
    (b : Tape (Fin 4) E (n+1)) (dx : X 4) : Tape (Fin 4) E n :=
  ∑ i, dx i • b.slice i

/-- Include ray-event displacement. -/
def displacement (b : Bundle c (n+1)) (d : Dir c n) : Bundle c n :=
  let dx := jump b.2.2.2.1 d.2.2.2
  (tapeSlope b.1 dx + d.1, tapeSlope b.2.1 dx + d.2.1, d.2.2.1, d.2.2.2.2)

/-- Direction lift; `displacement` as a continuous linear map. -/
def pushDir (b : Bundle c (n+1)) : Dir c n →L[ℝ] Bundle c n :=
  fderiv ℝ (displacement b) 0

end VelJet

/-- Jacobian of slot velocity. Takes variation of coefficient tapes at
fixed point, rate, time, and slots. Includes displacement of the ray
event. -/
def velJac (a : DTape (c.arity+1)) (b : GTape (c.arity+1)) (v : Rates) (s : Slots c) :
    (DTape c.arity × GTape c.arity × Rates × ℝ × Slots c) →L[ℝ] Slots c :=
  (fderiv ℝ (fun p => velocityTape p.1 p.2.1 p.2.2.1 p.2.2.2)
    (VelJet.truncate (Nat.le_succ _) (a, b, v, s))).comp (VelJet.pushDir (a, b, v, s))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
