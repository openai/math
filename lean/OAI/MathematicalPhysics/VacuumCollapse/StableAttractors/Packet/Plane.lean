module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.FourthPathShortDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FourthAxialComplex

/-!
# Local WKB tests and chart comparison (Slice.3)

See `PlaneAPI` for results.
Here h = 1 throughout. On a spacetime spot of the matching size consider
amplitudes with derivative cost 0.63 r, and waves with these amplitudes on
a fixed spacetime carrier (`put`). Thus we can test the positive branch very
locally, including on variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER PS
open scoped Matrix.Norms.Elementwise

/-- Complexified chart action (same convention as Canon). -/
def Glass.actC (G : Glass) (W : Change) (h : X 4 → Ten ℂ)
    (x : X 4) (i : IdS) : ℂ :=
  ⟨G.act W (fun y j => (h y j).re) x i,
    G.act W (fun y j => (h y j).im) x i⟩

abbrev CF := ShortWave.Field

namespace Patch
open scoped Est

variable {S : Scope} (P : Patch S)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def spot (x : ℋ (X 4)) : Prop := S.K.Bd (-0.63 * S.r) (x - P.z.1)

/-- Amplitude with size m on the spot (spacetime slope matched to spot). -/
@[estimate a -m]
def Amp (m : ℝ) (a : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), P.spot x → S.K.Sym (0.63 * S.r) m a x

def ZeroAt (a : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), P.spot x → S.K.Negl (a x)

@[estimate a -m]
def Cost (m : ℝ) (a : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), P.spot x → S.K.Bd m (a x)

section
variable [Cur]

/-- Demodulate at fixed spacetime covector. -/
def drop (τ : ℝ) (u : X 4 → E) (x : X 4) : E :=
  Complex.exp (Complex.I * ((-(X.cons τ P.z.2 ⬝ᵥ x) : ℝ) : ℂ)) • u x

def put (τ : ℝ) (u : X 4 → E) (x : X 4) : E :=
  Complex.exp (Complex.I * (X.cons τ P.z.2 ⬝ᵥ x : ℝ)) • u x

/-- Act on amplitude. -/
def run {ι κ : Type} [Fintype κ] (a : Symbol ι κ) (v : CF κ) : CF ι :=
  fun x => S.plan.prod 1 a (fun z => v z.1) (x, P.z.2)

/-- Branch coordinates of a pulse (demodulated). -/
def out (τ : ℝ) (G : Glass) (u : CF IdS) : CF BIndex :=
  P.run (S.read G 1) (P.drop τ u)

def outY (τ : ℝ) (G : Glass) (u : CF IdS) : CF (Fin 2) :=
  fun x i => P.out τ G u x (.y i)

def outC (τ : ℝ) (G : Glass) (u : CF IdS) : CF (Fin 4) :=
  fun x i => P.out τ G u x (.c i)

end

/-- Local shortwave test: displacement solves wave equation, and is an
amplitude on the given carrier. Temporal frequency near future root. -/
structure Pulse (τ : ℋ ℝ) (G : ℋ Glass) (u : ℋ (CF IdS)) : Prop where
  fits : P.Fits G
  root : S.K.Bd (0.82 * S.r) (τ + G.ham P.z)
  amp : ∃ m, P.Amp m (P.drop τ u)
  wave : P.ZeroAt (ShortWave.P G.wave u)

/-- Family of pulses along a geometry arc, with uniform amplitude order. -/
structure PulseArc (τ : ℋ ℝ) (G : ℋ (ℝ → Glass)) (u : ℋ (ℝ → CF IdS)) : Prop where
  arc : P.Arc G
  pulse (t : ℋ ℝ) : S.K.Bd 0 t → P.Pulse τ (G t) (u t)
  amp : ∃ m, ∀ t : ℋ ℝ, S.K.Bd 0 t → P.Amp m (P.drop τ (u t))
  plot (x : ℋ (X 4)) : P.spot x → S.K.Plot .arc (fun t => u t x)

/-- Comparison to the canonical variation in chart and scale,
with unknown pure gauge correction `V`. Nominal displacement size 0
(no inverse square-root of frequency included yet).
`gain` multiplies pcoeff1 to give variation; `bias` total
scalar subtraction. Errors have growth `m`. -/
structure Canon (τ : ℋ ℝ) (G : ℋ (ℝ → Glass)) (u : ℋ (ℝ → CF IdS))
    (W : ℋ Change) (gain bias : ℋ ℝ) (v : ℋ (CF IdS))
    (V : ℋ (CF (Fin 4))) (m : ℝ) : Prop
    extends P.PulseArc τ G u where
  clean : P.Clean m (G 0)
  nom : P.Amp 0 (P.drop τ (u 0))
  constraint : P.Cost m ((G 0).fr.linCℂ (G 0).g (u 0))
  field : P.Field 10000 W
  gain_ok : S.K.Modt gain
  bias_ok : S.K.Modt bias
  gauge : ∃ c, P.Amp c (P.drop τ V)

  agree : P.Cost m
    (fun x =>
      v x -
      ((gain • S.K.pcoeff .arc (fun t => u t x) 1 - bias • u 0 x) +
       (G 0).actC W (u 0) x + (G 0).fr.Jℂ (G 0).g V x))

/-- Smallness of the canonical *base* variation locally. No
smallness needed for gauge or damping settings. -/
structure Fine (G : ℋ (ℝ → Glass)) (W : ℋ Change) (gain : ℋ ℝ) (a : ℝ) : Prop where
  metric : P.Field a (fun x =>
      gain • S.K.pcoeff .arc (fun t => (G t).g x) 1 +
        (G 0).act W (G 0).g x)
  form (i : Fin 4) : P.Field a (fun x =>
      gain * S.K.pcoeff .arc (fun t => Raw.z ((G t).fr.a x) i) 1 -
        pd i W.l x / 2)
  axes : P.Field a (fun x =>
      gain • S.K.pcoeff .arc (fun t => ((G t).j x, (G t).θ x)) 1)

end Patch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
