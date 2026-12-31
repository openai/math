module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthRefTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Regularity of the tuned feedback law

Based on the FIR and jet estimates. For metric fields near `gStar`
in powers on the working cylinder, we need:

* The changes in settings, and their linearization. These output
  very slow fields globally, even for moderately fast metrics.
* Rough regularity of the acceleration residual on those metrics,
  for closing in powers.
* At such metrics, first variations and their detection via plots,
  even for a past test (for the homogeneous test of Close).

Here changes are for a metric *increment* (hence settings also as
increments). The LawArcKit results, phrased for *full* metrics,
include a settings comparison (freeze) directly related to
ChangesKit.patch; also data estimates and the key arc test (F_arc).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open ER

variable [Epoch]

section Now
variable [Cur]

/-- Settings increments as a function of the metric increment.
The cosmological term is zero for this law and is omitted. -/
def changes (v : TenF) : X 4 → Aux ℝ × Ten ℝ :=
  let r := law.freeze (gStar + v)
  fun x => (r.a x - frozenStar.a x, r.f x - frozenStar.f x)

/-- Linearization at the nominal metric. -/
def linChanges (v : TenF) : X 4 → Aux ℝ × Ten ℝ :=
  let r := varFreeze v (scaleCoeff v)
  fun x => (r.a x, r.f x)

end Now

local notation "Ω" => (workV 20)
local notation "Ωg" => (View.all K (X 4))

/-- Regularity of `changes`. -/
structure ChangesKit : Prop where
  lam : Ev (∀ g, (law.freeze g).lam = 0)
  zero : Ev (changes 0 = 0)

  rough {y : ℝ} {h : ℋ TenF} (hh : (Ω).Band 0 1.01 y h) (hy : y ≤ -10) :
    (Ωg).Band 0 0 (y + 3) (changes h)

  band {y : ℝ} {h : ℋ TenF} (hh : (Ω).Low 2 y h) (hy : y ≤ -10) :
    (Ωg).Band 0 0 (y + 0.000001) (changes h)

  quadratic {y : ℝ} {h : ℋ TenF} (hh : (Ω).Band 0 1.01 y h) (hy : y ≤ -10) :
    (Ωg).Band 0 0 (2*y + 5) (changes h - linChanges h)

  agrees {h h' : ℋ TenF} {τ : RefTime}
      (hh : (Ω).Band 0 1.01 (-10) h) (hh' : (Ω).Band 0 1.01 (-10) h')
      (he : τ.Agrees Ω h h') :
    τ.Agrees Ωg (changes h) (changes h')

  plot {h : ℋ (ℝ → TenF)}
      (hh : ∀ t : ℋ ℝ, K.Bd 0 t → (Ω).Band 0 1.01 (-10) (h t)) (hp : (Ω).Plot .arc h) :
    (Ωg).Plot .arc (fun t => changes (h t))

  patch {h h' : ℋ TenF}
      (hh : (Ω).Band 0 1.01 (-10) h) (hh' : (Ω).Band 0 1.01 (-10) h')
      (he : (View.of K readPatch).Null (h - h')) :
    (Ωg).Null (changes h - changes h')

/-- Linearized settings at the nominal metric. -/
structure LinChangesKit : Prop where
  rough {y : ℝ} {h : ℋ TenF} (hh : (Ω).Band 0 1.01 y h) :
    (Ωg).Band 0 0 (y + 3) (linChanges h)

  band {y : ℝ} {h : ℋ TenF} (hh : (Ω).Low 2 y h) :
    (Ωg).Band 0 0 (y + 0.000001) (linChanges h)

  add {h h' : ℋ TenF} (hh : (Ω).Cap 1.01 h) (hh' : (Ω).Cap 1.01 h') :
    Ev (linChanges (h + h') = linChanges h + linChanges h')

  smul {h : ℋ TenF} (hh : (Ω).Cap 1.01 h) (t : ℋ ℝ) :
    Ev (linChanges (t • h) = t • linChanges h)

  agrees {h h' : ℋ TenF} {τ : RefTime}
      (hh : (Ω).Cap 1.01 h) (hh' : (Ω).Cap 1.01 h')
      (he : τ.Agrees Ω h h') :
    τ.Agrees Ωg (linChanges h) (linChanges h')

  plot {h : ℋ (ℝ → TenF)}
      (hh : ∀ t : ℋ ℝ, K.Bd 0 t → (Ω).Cap 1.01 (h t)) (hp : (Ω).Plot .arc h) :
    (Ωg).Plot .arc (fun t => linChanges (h t))

/-- Regularity of the acceleration residual. -/
structure LawFKit : Prop where
  rough {x : ℝ} {h : ℋ TenF} (hh : (Ω).Band 0 x (-10) h)
      (hx : eps0 ≤ x) (hx' : x ≤ 1.01) :
    (Ω).Band 0 x 1 (law.F (gStar + h))

  agrees {h h' : ℋ TenF} {τ : RefTime}
      (hh : (Ω).Band 0 1.01 (-10) h) (hh' : (Ω).Band 0 1.01 (-10) h')
      (he : τ.Agrees Ω h h') :
    τ.Agrees Ω (law.F (gStar + h)) (law.F (gStar + h'))

  plot {h : ℋ (ℝ → TenF)}
      (hh : ∀ t : ℋ ℝ, K.Bd 0 t → (Ω).Band 0 1.01 (-10) (h t)) (hp : (Ω).Plot .arc h) :
    (Ω).Plot .arc (fun t => law.F (gStar + h t))

/-- Tests on the law and linearized law at full metrics. -/
structure LawArcKit : Prop where
  data {y : ℝ} {g : ℋ TenF}
      (hg : (Ω).Band 0 1.01 y (g - gStar)) (hy : y ≤ -10) :
    (workV 55).Band 0 0 (y + 3) ((law.freeze g).data - frozenStar.data)

  varData {x : ℝ} {g h : ℋ TenF}
      (hg : (Ω).Band 0 1.01 (-10) (g - gStar)) (hh : (Ω).Cap x h) :
    (Ωg).Cap 0 (law.varFreeze g h).data

  freeze {g g' : ℋ TenF}
      (hg : (Ω).Band 0 1.01 (-10) (g - gStar)) (hg' : (Ω).Band 0 1.01 (-10) (g' - gStar))
      (he : (View.of K readPatch).Null (g - g')) :
    (Ωg).Null ((law.freeze g).a - (law.freeze g').a) ∧
    (Ωg).Null ((law.freeze g).f - (law.freeze g').f)

  /-- Identification of first arc coefficient on the past.

  Suppose first coefficient agrees there with h up to a moderate scalar.
  Then after applying law.F it agrees with the linearization on h, with
  the same factor. Agreement in powers also in all derivatives. -/
  F_arc {G : ℋ (ℝ → TenF)} {h : ℋ TenF} {R : ℋ ℝ} {x : ℝ}
      (hG : ∀ t : ℋ ℝ, K.Bd 0 t → (Ω).Band 0 1.01 (-10) (G t - gStar))
      (hp : (Ω).Plot .arc G) (hh : (Ω).Cap x h) (hR : K.Modt R)
      (h1 : (Ω).past.Null (K.pcoeff .arc G 1 - R • h)) :
    (Ω).past.Null (K.pcoeff .arc (fun t => law.F (G t)) 1 - R • law.linF (G 0) h)

/-- Regularity package, provided by theorem `lawKit`. -/
structure LawKit : Prop where
  changes : ChangesKit
  lin : LinChangesKit
  F : LawFKit
  arc : LawArcKit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
