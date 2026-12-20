module

public import OAI.NumberTheory.BSD.C07.Trial.Reading

/-!
# The probability step interface

Main results:
* existence of an empirical phase;
* accessibility (both directions) and synchronization for phase events;
* the probabilistic endgame of calibration, from positivity on phase events.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open Set MeasureTheory Filter HeckeWeil.AR
open scoped Quaternion RealInnerProductSpace

variable {B B' : Box} {L L' : Type*} [RankLat L] [RankLat L']
variable {C : Ctx B L} {C' : Ctx B' L'}

namespace Reading

variable (O : Reading C) (O' : Reading C')

/-- A lattice relation synchronizing trial readings.

Frequency thresholds (in both directions) have synchronized implementations.
Positive outcomes match up to a displacement of the threshold depending on slope.
No need for a common perspective, independence, or even the same underlying box.
-/
structure Sync (R : L → L' → Prop) (excepts : Set Index) (shift : ℝ → ℝ) (aux : Box) : Prop where
  closed : IsClosed {p : L × L' | R p.1 p.2}
  bot : R ⊥ ⊥
  top : R ⊤ ⊤
  inf {x x' y y'} : R x x' → R y y' → R (x ⊓ y) (x' ⊓ y')
  sup {x x' y y'} : R x x' → R y y' → R (x ⊔ y) (x' ⊔ y')
  freq (a : ℝ) (s : Set ℝ) (hs : s = Iic a ∨ s = Ioi a) :
    ∃ x x', O.D.Represents x (O.t ⁻¹' s) ∧ O'.D.Represents x' (O'.t ⁻¹' s) ∧ R x x'
  finite : excepts.Finite
  hit (p : Index) (hp : p ∉ excepts) (e e' : ℝ)
      (heq : e' = e + shift p.1.1.ell)
      (h : p.1.1.Good B e) (h' : p.1.1.Good B' e') (ha : p.1.1.Good aux e) (k : Sig) :
    R (C.hit (C.batch p) e k) (C'.hit (C'.batch p) e' k)

/-- Phase mask in dual event convention. -/
def mask (s : Set (ℝ × ℍ)) : L :=
  O.D.cut (O.phase ⁻¹' s)

/-- Mass-vector observable: the mean of V (without dividing by total mass),
on a phase event. Stated by rank formula so it's ready to equate to a mixed
entry of the cone length form. -/
def contrast (i : C.I) (e : ℝ) (s : Set (ℝ × ℍ)) : ℍ :=
  ∑ q, ((∑ σ, sign σ * len (O.mask s ⊓ C.hit i e (q, σ))) / (4 * (C.dial i).b)) • qb q

/-- Positivity input: PSD form integrated on each phase event. -/
def Positive (i : C.I) (e : ℝ) : Prop :=
  ∀ (s : Set (ℝ × ℍ)), MeasurableSet s → ∀ v : ℍ,
    2 * ⟪v, O.contrast i e s⟫ ≤
      (∫ p in O.phase ⁻¹' s, O.nu p * O.weight (C.dial i) e p ∂O.D.mass) +
      ‖v‖ ^ 2 * ∫ p in O.phase ⁻¹' s, O.weight (C.dial i) e p ∂O.D.mass

end Reading

class Probability : Prop where
  exists_reading {L : Type 1} [RankLat L] {B : Box} {C : Ctx B L} :
    C.OK → Nonempty (Reading C)
  obs {L : Type 1} [RankLat L] {B : Box} {C : Ctx B L} (O : Reading C) :
    O.D.Observable O.phase
  sync {L L' : Type 1} [RankLat L] [RankLat L'] {B B' : Box}
      {C : Ctx B L} {C' : Ctx B' L'} {O : Reading C} {O' : Reading C'}
      {R : L → L' → Prop} {exc sh aux} (hsync : O.Sync O' R exc sh aux)
      {s : Set (ℝ × ℍ)} (hs : MeasurableSet s) :
    R (O.mask s) (O'.mask s)
  contrast {L : Type 1} [RankLat L] {B : Box} {C : Ctx B L} {O : Reading C}
      {i : C.I} {e : ℝ} (he : (C.dial i).Good B e) (h : O.Positive i e)
      {s : Set (ℝ × ℍ)} (hs : MeasurableSet s) :
    O.contrast i e s = ∫ p in O.phase ⁻¹' s,
      O.weight (C.dial i) e p • Real.sqrt (O.nu p) • O.γ p ∂O.D.mass
  unit {L : Type 1} [RankLat L] {B : Box} {C : Ctx B L} {O : Reading C}
      {i : C.I} {e : ℝ} (he : (C.dial i).Good B e) (h : O.Positive i e)
      (deep : (C.dial i).ell * B.h < e) :
    O.IsUnit

end OAI.NumberTheory.BSD.C07.Trial
