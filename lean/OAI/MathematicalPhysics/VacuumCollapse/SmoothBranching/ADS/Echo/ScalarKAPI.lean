module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.ConeSound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.D2
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KField

/-!
# Scalar wave primitive in the zoom calculus

The weak sine formula `Sound` has a solution even though the sources
can jump; this gives a parametrix for the scalarized operator.
We can solve the chiral system by using the same formula componentwise.

This interface (ADS qecho) puts **no microlocal restrictions** on
the input other than smoothness through the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc WCart

namespace ChimeK

variable [Zoom]

abbrev Voice := KESU → KC

def wave (f : Voice) (x : KESU) : KC :=
  D2.wave KC.I (f x) (TT.kJet f x)
    (fun i j => kEderiv i (kEderiv j f) x)

def difference {A : Type} [Sub A] [SMul K A] (b : KESU → A) (x : KESU) : A :=
  (2 * K.pi)⁻¹ • (b x - b (KESU.shift (-(2 * K.pi)) x))

abbrev Input := KESU → RHS KC
abbrev Chord := KESU → M3 KC

def normal (x : KESU) : V3 KC :=
  KC.ofK ∘ KS3.xyz x.2

structure Source (bp bm : Input) : Prop where
  smoothPlus : SmoothZ bp KESU.half
  smoothMinus : SmoothZ bm KESU.half
  plus : ∀ x ∈ KESU.half, Stf (bp x).1 ∧ TT.kQ KC.I bp x = 0
  minus : ∀ x ∈ KESU.half, Stf (bm x).1 ∧ TT.kQ (-KC.I) bm x = 0
  seam : ∀ x, KESU.z x = 0 → FluxMatch KC.I (normal x) (bp x) (bm x)

def reflect (bm : Input) : Input :=
  TT.kFlipB bm ∘ KESU.opposite

structure SoundVec (bp bm vp vm : Input) : Prop where
  matrix : ∀ i j, Sound
    (fun x => (bp x).1 i j) (fun x => (bm x).1 i j)
    (fun x => (vp x).1 i j) (fun x => (vm x).1 i j)
  vector : ∀ i, Sound
    (fun x => (bp x).2 i) (fun x => (bm x).2 i)
    (fun x => (vp x).2 i) (fun x => (vm x).2 i)

def plus (vp : Input) : Chord :=
  fun x => D2.back KC.I (vp x) (TT.kJet vp x)

def minus (vm : Input) : Chord :=
  TT.kFlip (plus vm ∘ KESU.opposite)

structure Solution (bp bm : Input) (cp cm : Chord) : Prop where
  smoothPlus : SmoothZ cp KESU.half
  smoothMinus : SmoothZ cm KESU.half
  plus : ∀ x ∈ KESU.half, Stf (cp x) ∧ TT.kD KC.I cp x = difference bp x
  minus : ∀ x ∈ KESU.half, Stf (cm x) ∧ TT.kD (-KC.I) cm x = difference bm x
  seam : ∀ x, KESU.z x = 0 → Match (normal x) (cp x) (cm x)

end ChimeK

open ChimeK

class ScalarTheory : Prop where
  exists_sound [Zoom] {bp bm : Voice} :
    SmoothZ bp KESU.half → SmoothZ bm KESU.half →
    ∃ vp vm, Sound bp bm vp vm

  equation [Zoom] {bp bm vp vm} :
    Sound bp bm vp vm →
    Set.EqOn (wave vp) (difference bp) KESU.half ∧
    Set.EqOn (wave vm) (difference bm) KESU.half

  lifts [Zoom] {X R : Type} [Reps X R] {s : Set X} {bp bm vp vm : X → Voice} {r : ℝ} :
    (∀ x ∈ s, Sound (bp x) (bm x) (vp x) (vm x)) →
    (∀ x ∈ s, RegularZ r (bp x) KESU.half) →
    (∀ x ∈ s, RegularZ r (bm x) KESU.half) →
    LiftsOn (Function.uncurry bp) (s ×ˢ KESU.half) →
    LiftsOn (Function.uncurry bm) (s ×ˢ KESU.half) →
    LiftsOn (Function.uncurry vp) (s ×ˢ KESU.half) ∧
    LiftsOn (Function.uncurry vm) (s ×ˢ KESU.half)

  chiral [Zoom] {bp bm vp vm} :
    Source bp bm → SoundVec bp (reflect bm) vp vm →
    Solution bp bm (plus vp) (minus vm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
