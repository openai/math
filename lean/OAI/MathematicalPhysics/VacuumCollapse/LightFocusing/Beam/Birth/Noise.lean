module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Forecast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Signals.Playback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Drawing the Gaussian baseline

`q` is a global torus matrix symbol respecting a bundle law.
We do not assume a smooth symbol square root; just pointwise PSD
and a hard annulus. For any session ask for one collection of
initial Gaussian signals with two properties:

1. pull together in one disk to get a sound tape for the local
   covariance. This lets us reuse ordinary torus theory of Rh;
2. apply a packed map, compatible to top order, and even modulo a veil:
   we get preparations for the packed output covariance.

The actual geometric construction characterizes its outputs by the
premise of 2, using property 1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix
open Pack SmoothBranching.Micro SmoothBranching.DeckStat.Rh SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped ComplexConjugate
sb_fix_matrix

section

variable [Freq] {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]
local notation "N" => Freq.N

structure Paintable (F : PBun Y I) (q : Spect I) : Prop where
  rapid : RapidSym 0 q
  band : ∃ a b : ℝ, 0 < a ∧ Ev (∀ z, q z ≠ 0 → eucl z.2 ∈ Set.Icc (a*N) (b*N))
  pos : Ev (∀ z, (q z).PosSemidef)
  reality : Ev (∀ x ξ i j, q (x, -ξ) i j = conj (q (x, ξ) i j))
  sync : Ev (Synced 0.7 F F q)

open SmoothBranching.DeckStat.Rh.Signals

structure Casted (S : Session) (F : PBun Y I) (q : Spect I) (u : Stock I) : Prop where
  pack : Signals.Pack S u
  tape {m : PM Y} (i : Disk Y) :
    PMask 0.6 m → (∀ j, i ≠ j → m j = 0) →
      ∃ T : Tape I, Sound S T ∧
        Ev (∀ z : PS 3, T.q z = m i z.1 ^ 2 • q z) ∧
        Veil S (send (F.glue m (pcut Y)) (play u) - play T.run)

  launch {J : Type} [Fintype J] {G : PBun Y J} {r r' : Spect J} {y : Shot (J → ℝ)}
    (a : MSym 3 I J) :
    HomGood 0 (fun _ : ℝ => a) →
    (∀ x ξ, ξ ≠ 0 → ∀ j i, a (x,-ξ) j i = conj (a (x,ξ) j i)) →
    Synced 0.7 F G a →
    Ev (∀ (i : Disk Y) (z : PS 3), z.1 ∈ orbit i 0.6 →
      a z * q z * (a z)ᴴ = r z) →
    Forecast G r r' →
    Veil S (y - send (qt 0 (homCut a) ∘ₗ F.proj) (play u)) →
    Ready S r' (fun ω => reel (y ω))

end

class NoiseAPI : Prop where
  noise [Freq] [Later] (S : Session) {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]
    {F : PBun Y I} {q : Spect I} (h : Paintable F q) : ∃ u, Casted S F q u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth
