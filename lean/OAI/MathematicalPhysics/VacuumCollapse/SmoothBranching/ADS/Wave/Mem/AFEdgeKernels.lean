module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTotal

/-!
# Ordered interactions of multiplier type

Reflecting proof (ADS). The zero-time **through** kernel and
the **diagonal** part of the flat kernel are both position multipliers in
spinor coordinates. In contrast, the mixing part of the flat kernel contains
rotations. Here are elementary laws used with the through and diagonal terms.

* Ket slots first, then bra slots. This order is also used in the flat
  interaction `Pack.afO`.
* `diagBox`: the `afWeight` part at L = 0.
* `throughBox`: uses `oval`, taking the limit at the singularity only **after**
  integrating against an angular density.
* `ThroughBoxTheory`: laws. In particular the through form **itself** can
  be recovered from the regularized multiplier on spinors, and both forms admit
  duals tested in one slot. Used in computing the interaction of patches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

section
variable [Zoom]

/-- Pair form of a real weight on two spinors. -/
def duoBox (a : Duo → K) (x y w z : Rad) : KC :=
  kip2 (pair w z) (fun p => a p • pair x y p)

/-- Diagonal part of the ordered interaction. -/
def diagBox (x y w z : Rad) : KC :=
  duoBox (afWeight 0) x y w z

/-- Ordered self through interaction. -/
def throughBox (x y w z : Rad) : KC :=
  kip2 w (mADens (Through.oval (mρ y z)) x)

/-- Regularized weight for `throughBox`. -/
def throughWeight (ε : K) (p : Duo) : K :=
  erg p.1 * erg p.2 * Through.kernel ε ((Pack.dir p.1).1 ⬝ᵥ (Pack.dir p.2).1)

/-- Polarized matrix-element laws used for both forms.
The witness in `dual` is sufficient for integral manipulations in one slot.
No smoothness is required of that witness. -/
structure BoxCore (F : Rad → Rad → Rad → Rad → KC) : Prop where
  fst {y w z : Rad} (hy : RadNice y) (hw : RadNice w) (hz : RadNice z) :
    CLinOn RadNice (fun x => F x y w z)
  snd {x w z : Rad} (hx : RadNice x) (hw : RadNice w) (hz : RadNice z) :
    CLinOn RadNice (fun y => F x y w z)
  third {x y z : Rad} (hx : RadNice x) (hy : RadNice y) (hz : RadNice z) :
    CAntiOn RadNice (fun w => F x y w z)
  fourth {x y w : Rad} (hx : RadNice x) (hy : RadNice y) (hw : RadNice w) :
    CAntiOn RadNice (fun z => F x y w z)
  swap {x y w z : Rad}
      (hx : RadNice x) (hy : RadNice y) (hw : RadNice w) (hz : RadNice z) :
    F x y w z = F y x z w
  herm {x y w z : Rad}
      (hx : RadNice x) (hy : RadNice y) (hw : RadNice w) (hz : RadNice z) :
    conj (F x y w z) = F w z x y
  dual {x y z : Rad} (hx : RadNice x) (hy : RadNice y) (hz : RadNice z) :
    ∃ b : Rad, Lifts b ∧ ∀ w : Rad, RadNice w → F x y w z = kip2 w b
  lifts {X R : Type} [Reps X R] {U : Set X} {x y w z : X → Rad} {p : ℝ}
      (hx : ∀ t ∈ U, RadBand p (x t)) (hy : ∀ t ∈ U, RadBand p (y t))
      (hw : ∀ t ∈ U, RadBand p (w t)) (hz : ∀ t ∈ U, RadBand p (z t))
      (lx : LiftPacket x U) (ly : LiftPacket y U)
      (lw : LiftPacket w U) (lz : LiftPacket z U) :
    LiftsOn (fun t => F (x t) (y t) (w t) (z t)) U
  arc {x y w z : K → Rad} {p : ℝ}
      (hx : ∀ t ∈ delta, RadBand p (x t)) (hy : ∀ t ∈ delta, RadBand p (y t))
      (hw : ∀ t ∈ delta, RadBand p (w t)) (hz : ∀ t ∈ delta, RadBand p (z t))
      (ax : Arc x) (ay : Arc y) (aw : Arc w) (az : Arc z) :
    Arc (fun t => F (x t) (y t) (w t) (z t))

/-- Additional property for forms of multiplier type. -/
structure BoxLaws (F : Rad → Rad → Rad → Rad → KC) : Prop extends core : BoxCore F where
  overlap {x y w z : Rad}
      (hx : RadNice x) (hy : RadNice y) (hw : RadNice w) (hz : RadNice z)
      (h : F x y w z ≠ 0) :
    ∃ z : Sp, ∃ i, x z i ≠ 0 ∧ w z i ≠ 0

end

class ThroughBoxTheory : Prop where
  through_laws [Zoom] : BoxLaws throughBox
  diag_laws [Zoom] : BoxLaws diagBox
  throughBox_approx [Zoom] {x y w z : Rad}
      (hx : RadNice x) (hy : RadNice y) (hw : RadNice w) (hz : RadNice z)
      (p : ℝ) :
    ∃ q : ℝ, ∀ ε : K, 0 < ε → Price q ε →
      Price p (duoBox (throughWeight ε) x y w z - throughBox x y w z)

export ThroughBoxTheory (through_laws diag_laws throughBox_approx)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
