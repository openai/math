module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Spot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Amp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds

/-!
# Compatibility through recuts

We only ask horizontal compatibility through a **single absolute plan** at
a time, which suffices since `Gain` does not vary with plan. Likewise to recut,
two cut plans with a single wall witness suffice. The latter appears in
`Gain.Firm` as comparison through a common palette. Instead of defining
any mixed-wall charge on the larger category, we require equality when the
objects from the two sides have isomorphic lifts there.

In `rotate` we include the correction by amplitude (to avoid duplication of
formulas in consumers). The reference here is the vista reference.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Depot L} {R : RGov g K L} {G : Galaxy g K}

namespace Gain
open _root_.CategoryTheory

structure Solid (t : Gain D R G) (U : UFrame I) (s : ℕ) (c : I → Multiplier)
    (d : Donor K) (hd : d.p ∉ g.S₀) : Prop where
  through {p : AbsPlan g K} {f x i} : p.OK → (⟨d, f, f⟩ : Visit g K) ∈ p.visits →
    R.ASpot p s x i → ∀ v, (R.hub D x.shape i).Through (orth x.shape).base
      (t.raw (U := U) d hd f c x i v)
  rise {p : AbsPlan g K} {f x i y j} : p.OK → (⟨d, f, f⟩ : Visit g K) ∈ p.visits →
    R.ASpot p s x i → R.ASpot p s y j → x ≤ y → i.tempo ≤ j.tempo →
    ∀ v, t.raw (U := U) d hd f c x i v =
      (R.aUp D p x i y j).pull (t.raw d hd f c y j v)
  rotate {a : Vista g K} {f f' : Fold g.d.Leg} {x i} :
    f.Rotate f' → (a.cut d f).OK → (a.cut d f').OK →
    R.ASpot (a.cut d f) s x i →
    R.ASpot (a.cut d f') s x i →
    ∀ v, (g.amp (a.r - f.lag d.p) : ℂ) • (t.raw (U := U) d hd f c x i v) =
      (g.amp (a.r - f'.lag d.p) : ℂ) • (t.raw d hd f' c x i v)
  wall {a : Vista g K} {f f' : Fold g.d.Leg} {x i y j z k} :
    f.Wall f' → (a.wall d f f').OK →
    R.ASpot (a.cut d f) s x i →
    R.ASpot (a.cut d f') s y j →
    R.ASpot (a.wall d f f') s x i →
    R.ASpot (a.wall d f f') s y j →
    R.ASpot (a.wall d f f') s z k →
    x ≤ z → y ≤ z → i.tempo ≤ k.tempo → j.tempo ≤ k.tempo →
    ∀ X Y, Nonempty ((R.aUp D (a.wall d f f') x i z k).h.obj X ≅
      (R.aUp D (a.wall d f f') y j z k).h.obj Y) →
    ∀ v, t.raw (U := U) d hd f c x i v X = t.raw d hd f' c y j v Y

def Firm (t : Gain D R G) : Prop :=
  ∀ {I : Type} (U : UFrame I) s c d hd, t.Solid U s c d hd

end Gain
end OAI.NumberTheory.Langlands.ArithmeticShtukas
