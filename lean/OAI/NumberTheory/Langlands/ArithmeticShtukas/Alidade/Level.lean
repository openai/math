module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Lens
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Gaze

/-!
# Flow lens
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade
open AbsPlan

variable {p p' : AbsPlan g K} {x y : Palette g.clock mainU}
    {n : ℕ} {i j : R.Pad mainU} {X Y : Col → g.clock.Color}
    {l f : Fold g.d.Leg}

open Film.Fountain _root_.CategoryTheory Wall.Ordnance.ChartBook.Bounty
variable [Serre.Available.{0}] {D : Depot L} {r : Q.RHitch R} {q : Fuel} {m : Multiplier}
variable {t t' : Ray g d} {B C : Forecourt Q.scope} {c : Face}
    {border : Legend.Patch Q.scope}

def level (r : Q.RHitch R) (m : Multiplier) (src : Q.film.Fountain D) :
    Lens D R d Q where
  pay i _ s _ T A := src.flow A T (width m) (arrow r mainU m) i s

omit [Serre.Available] in
lemma grows (m : Multiplier) :
    Tendsto (width m) (Draw.frame mainU).f atTop :=
  (Draw.after mainU).limits (width_far _ m)

theorem Primed.shot (h : Primed r q) (a : Lens.Aims t p R n x i) (m : Multiplier) :
    Q.film.Shot (R.coupon _) Q.dials g.dimensions x.shape x.shape (fun _ => t.terrain Q)
      (width m) (arrow r mainU m) i (t.cost p.vista) := by
  have s := (h.finale a.look.legal mainU m).shot a.look.ne (a.look.fits h.up)
  rwa [slotScale_single _ a.look.slots] at s

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
