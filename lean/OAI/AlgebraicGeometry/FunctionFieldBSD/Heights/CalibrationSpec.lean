module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Rat
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.NearZero
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.NeronTateHeight
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Pic

@[expose] public section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD
open La Sel

variable {p : ℕ} [Fact p.Prime]

/-- Valuation assignment at the ends of the Laurent line, for a fixed
Poincaré extension. The laws on valuations are only needed on points
lying above the geometric local condition. -/
structure Calibration (f : Family (Line.win p)) (h : f.Aη.ratPt →+ f.Dη.ratPt →+ ℚ)
    (C : Condition f.A) {B : Biext f.A f.D} {y : f.D.ratPt} (E : Depot.Skein B.flip y) where
  val (v : Bool) : E.G.pt (tipg p v) → ℤ
  add (v : Bool) (a b : E.G.pt (tipg p v)) :
    E.p.pt _ a ∈ C.geo v → E.p.pt _ b ∈ C.geo v →
    val v (a + b) = val v a + val v b
  toric (v : Bool) (z : (AGp.GmGroup (G p)).pt (tipg p v)) :
    val v (E.i.pt _ z) = HahnSeries.order (Ink.toric _ z).val.val
  frob (v : Bool) (a : E.G.pt (tipg p v)) :
    E.p.pt _ a ∈ C.geo v → val v (E.G.map _ (tipg_map_φL p v) a) = val v a
  height (e : E.G.ratPt) (he : C.loc (E.p.pt _ e) = 0) :
    ((∑ v, val v (E.G.ratMap (tipg p v) e) : ℤ) : ℚ) =
      h (f.ratA (E.p.pt _ e)) (f.ratD y)

class HeightCalibration : Prop where
  exists_calibration {p : ℕ} [Fact p.Prime] (f : Family (Line.win p))
    (h : f.Aη.ratPt →+ f.Dη.ratPt →+ ℚ)
    (hh : IsHeight _ _ _ f.Pη h)
    (C : Condition f.A) (hc : NearZero f C)
    {B : Biext f.A f.D} (hp : B.pic = f.P) {y : f.D.ratPt}
    (E : Depot.Skein B.flip y) :
    Nonempty (Calibration f h C E)
  surjective {p : ℕ} [Fact p.Prime] {A D : AGp (Sp (G p))}
    {B : Biext D A} {y : D.ratPt} (E : Depot.Skein B y) :
    Function.Surjective (E.p.pt (Sp.pt (RingHom.id (G p))))

end OAI.AlgebraicGeometry.FunctionFieldBSD
