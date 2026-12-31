module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Focus

/-!
Given focus, the emission criterion for the projector
is exactly transmission.
-/
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Focused
open LatticeModifications _root_.CategoryTheory Filter DG PIT Emission

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable [Serre.Available.{0}]
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {W : Correspondences x y}
variable (h : Focused P W)

section
variable {c d} {f : x.Arrow c d}

private def dispatch (g : P.Sale f) : Dispatch b W f where
  peg := g.peg
  legal := g.legal
  num := g.num
  matchesEntry := by
    filter_upwards [h,g.sail] with i a r
    obtain ⟨ok,t⟩ := a
    exact (t ..).mp (r ok)

private def sale (g : Dispatch b W f) : P.Sale f where
  peg := g.peg
  legal := g.legal
  num := g.num
  sail := by
    filter_upwards [h,g.matchesEntry] with i a r
    obtain ⟨_,t⟩ := a
    exact fun _ => (t ..).mpr r

end

include h in
private lemma enables_iff : Enables b W ↔ P.Admits :=
  ⟨fun k => ⟨k.grown,fun _ _ _ => (k.supply ..).map (sale h)⟩,
    fun k => ⟨k.grown,fun _ _ _ => (k.sale ..).map (dispatch h)⟩⟩

variable {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {C : Type*} [Category* C]
variable {X : (x.core.seeds eff).Rep C} {Y : (y.core.seeds eff).Rep C}

variable {a : P.Admits} {e : Enables b W}

private def carry (z : Relays e X Y) : (a.signal eff).Carry X Y where
  iso v := z.iso v.1 v.2
  isIso f := by
    cases f with
    | @horizontal c d f r => exact fun g => (z.horizontal c d f (dispatch h g) r).1
    | @vertical c s t f =>
        intro
        exact show IsIso (𝟙 (Y.obj (a.image c,s))) from inferInstance
  commute f := by
    cases f with
    | @horizontal c d f r => exact fun g => (z.horizontal c d f (dispatch h g) r).2
    | @vertical c s t f =>
        intro
        exact (Category.id_comp _).trans (z.vertical _ _)

private def relays (z : (a.signal eff).Carry X Y) : Relays e X Y where
  iso _ _ := z.iso _
  horizontal c d f g r :=
    let v := Graph.BoxEdge.horizontal (G := x.core.graph) (H := relief eff)
      (x := c) (y := d) f r
    ⟨z.isIso v (sale h g), z.commute v (sale h g)⟩
  vertical c _ _ r :=
    let v := Graph.BoxEdge.vertical (G := x.core.graph) (H := relief eff) c r
    (Category.id_comp _).symm.trans (z.commute v ())

variable {ι : Type} {L : Lab ι}
variable {m : Seal.Mode} {A : Screen x eff L} {B : Screen y eff L}

include h
public theorem transmits_iff {r : ℝ} {F : (A.sec m).C ⟶ (B.sec m).C} :
    Transmits b W m A B r F ↔ P.Emits m A B r F :=
  ⟨fun k => ⟨k.shows,(enables_iff h).mp k.enables,k.matchesSeeds.map (carry h)⟩,
    fun k => ⟨k.shows,(enables_iff h).mpr k.admits,k.carries.map (relays h)⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Focused
