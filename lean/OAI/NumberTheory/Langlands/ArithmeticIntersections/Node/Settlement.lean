module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Registry

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Station
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Receiver

/-!
# Node assembly and scene payload

Can expose a receiver at each console. Thus sample systems are *the*
tight limits, and link all arrays with nonescaping displacement (array
not necessarily a calculated expression). Disintegration represents the
strong limit family whenever it exists samplewise everywhere. All this is
at pre-realization node stage, on tables (fixed representatives of rows).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

namespace Console

/-- Exactly the fields of `Receiver`, specifying the same site as `D`. -/
structure Frames (D : Console R i) where
  rows : Row.Limit P.V.ultra (fun r => (P.K r.2).cat) L.cat
  row_rep {a A} : R.Rep a A → rows.Rep (fun r => a r.2) A
  mark {A B} (e : Row.Iso A B) (r : Tick) {x y f} :
    R.Mark e r.2 (f : Row.Iso x y) → rows.Mark e r f
  S : ∀ j : P.Ix i, LMS (P.K j.n).cat
  f : ∀ j : P.Ix i, LMS.Resize j.ref 1 (S j)
  lim (e) : VLimit rows (fun r => S (seed e r)) (D.site e)

abbrev Frames.receiver {D : Console R i} (F : Frames D) : Receiver R i :=
  ⟨F.rows, F.row_rep, F.mark, F.S, F.f, D.site, F.lim⟩

/-- Receiver giving the full payload, all scenes represented. -/
structure Playback (D : Console R i) extends Frames D where
  plays {a A} {ha : R.Rep a A} {x u} : toFrames.receiver.Rx ha x u → D.d.Represents u
  link_iff {a A} {ha : R.Rep a A} {x z} :
    D.Link ha x z ↔ ∃ u, toFrames.receiver.Rx ha x u ∧ D.d.Rel z u

variable {D : Console R i} (H : Playback D)

/-- Every samplewise tight array is linked. Here `signals` transports into
the system rebased at heat, so tameness measures displacement relative to heat. -/
theorem Playback.receive {a A} (ha : R.Rep a A) (x : P.Data i a)
    (h : ∀ e, BT.Tame P.V.ultra (H.receiver.signals x e)) : ∃ z, D.Link ha x z := by
  obtain ⟨_, hx⟩ := H.receiver.receive ha x h
  obtain ⟨_, hz⟩ := H.plays hx
  exact ⟨_, H.link_iff.mpr ⟨_, hx, hz⟩⟩

end Console

structure Station.Loaded (S : Station P L) : Prop where
  rows : S.reg.toLimit = stackLimit P.K L
  plays (i : I) : Nonempty (S.D i).Playback

/-- Stronger Node interface. -/
class Settlement : Prop where
  exists_loaded {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
      (P : Raw I C) (h : P.Sound) (L : LabelCat C P.stack) [L.Law] :
    ∃ S : Station P L, S.Loaded
  good {I : Type} [Fintype I] [Nonempty I] {C : Ac.{0}} [Tensor C] [Rows C]
      {P : Raw I C} {L : LabelCat C P.stack} [L.Law] (S : Station P L) : S.world.Good

theorem Settlement.api [Settlement] : NodeAPI where
  exists_world P h L _ := by
    obtain ⟨S, _⟩ := Settlement.exists_loaded P h L
    exact ⟨_, Settlement.good S⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
