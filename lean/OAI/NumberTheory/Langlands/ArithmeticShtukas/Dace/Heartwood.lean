module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Window
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.WireMatch

/-!
# Rebase at the standard core payload
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

variable {t : Twin} {σ : Strait t} {ρ : Jacquard a M} {τ : Jacquard o M} {Ω : M}

variable (v : JointWord a t) {L : Metal}

open Brine Bark

abbrev heartwood : JointCell a t :=
  ⟨v, (Bark.unit a.br).left⟩

abbrev heartIso (a : Room K r) (i : a.I) :=
  (a.br.B i).F.iso (a.br.salt i).wire.unit

def heartParcel (a : Room K r) :
    Galley.Parcel (joint r) (tUnit _) (Bark.unit a.br).left :=
  ⟨fun i => (heartIso a i).hom, .of_forall fun _ => Stored.supports_passive ..⟩

theorem arr_heartParcel : (heartParcel a).arr = a.br.Ws.F.map (unity a.br) :=
  a.br.cast_wire _ _ (unity a.br)

abbrev heartArrow : a.bow.Arrow _ _ (header v) (heartwood v) :=
  (heartParcel a).arrow v

abbrev girth : cell (header v) ⟶ cell (heartwood v) :=
  (jointDock a t).send (heartArrow v)

namespace Window

variable {v}
variable (i : Window σ v L)

abbrev chestnut (ρ : Jacquard a M) (Ω : M) :=
  (due ρ Ω (price i.p (header v)) (lot (canon a t) i.p (heartwood v))).map i.mint.up

abbrev center :=
  see (v := heartwood v) (p := i.p) i.draw i.white

abbrev wire :=
  move (canon a t) i.p (heartArrow v)

abbrev light :=
  i.mint.up.map (cost i.wire)

theorem beats :
    i.look.map (girth v) ≫ i.center.hom = i.seen.hom ≫ i.light :=
  see_map (v := heartwood v) i.draw i.white i.white (heartArrow v)

theorem match_wire :
    Match a.U i.wire := by
  apply Match.wr
  apply Match.wl
  exact wireMatch (M := a.bow.M) (a.bow.grain v (header v).X)
    (a.bow.grain v (heartwood v).X) rfl (heartIso a)

theorem rebound (h : Abundant σ ρ Ω) :
    (i.cash ρ Ω).Visa (i.chestnut ρ Ω) i.light :=
  ((h.money i.wide).slide (h.flush.buoy i.white) i.match_wire).map i.mint.up

end Window

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
