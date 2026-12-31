module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Air.Radar.Altitude
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Post
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Station
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater.Back.Lift

/-!
# Radar on year ends
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
open Showroom Lander Mirror Air

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes}
variable {m : Actual B p} (t : Timbral m)
variable (v : t.Valid)
variable (a : Band (chart p)) (c : Cabin) (z : a.Ends c.J)
variable [QLinear B.N]
variable (d : SpanW)

attribute [local instance] Podium.minusQ

abbrev radar : Radar (t.root a c).A.op (loft m.A c.V) where
  F := .id _
  s := (t.post v a c z).wash.s
  scale := (t.post v a c z).wash.one
  whisk := (t.post v a c z).wash.whisk

abbrev homeport := letI := (t.root a c).minusQ; (t.radar v a c z).depot d


theorem home_ready (rent : m.toPodium.Rent)
    (sep : Display.Separable a t.pod) :
    (t.homeport v a c z d).Ready := by
  let := (t.root a c).minusQ
  let := (t.root a c).emb.qLinear_codomain
  let E := loft m.A c.V
  let : QLinear E.N := inferInstanceAs (QLinear (t.root a c).A.N.op)
  let := E.qLinear
  let k := t.back a
  let h := v.valid a
  let e := (k.scene c.V).static (h.holds c.V)
  let r := t.radar v a c z
  let A := (t.root a c).A.op
  have still : r.Still d E.armor e.clear.centerTF := {
    all := {
      arrow := by
        intro X Y f
        exact (k.train_static h (.id c.V) z
          (E.R.stored.coeArrow f) d).print
      mul X Y := r.allows_iso d (e.e.F.mul (E.decenter X) (E.decenter Y))
      unit := r.allows_iso d e.e.F.unit
    }
    rank _ := rfl
    onto X := ⟨E.intoCenter.F (A.decenter X), rfl⟩
  }
  refine Radar.ready (t.root_rent a c rent).supply still ?_

  intro X p hp
  let L := (k.scene c.V).act.minus
  obtain ⟨u, hu⟩ := (L.door.free_iff d.property p).mp hp
  obtain ⟨F, f, _, hF, _, rng, banner⟩ := k.lift h sep hu.on
  exact ⟨F, f, hF, banner.cover (.id c.V) z,
    ((L.range_pair d.property f).eq (L.door.cyl F hu)).mpr rng⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
