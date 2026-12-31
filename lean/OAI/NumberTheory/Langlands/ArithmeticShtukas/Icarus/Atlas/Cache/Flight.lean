module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ports
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.PGKit

/-!
# Individual annual forwarding of notes
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

set_option backward.isDefEq.lazyProjDelta false

namespace Icarus

open Place Display Alps PIT Supply
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [JacketKit]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}

namespace Atlas
variable {c d : Cabin}

namespace Cache
open Carrier

variable (z : Cache k n T) (ρ : d.Reindex c) (hc : x.m.toPodium.Charter x.s) (j : J)

private abbrev OnRoute
    (r : (x.t.script (x.host d j)).Record) (yr : (x.actor d j).Garbed r r.tray)
    (e : r = repainted n ρ j)
    {R : Tray} (u : (x.actor c j).Jacket (n c j) R) (v : (x.actor d j).Jacket r R) :=
  Port.Route (port u (x.dye c j)) (port v (x.dye d j))
    (fun {X Y} => x.relay ρ j (X := X) (Y := Y))
    (fun {g h} => z.speed ρ hc j r yr e (g := g) (h := h))

private lemma onRoute_aux
    (r : (x.t.script (x.host d j)).Record) (yr : (x.actor d j).Garbed r r.tray)
    (e : r = repainted n ρ j)
    (R : Tray) (hR : (n c j).tray = R)
    (l : (x.actor c j).Garbed (n c j) R) (s : (x.actor d j).Garbed r R) :
    OnRoute z ρ hc j r yr e l.jacket s.jacket := by
  subst r R
  exact (x.t.courier x.valid x.s (x.host c j) ρ (n c j) l.jacket s.jacket
    hc (z.sound c j)).route (x.weight j) (x.actor c j).seed (x.actor d j).seed
      (x.t.passage_carries x.valid (x.host c j) ρ)

variable (e : n d j = repainted n ρ j)

private lemma onRoute :
    OnRoute z ρ hc j (n d j) (z.raw d j) e (z.caps c j) (z.caps d j) := by
  rw [z.caps_eq, z.caps_eq]
  exact onRoute_aux z ρ hc j _ _ _ _ (z.tray c j) _ _

variable {g h : Grade}
local notation "a" => pearl B.N.op g
local notation "b" => pearl B.N.op h
local notation "R" => x.secondTray T j

structure Flight (p : ParcelNote (x.actor c j) (n c j) R a b)
    (q : ParcelNote (x.actor d j) (n d j) R a b) : Prop where
  peg : z.speed ρ hc j _ (z.raw d j) e p.first = q.first
  num : z.speed ρ hc j _ (z.raw d j) e p.second = q.second
  sound : p.Sound (z.caps c j) (x.dye c j) → q.Sound (z.caps d j) (x.dye d j)
  money : p.Money → q.Money
  roof : x.MovesCut ρ j (X := load x.g.costumer R a b)
    (Carrier.roof (x := x.actor c j) (x.weight j) (hang (z.caps c j)) a b)
    (Carrier.roof (x := x.actor d j) (x.weight j) (hang (z.caps d j)) a b)
  mail : x.MovesMail ρ j (X := (a).aux) (Y := load x.g.costumer R a b) p.mail q.mail

local notation "Ycut" => bin (Graded.v (sky x.g.costumer R)) a b
local notation "Xunit" => tUnit B.N.op

include hc e in
private lemma shingle_eq :
    x.relay ρ j (X := load x.g.costumer R a b) (Y := Ycut)
      ((hang (z.caps c j)).shingle a b) =
      (hang (z.caps d j)).shingle a b := by
  rw [shingle_mark, shingle_mark]
  exact (onRoute z ρ hc j e).shine Xunit Xunit (h-g)

lemma forward (p : ParcelNote (x.actor c j) (n c j) R a b) :
    ∃ q, z.Flight ρ hc j e p q := by
  have o := onRoute z ρ hc j e
  obtain ⟨f,hf,hcvr,hbud⟩ := o.second (g := g) (h := h) p.num
  let q : ParcelNote (x.actor d j) (n d j) R a b :=
    ⟨x.relay ρ j (X := Xunit) (Y := Xunit) p.peg, f,
      x.relay ρ j (X := Xunit) (Y := Ycut) p.bud⟩
  refine ⟨q, o.first p.peg g,hf,?_,?_,?_,?_⟩
  · exact fun hp => ⟨o.ok (X := Xunit) (Y := Xunit) _ hp.peg,
      o.ok (X := Xunit) (Y := Ycut) _ hp.bud, hood_of_rep _ _ (hbud _ hp.rep)⟩
  · exact fun hp => ⟨o.cover _ hp.1,hcvr hp.2⟩
  · erw [Carrier.roof_shingle, Carrier.roof_shingle, ← shingle_eq z ρ hc j e]
    exact x.moves_ker ρ j (X := load x.g.costumer R a b) (Y := Ycut) (x.moves_relay ..)
  · have he : x.relay ρ j (X := Xunit) (Y := load x.g.costumer R a b) p.mail = q.mail :=
      o.pair (X := Xunit) (Y := Xunit) (Z := Ycut) p.peg p.bud
    rw [← he]
    exact x.moves_relay ..

end Cache
end Atlas
end Icarus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
