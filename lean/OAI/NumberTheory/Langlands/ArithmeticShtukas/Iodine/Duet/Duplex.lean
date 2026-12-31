module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine.Duet.Foyer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Camera.Retray
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Bundle

/-!
# D and A packets of the same grammar

Through the same-door result, in EP the readings of
the actual-side pair are eligible for the ratio
calculation: that is, they satisfy the annual
`Passage` condition (see `Permit`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine
open scoped Ac
open Filter LatticeModifications Icarus Atlas Depot Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V}
open Display
variable {e : Bool} {c : Cabin} {j : J}
variable {P Q : Pattern B.N.op}


namespace Duet

variable (q : Duet x e c j)

lemma pair_tab {X} {l : Tab q.dawn X} {r : Tab q.noon X} (h : l.Ditto r) :
    ∃ t : q.Tandem X, l = t.left ∧ r = t.right := by
  induction h with
  | pure X => exact ⟨.pure q _, rfl, rfl⟩
  | one => exact ⟨.one q, rfl, rfl⟩
  | pair _ _ h h' =>
    obtain ⟨a,rfl,rfl⟩ := h
    obtain ⟨b,rfl,rfl⟩ := h'
    exact ⟨a.pair b, rfl, rfl⟩

lemma pair_ticket {l : Ticket q.dawn P} {r : Ticket q.noon P} (h : l.Ditto r) :
    ∃ t : q.Team P, l = t.left ∧ r = t.right := by
  choose t ht using fun i => q.pair_tab (h i)
  exact ⟨⟨t⟩, congrArg Icarus.Ticket.mk (funext fun i => (ht i).1),
    congrArg Icarus.Ticket.mk (funext fun i => (ht i).2)⟩

variable {b b' : Pattern (x.actor c j).B.N} {R : Tray}

abbrev inkA (f : q.fleet.AMat b b') (u : Mor (q.club b) (q.club b')) :=
  (q.fleet.table (x.weight j) b).ReadsA (q.fleet.table (x.weight j) b')
    (fun i => (q.noon.eye (x.weight j)).map (f i).eval) u

abbrev hatch (e : q.T = R) (p : Ticket q.dawn P) (b) :
    Mor (q.canvas.see (pocket x.g.costumer R P)) (q.club b) :=
  ((q.camD.gatehouse q.idD e p b) :)

lemma hatch_eq (p : Ticket q.dawn P) :
    q.hatch rfl p p.pkt = q.dDoor p :=
  ((q.camD.door_eq q.idD p) :)

abbrev loop (p : q.Team P) (r : q.Team Q) (f : q.aLine p r) :
    q.fleet.AMat p.left.pkt r.left.pkt :=
  fun _ => f

lemma loop_eq (p : q.Team P) (r : q.Team Q) (f : q.aLine p r)
    (g : q.fleet.AMat p.left.pkt r.left.pkt)
    (h : ∀ i, Carbon (g i) f) :
    g = q.loop p r f :=
  funext fun i => (h i).eq

lemma duplex {l : Ticket q.dawn P} {l' : Ticket q.dawn Q}
    {r : Ticket q.noon P} {r' : Ticket q.noon Q}
    (h : l.Ditto r) (h' : l'.Ditto r') (hb : b = l.pkt) (hb' : b' = l'.pkt)
    {f : q.fleet.AMat b b} {g : q.fleet.AMat b b'}
    {m m' n n' y}
    (mf : Masks q.a q.camA.ink r r m m')
    (mg : Masks q.a q.camA.ink r r' n n')
    (knot : icon q.canvas (q.camA.snap q.idA r r m') (q.camA.snap q.idA r r' n') = y)
    (cf : ∀ i, Carbon (f i) m)
    (cg : ∀ i, Carbon (g i) n) :
    Mist.Passage (c := q.canvas) (q.hatch rfl l b) (q.hatch rfl l' b')
      (q.inkA f) (q.inkA g) y := by
  obtain ⟨p,rfl,rfl⟩ := q.pair_ticket h
  obtain ⟨u,rfl,rfl⟩ := q.pair_ticket h'
  subst b b'
  rw [q.loop_eq p p _ _ cf, q.loop_eq p u _ _ cg, hatch_eq, hatch_eq]
  exact ((q.sendA p u mf mg knot) :)

lemma postA [HemKit]
    {a : Camera q.noon (x.pages e j) R}
    {i : Image (x.weight j) a.ink q.canvas}
    (fit : q.camA.Retray q.idA a i)
    (tray : q.T = R)
    {l : Lapel B.N.op} {d : l.Wear q.dawn} {r : l.Wear q.noon}
    {u t}
    (same : d.Ditto r)
    (b₁ : b = (d.atOne u).pkt)
    (b₂ : b' = (d.atOne t).pkt)
    {f : q.fleet.AMat b b} {g : q.fleet.AMat b b'}
    {n : ParcelNote q.noon (x.pages e j) R (pearl _ u) (pearl _ t)} {y}
    (s : a.Sign i n y)
    (copy : ∀ j, Carbon (f j) (r.wrapOne n.first) ∧
      Carbon (g j) (r.wrapOne n.second)) :
    Mist.Passage (c := q.canvas)
      (q.hatch tray (d.atOne u) b) (q.hatch tray (d.atOne t) b')
      (q.inkA f) (q.inkA g) (y.knot l) := by
  cases fit
  have hems := HemKit.one _ s.good r
  exact q.duplex (same.atOne _) (same.atOne _) b₁ b₂ hems.peg hems.num (hems.knot s)
    (fun j => (copy j).1) (fun j => (copy j).2)

end Duet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine
