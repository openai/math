module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.IodineAngle

/-!
# EP duets

In EP pose, common syntax on D and Actual sides gives agreement on
which wires are to be used to read the ambient operators of the
peg argument. The main lemma here is `sameGate`.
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
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet}

open Display
variable {e : Bool} {c : Cabin} {j : J}

abbrev ActorA (x : Atlas F B U V) (e) (j) := (x.finish e).actor j

abbrev PageD (x : Atlas F B U V) (c) (j) :=
  (x.t.script (x.host c j)).Record

section
variable {R : Tray} {r : PageD x c j}
variable (d : (x.actor c j).Jacket r R)
variable (a : (ActorA x e j).Jacket (x.pages e j) R)

abbrev eyeD :=
  cameraD x.valid x.s (x.host c j) d (x.weight j)

abbrev eyeA :=
  cameraA x.s x.polished a

abbrev photoD (w : Pass x e c) :
    Image (x := x.actor c j) (x.weight j) (eyeD d).ink (w.assay.canvas j) :=
  w.imageD j

variable (h : Slip x e c)

abbrev photoA :
    Image (x := ActorA x e j) (x.weight j) (eyeA a).ink (h.pass.assay.canvas j) :=
  h.imageA j _

end

open Yard

structure Duet (x : Atlas F B U V) (e : Bool) (c : Cabin) (j : J) where
  slip : Slip x e c
  T : Tray
  r : PageD x c j
  d : (x.actor c j).Jacket r T
  a : (ActorA x e j).Jacket (x.pages e j) T

namespace Duet
variable (q : Duet x e c j)

abbrev twin : x.t.Twin x.s (x.host c j) where
  valid := x.valid
  polished := x.polished
  T := q.T
  d := q.r
  n _ := x.pages e j
  z := q.slip.z j
  JD := q.d
  JA _ := q.a

abbrev fleet := q.twin.fleet
abbrev boat := q.fleet.toBoat

abbrev dawn (_ : Duet x e c j) := x.actor c j
abbrev noon (_ : Duet x e c j) := ActorA x e j
abbrev camD := eyeD q.d
abbrev camA := eyeA q.a

set_option backward.isDefEq.respectTransparency.types false in
/-- Common-wired literal pair of tabs, with linked frame changes.
On the D side, `fixed` is the cabinwise constant wire. -/
structure Tandem (X : B.N.op) where
  right : Tab q.noon X
  frame : q.dawn.wire.Frame X (q.boat.fixed right.aux)
  clear {d : ink q.dawn} : Still q.dawn d → lit q.dawn d frame.iso
  through : ∃ u, q.boat.Link frame.iso.inv (fun _ => right.iso.inv) u

variable {q} {X Y : B.N.op}

namespace Tandem

abbrev left (r : q.Tandem X) : Tab q.dawn X where
  aux := q.boat.fixed r.right.aux
  frame := r.frame
  clear s := r.clear s

variable (q) in
abbrev pure (X : B.N.op) : q.Tandem X where
  right := .pure _ _
  frame := (Tab.pure q.dawn X).frame
  clear s := (Tab.pure q.dawn X).clear s
  through := ⟨_,q.boat.link_id _⟩

variable (q) in
abbrev one : q.Tandem (tUnit _) where
  right := .one _
  frame := (Tab.one q.dawn).frame
  clear s := (Tab.one q.dawn).clear s
  through := ⟨_,q.fleet.link_spine_unit.inv⟩

abbrev pair (r : q.Tandem X) (s : q.Tandem Y) : q.Tandem (X ⊗ₒ Y) where
  right := r.right.pair s.right
  frame := (r.left.pair s.left).frame
  clear t := (r.left.pair s.left).clear t
  through := by
    obtain ⟨_,h⟩ := r.through
    obtain ⟨_,k⟩ := s.through
    exact ⟨_, (q.fleet.link_spine_mul X Y).inv.seq (h.tensor k)⟩

end Tandem

variable (q) in
structure Team (P : Pattern B.N.op) where
  both (y : P.idx) : q.Tandem (P.term y).aux

variable {P : Pattern B.N.op}

abbrev Team.left (r : q.Team P) : Ticket q.dawn P :=
  ⟨fun y => (r.both y).left⟩

abbrev Team.right (r : q.Team P) : Ticket q.noon P :=
  ⟨fun y => (r.both y).right⟩

end Duet

omit [Serre.Available] [Brew] [Blend] [GenericKit] in
section
omit [Wires.ExtensionKit] in
private lemma expand {K : Ac.{0}} [Tensor K] {d : Costumer K} {S}
    {x : Costume d S} {r : S.Record} {T} (a : Camera x r T)
    {P : Pattern K} (p : Ticket x P) :
    (a.gate p).hom =
      ∑ y, (x.wire.map (bipro.proj (tiles d T P) y) ≫ₐ (p.tile T y).iso.inv)
        ≫ₐ (a.stage p).incl y := by
  calc
    _ = (a.gate p).hom ≫ₐ (∑ y, (a.stage p).proj y ≫ₐ (a.stage p).incl y) := by
      rw [BiproData.total, Mor.seq_aid]
    _ = _ := by simp only [Mor.seq_sum, ← Mor.seq_assoc, Camera.gate_out]

set_option backward.isDefEq.respectTransparency.types false in
private lemma link_sum {q : Boat} {X Y : q.N} {ι : Type} [Fintype ι]
    {f : ι → Mor X Y} {g : ι → q.Cable X Y}
    (h : ∀ j, ∃ h, q.Link (f j) (g j) h) :
    ∃ h, q.Link (∑ j, f j) (fun i => ∑ j, g j i) h := by
  choose a k using h
  unfold Boat.Link at k
  choose u ef eg _ using k
  refine ⟨_, ∑ j, u j, ?_, ?_, rfl⟩
  · simp only [ef, AF.map_sum]
    rfl
  · intro i
    simp only [eg, AF.map_sum]
    rfl

end

namespace Duet.Team

variable {q : Duet x e c j} {P : Pattern B.N.op}

abbrev tile (r : q.Team P) (y) : q.Tandem (tiles x.g.costumer q.T P y) :=
  (r.both y).pair (.pure q _)

lemma relay (r : q.Team P) :
    ∃ h, q.boat.Link (q.camD.gate r.left).hom
      (fun _ => (q.camA.gate r.right).hom) h := by
  erw [expand, expand]
  apply link_sum
  intro y
  obtain ⟨_,ht⟩ := (r.tile y).through
  have h := q.fleet.link_map (bipro.proj (tiles x.g.costumer q.T P) y)
  have k := q.boat.link ((q.boat.stack₀ (fun z => (r.left.tile q.T z).aux)).incl y)
  exact ⟨_, ((h.seq ht).seq k :)⟩

end Duet.Team

namespace Duet

variable (q : Duet x e c j) {P : Pattern B.N.op}

abbrev lobby :=
  q.boat.ev (x.weight j) (q.dawn.wire (pocket x.g.costumer q.T P))

abbrev dGate (p : Ticket q.dawn P) :
    Mor (q.lobby (P := P)) (q.fleet.Hall (x.weight j) p.pkt) :=
  (q.boat.sp (x.weight j) (q.boat.D.B.F.map (q.camD.gate p).hom) :)

abbrev aGate (r : q.Team P) :
    Mor (q.lobby (P := P)) (q.fleet.Hall (x.weight j) r.left.pkt) :=
  (q.boat.rinse (x.weight j) (q.boat.A.B.F.map (q.camA.gate r.right).hom) :)

lemma sameGate (r : q.Team P) :
    q.dGate r.left = q.aGate r := by
  obtain ⟨f,h⟩ := r.relay
  exact ((h.seesD (x.weight j)).eq.trans (h.seesA (x.weight j)).eq.symm :)

lemma reads {R : Pattern B.N.op} (p : q.Team P) (r : q.Team R)
    {f : p.right.line r.right (x.pages e j)} {g}
    (mask : Masks q.a q.camA.ink p.right r.right f g) :
    (q.fleet.table (x.weight j) p.left.pkt).ReadsA (q.fleet.table (x.weight j) r.left.pkt)
      (fun _ => (q.noon.eye (x.weight j)).map f.eval)
      (q.boat.rinse (x.weight j) (q.camA.plank p.right r.right g) :) :=
  ⟨fun _ => q.camA.plank p.right r.right g, q.boat.seesA (x.weight j) _ _ _, fun _ =>
    ((q.camA.plank_fit (x.weight j) p.right r.right g f mask).2 :)⟩

end Duet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine
