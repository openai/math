module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.HornGate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Ramp

/-! # Restrict a till link -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG

variable {I D ι : Type} {M : Machine I} [AddCommGroup D] {P : Playbill M D ι}

lemma restrict_abacus {σ : Type} [Finite σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}
    {G : Graph} {f : G.Map P.seeds} {r} {a : Abacus M D (Probe.Line ℚ d)}
    (v : a.Valid P s r f)
    {c : Cut P.grove} {G' : Graph} {g : G'.Map (c.bill P).seeds} (u : G'.Map G)
    (e : g.comp (c.widen P) = u.comp f) :
    a.Valid (c.bill P) s r g where
  calibrated := v.calibrated
  pos := v.pos
  scaled := v.scaled
  packet := v.packet
  seed x := by
    change a.stamp.Fits _ ((P.grove.sheet ((g.comp (c.widen P)).obj x)).box)
    rw [e]
    exact v.seed (u.obj x)

lemma restrict_faired {H J : Heart} {T : Type} [SmallCategory T] {G G' : Graph}
    {R : Roll G T H.C} {S : Roll G T J.C} {x y r : ℝ}
    (q : Roll.Faired H J R S x y r) (u : G'.Map G) :
    Roll.Faired H J (R.pre u) (S.pre u) x y r := by
  obtain ⟨N,A,B,a,b,f,g,h,k,⟨i⟩,e⟩ := q
  exact ⟨N,A,B,a,b,f,g,h,k,⟨⟨fun {x} => i.live (i := u.obj x),
    fun x => i.iso (u.obj x), fun x => i.test (u.obj x), fun t => i.edge (u.map t)⟩⟩,e⟩

variable {J E κ : Type} {N : Machine J} [AddCommGroup E] {Q : Playbill N E κ}

lemma restrict_link {f : P.seeds.Map Q.seeds} {L p r}
    (t : TillLink P Q f L p r)
    {c : Cut P.grove} {d : Cut Q.grove}
    {g : (c.bill P).seeds.Map (d.bill Q).seeds}
    (e : g.comp (d.widen Q) = (c.widen P).comp f) :
    Nonempty (TillLink (c.bill P) (d.bill Q) g L p r) := by
  refine ⟨⟨_, t.d,t.s,t.t,t.route,t.covers,t.a,t.b,t.x,t.y,
    restrict_abacus t.src (c.widen P) rfl,
    restrict_abacus t.tgt _ e,?_,?_⟩⟩
  · rw [c.count]
    exact fun x => t.high ((c.widen P).obj x)
  · rw [c.count,d.count]
    change Roll.Faired _ _ _ ((t.b.roll Q).pre (g.comp (d.widen Q))) _ _ _
    rw [e]
    exact restrict_faired t.faired (c.widen P)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

/-! # A cut-down booth -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications PIT _root_.CategoryTheory DG Tyrol Teller Wall

-- Avoid expanding playbill-dependent DG objects
set_option backward.isDefEq.lazyProjDelta false

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] {Q : Counter S σ}
    {X Y : Booth Q}

lemma gateDirect [CanvasLaw] [CastLaw] [Chord.PlayLaw]
    {n m} (x : X.Valid n) (y : Y.Valid m)
    {u f} (p : Direct X.scene Y.scene u f)
    {v g} (q : Direct X.desk.scene Y.desk.scene v g)
    (login : u.comp Y.login = X.login.comp v)
    (z : Zoned X Y (.strict v)) :
    X.Gate Y f :=
  horn_gate x y (strict_iff.mpr p) (strict_iff.mpr q)
    (congrArg Walk.strict login) z

structure CutDoor (X : Booth Q) where
  left : Cut X.A.grove
  right : Cut X.desk.B.grove
  key : (left.bill X.A).seeds.Map (right.bill X.desk.B).seeds
  square : key.comp (right.widen X.desk.B) = (left.widen X.A).comp X.login

namespace CutDoor
variable (c : CutDoor X)

@[instance_reducible] def booth : Booth Q where
  A := c.left.bill X.A
  desk := ⟨c.right.bill X.desk.B,X.desk.bill⟩
  login := c.key

lemma valid {n} (x : X.Valid n) : c.booth.Valid n where
  polished := c.left.polished X.A x.polished
  on_ := ⟨x.on_.bond,c.right.polished X.desk.B x.on_.polished⟩
  paid := x.paid
  link := restrict_link x.link.some c.square

abbrev ramp : Away c.booth.scene X.scene :=
  c.left.ramp X.A _

variable [CanvasLaw] [CastLaw] {n : ℕ}

lemma direct (x : X.Valid n) :
    Direct c.booth.scene X.scene (c.left.widen X.A) c.ramp :=
  c.left.direct x.polished.toProduction

lemma gate [Chord.PlayLaw] (x : X.Valid n) :
    c.booth.Gate X c.ramp :=
  gateDirect (c.valid x) x (c.direct x)
    (c.right.direct x.on_.polished.toProduction)
    c.square.symm
    ⟨.strict c.right.graph, .id _, (Walk.box_strict ..).symm, fun _ _ => rfl⟩

lemma isIso (x : X.Valid n) (d : X.scene.Dense .direct (c.left.widen X.A)) :
    IsIso c.ramp :=
  (c.direct x).isIso (trim (c.valid x).polished.toProduction) (trim x.polished.toProduction) d

end CutDoor
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
