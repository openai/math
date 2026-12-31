module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tape
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Cache

/-!
# The annual route equations

Package the small portion of a courier station consumed by Icarus,
as well as the specific laws we need. Instantiation on the actual
passage will then be a single defeq check.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace Icarus

open PIT Supply Yard
open scoped Ac

variable {K : Ac.{0}} [Tensor K]

structure Port (G : Graded K Grade) where
  b : Bench
  wire : TFun K b.N
  suit : Suit (G.moveAlong wire)
  dye : Coat.Medium b.A
  seed : b.S.Region

abbrev port {E : Costumer K} {S : Script} {x : Costume E S} {a : S.Record} {R : Tray}
    (j : x.Jacket a R) (d : ink x) : Port (sky E R) where
  b := x.B
  wire := x.wire
  suit := dress j.coat
  dye := d
  seed := x.seed

namespace Port

variable {G : Graded K Grade} (p q : Port G) {X Y Z : K}

abbrev M (X Y : K) := p.b.Arr (p.wire X) (p.wire Y)

abbrev peg := p.M (tUnit _) (tUnit _)

abbrev pair (f : p.M X Y) (g : p.M X Z) : p.M X (bip Y Z) :=
  f ≫ₐ p.b.F.map (p.wire.map bip.inl) + g ≫ₐ p.b.F.map (p.wire.map bip.inr)

abbrev shine (X Y : K) (g : Grade) :=
  p.b.F.map (emboss p.wire X Y (G.v g) (stampMark p.suit.coat g))

abbrev Cover {X Y} (f : p.b.Arr X Y) := p.b.s.Supports p.seed f

abbrev UnitAtom := pearl p.b.N
abbrev Wired (g : Grade) : Atom p.b.N Grade := ⟨g,p.wire (tUnit K)⟩

abbrev edge (g h) := Ent p.suit.R p.b.A (p.UnitAtom g) (p.UnitAtom h)
abbrev num (g h) := Ent p.suit.R p.b.A (p.Wired g) (p.Wired h)

variable {g h : Grade}

abbrev bud (g h) := p.M (tUnit K) (tUnit K ⊗ₒ G.v (h-g))

abbrev tie (f : p.num g h) : p.edge g h :=
  Ent.seq (y := p.Wired g) (Ent.ofEq _ _ rfl (p.b.F.map p.wire.unit.hom))
    (Ent.seq (y := p.Wired h) f (Ent.ofEq _ _ rfl (p.b.F.map p.wire.unit.inv)))

abbrev pin (g) (f : p.peg) : p.num g g := Ent.ofEq _ _ rfl f

abbrev Bud (f : p.num g h) (b : p.bud g h) : Prop :=
  p.suit.coat.Rep f (.mk (b ≫ₐ p.b.F.map (p.wire.mul ..).inv))

structure Route (send : ∀ {X Y}, p.M X Y → q.M X Y)
    (car : ∀ {g h}, p.edge g h → q.edge g h) : Prop where
  ok {X Y : K} (f : p.M X Y) : p.dye.ok f → q.dye.ok (send f)
  cover (f : p.peg) : p.Cover f → q.Cover (send f)
  pair {X Y Z : K} (f : p.M X Y) (g : p.M X Z) : send (p.pair f g) = q.pair (send f) (send g)
  shine (X Y : K) (g : Grade) : send (p.shine X Y g) = q.shine X Y g
  first (f : p.peg) (g : Grade) : car (p.tie (p.pin g f)) = q.tie (q.pin g (send f))
  second {g h : Grade} (f : p.num g h) : ∃ f' : q.num g h,
    car (p.tie f) = q.tie f' ∧
    (p.Cover f.arr → q.Cover f'.arr) ∧
    (∀ b, p.Bud f b → q.Bud f' (send b))

end Port
end Icarus

namespace Yard.Courier

open PIT Icarus
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] (q : Courier) (w : ℝ) (r : q.d.S.Region) (s : q.d'.S.Region)

abbrev here : Port q.ambient where
  b := q.D.B
  wire := q.spine
  suit := q.dress
  dye := q.medium w
  seed := r

abbrev there : Port q.ambient where
  b := q.D'.B
  wire := q.spine'
  suit := q.dress'
  dye := q.medium' w
  seed := s

local notation "X₀" => q.here w r
local notation "X₁" => q.there w s

set_option backward.isDefEq.lazyProjDelta false

variable {g h : Grade}

private lemma tie (f : (X₀).num g h) :
    q.car ((X₀).tie f) = (X₁).tie (g := g) (h := h) (q.car f) :=
  q.car_thread (g := h-g) f (sub_self g).symm (sub_self h).symm (by simp) (by simp)

private lemma pin (g : Grade) (f : (X₀).peg) :
    q.car ((X₀).pin g f) = (X₁).pin g (q.send f) :=
  q.car_nail f (sub_self g).symm

lemma route (h : q.emb.Carries r s) :
    Port.Route X₀ X₁ (fun f => q.send f) (fun f => q.car f) where
  ok _ hr := q.send_ok hr
  cover _ hr := q.send_support h hr
  pair f g := q.fuse f g
  shine := q.emboss_mark
  first f g := (tie q w r s _).trans (congrArg _ (pin q w r s g f))
  second {g t} f := by
    refine ⟨q.car f,tie q w r s f,q.car_support h,?_⟩
    intro b hb
    have e := q.raft (X := tUnit _) (Y := tUnit _) (g := t-g) b
    unfold Port.Bud
    erw [← e]
    exact q.car_rep hb

end Yard.Courier
end OAI.NumberTheory.Langlands.ArithmeticShtukas
