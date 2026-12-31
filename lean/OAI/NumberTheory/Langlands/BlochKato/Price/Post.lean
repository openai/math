module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PairMap
public import OAI.NumberTheory.Langlands.BlochKato.Price.Ground

/-! # Coupon maps pass through extensions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac
variable {I : Type} {s t : Set I}
variable {C : Ac} [Tensor C]

section
variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K]
variable {P : Pre O K s} {Q : Pre O K t}

namespace Pre.Hom

variable (g : P.Hom Q)

abbrev carry (i : s) :
    TFun (P.venue i) (Q.venue (Set.inclusion g.incl i)) :=
  (g.site i).tfun _ _

theorem linear_carry (i) : VLinear (g.carry i) :=
  (g.site i).linear ..

theorem stamp_carried_mul {i} (F : TFun C (P.venue i)) (X Y) :
    stamp ((F.seq (g.carry i)).mul X Y).hom = g.site i (stamp (F.mul X Y).hom) :=
  ((g.site i).clear_mul _ _ (F X) (F Y)).left ((g.carry i).map _)

theorem stamp_carried_unit {i} (F : TFun C (P.venue i)) :
    stamp (F.seq (g.carry i)).unit.hom = g.site i (stamp F.unit.hom) :=
  ((g.site i).clear_unit _ _).left ((g.carry i).map _)

theorem gate_map (i j a b x) :
    g.map (P.gate i j a b x) =
      Q.gate (Set.inclusion g.incl i) (Set.inclusion g.incl j)
        (g.site i a) (g.site j b) (g.map x) := by
  rw [gate_apply, g.act, g.act, gate_apply]

end Pre.Hom

namespace PairMap
variable {i j : s} {B : TFun C.op (P.venue i)} {A : TFun C (P.venue j)}
  (m : PairMap P i j B A)

def after (g : P.Hom Q) :
    PairMap Q (Set.inclusion g.incl i) (Set.inclusion g.incl j)
      (B.seq (g.carry i)) (A.seq (g.carry j)) where
  ne := fun h => m.ne (Subtype.ext (congrArg (fun p : t => p.val) h))
  val := g.map.toAddMonoidHom.comp m.val
  lives f := by
    intro p hp
    by_cases h : p.val ∈ s
    · let l : s := ⟨_, h⟩
      change Q.act (Set.inclusion g.incl l) (Q.S (Set.inclusion g.incl l)).e
        (g.map (m.val f)) = _
      rw [← (g.site l).e, ← g.act, m.lives f l hp]
      rfl
    · exact g.outside h _
  pre f a := (congrArg g.map (m.pre f a)).trans (g.act ..)
  post f a := (congrArg g.map (m.post f a)).trans (g.act ..)
  tensor f a := by
    change g.map (m.val _) = _
    rw [m.tensor, g.gate_map, g.t, g.stamp_carried_mul, g.stamp_carried_mul]
    rfl
  unit := by
    change g.map (m.val _) = _
    rw [m.unit, g.gate_map, g.u, g.stamp_carried_unit, g.stamp_carried_unit]

@[simp] theorem val_after (g : P.Hom Q) {X Y} (f : Mor X Y) :
    (m.after g).val f = g.map (m.val f) := rfl

end PairMap
end

variable {k : Type} [NormedField k] [IsUltrametricDist k]
  {P : Pre (o k) (o k) s} {q : Charge P} {w : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
theorem Ground.lift_gate (g : Ground P q w) (i j a b x) :
    g.lift (P.gate i j a b x) =
      g.room.toPre.gate i j a b (g.lift x) := by
  rw [Pre.gate_apply, g.lift_act, g.lift_act, Pre.gate_apply]

namespace PairMap
variable {i j : s} {B : TFun C.op (P.venue i)} {A : TFun C (P.venue j)}
  (m : PairMap P i j B A)

def toGround (g : Ground P q w) :
    PairMap g.room.toPre i j B A where
  ne := m.ne
  val := g.lift.toAddMonoidHom.comp m.val
  lives f := fun l hl =>
    (g.lift_act ..).symm.trans (congrArg _ (m.lives f l hl))
  pre f a := (congrArg g.lift (m.pre f a)).trans (g.lift_act ..)
  post f a := (congrArg g.lift (m.post f a)).trans (g.lift_act ..)
  tensor f a := by
    change g.lift (m.val _) = _
    rw [m.tensor, g.lift_gate, g.lift_t]
    rfl
  unit := by
    change g.lift (m.val _) = _
    rw [m.unit, g.lift_gate, g.lift_u]
    rfl

@[simp] theorem val_toGround (g : Ground P q w) {X Y} (f : Mor X Y) :
    (m.toGround g).val f = g.lift (m.val f) := rfl

end PairMap
end OAI.NumberTheory.Langlands.BlochKato.Price
