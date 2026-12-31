module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Excision
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Contraction

/-! # Setting for diagonal classes -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space

variable {K R : Type} [Field K] [Field R]
variable (T : HTheory K R)
variable {X Y W : Over (spec K)} {d i : ℕ}

lemma pull_bijective (f : X ⟶ Y) [IsIso f] (i : ℕ) : Function.Bijective (T.pull f i) := by
  have l (x) : T.pull (inv f) i (T.pull f i x) = x := by
    rw [← pull_comp_apply, IsIso.inv_hom_id, pull_id_apply]
  have r (x) : T.pull f i (T.pull (inv f) i x) = x := by
    rw [← pull_comp_apply, IsIso.hom_inv_id, pull_id_apply]
  exact ⟨Function.LeftInverse.injective l, Function.RightInverse.surjective r⟩

/-- Smooth proper connected object. -/
structure CSP (X : Over (spec K)) : Prop extends SP X where
  conn : ConnectedSpace X.left.Pt

/-- Square, dimension and point data. -/
structure Square (X : Over (spec K)) (d : ℕ) where
  csp : CSP X
  dim_eq : dim X.left = d
  pt : basePt K ⟶ X
  Y : Over (spec K)
  l : Y ⟶ X
  r : Y ⟶ X
  sq : IsPullback l.left r.left X.hom X.hom
  spY : SP Y
  zero : d = 0 → IsIso (toBase X)

namespace Square

variable (S : Square X d)

abbrev spX := S.csp.toSP

def pair (f g : W ⟶ X) : W ⟶ S.Y :=
  Over.homMk (S.sq.lift f.left g.left (by simp))
    (by rw [← Over.w S.l, ← Category.assoc, IsPullback.lift_fst]; simp)

@[simp] lemma pair_l (f g : W ⟶ X) : S.pair f g ≫ S.l = f :=
  Over.OverMorphism.ext (S.sq.lift_fst ..)
@[simp] lemma pair_r (f g : W ⟶ X) : S.pair f g ≫ S.r = g :=
  Over.OverMorphism.ext (S.sq.lift_snd ..)

abbrev diag := S.pair (𝟙 X) (𝟙 X)
abbrev slice (x : basePt K ⟶ X) := S.pair (toBase X ≫ x) (𝟙 X)

lemma diagonal (hd : 0 < d) : Diagonal d S.l S.r S.diag :=
  ⟨hd, S.spX, S.spY, S.csp.conn, S.dim_eq, S.sq, S.pair_l .., S.pair_r ..⟩

end Square

def Central (S : Square X d) (z : T.H S.Y (2*d)) : Prop :=
  ∀ ⦃i : ℕ⦄ (x : T.H X i), (T.H S.Y).cup (Nat.add_comm (2*d) i) z (T.pull S.r i x) =
    (T.H S.Y).cup rfl (T.pull S.l i x) z

abbrev pointClass (S : Square X d) (z : T.H S.Y (2*d)) :=
  T.pull (S.slice S.pt) (2*d) z

abbrev PD (S : Square X d) (z : T.H S.Y (2*d)) : Prop :=
  GAlg.IsDiagonal (T.pull S.l) (T.pull S.r) (T.pull (S.slice S.pt)) z

variable {T}

namespace Basic

variable (h : T.Basic) (S : Square X d)

lemma slice_right (x : basePt K ⟶ X) (a : T.H X i) :
    T.pull (S.slice x) i (T.pull S.r i a) = a := by
  rw [← pull_comp_apply, Square.slice, Square.pair_r, pull_id_apply]

include h

lemma slice_left (x : basePt K ⟶ X) (hi : i ≠ 0) (a : T.H X i) :
    T.pull (S.slice x) i (T.pull S.l i a) = 0 := by
  rw [← pull_comp_apply, Square.slice, Square.pair_l, pull_comp_apply,
    (h.point.2 i hi).allEq (T.pull x i a) 0, map_zero]

include S in
lemma connected_sq : (T.H X).Connected := h.connected S.spX S.csp.conn

lemma kunneth_sq : GMod.Kunneth (T.cross S.l S.r) :=
  h.kunneth S.spX S.spX S.spY S.sq

lemma pull_slice (x : basePt K ⟶ X) (z : T.H S.Y (2*d)) :
    T.pull (S.slice x) (2*d) z = T.pointClass S z := by
  unfold pointClass
  rw [GAlg.slice_unique (h.connected_sq S) (h.kunneth_sq S)
    (T.pull (S.slice x)) (T.pull (S.slice S.pt))
    (h.slice_left S _) (slice_right S _) (h.slice_left S _) (slice_right S _)]

lemma pd {z} (central : T.Central S z) (nz : T.pointClass S z ≠ 0) : T.PD S z :=
  ⟨h.connected_sq S, h.kunneth_sq S, fun x => central x, h.slice_left S _, slice_right S _, nz⟩

lemma pd_zero (S : Square X 0) : T.PD S (T.H S.Y).one := by
  apply h.pd
  · intro i x
    have := S.zero rfl
    have : S.r = S.l := (cancel_mono (toBase X)).mp (by simp)
    change (T.H S.Y).cup _ (T.H S.Y).one _ = _
    rw [this, GAlg.one_cup, GAlg.cup_one]
  · unfold pointClass
    change T.pull _ 0 _ ≠ 0
    rw [GAlg.Hom.map_one]
    exact fun e => (one_ne_zero (α := R)) ((h.connected_sq S).1 (by simp [e]))

end Basic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
