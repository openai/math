module

public import OAI.NumberTheory.Langlands.AG.ChowRat.CrossProof.CrossKit

/-!
# Diagonal normalization and action
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG


namespace ChowRat
namespace CrossProof

open Space ChowBuild

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable [Orientation k] [ChowCharge k] [Gear k]

variable {X Y Z W : Space k} {d : ℕ}

section

variable [QP X] [QP Z]
variable (hs : Smooth (toPt X)) (hd : PureDim X d)
include hs hd

lemma via_cap {i : Z ⟶ X} (α : Op i) :
    α.eval (rrClass X) = A.cap i (multiplier X) (α.eval (fundamental X)) := by
  rw [← (Gear.RR.multiplier_eval hs hd).1, ← A.cap_id, Op.eval, A.act_cap, Category.comp_id]

lemma value_bij (i : Z ⟶ X) : Function.Bijective (fun α : Op i => α.eval (rrClass X)) := by
  simp_rw [via_cap hs hd]
  refine Function.Bijective.comp ?_ ((hs.bsmooth_pt hd).duality.bijective i)
  exact (Module.End.isUnit_iff _).mp ((Gear.RR.multiplier_eval hs hd).2.map (A.cap i))

lemma value_iff {i : Z ⟶ X} (α : Op i) (z : CH Z) (m : A X)
    (hm : m * multiplier X = 1) :
    α.eval (rrClass X) = z ↔ α.eval (fundamental X) = (A.pull i m).eval z := by
  rw [via_cap hs hd,← A.cap_id, A.cap_pull, Category.id_comp]
  constructor
  · rintro rfl
    rw [← Module.End.mul_apply, ← map_mul, hm, map_one]
    rfl
  · intro h
    rw [h, ← Module.End.mul_apply, ← map_mul, mul_comm, hm, map_one]
    rfl

end

variable {i : Z ⟶ X} {f : Y ⟶ X} {a : W ⟶ Z} {b : W ⟶ Y}

section

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChowCharge k] [Gear k]

lemma vary_right (f : Y ⟶ X) :
    IsPullback prod.snd (prod.map (𝟙 X) f) f prod.snd :=
  .of_bot (prod.isPullback X Y).flip rfl (prod.isPullback X X).flip

lemma gra (f : Y ⟶ X) :
    IsPullback f (prod.lift f (𝟙 Y)) (doublePoint X) (prod.map (𝟙 X) f) :=
  .of_bot (IsPullback.id_vert f) rfl (vary_right f).flip

lemma woven (q : IsPullback a b i f) :
    IsPullback (prod.lift a b) b (prod.map i (𝟙 Y)) (prod.lift f (𝟙 Y)) := by
  refine .of_right q ?_ (vary_left i Y)
  exact prod.hom_ext q.w rfl

lemma diag_pb (q : IsPullback a b i f) :
    IsPullback (b ≫ f) (prod.lift a b) (doublePoint X) (prod.map i f) :=
  (woven q).flip.paste_horiz (gra f)

end

variable [QP X] [QP Y] [QP Z]

/-- Any operation on the diagonal with the stated normalization
cancels exterior product with `rrClass X`. -/
lemma cancel (hs : Smooth (toPt X)) (hd : PureDim X d) (δ : Op (doublePoint X))
    (h : δ.eval (chProd (prod.isPullback X X) (rrClass X) (rrClass X)) = rrClass X)
    (f : Y ⟶ X) (y : CH Y) :
    δ.act (gra f) (chProd (prod.isPullback X Y) (rrClass X) y) = y := by
  let e : doublePoint X ≫ prod.snd = 𝟙 X := rfl
  let a := ofCH X (rrClass X)
  let s := prod.isPullback X X
  have key : (a.base s).thenAs δ e = Op.unit X := (value_bij hs hd _).1 (by
    dsimp only
    rw [Op.thenAs_eval _ _ _ (.of_good _),Op.base_eval]
    exact h.trans (Op.unit_act (𝟙 X) _).symm)
  have v := Op.unit_act f y
  rw [← key,
      Op.thenAs_act _ _ (.of_good _) (.of_good _) (vary_right f).flip (gra f) (r := 𝟙 Y) rfl,
      Op.base_act] at v
  exact v

lemma cancel_act (hs : Smooth (toPt X)) (hd : PureDim X d) (δ : Op (doublePoint X))
    (h : δ.eval (chProd (prod.isPullback X X) (rrClass X) (rrClass X)) = rrClass X)
    (q : IsPullback a b i f) (α : Op i) (y : CH Y) :
    δ.act (diag_pb q) (chProd (prod.isPullback Z Y) (α.eval (rrClass X)) y) =
      α.act q y := by
  have e := α.comm δ (.of_good _) (vary_left i Y) (gra f) (woven q)
    (chProd (prod.isPullback X Y) (rrClass X) y)
  rw [cancel hs hd δ h, ← left_eval] at e
  exact e.symm

end CrossProof
end ChowRat
end OAI.NumberTheory.Langlands.AG
