module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Panel
import OAI.NumberTheory.Langlands.ScoreTensorSpace
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Splitting on a plain panel

The gate leaves center alone, acting by the same product
everywhere. Hence the two wings combine simply by an external
sum, before extending over the center.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Panel

open scoped Ac
open Kite

variable {K : Ac} [Tensor K] {C X Y Z M : K}
  (p : Panel C X Y Z M) (W : WireSys K)
  (H : K)
  (i : IsoA X X) (j : IsoA Y Y) (k : IsoA Z Z)
  (pair : p.pair.hom ≫ₐ k.hom = (i.hom ⊗ₐ j.hom) ≫ₐ p.pair.hom)
  (roof : p.roof.hom ≫ₐ p.gate.hom = (C ◁ₐ k.hom) ≫ₐ p.roof.hom)

private theorem move {A B R : K} (u : IsoA A A) (v : IsoA B B) (r : IsoA R R)
    (m : IsoA (A ⊗ₒ B) R) (e : m.hom ≫ₐ r.hom = (u.hom ⊗ₐ v.hom) ≫ₐ m.hom) :
    (∀ a : W.pred (H ⊗ₒ A),
      W.map (H ◁ₐ r.hom) (W.map (H ◁ₐ m.hom) (W.rkCyl12 B a)) =
      W.map (H ◁ₐ m.hom) (W.rkCyl12 B (W.map (H ◁ₐ u.hom) a))) ∧
    ∀ b : W.pred (H ⊗ₒ B),
      W.map (H ◁ₐ r.hom) (W.map (H ◁ₐ m.hom) (W.rkCyl13 A b)) =
      W.map (H ◁ₐ m.hom) (W.rkCyl13 A (W.map (H ◁ₐ v.hom) b)) := by
  constructor <;> intro x <;> rw [← W.map_seq, ← wl_seq, e, wl_seq, W.map_seq]
  · apply congrArg
    exact (W.ten.spectate H).map_cyl (P := W.toPP.pull (tLeft H)) u.hom v x
  · apply congrArg
    exact (W.ten.spectate H).map_lcyl (P := W.toPP.pull (tLeft H)) u v.hom x

include pair roof in
private theorem moveL (x : W.pred (H ⊗ₒ X)) :
    W.map ((H ⊗ₒ H) ◁ₐ p.gate.hom) (p.up W _ (p.lhs W H x)) =
      p.up W _ (p.lhs W H (W.map (H ◁ₐ i.hom) x)) := by
  refine ((move W _ (.refl C) k _ _ roof).2 (p.lhs W H x)).trans ?_
  apply congrArg (p.up W _)
  refine ((move W _ i j k _ pair).1 (W.fore H x)).trans ?_
  rw [← W.fore_map_wl]
  rfl

include pair roof in
private theorem moveR (y : W.pred (H ⊗ₒ Y)) :
    W.map ((H ⊗ₒ H) ◁ₐ p.gate.hom) (p.up W _ (p.rhs W H y)) =
      p.up W _ (p.rhs W H (W.map (H ◁ₐ j.hom) y)) := by
  refine ((move W _ (.refl C) k _ _ roof).2 (p.rhs W H y)).trans ?_
  apply congrArg (p.up W _)
  refine ((move W _ i j k _ pair).2 (W.aft H y)).trans ?_
  rw [← W.aft_map_wl]
  rfl

variable [W.Independent]

private def cross : IndepPair (W.pred (H ⊗ₒ X)) (W.pred (H ⊗ₒ Y)) (W.pred ((H ⊗ₒ H) ⊗ₒ Z)) where
  left := (p.lhs W H).toBoundedLatticeHom
  right := (p.rhs W H).toBoundedLatticeHom
  rk_inf x y := by
    let e := (IsoA.refl (H ⊗ₒ H)).tensor p.pair
    change rk (W.map e.hom _ ⊓ W.map e.hom _) = _
    rw [← W.map_hom_inf, W.rk_map_hom]
    exact W.rk_double x y

variable [W.Complete]

omit [W.Independent] in
private theorem mapAdd {A B : K} (r : RankHom (W.pred A) (W.pred B)) (x y : W.Silk A) :
    r.mapScore2 (x+y) = r.mapScore2 x + r.mapScore2 y :=
  Score2.toScore_injective (r.mapScore_add ..)

omit [W.Independent] in
private theorem mapRay {A B : K} (r : RankHom (W.pred A) (W.pred B)) (x y : W.Silk A) (a) :
    r.mapScore2 (ray x y a) = ray (r.mapScore2 x) (r.mapScore2 y) a := by
  rw [ray, ray, mapAdd W]
  exact congrArg₂ (· + ·) (Score2.toScore_injective (r.mapScore_scale ..))
    (Score2.toScore_injective (r.mapScore_scale ..))

private theorem tensor (x : W.Silk (H ⊗ₒ X)) (y : W.Silk (H ⊗ₒ Y)) :
    (cross p W H).tensor2 x y =
      (p.lhs W H).mapScore2 x + (p.rhs W H).mapScore2 y := by
  rfl

private theorem swap
    (x x' : W.Silk (H ⊗ₒ X)) (y y' : W.Silk (H ⊗ₒ Y)) :
    let l := (p.lhs W H).mapScore2
    let r := (p.rhs W H).mapScore2
    (l x + r y) + (l x' + r y') = (l x + l x') + (r y + r y') := by
  dsimp only
  rw [← tensor, ← tensor _ _ _ x' y', ← IndepPair.tensor2_add, tensor, mapAdd W, mapAdd W]

include pair roof

public theorem plain : p.Splits W H := by
  have L (x : W.Silk (H ⊗ₒ X)) a :
      p.left W x a = (p.up W _).mapScore2 ((p.lhs W H).mapScore2
        (ray x (W.slide ((IsoA.refl H).tensor i) x) a)) := by
    rw [mapRay W, mapRay W, left, beam]
    congr 1
    exact Score2.ext (funext fun _ => moveL p W H i j k pair roof _)
  have R (y : W.Silk (H ⊗ₒ Y)) b :
      p.right W y b = (p.up W _).mapScore2 ((p.rhs W H).mapScore2
        (ray y (W.slide ((IsoA.refl H).tensor j) y) b)) := by
    rw [mapRay W, mapRay W, right, beam]
    congr 1
    exact Score2.ext (funext fun _ => moveR p W H i j k pair roof _)
  intro x x' y y' a a' b b'
  simp only [L, R, ← mapAdd W (p.up W _)]
  exact congrArg _ (swap ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Panel
