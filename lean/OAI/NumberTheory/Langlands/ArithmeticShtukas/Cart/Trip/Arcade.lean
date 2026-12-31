module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Trip
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-! # Zigzag criterion for receipt matching -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT
open scoped Ac

variable {I J D ι : Type} {M : Machine I} {N : Machine J}

open _root_.CategoryTheory DG

variable [AddCommGroup D] {G G' : Graph} {T : Type} [SmallCategory T]
variable {P : Playbill M D ι} {Q : Playbill N D ι}

namespace Trip
variable {B : Bridge M N} {v : G.Obj → G'.Obj} {a : Leg P G T} {b : Leg Q G' T}
variable (r : Trip B v a b)
variable {C : Type} [SmallCategory C] {g : G'.Rep C}

lemma direct {x y} (f : G.edge x y) (e : G'.edge (v x) (v y))
    (h : B.Matched (a.matrix f) (b.matrix e)) :
    Roll.Tuned g (r.rein.cable f) (g.map e) := by
  rw [r.edge f e h]
  exact Roll.tuned_hook ..

lemma hook_id {m} (ready : P.Stocked m)
    {x} (i : G.edge x x) (hi : a.matrix i = MX.id _ _) (t hx) :
    r.rein.cable i t hx hx = 𝟙 _ := by
  have hm : a.stroke i t = MX.id _ _ := by
    change ((a.matrix i).wl _).wr _ = _
    rw [hi, MX.wl_id, MX.wr_id]
    rfl
  obtain ⟨_, -, reads⟩ := ready.verified.via
  have hi : a.roll.stroke i t = 𝟙 _ := by
    change P.reader.map _ _ (a.stroke i t) = aid _
    rw [hm]
    have o := r.safeL.ready _ _ (r.live.mpr hx)
    exact (reads.id _ ⟨⟨_, o.marked⟩, o.live⟩).2
  have hi' : r.left.stroke i t = 𝟙 _ := by
    change r.post.L.inRoll.map (a.roll.stroke i t) = _
    rw [hi]
    exact r.post.L.inRoll.map_id _
  simp [Roll.Rein.cable, hi']

/-- An interpolation witness: `f` can be shifted to an edge `f'` compatible with a
target zigzag. We don't require any clearance beginning with the inverse of
a backwards edge (the squares are forward-composition only). -/
lemma zigzag {m} (ready : P.Stocked m)
    {x y x' y' z} (f : G.edge x y) (f' : G.edge x' y')
    (i : G'.edge (v x) (v x')) (j : G'.edge (v y) (v y'))
    (k : G'.edge (v z) (v x')) (h : G'.edge (v z) (v y'))
    (id : G.edge z z) (hid : a.matrix id = MX.id _ _)
    (e : B.Cleared (a.matrix f) (b.matrix j) (b.matrix i) (a.matrix f'))
    (e' : B.Cleared (a.matrix id) (b.matrix h) (b.matrix k) (a.matrix f'))
    (u : a.CoLive x x') (u' : a.CoLive y y') (w : a.CoLive x z)
    [IsIso (g.map j)] [IsIso (g.map k)] :
    Roll.Tuned g (r.rein.cable f)
      (g.map i ≫ inv (g.map k) ≫ g.map h ≫ inv (g.map j)) := by
  apply Roll.tuned_zigzag
  intro t hx hy
  have hx' := r.live.mp ((u t).mp (r.live.mpr hx))
  have hy' := r.live.mp ((u' t).mp (r.live.mpr hy))
  have hz := r.live.mp ((w t).mp (r.live.mpr hx))
  refine ⟨hx', hy', hz, _, r.square f j i f' e t hx hy hx' hy', ?_⟩
  erw [← r.square id h k f' e' t hz hz hx' hy', r.hook_id ready id hid, Category.id_comp]

end Trip
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
