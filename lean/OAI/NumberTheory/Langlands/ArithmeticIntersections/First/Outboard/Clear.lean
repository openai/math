module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Ports

/-! # Coordinates at literal precision -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
open OrdFrame Mixed
open scoped Ac
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ}
local notation "K" => T.K n


namespace Yoke
variable (y : Yoke o T n) (v : FinPlace (T.K n)) {a b : ℝ} (hab : a ≤ b)
variable {c d : Chart (T.K n)} {U V W : o.Width}

/-- Criterion for a literal precision.
Unlike tall enough for the given profile, this *also* allows computing the
coordinates into wider arbitrary tape by a reversed zoom. -/
def Focus (a b : ℝ) (p : Piece K) (U : o.Width) : Prop :=
  ∀ W, ((y.L.winAt v a b).map (y.rod U W 0)).push (y.image p U v a b) = y.image p W v a b

lemma pool_round (h : y.Focus v a b c.p U) (W : o.Width) :
    y.pool v hab c U ≫ₐ (y.L.winAt v a b).map (y.rod U W 0) = y.pool v hab c W := by
  rcases le_total W.w U.w with g|g
  · exact y.pool_zoom v hab c g
  -- (u;back) = id on range after forward map.
  let f := y.pool v hab c W
  let r := (y.L.winAt v a b).map (y.rod U W 0)
  let s := (y.L.winAt v a b).map (y.rod W U 0)
  have id : r ≫ₐ s = aid _ := by
    unfold r s
    rw [← AF.map_seq, rod, rod, ← AF.map_seq,
      rad_comp _ _ _ _ _ le_rfl le_rfl (by simpa using g),
      add_zero,rad_id,AF.map_aid]
    exact AF.map_aid _ _
  have le : f.range ≤ r.range := by
    unfold f r
    rw [y.pool_range, ← h W]
    exact Mor.push_le_range ..
  rw [← y.pool_zoom v hab c g]
  change (f ≫ₐ s) ≫ₐ r = f
  apply Mor.ext; intro x
  obtain ⟨z,hz⟩ : f x ∈ r.range := le ⟨x,rfl⟩
  rw [Mor.seq_apply,Mor.seq_apply,← hz,← Mor.seq_apply r s,id]
  simp

lemma focus_monic (h : y.Focus v a b c.p U) :
    (y.pool v hab c U).Monic := by
  obtain ⟨W,g⟩ := higher o c.p.f.mass
  have m := y.pool_monic v hab (c:=c) g
  rw [← y.pool_round v hab h W] at m
  exact m.of_seq

variable {m l : o.Axes}

/-- At a literal precision for source slots, a coefficient description is
already literal with **no** need for a width growth allowance: use into any
target coordinate, even the same precision. -/
lemma Plays.literal (h : (y.atAxes m).Focus v a b c.p U) {Q : y.Port (.seg v a b hab) l}
    {k f} (j : Plays (y.port (.seg v a b hab) m c) Q k f) (w : Q.asks W) :
    k ≫ₐ Q.point W =
      (y.atAxes m).pool v hab c U ≫ₐ (y.L.winAt v a b).map (y.act U W f) := by
  obtain ⟨V,_,hf,e⟩ := j W w
  rw [e]
  change (y.atAxes m).pool v hab c V ≫ₐ (y.L.winAt v a b).map _ = _
  rw [← (y.atAxes m).pool_round v hab h V, Mor.seq_assoc, ← y.act_pause]
  erw [← AF.map_seq,
    y.act_seq _ _ hf]
  rfl

lemma pool_rad {i : Ix} (j : Move c d i) (h : y.Focus v a b c.p U) (W : o.Width) :
    (y.L.winAt v a b).map (y.shuttle c d i) ≫ₐ y.pool v hab d W =
      y.pool v hab c U ≫ₐ (y.L.winAt v a b).map (y.rod U W i) :=
  Plays.literal y v hab h (y.shuttle_plays (.seg v _ _ hab) y.m j) (W:=W) trivial

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
