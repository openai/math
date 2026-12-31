module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Ferry

/-! Transfer of two tests through shortening, with uniform error. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith Toric
open scoped Ac

variable {B : Base} [Venue B]
variable {X Y Z : B.R.Bundle}


namespace Ferry

variable {s : Span B} {a : Canal X} {b : Canal Y} {A : s.cuts (X.tensor Y)}
    (h : Ferry s a b A)

local notation "KY" => east s b X Site.infinity (1-τ)
local notation "KX" => west s a Y Site.infinity (1-τ)
local notation "M" => s.time * (X.rank * Y.rank)

abbrev To (_h : Ferry s a b A) (u : s.cuts (X.tensor Z)) (v : s.cuts (Y.tensor Z)) :=
  Span.Ferries A KY u v

abbrev Fro (_h : Ferry s a b A) (v : s.cuts (Y.tensor Z)) (u : s.cuts (X.tensor Z)) :=
  Span.Returns A KX v u

lemma toTile (ζ) {d} (l : 0 ≤ d) (k : d ≤ 1) {z} (q : Z.Rational z) :
    h.To (s.sp (X.tensor Z) ((a.row ζ d).tensor z))
      (s.sp (Y.tensor Z) ((b.row ζ (d+3*τ)).tensor z)) := by
  have m := h.lift (dot_root ζ) dot_inf (by simp [Site.ofDyad]) (h.stripe ζ) l k
  exact Span.ferries _ _ q (m.1.trans (sup_le_sup (inf_le_inf_left _ inf_le_right) le_rfl))

lemma toRest {z} (q : Z.Rational z) :
    h.To (s.sp (X.tensor Z) (.tensor ⊤ z)) (s.sp (Y.tensor Z) (.tensor ⊤ z)) := by
  apply Span.ferries _ _ q
  rw [s.top Y,map_top,inf_top_eq,h.fullY dot_inf]
  exact le_top

lemma frTile (ζ) {d} (l : 0 ≤ d) (k : d ≤ 1) {z} (q : Z.Rational z) :
    h.Fro (s.sp (Y.tensor Z) ((b.row ζ d).tensor z))
      (s.sp (X.tensor Z) ((a.row ζ (d+3*τ)).tensor z)) := by
  have m := h.lift (dot_root ζ) dot_inf (by simp [Site.ofDyad]) (h.stripe ζ) l k
  exact Span.returns _ _ q (m.2.trans (sup_le_sup (inf_le_inf_left _ inf_le_left) le_rfl))

lemma frRest {z} (q : Z.Rational z) :
    h.Fro (s.sp (Y.tensor Z) (.tensor ⊤ z)) (s.sp (X.tensor Z) (.tensor ⊤ z)) := by
  apply Span.returns _ _ q
  rw [s.top X,map_top,inf_top_eq,h.fullX dot_inf]
  exact le_top


include h

lemma pourX (Z) : Pour (s.C X Y Z A) (s.C X Y Z KX) (s.insertX X Y Z) (τ*X.rank) :=
  Span.pourX _ (h.left.rat ..) (h.fullX dot_inf) (by rw [h.left.measure _ tail_nn tail_le]; ring)

lemma pourY (Z) : Pour (s.C X Y Z A) (s.C X Y Z KY) (s.insertY X Y Z) (τ*Y.rank) :=
  Span.pourY _ (h.right.rat ..) (h.fullY dot_inf) (by rw [h.right.measure _ tail_nn tail_le]; ring)

lemma test {u : s.cuts (X.tensor Z)} {u' u'' v v' v''}
    (p : h.To u v) (q : h.To u' v') (r : h.Fro v'' u'') (test : v ⊓ v' ≤ v'') :
    gap (u ⊓ u') u'' ≤ 72*τ*(s.time*(X.rank*Z.rank)) := by
  have k := (h.pourY Z).relation_transfer (h.pourX Z) p q r test
  simp only [Span.C,← map_inf,RankHom.gap_apply,s.scale_L] at k
  apply le_of_mul_le_mul_left _ (mul_pos t_pos h.ypos)
  have z : 0 ≤ Z.rank := B.R.rank_nonneg _
  linear_combination k + 2 * mul_le_mul_of_nonneg_left h.defect.1 z +
    mul_le_mul_of_nonneg_left h.defect.2 z

lemma fleet (c : Canal Z) (g : c.Law) {e} (l : e ≤ 1)
    {v} (take : ∀ r : Raft e, s.sp (Y.tensor Z)
      ((b.row r.ζ (r.d+3*τ)).tensor (c.row r.ζ r.h)) ≤ v) :
    h.To (bank s a c e) v :=
  Pour.To.join (fun r => (h.toTile r.ζ r.nd (by linarith [r.sum,r.nh])
    (g.rat ..)).weaken le_rfl (take r))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Ferry
