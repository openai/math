module

public import OAI.NumberTheory.Langlands.BLSum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf.Album
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Axis

/-!
# Graph description of a literal shear and its valuation

Upon decomposition into the two blocks, the imprint of a
frame is exactly a biproduct graph with shifted bases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open BL BF

variable {C : Ac} [Abel C] [Tau C]

namespace Length

variable {A B : FB C} (ℓ : Length C ℝ)

lemma bRank_act_sub (e : IsoA (bd C A) (bd C B)) (L M : BL A) :
    ℓ.bRank (act e L) - ℓ.bRank (act e M) = ℓ.bRank L - ℓ.bRank M := by
  rw [bRank_sub, bGap_act, bGap_act, ← bRank_sub]

lemma bRank_act_of_base {e : IsoA (bd C A) (bd C B)} (he : act e (base A) = base B) (L : BL A) :
    ℓ.bRank (act e L) = ℓ.bRank L := by
  simpa [he] using ℓ.bRank_act_sub e L (base A)

lemma bRank_act_shear (f : Mor (bd C A) (bd C B)) (L : BL (Langlands.bip A B)) :
    ℓ.bRank (act (bshear f) L) = ℓ.bRank L := by
  let M := push f (base A) (base B)
  have t : Sends f (base A) M := sends_push _ _ _
  let N := (base A).sum M
  have go {g} (h : Sends g (base A) M) : act (bshear g) N ≤ N := by
    apply le_trans (le_sup_left (b := N))
    unfold N
    rw [sup_shear]
    exact sum_mono le_rfl ((push_le ..).mpr ⟨h, le_rfl⟩)
  have eq : act (bshear f) N = N := by
    refine le_antisymm (go t) ?_
    have hm := go t.neg
    rw [show bshear (-f) = (bshear f).symm from bip.shear_neg _] at hm
    exact (le_act ..).mpr ((act_le ..).mp hm)
  simpa [eq] using ℓ.bRank_act_sub (bshear f) L N

end Length

namespace ArithmeticIntersections.Reel.Shelf.ReadyFor

variable {p : ℕ} [Fact p.Prime] {D : Ac.{0}} [Abel D] [Tau D]
  {d : Shelf p (BF D)} {ℓ : Length D ℝ} (h : d.ReadyFor ℓ) (a : PosReal)

/-- Axis identification, with locally typed biproduct. -/
abbrev axis (X Y) : IsoA (bd D (d.obj a (X.pair Y))) (bd D (bip (d.obj a X) (d.obj a Y))) :=
  (h.law a).axis X Y

include h

private lemma zero_send {X Y} {M : Ink X Y (QpBar p)} (m : M.Small) (z : M.Bound 0) :
    Sends (d.arrow a M) (base _) (base _) := by
  simpa using (bound_iff ..).mp (h.bound a m z)

lemma axis_base (X Y) :
    act (h.axis a X Y) (base _) = base _ := by
  rw [act_eq, ← sum_base, sends_to_sum, sends_from_sum]
  have t₁ : (h.axis a X Y).hom ≫ₐ bfst = d.arrow a (.fst X Y) := bip.lift_fst ..
  have t₂ : (h.axis a X Y).hom ≫ₐ bsnd = d.arrow a (.snd X Y) := bip.lift_snd ..
  have t₃ : binl ≫ₐ (h.axis a X Y).inv = d.arrow a (.inl X Y) := bip.inl_desc ..
  have t₄ : binr ≫ₐ (h.axis a X Y).inv = d.arrow a (.inr X Y) := bip.inr_desc ..
  rw [t₁, t₂, t₃, t₄]
  exact ⟨⟨zero_send h a .fst .fst, zero_send h a .snd .snd⟩,
    zero_send h a .inl .inl, zero_send h a .inr .inr⟩

lemma axis_lifts (X Y) : ∃ j, (bd D).iso j = h.axis a X Y := by
  obtain ⟨u, hu⟩ := sends_base_iff.mp ((act_eq _).mp (h.axis_base a X Y)).1
  obtain ⟨v, hv⟩ := sends_base_iff.mp ((act_eq _).mp (h.axis_base a X Y)).2
  refine ⟨⟨u, v, ?_, ?_⟩, IsoA.ext hu⟩
  · rw [← bd_faithful.eq_iff, AF.map_seq, AF.map_aid, hu, hv, IsoA.hom_inv]
  · rw [← bd_faithful.eq_iff, AF.map_seq, AF.map_aid, hu, hv, IsoA.inv_hom]

lemma act_shift (X r) :
    act (h.turn a (F := Twist.shift p X r) Twist.good_shift) (base _) =
      (base _).move (a * r) := by
  have g : (Twist.shift p X r).Good := Twist.good_shift
  rw [act_eq]
  constructor
  · exact (bound_iff ..).mp (h.bound a g.small Twist.shift_bound)
  · have := ((bound_iff ..).mp (h.bound a g.inv_small Twist.shift_inv_bound)).move (a * r)
    rwa [move_move, mul_neg, neg_add_cancel, move_zero] at this

variable {X Y : Block} {M : Ink X Y (QpBar p)}

lemma axis_frame (m : M.Small) (r s : ℝ) :
    act (h.axis a X Y) (act (h.turn a (F := Twist.frame r s M)
      (Twist.good_frame m)) (base _)) =
      act (bshear (d.arrow a M))
        (((base _).move (a * r)).sum ((base _).move (a * s))) := by
  let e := h.axis a X Y
  have u : act e.symm (base _) = base _ := by rw [← h.axis_base a, act_symm_act]
  rewrite [← u, ← act_trans, ← act_trans, ← h.act_shift, ← h.act_shift, sum_act, sum_base,
    ← act_trans]
  refine congrArg (fun i : IsoA (bd D (bip (d.obj a X) (d.obj a Y))) _ => act i (base _)) ?_
  exact IsoA.ext ((h.law a).axis_frame m r s)

lemma rank_frame (m : M.Small) (r s : ℝ) :
    ℓ.bRank (act (h.turn a (F := Twist.frame r s M) (Twist.good_frame m)) (base _)) =
      a * (r * X.rank + s * Y.rank) := by
  rw [← ℓ.bRank_act_of_base (h.axis_base a X Y), h.axis_frame a m,
    ℓ.bRank_act_shear, ℓ.bRank_sum, ℓ.bRank_move, ℓ.bRank_move,
    ℓ.bRank_base, ℓ.bRank_base, h.win, h.win]
  ring

lemma rank_dry {r : Request p} (c : r.f.Clean) {x} (hx : x ∈ r.f.blue) :
    ℓ.bRank (d.dry r x) = r.a * (r.r * r.X.rank + r.s * r.Y.rank) := by
  rw [dry, h.imprint_eq _ (Request.good_frame c hx) (Request.bound_frame c hx)]
  exact h.rank_frame _ (c.entry_small hx) ..

end ArithmeticIntersections.Reel.Shelf.ReadyFor

end OAI.NumberTheory.Langlands
