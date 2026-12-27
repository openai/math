module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.RoundDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Clip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.PadBridge

/-!
Thin interface to Pad algebraic laws, plus the shear cost of identity.
Private to this directory's clients of Pad; not for use downstream
(who can use the full Pad API instead).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix

namespace BSD.Ad.World.Pad.Deck

variable {S : World} {I J : Span} {α β γ δ : Type}

section
variable [Finite α] [Finite β] [Finite γ] [Finite δ]

lemma head_ten (x : S.Pad I α) (y : S.Pad I β) : (x.ten y).head = x := by
  exact Pad.head_ten x y

lemma tail_ten (x : S.Pad I α) (y : S.Pad I β) : (x.ten y).tail = y := by
  exact Pad.tail_ten x y

lemma d2_grade (x y : S.Pad I (α ⊕ β)) :
    dist x.head y.head ^ 2 + dist x.tail y.tail ^ 2 ≤ dist x y ^ 2 := by
  exact Pad.dist_grade x y

lemma grade_head (x : S.Pad I (α ⊕ β)) (y : S.Pad I (γ ⊕ δ)) :
    ((x.ten y).perm (Equiv.sumSumSumComm _ _ _ _)).head = x.head.ten y.head := by
  exact Pad.head_shuffle x y

lemma grade_tail (x : S.Pad I (α ⊕ β)) (y : S.Pad I (γ ⊕ δ)) :
    ((x.ten y).perm (Equiv.sumSumSumComm _ _ _ _)).tail = x.tail.ten y.tail := by
  exact Pad.tail_shuffle x y

lemma clip_ten (h : J ≤ I) (x : S.Pad I α) (y : S.Pad I β) :
    (x.ten y).clip h = (x.clip h).ten (y.clip h) := by
  exact Pad.clip_ten h x y

lemma clip_dist (h : J ≤ I) (x y : S.Pad I α) :
    dist (x.clip h) (y.clip h) ≤ dist x y := by
  exact Pad.dist_clip h x y

lemma loc_ten {x : S.Pad I α} {y : S.Pad I β}
    (hx : x.Local) (hy : y.Local) : (x.ten y).Local := by
  exact hx.ten hy

lemma loc_head {x : S.Pad I (α ⊕ β)} (hx : x.Local) : x.head.Local := by
  exact hx.head

lemma loc_tail {x : S.Pad I (α ⊕ β)} (hx : x.Local) : x.tail.Local := by
  exact hx.tail

lemma loc_perm {x : S.Pad I α} (hx : x.Local) (e : α ≃ β) : (x.perm e).Local := by
  exact hx.perm e

lemma loc_clip {x : S.Pad I α} (hx : x.Local) (h : J ≤ I) : (x.clip h).Local := by
  exact hx.clip h

lemma loc_low {x y : S.Pad I α} (hx : x.Local) (hy : y.Local) :
    (x.low y).Local := by
  exact hx.low hy

lemma loc_high {x y : S.Pad I α} (hx : x.Local) (hy : y.Local) :
    (x.high y).Local := by
  exact hx.high hy

end

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma act_one (x : S.Pad I α) : x.act 1 = x := by
  exact Pad.act_one x

lemma act_mul (x : S.Pad I α) {g h : Matrix α α ℝ}
    (hg : g.det ≠ 0) (hh : h.det ≠ 0) :
    x.act (g * h) = (x.act h).act g := by
  exact Pad.act_mul hg hh x

lemma act_dist (g : Matrix α α ℝ) (x y : S.Pad I α) :
    dist (x.act g) (y.act g) = dist x y := by
  exact Pad.dist_act g x y

lemma act_perm (x : S.Pad I α) (g : Matrix α α ℝ) (e : α ≃ β) :
    (x.act g).perm e = (x.perm e).act (reindex e e g) := by
  exact (Pad.act_reindex e g x).symm

lemma act_ten (x : S.Pad I α) (y : S.Pad I β)
    {g : Matrix α α ℝ} {h : Matrix β β ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0) :
    (x.ten y).act (blockSum g h) = (x.act g).ten (y.act h) := by
  exact Pad.act_blockSum hg hh x y

lemma act_head (x : S.Pad I (α ⊕ β))
    {g : Matrix α α ℝ} {h : Matrix β β ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (u : Matrix β α ℝ) :
    (x.act (fromBlocks g 0 u h)).head = x.head.act g := by
  exact (Pad.grade_act hg hh u x).1

lemma act_tail (x : S.Pad I (α ⊕ β))
    {g : Matrix α α ℝ} {h : Matrix β β ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (u : Matrix β α ℝ) :
    (x.act (fromBlocks g 0 u h)).tail = x.tail.act h := by
  exact (Pad.grade_act hg hh u x).2

lemma act_clip (x : S.Pad I α) (g : Matrix α α ℝ) (h : J ≤ I) :
    (x.act g).clip h = (x.clip h).act g := by
  exact (Pad.act_clip h g x).symm

lemma act_low (x y : S.Pad I α) (g : Matrix α α ℝ) :
    (x.act g).low (y.act g) = (x.low y).act g := by
  exact (Pad.act_low g x y).symm

lemma act_high (x y : S.Pad I α) (g : Matrix α α ℝ) :
    (x.act g).high (y.act g) = (x.high y).act g := by
  exact (Pad.act_high g x y).symm

lemma loc_act {x : S.Pad I α} (hx : x.Local) (g : Matrix α α ℝ) :
    (x.act g).Local := by
  exact hx.act g

lemma len_act {x : S.Pad I α} (hx : x.Local) (g : Matrix α α ℝ) :
    (x.act g).len = x.len - I.width * Real.log |g.det| := by
  exact Pad.len_act hx g

lemma shearCost_one {x y : S.Pad I α} (hx : x.Local) (hy : y.Local) :
    x.shearCost 1 y ^ 2 ≤ 2 * I.width * y.gap x := by
  exact cost_one hx hy

end BSD.Ad.World.Pad.Deck

end OAI.NumberTheory.BirchSwinnertonDyer
