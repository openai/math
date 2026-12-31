module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Grade

/-!
# Coarsening the expansion index into a small label
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

def tokSum (τ : c.Tokens) : Obar.Pair := ∑ᶠ a, tokOffset (τ a)

def jobSum (J : c.Jobs) : Obar.Pair := ∑ᶠ z, jobOffset (J z)

def work {f : c.Fam} (j : c.PathJob f) := ∑ᶠ i, count j i

def score (J : c.Jobs) := c.m + ∑ᶠ z, c.work (J z)

def label (τ : c.Tokens) (J : c.Jobs) : c.Lbl :=
  (((BitVec.ofNat _ (c.tokSum τ).1, BitVec.ofNat _ (c.tokSum τ).2),
    (BitVec.ofNat _ (c.jobSum J).1, BitVec.ofNat _ (c.jobSum J).2)),
   BitVec.ofNat _ (c.score J))

lemma ofNat_ok (n : ℕ) (h : n ≤ c.mon ⟨200,2,0,0,1⟩) :
    (BitVec.ofNat (2 * c.u) n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt (h.trans_lt ?_)
  rw [two_mul, pow_add]
  simp only [mon, pow_zero, mul_one, pow_one]
  exact Nat.mul_lt_mul_of_pos_right c.space c.mpos

local instance (x : BitVec (c.K + c.v.log2)) :
    c.Bound x.toNat ⟨0,2,0,0,0⟩ where
  ok := by
    simp only [mon, pow_zero, mul_one, one_mul]
    exact (BitVec.isLt x).le.trans c.tight

local instance {f} (j : c.PathJob f) (i) : c.Bound (count j i) .base where
  ok := by
    refine le_trans (show count j i ≤ 2 ^ c.p.b from (BitVec.isLt _).le) ?_
    tile_grade

lemma weight_label (τ J) :
    (c.label τ J).weight = (c.tokSum τ, c.jobSum J) := by
  unfold label Label.weight
  dsimp only
  rw [c.ofNat_ok, c.ofNat_ok, c.ofNat_ok, c.ofNat_ok] <;>
    simp only [tokSum, jobSum, FS.fst_sum, FS.snd_sum, tokOffset, jobOffset] <;> tile_grade

lemma score_label (τ J) : (c.label τ J).score = c.score J :=
  c.ofNat_ok _ (by unfold score work; tile_grade)

end OAI.Geometry.Langlands.EF.Tile.Setup
