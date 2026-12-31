module

public import OAI.NumberTheory.Langlands.RankedGrade

/-! Accounting on one grade. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
variable {L : Type*} [Lattice L] [Ranked L]

namespace Terrace

def diff (p q x : L) := rk (x ⊓ q) - rk (x ⊓ p)

variable {p q x y m u v : L}

lemma diff_mono (o : p ≤ q) (h : x ≤ y) : diff p q x ≤ diff p q y := by
  unfold diff
  rw [←rk_grCut_sub o,←rk_grCut_sub o]
  exact sub_le_sub_right (rk_mono (grCut_mono le_rfl le_rfl h)) _

lemma clip (o : p ≤ q) (l : x ≤ q) (r : x ≤ y ⊔ p) : x ≤ grCut p q y := by
  rw [grCut_alt o]
  exact le_inf r l

lemma via {r : L} (o : p ≤ q) (l : x ≤ q) (f : x ≤ u)
    (g : x ≤ v ⊔ r) (k : r ≤ u) (b : r ≤ p) :
    x ≤ grCut p q (u ⊓ v) :=
  clip o l (le_trans (by rw [inf_sup_assoc_of_le _ k]; exact le_inf f g)
    (sup_le_sup le_rfl b))

lemma meet (o : p ≤ q) (x y : L) :
    rk (grCut p q x ⊓ grCut p q y) - rk p =
      rk (grCut p q x ⊓ y) - rk (p ⊓ y) := by
  have k : grCut p q x ⊓ grCut p q y = (grCut p q x ⊓ y) ⊔ p := by
    rw [show grCut p q y = y ⊓ q ⊔ p from rfl,
      ← inf_sup_assoc_of_le _ le_grCut,
      inf_comm y, ← inf_assoc, inf_of_le_left (grCut_le o)]
  rw [k]
  have h := rk_sup_add_rk_inf (grCut p q x ⊓ y) p
  rw [inf_right_comm _ y,inf_of_le_right le_grCut] at h
  linarith

lemma splice (mu : m ≤ u) (uv : u ≤ v) (xy : x ≤ y) :
    rk (x ⊓ v) ≤ rk (x ⊓ m) + (rk (y ⊓ u) - rk (y ⊓ m)) + (rk v - rk u) := by
  have h := diff_mono mu xy
  have k := gap_mono_left (show x ⊓ v ≤ v from inf_le_right) u
  unfold diff at h
  unfold gap at k
  rw [inf_assoc,inf_of_le_right uv] at k
  linarith


def Holds (p q x y : L) (r : ℝ) :=
  rk (grCut p q x ⊓ y) - rk (p ⊓ y) = r * diff p q x

lemma holds (o : p ≤ q) {r : ℝ}
    (h : rk (grCut p q x ⊓ y) = r * rk (grCut p q x))
    (k : rk (p ⊓ y) = r * rk p) : Holds p q x y r := by
  rw [Holds,diff,h,k,←mul_sub,rk_grCut_sub o]

lemma upper (o : p ≤ q) (mu : m ≤ u) (xy : x ≤ y)
    (drop : grCut p q u ≤ grCut p q v)
    {θ k : ℝ} (a : Holds p q x m θ)
    (b : Holds p q y m θ) (c : Holds p q y u k) :
    diff p q (x ⊓ v) ≤
      θ * diff p q x + (k-θ) * diff p q y + (diff p q v - diff p q u) := by
  have gs {g h} (l : g ≤ h) : grCut p q g ≤ grCut p q h := grCut_mono le_rfl le_rfl l
  have w := (rk_mono (le_inf (gs inf_le_left) (gs inf_le_right))).trans
    (splice (gs mu) drop (gs xy))
  unfold Holds at a b c
  rw [←meet o] at a b c
  rw [sub_mul]
  unfold diff at *
  rw [←rk_grCut_sub o (x ⊓ v), ←rk_grCut_sub o v, ←rk_grCut_sub o u]
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Terrace
