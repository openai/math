module

public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueBasic
import OAI.NumberTheory.Langlands.BlochKato.Price.Rank.Triangular
import OAI.NumberTheory.Langlands.AcBasic

/-!
# A diamond inequality form of the Sylvester condition

Two maps f,g give two units of rank budget; we read one output
using both maps, the other output using g only. Need the other
output, applied to the input for the first output, to be readable
already via f. This packaging lets us pull back along any additive
functor and condition on the kernel of any central map.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac
open bip

variable {C D : Ac.{0}} {X Y Z W U V : C}

/-- Sylvester budget in diamond form. -/
structure Diamond (r : ∀ {X Y : C}, Mor X Y → ℝ) : Prop where
  zero (X Y : C) : r (0 : Mor X Y) = 0
  cost {X Y Z W U V : C} (f : Mor X Y) (g : Mor Z W) (t : Mor X Z)
      (p : Mor Y U) (q : Mor W U) (k : Mor Y V) (l : Mor W V)
      (e : f ≫ₐ k = t ≫ₐ g ≫ₐ l) :
    r (f ≫ₐ p + t ≫ₐ g ≫ₐ q) + r (g ≫ₐ l) ≤ r f + r g

namespace Diamond

variable {r : ∀ {X Y : C}, Mor X Y → ℝ} (d : Diamond r)
include d

lemma pull (F : AF D C) : Diamond (fun f => r (F.map f)) where
  zero X Y := by simp [d.zero]
  cost f g t p q k l e := by
    rw [F.map_add, F.map_seq, F.map_seq, F.map_seq, F.map_seq]
    apply d.cost _ _ _ _ _ (F.map k)
    rw [← F.map_seq, e, F.map_seq, F.map_seq]

lemma weak (f : Mor X Y) (g : Mor Z W) (t : Mor X Z)
    (p : Mor Y U) (q : Mor W U) : r (f ≫ₐ p + t ≫ₐ g ≫ₐ q) ≤ r f + r g := by
  simpa [d.zero] using d.cost f g t p q (0 : Mor Y Y) 0 (by simp)

lemma pre (f : Mor X Y) (g : Mor Y Z) : r (f ≫ₐ g) ≤ r g := by
  simpa [d.zero] using d.weak (0 : Mor X X) g f 0 (aid Z)

lemma post (f : Mor X Y) (g : Mor Y Z) : r (f ≫ₐ g) ≤ r f := by
  simpa [d.zero] using d.weak f (0 : Mor X X) 0 g 0

lemma nn (f : Mor X Y) : 0 ≤ r f := by
  simpa [d.zero] using d.post f (0 : Mor Y Y)

lemma add (f g : Mor X Y) : r (f + g) ≤ r f + r g := by
  simpa using d.weak f g (aid X) (aid Y) (aid Y)

lemma lift_le (f : Mor X Y) (g : Mor X Z) : r (lift f g) ≤ r f + r g :=
  (d.add ..).trans (add_le_add (d.post ..) (d.post ..))

lemma desc_le (f : Mor X Z) (g : Mor Y Z) : r (desc f g) ≤ r f + r g :=
  (d.add ..).trans (add_le_add (d.pre ..) (d.pre ..))

lemma frobenius (t : Mor X Y) (g : Mor Y Z) (p : Mor Z W) :
    r (t ≫ₐ g) + r (g ≫ₐ p) ≤ r (t ≫ₐ g ≫ₐ p) + r g := by
  simpa using d.cost (t ≫ₐ g ≫ₐ p) g t 0 (aid Z) (aid W) p (by simp)

lemma triangular (b : Mor (bip X Z) (bip Y W))
    (h : inl ≫ₐ b ≫ₐ snd = 0) :
    r (inl ≫ₐ b ≫ₐ fst) + r (inr ≫ₐ b ≫ₐ snd) ≤ r b := by
  have le := d.frobenius inl b snd
  rw [h, d.zero, zero_add] at le
  rw [← Mor.seq_assoc inl]
  exact (add_le_add (d.post ..) (d.pre ..)).trans le

lemma triangular' (f : Mor X Y) (g : Mor Z W) (h : Mor Z Y) :
    r f + r g ≤ r (desc (lift f (0 : Mor X W)) (lift h g)) := by
  simpa using d.triangular (desc (lift f (0 : Mor X W)) (lift h g)) (by simp)

lemma block (f : Mor X Y) (g : Mor Z W) :
    r (bip.map f g) = r f + r g := by
  apply le_antisymm
  · exact (d.lift_le ..).trans (add_le_add (d.pre ..) (d.pre ..))
  · simpa using d.triangular (bip.map f g) (by simp)

lemma common (f : Mor X Y) (g : Mor X Z) (k : Mor Y W) (l : Mor Z W)
    (e : f ≫ₐ k = g ≫ₐ l) :
    r (lift f g) + r (g ≫ₐ l) ≤ r f + r g := by
  simpa [lift] using d.cost f g (aid X) inl inr k l (by simpa)

lemma condition (A : ∀ X : C, Mor X X) (nat : ∀ {X Y : C} (t : Mor X Y), A X ≫ₐ t = t ≫ₐ A Y) :
    Diamond (fun {X Y} (f : Mor X Y) => r (lift (A X) f) - r (A X)) where
  zero X Y := by
    refine sub_eq_zero.mpr (le_antisymm ?_ ?_)
    · simpa [d.zero] using d.lift_le (A X) (0 : Mor X Y)
    · simpa using d.post (lift (A X) (0 : Mor X Y)) fst
  cost {X Y Z W U V} f g t p q k l e := by
    have comm : lift (A X) f ≫ₐ bip.map t k =
        t ≫ₐ lift (A Z) g ≫ₐ bip.map (aid Z) l :=
      ext_in (by simpa using nat t) (by simpa)
    have h := d.cost _ _ t (bip.map (aid X) p) (bip.map 0 q) _ _ comm
    rw [show lift (A Z) g ≫ₐ bip.map (aid Z) l = lift (A Z) (g ≫ₐ l) by
        apply ext_in <;> simp,
      show lift (A X) f ≫ₐ bip.map (aid X) p + t ≫ₐ lift (A Z) g ≫ₐ bip.map 0 q =
          lift (A X) (f ≫ₐ p + t ≫ₐ g ≫ₐ q) by
        apply ext_in <;> simp [Mor.add_seq]] at h
    rw [sub_add_sub_comm, sub_add_sub_comm (r _) _ (r _) _]
    exact sub_le_sub h le_rfl

end Diamond

variable [Tensor C]

def cost (r : Rank C) (f : Mor X Y) : ℝ := r.val f

lemma cost_zero (r : Rank C) (X Y : C) : cost r (0 : Mor X Y) = 0 := by simp [cost, r.zero]
lemma cost_nonneg (r : Rank C) (f : Mor X Y) : 0 ≤ cost r f := (r.val f).2
lemma cost_unit (r : Rank C) : cost r (aid (tUnit C)) = 1 := by simp [cost, r.unit]
lemma cost_tensor (r : Rank C) (f : Mor X Y) (g : Mor Z W) :
    cost r (f ⊗ₐ g) = cost r f * cost r g := by simp [cost, r.mul]

lemma diamond (r : Rank C) : Diamond (cost r) where
  zero := cost_zero r
  cost {X Y Z W U V} f g t p q k l e := by
    have h (T : C) (a : Mor Y T) (b : Mor W T) :
        bip.map f g ≫ₐ desc a b = desc (f ≫ₐ a) (g ≫ₐ b) := by
      apply ext_out <;> simp
    have s := r.split_le (lift (aid X) t) (bip.map f g) (desc (-k) l) (by
      simp [h, lift_desc, e])
    rw [r.block] at s
    have a := r.seq_left (lift (aid X) t ≫ₐ bip.map f g) (desc p q)
    have b := r.seq_right inr (bip.map f g ≫ₐ desc (-k) l)
    have c := (add_le_add a b).trans s
    simp [h, lift_desc] at c
    exact c

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
