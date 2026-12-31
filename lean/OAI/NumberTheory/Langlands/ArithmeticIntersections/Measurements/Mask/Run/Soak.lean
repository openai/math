module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Loads
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.PadAPI

/-!
Taxation after replacing the gauged requests with direct ones.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Run

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

def soaked (B : ℝ) : Kit c.s p N L := (x.station B).add (x.wet B)

lemma soaked_good (B) : (x.soaked B).Good :=
  (x.station_good B).add (x.wet_legal B)

open MvPolynomial

private lemma small_U (i s j l) : (x.U i s j l).totalDegree ≤ 1 :=
  (totalDegree_X _).le

private lemma small_V (i l) : (x.V i l).totalDegree ≤ 1 := by
  simp only [V,Z,Tape.ink,VCut.X,Pi.add_apply,Pi.sub_apply,Finset.sum_apply]
  refine (totalDegree_sub ..).trans (max_le ?_ (totalDegree_finsetSum_le
    (fun _ _ => totalDegree_finsetSum_le (fun _ _ => x.small_U ..))))
  exact (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans (by simp)) (by simp))

variable {B : ℝ}

private lemma lower (hB : 0 ≤ B) (Y : Signal p L) (hp : ∀ l, (Y l).totalDegree ≤ 1) (z e) :
    (x.strip 0).Rescore c (-B) (.step c.frame z Y (e-B) (step m))
      (Offer.step c.frame z Y (e-0) (step m)).score := by
  filter_upwards [c.frame.cast_len (step m)] with k hk
  intro l d hd
  have ht : (x.strip 0).deg d ≤ c.frame.len (step m) k := by
    refine le_trans ?_ ((le_totalDegree hd).trans ?_)
    · let S := (x.strip 0).dom
      calc
        ∑ i ∈ S, d i ≤ ∑ i ∈ S ∪ d.support, d i :=
          Finset.sum_le_sum_of_subset Finset.subset_union_left
        _ = _ := (Finset.sum_subset Finset.subset_union_right
          (fun _ _ h => Finsupp.notMem_support_iff.mp h)).symm
    · exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left _ (hp l))
  refine le_trans ?_ (mul_le_mul_of_nonpos_left
    (Nat.cast_le (α := ℝ) |>.mpr ht) (neg_nonpos.mpr hB))
  rw [hk,Offer.step_score,Offer.step_score]
  exact le_of_eq (by ring)

variable [Pad.LawAt c]

lemma soak (hB : 0 ≤ B) :
    bill c (x.soaked B) .one ≤ bill c (x.kit.add (Set.range (x.head 0))) .one := by
  refine le_trans (b := bill c (x.soaked 0) .one) ?_ ?_
  · rw [soaked, station,← x.tax]
    refine Pad.LawAt.tax_le (c := c) _ (x.strip_good 0) x.core x.good (x.fresh 0) (-B)
      (x.wet_legal 0) (by rw [x.tax]; exact x.wet_legal B) ?_ Stamp.legal_one
    rintro _ (⟨k,rfl⟩|⟨i,rfl⟩)
    · exact ⟨(x.dye 0 k).score, .inl ⟨k,rfl⟩, x.lower hB _ (x.small_U _ _ _) _ _⟩
    · exact ⟨(x.head 0 i).score, .inr ⟨i,rfl⟩, x.lower hB _ (x.small_V _) _ _⟩
  · rw [kit,Kit.add_add]
    exact bill_mono rfl (Set.union_subset_union_right _
      (Set.union_subset_union_left _ Set.subset_union_left))

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
