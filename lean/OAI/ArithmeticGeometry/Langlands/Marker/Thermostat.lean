module

public import OAI.ArithmeticGeometry.Langlands.Marker.DualCap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Pair
public import OAI.ArithmeticGeometry.Langlands.Marker.Tag.TagTone
import OAI.ArithmeticGeometry.Langlands.Marker.Tag.TagParts
import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Thermopile
import OAI.ArithmeticGeometry.Langlands.Marker.Basic

/-!
# A marker's thermal pairing
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Marker

open NumberTheory.Langlands GaloisReciprocity

open _root_.Matrix BlochKato Cal Tone EN
open scoped Classical

variable {m : Type} [Fintype m] (n : Type) [Unique n] [Fintype n]

section
variable {R : Type} [CommRing R] [Finite R] {b : ℝ}

omit [Fintype n] in
private lemma warm (v : Marker m R) (hb : 0 ≤ b) {u : R} (hu : IsUnit u) :
    remap (max 0) (v.toTag.tone b) =
    heat Port.std (replicateRow n (u • v.hot)) b := by
  funext x y
  rw [remap, Cal.heat, Tone.single]
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl, ite_eq_left rfl]
  rw [ite_eq_right h, Tag.tone, ite_eq_right h]
  have e := (v.row_eq_tag (n := n) hu y x)
  rw [eq_comm] at e
  by_cases ht : x - y ∈ v.toTag.T
  · erw [ite_eq_right (not_not.mpr ht), ite_eq_left (e.mpr ht)]
    split
    · exact max_self ..
    · exact max_eq_left (neg_nonpos.mpr hb)
  · erw [ite_eq_left ht, ite_eq_right (mt e.mp ht), max_eq_right hb]

private lemma chilly (v : Marker m R) (hv : v.toTag.Valid) (hb : 0 ≤ b) :
    remap (min 0) (v.toTag.tone b) =
    cool Port.std (replicateCol n v.cold) b := by
  funext x y
  rw [remap, Cal.cool]
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_right (fun hr => hr.1 h)]
  rw [ite_eq_right h, Tag.tone, ite_eq_right h]
  have e := v.col_shift_tag (n := n) x y
  rw [← neg_sub x y, neg_mem_iff] at e
  by_cases hs : x - y ∈ v.toTag.S
  · rw [ite_eq_left (And.intro h (e.mpr hs)), ite_eq_right (not_not.mpr (hv hs)),
      ite_eq_right (not_not.mpr hs), min_eq_right (neg_nonpos.mpr hb)]
  · conv_rhs => rw [ite_eq_right (fun hr => hs (e.mp hr.2))]
    rw [ite_eq_left hs]
    split
    · exact min_eq_left hb
    · exact min_self ..

end

lemma Valid.tone_pair {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K]
    {v : Marker m K} (h : v.Valid)
    {k} {u : Word K k} (hu : IsUnit u)
    {b : ℝ} (hb : 0 < b) {G : Geo finiteKit}
    (hr : G.rate (Lab.ofFinite (Word K k)) = 1) :
    Vent.Pair G
      (replicateRow n (u • (v.sig k).hot)) (replicateCol n (v.sig k).cold)
      ((v.tag k).tone b) b := by
  refine Vent.pair_of_remap hr (h.row_on k hu) (h.col_into k)
    ((v.tag k).good_tone hb.le) hb
    (warm n _ hb.le hu)
    (chilly n _ (h.tag k) hb.le) ?_
  intro x y
  rw [Tag.tone]
  split_ifs <;> simp [abs_of_pos hb, hb.le]

end OAI.ArithmeticGeometry.Langlands.Marker
