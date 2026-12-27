module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Caliber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LitWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost

/-!
# Caliber of lit ports
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows
open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P4 OpenPort Wide Laurent
open scoped ENNReal

open P3.Vol Real
variable {I : Type}

lemma lakey {P : Probe} [P.Saturated] {W : Lat P} {A : I → Ocean W}
    {s : I → Finset (Place ℚ)} {v : I → ℝ}
    (h : Lithe v 0 (fun i => (A i).wide)) (m : ExpLin v (fun i => (s i).card))
    (hs : ∀ i, Place.infinite () ∈ s i) :
    Caliber Ban.rank v (fun i =>
      ((PropCat.complexify _).obj (litY (A i) (s i) 0 (hs i))).seq) := by
  let M i := (A i).model (s i) 0 (hs i)
  obtain ⟨b,_,δ,_,u⟩ := h.Y (a := fun _ => 0) m (.const ..) hs
  obtain ⟨k,mk,ε,_,e⟩ := h.unit
  refine .of_grid (J := fun i => Option ↥(s i))
    (fun i x => Option.map (fun y : (M i).tail.ι => y.val.1) x) ?_ ?_
    ((ExpLin.const _ 2).mul (mk.max (((lin_pace v).const_mul b).exp))) ?_
  · rintro i (none|x) (none|y) H D
    · rfl
    · cases H
    · cases H
    · rcases x with ⟨⟨p,j⟩,_⟩
      rcases y with ⟨⟨q,t⟩,_⟩
      obtain rfl : p = q := Option.some.inj H
      obtain rfl : (j : ℤ) = t := D
      rfl
  · simpa [Nat.card_eq_fintype_card] using m.add (.const _ 1)
  · intro i x
    change (Ban.complex ((Ban.evalRaw W.actArchA).obj ((M i).Yobj x))).rank ≤ _
    rw [Ban.rank_complex, lit_rank]

    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    refine mul_le_mul_right ?_ _
    rcases x with _ | x
    · refine (le_radiusRank _ (M i).Y 0 none ?_).trans
        ((u _ _ le_rfl).trans (ENNReal.ofReal_le_ofReal ?_))
      · change |(↑(0:ℤ) : ℝ)| ≤ 0; simp
      · simp [pace,add_comm]
    · rw [(M i).Y_some]
      rcases x.val with ⟨p,j⟩
      apply ENNReal.ofReal_le_ofReal
      change RankCat.rk (𝟙 (((A i).band p).B j (↑(j+1:ℤ)))) ≤ _
      rw [Int.cast_add, Int.cast_one]
      exact le_trans (by simpa using e i p j) (le_max_left (k i) _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows
