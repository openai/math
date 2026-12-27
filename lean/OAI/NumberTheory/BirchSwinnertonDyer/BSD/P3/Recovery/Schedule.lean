module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Yard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail.Launch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail.Third


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

open scoped NNReal
open Filter Sail
variable {C : Context}

lemma schedule (B : Block C) (D : Sheet C) (F : Level)
    (v : Place ℚ) :
    ∃ A : Finset Window, ∀ s : ℝ≥0, ∃ test : Window, ∀ t : ℝ≥0,
      ∃ c : Campaign B D F v, c.test = test ∧
        ∀ {M : FAb} {ρ : F.G → (M ⟶ M)} (z : LocalReadings B D M F v),
          Accord ρ z → (∀ p ∈ A, AllDeep z p (-s)) → AllDeep z test (-t) →
            Fits z c.small c.h ∧ Fits z c.large c.k := by
  obtain ⟨A,anchor⟩ := launch B D F v
  refine ⟨{A}, fun s => ?_⟩
  obtain ⟨h,potential⟩ := anchor s
  obtain ⟨p,beat,near⟩ := exists_beat B (B.widen D v fun _ => h+1) F
    (by norm_num : (0:ℝ) < 0.01)
  refine ⟨p, fun t => ?_⟩
  let k := max h t
  have size : h ≤ k := le_max_left ..
  let b := B.bound (B.widen D v fun _ => k+1)
  let δ : ℝ≥0 := 1/2
  have pos : (0:ℝ) < δ := by unfold δ; norm_num
  have power := (tendsto_aligned v).eventually ((eventually_ge_atTop 0).and
    ((powerful_twin F 0 b).and (powerful_twin F p b)))
  obtain ⟨m,⟨hT,ps,pl⟩,cheap,cheap'⟩ :=
    (power.and ((bid F v near pos).and (bid F v near.transpose pos))).exists
  let T := aligned v m
  let r := wing T
  have nest : twin T 0 ≤ twin T p := by
    rw [twin,twin,add_zero]
    exact plus_right _ _
  refine ⟨⟨h+1,k+1,add_le_add size le_rfl,p,twin T 0,twin T p,nest,
    plus_left _ _,beat,ps,pl⟩,rfl,?_⟩
  intro M ρ z ok hz low
  change Fits z (twin T 0) (h+1) ∧ Fits z (twin T p) (k+1)
  have early : Fits z r h :=
    (potential z ok (hz A (by simp)) _ (by dsimp [T]; linarith) _ (wing_current T)).fit
  constructor
  · rw [twin,add_zero]
    have fee := cheap _ (plus_right _ _)
    exact (Fits.join ok.trim fee early (early.reverse ok)).grow
      (add_le_add le_rfl (by unfold δ; norm_num))
  · have center := (low.fit.grow (show t ≤ k from le_max_right ..)).reverse ok
    have late := (Fits.join ok.trim (cheap' _ (plus_left _ _)) (early.grow size) center).reverse ok
    rw [Window.transpose_add,Window.transpose_transpose] at late
    rw [twin, add_assoc, show k+1 = k+δ+δ by rw [add_assoc]; unfold δ; norm_num]
    exact Fits.join ok.trim (cheap _ le_rfl)
      (early.grow (size.trans (le_add_of_nonneg_right (by positivity)))) late

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
