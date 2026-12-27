module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.UpCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Logic

/-!
# Transfer of cost and covers
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped ENNReal NNReal Topology

namespace BSD.Probe.Up

universe u
variable {P : Probe.{u}} {F : Ultrafilter ℕ} {w : ℕ → ℝ≥0}
  {U V : (P.upScale F w).C}

theorem eventually_choose {X : ℕ → Type*} (x : ∀ n, X n) {p : ∀ n, X n → Prop}
    (h : ∀ᶠ n in F, ∃ z, p n z) : ∃ y : ∀ n, X n, ∀ᶠ n in F, p n (y n) := by
  classical
  refine ⟨fun n => if hn : ∃ z, p n z then hn.choose else x n, ?_⟩
  filter_upwards [h] with n hn
  simpa [hn] using hn.choose_spec

theorem scale_cost_le (p : ∀ n, {V : P.C} → (V ⟶ U n) → Prop) :
    scale F w (fun n => cost (p n)) ≤
      cost (fun f => ∀ᶠ n in F, p n (run f n)) :=
  le_cost fun _ h => scale_mono (h.mono fun _ hn => cost_le _ hn)


theorem transfer_cost (p : ∀ n, {V : P.C} → (V ⟶ U n) → Prop)
    (hp : ∀ᶠ n in F, w n = 0 → ∃ (V : P.C) (f : V ⟶ U n), p n f) :
    cost (fun f => ∀ᶠ n in F, p n (run f n)) =
      scale F w (fun n => cost (p n)) := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense ?_) (scale_cost_le p)
  intro r hr
  have ex : ∀ᶠ n in F, ∃ a : Σ V : P.C, V ⟶ U n, p n a.2 ∧ (w n : ℝ≥0∞) * P.loss a.2 < r := by
    filter_upwards [hp,(tendsto_scale F w _).eventually (gt_mem_nhds hr)] with n hn lt
    by_cases hw : w n = 0
    · obtain ⟨V,f,hf⟩ := hn hw
      exact ⟨⟨V,f⟩,hf,by simpa [hw] using lt⟩
    have ne : (w n : ℝ≥0∞) ≠ 0 := by simpa
    have : cost (p n) < r / (w n : ℝ≥0∞) := by
      rw [ENNReal.lt_div_iff_mul_lt (.inl ne) (.inl ENNReal.coe_ne_top),mul_comm]; exact lt
    obtain ⟨V,f,hf,e⟩ := get_of_cost_lt this
    exact ⟨⟨V,f⟩,hf,by rw [mul_comm]; exact ENNReal.mul_lt_of_lt_div e⟩
  obtain ⟨a,ha⟩ := eventually_choose (fun n => ⟨_,𝟙 (U n)⟩) ex
  let V : (P.upScale F w).C := mkObj (fun n => (a n).1)
  let f : ∀ n, V n ⟶ U n := fun n => (a n).2
  refine (cost_le (arrow f) ?_).trans ?_
  · filter_upwards [ha,run_arrow f] with n hn e
    rw [e]; exact hn.1
  · rw [loss_arrow]
    exact le_of_tendsto (tendsto_scale ..) (ha.mono fun _ hn => hn.2.le)


theorem transfer_loc (p : ∀ n, {V : P.C} → (V ⟶ U n) → Prop)
    (hp : ∀ᶠ n in F, Loc (p n)) :
    Loc (fun f => ∀ᶠ n in F, p n (run f n)) where
  silent f h := by
    filter_upwards [hp,(silent_iff _).mp h] with n hn e
    exact hn.silent _ e
  zero {V} f := by
    let q (n) {W : P.C} (g : W ⟶ V n) := Persistent (p n) (g ≫ run f n)
    have hq : ∀ᶠ n in F, cost (q n) = 0 := hp.mono fun n hn => hn.zero (run f n)
    have eq : cost (fun g => ∀ᶠ n in F, q n (run g n)) = 0 := by
      rw [transfer_cost q]
      · exact (scale_eq hq).trans (scale_zero ..)
      · filter_upwards [hq] with n hn _
        obtain ⟨W,g,hg,_⟩ := get_of_cost_lt (hn.trans_lt zero_lt_one)
        exact ⟨W,g,hg⟩
    rw [← nonpos_iff_eq_zero,←eq]
    apply cost_mono
    intro W g hg A k
    filter_upwards [hg,run_comp k (g ≫ f),run_comp g f] with n hn a b
    rw [a,b]
    exact hn _

end BSD.Probe.Up

end OAI.NumberTheory.BirchSwinnertonDyer
