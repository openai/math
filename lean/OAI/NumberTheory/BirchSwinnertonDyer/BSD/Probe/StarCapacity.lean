module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Part.StarPart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential

/-!
# Transfer of capacity
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped ENNReal NNReal

namespace BSD.Probe

open RAb Up

universe u
variable {P : Probe.{u}} {F : Ultrafilter ℕ} {w : ℕ → ℝ≥0}
  {U : (P.upScale F w).C} {X : ℕ → P.RAb}

theorem cost_pack (B : ∀ n, (X n).Part) (x : ∀ n, X n (U n)) :
    (Part.star F w B).cost (pack X U x) =
      scale F w (fun n => (B n).cost (x n)) := by
  let p (n) {V : P.C} (f : V ⟶ U n) := B n ((X n).res f (x n))
  change _ = scale F w (fun n => cost (p n))
  rw [←transfer_cost p]
  · apply le_antisymm
    · apply cost_mono
      intro V g hg
      rw [res_pack]
      exact Part.mem_star hg
    · refine LE.le.trans cost_loc (cost_mono ?_)
      intro V g hg
      rw [res_pack,Part.star_pack] at hg
      apply hg.mono
      intro W a ha
      filter_upwards [ha,run_comp a g] with n hn e
      rw [e]
      simpa [p]
  · refine Eventually.of_forall fun n _ => ?_
    let f := (P.k.nonempty_hom P.k.term (U n)).some
    refine ⟨_,f,?_⟩
    dsimp only [p]
    rw [(X n).res_silent _ (P.k.silent_src _ P.k.quiet_term)]
    exact (B n).zero


variable (F w)

theorem Up.scale_iSup {A : ℕ → Type*} [∀ n, Nonempty (A n)]
    (r : ∀ n, A n → ℝ≥0∞) :
    scale F w (fun n => ⨆ x, r n x) = ⨆ x : ∀ n, A n, scale F w (fun n => r n (x n)) := by
  apply le_antisymm
  · refine le_of_forall_lt_imp_le_of_dense ?_
    intro t ht
    have ex := (tendsto_scale F w _).eventually (lt_mem_nhds ht)
    change (∀ᶠ n in F, t < (w n : ℝ≥0∞) * ⨆ x, r n x) at ex
    simp only [ENNReal.mul_iSup,lt_iSup_iff] at ex
    obtain ⟨x,hx⟩ := eventually_choose (fun _ => Classical.ofNonempty) ex
    exact le_iSup_of_le x (ge_of_tendsto (tendsto_scale ..) (hx.mono fun _ e => e.le))
  · exact iSup_le fun x => scale_mono (Eventually.of_forall fun n => le_iSup _ (x n))

theorem h_star (A B : ∀ n, (X n).Part) :
    h (Part.star F w A) (Part.star F w B) =
      scale F w (fun n => h (A n) (B n)) := by
  apply le_antisymm
  · apply h_le
    intro U z hz
    apply Part.cost_le_loc
    apply ((Part.star_apply ..).mp hz).mono
    rintro V g ⟨x,hx,e⟩
    rw [←e,cost_pack]
    exact scale_mono (hx.mono fun _ hn => cost_le_h _ hn)

  · have ne (n) : Nonempty (Σ V : P.C, {x : X n V // A n x}) := ⟨P.k.term,0,(A n).zero⟩
    simp only [h_eq_iSup (A _) (B _), scale_iSup]
    refine iSup_le fun z => ?_
    let U : (P.upScale F w).C := mkObj (fun n => (z n).1)
    let x : ∀ n, X n (U n) := fun n => (z n).2.val
    rw [←cost_pack B x]
    exact cost_le_h _ (Part.mem_star (Eventually.of_forall fun n => (z n).2.property))

theorem RAb.entropy_star (X : ℕ → P.RAb) :
    (star F w X).entropy = scale F w (fun n => (X n).entropy) := by
  simpa [entropy] using h_star F w (X := X) (fun _ => ⊤) (fun _ => ⊥)

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
