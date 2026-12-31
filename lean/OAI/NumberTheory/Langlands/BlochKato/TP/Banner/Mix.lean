module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Blend
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.RowMap
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Rows

/-!
# Fixed coefficients acting across batches

A utility to evaluate sums with ordinary real scalars.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Filter Scale Amp
open scoped NNReal ENNReal

set_option autoImplicit false

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

variable {E : Point} (U : Zoom E) (I : Batch)
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]
variable (B : ∀ n, ACloud E (Y n))

attribute [local instance] ACloud.real

lemma fixed_ice {r : HR} {x} (hx : x ∈ U.ice B r) (a : ℝ) :
    U.dose B (uf.std a) x ∈ U.ice B r := by
  apply U.ice_mul_le B (abs_nonneg _) _ r (U.dose_ice B (uf.std a) hx)
  rw [show |uf.std a| = uf.std |a| by ultra; simp]
  exact qp_std _

private lemma fixed (a : ℝ) (f : ∀ n, X →ₗ[E.R] (B n).tame)
    (x : Chorus U I (fun _ => X)) :
    U.dose (tray I B) (uf.std a) (row U I (fun n => (B n).tame.subtype ∘ₗ f n) x) =
      row U I (fun n => (B n).tame.subtype ∘ₗ (B n).action a ∘ₗ f n) x := by
  apply U.dose_unique _ (show uf.cls (fun _ => a) = _ from rfl)
  filter_upwards [rep_row U (fun n => (B n).tame.subtype ∘ₗ f n) x,
    rep_row U (fun n => (B n).tame.subtype ∘ₗ (B n).action a ∘ₗ f n) x] with ω v w
  rw [funext v]
  let z := (ACloud.piFinite _).symm (fun i => f (U.idx ω) (U.rep x ω i))
  refine ⟨z.property, funext fun i => ?_⟩
  rw [w]
  exact congrArg Subtype.val ((tray I B (U.idx ω)).map_act (B _) (ACloud.eval _ i) a z).symm

lemma rep_sum_dose {α : Type} [Fintype α] (a : α → ℝ) (f : α → ∀ n, X →ₗ[E.R] (B n).tame)
    (x : Chorus U I (fun _ => X)) :
    ∀ᶠ ω in U.env, ∀ i,
      U.rep (∑ j, U.dose (tray I B) (uf.std (a j))
          (row U I (fun n => (B n).tame.subtype ∘ₗ f j n) x)) ω i =
        ∑ j, (a j • f j (U.idx ω) (U.rep x ω i)).val := by
  simp only [fixed]
  let g j n := (B n).tame.subtype ∘ₗ (B n).action (a j) ∘ₗ f j n
  filter_upwards [rep_chorus_sum U .univ (fun j => row U I (g j) x),
    eventually_all.mpr (fun j => rep_row U (g j) x)] with ω v w
  intro i
  rw [v, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => w j i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
