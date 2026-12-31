module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Integrals -- internal
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

-- internal

/-!
# Energy pairing

Properties of the `pair` in the coercivity tests:
dual bound (`pair_bound`) and dilation invariance (`pair_scale`).
To work with integrals algebraically despite continuity hypotheses,
we also give a total symmetric bilinear extension `pairLin`, agreeing
on fields continuous away from zero. Factor this through `integrator`
(a linear extension of `DSS.periodIntegral`); useful for integration
by parts and sums of products.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

open scoped Accelerate FastAdditive

set_option autoImplicit false

public section
noncomputable section

variable {k : ℕ} {s t : ℝ} {f g : Met}

/-- Full contraction with Euclidean metrics. -/
def frobMet : Mat 4 →L[ℝ] Mat 4 →L[ℝ] ℝ := /-impl-/
  LinearMap.toContinuousBilinearMap <|
    LinearMap.mk₂ ℝ (fun a b => ∑ i, ∑ j, a i j * b i j)
      (by simp [add_mul, Finset.sum_add_distrib])
      (by simp [mul_assoc, Finset.mul_sum])
      (by simp [mul_add, Finset.sum_add_distrib])
      (by simp [mul_left_comm, Finset.mul_sum])

lemma frobMet_apply (a b : Mat 4) : frobMet a b = ∑ i, ∑ j, a i j * b i j := /-impl-/ by exact rfl

-- begin internal

private theorem extension (k : ℕ) :
    ∃ L : (X 4 → ℝ) →ₗ[ℝ] ℝ, ∀ φ, (∀ x, x ≠ 0 → ContinuousAt φ x) →
      L φ = DSS.periodIntegral k φ := by
  let S : Submodule ℝ (X 4 → ℝ) :=
    ⟨⟨⟨{φ | ∀ x, x ≠ 0 → ContinuousAt φ x},
      fun hf hg x h => (hf x h).add (hg x h)⟩, fun _ _ => continuousAt_const⟩,
      fun r _ hf x h => (hf x h).const_smul r⟩
  let L : S →ₗ[ℝ] ℝ :=
    ⟨⟨fun φ => DSS.periodIntegral k φ.val,
      fun f g => DSS.periodIntegral_add k f.property g.property⟩,
      fun r φ => DSS.periodIntegral_smul k r φ.val⟩
  obtain ⟨l, e⟩ := L.exists_extend
  exact ⟨l, fun φ h => LinearMap.congr_fun e ⟨φ, h⟩⟩

private lemma cont_frobMet (hf : ∀ x, x ≠ 0 → ContinuousAt f x)
    (hg : ∀ x, x ≠ 0 → ContinuousAt g x) :
    ∀ x, x ≠ 0 → ContinuousAt (fun x => frobMet (f x) (g x)) x :=
  fun x h => frobMet.continuous₂.continuousAt.comp₂ (hf x h) (hg x h)

-- end internal

/-- A linear extension of `DSS.periodIntegral k` from fields
continuous on the punctured space. -/
def integrator (k : ℕ) : (X 4 → ℝ) →ₗ[ℝ] ℝ := /-impl-/ (extension k).choose

lemma integrator_eq (k : ℕ) {φ : X 4 → ℝ} (h : ∀ x, x ≠ 0 → ContinuousAt φ x) :
    integrator k φ = DSS.periodIntegral k φ := /-impl-/
  (extension k).choose_spec φ h

/-- Bilinear extension of the pairing on punctured continuous fields. -/
def pairLin (k : ℕ) : Met →ₗ[ℝ] Met →ₗ[ℝ] ℝ := /-impl-/ by
  exact LinearMap.mk₂ ℝ (fun f g => integrator k fun x => frobMet (f x) (g x))
    (by intros; rw [← map_add]; congr 1; ext; simp)
    (by intros; rw [← map_smul]; congr 1; ext; simp)
    (by intros; rw [← map_add]; congr 1; ext; simp)
    (by intros; rw [← map_smul]; congr 1; ext; simp)

lemma pairLin_apply (k : ℕ) (f g : Met) :
    pairLin k f g = integrator k (fun x => frobMet (f x) (g x)) := /-impl-/ by exact rfl

lemma pairLin_eq_imp (k : ℕ) (hf : ∀ x, x ≠ 0 → ContinuousAt f x)
    (hg : ∀ x, x ≠ 0 → ContinuousAt g x) :
    pairLin k f g = pair k f g := /-impl-/ by
  rw [pairLin_apply, integrator_eq k (cont_frobMet hf hg)]
  rfl

lemma pairLin_eq (hf : Gear.Has k s f) (hg : Gear.Has k t g) :
    pairLin k f g = pair k f g := /-impl-/ by
  exact pairLin_eq_imp _ hf.2.cont hg.2.cont

lemma pairLin_comm (k : ℕ) (f g : Met) : pairLin k f g = pairLin k g f := /-impl-/ by
  rw [pairLin_apply, pairLin_apply]
  apply congrArg (integrator k)
  ext; simp [frobMet_apply, mul_comm]

lemma pair_bound (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k f g⦄, Gear.Has k s f → Gear.Has k (-s) g →
      |pair k f g| ≤ C * Mn k s f * Mn k (-s) g := /-impl-/ by
  obtain ⟨C, hc, h⟩ := DSS.periodIntegral_bilin 4 s frobMet
  exact ⟨C, hc, fun _ _ _ hf hg => h hf.2.bd hg.2.bd⟩

lemma pair_scale (hf : Gear.Has k s f) (hg : Gear.Has k t g) {a : ℝ} (ha : 0 < a) :
    pair k (Gear.scale a f) (Gear.scale a g) = pair k f g := /-impl-/ by
  exact DSS.periodIntegral_dilate (k := k) (f := fun x => frobMet (f x) (g x))
    (fun x => by simp only [hf.2.per x, hg.2.per x])
    (cont_frobMet hf.2.cont hg.2.cont) ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
