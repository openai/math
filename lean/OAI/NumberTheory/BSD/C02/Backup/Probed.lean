module

public import OAI.NumberTheory.BSD.C02.Backup.Probe
public import OAI.NumberTheory.BSD.C02.Sync.Mesh

/-!
# Mesh comparisons are determined by linear probe bounds
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Backup

open RankCircuits Sync
open Mean (Bounded)

/-- The comparisons of bounded observables can be presented as
an intersection of linear inequalities given by probes. -/
def Probed {Ω : Type*} (cmp : (Ω → ℝ) → ℝ → Prop) : Prop :=
  ∀ f c, Bounded f →
    (∀ (P : Probe Ω) (b : ℝ), (∀ g, Bounded g → cmp g c → P.test g ≤ b) → P.test f ≤ b) →
    cmp f c

variable {Pl : Type} {ν : Pl → ℝ} [Fintype Pl] [Nonempty Pl] (M : Mesh ν)

/-- Parent average on a mesh edge. -/
def parent (n : ℕ) : Mean M.Ω where
  avg := M.expect n
  const := M.expect_const n
  add := M.expect_add n
  const_mul c f := by
    simp only [Mesh.expect, Mean.const_mul, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]
  mono hf hg h := by
    apply div_le_div_of_nonneg_right _ M.mass_pos.le
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      ((M.mean n v).mono (hf.comp _) (hg.comp _) (fun _ => h _))
      (M.pos v).le

lemma probed_mesh : Probed M.Compare := by
  intro f c hf hall n v
  let new : Mean M.Ω := (M.mean (n + 1) v).map fun s => ⟨n + 1, v, s⟩
  apply Probe.compare_of_test_le (parent M n) new hf (M.scale n * c / ∑ v, ν v)
  intro P ho hn
  apply hall P
  intro g hg hc
  apply P.test_le_of_compare hg
  rw [ho, hn]
  exact hc n v

end OAI.NumberTheory.BSD.C02.Backup
