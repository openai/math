module

public import OAI.NumberTheory.Beal.WindowPrice.CostReduction
public import OAI.NumberTheory.Beal.WindowPrice.System

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

namespace TestPrice.At

variable {b : TestPrice K} (hb : b.At v κ)
include hb

theorem cost_congr {t t' : Test K A}
    (h : ∀ L : ScaledModel v κ, t.read L = t'.read L) :
    b.cost t = b.cost t' := by
  transfer_price hb
  intro L
  exact L.testPrice_congr (h L)

variable [pr : Profiles]
include pr

theorem cost_le {t t' : Test K A}
    (h : ∀ L : ScaledModel v κ, t.read L ≤ t'.read L) :
    b.cost t ≤ b.cost t' := by
  transfer_price hb
  intro L
  exact L.testPrice_le (h L)

theorem cost_le_of_ub {t t' : Test K A} {c : ℝ}
    (h : ∀ L : ScaledModel v κ, (t.read L).UB (t'.read L) (Asymptotic.const L.U c)) :
    b.cost t ≤ b.cost t' + c := by
  transfer_price hb
  intro L
  exact L.testPrice_le_of_ub (h L)

theorem cost_zero : b.cost (0 : Test K A) = 0 := by
  transfer_price hb
  intro L
  reduce_test_cost L
  simp

theorem cost_nonneg (t : Test K A) : 0 ≤ b.cost t :=
  hb.cost_zero (A := A) ▸ hb.cost_le (by simp)

theorem cost_mono {t t' : Test K A} (h : t ≤ t') : b.cost t ≤ b.cost t' := by
  obtain ⟨x, rfl⟩ := exists_add_of_le h
  exact hb.cost_le (by simp)

theorem cost_interp {t₀ t₁ t : Test K A} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ L : ScaledModel v κ, Read.Interp s (t₀.read L) (t₁.read L) (t.read L)) :
    b.cost t ≤ (1-s)*b.cost t₀ + s*b.cost t₁ := by
  transfer_price hb
  intro L
  reduce_test_cost L
  exact (h L).cost hs

theorem cost_pi {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    (t : ∀ i, Test K (A i)) :
    b.cost (∑ i, (t i).pull (show (Env.pi A).Local (A i) (fun x => x i) from
        fun _ _ _ h => h i)) = ∑ i, b.cost (t i) := by
  transfer_price hb
  intro L
  reduce_test_cost L
  simp only [Test.read_sum, Test.read_pull]
  exact Read.cost_pi (fun i => (t i).read L)

variable {Y : Type} [Finite Y] [Nonempty Y] {E : Env Y}

theorem cost_iso {f : Y ≃ X} (hf : E.IsIso A f) (t : Test K A) :
    b.cost (t.pull hf.local) = b.cost t := by
  transfer_price hb
  intro L
  reduce_test_cost L
  rw [Test.read_pull]
  exact Read.cost_comap (.of_forall fun _ => hf) _

theorem cost_prod (t : Test K A) (t' : Test K E) :
    b.cost (t.pull Env.local_fst + t'.pull Env.local_snd) = b.cost t + b.cost t' := by
  transfer_price hb
  intro L
  reduce_test_cost L
  rw [Test.read_add, Test.read_pull, Test.read_pull]
  exact Read.cost_prod ..

theorem cost_fst (t : Test K A) :
    b.cost (t.pull (Env.local_fst (B := E))) = b.cost t := by
  simpa only [map_zero, hb.cost_zero, add_zero] using hb.cost_prod (E := E) t 0

theorem cost_snd (t : Test K E) :
    b.cost (t.pull (Env.local_snd (A := A))) = b.cost t := by
  simpa only [map_zero, hb.cost_zero, zero_add] using hb.cost_prod (A := A) 0 t

end TestPrice.At

end WindowPrice
end OAI.NumberTheory.Beal
