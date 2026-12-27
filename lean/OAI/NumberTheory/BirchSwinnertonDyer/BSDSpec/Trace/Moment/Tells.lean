module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Smooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.SchurGoal

/-! # Applying the trace estimates to a row of the table -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open BSD Filter Abelian Sums
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] [Places K]

structure Tells (d : ℕ) (t : FPlace K → ℂ) (χ : Galois K → ℂ) : Prop where
  central : Central χ
  cont : Continuous χ
  int (g) : ∃ n : ℤ, χ g = n
  mean_int : ∃ n : ℤ, mean χ = n
  rate {D : Type} [Group D] [Fintype D] (π : Galois K →* D)
      (hs : Function.Surjective π) (ho : IsOpen (π.ker : Set (Galois K)))
      (b : D → ℂ) (hc : Central b) (c : FPlace K → ℂ)
      (he : ∀ᶠ v in cofinite, c v = b (π v.arithFrob) * t v) :
    Rate (aggregate FPlace.q c) 0 0 (mean (fun g => b (π g) * χ g))
      (cost K d (Fintype.card D))

theorem Tells.sub {d} {t t' : FPlace K → ℂ} {χ χ'} (h : Tells d t χ)
    (h' : Tells d t' χ') : Tells d (fun v => t v - t' v) (fun g => χ g - χ' g) where
  central x g := congrArg₂ (· - ·) (h.central x g) (h'.central x g)
  cont := h.cont.sub h'.cont
  int g := by
    obtain ⟨n, hn⟩ := h.int g
    obtain ⟨m, hm⟩ := h'.int g
    exact ⟨n-m, by rw [hn,hm,Int.cast_sub]⟩
  mean_int := by
    obtain ⟨n, hn⟩ := h.mean_int
    obtain ⟨m, hm⟩ := h'.mean_int
    exact ⟨n-m, by rw [mean_sub h.cont h'.cont,hn,hm,Int.cast_sub]⟩
  rate π hs ho b hc c he := by
    simp only [mul_sub]
    have cb : Continuous (fun g => b (π g)) := ((lc_ker π ho).comp b).continuous
    rw [mean_sub (f := fun g => b (π g) * χ g) (g := fun g => b (π g) * χ' g)
      (cb.mul h.cont) (cb.mul h'.cont)]
    let c' (v : FPlace K) := b (π v.arithFrob) * t' v
    have r := h.rate π hs ho b hc (fun v => c v + c' v) (by
      filter_upwards [he] with v e
      rw [e,mul_sub]; exact sub_add_cancel ..)
    refine (r.sub (h'.rate π hs ho b hc c' (Eventually.of_forall fun _ => rfl))).congr ?_
    intro n _
    exact sub_eq_of_eq_add ((standard_goodQ K).aggregate_add c c' n)

variable (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (W : Rho (Galois K))

def meter := silk (Transfer.untwist ℓ W 1)

omit [Places K] in
lemma meter_mean : mean (meter ℓ W).char = (meter ℓ W).invDim :=
  artin_mean _ (silk_artin _)

open Transfer hiding cost

lemma active_one' : Active 1 := by simp

lemma m_one' : m 1 = 1 := by simpa using m_nat 1


omit [NumberField K] [Places K] in
lemma head_one {D : Type} [Group D] (π : Galois K →* D) (hs : Function.Surjective π) :
    head ℓ 1 W π hs = (untwist ℓ W 1).invKer π hs := by
  rw [head,_root_.ite_eq_left active_one',m_one']; rfl

private lemma bot_int (x : ℂ) (hx : x ∈ (⊥ : IntermediateField ℚ ℂ))
    (hi : IsIntegral ℤ x) : ∃ n : ℤ, x = n := by
  obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hx
  let j := (Algebra.ofId ℚ ℂ).restrictScalars ℤ
  have hc : IsIntegral ℤ c := (isIntegral_algHom_iff j j.injective).mp hi
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hc
  exact ⟨z, by simp⟩

lemma meter_int (h : Quality (standard K) ℓ ⊥ 1 W) (hs : W.Semisimple)
    (g : Galois K) : ∃ n : ℤ, (meter ℓ W).char g = n := by
  let M := meter ℓ W
  have hm : M.Artin := silk_artin _
  let π := QuotientGroup.mk' M.ρ.ker
  have ke : π.ker = M.ρ.ker := QuotientGroup.ker_mk' _
  have ho : IsOpen (π.ker : Set (Galois K)) := by rw [ke]; exact hm
  have sur : Function.Surjective π := QuotientGroup.mk'_surjective _
  have := hm.finite_quotient
  let := Fintype.ofFinite (Galois K ⧸ M.ρ.ker)
  have t := (h.bounds π sur ho hs).2.2.1 (π g)
  rw [head_one] at t
  rw [meter,silk_char _ π sur ke g]
  exact bot_int _ t.1 t.2


theorem tells (d : ℕ) (t : FPlace K → ℂ) (hd : W.dim ≤ (2*d)^2)
    (h : IsPure (standard K) ℓ ⊥ 2 W) (ss : W.Semisimple)
    (ht : ∀ᶠ v in cofinite, (v.q : ℂ) * t v = W.char v.arithFrob) :
    Tells d t (meter ℓ W).char where
  central := (meter ℓ W).char_conj
  cont := ((lc_ker _ (silk_artin (untwist ℓ W 1))).comp (LinearMap.trace ℂ _)).continuous
  int := meter_int ℓ W (by convert h.quality; norm_num) ss
  mean_int := ⟨(meter ℓ W).invDim, by rw [meter_mean]; simp⟩
  rate {D} _ _ π hs ho b hc c he := by
    have hb : Budget ⊥ b (Fintype.card D) := by simpa using budget_card ⊥ b
    have r := h.quality.normalized_rate_class_ss π hs ho ss hc hb (c := c) (by
      filter_upwards [he,ht] with v e t
      rw [e,mul_comm (b _), ← mul_assoc]
      congr 1
      norm_num
      exact t)
    rw [show ((2 : ℕ) : ℝ)/2 = 1 by norm_num, head_one] at r
    unfold meter
    rw [silk_mean _ π hs ho]
    refine r.mono le_rfl ?_
    refine (cost_mono (Nat.sub_le .. |>.trans hd) le_rfl zero_le_one).trans_eq ?_
    unfold cost Transfer.cost
    push_cast
    ring


/-- Pole detail for every Artin twist with the specified multiplicity. -/
def Rankin (L : Schur.LocalData (standard K)) (χ : Galois K → ℂ) : Prop :=
  ∀ τ : Rho (Galois K), τ.Artin →
    ∃ (n : ℕ) (Z : ℝ),
      mean (fun g => τ.char g⁻¹ * χ g) = n ∧
      Pole.Detail FPlace.q (Schur.twisted L τ) 1 n Z

theorem Rankin.triv {L : Schur.LocalData (standard K)} {χ}
    (h : Rankin L χ) :
    ∃ (n : ℕ) (Z : ℝ), mean χ = n ∧
      Pole.Detail FPlace.q (Schur.twisted L (.triv _)) 1 n Z := by
  simpa using h _ Rho.artin_triv

theorem rankin (L : Schur.LocalData (standard K))
    (h : Schur.Global L ℓ 2 W.dual W) :
    Rankin L (meter ℓ W).char := by
  intro τ hτ
  have t := h.detail τ hτ
  rw [show ((2 : ℕ) : ℝ)/2 = 1 by norm_num] at t
  refine ⟨_,_,?_,t⟩
  rw [meter, inner_product _ _ (silk_artin _) hτ,
    hom_silk _ _ hτ,Pole.mult,_root_.ite_eq_left active_one',m_one']

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
