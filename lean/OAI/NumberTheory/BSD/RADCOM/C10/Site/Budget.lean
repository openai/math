module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Defs
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Score integrals and budgets for powers

A `Budget` for a mass function of rank intervals says: under the
probability biased by that mass, the sum of scores is centered with
second moment ≤ b times the number of probes. In this file:
linearity of score integrals (`pay`) and of the budget constraints;
budget implies the needed CS estimate for masses of subintervals;
product stability via independence.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Samples
open MeasureTheory

variable (Ω : Samples) {C C' C₁ C₂ : Type} [Fintype C] [Fintype C'] [Fintype C₁] [Fintype C₂]

/-- Relabel slot samples. -/
def rename (e : C ≃ C') : Ω.power C' ≃ᵐ Ω.power C :=
  (MeasurableEquiv.piCongrLeft (fun _ => Ω) e).symm

theorem rename_apply (e : C ≃ C') (ω : Ω.power C') :
    Ω.rename e ω = fun c => ω (e c) := rfl

theorem measurePreserving_rename (e : C ≃ C') :
    MeasurePreserving (Ω.rename e) (Ω.power C').μ (Ω.power C).μ :=
  (measurePreserving_piCongrLeft (fun _ => Ω.μ) e).symm

theorem integral_rename (e : C ≃ C') (f : Ω.power C → ℝ) :
    ∫ ω : Ω.power C', f (fun c => ω (e c)) ∂(Ω.power C').μ =
      ∫ ω, f ω ∂(Ω.power C).μ :=
  (Ω.measurePreserving_rename e).integral_comp' _

/-- Split slot samples. -/
def split (e : C₁ ⊕ C₂ ≃ C) : Ω.power C ≃ᵐ Ω.power C₁ × Ω.power C₂ :=
  (Ω.rename e).trans (MeasurableEquiv.sumPiEquivProdPi (fun _ => Ω))

theorem split_apply (e : C₁ ⊕ C₂ ≃ C) (ω : Ω.power C) :
    Ω.split e ω = (fun c => ω (e (.inl c)), fun c => ω (e (.inr c))) := rfl

theorem measurePreserving_split (e : C₁ ⊕ C₂ ≃ C) :
    MeasurePreserving (Ω.split e) (Ω.power C).μ
      ((Ω.power C₁).μ.prod (Ω.power C₂).μ) :=
  (measurePreserving_sumPiEquivProdPi (fun _ => Ω.μ)).comp (Ω.measurePreserving_rename e)

theorem integral_split (e : C₁ ⊕ C₂ ≃ C) (f : Ω.power C₁ → ℝ) (g : Ω.power C₂ → ℝ) :
    ∫ ω : Ω.power C, f (fun c => ω (e (.inl c))) * g (fun c => ω (e (.inr c))) ∂(Ω.power C).μ =
      (∫ ω, f ω ∂(Ω.power C₁).μ) * ∫ ω, g ω ∂(Ω.power C₂).μ :=
  ((Ω.measurePreserving_split e).integral_comp' fun p => f p.1 * g p.2).trans
    (integral_prod_mul f g)

theorem integrable_split (e : C₁ ⊕ C₂ ≃ C) {f : Ω.power C₁ → ℝ} {g : Ω.power C₂ → ℝ}
    (hf : Integrable f (Ω.power C₁).μ) (hg : Integrable g (Ω.power C₂).μ) :
    Integrable (fun ω : Ω.power C => f (fun c => ω (e (.inl c))) * g (fun c => ω (e (.inr c))))
      (Ω.power C).μ :=
  ((Ω.measurePreserving_split e).integrable_comp_of_integrable (hf.mul_prod hg) : _)

variable {D D₁ D₂ : Type} [Fintype D] [Fintype D₁] [Fintype D₂]

/-- Payoff on a mass function. -/
def pay (ξ : Ω → ℝ) (a : D ↪ C) (f : Ω.power C → ℝ) : ℝ :=
  ∫ ω, f ω * Ω.tally ξ a ω ∂(Ω.power C).μ

variable {Ω}

theorem slot_L2 {ξ : Ω → ℝ} (hξ : MemLp ξ 2 Ω.μ) (c : C) :
    MemLp (fun ω : Ω.power C => ξ (ω c)) 2 (Ω.power C).μ :=
  hξ.comp_measurePreserving (measurePreserving_eval (fun _ => Ω.μ) c)

theorem tally_L2 {ξ : Ω → ℝ} (hξ : MemLp ξ 2 Ω.μ) (a : D ↪ C) :
    MemLp (Ω.tally ξ a) 2 (Ω.power C).μ :=
  memLp_finsetSum Finset.univ fun i _ => slot_L2 hξ (a i)

private theorem int {f : Ω → ℝ} (hf : Continuous f) : Integrable f Ω.μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integrable_weight {f g : Ω → ℝ} (hf : Continuous f) (hg : Integrable g Ω.μ) :
    Integrable (fun ω => f ω * g ω) Ω.μ := by
  obtain ⟨_, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact hg.bdd_mul hf.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => hb ω trivial)

variable {ξ : Ω → ℝ} {f g : Ω.power C → ℝ}

theorem integrable_tally (hξ : MemLp ξ 2 Ω.μ) (a : D ↪ C) (hf : Continuous f) :
    Integrable (fun ω => f ω * Ω.tally ξ a ω) (Ω.power C).μ :=
  integrable_weight hf ((tally_L2 hξ a).integrable (by norm_num))

theorem integrable_tally_sq (hξ : MemLp ξ 2 Ω.μ) (a : D ↪ C) (hf : Continuous f) :
    Integrable (fun ω => f ω * Ω.tally ξ a ω ^ 2) (Ω.power C).μ := by
  apply integrable_weight hf
  simp only [sq]
  exact (tally_L2 hξ a).integrable_mul (tally_L2 hξ a)

theorem pay_congr (h : ∀ᵐ ω ∂(Ω.power C).μ, f ω = g ω) (ξ : Ω → ℝ) (a : D ↪ C) :
    Ω.pay ξ a f = Ω.pay ξ a g :=
  integral_congr_ae (h.mono fun _ he => congrArg (· * _) he)

theorem pay_add (hξ : MemLp ξ 2 Ω.μ) (a : D ↪ C) (hf : Continuous f) (hg : Continuous g) :
    Ω.pay ξ a (f+g) = Ω.pay ξ a f + Ω.pay ξ a g := by
  simp only [pay, Pi.add_apply, add_mul]
  exact integral_add (integrable_tally hξ a hf) (integrable_tally hξ a hg)

theorem pay_sub (hξ : MemLp ξ 2 Ω.μ) (a : D ↪ C) (hf : Continuous f) (hg : Continuous g) :
    Ω.pay ξ a (f-g) = Ω.pay ξ a f - Ω.pay ξ a g := by
  simp only [pay, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_tally hξ a hf) (integrable_tally hξ a hg)

theorem pay_sum (hξ : MemLp ξ 2 Ω.μ) (a : D ↪ C) (hf : Continuous f) :
    Ω.pay ξ a f = ∑ i : D, ∫ ω, f ω * ξ (ω (a i)) ∂(Ω.power C).μ := by
  simp only [pay, tally, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ =>
    integrable_weight hf ((slot_L2 hξ (a i)).integrable (by norm_num))

theorem pay_shift (hξ : MemLp ξ 2 Ω.μ) (a : D ↪ C) (hf : Continuous f) (c : ℝ) :
    Ω.pay (fun ω => ξ ω - c) a f = Ω.pay ξ a f -
      Fintype.card D * c * ∫ ω, f ω ∂(Ω.power C).μ := by
  have ht (ω) : Ω.tally (fun x => ξ x - c) a ω = Ω.tally ξ a ω - Fintype.card D * c := by
    simp [tally, Finset.sum_sub_distrib]
  unfold pay
  simp_rw [ht, mul_sub]
  rw [integral_sub (integrable_tally hξ a hf) ((int hf).mul_const _), integral_mul_const, mul_comm]

namespace Budget
variable {a : D ↪ C} {b : ℝ}

theorem pay_zero (hf : Ω.Budget ξ b a f) : Ω.pay ξ a f = 0 := hf.zero

theorem add (hf : Ω.Budget ξ b a f) (hg : Ω.Budget ξ b a g) (hξ : MemLp ξ 2 Ω.μ) :
    Ω.Budget ξ b a (f+g) where
  cont := hf.cont.add hg.cont
  nonneg ω := add_nonneg (hf.nonneg ω) (hg.nonneg ω)
  zero := by
    change Ω.pay .. = _
    rw [pay_add hξ _ hf.cont hg.cont, hf.pay_zero, hg.pay_zero, zero_add]
  second := by
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (integrable_tally_sq hξ _ hf.cont) (integrable_tally_sq hξ _ hg.cont),
      integral_add (int hf.cont) (int hg.cont), mul_add]
    exact add_le_add hf.second hg.second

theorem zero_fun : Ω.Budget ξ b a 0 where
  cont := continuous_const
  nonneg _ := le_rfl
  zero := by simp
  second := by simp

theorem sum {ι : Type*} (hξ : MemLp ξ 2 Ω.μ) (s : Finset ι) {p : ι → Ω.power C → ℝ}
    (hp : ∀ i ∈ s, Ω.Budget ξ b a (p i)) :
    Ω.Budget ξ b a (∑ i ∈ s, p i) :=
  Finset.sum_induction p (Ω.Budget ξ b a) (fun _ _ hu hv => hu.add hv hξ) zero_fun hp

/-- Weighted Cauchy–Schwarz for a submass. -/
theorem pay_sq_le (hf : Ω.Budget ξ b a f) (hξ : MemLp ξ 2 Ω.μ) (hg : Continuous g)
    (hle : ∀ᵐ ω ∂(Ω.power C).μ, 0 ≤ g ω ∧ g ω ≤ f ω) :
    Ω.pay ξ a g ^ 2 ≤
      (b * Fintype.card D * ∫ ω, f ω ∂(Ω.power C).μ) * ∫ ω, g ω ∂(Ω.power C).μ := by
  suffices h : discrim (∫ ω, g ω ∂(Ω.power C).μ) (Ω.pay ξ a g * 2)
      (b * Fintype.card D * ∫ ω, f ω ∂(Ω.power C).μ) ≤ 0 by
    unfold discrim at h; linarith
  apply discrim_le_zero
  intro x
  apply le_trans _ (add_le_add le_rfl hf.second)
  unfold pay
  rw [← integral_mul_const, mul_assoc _ 2, ← integral_mul_const, ← integral_add'
    ((int hg).mul_const _) ((integrable_tally hξ _ hg).mul_const _)]
  rw [← integral_add
    (((int hg).mul_const _).add ((integrable_tally hξ _ hg).mul_const _))
    (integrable_tally_sq hξ _ hf.cont)]
  apply integral_nonneg_of_ae (hle.mono _)
  rintro ω ⟨h1,h2⟩
  simp only [Pi.add_apply, Pi.zero_apply]
  linarith only [mul_nonneg h1 (sq_nonneg (x + Ω.tally ξ a ω)),
    mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (Ω.tally ξ a ω))]

end Budget

section
/- Helper notation. -/

private structure HasAvg (Ω : Samples) (u : Ω → ℝ) (x : ℝ) : Prop where
  int : Integrable u Ω.μ
  eq : ∫ ω, u ω ∂Ω.μ = x

private theorem HasAvg.add {u v : Ω → ℝ} {x y : ℝ}
    (h : HasAvg Ω u x) (k : HasAvg Ω v y) :
    HasAvg Ω (fun ω => u ω + v ω) (x+y) :=
  ⟨h.int.add k.int, by rw [integral_add h.int k.int, h.eq, k.eq]⟩

private theorem HasAvg.prod (e : C₁ ⊕ C₂ ≃ C)
    {u : Ω.power C₁ → ℝ} {v : Ω.power C₂ → ℝ} {x y : ℝ}
    (h : HasAvg (Ω.power C₁) u x) (k : HasAvg (Ω.power C₂) v y) :
    HasAvg (Ω.power C)
      (fun ω => u (fun c => ω (e (.inl c))) * v (fun c => ω (e (.inr c)))) (x*y) :=
  ⟨integrable_split Ω e h.int k.int, by rw [integral_split Ω e u v, h.eq, k.eq]⟩

private theorem HasAvg.congr {u v : Ω → ℝ} {x} (h : HasAvg Ω u x) (hv : ∀ ω, u ω = v ω) :
    ∫ ω, v ω ∂Ω.μ = x := by rw [← funext hv]; exact h.eq

private theorem hasAvg {u : Ω → ℝ} (h : Integrable u Ω.μ) :
    HasAvg Ω u (∫ ω, u ω ∂Ω.μ) := ⟨h, rfl⟩
end

namespace Budget
variable {a : D ↪ C} {a₁ : D₁ ↪ C₁} {a₂ : D₂ ↪ C₂}
    {p₁ : Ω.power C₁ → ℝ} {p₂ : Ω.power C₂ → ℝ} {b : ℝ}

private theorem first (hf : Ω.Budget ξ b a f) (hξ : MemLp ξ 2 Ω.μ) :
    HasAvg (Ω.power C) (fun ω => f ω * Ω.tally ξ a ω) 0 :=
  ⟨integrable_tally hξ _ hf.cont, hf.zero⟩

omit [Fintype C'] in
private lemma cont_proj (Ω : Samples) (e : C' → C) :
    Continuous (fun ω : Ω.power C => fun c => ω (e c)) :=
  continuous_pi fun c => continuous_apply (e c)

/-- Budget is stable under independent products on disjoint slots,
concatenating active-slot lists in any order. -/
theorem prod (h₁ : Ω.Budget ξ b a₁ p₁) (h₂ : Ω.Budget ξ b a₂ p₂)
    (hξ : MemLp ξ 2 Ω.μ)
    (e : C₁ ⊕ C₂ ≃ C) (d : D₁ ⊕ D₂ ≃ D)
    (hl : ∀ i, a (d (.inl i)) = e (.inl (a₁ i)))
    (hr : ∀ i, a (d (.inr i)) = e (.inr (a₂ i))) :
    Ω.Budget ξ b a (fun ω => p₁ (fun c => ω (e (.inl c))) * p₂ (fun c => ω (e (.inr c)))) := by
  have ht (ω : Ω.power C) : Ω.tally ξ a ω =
      Ω.tally ξ a₁ (fun c => ω (e (.inl c))) + Ω.tally ξ a₂ (fun c => ω (e (.inr c))) := by
    unfold tally
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    simp only [hl, hr]
  have k₁ := hasAvg (int h₁.cont)
  have k₂ := hasAvg (int h₂.cont)
  constructor
  · exact (h₁.cont.comp (cont_proj Ω _)).mul (h₂.cont.comp (cont_proj Ω _))
  · exact fun _ => mul_nonneg (h₁.nonneg _) (h₂.nonneg _)
  · have h := (HasAvg.prod e (h₁.first hξ) k₂).add (HasAvg.prod e k₁ (h₂.first hξ))
    refine (h.congr ?_).trans (by simp)
    intro ω
    rw [ht]
    ring
  · have cross := HasAvg.prod e (h₁.first hξ) (h₂.first hξ)
    have h := ((HasAvg.prod e (hasAvg (integrable_tally_sq hξ a₁ h₁.cont)) k₂).add
      (cross.add cross)).add (HasAvg.prod e k₁ (hasAvg (integrable_tally_sq hξ a₂ h₂.cont)))
    refine (h.congr ?_).trans_le ?_
    · intro ω
      rw [ht]
      ring
    · rw [integral_split Ω e p₁ p₂, ← Fintype.card_congr d, Fintype.card_sum, Nat.cast_add]
      simp only [mul_zero, add_zero]
      exact le_trans (add_le_add
        (mul_le_mul_of_nonneg_right h₁.second (integral_nonneg h₂.nonneg))
        (mul_le_mul_of_nonneg_left h₂.second (integral_nonneg h₁.nonneg))) (le_of_eq (by ring))

theorem inactive [IsEmpty D] (hf : Continuous f) (hf' : ∀ ω, 0 ≤ f ω) :
    Ω.Budget ξ b a f where
  cont := hf
  nonneg := hf'
  zero := by simp [tally]
  second := by simp [tally]

/-- Multiply by passive mass on complementary slots. -/
theorem passive (h₁ : Ω.Budget ξ b a₁ p₁) (hc : Continuous p₂) (hp : ∀ ω, 0 ≤ p₂ ω)
    (hξ : MemLp ξ 2 Ω.μ)
    (e : C₁ ⊕ C₂ ≃ C) (d : D₁ ≃ D)
    (hl : ∀ i, a (d i) = e (.inl (a₁ i))) :
    Ω.Budget ξ b a (fun ω => p₁ (fun c => ω (e (.inl c))) * p₂ (fun c => ω (e (.inr c)))) := by
  let n : Empty ↪ C₂ := Function.Embedding.ofIsEmpty
  exact h₁.prod (a₂ := n) (inactive hc hp) hξ e
    ((Equiv.sumEmpty D₁ Empty).trans d) hl (by simp)

theorem reindex (h₁ : Ω.Budget ξ b a₁ p₁) (hξ : MemLp ξ 2 Ω.μ)
    (e : C₁ ≃ C) (d : D₁ ≃ D) (he : ∀ i, a (d i) = e (a₁ i)) :
    Ω.Budget ξ b a (fun ω => p₁ (fun c => ω (e c))) := by
  simpa only [mul_one] using!
    h₁.passive (a := a) (p₂ := fun _ => 1) continuous_const (fun _ => zero_le_one)
      hξ ((Equiv.sumEmpty C₁ Empty).trans e) d he

end Budget
end OAI.NumberTheory.BSD.RADCOM.C10.Samples

namespace OAI.NumberTheory.BSD.RADCOM.C10.Site.Laws

variable {s : Kit} {d : Site s}

theorem centered_L2 (h : d.Laws) : MeasureTheory.MemLp d.centered 2 d.r.Ω.μ :=
  h.score.mem.sub (MeasureTheory.memLp_const _)

end OAI.NumberTheory.BSD.RADCOM.C10.Site.Laws
