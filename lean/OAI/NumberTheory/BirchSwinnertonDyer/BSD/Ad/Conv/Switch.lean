module
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positive mixed response of binary switches — abstract scalar lemmas

For independent convolution
(`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.HasConv.dist_sq_ten`). `Response F G H` is a
right derivative certificate; we prove it by lifting to generator switches,
where the statement is a downstream effect of a finite-temperature
two-score inequality `Ignition`. Here all functions are *variations*
(value at argument minus value at zero).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv
open Set Filter Topology

def Response (F G H : ℝ → ℝ) : Prop :=
  ∀ a b c : ℝ, Tendsto (fun t => F t / t) (𝓝[>] 0) (𝓝 a) →
    Tendsto (fun t => G t / t) (𝓝[>] 0) (𝓝 b) →
    Tendsto (fun t => H t / t) (𝓝[>] 0) (𝓝 c) → a*b ≤ c

def Ignition (C : ℝ) (F G H : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ t : ℝ, 0 < t →
    t*((F δ / δ)*(G δ / δ)) ≤ H t + C*δ

variable {F G H : ℝ → ℝ} {C : ℝ}

lemma Response.swap (h : Response F G H) : Response G F H := by
  intro b a c hg hf hh
  rw [mul_comm]
  exact h a b c hf hg hh

/-- Spectator removal. Applying this to one branch lift at a time
avoids simultaneous lifting. -/
lemma Response.peel (p : ℝ)
    (h : Response (fun t => F t + p*t) G (fun t => H t + p*G t)) :
    Response F G H := by
  intro a b c hf hg hh
  rw [← add_le_add_iff_right (p*b), ← add_mul]
  refine h _ _ _ ?_ hg ?_
  · apply (hf.add_const p).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [add_div, (mem_Ioi.mp ht).ne']
  · simpa [add_div,mul_div_assoc] using hh.add (hg.const_mul p)

lemma Ignition.response (h : Ignition C F G H) : Response F G H := by
  intro a b c hf hg hh
  refine ge_of_tendsto hh ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht := mem_Ioi.mp ht
  rw [le_div_iff₀' ht]
  have he : Tendsto (fun r => H t + C*r) (𝓝[>] 0) (𝓝 (H t)) := by
    have h₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (h₀.const_mul C).const_add (H t)
  apply le_of_tendsto_of_tendsto ((hf.mul hg).const_mul t) he
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact h δ hδ t ht

lemma Ignition.scale (h : Ignition C F G H) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Ignition ((a*b)*C) (fun t => a*F t) (fun t => b*G t)
      (fun t => (a*b)*H t) := by
  intro δ hd t ht
  convert! mul_le_mul_of_nonneg_left (h δ hd t ht) (mul_nonneg ha hb) using 1 <;> ring

lemma Ignition.limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {u v w : ι → ℝ → ℝ} {c : ι → ℝ}
    (hp : ∀ᶠ i in l, Ignition (c i) (u i) (v i) (w i))
    (hc : Tendsto c l (𝓝 C))
    (hu : ∀ t, Tendsto (fun i => u i t) l (𝓝 (F t)))
    (hv : ∀ t, Tendsto (fun i => v i t) l (𝓝 (G t)))
    (hw : ∀ t, Tendsto (fun i => w i t) l (𝓝 (H t))) :
    Ignition C F G H := fun δ hd t ht => le_of_tendsto_of_tendsto
      ((((hu δ).div_const δ).mul ((hv δ).div_const δ)).const_mul t)
      ((hw t).add (hc.mul_const δ))
      (hp.mono fun _ h => h δ hd t ht)

/--
Dyadic ignition. The coarse inequality expresses a three-way split: on
coordinates with scores `r,s ∈ [0,1]` we have
```
  δ (r+s) ≤ max (δ (a+s)) (δ (r+b)) (t*r*s − t*a⁺*b⁺ + 2δ)
```
(triple max). Indeed if neither first nor second branch works,
`a⁺ ≤ r, b⁺ ≤ s`.

Folding means taking tensor squares with scores averaged across copies.
For the joint score, `2 ×` product of averages equals the average of
`r₁s₁+r₂s₂`, `r₁s₂+r₂s₁`, so convexity applies.
-/
lemma ignition_of_dyadic {S : Type*} {F G H : S → ℝ → ℝ}
    (folds : ∀ x, ∃ y, ∀ t, F y (2*t) = 2*F x t ∧ G y (2*t) = 2*G x t ∧
      H y (2*t) ≤ 2*H x t)
    (nonneg : ∀ x δ, 0 < δ → 0 ≤ F x δ ∧ 0 ≤ G x δ)
    (C : ℝ) (hC : 0 < C)
    (coarse : ∀ x δ t a b, 0 < δ → 0 < t →
      δ*a + C < F x δ → δ*b + C < G x δ →
      t*(a⁺*b⁺) ≤ H x t + 2*δ + C)
    (x : S) : Ignition 2 (F x) (G x) (H x) := by
  intro δ hd t ht
  have aux (n : ℕ) (x : S) (δ t a b : ℝ) (hd : 0 < δ) (ht : 0 < t)
      (ha : δ*a + (1/2)^n*C < F x δ) (hb : δ*b + (1/2)^n*C < G x δ) :
      t*(a⁺*b⁺) ≤ H x t + 2*δ + (1/2)^n*C := by
    induction n generalizing x δ t with
    | zero =>
      simp only [pow_zero, one_mul] at ha hb ⊢
      exact coarse _ _ _ _ _ hd ht ha hb
    | succ n ih =>
      rw [pow_succ] at ha hb ⊢
      obtain ⟨y, hr⟩ := folds x
      have h := ih y (2*δ) (2*t) (by positivity) (by positivity)
        (by rw [(hr δ).1]; linarith only [ha]) (by rw [(hr δ).2.1]; linarith only [hb])
      linarith only [h, (hr t).2.2]
  have e : Tendsto (fun n : ℕ => (1/2)^n*C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).mul_const C
  let a (u : ℝ) (n : ℕ) := (u - 2*((1/2)^n*C))/δ
  have l {u : ℝ} (hu : 0 ≤ u) : Tendsto (fun n => (a u n)⁺) atTop (𝓝 (u/δ)) := by
    simpa [a, posPart_def, div_nonneg hu hd.le] using
      ((((e.const_mul 2).const_sub u).div_const δ).max (tendsto_const_nhds (x := 0)))
  have bad (n : ℕ) (u : ℝ) : δ*a u n + (1/2)^n*C < u := by
    rw [show δ*a u n = _ from mul_div_cancel₀ _ hd.ne']
    linarith only [show 0 < (1/2)^n*C from by positivity]
  obtain ⟨hf,hg⟩ := nonneg x δ hd
  rw [← add_zero (_ + 2 * δ)]
  exact le_of_tendsto_of_tendsto' (((l hf).mul (l hg)).const_mul t)
    (e.const_add _) (fun n => aux n x δ t _ _ hd ht (bad n _) (bad n _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv
