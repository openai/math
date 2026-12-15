module

public import OAI.NumberTheory.Beal.WindowPrice.System

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.WindowPrice
open Filter OAI.NumberTheory.Transcendence.Arith Topology Cone

/-- Candidate data for constructing a system. -/
structure Frame (K : Type) [Field K] [NumberField K] where
  C : TestPrice K
  W : FinPlace K → ℝ → TestPrice K
  v₀ : FinPlace K
  ι : Type
  lab : ι → ScaledModel v₀ 0
  ice : C.Transfer (fun i => (lab i).testPrice)
  warm (v : FinPlace K) {κ} (hk : 0 < κ) : (W v κ).At v κ

variable {K : Type} [Field K] [NumberField K]

namespace Frame
variable (F : Frame K)

lemma cold : F.C.At F.v₀ 0 :=
  F.ice.reindex F.lab (fun _ => rfl)

/-- The system properties at a single test. -/
structure OK {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) : Prop where
  same (i : F.ι) (ht : t.Taps) : (F.lab i).testPrice.cost t = F.C.cost t
  hom {g : ℝ} (hg : 0 < g) : F.C.cost (t.scale g) = g * F.C.cost t
  dom (v : FinPlace K) {κ} (hk : 0 < κ) (ht : t.Pure) :
    (F.W v κ).cost t ≤ F.C.cost t
  pf {κ : ℝ} (hk : 0 < κ) {s : Finset (FinPlace K)} (ht : t.Covered s) :
    ∑ v ∈ s, v.place.weight * (F.C.cost t - (F.W v κ).cost t) ≤
      F.C.cost (t.discount κ) - F.C.cost t + κ * t.fee

lemma assemble (h : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (t : Test K A), F.OK t) : Nonempty (System K) :=
  ⟨{ C := F.C
     W := F.W
     v₀ := F.v₀
     C_transfer' := F.ice.reindex (fun i => ⟨F.lab i, fun ht => (h _).same i ht⟩) (fun _ => rfl)
     W_transfer := F.warm
     C_scale := fun hg t => (h t).hom hg
     dom := fun v _ hk _ ht => (h _).dom v hk ht
     pf := fun hk _ _ ht => (h _).pf hk ht }⟩

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {E : Env Y}

omit [NumberField K] [Finite X] [Nonempty X] in
private lemma discount_zero (t : Test K A) : t.discount 0 = t := by
  induction t using Test.induct <;> simp_all

lemma ok_limit (t : Test K A) (t' : ℕ → Test K E)
    (h : ∀ n, F.OK (t' n)) (τ : ℝ)
    (htaps : ∀ n, t.Taps → (t' n).Taps)
    (hpure : ∀ n, t.Pure → (t' n).Pure)
    (hcov : ∀ n s, t.Covered s → (t' n).Covered s)
    (hfee : ∀ n, (t' n).fee = t.fee)
    (lim : ∀ {b : TestPrice K} {v κ}, b.At v κ → ∀ (d : ℝ) {g : ℝ}, 0 < g →
      Tendsto (fun n => b.cost (((t' n).discount d).scale g)) atTop
        (𝓝 (b.cost ((t.discount d).scale g) + g * τ))) :
    F.OK t := by
  have price {b : TestPrice K} {v κ} (hb : b.At v κ) :
      Tendsto (fun n => b.cost (t' n)) atTop (𝓝 (b.cost t + τ)) := by
    simpa [discount_zero] using lim hb 0 one_pos
  constructor
  · intro i ht
    simpa using tendsto_nhds_unique_of_eventuallyEq
      (price (F.lab i).testPrice_at) (price F.cold)
      (.of_forall fun n => (h n).same i (htaps n ht))
  · intro g hg
    have hx := lim F.cold 0 hg
    simp only [discount_zero] at hx
    simpa [mul_add] using tendsto_nhds_unique_of_eventuallyEq hx
      ((price F.cold).const_mul g) (.of_forall fun n => (h n).hom hg)
  · intro v κ hk ht
    simpa using le_of_tendsto_of_tendsto' (price (F.warm v hk)) (price F.cold)
      fun n => (h n).dom v hk (hpure n ht)
  · intro κ hk s ht
    have lhs := tendsto_finsetSum s fun v _ =>
      ((price F.cold).sub (price (F.warm v hk))).const_mul v.place.weight
    have hx := lim F.cold κ one_pos
    simp only [one_mul, Test.scale_one] at hx
    simpa using le_of_tendsto_of_tendsto' lhs
      ((hx.sub (price F.cold)).add_const (κ * t.fee)) fun n => by
        rw [← hfee n]
        exact (h n).pf hk (hcov n s ht)

end Frame
end OAI.NumberTheory.Beal.WindowPrice
