module

public import OAI.NumberTheory.BSD.C09.Vol.Scale
public import OAI.NumberTheory.BSD.C09.Vol.Box

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Numerics

open Filter Topology

class Basic (N : Numerics) : Prop where
  vol_boxed (N) {ι : Type} [Fintype ι] (P : WGraph ι) : Boxed (N.vol P)
  vol_secant_le (N) {ι : Type} [Fintype ι] [DecidableEq ι]
      (P : WGraph ι) (k : ι → ℝ) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
      N.vol P (k + Pi.single i t) - N.vol P k ≤
        t * N.vol (P.sub (Subtype.val : {j // j ≠ i} → ι)) (k ∘ Subtype.val)
  vol_convex (N) {ι : Type} [Fintype ι] [DecidableEq ι]
      (P : WGraph ι) (k : ι → ℝ) (i : ι) :
      ConvexOn ℝ Set.univ (fun t : ℝ => N.vol P (k + Pi.single i t))
  vol_zero (N) {ι : Type} [Fintype ι] (k : ι → ℝ) : N.vol 0 k = ∏ i, max 0 (k i)
  vol_reindex (N) {ι κ : Type} [Fintype ι] [Fintype κ]
      (P : WGraph ι) (k : ι → ℝ) (e : κ ≃ ι) :
      N.vol (P.sub e) (k ∘ e) = N.vol P k
  vol_join (N) {ι κ : Type} [Fintype ι] [Fintype κ]
      (P : WGraph ι) (Q : WGraph κ) (k : ι → ℝ) (k' : κ → ℝ) :
      N.vol (P.join Q) (Sum.elim k k') = N.vol P k * N.vol Q k'
  vol_weight (N) {ι : Type} [Fintype ι] (P : WGraph ι) (k s : ι → ℝ) :
      N.vol (P.weight s) (fun i => Real.exp (s i) * k i) =
        (∏ i, Real.exp (s i)) * N.vol P k
  vol_add_le (N) {ι : Type} [Fintype ι] (P Q : WGraph ι) (k : ι → ℝ) :
      N.vol (P + Q) k ≤ N.vol P (k + Q.mass)

export Basic (vol_boxed vol_secant_le vol_convex vol_zero vol_reindex vol_join vol_weight vol_add_le)

variable (N : Numerics) [Basic N]
variable {ι κ : Type} [Fintype ι] [Fintype κ] (P : WGraph ι) (k : ι → ℝ)

theorem vol_nonneg : 0 ≤ N.vol P k := (N.vol_boxed P).nonneg _

theorem vol_mono : Monotone (N.vol P) := (N.vol_boxed P).mono

theorem vol_le : N.vol P k ≤ ∏ i, max 0 (k i) := (N.vol_boxed P).le _

theorem vol_eq_zero {k : ι → ℝ} {i} (h : k i ≤ 0) : N.vol P k = 0 :=
  (N.vol_boxed P).eq_zero h

theorem vol_continuous : Continuous (N.vol P) := (N.vol_boxed P).continuous

theorem vol_tendsto_sub {α : Type*} (P : α → WGraph ι)
    {l : Filter α} {a b : α → ι → ℝ} {k : ι → ℝ}
    (ha : Tendsto a l (𝓝 k)) (hb : Tendsto b l (𝓝 k)) :
    Tendsto (fun x => N.vol (P x) (a x) - N.vol (P x) (b x)) l (𝓝 0) :=
  Boxed.tendsto_sub (fun _ => N.vol_boxed _) ha hb

theorem vol_scale (c : ℝ) (hc : 0 < c) :
    N.vol (c • P) (c • k) = c ^ Fintype.card ι * N.vol P k := by
  simpa only [Edges.weight_const, Real.exp_log hc, Finset.prod_const, Finset.card_univ]
    using! N.vol_weight P k (fun _ => Real.log c)

/-! ### Augmentation -/

open Sum

theorem vol_aug_zero (t : ℝ) :
    N.vol (P.aug 0) (Sum.elim k (fun _ => t)) = max 0 t * N.vol P k := by
  rw [Edges.aug_zero, N.vol_join, N.vol_zero, Fintype.prod_unique, mul_comm]

theorem vol_aug_secant_le (p : ι → WaveSum) {t u : ℝ} (h : t ≤ u) :
    N.vol (P.aug p) (Sum.elim k fun _ => u) -
      N.vol (P.aug p) (Sum.elim k fun _ => t) ≤ (u-t) * N.vol P k := by
  classical
  let e : ι ≃ {j : ι ⊕ Unit // j ≠ inr ()} := Equiv.ofBijective
    (fun i => ⟨inl i, by simp⟩) ⟨by simp [Function.Injective], by
      rintro ⟨(i|_), hj⟩
      · exact ⟨i, rfl⟩
      · exact (hj rfl).elim⟩
  let a := Sum.elim k (fun _ : Unit => t)
  have hv := N.vol_reindex ((P.aug p).sub Subtype.val) (a ∘ Subtype.val) e
  change N.vol P k = _ at hv
  have hu : Sum.elim k (fun _ : Unit => u) = a + Pi.single (inr ()) (u - t) := by
    funext i
    cases i <;> simp [a]
  rw [hv, hu]
  exact N.vol_secant_le (P.aug p) a (inr ()) (sub_nonneg.mpr h)

theorem vol_aug_le (p : ι → WaveSum) {t : ℝ} (ht : 0 ≤ t) :
    N.vol (P.aug p) (Sum.elim k fun _ => t) ≤ t * N.vol P k := by
  have h := N.vol_aug_secant_le P k p ht
  rw [N.vol_eq_zero (k := Sum.elim k fun _ : Unit => 0) (i := inr ()) _ le_rfl,
    sub_zero, sub_zero] at h
  exact h

end OAI.NumberTheory.BSD.C09.Numerics
