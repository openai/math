module

public import OAI.NumberTheory.BSD.AG.Metric.UnaryDefs
public import OAI.NumberTheory.ShaFiniteness.Adelic.Conjugate
import OAI.NumberTheory.ShaFiniteness.Section.Split

/-!
## Unary sup norm API

Basic scalar, multiplicative, ultrametric, and Galois rules for the sup
norm on unary theta sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

open RankCircuits RankCircuits.EC ShaFiniteness

variable (E : Geo) (n : ℕ) (w : World)

@[mist_rule rhs] lemma supS_nonneg (f : Pt → ℂ) : 0 ≤ supS E n w f :=
  Real.iSup_nonneg (feeS_nonneg E 1 n w f)

@[simp] lemma supS_zero : supS E n w 0 = 0 := by
  simp [supS, feeS]

@[simp] lemma supS_one : supS E 0 w 1 = 1 := by
  simp [supS, feeS]

lemma supS_smul (c : ℂ) (f : Pt → ℂ) :
    supS E n w (c • f) = w.v c * supS E n w f := by
  unfold supS
  rw [Real.mul_iSup_of_nonneg (w.v.nonneg _)]
  simp_rw [feeS_smul]

@[simp] lemma supS_neg (f : Pt → ℂ) : supS E n w (-f) = supS E n w f := by
  simpa using supS_smul E n w (-1) f

lemma supS_pow (k : ℕ) (f : Pt → ℂ) :
    supS E (k*n) w (f^k) = supS E n w f ^ k := by
  unfold supS
  rw [Real.iSup_pow (feeS_nonneg E 1 n w f)]
  simp_rw [feeS_pow]

lemma feeS_conj (g : AutC) (f : Pt → ℂ) (P : Pt) :
    feeS E 1 n w (conjFn (fun a => E.auto a) g f) (E.auto g P) =
      feeS E 1 n (wact w g) f P := by
  simp [feeS, conjFn, E.auto_inv, v_wact, green_wact]

lemma supS_conj (g : AutC) (f : Pt → ℂ) :
    supS E n w (conjFn (fun a => E.auto a) g f) = supS E n (wact w g) f := by
  unfold supS
  rw [← (E.auto g).surjective.iSup_comp]
  simp_rw [feeS_conj]

variable {E n w} {f g : Pt → ℂ}

lemma over_supS {K : Amb} (hf : Covariant (fun a => E.auto a) K f) (n : ℕ) :
    ShaFiniteness.Over K (fun w => supS E n w f) :=
  over_iff.mpr (fun w g hg => by rw [← supS_conj, hf.conj hg])

lemma supS_le {b : ℝ} (h : ∀ P, feeS E 1 n w f P ≤ b) :
    supS E n w f ≤ b := ciSup_le h

variable (w)

lemma bddAbove_feeS (hf : f ∈ Sects E 1 n) :
    BddAbove (Set.range (feeS E 1 n w f)) := by
  rcases eq_or_ne f 0 with rfl|hne
  · exact ⟨0, by rintro _ ⟨_,rfl⟩; simp [feeS]⟩
  obtain ⟨R, -, c, hc, e⟩ := Sects.factor_one hf hne w
  refine ⟨c * E.slack w ^ n, ?_⟩
  rintro _ ⟨P,rfl⟩
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hc.le
  calc
    _ ≤ ∏ _i : Fin n, E.slack w :=
      Finset.prod_le_prod₀ (fun _ _ => E.delta_nonneg ..) (fun _ _ => E.delta_le ..)
    _ = _ := by simp

lemma feeS_le_supS (hf : f ∈ Sects E 1 n) (P : Pt) :
    feeS E 1 n w f P ≤ supS E n w f :=
  le_ciSup (bddAbove_feeS w hf) P

lemma eval_le_supS (hf : f ∈ Sects E 1 n) (P : Pt) :
    w.v (f P) * green E w P ^ n ≤ supS E n w f := by
  simpa only [feeS, one_smul] using feeS_le_supS w hf P

lemma supS_le_iff (hf : f ∈ Sects E 1 n) (b : ℝ) :
    supS E n w f ≤ b ↔ ∀ P, feeS E 1 n w f P ≤ b :=
  ⟨fun h P => (feeS_le_supS w hf P).trans h, supS_le⟩

lemma supS_eq_zero (hf : f ∈ Sects E 1 n) : supS E n w f = 0 ↔ f = 0 := by
  constructor
  · intro h
    funext P
    exact (feeS_eq_zero ..).mp (le_antisymm ((feeS_le_supS w hf P).trans h.le)
      (feeS_nonneg ..))
  · rintro rfl; exact supS_zero ..

lemma supS_pos (hf : f ∈ Sects E 1 n) (hne : f ≠ 0) : 0 < supS E n w f :=
  (supS_nonneg ..).lt_of_ne (Ne.symm ((supS_eq_zero w hf).not.mpr hne))

lemma supS_mul_le {m : ℕ} (hf : f ∈ Sects E 1 n) (hg : g ∈ Sects E 1 m) :
    supS E (n+m) w (f*g) ≤ supS E n w f * supS E m w g := by
  refine supS_le fun P => ?_
  rw [feeS_mul]
  exact mul_le_mul (feeS_le_supS w hf _) (feeS_le_supS w hg _) (feeS_nonneg ..) (supS_nonneg ..)

lemma supS_add_le (hf : f ∈ Sects E 1 n) (hg : g ∈ Sects E 1 n) :
    supS E n w (f+g) ≤ supS E n w f + supS E n w g := by
  refine supS_le fun P => le_trans ?_ (add_le_add (feeS_le_supS w hf P) (feeS_le_supS w hg P))
  simp only [feeS, Pi.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (w.v.add_le ..) (pow_nonneg (green_pos ..).le _)

lemma supS_sub_le_max [Mist.Ultra w.v] (hf : f ∈ Sects E 1 n) (hg : g ∈ Sects E 1 n) :
    supS E n w (f-g) ≤ max (supS E n w f) (supS E n w g) :=
  supS_le fun P => (feeS_ultra E 1 n w f g P).2.2.trans
    (max_le_max (feeS_le_supS w hf P) (feeS_le_supS w hg P))

lemma supS_add_le_max [Mist.Ultra w.v] (hf : f ∈ Sects E 1 n) (hg : g ∈ Sects E 1 n) :
    supS E n w (f+g) ≤ max (supS E n w f) (supS E n w g) := by
  simpa using supS_sub_le_max w hf ((Sects E 1 n).neg_mem hg)

variable {ι : Type*}

lemma supS_sum_le (s : Finset ι) (f : ι → Pt → ℂ) (hf : ∀ i ∈ s, f i ∈ Sects E 1 n) :
    supS E n w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supS E n w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hf
    exact (supS_add_le w hf.1 ((Sects E 1 n).sum_mem hf.2)).trans
      (add_le_add le_rfl (ih hf.2))

lemma supS_sum_le_loss (s : Finset ι) (f : ι → Pt → ℂ)
    (hf : ∀ i ∈ s, f i ∈ Sects E 1 n)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ s, supS E n w (f i) ≤ b) :
    supS E n w (∑ i ∈ s, f i) ≤ w.loss s.card * b :=
  supS_le fun P => feeS_sum E 1 n w s f P hb fun i hi =>
    (feeS_le_supS w (hf i hi) P).trans (h i hi)

lemma supS_sum_le_of_le [Mist.Ultra w.v] (s : Finset ι) (f : ι → Pt → ℂ)
    (hf : ∀ i ∈ s, f i ∈ Sects E 1 n)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ s, supS E n w (f i) ≤ b) :
    supS E n w (∑ i ∈ s, f i) ≤ b := by
  simpa [w.loss_ultra] using supS_sum_le_loss w s f hf hb h

lemma supS_comb_le_loss (s : Finset ι) (f : ι → Sects E 1 n) (c : ι → ℂ)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ s, w.v (c i) * supS E n w (f i) ≤ b) :
    supS E n w (∑ i ∈ s, c i • f i : Sects E 1 n) ≤ w.loss s.card * b := by
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
  refine supS_sum_le_loss w s _ (fun i _ => Submodule.smul_mem _ _ (f i).property) hb ?_
  simpa only [supS_smul]

lemma supS_basis_le [Fintype ι] (v : Module.Basis ι ℂ (Sects E 1 n)) (f : Sects E 1 n)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, w.v (v.repr f i) * supS E n w (v i) ≤ b) :
    supS E n w f ≤ w.loss (Fintype.card ι) * b := by
  simpa only [v.sum_repr, Finset.card_univ] using
    supS_comb_le_loss w Finset.univ v (v.repr f) hb (fun i _ => h i)

end OAI.NumberTheory.BSD.AG
