module

public import OAI.NumberTheory.BSD.C11.D.Joint.Lattice
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.Matrix.Order
import OAI.NumberTheory.BSD.C04.Herm.Norm
import OAI.NumberTheory.BSD.C04.Herm.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C12

open MeasureTheory Filter Set C11

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ι : Type*} [Fintype ι]

/-- Properties of a PSD form needed at the deterministic-metric step. -/
structure SquareLike (q : V → ℝ) : Prop where
  continuous : Continuous q
  smul (c : ℝ) (x) : q (c • x) = c^2 * q x
  nonneg (x) : 0 ≤ q x
  rad ⦃x y⦄ : q (x-y) = 0 → q x = q y

namespace SquareLike

lemma zero {q : V → ℝ} (h : SquareLike q) : q 0 = 0 := by
  simpa using h.smul 0 0

lemma comp {q : V → ℝ} (h : SquareLike q) (f : W →ₗ[ℝ] V) (hf : Continuous f) :
    SquareLike fun x => q (f x) where
  continuous := h.continuous.comp hf
  smul _ _ := by rw [map_smul, h.smul]
  nonneg _ := h.nonneg _
  rad := by intro x y he; exact h.rad (by rwa [← map_sub])

lemma norm_sq : SquareLike fun x : V => ‖x‖^2 where
  continuous := continuous_norm.pow 2
  smul _ _ := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nonneg _ := sq_nonneg _
  rad := by intro x y he; simp [sub_eq_zero] at he; rw [he]

lemma ext {q q' : (ι → ℝ) → ℝ} (h : SquareLike q) (h' : SquareLike q')
    (e : ∀ t, q (rvec t) = q' (rvec t)) (x : ι → ℝ) :
    q x = q' x := by
  refine rvecInduction (p := fun x => q x = q' x) x
    (isClosed_eq h.continuous h'.continuous) e ?_
  intro c _ y hy
  rw [h.smul, h'.smul, hy]

lemma of_quad {A : Herm ι ℝ} (ha : ∀ t, 0 ≤ A.quad (rvec t)) :
    SquareLike A.quad := by
  have hc : Continuous A.quad := Herm.continuous_quad continuous_const continuous_id
  have sc c x : A.quad (c • x) = c^2 * A.quad x := by
    rw [Herm.quad_smul_vec, star_trivial, sq]
  have pos x : 0 ≤ A.quad x := by
    refine rvecInduction (p := fun x => 0 ≤ A.quad x) x
      (isClosed_le continuous_const hc) ha ?_
    intro c _ y hy
    rw [sc]
    exact mul_nonneg (sq_nonneg _) hy
  refine ⟨hc, sc, pos, ?_⟩
  have hpsd := Herm.nonneg_iff.mp (Herm.nonneg_iff_quad.mpr pos)
  intro x y he
  rw [Herm.quad_eq, hpsd.dotProduct_mulVec_zero_iff, Matrix.mulVec_sub, sub_eq_zero] at he
  have swap := Matrix.vecMul_transpose A.mat x
  rw [Herm.transpose_mat] at swap
  rw [Herm.quad_eq, Herm.quad_eq, star_trivial, star_trivial, he, Matrix.dotProduct_mulVec,
    swap, he, dotProduct_comm]

end SquareLike

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Event degrees are integrals of a random form `q`. -/
structure Scores (μ : Measure X) (d : (ι → ℤ) → Set X → ℝ)
    (q : X → (ι → ℝ) → ℝ) : Prop where
  ae : ∀ᵐ x ∂μ, SquareLike (q x)
  integrable t : Integrable (fun x => q x (rvec t)) μ
  eq t {s} (hs : MeasurableSet s) : d t s = ∫ x in s, q x (rvec t) ∂μ

namespace Scores

variable {d : (ι → ℤ) → Set X → ℝ}

lemma congr {q q' : X → (ι → ℝ) → ℝ} (h : Scores μ d q) (he : q =ᵐ[μ] q') :
    Scores μ d q' where
  ae := by
    filter_upwards [h.ae, he] with x hx eq
    exact eq ▸ hx
  integrable t := (h.integrable t).congr (he.fun_comp (· (rvec t)))
  eq t s hs := (h.eq t hs).trans (integral_congr_ae
    (ae_restrict_of_ae (he.fun_comp (· (rvec t)))))

lemma exists_of_parLaw
    (hl : ∀ s, MeasurableSet s → ParLaw (fun t => d t s))
    (hn : ∀ t s, MeasurableSet s → 0 ≤ d t s)
    (hex : ∀ t, ∃ f, Integrable f μ ∧ ∀ s, MeasurableSet s →
      d t s = ∫ x in s, f x ∂μ) :
    ∃ q, Scores μ d q := by
  classical
  choose f hi hd using hex
  have hp : ∀ᵐ x ∂μ, ParLaw (fun t => f t x) := by
    unfold ParLaw
    refine ae_all_iff.mpr fun t => ae_all_iff.mpr fun u => ?_
    apply Integrable.ae_eq_of_forall_setIntegral_eq
      (fun x => f (t+u) x + f (t-u) x) (fun x => 2 * f t x + 2 * f u x)
      ((hi _).add (hi _)) (((hi _).const_mul _).add ((hi _).const_mul _))
    intro s hs _
    rw [integral_add ((hi _).integrableOn) ((hi _).integrableOn),
      integral_add ((hi _).integrableOn.const_mul _) ((hi _).integrableOn.const_mul _),
      integral_const_mul, integral_const_mul]
    simp only [← hd _ s hs]
    exact hl s hs t u
  have nn : ∀ᵐ x ∂μ, ∀ t, 0 ≤ f t x :=
    ae_all_iff.mpr fun t => ae_nonneg_of_forall_setIntegral_nonneg (hi t)
      fun s hs _ => (hd t s hs) ▸ hn t s hs
  let A x := latticeGram (fun t => f t x)
  have eq t : f t =ᵐ[μ] fun x => (A x).quad (rvec t) := by
    filter_upwards [hp] with x hx using (hx.quad_latticeGram t).symm
  refine ⟨fun x => (A x).quad, ?_, fun t => (hi t).congr (eq t), fun t s hs => ?_⟩
  · filter_upwards [nn, hp] with x hx hx'
    exact SquareLike.of_quad fun t => (hx t).trans_eq (hx'.quad_latticeGram t).symm
  exact (hd t s hs).trans (integral_congr_ae (ae_restrict_of_ae (eq t)))

end Scores

/-- Two scores on a pair agreeing on rectangles agree ae. -/
lemma ae_eq_of_rect {Y : Type*} [MeasurableSpace Y]
    {π : Measure (X × Y)} {f g : X × Y → ℝ}
    (hf : Integrable f π) (hg : Integrable g π)
    (e : ∀ s t, MeasurableSet s → MeasurableSet t →
      (∫ p in s ×ˢ t, f p ∂π) = ∫ p in s ×ˢ t, g p ∂π) :
    f =ᵐ[π] g := by
  refine hf.ae_eq_of_forall_setIntegral_eq _ _ hg fun u hu _ => ?_
  clear * - hu e hf hg
  have whole : (∫ p, f p ∂π) = ∫ p, g p ∂π := by
    simpa using e _ _ MeasurableSet.univ MeasurableSet.univ
  induction u, hu using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic u h =>
    obtain ⟨s, hs, t, ht, rfl⟩ := h
    exact e _ _ hs ht
  | compl u hu ih =>
    rw [← integral_add_compl hu hf, ← integral_add_compl hu hg, ih] at whole
    exact add_left_cancel whole
  | iUnion s hd hs ih =>
    rw [integral_iUnion hs hd hf.integrableOn, integral_iUnion hs hd hg.integrableOn]
    exact tsum_congr ih

/-- Coupled linear evaluation on the two coefficient blocks. -/
def couple (g h : (ι → ℝ) →ₗ[ℝ] V) : (ι ⊕ ι → ℝ) →ₗ[ℝ] V where
  toFun t := g (t ∘ Sum.inl) + h (t ∘ Sum.inr)
  map_add' t u := by
    change g (t ∘ Sum.inl + u ∘ Sum.inl) + h (t ∘ Sum.inr + u ∘ Sum.inr) = _
    rw [map_add, map_add, add_add_add_comm]
  map_smul' c t := by
    change g (c • (t ∘ Sum.inl)) + h (c • (t ∘ Sum.inr)) = _
    rw [map_smul, map_smul, ← smul_add]
    rfl

section couple
variable (g h : (ι → ℝ) →ₗ[ℝ] V)
omit [Fintype ι]

lemma couple_apply (t) : couple g h t = g (t ∘ Sum.inl) + h (t ∘ Sum.inr) := rfl

lemma couple_rvec (t) :
    couple g h (rvec t) = g (rvec (t ∘ Sum.inl)) + h (rvec (t ∘ Sum.inr)) := rfl

@[simp] lemma couple_elim (t u) :
    couple g h (Sum.elim t u) = g t + h u := rfl

lemma rvec_elim (t u : ι → ℤ) :
    rvec (Sum.elim t u) = Sum.elim (rvec t) (rvec u) := by
  funext i; cases i <;> rfl

private def elimL : (ι → ℝ) →ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun t := Sum.elim t 0
  map_add' _ _ := by ext i; cases i <;> simp
  map_smul' _ _ := by ext i; cases i <;> simp

private def elimR : (ι → ℝ) →ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun t := Sum.elim 0 t
  map_add' _ _ := by ext i; cases i <;> simp
  map_smul' _ _ := by ext i; cases i <;> simp

end couple

/-- Diagonal blocks of a paired degree on rectangles. -/
structure Blocks (μ : Measure X)
    (d : (ι ⊕ ι → ℤ) → Set (X × X) → ℝ)
    (d₁ d₂ : (ι → ℤ) → Set X → ℝ) : Prop where
  left u {s t} : MeasurableSet s → MeasurableSet t →
    d (Sum.elim u 0) (s ×ˢ t) = d₁ u s * μ.real t
  right u {s t} : MeasurableSet s → MeasurableSet t →
    d (Sum.elim 0 u) (s ×ˢ t) = μ.real s * d₂ u t

variable [IsFiniteMeasure μ]

lemma Scores.blocks
    {d : (ι ⊕ ι → ℤ) → Set (X × X) → ℝ}
    {d₁ d₂ : (ι → ℤ) → Set X → ℝ} {q} {q₁ q₂}
    (h : Scores (μ.prod μ) d q) (h₁ : Scores μ d₁ q₁) (h₂ : Scores μ d₂ q₂)
    (hb : Blocks μ d d₁ d₂) :
    ∀ᵐ p ∂μ.prod μ,
      (∀ x, q p (Sum.elim x 0) = q₁ p.1 x) ∧
      (∀ x, q p (Sum.elim 0 x) = q₂ p.2 x) := by
  have l u : (fun p => q p (rvec (Sum.elim u 0))) =ᵐ[μ.prod μ]
      (fun p => q₁ p.1 (rvec u)) := by
    apply ae_eq_of_rect (h.integrable _) ((h₁.integrable u).comp_fst _)
    intro s t hs ht
    rw [← h.eq _ (hs.prod ht), hb.left u hs ht, h₁.eq u hs]
    simpa using (setIntegral_prod_mul (μ := μ) (ν := μ)
      (fun a => q₁ a (rvec u)) (fun _ => 1) s t).symm
  have r u : (fun p => q p (rvec (Sum.elim 0 u))) =ᵐ[μ.prod μ]
      (fun p => q₂ p.2 (rvec u)) := by
    apply ae_eq_of_rect (h.integrable _) ((h₂.integrable u).comp_snd _)
    intro s t hs ht
    rw [← h.eq _ (hs.prod ht), hb.right u hs ht, h₂.eq u ht]
    simpa using (setIntegral_prod_mul (μ := μ) (ν := μ)
      (fun _ => 1) (fun b => q₂ b (rvec u)) s t).symm
  filter_upwards [ae_all_iff.mpr l, ae_all_iff.mpr r, h.ae,
    Measure.quasiMeasurePreserving_fst.ae h₁.ae, Measure.quasiMeasurePreserving_snd.ae h₂.ae]
    with p hl hr hp hp₁ hp₂
  constructor
  · apply (hp.comp elimL elimL.continuous_of_finiteDimensional).ext hp₁
    intro u
    simpa [rvec_elim] using! hl u
  · apply (hp.comp elimR elimR.continuous_of_finiteDimensional).ext hp₂
    intro u
    simpa [rvec_elim] using! hr u

/-- Deterministic common form. If every paired score vanishes on the kernel
of the coupled evaluation, it factors through that evaluation. Agreement
of diagonal blocks with unary scores then gives a single form on the space V.

All comparisons are ae per program pair; no common conull set is needed. -/
theorem common_scores {P : Type*} [FiniteDimensional ℝ V] (i₀ : P) (hμ : μ ≠ 0)
    (g : P → X → (ι → ℝ) →ₗ[ℝ] V)
    (basis : ∀ i, ∀ᵐ x ∂μ, Function.Bijective (g i x))
    {d : P → (ι → ℤ) → Set X → ℝ}
    {d₂ : P → P → (ι ⊕ ι → ℤ) → Set (X × X) → ℝ}
    (unary : ∀ i, ∃ q, Scores μ (d i) q)
    (pair : ∀ i j, ∃ q, Scores (μ.prod μ) (d₂ i j) q)
    (blocks : ∀ i j, Blocks μ (d₂ i j) (d i) (d j))
    (kernel : ∀ i j q, Scores (μ.prod μ) (d₂ i j) q →
      ∀ᵐ p ∂μ.prod μ, ∀ t, couple (g i p.1) (g j p.2) t = 0 → q p t = 0) :
    ∃ Q : V → ℝ, SquareLike Q ∧
      (∀ i, Scores μ (d i) (fun x t => Q (g i x t))) ∧
      (∀ i j, Scores (μ.prod μ) (d₂ i j)
        (fun p t => Q (couple (g i p.1) (g j p.2) t))) := by
  have : NeZero μ := ⟨hμ⟩
  choose u hu using unary
  choose f hf using pair
  have left i j : ∀ᵐ p ∂μ.prod μ, ∀ t v, couple (g i p.1) (g j p.2) t = g i p.1 v →
      f i j p t = u i p.1 v := by
    filter_upwards [(hf i j).blocks (hu i) (hu j) (blocks i j),
      (hf i j).ae, kernel i j _ (hf i j)] with p hb hp hk t v e
    rw [← hb.1]
    apply hp.rad
    apply hk
    rw [map_sub, e, couple_elim, map_zero, add_zero, sub_self]
  have cross i j : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ t v, g j y t = g i x v → u j y t = u i x v := by
    have h : ∀ᵐ p ∂μ.prod μ, ∀ t v, g j p.2 t = g i p.1 v → u j p.2 t = u i p.1 v := by
      filter_upwards [(hf i j).blocks (hu i) (hu j) (blocks i j), left i j]
        with p hb hl t v e
      rw [← hb.2]
      exact hl _ _ (by rw [couple_elim, map_zero, zero_add, e])
    exact Measure.ae_ae_of_ae_prod h
  -- The diagonal pair fixes Q on program i₀.
  obtain ⟨x₀, h₀, bij₀, cr₀⟩ :=
    ((hu i₀).ae.and ((basis i₀).and (cross i₀ i₀))).exists
  let e := LinearEquiv.ofBijective _ bij₀
  let Q : V → ℝ := fun w => u i₀ x₀ (e.symm w)
  have hQ : SquareLike Q :=
    h₀.comp e.symm.toLinearMap e.symm.toLinearMap.continuous_of_finiteDimensional
  have diag : ∀ᵐ y ∂μ, ∀ t, u i₀ y t = Q (g i₀ y t) := by
    filter_upwards [cr₀] with y hy t
    exact hy t _ (e.apply_symm_apply _).symm
  -- Pair this program with each other program in turn.
  have all_u j : u j =ᵐ[μ] (fun y t => Q (g j y t)) := by
    obtain ⟨x, hx, bij, cr⟩ := (diag.and ((basis i₀).and (cross i₀ j))).exists
    filter_upwards [cr] with y hy
    funext t
    obtain ⟨v, hv⟩ := bij.surjective (g j y t)
    rw [hy t v hv.symm, hx, hv]
  refine ⟨Q, hQ, fun i => (hu i).congr (all_u i), fun i j => (hf i j).congr ?_⟩
  filter_upwards [left i j, Measure.quasiMeasurePreserving_fst.ae
    ((basis i).and (all_u i))] with p hp h
  funext t
  obtain ⟨v, hv⟩ := h.1.surjective (couple (g i p.1) (g j p.2) t)
  rw [hp t v hv.symm, h.2, ← hv]

end OAI.NumberTheory.BSD.C12
