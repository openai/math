module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.Norm

/-!
# Archimedean tensor prices

A complex counterpart of `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF`; natural logarithms.
Defined directly at complex places (even for arithmetic application)
and on arbitrary tensor shapes (`Box`).
The archimedean scale `lam` is positive.
In `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.exists_archGood`,
the price H over the algebraic closure of ℚ uses the trivial valuation.
The complex prices accommodate every
embedding into ℂ and every positive scale. For the array conventions,
see `OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/TensorDefs.lean`.
Box indices may be spliced freely across places, and exact
restriction means acting by a separable kernel.

This file contains
* `fee s x`: scaled log s log(x), in WithBot ℝ,
* `Ten.frob`: Frobenius norm, `Ker.matrix`,
* `Price`, `Price.Sharp` (triangle width), `Price.Inherits` (matrix-cost comparison),
  `Price.Fits` (both).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat Filter Topology
open scoped _root_.Matrix NNReal

namespace BSD.Ad

/-- Log price for a nonnegative real; nonpositives map to `⊥`. -/
def fee (s x : ℝ) : WithBot ℝ := wbScale s (wbExp.symm x.toNNReal)

variable {s x y : ℝ}

theorem wbExpScaled_fee (hs : 0 < s) (x : ℝ) :
    wbExpScaled s hs (fee s x) = x.toNNReal :=
  (wbExpScaled s hs).apply_symm_apply _

theorem coe_wbExpScaled_fee (hs : 0 < s) (hx : 0 ≤ x) :
    (wbExpScaled s hs (fee s x) : ℝ) = x := by
  rw [wbExpScaled_fee, Real.coe_toNNReal x hx]

theorem fee_wbExpScaled (hs : 0 < s) (a : WithBot ℝ) :
    fee s (wbExpScaled s hs a) = a :=
  (wbExpScaled s hs).injective (by simp [wbExpScaled_fee])

@[simp] theorem fee_eq_bot : fee s x = ⊥ ↔ x ≤ 0 := by
  rw [fee, wbScale_eq_bot, ← wbExp.injective.eq_iff]
  simp

@[simp] theorem fee_zero (s : ℝ) : fee s 0 = ⊥ := fee_eq_bot.mpr le_rfl

theorem fee_of_pos (s) (hx : 0 < x) : fee s x = ↑(s * Real.log x) := by
  rw [fee, ← wbScale_coe]
  apply congrArg
  rw [← wbExp.injective.eq_iff, OrderIso.apply_symm_apply]
  exact NNReal.eq (by rw [Real.coe_toNNReal x hx.le, wbExp_log hx])

@[simp] theorem fee_one (s : ℝ) : fee s 1 = 0 := by simp [fee_of_pos s one_pos]

@[simp] theorem fee_exp (s x : ℝ) : fee s (Real.exp x) = ↑(s * x) := by
  rw [fee_of_pos s (Real.exp_pos x), Real.log_exp]

theorem fee_mono (hs : 0 ≤ s) : Monotone (fee s) :=
  fun _ _ h => wbScale_mono hs (wbExp.symm.monotone (Real.toNNReal_le_toNNReal h))

theorem fee_le_iff (hs : 0 < s) (hy : 0 ≤ y) :
    fee s x ≤ fee s y ↔ x ≤ y := by
  rw [← (wbExpScaled s hs).le_iff_le, wbExpScaled_fee, wbExpScaled_fee,
    Real.toNNReal_le_toNNReal_iff hy]

theorem fee_mul (s) (hx : 0 ≤ x) (y) :
    fee s (x * y) = fee s x + fee s y := by
  rw [fee, fee, fee, ← wbScale_add]
  apply congrArg
  apply wbExp.injective
  simp [Real.toNNReal_mul hx]

theorem fee_mul_left (s t x) : fee (s * t) x = wbScale s (fee t x) :=
  wbScale_mul ..

theorem fee_add_left (s t x) : fee (s + t) x = fee s x + fee t x := by
  rcases le_or_gt x 0 with h | h
  · simp [fee_eq_bot.mpr h]
  simp [fee_of_pos _ h, add_mul]

theorem fee_le_log (s x) : fee s x ≤ ↑(s * Real.log x) := by
  rcases le_or_gt x 0 with h | h
  · simp [fee_eq_bot.mpr h]
  exact (fee_of_pos s h).le

@[fun_prop]
theorem continuous_fee (hs : 0 < s) : Continuous (fee s) :=
  (wbExpScaled s hs).symm.continuous.comp (by fun_prop)

end BSD.Ad

namespace BSD.Flat

variable {E K : Type}

/-- Frobenius norm. -/
def Ten.frob (t : Ten E ℂ) : ℝ := Ad.l2 t.val

namespace Ten

theorem frob_nonneg (t : Ten E ℂ) : 0 ≤ t.frob := Ad.l2_nonneg _

@[simp] theorem frob_pos (t : Ten E ℂ) : 0 < t.frob ↔ t.NZ := Ad.l2_pos

@[simp] theorem frob_eq_zero (t : Ten E ℂ) : t.frob = 0 ↔ ¬ t.NZ := by
  rw [← frob_pos, not_lt, le_antisymm_iff, and_iff_left t.frob_nonneg]

@[simp] theorem frob_mul (t u : Ten E ℂ) : (t * u).frob = t.frob * u.frob :=
  Ad.l2_prod t.val u.val

@[simp] theorem frob_smul (x : ℂ) (t : Ten E ℂ) : (x • t).frob = ‖x‖ * t.frob :=
  Ad.l2_smul x t.val

@[simp] theorem frob_scalar (x : ℂ) : (scalar (P := E) x).frob = ‖x‖ := by
  change Ad.l2 (fun _ : Unit => x) = _
  simp [Ad.l2_const]

end Ten

/-- Kernel as matrix (target first). -/
def Ker.matrix {b c : Box E} [CommMonoid K] (k : Ker b c K) :
    Matrix c.I b.I K := Matrix.of fun j i => k.val i j

theorem Ker.mulVec_matrix {b c : Box E} [CommSemiring K] (k : Ker b c K)
    [Fintype b.I] (x : b.I → K) :
    k.matrix *ᵥ x = k.act x := by
  ext; simp [act, Matrix.mulVec, dotProduct, matrix, finsum_eq_sum_of_fintype, mul_comm]

/-- A matrix (indices target, source) placed as a tensor. For any matrix;
in case of a kernel, this tensor is separable. -/
abbrev Ten.choi (c b : Box E) (M : Matrix c.I b.I K) : Ten E K :=
  (c.prod b).tensor (fun z => M z.1 z.2)

end BSD.Flat

namespace BSD.Ad

/-- Tensor price at archimedean scale `lam`.

Naturality for separable kernels is contained in `kraus`, a stronger
rule for Kraus families. Weak ordinary-sum rule as in TF suffices
(exact direct-sum law and continuity will follow).
`teleport` says costs between different placements are controlled
by the given metric.
No sharpness requirement here. -/
structure Price (E : Type) [PseudoMetricSpace E] (lam : ℝ) where
  pos : 0 < lam
  toFun : Ten E ℂ → WithBot ℝ
  ne_bot_iff (t) : toFun t ≠ ⊥ ↔ t.NZ
  scalar (x) : toFun (Ten.scalar x) = fee lam ‖x‖
  mul (t u) : toFun (t * u) = toFun t + toFun u
  kraus {b : Box E} {L : Type} [Fintype L] {c : L → Box E}
    (k : ∀ i, Ker b (c i) ℂ)
    (h : ∀ x, (∑ i, l2 ((k i).act x) ^ 2) ≤ l2 x ^ 2) (x) :
    lse (lam / 2) (fun i => toFun ((c i).tensor ((k i).act x))) ≤ toFun (b.tensor x)
  add_bound (s : Finset E) : ∃ C : ℝ, ∀ (b : Box E), b.On s → ∀ u v : b.I → ℂ,
    toFun (b.tensor (u+v)) ≤ max (toFun (b.tensor u)) (toFun (b.tensor v)) + C
  teleport {L I : Type} [Finite L] [Finite I] {f g : Format E I}
    {A : L → Type} [∀ l, Finite (A l)] {x y : L → E}
    (a : I → ∀ l, A l) (ha : Function.Injective a)
    (hx : f.Morph (Format.legs x) a)
    (hy : g.Morph (Format.legs y) a)
    (u : I → ℂ) :
    toFun (Ten.of g u) ≤ toFun (Ten.of f u) +
      ↑(∑ᶠ l, dist (x l) (y l) * Real.log (Nat.card (A l)))

variable {E K : Type} {lam : ℝ}

namespace Price

attribute [simp] scalar mul

section
variable [PseudoMetricSpace E]

instance : CoeFun (Price E lam) (fun _ => Ten E ℂ → WithBot ℝ) := ⟨toFun⟩

@[ext] theorem ext {P Q : Price E lam} (h : ∀ t, P t = Q t) : P = Q := by
  cases P; cases Q; cases funext h; rfl

variable (P : Price E lam)

include P in
theorem halfPos : 0 < lam / 2 := half_pos P.pos

@[simp] theorem eq_bot_iff (t) : P t = ⊥ ↔ ¬ t.NZ := by
  rw [← P.ne_bot_iff,not_not]

/-- Real value (or zero when tensor zero). -/
def real (t : Ten E ℂ) : ℝ := (P t).unbotD 0

def width (s : Finset E) : ℝ :=
  P.real (Ten.diag ℂ s Bool) / Real.log 2

/- Topology API follows TF. -/
theorem coe_real (F : Price E lam) {t : Ten E ℂ} (h : t.NZ) : (F.real t : WithBot ℝ) = F t := by
  unfold real
  have := (F.ne_bot_iff t).mpr h
  generalize F t = x at *
  induction x <;> simp_all

theorem real_eq_zero (F : Price E lam) {t : Ten E ℂ} (h : ¬ t.NZ) : F.real t = 0 := by
  simp [real, (F.eq_bot_iff t).mpr h]

instance : TopologicalSpace (Price E lam) := .induced toFun inferInstance

theorem isEmbedding :
    IsEmbedding (toFun : Price E lam → Ten E ℂ → WithBot ℝ) :=
  ⟨⟨rfl⟩, fun _ _ h => ext (congrFun h)⟩

instance : T2Space (Price E lam) := isEmbedding.t2Space

theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → Price E lam} {F} :
    Tendsto f l (𝓝 F) ↔ ∀ t, Tendsto (fun a => f a t) l (𝓝 (F t)) :=
  isEmbedding.tendsto_nhds_iff.trans tendsto_pi_nhds

theorem continuous_iff {α : Type*} [TopologicalSpace α] {f : α → Price E lam} :
    Continuous f ↔ ∀ t, Continuous (fun a => f a t) :=
  isEmbedding.continuous_iff.trans continuous_pi_iff

@[fun_prop] theorem continuous_apply (t : Ten E ℂ) :
    Continuous (fun F : Price E lam => F t) := continuous_iff.mp continuous_id t

@[fun_prop] theorem continuous_real (t : Ten E ℂ) :
    Continuous (fun F : Price E lam => F.real t) := by
  by_cases h : t.NZ
  · exact (WithBot.continuousOn_unbotD 0).comp_continuous (continuous_apply t)
      (fun F => (F.ne_bot_iff t).mpr h)
  · simpa only [fun F => real_eq_zero F h] using continuous_const

@[fun_prop] theorem continuous_width (s : Finset E) :
    Continuous (fun F : Price E lam => F.width s) := (continuous_real _).div_const _

variable [Field K]

/-- The comparison condition for a field K embedded in ℂ: linear
operations inherit their uniform H-cost plus lam times log operator norm.
Here costs are measured by H on Choi tensors; the x on which we apply
the operator can have arbitrary complex entries.
In particular implies pointwise comparison
`P(t) ≤ H(t) + lam log(frob(t))` for tensors over K, by creation operator. -/
def Inherits (H : TF E K) (σ : K →+* ℂ) : Prop :=
  ∀ (c b : Box E) [Fintype b.I] (M : Matrix c.I b.I K) (x : b.I → ℂ),
    P (c.tensor (M.map σ *ᵥ x)) ≤
    P (b.tensor x) + H (Ten.choi c b M) + fee lam (M.map σ).opNorm

end
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Triangle sharpness. Taps x y z may repeat. -/
def Sharp (P : Price E lam) : Prop :=
  ∀ (s : Finset E) (x y z : E), x ∈ s → y ∈ s → z ∈ s →
    (s : Set E) ⊆ convexHull ℝ {x,y,z} →
    P.width s = (dist x y + dist y z + dist z x) / 2 + lam / 2

structure Fits (P : Price E lam) [Field K] (H : TF E K) (σ : K →+* ℂ) : Prop where
  sharp : P.Sharp
  inherits : P.Inherits H σ

theorem isClosed_sharp : IsClosed {P : Price E lam | P.Sharp} := by
  simp only [Sharp, _root_.Set.ofPred_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_eq (continuous_width _) continuous_const

end Price
end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
