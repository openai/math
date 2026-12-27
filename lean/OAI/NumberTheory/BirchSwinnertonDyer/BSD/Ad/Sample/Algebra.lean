module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
public import OAI.NumberTheory.BirchSwinnertonDyer.Constructions
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Laurent gates and height

Matrices of Laurent polynomials over Ω = algebraic numbers.
`ev g z` evaluates after Galois action `g`, using the fixed `qbarComplex`.
`Trim G a` is a logarithmic height control by finitely supported profile
`a` on rational places: uniform across conjugates, archimedean operator
norm on unit circle, nonarchimedean sup of entries' coefficients.
`DefinedOver K G`: all coefficients lie in intermediate field K.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open LaurentPolynomial
open scoped Classical

local notation "Ω" => AlgebraicClosure ℚ

abbrev Poly := LaurentPolynomial Ω
abbrev Envelope := BSD.Place ℚ →₀ ℝ

def emb (g : GalAbs ℚ) : Ω →+* ℂ :=
  (qbarComplex.comp g.toAlgHom).toRingHom

/-- Evaluate at nonzero z, or at 1 if z = 0. -/
def ev (g : GalAbs ℚ) (z : ℂ) : Poly →+* ℂ :=
  eval₂ (emb g) (if h : z = 0 then 1 else Units.mk0 z h)

variable (g : GalAbs ℚ)

@[simp] theorem ev_C (z : ℂ) (x : Ω) : ev g z (C x) = emb g x :=
  eval₂_C ..

theorem ev_T {z : ℂ} (h : z ≠ 0) (k : ℤ) : ev g z (T k) = z^k := by
  simp [ev, h, eval₂_T]

theorem ev_single {z : ℂ} (h : z ≠ 0) (k : ℤ) (x : Ω) :
    ev g z (.single k x) = emb g x * z^k := by
  rw [single_eq_C_mul_T, map_mul, ev_C, ev_T g h]

theorem ev_sum {z : ℂ} (h : z ≠ 0) (f : Poly) :
    ev g z f = ∑ k ∈ f.coeff.support, emb g (f.coeff k) * z^k := by
  calc
    _ = ev g z (∑ k ∈ f.coeff.support, .single k (f.coeff k)) :=
      congrArg _ (AddMonoidAlgebra.sum_coeff_single f).symm
    _ = _ := by simp only [map_sum, ev_single g h]

theorem continuousOn_ev (f : Poly) :
    ContinuousOn (fun z => ev g z f) ({0}ᶜ : Set ℂ) := by
  refine ContinuousOn.congr (f := fun z => ∑ k ∈ f.coeff.support,
    emb g (f.coeff k) * z^k) ?_ (fun _ hz => ev_sum g hz f)
  refine continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ?_
  exact continuousOn_id.zpow₀ k fun z hz => Or.inl hz

variable {A B D E : Type}

def DefinedOver (K : IntermediateField ℚ Ω) (G : Matrix A B Poly) : Prop :=
  ∀ i j k, (G i j).coeff k ∈ K

structure Trim [Finite A] [Finite B] (G : Matrix A B Poly) (a : Envelope) : Prop where
  nonneg : 0 ≤ a
  padic (v : FPlace ℚ) (g : GalAbs ℚ) (i j k) :
    v.absClosure (g ((G i j).coeff k)) ≤ Real.exp (a (.finite v))
  arch (g : GalAbs ℚ) (z : ℂ) (hz : ‖z‖ = 1) :
    (G.map (ev g z)).opNorm ≤ Real.exp (a (.infinite ratInf))

/-- Envelope cost at infinity only. -/
def extra (c : ℝ) : Envelope := Finsupp.single (.infinite ratInf) c

def bill (a : Envelope) := ∑ᶠ v, a v

@[simp] theorem extra_finite (c) (v) : extra c (.finite v) = 0 := by
  simp [extra]

@[simp] theorem extra_arch (c) : extra c (.infinite ratInf) = c := by
  simp [extra]

theorem extra_nonneg {c} (h : 0 ≤ c) : 0 ≤ extra c :=
  Finsupp.single_nonneg.mpr h

@[simp] theorem bill_extra (c) : bill (extra c) = c := by
  rw [bill, finsum_eq_single _ (.infinite ratInf), extra_arch]
  intro v h
  simp [extra, h]

@[simp] theorem bill_zero : bill 0 = 0 := by simp [bill]
@[simp] theorem bill_add (a b : Envelope) : bill (a+b) = bill a + bill b :=
  finsum_add_distrib (Finsupp.hasFiniteSupport _) (Finsupp.hasFiniteSupport _)

theorem bill_nonneg {a : Envelope} (ha : 0 ≤ a) : 0 ≤ bill a := finsum_nonneg ha

/- Additive coefficient conditions and multiplicative propagation -/

private theorem coeff_mul {S T U : AddSubgroup Ω} {f f' : Poly}
    (h : ∀ x ∈ S, ∀ y ∈ T, x*y ∈ U)
    (hf : ∀ k, f.coeff k ∈ S) (hf' : ∀ k, f'.coeff k ∈ T) :
    ∀ k, (f*f').coeff k ∈ U := by
  intro k
  rw [AddMonoidAlgebra.coeff_mul]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  beta_reduce
  split
  · exact h _ (hf _) _ (hf' _)
  · exact zero_mem _

private theorem coeff_mat_mul [Fintype B] {S T U : AddSubgroup Ω}
    {G : Matrix A B Poly} {H : Matrix B D Poly}
    (h : ∀ x ∈ S, ∀ y ∈ T, x*y ∈ U)
    (hg : ∀ i j k, (G i j).coeff k ∈ S) (hh : ∀ i j k, (H i j).coeff k ∈ T) :
    ∀ i j k, ((G * H) i j).coeff k ∈ U := by
  intro i j k
  rw [Matrix.mul_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact sum_mem fun b _ => coeff_mul h (hg i b) (hh b j) k

open scoped Kronecker

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {G G' : Matrix A B Poly}

namespace DefinedOver

theorem mono {L} (h : DefinedOver K G) (kl : K ≤ L) : DefinedOver L G :=
  fun i j k => kl (h i j k)

theorem zero : DefinedOver K (0 : Matrix A B Poly) := by intro i j k; simp

theorem add (h : DefinedOver K G) (h' : DefinedOver K G') :
    DefinedOver K (G+G') := by
  intro i j k
  simpa using K.add_mem (h i j k) (h' i j k)

theorem neg (h : DefinedOver K G) : DefinedOver K (-G) := by
  intro i j k
  simpa using K.neg_mem (h i j k)

theorem mul [Fintype B] {H : Matrix B D Poly}
    (h : DefinedOver K G) (hh : DefinedOver K H) : DefinedOver K (G*H) :=
  let s := K.toSubfield.toAddSubgroup
  coeff_mat_mul (S:=s) (T:=s) (U:=s) (fun _ x _ y => K.mul_mem x y) h hh

theorem kron {H : Matrix D E Poly}
    (h : DefinedOver K G) (hh : DefinedOver K H) : DefinedOver K (G ⊗ₖ H) :=
  let s := K.toSubfield.toAddSubgroup
  fun i j => coeff_mul (S:=s) (T:=s) (U:=s) (fun _ x _ y => K.mul_mem x y)
    (h i.1 j.1) (hh i.2 j.2)

theorem submatrix (h : DefinedOver K G) (f : D → A) (g : E → B) :
    DefinedOver K (G.submatrix f g) := fun i j => h (f i) (g j)

theorem bidi {H : Matrix D E Poly}
    (h : DefinedOver K G) (hh : DefinedOver K H) :
    DefinedOver K (Matrix.fromBlocks G 0 0 H) := by
  rintro (i|i) (j|j)
  exacts [h i j, zero i j, zero i j, hh i j]

theorem score [DecidableEq A] (s : ℤ) :
    DefinedOver K ((T s : Poly) • (1 : Matrix A A Poly)) := by
  intro i j k
  by_cases h : i = j
  · simp [h, T, Finsupp.single_apply, -single_eq_C_mul_T]; split <;> simp
  · simp [h]

theorem one [DecidableEq A] : DefinedOver K (1 : Matrix A A Poly) := by
  simpa using score (K:=K) (A:=A) 0

end DefinedOver

namespace Trim

variable {a b : Envelope}

private def ball (v : FPlace ℚ) (g : GalAbs ℚ) (c : ℝ) : AddSubgroup Ω where
  carrier := {x | v.absClosure (g x) ≤ Real.exp c}
  zero_mem' := by simp [Real.exp_nonneg]
  add_mem' := by
    intro x y hx hy
    simp only [_root_.Set.mem_ofPred_eq, map_add]
    exact (v.isNonarchimedean_absClosure _ _).trans (max_le hx hy)
  neg_mem' := by simp

private lemma ball_mul (v : FPlace ℚ) (g : GalAbs ℚ) (c d : ℝ) :
    ∀ x ∈ ball v g c, ∀ y ∈ ball v g d, x*y ∈ ball v g (c+d) := by
  intro x hx y hy
  change v.absClosure (g (x*y)) ≤ _
  rw [map_mul, map_mul, Real.exp_add]
  exact mul_le_mul hx hy (v.absClosure.nonneg _) (Real.exp_nonneg _)

theorem mul [Finite A] [Fintype B] [Finite D] {H : Matrix B D Poly}
    (h : Trim G a) (hh : Trim H b) : Trim (G*H) (a+b) where
  nonneg := add_nonneg h.nonneg hh.nonneg
  padic v g := coeff_mat_mul (ball_mul v g (a _) (b _)) (h.padic v g) (hh.padic v g)
  arch g z hz := by
    rw [show (G*H).map (ev g z) = G.map (ev g z) * H.map (ev g z) from Matrix.ext fun i j =>
      RingHom.map_matrix_mul G H i j (ev g z), Finsupp.add_apply, Real.exp_add]
    exact (Matrix.opNorm_mul_le ..).trans (mul_le_mul (h.arch g z hz) (hh.arch g z hz)
      (Matrix.opNorm_nonneg _) (Real.exp_nonneg _))

variable [Finite A] [Finite B] [Finite D] [Finite E]

theorem mono (h : Trim G a) (hab : a ≤ b) : Trim G b where
  nonneg := h.nonneg.trans hab
  padic v g i j k := (h.padic v g i j k).trans (Real.exp_le_exp.mpr (hab _))
  arch g z hz := (h.arch g z hz).trans (Real.exp_le_exp.mpr (hab _))

theorem kron {H : Matrix D E Poly}
    (h : Trim G a) (hh : Trim H b) : Trim (G ⊗ₖ H) (a+b) where
  nonneg := add_nonneg h.nonneg hh.nonneg
  padic v g i j := coeff_mul (ball_mul v g (a _) (b _)) (h.padic v g i.1 j.1)
    (hh.padic v g i.2 j.2)
  arch g z hz := by
    have e : (G ⊗ₖ H).map (ev g z) = G.map (ev g z) ⊗ₖ H.map (ev g z) := by
      ext; simp
    rw [e, Matrix.opNorm_kronecker, Finsupp.add_apply, Real.exp_add]
    exact mul_le_mul (h.arch g z hz) (hh.arch g z hz)
      (Matrix.opNorm_nonneg _) (Real.exp_nonneg _)

theorem submatrix (h : Trim G a) {f : D → A} {g : E → B}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Trim (G.submatrix f g) a where
  nonneg := h.nonneg
  padic v s i j := h.padic v s (f i) (g j)
  arch s z hz := (Matrix.opNorm_submatrix_le _ hf hg).trans (h.arch s z hz)

theorem zero : Trim (0 : Matrix A B Poly) 0 where
  nonneg := le_rfl
  padic := by simp
  arch := by simp

theorem neg (h : Trim G a) : Trim (-G) a where
  nonneg := h.nonneg
  padic v g i j k := by simpa using h.padic v g i j k
  arch g z hz := by
    rw [show (-G).map (ev g z) = -(G.map (ev g z)) by ext; simp, Matrix.opNorm_neg]
    exact h.arch g z hz

theorem add_same (h : Trim G a) (h' : Trim G' a) :
    Trim (G+G') (a+extra (Real.log 2)) where
  nonneg := add_nonneg h.nonneg (extra_nonneg (Real.log_nonneg (by norm_num)))
  padic v g i j k := by
    simp only [Matrix.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, extra_finite,
      add_zero]
    exact (ball v g _).add_mem (h.padic v g i j k) (h'.padic v g i j k)
  arch g z hz := by
    rw [Matrix.map_add, Finsupp.add_apply, extra_arch, Real.exp_add, Real.exp_log (by norm_num),
      mul_two]
    exact (Matrix.opNorm_add_le ..).trans (add_le_add (h.arch g z hz) (h'.arch g z hz))
    exact map_add (ev g z)

theorem add (h : Trim G a) (h' : Trim G' b) :
    Trim (G+G') (a+b+extra (Real.log 2)) :=
  (h.mono (le_add_of_nonneg_right h'.nonneg)).add_same (h'.mono (le_add_of_nonneg_left h.nonneg))

theorem bidi_same {H : Matrix D E Poly}
    (h : Trim G a) (hh : Trim H a) : Trim (Matrix.fromBlocks G 0 0 H) a where
  nonneg := h.nonneg
  padic v g := by
    rintro (i|i) (j|j)
    exacts [h.padic v g i j, (zero.mono h.nonneg).padic v g i j,
      (zero.mono h.nonneg).padic v g i j, hh.padic v g i j]
  arch g z hz := by
    have e : (Matrix.fromBlocks G 0 0 H).map (ev g z) =
        Matrix.fromBlocks (G.map (ev g z)) 0 0 (H.map (ev g z)) := by
      ext (i|i) (j|j) <;> simp
    rw [e, Matrix.opNorm_fromBlocks_zero₁₂₂₁]
    exact max_le (h.arch g z hz) (hh.arch g z hz)

theorem bidi {H : Matrix D E Poly}
    (h : Trim G a) (hh : Trim H b) : Trim (Matrix.fromBlocks G 0 0 H) (a+b) :=
  (h.mono (le_add_of_nonneg_right hh.nonneg)).bidi_same
    (hh.mono (le_add_of_nonneg_left h.nonneg))

theorem score [DecidableEq A] (s : ℤ) :
    Trim ((T s : Poly) • (1 : Matrix A A Poly)) 0 where
  nonneg := le_rfl
  padic v g i j k := by
    by_cases h : i = j
    · simp [h, T, Finsupp.single_apply, -single_eq_C_mul_T]; split <;> simp
    · simp [h]
  arch g z hz := by
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
    have e : ((T s : Poly) • (1 : Matrix A A Poly)).map (ev g z) =
        (z^s) • (1 : Matrix A A ℂ) := by
      ext i j
      by_cases h : i = j <;> simp [h, ev_T g hn]
    rw [e, Matrix.opNorm_smul, norm_zpow, hz, one_zpow, one_mul, Finsupp.zero_apply,
      Real.exp_zero]
    exact Matrix.opNorm_one_le

theorem one [DecidableEq A] : Trim (1 : Matrix A A Poly) 0 := by
  simpa using score (A:=A) 0

end Trim
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample
