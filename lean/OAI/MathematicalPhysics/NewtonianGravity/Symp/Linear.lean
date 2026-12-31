module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Linear symplectic algebra

* Orthogonals.
* Transvections and involutions.
* Extension on frames by products of transvections (a symplectic
  Witt extension theorem).
* Infinitesimal frame extension (including explicit norm control).
* Projection and rank-one generation in the symplectic Lie algebra.
* Applications: determinant, paths, centralizer of a symplectic involution.

The key step in the frame extension proof is matching **one** further vector,
subject to fixing those already matched. If x and y pair nontrivially
a single transvection can take x to y. Otherwise go via an intermediate
vector and use two. The argument also works equivariantly for an involution,
using its plus and minus spaces.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed ContDiff

set_option maxSynthPendingDepth 3

/-! ## Extension by transvections -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Function (Injective Involutive)
open Module (finrank)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Bil E}

/-! ### Orthogonals -/

section
variable {W : Submodule ℝ E}

theorem IsSkew.mem_orth_left (hs : IsSkew Ω) {x : E} :
    x ∈ orth Ω W ↔ ∀ y ∈ W, Ω x y = 0 := by
  rw [mem_orth]
  constructor <;> intro h y hy <;> rw [hs, h y hy, neg_zero]

theorem IsSkew.le_orth_orth (hs : IsSkew Ω) (W : Submodule ℝ E) :
    W ≤ orth Ω (orth Ω W) :=
  fun _ hx => hs.mem_orth_left.mpr fun _ hy => hy _ hx

theorem orth_antitone (Ω : Bil E) : Antitone (orth Ω) :=
  fun _ _ h _ hx y hy => hx y (h hy)

theorem orth_eq (Ω : Bil E) (W : Submodule ℝ E) :
    orth Ω W = LinearMap.BilinForm.orthogonal Ω.toLinearMap₁₂ W := rfl

theorem IsSymp.nondegenerate (hs : IsSymp Ω) :
    LinearMap.BilinForm.Nondegenerate Ω.toLinearMap₁₂ :=
  ⟨fun _ => hs.eq_zero, fun _ => hs.eq_zero'⟩

variable [FiniteDimensional ℝ E]

theorem IsSymp.finrank_add_finrank_orth (hs : IsSymp Ω) (W : Submodule ℝ E) :
    finrank ℝ W + finrank ℝ (orth Ω W) = finrank ℝ E := by
  rw [orth_eq, LinearMap.BilinForm.finrank_orthogonal hs.nondegenerate,
    Nat.add_sub_of_le W.finrank_le]

theorem IsSymp.orth_orth (hs : IsSymp Ω) (W : Submodule ℝ E) :
    orth Ω (orth Ω W) = W := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (hs.skew.le_orth_orth W)
    (add_left_cancel (a := finrank ℝ (orth Ω W)) ?_)
  rw [add_comm, hs.finrank_add_finrank_orth, hs.finrank_add_finrank_orth]

theorem IsSymp.isLagrangian_iff (hs : IsSymp Ω) :
    IsLagrangian Ω W ↔ W ≤ orth Ω W ∧ 2 * finrank ℝ W = finrank ℝ E := by
  unfold IsLagrangian
  rw [two_mul, ← hs.finrank_add_finrank_orth W, add_right_inj]
  exact ⟨fun h => by rw [h]; exact ⟨le_rfl, rfl⟩,
    fun h => (Submodule.eq_of_le_of_finrank_eq h.1 h.2).symm⟩

theorem IsSymp.exists_orth (hs : IsSymp Ω) {x : E} (hx : x ∉ W) :
    ∃ y ∈ orth Ω W, Ω y x ≠ 0 := by
  by_contra! h
  exact hx (hs.orth_orth W ▸ mem_orth.mpr h)

theorem IsSymp.exists_orth₂ (hs : IsSymp Ω) {x y : E} (hx : x ∉ W) (hy : y ∉ W) :
    ∃ z ∈ orth Ω W, Ω z x ≠ 0 ∧ Ω z y ≠ 0 := by
  obtain ⟨u, hu, hux⟩ := hs.exists_orth hx
  obtain ⟨v, hv, hvy⟩ := hs.exists_orth hy
  by_cases huy : Ω u y = 0
  · by_cases hvx : Ω v x = 0
    · refine ⟨u + v, (orth Ω W).add_mem hu hv, ?_⟩
      rw [map_add, add_apply, hvx, add_zero, add_apply, huy, zero_add]
      exact ⟨hux, hvy⟩
    · exact ⟨v, hv, hvx, hvy⟩
  · exact ⟨u, hu, hux, huy⟩

end

/-! ### Transvections -/

/-- Infinitesimal transvection (rank at most one).
For symplectic Ω this is the Hamiltonian map of Ω(v,-)^2/2. -/
def shearLin (Ω : Bil E) (v : E) : Lin E E :=
  (Ω v).smulRight v

theorem shearLin_apply (Ω : Bil E) (v x : E) : shearLin Ω v x = Ω v x • v := rfl

/-- Transvection in direction v (symplectic if Ω is). -/
def transv (Ω : Bil E) (v : E) (t : ℝ) : Lin E E :=
  1 + t • shearLin Ω v

theorem transv_apply (Ω : Bil E) (v : E) (t : ℝ) (x : E) :
    transv Ω v t x = x + (t * Ω v x) • v := by
  rw [mul_smul]
  rfl

@[simp] theorem transv_zero (Ω : Bil E) (v : E) : transv Ω v 0 = 1 := by
  rw [transv, zero_smul, add_zero]

namespace IsSkew

theorem shearLin_mem (hs : IsSkew Ω) (v : E) : shearLin Ω v ∈ spAlg Ω := by
  intro x y
  simp only [shearLin_apply, map_smul, smul_apply, smul_eq_mul]
  rw [hs x v, mul_neg, neg_neg, mul_comm]

theorem preserves_transv (hs : IsSkew Ω) (v : E) (t : ℝ) :
    Preserves Ω Ω (transv Ω v t) := by
  intro x y
  simp only [transv_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hs.self v, hs x v]
  ring

theorem det_transv [FiniteDimensional ℝ E] (hs : IsSkew Ω) (v : E) (t : ℝ) :
    (transv Ω v t).det = 1 := by
  let a : Lin E ℝ := t • Ω v
  have he : (transv Ω v t).toLinearMap = LinearMap.transvection a.toLinearMap v :=
    LinearMap.ext fun x => transv_apply Ω v t x
  rw [ContinuousLinearMap.det, he, LinearMap.transvection.det]
  change 1 + t * Ω v v = 1
  rw [hs.self, mul_zero, add_zero]

theorem transv_add (hs : IsSkew Ω) (v : E) (s t : ℝ) :
    transv Ω v (s + t) = transv Ω v s * transv Ω v t := by
  refine ContinuousLinearMap.ext fun x => ?_
  change _ = transv Ω v s (transv Ω v t x)
  rw [transv_apply, transv_apply, transv_apply, map_add, map_smul, hs.self, smul_zero, add_zero]
  rw [add_comm s, add_mul, add_smul, add_assoc]

end IsSkew

theorem transv_neg (Ω : Bil E) (v : E) (t : ℝ) :
    transv Ω (-v) t = transv Ω v t := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [transv_apply, transv_apply, map_neg, neg_apply, mul_neg, neg_smul, smul_neg, neg_neg]

theorem Preserves.map_transv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β : Bil F} {A : Lin E F} (hp : Preserves Ω β A) (v : E) (t : ℝ) (x : E) :
    A (transv Ω v t x) = transv β (A v) t (A x) := by
  rw [transv_apply, transv_apply, map_add, map_smul, hp]

/-! ### Symplectic involutions -/

section
variable {σ : Lin E E}

theorem Preserves.involutive_pair (hp : Preserves Ω Ω σ)
    (hi : Involutive σ) (x y : E) :
    Ω (σ x) y = Ω x (σ y) := by
  rw [← hp x (σ y), hi]

theorem Preserves.commute_transv (hp : Preserves Ω Ω σ)
    {v : E} (hv : σ v = v ∨ σ v = -v) (t : ℝ) :
    Function.Commute σ (transv Ω v t) := by
  intro x
  rw [hp.map_transv]
  rcases hv with h | h
  · rw [h]
  · rw [h, transv_neg]

/-- Projection onto the e-eigenspace for σ an involution and e = ±1. -/
def signProj (σ : Lin E E) (e : ℝ) : Lin E E := (2 : ℝ)⁻¹ • (1 + e • σ)

theorem signProj_apply (σ : Lin E E) (e : ℝ) (x : E) :
    signProj σ e x = (2 : ℝ)⁻¹ • (x + e • σ x) := rfl

theorem add_signProj (σ : Lin E E) (x : E) :
    signProj σ 1 x + signProj σ (-1) x = x := by
  rw [signProj_apply, signProj_apply, ← smul_add, neg_smul,
    add_add_add_comm, add_neg_cancel, add_zero,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]

variable {e : ℝ}

private theorem sign_sq (he : e = 1 ∨ e = -1) : e * e = 1 := by
  rcases he with rfl | rfl <;> norm_num

theorem map_signProj (hi : Involutive σ) (he : e = 1 ∨ e = -1) (x : E) :
    σ (signProj σ e x) = e • signProj σ e x := by
  rw [signProj_apply, map_smul, map_add, map_smul, hi,
    smul_comm e (2:ℝ)⁻¹, smul_add e, smul_smul e, sign_sq he, one_smul, add_comm]

theorem signProj_fix (he : e = 1 ∨ e = -1) {x : E} (hx : σ x = e • x) :
    signProj σ e x = x := by
  rw [signProj_apply, hx, smul_smul, sign_sq he, one_smul,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]

theorem Preserves.signProj_pair (hp : Preserves Ω Ω σ)
    (hi : Involutive σ) (e : ℝ) (x y : E) :
    Ω (signProj σ e x) y = Ω x (signProj σ e y) := by
  simp only [signProj_apply, map_smul, map_add, smul_apply, add_apply,
    hp.involutive_pair hi]

theorem exists_eigen_notMem (hi : Involutive σ) {W : Submodule ℝ E} (h : W ≠ ⊤) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ x ∉ W, σ x = e • x := by
  by_contra! hn
  have hm (e : ℝ) (he : e = 1 ∨ e = -1) (x : E) : signProj σ e x ∈ W :=
    by_contra fun hh => hn e he _ hh (map_signProj hi he x)
  refine h (top_unique fun x _ => ?_)
  rw [← add_signProj σ x]
  exact W.add_mem (hm _ (.inl rfl) _) (hm _ (.inr rfl) _)

end

/-! ### Extension by transvections -/

section
variable {σ : Lin E E}

/-- Product of transvections along eigendirections of σ. -/
inductive TransvProd (Ω : Bil E) (σ : Lin E E) : Lin E E → Prop
  | one : TransvProd Ω σ 1
  | transvection (v : E) (hv : σ v = v ∨ σ v = -v) (t : ℝ) :
      TransvProd Ω σ (transv Ω v t)
  | mul {A B} : TransvProd Ω σ A → TransvProd Ω σ B → TransvProd Ω σ (A * B)

theorem TransvProd.preserves {A : Lin E E} (h : TransvProd Ω σ A) (hs : IsSkew Ω) :
    Preserves Ω Ω A := by
  induction h with
  | one => exact preserves_one _
  | transvection v _ t => exact hs.preserves_transv v t
  | mul _ _ ih ih' => exact ih.mul ih'

theorem TransvProd.commute {A : Lin E E} (h : TransvProd Ω σ A) (hp : Preserves Ω Ω σ) :
    Function.Commute σ A := by
  induction h with
  | one => exact fun _ => rfl
  | transvection _ hv t => exact hp.commute_transv hv t
  | @mul A B _ _ ih ih' =>
    intro x
    change σ (A (B x)) = A (B (σ x))
    rw [ih, ih']

variable [FiniteDimensional ℝ E]

/-- Match one vector, fixing W. -/
private theorem match_one
    (hs : IsSymp Ω) (hp : Preserves Ω Ω σ) (hi : Involutive σ)
    {W : Submodule ℝ E} (hw : ∀ w ∈ W, σ w ∈ W)
    {e : ℝ} (he : e = 1 ∨ e = -1)
    {x y : E} (hx : x ∉ W) (hy : y ∉ W)
    (hex : σ x = e • x) (hey : σ y = e • y)
    (ho : ∀ w ∈ W, Ω y w = Ω x w) :
    ∃ B, TransvProd Ω σ B ∧ B x = y ∧ ∀ w ∈ W, B w = w := by
  have step {x y} (hx : σ x = e • x) (hy : σ y = e • y)
      (ho : ∀ w ∈ W, Ω y w = Ω x w) (h : Ω y x ≠ 0) :
      ∃ B, TransvProd Ω σ B ∧ B x = y ∧ ∀ w ∈ W, B w = w := by
    refine ⟨transv Ω (y - x) (Ω y x)⁻¹, .transvection _ ?_ _, ?_, fun w hw => ?_⟩
    · rw [map_sub, hx, hy, ← smul_sub]
      rcases he with rfl | rfl
      · exact .inl (one_smul ..)
      · exact .inr (neg_one_smul ..)
    · rw [transv_apply, map_sub, sub_apply, hs.self, sub_zero,
        inv_mul_cancel₀ h, one_smul, add_sub_cancel]
    · rw [transv_apply, map_sub, sub_apply, ho w hw, sub_self,
        mul_zero, zero_smul, add_zero]
  by_cases h : Ω y x = 0
  · obtain ⟨u, hu, hux, huy⟩ := hs.exists_orth₂ hx hy
    -- Project u and take an intermediate vector z.
    let z := x + signProj σ e u
    have ez : σ z = e • z := by
      unfold z
      rw [map_add, hex, map_signProj hi he, smul_add]
    have oz (w) (h' : w ∈ W) : Ω z w = Ω x w := by
      have ew : signProj σ e w ∈ W :=
        W.smul_mem _ (W.add_mem h' (W.smul_mem _ (hw _ h')))
      unfold z
      rw [map_add, add_apply, hp.signProj_pair hi, hs.skew.mem_orth_left.mp hu _ ew, add_zero]
    have hzx : Ω z x ≠ 0 := by
      unfold z
      rw [map_add, add_apply, hs.self, zero_add, hp.signProj_pair hi, signProj_fix he hex]
      exact hux
    have hyz : Ω y z ≠ 0 := by
      unfold z
      rw [map_add, h, zero_add, hs.skew y, hp.signProj_pair hi, signProj_fix he hey]
      exact neg_ne_zero.mpr huy
    obtain ⟨B, hb, hx', hbw⟩ := step hex ez oz hzx
    obtain ⟨C, hc, hz', hcw⟩ :=
      step ez hey (fun w h' => (ho w h').trans (oz w h').symm) hyz
    exact ⟨C * B, hc.mul hb, (congrArg C hx').trans hz',
      fun w h' => (congrArg C (hbw w h')).trans (hcw w h')⟩
  exact step hex hey ho h

end

variable [FiniteDimensional ℝ E]

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Witt extension by transvections, also respecting involutions. Match f with g
given they are injective and have equal Gram forms. -/
theorem IsSymp.match_involutive (hs : IsSymp Ω)
    {σ : Lin E E} (hp : Preserves Ω Ω σ) (hi : Involutive σ)
    {τ : Lin F F} (ht : Involutive τ)
    {f g : F →ₗ[ℝ] E} (hf : Injective f) (hg : Injective g)
    (hfe : ∀ x, σ (f x) = f (τ x)) (hge : ∀ x, σ (g x) = g (τ x))
    (hgram : ∀ x y, Ω (f x) (f y) = Ω (g x) (g y)) :
    ∃ A, TransvProd Ω σ A ∧ ∀ x, A (f x) = g x := by
  have := FiniteDimensional.of_injective f hf
  let S (A : Lin E E) := LinearMap.eqLocus (A.toLinearMap.comp f) g
  obtain ⟨_, ⟨A, hA, rfl⟩, hmax⟩ :=
    wellFounded_gt.has_min (S '' {A | TransvProd Ω σ A})
      ⟨S 1, 1, TransvProd.one, rfl⟩
  refine ⟨A, hA, ?_⟩
  suffices h : S A = ⊤ from fun x => (show x ∈ S A by rw [h]; trivial)
  by_contra h
  -- One more direction to match.
  obtain ⟨e, he, x, hx, hex⟩ := exists_eigen_notMem ht h
  let W := (S A).map g
  change TransvProd Ω σ A at hA
  have hAp := hA.preserves hs.skew
  have hAe (y) : σ (A (f y)) = A (f (τ y)) := by rw [hA.commute hp, hfe]
  have hw : ∀ w ∈ W, σ w ∈ W := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hge]
    refine ⟨_, ?_, rfl⟩
    change A (f y) = g y at hy
    change A (f (τ y)) = g (τ y)
    rw [← hAe, hy, hge]
  obtain ⟨B, hB, hBx, hBw⟩ : ∃ B, TransvProd Ω σ B ∧
      B (A (f x)) = g x ∧ ∀ w ∈ W, B w = w := by
    refine match_one hs hp hi hw he ?_ ?_ ?_ ?_ ?_
    · rintro ⟨y, hy, heq⟩
      have hxy := hf (hAp.injective hs ((show A (f y) = _ from hy).trans heq))
      exact hx (hxy ▸ hy)
    · rintro ⟨y, hy, heq⟩
      exact hx ((hg heq) ▸ hy)
    · rw [hAe, hex, map_smul, map_smul]
    · rw [hge, hex, map_smul]
    · rintro _ ⟨y, hy, rfl⟩
      rw [← hgram, ← show A (f y) = g y from hy, hAp]
  apply hmax (S (B * A)) ⟨B * A, hB.mul hA, rfl⟩
  refine lt_of_le_not_ge ?_ (fun h => hx (h hBx))
  intro y hy
  change B (A (f y)) = g y
  rw [show A (f y) = g y from hy]
  exact hBw _ ⟨y, hy, rfl⟩

theorem IsSymp.exists_preserves_maps (hs : IsSymp Ω)
    {f g : F →ₗ[ℝ] E} (hf : Injective f) (hg : Injective g)
    (hgram : ∀ x y, Ω (f x) (f y) = Ω (g x) (g y)) :
    ∃ A : Lin E E, Preserves Ω Ω A ∧ ∀ x, A (f x) = g x := by
  obtain ⟨A, hA, hx⟩ :=
    hs.match_involutive (preserves_one _) (fun _ => rfl) (τ := 1) (fun _ => rfl)
      hf hg (fun _ => rfl) (fun _ => rfl) hgram
  exact ⟨A, hA.preserves hs.skew, hx⟩

end

section
variable {ι : Type*}

omit [FiniteDimensional ℝ E] in
theorem bil_linearCombination [Fintype ι] (Ω : Bil E) (f g : ι → E) (s t : ι → ℝ) :
    Ω (Fintype.linearCombination ℝ f s) (Fintype.linearCombination ℝ g t) =
      ∑ i, ∑ j, s i * (t j * Ω (f i) (g j)) := by
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply,
    map_sum Ω, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul Ω, smul_apply, map_smul, smul_eq_mul, smul_eq_mul]

/-- Match independent equal-Gram frames. No symplectic assumption on their span. -/
theorem IsSymp.exists_preserves_frame (hs : IsSymp Ω)
    {f g : ι → E} (hf : LinearIndependent ℝ f) (hg : LinearIndependent ℝ g)
    (hgram : ∀ i j, Ω (f i) (f j) = Ω (g i) (g j)) :
    ∃ A : Lin E E, Preserves Ω Ω A ∧ ∀ i, A (f i) = g i := by
  classical
  have : Finite ι := hf.finite
  let := Fintype.ofFinite ι
  obtain ⟨A, hA, h⟩ := hs.exists_preserves_maps
    hf.fintypeLinearCombination_injective hg.fintypeLinearCombination_injective
    (fun s t => by simp only [bil_linearCombination, hgram])
  exact ⟨A, hA, fun i => by
    simpa only [Fintype.linearCombination_apply_single, one_smul] using h (Pi.single i 1)⟩

end

variable {σ A : Lin E E}

theorem Preserves.transvProd_of_commute (ha : Preserves Ω Ω A)
    (hs : IsSymp Ω) (hp : Preserves Ω Ω σ) (hi : Involutive σ)
    (hc : Function.Commute σ A) :
    TransvProd Ω σ A := by
  obtain ⟨B, hB, h⟩ := hs.match_involutive hp hi hi
    (f := LinearMap.id) (g := A.toLinearMap)
    (fun _ _ h => h) (ha.injective hs) (fun _ => rfl) hc (fun x y => (ha x y).symm)
  exact (ContinuousLinearMap.ext h : B = A) ▸ hB

theorem Preserves.transvProd (ha : Preserves Ω Ω A) (hs : IsSymp Ω) :
    TransvProd Ω 1 A :=
  ha.transvProd_of_commute hs (preserves_one _) (fun _ => rfl) (fun _ => rfl)

theorem Preserves.det (ha : Preserves Ω Ω A) (hs : IsSymp Ω) : A.det = 1 := by
  have hp := ha.transvProd hs
  clear ha
  induction hp with
  | one => exact LinearMap.det_id
  | transvection v _ t => exact hs.skew.det_transv v t
  | @mul A B _ _ ih ih' =>
    have he : (A * B).det = A.det * B.det :=
      LinearMap.det_comp A.toLinearMap B.toLinearMap
    rw [he, ih, ih', mul_one]

/-- Analytic path through the symplectic centralizer of an involution. -/
theorem Preserves.path_of_commute (ha : Preserves Ω Ω A) (hs : IsSymp Ω)
    (hp : Preserves Ω Ω σ) (hi : Involutive σ) (hc : Function.Commute σ A) :
    ∃ p : ℝ → Lin E E, ContDiff ℝ ω p ∧ p 0 = 1 ∧ p 1 = A ∧
      ∀ t, Preserves Ω Ω (p t) ∧ Function.Commute σ (p t) := by
  have h := ha.transvProd_of_commute hs hp hi hc
  clear ha hc
  induction h with
  | one =>
    exact ⟨fun _ => 1, contDiff_const, rfl, rfl, fun _ => ⟨preserves_one _, fun _ => rfl⟩⟩
  | transvection v hv s =>
    refine ⟨fun t => transv Ω v (t * s), ?_, ?_, ?_, fun _ =>
      ⟨hs.skew.preserves_transv _ _, hp.commute_transv hv _⟩⟩
    · exact contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)
    · simp only [zero_mul, transv_zero]
    · simp only [one_mul]
  | mul _ _ ih ih' =>
    obtain ⟨p, hp, hp₀, hp₁, hpt⟩ := ih
    obtain ⟨q, hq, hq₀, hq₁, hqt⟩ := ih'
    refine ⟨fun t => p t * q t, hp.mul hq, ?_, ?_, ?_⟩
    · simp only [hp₀, hq₀, mul_one]
    · simp only [hp₁, hq₁]
    · intro t
      refine ⟨(hpt t).1.mul (hqt t).1, fun x => ?_⟩
      change σ (p t (q t x)) = p t (q t (σ x))
      rw [(hpt t).2, (hqt t).2]

theorem Preserves.path (ha : Preserves Ω Ω A) (hs : IsSymp Ω) :
    ∃ p : ℝ → Lin E E, ContDiff ℝ ω p ∧ p 0 = 1 ∧ p 1 = A ∧
      ∀ t, Preserves Ω Ω (p t) := by
  obtain ⟨p, hp, hp₀, hp₁, hpt⟩ := ha.path_of_commute hs (preserves_one _)
    (fun _ => rfl) (fun _ => rfl)
  exact ⟨p, hp, hp₀, hp₁, fun t => (hpt t).1⟩

end OAI.MathematicalPhysics.NewtonianGravity.Symp

/-! ## Symplectic Lie algebra -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Set

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Bil E} {σ : Bil F}
  {A X Y : Lin E E}

/-! ### Adjoint and projections -/

/-- Symplectic adjoint as a continuous linear map. -/
def spAdjL (Ω : Bil E) (σ : Bil F) : Lin (Lin E F) (Lin F E) :=
  (postcomp F Ω.inverse).comp
    ((flipₗᵢ ℝ E F ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (postcomp E σ.flip))

theorem spAdjL_apply (Ω : Bil E) (σ : Bil F) (A : Lin E F) :
    spAdjL Ω σ A = spAdj Ω σ A := rfl

/-- Projection to infinitesimal symplectic matrices. -/
def spProjL (Ω : Bil E) : Lin (Lin E E) (Lin E E) :=
  (2 : ℝ)⁻¹ • (1 - spAdjL Ω Ω)

theorem spProjL_apply (Ω : Bil E) (A : Lin E E) :
    spProjL Ω A = (2 : ℝ)⁻¹ • (A - spAdj Ω Ω A) := rfl

section
variable [FiniteDimensional ℝ E]

theorem spAdj_one (hs : IsSymp Ω) : spAdj Ω Ω 1 = 1 :=
  ContinuousLinearMap.ext fun _ => hs.ext_right fun _ => hs.spAdj_left ..

theorem spAdj_mul (hs : IsSymp Ω) (X Y : Lin E E) :
    spAdj Ω Ω (X * Y) = spAdj Ω Ω Y * spAdj Ω Ω X :=
  spAdj_comp hs hs ..

theorem preserves_iff_spAdj_mul (hs : IsSymp Ω) :
    Preserves Ω Ω A ↔ spAdj Ω Ω A * A = 1 :=
  preserves_iff_spAdj_comp hs

theorem spProjL_mem (hs : IsSymp Ω) (A : Lin E E) :
    spProjL Ω A ∈ spAlg Ω := by
  rw [spProjL_apply]
  refine (spAlg Ω).smul_mem _ ((mem_spAlg_iff_spAdj hs).mpr ?_)
  change spAdjL Ω Ω (A - spAdj Ω Ω A) = _
  rw [(spAdjL Ω Ω).map_sub, spAdjL_apply, spAdjL_apply, spAdj_spAdj hs hs, neg_sub]

theorem spProjL_of_mem (hs : IsSymp Ω) (h : A ∈ spAlg Ω) :
    spProjL Ω A = A := by
  rw [spProjL_apply, (mem_spAlg_iff_spAdj hs).mp h, sub_neg_eq_add, ← two_smul ℝ,
      inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem spProjL_one (hs : IsSymp Ω) : spProjL Ω 1 = 0 := by
  rw [spProjL_apply, spAdj_one hs, sub_self, smul_zero]

/-- Projection bundled with codomain restriction. -/
def IsSymp.proj (hs : IsSymp Ω) : Lin (Lin E E) (spAlg Ω) :=
  (spProjL Ω).codRestrict _ (spProjL_mem hs)

theorem IsSymp.coe_proj (hs : IsSymp Ω) (A : Lin E E) : (hs.proj A).val = spProjL Ω A := rfl

theorem IsSymp.proj_coe (hs : IsSymp Ω) (Y : spAlg Ω) : hs.proj Y = Y :=
  Subtype.ext (spProjL_of_mem hs Y.prop)

theorem IsSymp.proj_one (hs : IsSymp Ω) : hs.proj 1 = 0 :=
  Subtype.ext (spProjL_one hs)

theorem Preserves.eq_one_of_proj_eq_zero (ha : Preserves Ω Ω A) (hs : IsSymp Ω)
    (hp : hs.proj A = 0) (hn : ‖A - 1‖ < 2) : A = 1 := by
  have h : spProjL Ω A = 0 := congrArg Subtype.val hp
  have hA : spAdj Ω Ω A = A := by
    rw [spProjL_apply, smul_eq_zero] at h
    exact (sub_eq_zero.mp (h.resolve_left (by norm_num))).symm
  have haa := (preserves_iff_spAdj_mul hs).mp ha
  rw [hA] at haa
  have hsq : (A - 1) * (A - 1) = -((2 : ℝ) • (A - 1)) := by
    rw [sub_mul, mul_sub, haa, mul_one, one_mul, two_smul, neg_add,
        neg_sub, sub_eq_add_neg (1 - A), neg_sub]
  have hle := norm_mul_le (A - 1) (A - 1)
  rw [hsq, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hle
  exact sub_eq_zero.mp (by_contra fun hne =>
    (mul_lt_mul_of_pos_right hn (norm_pos_iff.mpr hne)).not_ge hle)

end

/-! ### Infinitesimal symplectic matrices -/

theorem mem_spAlg_iff_symm (hs : IsSkew Ω) :
    X ∈ spAlg Ω ↔ ∀ x y, Ω (X x) y = Ω (X y) x := by
  rw [mem_spAlg]
  exact forall₂_congr fun x y => by rw [hs (X y) x]

theorem spAlg_lie (hx : X ∈ spAlg Ω) (hy : Y ∈ spAlg Ω) :
    X * Y - Y * X ∈ spAlg Ω := by
  rw [mem_spAlg] at *
  intro x y
  simp only [sub_apply, mul_apply_eq_comp, map_sub]
  rw [hx (Y x), hy (X x), hy x, hx x, neg_neg, neg_neg, neg_sub]

/-! ### Infinitesimal extension -/

section
variable [FiniteDimensional ℝ E] {v d : Lin F E}

/-- Extend infinitesimal motions of a frame preserving pairings. The frame and motion are
conveniently given as maps `v` and `d` from a coefficient space. `p` is normally a left inverse
to `v` (used for the norm estimate); the weaker property here allows some dependencies. -/
theorem IsSymp.exists_spAlg_norm_le (hs : IsSymp Ω)
    (hpairs : ∀ x y, Ω (d x) (v y) = Ω (d y) (v x))
    {p : Lin E F} (hp : ∀ x, d (p (v x)) = d x) :
    ∃ X ∈ spAlg Ω, (∀ x, X (v x) = d x) ∧
      ‖X‖ ≤ ‖d‖ * ‖p‖ * (2 + ‖v‖ * ‖p‖) * ‖Ω‖ * ‖Ω.inverse‖ := by
  -- The bilinear form Ω(d ·, ·) on the frame × whole space is symmetric on
  -- frame × frame. Extend by inclusion-exclusion.
  let R : Bil E := Ω.comp (d.comp p)
  let B : Bil E := R + R.flip - (R.flip.comp (v.comp p)).flip
  let X := Ω.inverse.comp B
  have he (x y) : Ω (X x) y =
      Ω (d (p x)) y + Ω (d (p y)) x - Ω (d (p x)) (v (p y)) :=
    DFunLike.congr_fun (hs.apply_inverse (B x)) y
  refine ⟨X, (mem_spAlg_iff_symm hs.skew).mpr (fun x y => ?_), (fun x => ?_), ?_⟩
  · rw [he, he, hpairs, add_comm]
  · exact hs.ext_right fun y => by rw [he, hp, hpairs, add_sub_cancel_right]
  · have hR : ‖R‖ ≤ ‖Ω‖ * (‖d‖ * ‖p‖) :=
      (opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le ..) (norm_nonneg _))
    have hB : ‖B‖ ≤ ‖R‖ + ‖R‖ + ‖R‖ * (‖v‖ * ‖p‖) := by
      refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
      · simpa only [opNorm_flip] using norm_add_le R R.flip
      · rw [opNorm_flip]
        exact (opNorm_comp_le ..).trans
          (mul_le_mul (opNorm_flip _).le (opNorm_comp_le ..) (norm_nonneg _) (norm_nonneg _))
    conv_rhs =>
      rw [mul_comm _ ‖Ω.inverse‖, mul_comm _ ‖Ω‖, ← mul_assoc ‖Ω‖,
          mul_add, mul_two]
    exact (opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left (hB.trans
      (add_le_add (add_le_add hR hR) (mul_le_mul_of_nonneg_right hR (by positivity))))
      (norm_nonneg _))

end

open Module

/-! ### Connected generation -/

variable {ι : Type*} {v : ι → E}

/-- The family is connected by nonzero pairings. Empty family also allowed. -/
def PairConnected (Ω : Bil E) (v : ι → E) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => Ω (v a) (v b) ≠ 0) i j

variable [FiniteDimensional ℝ E] {W : Submodule ℝ (Lin E E)}

/-- The projected product is half the bracket. -/
theorem spProjL_mul (hs : IsSymp Ω) (hx : X ∈ spAlg Ω) (hy : Y ∈ spAlg Ω) :
    spProjL Ω (X * Y) = (2 : ℝ)⁻¹ • (X * Y - Y * X) := by
  rw [spProjL_apply, spAdj_mul hs,
    (mem_spAlg_iff_spAdj hs).mp hx, (mem_spAlg_iff_spAdj hs).mp hy, neg_mul_neg]

/-- At vectors orthogonal to the range, projection just divides by two. -/
theorem spProjL_of_orthogonal (hs : IsSymp Ω) {v : E} (h : ∀ x, Ω v (A x) = 0) :
    spProjL Ω A v = (2 : ℝ)⁻¹ • A v := by
  have h₀ : spAdj Ω Ω A v = 0 := hs.eq_zero fun x => by rw [hs.spAdj_left, h]
  rw [spProjL_apply, smul_apply, sub_apply, h₀, sub_zero]

/-- To span the symplectic Lie algebra, project rank-one maps
Ω(v_j,-) v_i from any spanning system. -/
theorem spAlg_le_of_rank_one (hs : IsSymp Ω) (hspan : Submodule.span ℝ (range v) = ⊤)
    (h : ∀ i j, spProjL Ω ((Ω (v j)).smulRight (v i)) ∈ W) :
    spAlg Ω ≤ W := by
  intro X hx
  let b := finBasis ℝ E
  let c (i) := ((b.coord i).toContinuousLinearMap).comp X
  have he : X = ∑ i, (c i).smulRight (b i) := by
    refine ContinuousLinearMap.ext fun z => ?_
    rw [sum_apply]
    exact (b.sum_repr (X z)).symm
  -- Extend in each argument using linearity.
  have extend (L : Lin E (Lin E E)) (hv : ∀ i, spProjL Ω (L (v i)) ∈ W)
      (x) : spProjL Ω (L x) ∈ W := by
    have hle : ⊤ ≤ W.comap ((spProjL Ω).comp L).toLinearMap := by
      rw [← hspan]
      exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hv i)
    exact hle (Submodule.mem_top (x := x))
  let rank := (smulRightL ℝ E E).comp Ω
  rw [← spProjL_of_mem hs hx, he, map_sum]
  refine W.sum_mem fun k _ => ?_
  obtain ⟨x, he⟩ := hs.surjective (c k)
  rw [← he]
  exact extend (rank x) (fun i => extend (rank.flip (v i)) (h i) x) (b k)

/-- Lie generation by squares along directions with connected pairing graph
(as in the proof of Paper I, Proposition B:transfer).
In the Lie algebra picture, squares are infinitesimal transvections and mixed
products correspond to projections of rank-one maps to the Lie algebra.
An edge gives its mixed product as the bracket of the two squares (up to scalars).
If i and j do not pair but k and j do, use the bracket of the mixed (i,k) with the
square at j. -/
theorem spAlg_le_of_connected (hs : IsSymp Ω)
    (hspan : Submodule.span ℝ (range v) = ⊤) (hc : PairConnected Ω v)
    (hv : ∀ i, shearLin Ω (v i) ∈ W)
    (hlie : ∀ ⦃X Y⦄, X ∈ W → Y ∈ W → X * Y - Y * X ∈ W) :
    spAlg Ω ≤ W := by
  refine spAlg_le_of_rank_one hs hspan fun i j => ?_
  induction hc i j with
  | refl =>
    change spProjL Ω (shearLin Ω (v i)) ∈ W
    rw [spProjL_of_mem hs (hs.skew.shearLin_mem _)]
    exact hv i
  | @tail k j _ hkj ih =>
    -- Suffices to send v_j to a nonzero multiple of v_i by X in W and sp:
    -- multiply X by the square at j and project.
    suffices ∃ X ∈ spAlg Ω, X ∈ W ∧ ∃ c : ℝ, c ≠ 0 ∧ X (v j) = c • v i by
      obtain ⟨X, hx, hx', c, hc, hX⟩ := this
      have he : X * shearLin Ω (v j) = c • (Ω (v j)).smulRight (v i) :=
        ContinuousLinearMap.ext fun z => by
          rw [mul_apply_eq_comp, shearLin_apply, map_smul, hX, smul_comm]
          rfl
      rw [← W.smul_mem_iff hc, ← map_smul, ← he, spProjL_mul hs hx (hs.skew.shearLin_mem _)]
      exact W.smul_mem _ (hlie hx' (hv j))
    by_cases hij : Ω (v i) (v j) = 0
    · refine ⟨_, spProjL_mem hs _, ih, _, mul_ne_zero (inv_ne_zero two_ne_zero) hkj, ?_⟩
      rw [spProjL_of_orthogonal hs, smulRight_apply, smul_smul]
      intro x
      rw [smulRight_apply, map_smul, hs.skew (v j), hij, neg_zero, smul_zero]
    · exact ⟨_, hs.skew.shearLin_mem (v i), hv i, _, hij, rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Symp
