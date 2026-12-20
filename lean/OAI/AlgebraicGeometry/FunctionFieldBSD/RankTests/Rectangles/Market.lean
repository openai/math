module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SpectralPrices.Spec
public import OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric

/-!
# Matrix pricing calculus
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Rectangle
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Kronecker

variable {S : Type} (p : Price k S)
variable {X : Type} [Finite X]

def price (L : Layout S X) (T : X → k) : ℝ := p (Raw.of L T).obj

@[simp] lemma price_zero (L : Layout S X) : price p L 0 = 0 := by
  rw [price, Raw.obj_zero.mpr rfl, Price.zero]

lemma price_power (L : Layout S X) (T : X → k) (n : ℕ) :
    price p (L.pow n) (tpow T n) = n * price p L T := by
  change p ((Raw.of L T).power n).obj = _
  rw [Raw.power_obj, Price.pow]
  rfl

lemma price_scale (L : Layout S X) (T : X → k) (a : k) :
    price p L (a • T) ≤ price p L T := by
  apply p.res
  simpa only [Obj.res_obj, mul_comm, Pi.smul_def, smul_eq_mul] using
    Layout.res_mul T (L.pure_const a)

open Filter in
/-- Adaptation of seed `TP.of_mem_zcl` for price spectra. -/
lemma price_closed (L : Layout S X) (b : ℝ)
    {T} (hT : T ∈ zcl {U | price p L U ≤ b}) :
    price p L T ≤ b := by
  have hb : 0 ≤ b := by
    obtain h | ⟨U, hU⟩ := Set.eq_empty_or_nonempty {U | price p L U ≤ b}
    · simp [h] at hT
    exact le_trans (p.nonneg _) hU
  let := Fintype.ofFinite X
  let := L.finite_supp.to_subtype
  let g : L.supp → S := Subtype.val
  have hw := p.width_nonneg g
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and (eventually_compress (I := X) (K := k)
    (show 0 < ε / (p.width g + 1) by positivity))).exists
  obtain ⟨m, A, c, hm, hA, he⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hT n)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  rw [← price_power, he]
  cases isEmpty_or_nonempty (Fin m)
  · rw [Finset.sum_of_isEmpty, price_zero]
    positivity
  obtain ⟨i,hp⟩ := p.summation (L.pow n) (fun i => c i • A i) g
    (by simpa only [g, Subtype.range_val] using L.supp_pow n)
  apply hp.trans
  rw [mul_add]
  apply add_le_add
  · refine (price_scale ..).trans ?_
    obtain ⟨U, hU, e⟩ := hA i
    rw [← e, price_power]
    exact mul_le_mul_of_nonneg_left hU (by positivity)
  · refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) hm (bits_nonneg _) (by positivity)).trans ?_
    apply le_of_eq
    field_simp

variable {X' Y Y' : Type} [Finite X'] [Finite Y] [Finite Y']

abbrev mat (L : Layout S X) (M : Layout S Y) (A : Matrix X Y k) : Raw k S :=
  Raw.of (L.prod M) (fun ij => A ij.1 ij.2)

def cost (L : Layout S X) (M : Layout S Y) (A : Matrix X Y k) : ℝ :=
  p (mat L M A).obj

section
variable (L : Layout S X) (M : Layout S Y)

lemma cost_closed [Infinite k] (A : k → Matrix X Y k)
    (hA : ∀ i j, ∃ P : Polynomial k, ∀ t, P.eval t = A t i j)
    {b} (hb : ∀ t : k, t ≠ 0 → cost p L M (A t) ≤ b) :
    cost p L M (A 0) ≤ b := by
  apply price_closed p (L.prod M)
  choose P hP using hA
  simp only [← hP]
  apply polynomialCurve_zero_mem_zcl
  intro t ht
  simp only [hP]
  exact hb t ht

@[simp] lemma cost_zero : cost p L M 0 = 0 := price_zero ..

lemma cost_add {I : Type} [Finite I] (A B : Matrix X Y k)
    (g : I → S) (h : (L.prod M).supp ⊆ Set.range g) :
    cost p L M (A + B) ≤ max (cost p L M A) (cost p L M B) + p.width g := by
  obtain ⟨i,hi⟩ := p.summation _ ![(mat L M A).val, (mat L M B).val] g h
  simp only [Fin.sum_univ_two, bits_two, mul_one] at hi
  refine hi.trans (add_le_add ?_ le_rfl)
  fin_cases i
  · exact le_max_left ..
  · exact le_max_right ..

lemma cost_mul {Z : Type} [Fintype Z] (N : Layout S Z)
    (A : Matrix X Z k) (B : Matrix Z Y k) :
    cost p L M (A * B) ≤ cost p L N A + cost p N M B := by
  let r := (mat L N A).prod (mat N M B)
  refine le_trans (p.res (x := r.obj) ?_)
    (p.mul_le (mat L N A).obj (mat N M B).obj)
  apply Obj.res_obj.mpr
  have hf : ((L.prod M).prod N).Local r.lay (fun x => ((x.1.1,x.2), (x.2,x.1.2))) :=
    fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,⟨h.2,h.1.2⟩⟩
  have h := Layout.res_pull_contract r.val hf (Layout.pure_const _ (1:k))
  simp only [mul_one] at h
  exact h

lemma mat_ne_zero {A : Matrix X Y k} (hA : A ≠ 0) : (mat L M A).obj ≠ 0 := by
  intro h
  exact hA (Matrix.ext fun i j => congrFun (Raw.obj_zero.mp h) (i,j))

variable (L' : Layout S X') (M' : Layout S Y')

lemma mat_kron (A : Matrix X Y k) (B : Matrix X' Y' k) :
    (mat (L.prod L') (M.prod M') (A ⊗ₖ B)).obj = (mat L M A).obj * (mat L' M' B).obj := by
  rw [← Raw.prod_obj]
  exact Raw.obj_eq.mpr (.inl ⟨Equiv.prodProdProdComm ..,
    fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩, fun _ => rfl⟩)

lemma cost_kron_le (A : Matrix X Y k) (B : Matrix X' Y' k) :
    cost p (L.prod L') (M.prod M') (A ⊗ₖ B) ≤ cost p L M A + cost p L' M' B := by
  rw [cost, mat_kron]
  exact p.mul_le ..

lemma cost_kron {A : Matrix X Y k} {B : Matrix X' Y' k} (hA : A ≠ 0) (hB : B ≠ 0) :
    cost p (L.prod L') (M.prod M') (A ⊗ₖ B) = cost p L M A + cost p L' M' B := by
  rw [cost, mat_kron]
  exact p.mul (mat_ne_zero _ _ hA) (mat_ne_zero _ _ hB)

lemma cost_reindex (A : Matrix X Y k) (B : Matrix X' Y' k)
    (e : X ≃ X') (f : Y ≃ Y')
    (he : L.Local L' e) (hf : M.Local M' f)
    (h : ∀ i j, A i j = B (e i) (f j)) :
    cost p L M A = cost p L' M' B :=
  congrArg p (Raw.obj_eq.mpr (.inl ⟨e.prodCongr f,
    fun _ _ _ h => ⟨he _ h.1, hf _ h.2⟩, fun _ => h ..⟩))

end

abbrev leg (s : S) : Layout S X := Layout.atom s X
abbrev pair (s t : S) : Layout S (X × Y) := (leg s).prod (leg t)

omit [Finite X] [Finite Y] in
lemma pair_self (s : S) : pair s s = (leg s : Layout S (X × Y)) :=
  Layout.ext fun _ _ _ => ⟨fun h e => Prod.ext (h.1 e) (h.2 e),
    fun h => ⟨fun e => congrArg _ (h e), fun e => congrArg _ (h e)⟩⟩

@[simp] lemma cost_single (s : S) (A : Matrix X Y k) : cost p (leg s) (leg s) A = 0 := by
  apply p.pure_cost
  change (pair s s).Pure (fun ij => A ij.1 ij.2)
  rw [pair_self]
  exact (Layout.at_atom s _).pure

lemma cost_one [Nonempty X] [DecidableEq X] (s t : S) :
    cost p (leg s) (leg t) (1 : Matrix X X k) = p.d s t * bits X := by
  have : mat (leg s) (leg t) (1 : Matrix X X k) = Raw.edge k s t X := by
    unfold mat Raw.edge
    congr 1
    funext x
    simp [wire, Matrix.one_apply]
  rw [cost, this, Price.edge]

lemma cost_pair_one [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] (s t u v : S) :
    cost p (pair s t) (pair u v) (1 : Matrix (X × Y) (X × Y) k) =
      p.d s u * bits X + p.d t v * bits Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  unfold pair
  rw [← Matrix.one_kronecker_one, cost_kron, cost_one, cost_one] <;>
    exact one_ne_zero

lemma cost_move {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (L L' : Layout S U) (M M' : Layout S V) (A : Matrix U V k) :
    cost p L M A ≤ cost p L L' 1 + cost p L' M' A + cost p M' M 1 := by
  simpa only [Matrix.one_mul,Matrix.mul_one] using (cost_mul p L M M' (1 * A) 1).trans
    (add_le_add (cost_mul _ _ _ L' _ _) le_rfl)

end Rectangle
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
