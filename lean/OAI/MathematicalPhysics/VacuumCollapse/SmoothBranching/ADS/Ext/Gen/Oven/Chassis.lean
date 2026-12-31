module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Core

/-!
# Rotations and multilinearity

A Rosen frame calculation. Affine velocities transport null momenta with a
common linear map. Computing on the screen coframe gives a planar rotation-
scaling; the polarization rotation has twice the angle. Covariance and
multilinearity propagate to the rows and Grams; see `Frame`.

We also give the reflection-parity calculation on the planar locus (F, A3,
proof of the physical rank proposition), and helper lemmas for applying
`Tree.Cuts` at the flat frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter
open Ext.Tree hiding vec
open scoped Topology Matrix

variable {R σ : Type} [Field R]

/-! ## Word calculus

To use the multilinearity API on all indices, even though we only interact
on a subset, add dummy scalar coordinates. -/

section Word
variable {A : Type} [AddCommMonoid A] [Module R A]
variable [Fintype σ] [dec : DecidableEq σ] {I : Finset σ} {f : (σ → A) → R}

private def pad (I : Finset σ) (f : (σ → A) → R) (x : σ → A × R) : R :=
  (∏ i ∈ Iᶜ, (x i).2) * f (fun i => (x i).1)

open Function

private theorem pad_lin (h : Multi R I f) (m : σ → A × R) (i : σ) (x y : A × R) (r s : R) :
    pad I f (update m i (r • x + s • y)) =
      r • pad I f (update m i x) + s • pad I f (update m i y) := by
  simp only [pad, smul_eq_mul]
  by_cases hi : i ∈ I
  · have ep (z : A × R) : (∏ a ∈ Iᶜ, (update m i z a).2) = ∏ a ∈ Iᶜ, (m a).2 :=
      Finset.prod_congr rfl fun a ha => congrArg Prod.snd
        (update_of_ne (ne_of_mem_of_not_mem hi (Finset.mem_compl.mp ha)).symm ..)
    rw [ep, ep, ep, h.lin hi (s := r) (t := s)
      (a := fun j => (update m i x j).1) (b := fun j => (update m i y j).1)
      (by simp) (by intro j _ n; simp [n])]
    simp only [smul_eq_mul]
    rw [mul_add, mul_left_comm _ r, mul_left_comm _ s]
  · have hi' : i ∈ Iᶜ := Finset.mem_compl.mpr hi
    have ep (z : A × R) : (∏ a ∈ Iᶜ, (update m i z a).2) =
        z.2 * (∏ a ∈ Iᶜ.erase i, (m a).2) := by
      rw [← Finset.mul_prod_erase _ _ hi', update_self]
      exact congrArg (z.2 * ·) (Finset.prod_congr rfl fun a ha =>
        congrArg Prod.snd (update_of_ne (Finset.mem_erase.mp ha).1 ..))
    have ef (z : A × R) : f (fun j => (update m i z j).1) = f (fun j => (m j).1) :=
      h.congr fun j hj => congrArg Prod.fst (update_of_ne (ne_of_mem_of_not_mem hj hi) ..)
    rw [ep, ep, ep, ef, ef, ef]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_mul, mul_assoc]

private def padMap (h : Multi R I f) : MultilinearMap R (fun _ : σ => A × R) R where
  toFun := pad I f
  map_update_add' := by
    intro d m i x y
    cases Subsingleton.elim dec d
    simpa using pad_lin h m i x y 1 1
  map_update_smul' := by
    intro d m i c x
    cases Subsingleton.elim dec d
    simpa using pad_lin h m i x x c 0

private theorem pad_eval (h : Multi R I f) (x : σ → A) :
    padMap h (fun i => (x i, 1)) = f x := by
  change pad _ _ _ = _
  simp [pad]

/-- Expand two-letter linear combinations independently at every slot.
Coefficients outside the label should sum to one. -/
theorem expand (h : Multi R I f) (x : σ → Fin 2 → A) (c : σ → Fin 2 → R)
    (hc : ∀ i, i ∉ I → ∑ j, c i j = 1) :
    f (fun i => ∑ j, c i j • x i j) =
      ∑ k : Word σ, (∏ i, c i (k i)) * f (fun i => x i (k i)) := by
  let v (i) (j) := c i j • (x i j, (1 : R))
  calc
    _ = padMap h (fun i => ∑ j, v i j) := by
      change _ = pad _ _ _
      simp only [pad, v, Fin.sum_univ_two, Prod.snd_add, Prod.fst_add, Prod.smul_snd,
        Prod.smul_fst, smul_eq_mul, mul_one]
      rw [Finset.prod_eq_one, one_mul]
      intro i hi
      simpa only [Fin.sum_univ_two] using hc i (Finset.mem_compl.mp hi)
    _ = _ := by
      rw [MultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [v, MultilinearMap.map_smul_univ, pad_eval, smul_eq_mul]

private theorem rescale (h : Multi R I f) (c : σ → R) (x : σ → A) :
    f (fun i => c i • x i) = (∏ i ∈ I, c i) * f x := by
  have h' := (padMap h).map_piecewise_smul c (fun i => (x i, 1)) I
  rw [pad_eval, smul_eq_mul] at h'
  rw [← h']
  change _ = pad _ _ _
  rw [pad, Finset.prod_eq_one, one_mul]
  · exact h.congr fun i hi => by simp [hi]
  · intro i hi
    simp [Finset.mem_compl.mp hi]

end Word

section Gram
open Matrix
variable [Fintype σ] [DecidableEq σ] {I : Finset σ} {Q : M2 R}

private theorem ortho_spin (hq : Qᵀ * Q = 1) (I : Finset σ) :
    (spinMat I Q)ᵀ * spinMat I Q = 1 := by
  let q i := if i ∈ I then Q else 1
  have qe (i) : (q i)ᵀ * q i = 1 := by unfold q; split <;> simp [hq]
  ext k l
  rw [mul_apply, one_apply]
  simp only [transpose_apply, spinMat, of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j => q i j (k i) * q i j (l i))]
  change ∏ i, ((q i)ᵀ * q i) (k i) (l i) = _
  simp only [qe, one_apply]
  split
  · next h => simp [h]
  · next h =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem recover [CharZero R] (hq : Qᵀ * Q = 1) {Γ E : M2 R} {t : σ → V2 R}
    {f : (σ → M R) → R} (h : Multi R I f)
    {A : Word σ → R} {s : R} (test : ∀ k, f (combo Γ E t (cols Q k)) = s * A k) :
    (fun k => f (basis Γ E t k)) = s • (spinMat I Q *ᵥ A) := by
  have hv : (spinMat I Q)ᵀ *ᵥ (fun k => f (basis Γ E t k)) = s • A := by
    funext k
    let c i j := (if i ∈ I then Q else 1) j (k i)
    have hc : ∀ i, i ∉ I → ∑ j, c i j = 1 := by
      intro i hi; simp [c, hi, one_apply]
    exact (expand h (fun i => pol Γ E (t i)) c hc).symm.trans <|
      (h.congr (fun i hi => by simp [combo, cols, SW.writeTT, c, hi])).trans (test k)
  rw [← mulVec_smul, ← hv, mulVec_mulVec, mul_eq_one_comm.mp (ortho_spin hq I), one_mulVec]

private theorem gram_scale (hq : Qᵀ * Q = 1) {A B : Word σ → R} {s : R}
    (h : B = s • (spinMat I Q *ᵥ A)) : gram B = s ^ 2 * gram A := by
  have e (f : Word σ → R) : gram f = f ⬝ᵥ f := by simp [gram, pow_two, dotProduct]
  rw [e, e, h, pow_two, mul_assoc, smul_dotProduct, dotProduct_smul,
    dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ortho_spin hq, one_mulVec]
  rfl

end Gram

open Matrix
open SW.Rosen hiding mom

/-! ## Rosen linear algebra -/

abbrev η (K : Type) [Field K] : M K := metric 1

omit [Field R] in
theorem split_vec (p : V R) : ∃ a x c, p = vec a x c :=
  ⟨p 0, ![p 1, p 2], p 3, by funext i; fin_cases i <;> rfl⟩

theorem vec_dot (a b : R) (x y : V2 R) (c d : R) :
    vec a x c ⬝ᵥ vec b y d = a * b + x ⬝ᵥ y + c * d := by
  simp [dotProduct, Fin.sum_univ_four, vec, add_assoc]

theorem metric_vec (G : M2 R) (a : R) (x : V2 R) (c : R) :
    metric G *ᵥ vec a x c = vec (-c) (G *ᵥ x) (-a) := by
  funext i
  change ![vec 0 0 (-1), vec 0 (G 0) 0, vec 0 (G 1) 0, vec (-1) 0 0] i ⬝ᵥ _ = _
  fin_cases i <;> simp [vec_dot] <;> simp [vec, mulVec]

theorem product {Γ G : M2 R} (h : Γ * G = 1) : metric Γ * metric G = 1 := by
  rw [ext_iff_mulVec]
  intro p
  obtain ⟨_, _, _, rfl⟩ := split_vec p
  rw [← mulVec_mulVec, metric_vec, metric_vec, mulVec_mulVec, h]
  simp

theorem eta_sq : η R * η R = 1 := product (one_mul _)

theorem eta_inv : (η R)⁻¹ = η R := inv_eq_left_inv eta_sq

theorem flat_vec (a : R) (x : V2 R) (c : R) :
    η R *ᵥ vec a x c = vec (-c) x (-a) := by rw [metric_vec, one_mulVec]

theorem flat (R : Type) [Field R] : EE.IsMetric (η R) :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, isUnit_det_of_left_inverse eta_sq⟩

private theorem adj {ι : Type} [Fintype ι] (x : ι → R) (A : Matrix ι ι R) (y : ι → R) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by rw [mulVec_transpose, dotProduct_mulVec]

private theorem sym_eq (p q : V R) :
    EE.sym p q = vecMulVec p q + vecMulVec q p := rfl

private theorem pols_pull (J : M R) (c : Fin 2 → V R) (j : Fin 2) :
    Jᵀ * SW.pols c j * J = SW.pols (fun i => Jᵀ *ᵥ c i) j := by
  unfold SW.pols
  split <;> simp [mul_sub, sub_mul, sym_eq, mul_add, add_mul,
    mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose]

theorem pol_symm (Γ E : M2 R) (x : V2 R) (j : Fin 2) :
    (pol Γ E x j).IsSymm := by
  unfold pol SW.pols Matrix.IsSymm
  split
  · rw [transpose_sub, transpose_vecMulVec, transpose_vecMulVec]
  · rw [sym_eq, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]

/-! ## Affine calculation -/

namespace Rotate

variable {Γ G E : M2 R} {d : V2 R} (h : Affine Γ G E d) (b : V2 R)
include h

local notation "s" => stretch G d
local notation "O" => rot E d
local notation "L" => boost Γ E d
local notation "Q" => turn G E d

private theorem sym : Gᵀ = G := by rw [← h.frame, transpose_mul, transpose_transpose]

private theorem left : Eᵀ * L = O := by
  have hr : Γ * E * Eᵀ = 1 := by rw [mul_assoc, h.frame, h.inverse]
  rw [boost, ← mul_assoc, mul_eq_one_comm.mp hr, one_mul]

private theorem stretch_eq : Oᵀ * O = s • (1 : M2 R) := by
  have sd : s = (Eᵀ *ᵥ d) ⬝ᵥ (Eᵀ *ᵥ d) := by
    rw [stretch, ← h.frame, ← mulVec_mulVec, adj]
  rw [sd, rot]
  generalize Eᵀ *ᵥ d = v
  let A := !![v 0, -v 1; v 1, v 0]
  change Aᵀ * A = _
  have e : Aᵀ = A.adjugate := by
    rw [adjugate_fin_two_of, neg_neg]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [e, adjugate_mul, det_fin_two_of]
  simp

private theorem similar : Lᵀ * G * L = s • (1 : M2 R) := by
  rw [← stretch_eq h, ← left h, transpose_mul, transpose_transpose,
    ← h.frame, mul_assoc Lᵀ, mul_assoc Lᵀ, mul_assoc E]

private theorem axis (u : R) : L *ᵥ ![u, 0] = u • d := by
  have e : O *ᵥ ![u, 0] = u • (Eᵀ *ᵥ d) := by
    rw [rot]
    generalize Eᵀ *ᵥ d = v
    ext i
    fin_cases i <;> simp [mulVec, mul_comm]
  rw [boost, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, mul_assoc, h.frame, h.inverse,
    one_mulVec]

private theorem ortho : Qᵀ * Q = 1 := by
  rw [turn, transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm,
    ← mul_assoc, mul_assoc Oᵀ Oᵀ O, stretch_eq h,
    mul_smul_comm, mul_one, smul_mul_assoc, stretch_eq h,
    inv_smul_smul₀ h.ne, inv_smul_smul₀ h.ne]

private theorem left_inverse : (s⁻¹ • (Lᵀ * G)) * L = 1 := by
  rw [smul_mul_assoc, similar h, inv_smul_smul₀ h.ne]

private theorem sim_dot (x y : V2 R) :
    (L *ᵥ x) ⬝ᵥ (G *ᵥ (L *ᵥ y)) = s * (x ⬝ᵥ y) := by
  have e : Lᵀ *ᵥ (G *ᵥ (L *ᵥ y)) = s • y := by
    rw [mulVec_mulVec, mulVec_mulVec, similar h, smul_mulVec, one_mulVec]
  rw [← transpose_transpose L, ← adj, transpose_transpose, e, dotProduct_smul]
  rfl

variable [CharZero R]
local notation "J" => jac Γ G E d b

omit h in
private theorem pull (a : R) (x : V2 R) (c : R) :
    Jᵀ *ᵥ vec a x c = vec a (a • b + L *ᵥ x)
      (SW.Rosen.omega G b * a + (L *ᵥ x) ⬝ᵥ (G *ᵥ b) + s * c) := by
  have e : (L *ᵥ x) ⬝ᵥ (G *ᵥ b) = (Lᵀ *ᵥ (G *ᵥ b)) ⬝ᵥ x :=
    (dotProduct_comm ..).trans (adj ..)
  rw [e, jac]
  generalize Lᵀ *ᵥ (G *ᵥ b) = y
  generalize SW.Rosen.omega G b = z
  generalize s = r
  generalize L = A
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, vec] <;> ring

omit [CharZero R] in
private theorem cross (y : V2 R) : b ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ (G *ᵥ b) := by
  rw [adj, sym h, dotProduct_comm]

private theorem covariant (p q : V R) :
    (Jᵀ *ᵥ p) ⬝ᵥ (metric G *ᵥ (Jᵀ *ᵥ q)) = s * (p ⬝ᵥ (η R *ᵥ q)) := by
  obtain ⟨a, x, c, rfl⟩ := split_vec p
  obtain ⟨a', y, c', rfl⟩ := split_vec q
  rw [pull, pull, metric_vec, vec_dot, flat_vec, vec_dot,
    mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct,
    dotProduct_add, dotProduct_smul, dotProduct_add, dotProduct_smul, sim_dot h,
    cross h b (L *ᵥ y), SW.Rosen.omega, EE.half, map_inv₀, map_ofNat]
  simp only [smul_eq_mul]
  ring

private theorem jac_metric : Jᵀ * η R * J = s • metric Γ ∧ det J ≠ 0 := by
  have form : J * metric G * Jᵀ = s • η R := by
    rw [ext_iff_mulVec]
    intro y
    funext i
    have t (x) : x ⬝ᵥ ((J * metric G * Jᵀ) *ᵥ y) = x ⬝ᵥ ((s • η R) *ᵥ y) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, adj, covariant h, smul_mulVec, dotProduct_smul]
      rfl
    simpa only [single_dotProduct, one_mul] using t (Pi.single i 1)
  have left : (metric G * (s⁻¹ • (Jᵀ * η R))) * J = 1 := by
    rw [mul_eq_one_comm, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, form,
      smul_mul_assoc, eta_sq, inv_smul_smul₀ h.ne]
  refine ⟨?_, det_ne_zero_of_left_inverse left⟩
  have e := congrArg (fun x => s • (metric Γ * x)) left
  rwa [← mul_assoc, ← mul_assoc, product h.inverse, one_mul, smul_mul_assoc,
    smul_inv_smul₀ h.ne, mul_one] at e

private theorem momentum (x : V2 R) (w : R) :
    SW.Rosen.mom G (b + L *ᵥ x) w = Jᵀ *ᵥ SW.Rosen.mom 1 x w := by
  rw [SW.Rosen.mom, SW.Rosen.mom, mulVec_smul, pull, one_smul, mul_one]
  congr 2
  unfold SW.Rosen.omega
  rw [one_mulVec, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    sim_dot h, cross h b (L *ᵥ x), EE.half, map_inv₀, map_ofNat]
  ring

omit h in
private theorem rayVec (c : R) : J *ᵥ gauge c = gauge c := by
  have e : gauge c = c • Pi.single (0 : Fin 4) 1 := by
    funext i
    fin_cases i <;> simp [gauge, vec]
  rw [e, mulVec_smul, mulVec_single_one]
  congr 1
  funext i
  fin_cases i <;> simp [col_apply, jac]

omit [CharZero R] h in
private theorem co_mix (x z : V2 R) :
    z 0 • co Γ E x 0 + z 1 • co Γ E x 1 =
      vec 0 (Γ *ᵥ E *ᵥ z) ((E *ᵥ z) ⬝ᵥ x) := by
  have t : E *ᵥ z = z 0 • Eᵀ 0 + z 1 • Eᵀ 1 := by
    funext i; simp [mulVec, mul_comm]
  rw [co, co, t, mulVec_add, mulVec_smul, mulVec_smul, add_dotProduct, smul_dotProduct,
    smul_dotProduct]
  funext i
  fin_cases i
  · simp [vec]
  all_goals rfl

private theorem co_pull (x : V2 R) (i : Fin 2) :
    Jᵀ *ᵥ co 1 1 x i =
      O 0 i • co Γ E (b + L *ᵥ x) 0 + O 1 i • co Γ E (b + L *ᵥ x) 1 := by
  let y := (1 : M2 R)ᵀ i
  have z : Oᵀ i = O *ᵥ y := by
    change _ = O *ᵥ (1 : M2 R).col i
    rw [← mulVec_single_one, one_mulVec, mulVec_single_one]
    rfl
  have v : E *ᵥ (Oᵀ i) = G *ᵥ (L *ᵥ y) := by
    rw [z, mulVec_mulVec, mulVec_mulVec, boost, ← mul_assoc G, ← mul_assoc G,
      mul_eq_one_comm.mp h.inverse, one_mul]
  rw [show O 0 i = Oᵀ i 0 from rfl, show O 1 i = Oᵀ i 1 from rfl, co_mix, v,
    mulVec_mulVec, h.inverse, one_mulVec,
    co, one_mulVec, pull, zero_smul, zero_add, mul_zero, zero_add]
  rw [← sym h, ← adj, sym h, mulVec_add G, dotProduct_add, sim_dot h]

omit [CharZero R] h in
/-- Pulling the covectors with a rotation multiplies the polynomial polarization
basis through the *square* of that rotation matrix. -/
private theorem double (c : Fin 2 → V R) (a b r : R) (j : Fin 2) :
    let A : M2 R := !![a, -b; b, a]
    SW.writeTT (SW.pols c) ((r • (A * A))ᵀ j) =
      r • SW.pols (fun i => A 0 i • c 0 + A 1 i • c 1) j := by
  ext u v
  fin_cases j <;>
    simp [SW.writeTT, SW.pols, EE.sym, vecMulVec_apply] <;> ring

private theorem polarization (x : V2 R) (i : Fin 2) :
    SW.writeTT (pol Γ E (b + L *ᵥ x)) (Qᵀ i) =
      s⁻¹ • (Jᵀ * pol 1 1 x i * J) := by
  rw [pol, pol, pols_pull]
  simp_rw [co_pull h]
  rw [turn]
  unfold rot
  exact double ..

/-! ## Applying tree covariance -/

variable [Tree.Theory]

private theorem packet [Fintype σ] (I : Finset σ)
    (t t') (ht : ∀ i ∈ I, t' i = b + L *ᵥ t i) (w) :
    RowFacts Γ G E I t t' w s Q J := by
  have fr : Tree.Frame s⁻¹ 1 J I (metric 1) (metric Γ)
      (momenta 1 t w) (momenta G t' w) := by
    refine ⟨inv_ne_zero h.ne, one_ne_zero, (jac_metric h b).2, flat R, ?_, ?_⟩
    · rw [(jac_metric h b).1, inv_smul_smul₀ h.ne]
    · intro i hi; rw [one_smul, momenta, ht i hi, momentum h]; rfl
  have ff (k) : Tree.FrameFacts s⁻¹ 1 J I (metric 1) (metric Γ)
      (momenta 1 t w) (momenta G t' w) (basis 1 1 t k) (combo Γ E t' (cols Q k)) := by
    refine fr.frameFacts (fun i _ => pol_symm ..) ?_
    intro i hi
    rw [combo, ht i hi]
    exact polarization h ..
  have test (k) :
      amp (metric Γ) (momenta G t' w) (combo Γ E t' (cols Q k)) I =
        s * row 1 1 1 t w I k := by
    rw [(ff k).amp, one_pow, one_div, inv_inv]
    rfl
  have test' (hn : 2 ≤ I.card) (k) :
      optic (metric Γ) (momenta G t' w) (combo Γ E t' (cols Q k)) (gauge 1) I =
        s⁻¹ * opticRow 1 1 1 t w I k :=
    (ff k).optic (rayVec ..) hn
  have row_recover [DecidableEq σ] :
      row Γ G E t' w I = s • (spinMat I Q *ᵥ row 1 1 1 t w I) :=
    recover (ortho h) (treeFacts ..).multi_amp test
  have optic_recover [DecidableEq σ] (hn : 2 ≤ I.card) :
      opticRow Γ G E t' w I = s⁻¹ • (spinMat I Q *ᵥ opticRow 1 1 1 t w I) :=
    recover (ortho h) ((treeFacts ..).multi_optic _ hn) (test' hn)
  refine ⟨fr, ?_, test, test', row_recover, optic_recover,
    gram_scale (ortho h) row_recover, fun hn => gram_scale (ortho h) (optic_recover hn)⟩
  have e : Tree.mom (momenta G t' w) I = Jᵀ *ᵥ Tree.mom (momenta 1 t w) I := by
    rw [Tree.mom, Tree.mom, mulVec_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [fr.covector i hi, one_smul]
  rw [Tree.sq, dot, Tree.sq, dot, e, Matrix.inv_eq_right_inv (product h.inverse),
    covariant h, eta_inv]

private theorem facts : Gen.FrameFacts Γ G E d b s L Q J where
  orthogonal := ortho h
  spin_orthogonal := ortho_spin (ortho h)
  axis := axis h
  similar := similar h
  det_ne := det_ne_zero_of_left_inverse (left_inverse h)
  boost_inverse := Matrix.inv_eq_left_inv (left_inverse h)
  metric := (jac_metric h b).1
  jac_det_ne := (jac_metric h b).2
  gauge := rayVec b
  momentum := momentum h b
  polarization := polarization h b
  rows := packet h b
  planar I u t' ht := packet h b I (line u) t' (by
    intro i hi; rw [line, axis h, ht i hi])

end Rotate

theorem frame [Tree.Theory] : Gen.Frame := ⟨fun h b => Rotate.facts h b⟩
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Gen.Oven.frame

/-! ## Reflection in the plane -/

section Reflection

private def refmat (K : Type) [Field K] : M K := diagonal ![1, 1, -1, 1]

private def parity (K : Type) [Field K] (i : Fin 2) : K := if i = 1 then -1 else 1

theorem flat_co (x : V2 R) (i : Fin 2) : co 1 1 x i = vec 0 (Pi.single i 1) (x i) := by
  have e : (1 : M2 R)ᵀ i = Pi.single i 1 := by
    change (1 : M2 R).col i = _
    rw [← mulVec_single_one, one_mulVec]
  rw [co, e, one_mulVec, single_dotProduct, one_mul]

private theorem ref_t : (refmat R)ᵀ = refmat R := diagonal_transpose _

private theorem ref_vec (a : R) (x : V2 R) (c : R) :
    refmat R *ᵥ vec a x c = vec a ![x 0, -x 1] c := by
  funext i; rw [refmat, mulVec_diagonal]
  fin_cases i <;> simp [vec]

private theorem reflect_pol (x : R) (j : Fin 2) :
    (refmat R)ᵀ * pol 1 1 ![x, 0] j * refmat R = parity R j • pol 1 1 ![x, 0] j := by
  let c := co 1 1 ![x, 0]
  have c0 : (refmat R)ᵀ *ᵥ c 0 = c 0 := by
    unfold c; rw [ref_t, flat_co, ref_vec]
    congr 1; funext i; fin_cases i <;> simp
  have c1 : (refmat R)ᵀ *ᵥ c 1 = -c 1 := by
    unfold c; rw [ref_t, flat_co, ref_vec]
    funext i; fin_cases i <;> simp [vec]
  rw [pol, pols_pull]
  change SW.pols (fun i => (refmat R)ᵀ *ᵥ c i) j = parity R j • SW.pols c j
  fin_cases j <;> simp [SW.pols, c0, c1, sym_eq, parity]

variable [CharZero R]

private theorem reflect_plane (u w : σ → R) (L : Finset σ) :
    Tree.Frame 1 1 (refmat R) L (η R) (η R)
      (momenta 1 (line u) w) (momenta 1 (line u) w) where
  ne_factor := one_ne_zero
  ne_freq := one_ne_zero
  metric := flat R
  det_ne := by simp [refmat, Fin.prod_univ_four]
  pull := by
    rw [ref_t, one_smul, ext_iff_mulVec]
    intro k
    obtain ⟨_, x, _, rfl⟩ := split_vec k
    rw [← mulVec_mulVec, ← mulVec_mulVec, ref_vec, flat_vec, flat_vec, ref_vec]
    congr 1; funext i; fin_cases i <;> simp
  covector i _ := by
    rw [ref_t, one_smul, momenta, SW.Rosen.mom, mulVec_smul, ref_vec]
    simp [line]

variable [Finite σ] [Tree.Theory]

/-- Reflection through the plane changes sign at every cross input. -/
theorem reflection (u w : σ → R) (L : Finset σ) (k : Word σ)
    (h : Odd (L.filter (k · = 1)).card) :
    row 1 1 1 (line u) w L k = 0 := by
  classical
  let := Fintype.ofFinite σ
  let c i := parity R (k i)
  have sign : ∏ i ∈ L, c i = -1 := by
    unfold c parity
    rw [← Finset.prod_filter, Finset.prod_const]
    exact h.neg_one_pow
  let H := basis 1 1 (line u) k
  have sym (i) (_ : i ∈ L) : (H i).IsSymm := pol_symm ..
  have cov (i) (_ : i ∈ L) :
      c i • H i = (1 : R) • ((refmat R)ᵀ * H i * refmat R) := by
    rw [one_smul]; exact (reflect_pol ..).symm
  have e := ((reflect_plane u w L).frameFacts sym cov).amp
  have es := rescale (treeFacts (η R) (momenta 1 (line u) w) L).multi_amp c H
  rw [es, sign, neg_one_mul, one_pow, div_one, one_mul] at e
  exact neg_eq_self.mp e

theorem diagonal_zero [DecidableEq σ] (u w : σ → R) {L : Finset σ}
    (hn : Even L.card) {i} (hi : i ∈ L) {a b} (hne : a ≠ b) :
    row 1 1 1 (line u) w L (Function.update (fun _ => a) i b) = 0 := by
  apply reflection
  let k := Function.update (fun _ => a) i b
  change Odd (L.filter (k · = 1)).card
  by_cases h : a = 1
  · have e : L.filter (k · = 1) = L.erase i := by
      have hb : b ≠ 1 := h ▸ hne.symm
      ext j
      by_cases e : j = i <;> simp [k, e, hb, h]
    rw [e, Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Nat.even_iff] at hn
    rw [Nat.odd_iff]
    omega
  · have e : L.filter (k · = 1) = {i} := by
      have hb : b = 1 := by omega
      ext j
      by_cases e : j = i <;> simp [k, e, hi, h, hb]
    simp [e]

end Reflection

/-! ## Kinematics helpers for the generator

Below, specialize to flat coordinates. -/

variable [CharZero R]

/-- Beam of velocity $x$, weight $b$. -/
abbrev beam (x : V2 R) (b : R) : V R := SW.Rosen.mom 1 x b

abbrev plane (x b : R) : V R := beam ![x, 0] b
abbrev p (t : σ → V2 R) (w : σ → R) := momenta 1 t w
abbrev P (u w : σ → R) := p (line u) w

theorem beam_vec (x : V2 R) (b : R) : beam x b = b • vec 1 x ((x ⬝ᵥ x) / 2) := by
  unfold beam SW.Rosen.mom
  rw [SW.Rosen.omega, one_mulVec, EE.half, map_inv₀, map_ofNat, div_eq_inv_mul]

theorem beam_coords (x : V2 R) (b : R) :
    beam x b = ![b, b * x 0, b * x 1, b * ((x 0 ^ 2 + x 1 ^ 2) / 2)] := by
  rw [beam_vec]
  funext i; fin_cases i <;> simp [vec, pow_two]

theorem beam_axis (x : V2 R) (b : R) : beam x b 0 = b := by rw [beam_coords]; rfl

theorem plane_coords (x b : R) : plane x b = ![b, b * x, 0, b * (x ^ 2 / 2)] := by
  rw [plane, beam_coords]; simp

theorem p_apply (t : σ → V2 R) (w : σ → R) (i : σ) : p t w i = beam (t i) (w i) := rfl
theorem P_apply (u w : σ → R) (i : σ) : P u w i = plane (u i) (w i) := rfl

theorem beam_one (x : V2 R) (b : R) : b • beam x 1 = beam x b := by
  rw [beam_vec, one_smul, beam_vec]

theorem plane_neg (x b : R) : plane x (-b) = -plane x b := by
  rw [plane, plane, beam_vec, beam_vec, neg_smul]

omit [CharZero R] in
theorem flat_dot (k l : V R) :
    dot (η R) k l = -(k 0 * l 3) + k 1 * l 1 + k 2 * l 2 - k 3 * l 0 := by
  obtain ⟨_, _, _, rfl⟩ := split_vec k
  obtain ⟨_, _, _, rfl⟩ := split_vec l
  rw [dot, eta_inv, flat_vec, vec_dot]
  simp [vec, sub_eq_add_neg, add_assoc]

omit [CharZero R] in
theorem flat_sq (k : V R) : sq (η R) k = k 1 ^ 2 + k 2 ^ 2 - 2 * k 0 * k 3 := by
  rw [Tree.sq, flat_dot]; ring

omit [CharZero R] in
theorem sq_add (k l : V R) :
    sq (η R) (k + l) = sq (η R) k + sq (η R) l + 2 * dot (η R) k l := by
  rw [Tree.sq, dot, add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add]
  change Tree.sq (η R) k + dot (η R) k l + (dot (η R) l k + Tree.sq (η R) l) = _
  have e : dot (η R) l k = dot (η R) k l := by rw [flat_dot, flat_dot]; ring
  rw [e]; ring

omit [CharZero R] in
theorem sq_neg (g : M R) (k : V R) : sq g (-k) = sq g k := by
  simp [Tree.sq, dot, mulVec_neg]

theorem beam_dot (x y : V2 R) (a b : R) :
    dot (η R) (beam x a) (beam y b) =
      -a * b * (((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / 2) := by
  rw [flat_dot, beam_coords, beam_coords]
  simp
  ring

theorem beam_null (x : V2 R) (b : R) : sq (η R) (beam x b) = 0 := by
  rw [Tree.sq, beam_dot]; simp

theorem plane_dot (x y a b : R) :
    dot (η R) (plane x a) (plane y b) = -a * b * ((x - y) ^ 2 / 2) := by
  rw [plane, plane, beam_dot]; simp

theorem plane_pair (x y a b : R) :
    sq (η R) (plane x a + plane y b) = -a * b * (x - y) ^ 2 := by
  rw [sq_add, plane_dot, beam_null, beam_null]; ring

omit [CharZero R] in
theorem mom_insert [DecidableEq σ] {L : Finset σ} {i} (hi : i ∉ L) (q : σ → V R) :
    mom q (insert i L) = q i + mom q L := Finset.sum_insert hi

omit [CharZero R] in
theorem mom_pair [DecidableEq σ] {i j} (h : i ≠ j) (q : σ → V R) :
    mom q {i, j} = q i + q j := Finset.sum_pair h

omit [CharZero R] in
theorem mom_compl [DecidableEq σ] {L I : Finset σ}
    {q : σ → V R} (hc : mom q L = 0) (h : I ⊆ L) : mom q (L \ I) = -mom q I := by
  rw [eq_neg_iff_add_eq_zero]
  exact (Finset.sum_sdiff h).trans hc

omit [CharZero R] in
theorem sq_compl [DecidableEq σ] {L I : Finset σ}
    {q : σ → V R} (hc : mom q L = 0) (h : I ⊆ L) (g : M R) :
    sq g (mom q (L \ I)) = sq g (mom q I) := by rw [mom_compl hc h, sq_neg]

theorem mom_plane (u w : σ → R) (L : Finset σ) :
    mom (P u w) L =
      ![∑ i ∈ L, w i, ∑ i ∈ L, w i * u i, 0, (∑ i ∈ L, w i * u i ^ 2) / 2] := by
  funext a
  fin_cases a <;> simp [mom, P_apply, plane_coords, div_eq_mul_inv,
    Finset.sum_mul, mul_assoc]

section
variable {L : Finset σ} {t : σ → V2 ℝ} {w : σ → ℝ}
    (hr : Regular L t w) (hn : 4 ≤ L.card)
include hr hn

theorem pair_gap {i j} (hi : i ∈ L) (hj : j ∈ L) (e : i ≠ j) :
    dot (η ℝ) (p t w i) (p t w j) ≠ 0 := by
  classical
  intro h
  have h2 := Finset.card_pair e
  have hi' : ({i, j} : Finset σ) ⊆ L := by simp [Finset.insert_subset_iff, hi, hj]
  apply hr.hard _ hi' ⟨hi', by omega⟩ (by omega)
  change sq _ (mom (p t w) _) = _
  rw [mom_pair e, sq_add, h, p_apply, p_apply, beam_null, beam_null]
  simp

theorem weight_ne (i) (hi : i ∈ L) : w i ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := Finset.card_pos.mp
    (show 0 < (L.erase i).card by rw [Finset.card_erase_of_mem hi]; omega)
  obtain ⟨e, hj⟩ := Finset.mem_erase.mp hj
  intro h
  apply pair_gap hr hn hi hj e.symm
  rw [p_apply, p_apply, beam_dot, h]; simp

theorem distinct : Set.InjOn t ↑L := by
  intro i hi j hj h
  by_contra e
  apply pair_gap hr hn hi hj e
  rw [p_apply, p_apply, beam_dot, h]; simp

end

theorem plane_distinct {L : Finset σ} {u w : σ → ℝ}
    (hr : Regular L (line u) w) (hn : 4 ≤ L.card) :
    Set.InjOn u ↑L := by
  intro i hi j hj he
  exact distinct hr hn hi hj (by rw [line, line, he])

/-! ## Cut algebra

Use the symbol results for the input polarizations and intermediate state. -/

omit [CharZero R] in
theorem pair_comm (f g : M R) : EE.pair f g = EE.pair g f := by
  simp [EE.pair, mul_comm]

section
variable [SW.Theory]

theorem screen (x : V2 R) {b : R} (hb : b ≠ 0) :
    SW.Setup (η R) (η R) (beam x b) (gauge b⁻¹) :=
  SW.Theory.setup_rosen transpose_one (one_mul _) (inv_mul_cancel₀ hb) x

theorem frame_pol (x : V2 R) {b : R} (hb : b ≠ 0) :
    SW.Frame (η R) (beam x b) (gauge b⁻¹) (pol 1 1 x) :=
  SW.Theory.frame_pols (screen x hb) (SW.Theory.sq_rosen ..)
    (SW.Theory.coframe_rosen transpose_one (one_mul _) (by simp) (inv_mul_cancel₀ hb) x)

omit [SW.Theory] in
theorem polar_tt {x : V2 R} {b : R} {f : M R}
    (hf : SW.TT (η R) (beam x b) (gauge b⁻¹) f) : Polar (η R) (beam x b) f :=
  ⟨beam_null .., hf.1.1, by rw [eta_inv]; exact hf.2.1, by rw [eta_inv]; exact hf.2.2⟩

theorem symbol_tt {x : V2 R} {b : R} (hb : b ≠ 0) {f : M R}
    (hf : SW.TT (η R) (beam x b) (gauge b⁻¹) f) :
    EE.symbol (η R) (η R)⁻¹ (beam x b) f = 0 := by
  rw [eta_inv]
  exact (SW.Theory.symbol_eq_zero (screen x hb) (SW.Theory.sq_rosen ..) hf.1).mpr hf

theorem inputs {L : Finset σ} (t : σ → V2 R) {w : σ → R} (hw : ∀ i ∈ L, w i ≠ 0)
    (k : Word σ) :
    Inputs (η R) (p t w) (basis 1 1 t k) L :=
  ⟨flat R, fun _ _ => pol_symm .., fun i hi =>
    symbol_tt (hw i hi) ((frame_pol (t i) (hw i hi)).tt _)⟩

theorem polar_pol (x : V2 R) {b : R} (hb : b ≠ 0) (j) :
    Polar (η R) (beam x b) (pol 1 1 x j) :=
  polar_tt ((frame_pol x hb).tt j)

theorem shell {L : Finset σ} {t : σ → V2 ℝ} {w : σ → ℝ}
    (hr : Regular L t w) (hn : 4 ≤ L.card) (k : Word σ) :
    Shell (η ℝ) (p t w) (basis 1 1 t k) L :=
  ⟨inputs t (weight_ne hr hn) k, hr.conserve, hr.hard⟩

theorem pol_pair (x : V2 R) (j) :
    EE.pair (EE.raise (η R)⁻¹ (pol 1 1 x j)) (pol 1 1 x j) = 2 := by
  have h := (frame_pol x one_ne_zero).read j j
  rw [ite_eq_left rfl, SW.readTT, EE.half, map_inv₀, map_ofNat] at h
  rw [eta_inv]
  symm
  exact (inv_mul_eq_one₀ (by norm_num)).mp h

/-- At a nonzero null cut, only the screen TT pairings are needed. -/
theorem residue {x : V2 R} {b : R} (hb : b ≠ 0)
    {f g : M R} (hf : SW.Slice (beam x b) f) (hg : SW.Slice (beam x b) g) :
    EE.pair (revLower (η R) f) g = ∑ j,
      (2 : R)⁻¹ * EE.pair f (pol 1 1 x j) * EE.pair g (pol 1 1 x j) := by
  have e : revLower (η R) f = EE.raise (η R) (EE.rev (η R) (η R) f) := by
    rw [revLower, EE.raise, EE.rev, mul_sub, sub_mul, mul_smul_comm, eta_sq,
      smul_mul_assoc, one_mul]
  rw [e, SW.Theory.residue (screen x hb) (SW.Theory.sq_rosen ..) (frame_pol x hb) hf hg]
  simp [EE.half]

end

omit [CharZero R] in
/-- Contraction with a rank-one matrix. -/
theorem rank_one (g : M R) (x y : V R) :
    EE.pair g (vecMulVec x y) = x ⬝ᵥ (g *ᵥ y) := by
  simp [EE.pair, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum, mul_left_comm]

/-- Opposite-wave stress for like polarizations (squared norm $2$). -/
def stress (k : V R) : M R :=
  (-2 : R) • vecMulVec (η R *ᵥ k) (η R *ᵥ k)

theorem stress_residue {k : V R} (hk : sq (η R) k = 0) (l : V R) :
    EE.pair (revLower (η R) (stress k)) (stress l) = 4 * dot (η R) k l ^ 2 := by
  have trace : EE.pair (η R) (stress k) = 0 := by
    rw [Tree.sq, dot, eta_inv] at hk
    rw [stress, (SW.lin_pair _).map_smul, rank_one, mulVec_mulVec, eta_sq,
      one_mulVec, dotProduct_comm, hk, smul_zero]
  have e : revLower (η R) (stress k) = (-2 : R) • vecMulVec k k := by
    rw [revLower, trace, mul_zero, zero_smul, sub_zero, stress, mul_smul_comm,
      smul_mul_assoc, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, (flat R).isSymm.eq,
      mulVec_mulVec, eta_sq, one_mulVec]
  rw [e, stress, (SW.lin_pair _).map_smul, rank_one, smul_mulVec, dotProduct_smul,
    dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, dotProduct_comm _ k, dot, eta_inv]
  simp only [smul_eq_mul]
  ring

variable [Finite σ] [Tree.Theory]

/-- The cut tip for an opposite pair with like polarizations. -/
theorem opposite [SW.Theory] [DecidableEq σ] {t : σ → V2 R} {w : σ → R} {i j}
    (hne : i ≠ j) (ht : t j = t i) (hw : w j = -w i) (hi : w i ≠ 0) (a) :
    tip (η R) (p t w) (basis 1 1 t (fun _ => a)) 0 {i, j} = stress (p t w i) := by
  let h := basis 1 1 t (fun _ => a)
  let Y := build (η R) (p t w) h {I | I ⊂ {i, j}} 0
  have hn : ∀ i' ∈ ({i, j} : Finset σ), w i' ≠ 0 := by simp [hw, hi]
  have ok : FieldOK Y {i, j} := (inputs t hn _).inputFacts.field ..
  have e := (ok.fieldFacts (p t w)).opposite hne rfl
  simp only [Y, h, build_empty, build_singleton] at e
  have pj : p t w j = -p t w i := by rw [p_apply, p_apply, beam_vec, beam_vec, ht, hw, neg_smul]
  rw [tip, e pj (polar_pol (t i) hi a) (polar_pol (t j) (hn j (by simp)) a)]
  rw [basis, basis, ht, pol_pair, stress, eta_inv]

theorem tip_congr {L : Finset σ} {p₁ p₂ : σ → V R} {h₁ h₂ : σ → M R}
    (hp : ∀ i ∈ L, p₁ i = p₂ i) (hh : ∀ i ∈ L, h₁ i = h₂ i) (g : M R) :
    tip g p₁ h₁ 0 L = tip g p₂ h₂ 0 L := by
  have m : Map (RingHom.id R) L g g p₁ p₂ := ⟨rfl, hp⟩
  have e := m.across.acrossBuild (D := {I | I ⊂ L})
    (h := fun _ => h₁) (h' := fun _ => h₂) (v := fun _ => 0) (v' := fun _ => 0)
    (fun i hi => Matrix.ext_iff.mpr (hh i hi)) m.hard (fun _ _ _ _ _ => rfl)
  exact Matrix.ext e.current

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven
