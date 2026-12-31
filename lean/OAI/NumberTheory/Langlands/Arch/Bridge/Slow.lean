module

public import OAI.NumberTheory.Langlands.Arch.Bridge
public import OAI.NumberTheory.Langlands.HilbRep.SemiBasic
public import OAI.NumberTheory.Langlands.ParabolicLie
import OAI.NumberTheory.Langlands.HilbRep.SmoothPlot
import OAI.NumberTheory.Langlands.LieUnits
import OAI.NumberTheory.Langlands.Arch.Decay.DecayLemmas
import OAI.NumberTheory.Langlands.AddCharacter.AddCharacterLog
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.NumberTheory.Langlands.ParabolicLemmas

/-!
# Slow growth and arbitrary decay

Definitions and the final stage of the bridge to Whittaker decay.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Bridge

open MGL

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]

lemma coeff_deriv {π : HilbRep G} (T : π.Smooth →L[ℂ] ℂ) (v : π.Smooth) (X : LieAlg G) (g : G) :
    HasDerivAt (fun t : ℝ => T (π.sρ (g * LieAlg.exp (t • X)) v))
      (T (π.sρ g (π.dρ X v))) 0 := by
  simp only [map_mul]
  exact π.hasDerivAt_orbit_clm (T.comp (π.sρ g)) v X

end

/-!
## Directions in the Lie algebra for Whittaker decay

Binary choice for basis elements: an upper unipotent flow or controlled by the
simple ratios (lower triangular). Also individual root directions.
-/

section

open LieAlg

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

local notation "𝔤" => LieAlg (MGL n K)
local notation "Mat" => Matrix (Fin n) (Fin n) K

@[expose] def Lower (X : 𝔤) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin n → Kˣ, ‖Ad (diag a)⁻¹ X‖ ≤ C * ratios a ^ n

@[expose] def Upper (X : 𝔤) : Prop :=
  ∃ Y : LieAlg (unip n K), ∀ t : ℝ, (exp (t • Y)).val = exp (t • X)

variable [NormedAlgebra ℝ K]

local instance : FiniteDimensional ℝ K := .of_locallyCompactSpace ℝ

attribute [local instance 100] LieRing.ofAssociativeRing

private def mat : 𝔤 ≃ₗ[ℝ] Mat := (equivUnits Mat).toLinearEquiv

/-- Matrix-entry direction. -/
def dir (i j : Fin n) : K →L[ℝ] 𝔤 :=
  (mat.symm.toLinearMap.comp (Matrix.singleLinearMap ℝ i j)).toContinuousLinearMap

private lemma mat_dir (i j : Fin n) (x : K) :
    mat (dir i j x) = Matrix.single i j x := mat.apply_symm_apply _

lemma exp_dir {i j : Fin n} (h : i ≠ j) (x : K) :
    exp (dir i j x) = root h x := by
  apply Units.ext
  rw [exp_units, val_root]
  change NormedSpace.exp (mat (dir i j x)) = 1 + Matrix.single i j x
  rw [mat_dir, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := {0,1})]
  · simp
  · rintro (_|_|k) hk
    · simp at hk
    · simp at hk
    rw [pow_succ, pow_succ, mul_assoc, Matrix.single_mul_single_of_ne _ _ _ _ h.symm,
      mul_zero, smul_zero]

lemma dir_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : Fin n) (x : K), ‖dir i j x‖ ≤ C * ‖x‖ := by
  let b (p : Fin n × Fin n) := ‖dir (K := K) p.1 p.2‖
  obtain ⟨C,hC⟩ := (Set.finite_range b).bddAbove
  refine ⟨|C|, abs_nonneg _, fun i j x => ?_⟩
  apply (dir (K := K) i j).le_of_opNorm_le _ x
  exact le_trans (hC ⟨(i,j), rfl⟩) (le_abs_self _)

private lemma Ad_dir (a : Fin n → Kˣ) (i j : Fin n) (x : K) :
    Ad (diag a)⁻¹ (dir i j x) = dir i j ((a j / a i).val * x) := by
  apply mat.injective
  rw [mat_dir]
  have h (g : MGL n K) : mat (Ad g (dir i j x)) =
      g.val * mat (dir i j x) * (g⁻¹).val :=
    equivUnits_Ad ..
  rw [h, mat_dir, inv_inv, ← map_inv, val_diag, val_diag]
  ext p q
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single, Matrix.single]
  simp only [Matrix.of_apply]
  split
  · rename_i h'
    obtain ⟨rfl,rfl⟩ := h'
    rw [div_eq_mul_inv, Units.val_mul, Pi.inv_apply]
    ring
  · simp

private lemma lower_dir {i j : Fin n} (h : j ≤ i) (x : K) : Lower (dir i j x) := by
  obtain ⟨C,hC,bd⟩ := dir_bound (n := n) (K := K)
  refine ⟨C * ‖x‖, by positivity, fun a => ?_⟩
  have hj : ‖(a j / a i).val‖ ≤ ratios a ^ n := by
    rcases le_total ‖(a j / a i).val‖ 1 with h₁|h₁
    · exact h₁.trans (one_le_pow₀ (one_le_ratios a))
    refine le_trans ?_ (le_ratios_pow a h)
    rw [uvol_eq_modulus, coe_modulus]
    exact le_self_pow₀ h₁ (absDegree_pos K).ne'
  rw [Ad_dir]
  refine (bd ..).trans ?_
  rw [norm_mul, mul_comm _ ‖x‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (norm_nonneg _)) hC

variable [IsArch K]

private lemma upper_dir {i j : Fin n} (h : i < j) (x : K) : Upper (dir i j x) := by
  have hm (t : ℝ) : exp (t • dir i j x) ∈ unip n K := by
    rw [← map_smul, exp_dir h.ne]
    exact root_mem_unip h _
  let f : Multiplicative ℝ →ₜ* unip n K :=
    { toFun := fun t => ⟨_, hm t.toAdd⟩
      map_one' := Subtype.ext (show exp ((0:ℝ) • _) = _ by simp)
      map_mul' := fun s t => Subtype.ext (exp_add_smul s.toAdd t.toAdd _)
      continuous_toFun := Continuous.subtype_mk
        (continuous_exp.comp ((show Continuous Multiplicative.toAdd from continuous_id).smul
          continuous_const)) _ }
  obtain ⟨Y,hY⟩ := exists_exp_smul f
  exact ⟨Y,fun t => congrArg Subtype.val (hY t).symm⟩

lemma basis : ∃ (ι : Type) (b : Module.Basis ι ℝ 𝔤), ∀ i, Lower (b i) ∨ Upper (b i) := by
  let s := {X : 𝔤 | Lower X ∨ Upper X}
  have hs : ⊤ ≤ Submodule.span ℝ s := by
    intro X _
    have hx : X = ∑ i, ∑ j, dir i j (mat X i j) := by
      apply mat.injective
      simpa only [map_sum, mat_dir] using Matrix.matrix_eq_sum_single (mat X)
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.subset_span ?_
    exact (le_or_gt j i).imp (fun h => lower_dir h _) (fun h => upper_dir h _)
  exact ⟨_,.ofSpan hs, fun i => Module.Basis.ofSpan_subset hs ⟨i,rfl⟩⟩

end

/-!
## Slow growth

For our purposes, arbitrary losses by simple ratios are harmless. "Slow" estimates already
have the correct growth apart from a fixed power of the ratios. We also allow a fixed
smoothness seminorm of the input (the order is immaterial).
-/

section

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {π : HilbRep (MGL n K)} {α : Type}

/-- Estimate uniform over an auxiliary parameter. -/
@[expose] def Bound (c : ℝ) (F : α → (Fin n → Kˣ) → π.Smooth → ℂ) : Prop :=
  ∃ (d l : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x a v,
    ‖F x a v‖ ≤ C * majorant c a * ratios a ^ d * π.semi l v

/-- Slow on the diagonal. -/
@[expose] def Slow (c : ℝ) (T : π.Smooth → ℂ) : Prop :=
  Bound c (fun _ : Unit => fun a v => T (π.sρ (diag a) v))

/-- Uniformly slow on compact left translates of the diagonal. -/
@[expose] def Good (c : ℝ) (f : π →L[ℂ] ℂ) : Prop :=
  ∀ H : Set (MGL n K), IsCompact H →
    Bound c (fun h : H => fun a (v : π.Smooth) => f (π.ρ (h.val * diag a) v))

variable {c : ℝ}

lemma Bound.add {F G : α → (Fin n → Kˣ) → π.Smooth → ℂ} (hf : Bound c F) (hg : Bound c G) :
    Bound c (fun x a v => F x a v + G x a v) := by
  obtain ⟨d,l,C,hC,hf⟩ := hf
  obtain ⟨e,m,D,hD,hg⟩ := hg
  refine ⟨max d e, max l m, C+D, add_nonneg hC hD, fun x a v => ?_⟩
  have := majorant_pos c a
  have := ratios_pos a
  rw [add_mul, add_mul, add_mul]
  refine (norm_add_le ..).trans (add_le_add ((hf ..).trans ?_) ((hg ..).trans ?_))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_ratios _) (le_max_left ..)) (by positivity))
      (π.semi_mono (le_max_left ..) _) (apply_nonneg _ _) (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_ratios _) (le_max_right ..)) (by positivity))
      (π.semi_mono (le_max_right ..) _) (apply_nonneg _ _) (by positivity)

lemma Bound.sum {ι : Type} (s : Finset ι) {F : ι → α → (Fin n → Kˣ) → π.Smooth → ℂ}
    (h : ∀ i, Bound c (F i)) :
    Bound c (fun x a v => ∑ i ∈ s, F i x a v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,0,le_rfl, fun _ _ _ => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma Slow.sum {ι : Type} (s : Finset ι) {T : ι → π.Smooth → ℂ}
    (h : ∀ i, Slow c (T i)) : Slow c (fun v => ∑ i ∈ s, T i v) :=
  Bound.sum s h

lemma Slow.lower {T : π.Smooth → ℂ} (h : Slow c T)
    {X : LieAlg (MGL n K)} (hX : Lower X) : Slow c (fun v => T (π.dρ X v)) := by
  obtain ⟨d,l,C,hC,h⟩ := h
  obtain ⟨B,hB,hX⟩ := hX
  refine ⟨d+n, l+1, C*B, mul_nonneg hC hB, fun _ a v => ?_⟩
  dsimp only
  rw [π.dρ_sρ, pow_add]
  have := majorant_pos c a
  have := ratios_pos a
  calc
    _ ≤ C * majorant c a * ratios a ^ d * (B * ratios a ^ n * π.semi (l+1) v) :=
      (h () a _).trans (mul_le_mul_of_nonneg_left ((π.semi_dρ_le ..).trans
        (mul_le_mul_of_nonneg_right (hX a) (apply_nonneg _ _))) (by positivity))
    _ = _ := by ring

end

/-!
## Arbitrary decay in the simple ratios

Whittaker covariance enables trading a smooth vector for a derived vector
with smaller seminorms when some simple ratio is large.
-/

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {π : HilbRep (MGL n K)}
  {ψ : AddCharacter K} {T : π.Smooth →L[ℂ] ℂ}

variable [NormedAlgebra ℝ K]

private lemma root_step (hT : T ∈ wh ψ π) (a : Fin n → Kˣ)
    {i j : Fin n} (h : i.val + 1 = j.val) {x : K} (hx : ψ.logLinear ((a i / a j).val * x) = 1)
    (v : π.Smooth) :
    ‖coeff T (π.dρ (dir i j x) v) (diag a)‖ = ‖coeff T v (diag a)‖ := by
  have hij : i < j := by omega
  let z := (a i / a j).val * x
  have he (t : ℝ) :
      T (π.sρ (diag a * LieAlg.exp (t • dir i j x)) v) =
      ψ (t • z) * coeff T v (diag a) := by
    rw [← map_smul, exp_dir hij.ne, diag_mul_root, mul_smul_comm]
    let u : unip n K := ⟨_, root_mem_unip hij (t • z)⟩
    change coeff T v (u.val * diag a) = _
    rw [isWhittaker_coeff v hT u, AddCharacter.whit_apply]
    simp [u, simpleSum_root, h]
  have hd := coeff_deriv T v (dir i j x) (diag a)
  simp only [he] at hd
  have heq := hd.unique ((ψ.hasDerivAt_smul z).mul_const _)
  change ψ.logLinear z = 1 at hx
  rw [coeff_apply, heq, hx]
  simp

private lemma trade (hψ : ψ ≠ 1) (hT : T ∈ wh ψ π) (l J : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a v, ∃ w : π.Smooth,
      ‖coeff T v (diag a)‖ = ‖coeff T w (diag a)‖ ∧
      ratios a ^ J * π.semi l w ≤ C * π.semi m v := by
  obtain ⟨z,hz⟩ : ∃ z, ψ.logLinear z = 1 := by
    have : ∃ y, ψ.logLinear y ≠ 0 := by
      by_contra! h
      exact hψ (ψ.logLinear_zero.mp (ContinuousLinearMap.ext h))
    obtain ⟨y,hy⟩ := this
    exact ⟨(ψ.logLinear y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩
  obtain ⟨A,hA,bd⟩ := dir_bound (n := n) (K := K)
  let B := max 1 (A * ‖z‖)
  have hB : 1 ≤ B := le_max_left ..
  let p := absDegree K * J
  refine ⟨l+p, B ^ p, pow_nonneg (zero_le_one.trans hB) _, fun a v => ?_⟩
  rcases ratios_cases a with ha|⟨i,j,h,ha⟩
  · refine ⟨v,rfl,?_⟩
    rw [ha, one_pow]
    exact mul_le_mul (one_le_pow₀ hB) (π.semi_mono (Nat.le_add_right ..) _)
      (apply_nonneg _ _) (zero_le_one.trans (one_le_pow₀ hB))
  · let r := (a i / a j).val
    let x := z / r
    have hr : r ≠ 0 := (a i / a j).ne_zero
    have hx : r * x = z := mul_div_cancel₀ _ hr
    let X := dir i j x
    have hX : ‖r‖ * ‖X‖ ≤ B := calc
      _ ≤ ‖r‖ * (A * ‖x‖) := mul_le_mul_of_nonneg_left (bd ..) (norm_nonneg _)
      _ = A * ‖z‖ := by rw [mul_left_comm, ← norm_mul, hx]
      _ ≤ _ := le_max_right ..
    refine ⟨π.dρs (List.replicate p X) v, ?_, ?_⟩
    · symm
      have h' : ψ.logLinear (r * x) = 1 := hx.symm ▸ hz
      induction p with
      | zero => rfl
      | succ p ih =>
        rw [List.replicate_succ, π.dρs_cons]
        exact (root_step hT a h h' _).trans ih
    · have hs : ratios a ^ J = ‖r‖ ^ p := by
        rw [← ha, uvol_eq_modulus, coe_modulus, ← pow_mul]
      rw [hs]
      refine (mul_le_mul_of_nonneg_left (π.semi_dρs_le ..) (by positivity)).trans ?_
      rw [List.map_replicate, List.prod_replicate, List.length_replicate, ← mul_assoc,
        ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hX _) (apply_nonneg _ _)

private lemma rapid_diag {c : ℝ} (hψ : ψ ≠ 1) (hT : T ∈ wh ψ π)
    (hs : Slow c T) (J : ℕ) :
    ∃ (m : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ a v,
      ‖coeff T v (diag a)‖ * ratios a ^ J ≤ D * π.semi m v * majorant c a := by
  obtain ⟨d,l,C,hC,h⟩ := hs
  obtain ⟨m,B,hB,hb⟩ := trade hψ hT l (d+J)
  refine ⟨m, C*B, mul_nonneg hC hB, fun a v => ?_⟩
  obtain ⟨w,e,hw⟩ := hb a v
  rw [e]
  calc
    _ ≤ C * majorant c a * ratios a ^ d * π.semi l w * ratios a ^ J :=
      mul_le_mul_of_nonneg_right (h () a w) (pow_nonneg (ratios_pos a).le _)
    _ = C * majorant c a * (ratios a ^ (d+J) * π.semi l w) := by ring
    _ ≤ C * majorant c a * (B * π.semi m v) :=
      mul_le_mul_of_nonneg_left hw (mul_nonneg hC (majorant_pos c a).le)
    _ = _ := by ring

private lemma rapid {b : ℝ} (hψ : ψ ≠ 1) (hT : T ∈ wh ψ π)
    (hs : ∀ c > b, Slow c T) (v : π.Smooth) :
    Decay b (coeff T v) := by
  intro c hc J
  obtain ⟨m,D,hD,h⟩ := rapid_diag hψ hT (hs c hc) J
  obtain ⟨A,hA⟩ := (isCompact_maxK n K).bddAbove_image
    ((π.continuous_semi m).comp (π.continuous_sρ v)).continuousOn
  refine ⟨D * |A|, by positivity, fun u a k => ?_⟩
  rw [mul_assoc, isWhittaker_coeff v hT u, norm_mul, AddCharacter.norm_whit, one_mul,
    coeff_mul, mul_assoc (D * _)]
  exact (h ..).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((hA ⟨k.val,k.2,rfl⟩).trans (le_abs_self _)) hD) (majorant_pos c a).le)

lemma whDecay_of_slow {b : ℝ}
    (hs : ∀ c > b, ∀ ψ : AddCharacter K, ∀ T ∈ wh ψ π, Slow c T) :
    WhDecay b π := by
  intro ψ hψ W hW
  induction hW using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨T,hT,v,rfl⟩ := hw
    exact rapid hψ hT (fun c hc => hs c hc ψ T hT) v
  | zero => exact .zero
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul _ _ _ hx => exact hx.smul _

end OAI.NumberTheory.Langlands.Arch.Bridge
