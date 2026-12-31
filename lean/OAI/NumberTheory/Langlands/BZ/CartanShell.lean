module

public import OAI.NumberTheory.Langlands.JacquetExact
public import OAI.NumberTheory.Langlands.BZ.CenterDomain
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.BZRay
import OAI.NumberTheory.Langlands.MGL.CartanVolume
import OAI.NumberTheory.Langlands.UnipScale
import OAI.NumberTheory.Langlands.LocalScale
import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.LocalFieldModulus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Cartan shells in a scalar fundamental domain

Using two-sided volume estimates by inverse Borel modulus. The lower
bound for a compact open subgroup uses disintegration against upper
unipotent translates: each point belongs to a subset of translates of
relative measure bounded by the modulus.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

open Langlands.MGL Langlands.FiniteRS _root_.MeasureTheory
open scoped Pointwise

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : ℕ}

local notation "G" => MGL n K
local notation "D" => centerDomain K n

lemma detOrder_maxK {g : G} (h : g ∈ maxK n K) : detOrder g = 0 := by
  have : ord K (det g : K) = 0 := ord_eq_zero.mpr (norm_det_of_mem_maxK h)
  rw [← coe_ordInt (det g).ne_zero] at this
  exact WithTop.coe_eq_coe.mp this

lemma mem_center_mul {k l : G} (hk : k ∈ maxK n K) (hl : l ∈ maxK n K) (x : G) :
    k * x * l ∈ D ↔ x ∈ D := by
  simp only [mem_centerDomain, detOrder_mul, detOrder_maxK hk, detOrder_maxK hl,
    zero_add, add_zero]

variable (K) in
def core (r : Grid n) : G :=
  (existsUnique_smul_mem_centerDomain (tor K r)).exists.choose • tor K r

lemma core_mem (r : Grid n) : core K r ∈ D :=
  (existsUnique_smul_mem_centerDomain (tor K r)).exists.choose_spec

variable (K) in
lemma core_scalar (r : Grid n) :
    ∃ z : Kˣ, core K r = scalar (Fin n) z * tor K r := by
  let b := (existsUnique_smul_mem_centerDomain (tor K r)).exists.choose
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp b.property
  exact ⟨uniformizer K ^ j, by rw [map_zpow,hj]; rfl⟩

variable {H : Subgroup (MGL n K)}

def shell (H : Subgroup (MGL n K)) (r : Grid n) : Set G :=
  (H : Set G) * {core K r} * (H : Set G)

lemma isCompact_shell (hc : IsCompact (H : Set G)) (r : Grid n) :
    IsCompact (shell H r) := (hc.mul isCompact_singleton).mul hc

lemma mem_shell {g : G} {r : Grid n} :
    g ∈ shell H r ↔ ∃ k ∈ H, ∃ l ∈ H, k * core K r * l = g := by
  constructor
  · rintro ⟨_,⟨k,hk,_,rfl,rfl⟩,l,hl,rfl⟩
    exact ⟨k,hk,l,hl,rfl⟩
  · rintro ⟨k,hk,l,hl,rfl⟩
    exact Set.mul_mem_mul (Set.mul_mem_mul hk rfl) hl

lemma shell_subset (h : H ≤ maxK n K) (r : Grid n) :
    shell H r ⊆ D := by
  intro g hg
  obtain ⟨_,hk,_,hl,rfl⟩ := mem_shell.mp hg
  exact (mem_center_mul (h hk) (h hl) _).mpr (core_mem _)

lemma shell_cover : D ⊆ ⋃ r : positiveCone n, shell (maxK n K) r := by
  intro g hg
  obtain ⟨r,hr,j,k,l,rfl⟩ := cartan_gaps g
  rw [map_zpow] at hg ⊢
  let b : scalarPowers K n := ⟨_, Subgroup.mem_zpowers_iff.mpr ⟨j,rfl⟩⟩
  have hb : b • tor K r ∈ D := (mem_center_mul k.property l.property _).mp hg
  have hu := existsUnique_smul_mem_centerDomain (tor K r)
  have he : core K r = b • tor K r :=
    congrArg (· • tor K r) (hu.unique hu.exists.choose_spec hb)
  refine Set.mem_iUnion.mpr ⟨⟨r,hr⟩, mem_shell.mpr ⟨k,k.property,l,l.property,?_⟩⟩
  dsimp only
  rw [he]; rfl

section
variable [MeasurableSpace K] [BorelSpace K]
variable (μ : Measure (MGL n K)) [μ.IsHaarMeasure]

lemma measure_shell (r : Grid n) :
    μ (shell H r) = μ ((H : Set G) * {tor K r} * (H : Set G)) := by
  obtain ⟨z,hz⟩ := core_scalar K r
  rw [← measure_preimage_mul μ (scalar (Fin n) z) (shell H r)]
  congr 1
  ext x
  rw [Set.mem_preimage, mem_shell,hz]
  constructor
  · rintro ⟨k,hk,l,hl,h⟩
    rw [← mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute _ k, mul_assoc _ k,
      mul_assoc, mul_right_inj] at h
    rw [← h]
    exact Set.mul_mem_mul (Set.mul_mem_mul hk rfl) hl
  · rintro ⟨_,⟨k,hk,_,rfl,rfl⟩,l,hl,rfl⟩
    refine ⟨k,hk,l,hl,?_⟩
    rw [← mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute _ k, mul_assoc _ k, mul_assoc]

lemma upper_shell : ∃ C : ℝ, 0 < C ∧ ∀ r : Grid n, 0 ≤ r →
    μ (shell (maxK n K) r) ≤ ENNReal.ofReal (C * (borelDelta (avec K r))⁻¹) := by
  obtain ⟨C,hC,h⟩ := cartan_volume_bound n K μ
  refine ⟨C,hC,fun r hr => ?_⟩
  rw [measure_shell]
  exact h _ fun _ _ h' => (upow_norm_anti K).antitone (antitone_vals hr h')

local notation "N" => unip n K

omit [IsUltrametricDist K] in
lemma lower_double (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G))
    (a : Fin n → Kˣ) :
    μ H ≤ ENNReal.ofReal (borelDelta a) *
      μ ((H : Set G) * {diag a} * (H : Set G)) := by
  classical
  let U := {u : N | u.val ∈ H}
  have hUc : IsCompact U :=
    isClosed_unip.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  have hUo : IsOpen U := ho.preimage continuous_subtype_val
  let ν : Measure N := Measure.haar
  have hpos : 0 < ν U := hUo.measure_pos ν ⟨1,H.one_mem⟩
  let g := diag a
  let f := (Blocks.ones n).unipotentConj ⟨diag a⁻¹,diag_mem_borel _⟩
  have hf (u : N) : (f u).val = g⁻¹ * u.val * g := by
    change diag a⁻¹ * _ * (diag a⁻¹)⁻¹ = _
    rw [map_inv,inv_inv]
  have hj : HasJacobian ν ν f ((borelDelta a)⁻¹) := by
    rw [← map_inv]
    exact jacobian_unipConj_diag ν _
  let δ := ENNReal.ofReal (borelDelta a)
  have hv : ν (f ⁻¹' U) = δ * ν U := by
    rw [hj.preimage, inv_inv]
  let C := (H : Set G) * {g} * (H : Set G)
  let E := {p : N × G | p.1 ∈ U ∧ (p.1.val * g)⁻¹ * p.2 ∈ H}
  have hm : MeasurableSet C := ((hc.mul isCompact_singleton).mul hc).measurableSet
  have he : MeasurableSet E :=
    (hUo.measurableSet.preimage measurable_fst).inter
      (ho.measurableSet.preimage (by fun_prop))
  apply (ENNReal.mul_le_mul_iff_left hpos.ne' hUc.measure_lt_top.ne).mp
  calc
    μ H * ν U = ∫⁻ u, U.indicator (fun _ => μ H) u ∂ν := by
      rw [lintegral_indicator hUo.measurableSet, setLIntegral_const]
    _ ≤ ν.prod μ E := by
      rw [Measure.prod_apply he]
      apply lintegral_mono
      intro u
      by_cases h : u ∈ U
      · rw [Set.indicator_of_mem h, ← measure_preimage_mul μ (u.val * g)⁻¹ H]
        exact measure_mono fun x hx => ⟨h,hx⟩
      · rw [Set.indicator_of_notMem h]; exact zero_le
    _ ≤ ∫⁻ x, C.indicator (fun _ => δ * ν U) x ∂μ := by
      rw [Measure.prod_apply_symm he]
      apply lintegral_mono
      intro x
      dsimp only
      rcases (((fun u => (u,x)) ⁻¹' E)).eq_empty_or_nonempty with d|⟨u,hu,hx⟩
      · rw [d,measure_empty]
        exact zero_le
      have hxC : x ∈ C := ⟨_,Set.mul_mem_mul hu rfl,_,hx,mul_inv_cancel_left ..⟩
      rw [Set.indicator_of_mem hxC, ← hv, ← measure_preimage_mul ν u⁻¹ (f ⁻¹' U)]
      refine measure_mono ?_
      rintro v ⟨_,hy⟩
      change (f (u⁻¹ * v)).val ∈ H
      rw [hf, show g⁻¹ * (u⁻¹ * v).val * g =
        ((u.val * g)⁻¹ * x) * ((v.val * g)⁻¹ * x)⁻¹ by
          change g⁻¹ * (u.val⁻¹ * v.val) * g = _; group]
      exact H.mul_mem hx (H.inv_mem hy)
    _ = δ * μ C * ν U := by
      rw [lintegral_indicator hm, setLIntegral_const, mul_right_comm]

lemma lower_shell (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G)) (r : Grid n) :
    μ.real H ≤ borelDelta (avec K r) * μ.real (shell H r) := by
  have h : μ H ≤ ENNReal.ofReal (borelDelta (avec K r)) * μ (shell H r) := by
    rw [measure_shell]
    exact lower_double μ hc ho _
  have hf := (isCompact_shell hc r).measure_lt_top (μ := μ)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (borelDelta_pos _).le] at this

open Filter _root_.Topology

include μ in
/-- Escape to infinity follows from volume growth. -/
lemma escape_shell (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G))
    (r : ℕ → Grid n) (hd : Tendsto (fun j => borelDelta (avec K (r j))) atTop (𝓝 0))
    {C : Set G} (hC : IsCompact C) :
    ∀ᶠ j in atTop, shell H (r j) ⊆ Cᶜ := by
  let S := (H : Set G) * C * (H : Set G)
  have hl := hd.mul_const (μ.real S)
  rw [zero_mul] at hl
  have hp : 0 < μ.real H := ENNReal.toReal_pos
    (ho.measure_pos μ ⟨_,H.one_mem⟩).ne' hc.measure_lt_top.ne
  filter_upwards [hl.eventually (gt_mem_nhds hp)] with j hj
  intro x hx hxC
  apply (lt_of_lt_of_le hj (lower_shell μ hc ho (r j))).not_ge
  refine mul_le_mul_of_nonneg_left ?_ (borelDelta_pos _).le
  apply measureReal_mono _ (((hc.mul hC).mul hc).measure_lt_top.ne)
  obtain ⟨k,hk,l,hl',rfl⟩ := mem_shell.mp hx
  intro y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_shell.mp hy
  rw [show u * core K (r j) * v = (u*k⁻¹) * (k * core K (r j) * l) * (l⁻¹*v) by group]
  exact Set.mul_mem_mul (Set.mul_mem_mul (H.mul_mem hu (H.inv_mem hk)) hxC)
    (H.mul_mem (H.inv_mem hl') hv)

end

variable (K) in
/-- Square root of Borel modulus for a fundamental step. -/
def cost (a b : ℕ) : ℝ := ‖(deltaHalf (scalarLeft a b (uniformizer K)) : ℂ)‖

variable (K) {a b : ℕ}

lemma cost_pos (a b : ℕ) : 0 < cost K a b :=
  norm_pos_iff.mpr (Units.ne_zero _)

lemma cost_sq (a b : ℕ) :
    cost K a b ^ 2 = uvol (uniformizer K) ^ (a * b) := by
  rw [cost,norm_deltaHalf_scalarLeft, ← uvol_eq_modulus,
    ← Real.rpow_mul_natCast (uvol_pos _).le]
  rw [← Real.rpow_natCast]
  congr 1
  push_cast; ring

lemma cost_lt (ha : 0 < a) (hb : 0 < b) : cost K a b < 1 := by
  have h : uvol (uniformizer K) < 1 := by
    rw [uvol_eq_modulus,coe_modulus_uniformizer]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast one_lt_resCard K)
  have h' : cost K a b ^ 2 < 1 := by
    rw [cost_sq]
    exact pow_lt_one₀ (uvol_pos _).le h (mul_pos ha hb).ne'
  exact lt_of_not_ge (fun h => h'.not_ge (one_le_pow₀ h))

lemma delta_single (i : Fin n) (h : cut i + b = n) (m : ℕ) :
    borelDelta (avec K (Pi.single i (m : ℤ))) = (cost K (cut i) b ^ 2) ^ m := by
  rw [← half_sq, half_single_sq K i h, zpow_natCast,map_pow,cost_sq,pow_right_comm]

variable {K} {π : SmRep (MGL n K)} {χ : LocalChar K}

lemma coeff_core (hc : HasCentral π χ) (l : π.dual) (v : π) (r : Grid n) :
    ∃ z : Kˣ, π.eval l (π.ρ (core K r) v) =
      (χ z : ℂ) * π.eval l (π.ρ (tor K r) v) := by
  obtain ⟨z,h⟩ := core_scalar K r
  exact ⟨z, by rw [h, SmRep.ρ_mul,hc,map_smul,smul_eq_mul]⟩

lemma norm_coeff_core (hc : HasCentral π χ) (hu : χ.IsUnitary) (l : π.dual) (v : π)
    (r : Grid n) :
    ‖π.eval l (π.ρ (core K r) v)‖ = ‖π.eval l (π.ρ (tor K r) v)‖ := by
  obtain ⟨_,e⟩ := coeff_core hc l v r
  rw [e,norm_mul,hu,one_mul]

end OAI.NumberTheory.Langlands.BZ
