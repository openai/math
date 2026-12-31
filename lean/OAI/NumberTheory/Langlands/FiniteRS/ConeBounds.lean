module

public import OAI.NumberTheory.Langlands.FiniteRS.Cone
public import OAI.NumberTheory.Langlands.FiniteRS.Rational
public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.Langlands.BZ.Whittaker
public import OAI.Combinatorics.Langlands.Orthant.Basic
public import OAI.NumberTheory.Langlands.WhBasic
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.LocalIwasawa
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.BasicTop

/-! # Cone growth, determinant degree and basic support -/

/-!
## Determinant valuation and exponential
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open MGL

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}

local notation "q" => resCard K

lemma q_gt : 1 < (q : ℝ) := by exact_mod_cast one_lt_resCard K
lemma q_pos : 0 < (q : ℝ) := one_pos.trans (q_gt K)

lemma norm_Q (s : ℂ) : ‖Q q s‖ = (q : ℝ) ^ (-s.re) := by
  rw [Q_apply_exp, Complex.norm_exp, Real.rpow_def_of_pos (q_pos K)]
  rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_neg]

variable {K}

def dg (g : MGL n K) : ℤ := ordInt (det g : K)

lemma dg_mul (g h : MGL n K) : dg (g*h) = dg g + dg h := by
  rw [dg, map_mul, Units.val_mul, ordInt_mul (Units.ne_zero _) (Units.ne_zero _)]
  rfl

lemma detNorm_dg (g : MGL n K) : detNorm g = (q : ℝ) ^ (-dg g) :=
  coe_modulus_eq_zpow (det g).ne_zero

lemma nu_dg (s : ℂ) (g : MGL n K) : nu s g = Q q s ^ dg g := by
  rw [nu_apply, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (detNorm_pos g).ne'),
    ← Complex.ofReal_log (detNorm_pos g).le, Q_apply_exp, ← Complex.exp_int_mul,
    detNorm_dg, Real.log_zpow]
  push_cast
  congr 1
  ring

lemma dg_zero {g : MGL n K} (h : detNorm g = 1) : dg g = 0 := by
  rw [detNorm_dg, ← zpow_zero (q : ℝ)] at h
  exact neg_eq_zero.mp ((zpow_right_strictMono₀ (q_gt K)).injective h)

lemma dg_one : dg (1 : MGL n K) = 0 := dg_zero (map_one _)

lemma dg_inv (g : MGL n K) : dg g⁻¹ = -dg g := by
  rw [eq_neg_iff_add_eq_zero, ← dg_mul, inv_mul_cancel, dg_one]

lemma dg_maxK {g : MGL n K} (h : g ∈ maxK n K) : dg g = 0 :=
  dg_zero (detNorm_of_mem_maxK h)

lemma dg_unip {g : MGL n K} (h : g ∈ unip n K) : dg g = 0 := by
  rw [dg, det_of_mem_unip h, Units.val_one, ordInt_one]

variable (K) in
lemma dg_tor (r : Grid n) : dg (tor K r) = deg r := by
  rw [dg, det_tor, Units.val_zpow_eq_zpow_val, ordInt_zpow, ordInt_uniformizer, mul_one]

lemma lc_dg : IsLocallyConstant (dg (n := n) (K := K)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hopen := (isOpen_maxK n K).preimage (show Continuous (· * g⁻¹) by fun_prop)
  filter_upwards [hopen.mem_nhds (x := g) (by
    change g * g⁻¹ ∈ maxK n K
    rw [mul_inv_cancel]
    exact (maxK _ _).one_mem)] with x hx
  rw [← sub_eq_zero, sub_eq_add_neg, ← dg_inv, ← dg_mul]
  exact dg_maxK hx

lemma lc_nu (s : ℂ) : IsLocallyConstant (nu s : MGL n K → ℂ) := by
  rw [show (nu s : MGL n K → ℂ) = _ from funext (nu_dg s)]
  exact lc_dg.comp (fun i => Q q s ^ i)

end OAI.NumberTheory.Langlands.FiniteRS

end
end

/-!
## Growth condition for Whittaker restriction to the lattice

Recurrences on every axis for the half-density-normalized value.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open MGL BZ Combinatorics.Langlands.Orthant

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}

def normalized (W : MGL n K → ℂ) (r : Grid n) : ℂ :=
  (half K r : ℂ)⁻¹ * W (tor K r)

/-- Growth through axis m. For every relevant axis, linear recurrence with
a fixed finite set of roots (uniform in W). -/
def Growth (π : SmRep (MGL n K)) (m : ℕ) (b : ℝ) : Prop :=
  ∀ i : Fin n, cut i ≤ m → ∃ R : Set ℂ,
    R.Finite ∧ (∀ z ∈ R, ‖z‖ ≤ (resCard K : ℝ) ^ (cut i * b)) ∧
    ∀ ψ, ∀ W ∈ Whittaker ψ π, Rec i R (normalized W)

lemma Growth.restrict {π : SmRep (MGL n K)} {m k : ℕ} {b}
    (h : Growth π m b) (hle : k ≤ m) : Growth π k b :=
  fun i hi => h i (hi.trans hle)

end OAI.NumberTheory.Langlands.FiniteRS

end
end

/-!
## Simple-root support of Whittaker functions
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS

open Filter Topology MGL BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}

lemma tor_iwasawa (g : MGL n K) :
    ∃ (u : unip n K) (r : Grid n) (k : maxK n K),
      g = u.val * (tor K r * k.val) := by
  obtain ⟨u,a,k,rfl⟩ := iwasawa g
  obtain ⟨r,hr⟩ := vals_bijective.2 (fun i => ordInt (a i : K))
  have h : diag (a / avec K r) ∈ maxK n K := by
    rw [diag_mem_maxK]
    intro i
    rw [Pi.div_apply, Units.val_div_eq_div_val, norm_div, avec, hr]
    dsimp
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, ←
      (isUnif_uniformizer K).norm_eq_zpow (a i).ne_zero,
      div_self (norm_ne_zero_iff.mpr (a i).ne_zero)]
  refine ⟨u,r,⟨_,(maxK n K).mul_mem h k.property⟩,?_⟩
  dsimp only
  rw [mul_assoc, ← mul_assoc (tor ..), tor, ← map_mul, mul_div_cancel]

open scoped Matrix

lemma row_tor (r : Grid n) (i : Fin n) (hi : cut i = n) :
    lastRow (tor K r) = Pi.single i (upow K (r i)) := by
  funext j
  rw [lastRow, tor, val_diag, Matrix.vecMul_diagonal, eLast, Pi.single_apply]
  unfold cut at hi
  split
  · have : j = i := by omega
    subst j
    rw [one_mul, ite_eq_left rfl, avec_last _ _ _ hi]; rfl
  · rw [zero_mul, ite_eq_right (by omega)]

lemma norm_row_tor (r : Grid n) (i : Fin n) (hi : cut i = n) (k : maxK n K) :
    ‖lastRow (tor K r * k.val)‖ = ‖upow K (r i)‖ := by
  rw [lastRow_mul, row_tor _ _ hi, ← rowSize_eq_norm, k.property _, rowSize_single]

variable {π : SmRep (MGL n K)} {ψ : AddCharacter K} {W : MGL n K → ℂ}

lemma cone_simple (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π)
    (i : Fin n) (hi : cut i < n) :
    ∃ a, ∀ r, W (tor K r) ≠ 0 → a ≤ r i := by
  let j : Fin n := ⟨cut i,hi⟩
  have hl : i < j := Nat.lt_succ_self _
  obtain ⟨t,ht⟩ : ∃ t, ψ t ≠ 1 := by_contra fun hn =>
    hψ (AddCharacter.ext (not_exists_not.mp hn))
  have tend : Tendsto (fun z => root hl.ne (upow K z * t)) atTop (𝓝 1) := by
    simpa using! (continuous_root hl.ne).tendsto _ |>.comp ((upow_lim K).mul_const t)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (tend.eventually (Whittaker_smooth hw))
  refine ⟨-b, fun r hr => ?_⟩
  by_contra! hh
  have e := hb (-(r i)) (by omega) (tor K r)

  have ht' : ((uniformizer K ^ (r i) : Kˣ) : K) * (upow K (-(r i)) * t) = t := by
    rw [upow_neg]; exact mul_inv_cancel_left₀ (upow_ne K _) _
  rw [tor, diag_mul_root, avec_gap K r i j rfl, ht',
    (Whittaker_isWhittaker hw).eq (root_mem_unip hl t), simpleSum_root,
    ite_eq_left (show i.val+1=j.val from rfl)] at e
  apply ht
  exact Subtype.ext (mul_right_cancel₀ hr (e.trans (one_mul _).symm))

lemma eventually_range {X Y A : Type*} {f : X → Y} (hf : (Set.range f).Finite)
    {l : Filter A} (p : Y → A → Prop) (h : ∀ x, ∀ᶠ a in l, p (f x) a) :
    ∀ᶠ a in l, ∀ x, p (f x) a := by
  simpa using (hf.eventually_all (l := l) (p := p)).mpr (by simpa)

omit [LocalFld K] [IsUltrametricDist K] in
lemma right_range_finite (hw : W ∈ Whittaker ψ π) {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {f : X → MGL n K} (hf : Continuous f) :
    (Set.range fun x g => W (g * f x)).Finite :=
  ((Whittaker_right_lc hw).comp_continuous hf).range_finite

lemma cone_simple_uniform (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π)
    (i : Fin n) (hi : cut i < n) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → MGL n K} (hf : Continuous f) :
    ∃ a, ∀ x r, W (tor K r * f x) ≠ 0 → a ≤ r i := by
  suffices ∀ᶠ a in atBot, ∀ x r, W (tor K r * f x) ≠ 0 → a ≤ r i from this.exists
  refine eventually_range (right_range_finite hw hf) (fun V a =>
    ∀ r, V (tor K r) ≠ 0 → a ≤ r i) (fun x => ?_)
  obtain ⟨b,hb⟩ := cone_simple hψ (Whittaker_right hw (f x)) i hi
  exact (eventually_le_atBot b).mono fun _ h r hr => h.trans (hb r hr)

lemma cone_row (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π) (C : ℝ) :
    ∃ a, ∀ (r : Grid n) (k : maxK n K), W (tor K r * k.val) ≠ 0 →
      ‖lastRow (tor K r * k.val)‖ ≤ C → a ≤ r := by
  have step (i : Fin n) :
      ∃ a, ∀ (r : Grid n) (k : maxK n K), W (tor K r * k.val) ≠ 0 →
        ‖lastRow (tor K r * k.val)‖ ≤ C → a ≤ r i := by
    rcases (cut_le i).lt_or_eq with hi|hi
    · obtain ⟨a,ha⟩ := cone_simple_uniform (X := maxK n K) hψ hw i hi continuous_subtype_val
      exact ⟨a, fun _ _ h _ => ha _ _ h⟩
    · obtain ⟨a,ha⟩ := exists_upow K C
      refine ⟨a,fun r k _ h => (upow_norm_anti K).le_iff_ge.mp (le_trans ?_ ha)⟩
      change ‖upow K (r i)‖ ≤ C; rwa [← norm_row_tor _ _ hi k]
  choose a ha using step
  exact ⟨a, fun _ _ h hr i => ha i _ _ h hr⟩

/-- Uniform cone for row-bounded support, Iwasawa form. -/
lemma row_iwasawa (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π) (C : ℝ) :
    ∃ a, ∀ g, W g ≠ 0 → ‖lastRow g‖ ≤ C →
      ∃ (u : unip n K) (r : Grid n) (k : maxK n K),
        g = u.val * (tor K r * k.val) ∧ a ≤ r := by
  obtain ⟨a,ha⟩ := cone_row hψ hw C
  refine ⟨a, fun g hg hr => ?_⟩
  obtain ⟨u,r,k,rfl⟩ := tor_iwasawa g
  rw [Whittaker_isWhittaker hw] at hg
  rw [lastRow_mul_of_mem_unip u.property] at hr
  exact ⟨u,r,k,rfl,ha _ _ (right_ne_zero_of_mul hg) hr⟩

lemma cone_image_compact (K : Type) [NontriviallyNormedField K]
    [LocalFld K] [IsUltrametricDist K] (a : Grid n) :
    ∃ C, IsCompact C ∧ ∀ r, a ≤ r → ∀ k : maxK n K, (tor K r * k.val).val ∈ C := by
  let S : Set (Fin n → K) := {x | ∀ i, x i ∈ Metric.closedBall 0 ‖upow K (vals a i)‖}
  have hS : IsCompact S := isCompact_pi_infinite fun _ => isCompact_closedBall ..
  refine ⟨_, (hS.prod (isCompact_maxK n K)).image (show Continuous
    (fun p => Matrix.diagonal p.1 * p.2.val) by fun_prop), fun r hr k => ?_⟩

  refine ⟨(fun i => upow K (vals r i), k.val), ⟨fun i => ?_, k.property⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (upow_norm_anti K).antitone (vals_mono hr i)

/-- If row bounded, support bounded as matrices after removing a left unipotent. -/
lemma row_matrix_compact (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π) (C : ℝ) :
    ∃ S, IsCompact S ∧ ∀ g, W g ≠ 0 → ‖lastRow g‖ ≤ C →
      ∃ (u : unip n K) (h : MGL n K), h.val ∈ S ∧ g = u.val * h := by
  obtain ⟨a,ha⟩ := row_iwasawa hψ hw C
  obtain ⟨S,hS,h⟩ := cone_image_compact K a
  refine ⟨S,hS, fun g hg hr => ?_⟩
  obtain ⟨u,r,k,rfl,he⟩ := ha _ hg hr
  exact ⟨u,_,h _ he _,rfl⟩

end OAI.NumberTheory.Langlands.FiniteRS
