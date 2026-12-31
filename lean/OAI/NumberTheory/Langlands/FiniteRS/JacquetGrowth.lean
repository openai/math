module

public import OAI.NumberTheory.Langlands.FiniteRS.ConeBounds
public import OAI.NumberTheory.Langlands.BZ.Parabolic
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import OAI.NumberTheory.Langlands.BZ.ExponentBound
import OAI.NumberTheory.Langlands.BZ.ExponentBasic
import OAI.Combinatorics.Langlands.Orthant.Polynomial
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.WhBasic
import OAI.NumberTheory.Langlands.BZ.ParabolicBasic
import OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra
import OAI.NumberTheory.Langlands.MGL.SimpleBin
import OAI.NumberTheory.Langlands.Decompose
import OAI.NumberTheory.Langlands.WhittakerScale
import OAI.NumberTheory.Langlands.BZ.LowerBasic

/-!
# Jacquet annihilators give growth bounds

Applying the Whittaker functional along a far enough ray in a single coordinate
kills any fixed vector mapping to zero in that Jacquet quotient. Crucially the
threshold is **independent of all other coordinates**, since the character on
the radical sees only the simple root.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open BZ MGL Combinatorics.Langlands.Orthant

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ} {π : SmRep (MGL n K)}

variable (i : Fin n) {b : ℕ} (h : cut i + b = n) {ψ : AddCharacter K} (L : wh ψ π)

private lemma simple_tor {u : MGL n K} (hu : u ∈ (Blocks.bin _ _ h).unipotent K)
    (r : Grid n) :
    simpleSum (tor K r * u * (tor K r)⁻¹) = upow K (r i) * simpleSum u := by
  simp only [simpleSum, tor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split
  · rename_i hjk
    rw [diag_conj_entry]
    by_cases he : j.val + 1 = cut i
    · have : j = i := Fin.ext (by unfold cut at he; omega)
      subst j
      rw [avec_gap K r i k hjk]; rfl
    · rw [unipotent_bin_entry_eq_zero h hu hjk he, mul_zero, mul_zero]
  · rw [mul_zero]

private def testFn (r : Grid n) : π →ₗ[ℂ] ℂ :=
  (half K r : ℂ)⁻¹ • (L.val.comp (π.ρ (tor K r)))

open Filter _root_.Topology in
private lemma test_rad {u : MGL n K} (hu : u ∈ (Blocks.bin _ _ h).unipotent K)
    (v : π) :
    Tail i (fun r => testFn L r (π.ρ u v - v)) := by
  have ht : Tendsto (fun z => upow K z * simpleSum u) atTop (𝓝 0) := by
    simpa using (upow_lim K).mul_const (simpleSum u)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually
    ((IsLocallyConstant.iff_eventually_eq ψ).mp ψ.locallyConstant_ultra 0))

  refine ⟨N, fun r hr => ?_⟩
  have hu' := (Blocks.bin _ _ h).unipotent_le_unip hu
  have hu'' : tor K r * u * (tor K r)⁻¹ ∈ unip n K := diag_conj_unip _ hu'
  dsimp only
  rw [map_sub, sub_eq_zero, testFn, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, ← π.ρ_mul,
    ← inv_mul_cancel_right (tor K r * u) (tor K r), π.ρ_mul,
    L.property _ hu'', simple_tor i h hu, hN _ hr]
  simp

private lemma test_tail (v : π) (hv : jacquetProj _ _ h π v = 0) :
    Tail i (fun r => testFn L r v) := by
  refine jacquetProj_zero_induction (P := fun w => Tail i (fun r => testFn L r w))
    (fun _ => test_rad i h L) ⟨0,fun _ _ => map_zero _⟩ ?_ ?_ hv
  · intro x y hx hy
    simp_rw [map_add]
    exact hx.add hy
  · rintro c x ⟨N,hN⟩
    exact ⟨N, fun r hr => by dsimp only at hN ⊢; rw [map_smul, hN r hr, smul_zero]⟩

omit [IsUltrametricDist K] in
lemma normPow_det (s : ℂ) (g : MGL n K) :
    (LocalChar.normPow K s (det g) : ℂ) = nu s g := by
  rw [LocalChar.coe_normPow, nu_apply, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (detNorm_pos g).ne'),
    ← Complex.ofReal_log (detNorm_pos g).le, mul_comm _ s]; rfl

omit [IsUltrametricDist K] in
lemma deltaHalf_nu {a : ℕ} (g : MGL a K) (g' : MGL b K) :
    (deltaHalf (g,g') : ℂ) = nu (b/2) g * nu (-(a:ℂ)/2) g' := by
  rw [deltaHalf_apply, Units.val_mul, normPow_det, normPow_det]

omit [LocalFld K] [IsUltrametricDist K] in
lemma det_scalar_pow (x : Kˣ) :
    det (scalar (Fin n) x) = x ^ n := by
  change det (diag (fun _ : Fin n => x)) = _
  rw [det_diag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

include h in
private lemma step_half :
    (half K (step i) : ℂ) =
      (deltaHalf (scalar (Fin (cut i)) (uniformizer K), (1 : MGL b K)) : ℂ) := by
  let g := scalar (Fin (cut i)) (uniformizer K)
  have hg : detNorm g = uvol (uniformizer K) ^ cut i := by
    change uvol (det (scalar (Fin (cut i)) (uniformizer K))) = _
    rw [det_scalar_pow, map_pow]

  have e : half K (step i) = detNorm g ^ ((b:ℝ)/2) := by
    rw [← Real.sqrt_sq (half_pos K _).le, step_eq_single, half_single_sq K i h,
      zpow_one, pow_mul, ← hg, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (detNorm_pos g).le,
      mul_one_div]
  rw [e, Complex.ofReal_cpow (detNorm_pos g).le, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, deltaHalf_nu, map_one, mul_one, nu_apply]

private def stepOp (i : Fin n) (π : SmRep (MGL n K)) : Module.End ℂ π :=
  (half K (step i) : ℂ)⁻¹ • π.ρ (tor K (step i))

private lemma test_step (r : Grid n) (v : π) :
    testFn L r (stepOp i π v) = testFn L (r + step i) v := by
  simp only [stepOp, testFn, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
    half_add, Complex.ofReal_mul, tor_add, π.ρ_mul, smul_eq_mul]
  rw [mul_inv, mul_assoc]
  exact mul_left_comm ..

private lemma step_eq :
    stepOp i π =
      let m := (scalar (Fin (cut i)) (uniformizer K), (1 : MGL b K))
      (deltaHalf m : ℂ)⁻¹ • π.ρ (block₂ (cut i) b h m) := by
  rw [stepOp, step_half i h, step_eq_single, tor_single K i h, zpow_one]

open Polynomial

/-- Input from a Jacquet annihilator of controlled root size. Raw form with
normalized operator on π before projection. -/
@[expose] def StepProperty (π : SmRep (MGL n K)) (a b : ℕ) (h : a+b=n) (c : ℝ) : Prop :=
  let m := (scalar (Fin a) (uniformizer K), (1 : MGL b K))
  let T : Module.End ℂ π := (deltaHalf m : ℂ)⁻¹ • π.ρ (block₂ a b h m)
  ∃ p : ℂ[X], p ≠ 0 ∧ (∀ z, p.IsRoot z → ‖z‖ ≤ (resCard K : ℝ) ^ (a * c)) ∧
    ∀ v, jacquetProj a b h π (aeval T p v) = 0

private lemma rec_span (R : Set ℂ)
    (hc : ∀ L : wh ψ π, ∀ v, Rec i R (normalized (whFn L v)))
    {W} (hw : W ∈ Whittaker ψ π) : Rec i R (normalized W) := by
  refine Whittaker_induction_on hw hc ?_ ?_ ?_
  · exact .tail ⟨0, fun _ _ => by simp [normalized]⟩
  · intro W V h1 h2
    rw [show normalized (W+V) = normalized W + normalized V from funext fun _ => mul_add ..]
    exact h1.add h2
  · intro c W h1
    rw [show normalized (c • W) = fun r => c * normalized W r from
      funext fun _ => mul_left_comm ..]
    exact h1.const_mul _

lemma growth_of_step {m c}
    (H : ∀ a b h, 0 < a → a ≤ m → StepProperty π a b h c) : Growth π m c := by
  intro j hj
  have hj' := Nat.add_sub_of_le (cut_le j)
  obtain ⟨p,hp,hroot,he⟩ := H _ _ hj' (cut_pos j) hj
  refine ⟨{z | p.IsRoot z}, ?_, hroot, fun ψ W hw => rec_span j _ ?_ hw⟩
  · exact p.roots.toFinset.finite_toSet.subset fun _ hx =>
      Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx)
  · intro L v
    refine rec_of_aeval (stepOp j π) (testFn L) (test_step j L) hp
      (fun _ hx => hx) v (test_tail j hj' L _ ?_)
    rw [step_eq j hj']; exact he _

lemma growth_cusp (hc : Cuspidal π) {m} (hm : m < n) (c : ℝ) : Growth π m c := by
  apply growth_of_step
  intro a b h ha hle
  have hb : 0 < b := by omega
  refine ⟨1, one_ne_zero, by simp [IsRoot], fun v => ?_⟩
  apply Module.forall_dual_apply_eq_zero_iff ℂ _ |>.mp
  intro f
  have he := hc a b h ha hb (f.comp (jacquetProj a b h π)) (fun u hu w => by
    rw [LinearMap.comp_apply, jacquetProj_unipotent _ _ _ _ hu]; rfl)
  exact DFunLike.congr_fun he _


lemma blocks_bound (π : Irr K) : ∃ c, ∀ x ∈ π.blocks, -c ≤ x.exp := by
  classical
  obtain ⟨c,h⟩ := (π.blocks.toFinset.finite_toSet.image Seg.exp).bddBelow
  exact ⟨-c,fun x hx =>
    (neg_neg c).symm ▸ h (Set.mem_image_of_mem _ (Multiset.mem_toFinset.mpr hx))⟩

variable [ExponentBound K]

lemma growth_blocks (hπ : π.Irred) {c : ℝ} (hc : ∀ x ∈ (Irr.ofRep π).blocks, -c ≤ x.exp) (m) :
    Growth π m c := by
  apply growth_of_step
  intro a b h _ _
  obtain ⟨p,hp,he,hr⟩ := aeval_jacquet_bound a b h hπ _ hc
  refine ⟨p,hp.ne_zero, ?_,fun v => ?_⟩
  · rw [mul_comm]; simpa only [neg_neg] using hr
  · rw [jacquetProj_aeval, he]; rfl

lemma growth_rep (x : Irr K) (hx : x.rank = n)
    {c : ℝ} (hc : ∀ s ∈ x.blocks, -c ≤ s.exp) (m) : Growth (x.repAt hx) m c :=
  growth_blocks (x.irred_repAt hx) (by rwa [Irr.ofRep_repAt]) m

lemma exists_growth (hπ : π.Irred) (m : ℕ) : ∃ c, Growth π m c :=
  (blocks_bound (Irr.ofRep π)).imp (fun _ h => growth_blocks hπ h m)

end OAI.NumberTheory.Langlands.FiniteRS
