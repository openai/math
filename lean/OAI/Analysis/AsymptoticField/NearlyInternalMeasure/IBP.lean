module

public import OAI.Analysis.AsymptoticField.Derivative
public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.L2
public import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
import OAI.Analysis.AsymptoticField.Regular

/-!
# Exact nonstationary phase for nearly-internal calculus

Let the amplitude have a jet bound in some finite set of directions.
Assume some `D > 1` is an upper bound for phase derivatives of order two or
more (at points where the amplitude is nonzero, in the same directions).
Then the oscillatory integral vanishes unless somewhere with nonzero amplitude
*all* first derivatives in those directions are smaller than D.

This is just repeated integration by parts. As our nonstationarity vector
field we use
`(∑ᵢ φᵢ ∂ᵢ)/(1+∑ᵢ φᵢ²)`, which is well-defined even off support.
All we need of the measure is that it annihilates derivatives (of amplitudes
supported in the given closed set) in the chosen directions.
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
open Set Filter
open scoped Topology

namespace NearlyInternalMeasure
open scoped FastCol

namespace CMeasure
variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- A direction in which there is no boundary term (with support in S). -/
def FreeDir (μ : CMeasure X) (S : Set X) (v : X) :=
  ∀ ⦃f : X → 𝓒⦄, Regular f → Function.support f ⊆ S → μ.intC (dirDerivWithin univ v f) = 0

theorem FreeDir.mono {μ : CMeasure X} {S T : Set X} {v}
    (h : μ.FreeDir S v) (hs : T ⊆ S) : μ.FreeDir T v :=
  fun {_} reg supp => h reg (supp.trans hs)

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem FreeDir.left {μ : CMeasure X} {ν : CMeasure Y}
    {S : Set X} {T : Set (X × Y)} {v}
    (h : μ.FreeDir S v) (ht : ∀ x ∈ T, x.1 ∈ S) :
    (μ.prod ν).FreeDir T (v, 0) := by
  intro f hf hs
  rw [intC_prod_symm _ _ ((hf.gcd _).ni.onSet), ← ν.intC_zero]
  apply ν.intC_congr
  intro y _
  refine (μ.intC_congr (fun _ _ => (hf.atPoint.dirDerivWithin_left v).symm)).trans ?_
  exact h (hf.onSet.holdRight (mem_univ y)) (fun x hx => ht (x, y) (hs hx))

theorem FreeDir.right {μ : CMeasure X} {ν : CMeasure Y}
    {S : Set Y} {T : Set (X × Y)} {v}
    (h : ν.FreeDir S v) (ht : ∀ x ∈ T, x.2 ∈ S) :
    (μ.prod ν).FreeDir T (0, v) := by
  intro f hf hs
  rw [intC_prod, ← μ.intC_zero]
  apply μ.intC_congr
  intro x _
  refine (ν.intC_congr (fun _ _ => (hf.atPoint.dirDerivWithin_right v).symm)).trans ?_
  exact h (hf.onSet.holdLeft (mem_univ x)) (fun y hy => ht (x, y) (hs hy))

theorem FreeDir.interval {I : CIvl} {S : Set 𝓡} {v}
    (hl : I.lo ∉ S) (hu : I.hi ∉ S) : I.vol.FreeDir S v := by
  intro f hf hs
  have z x (hx : x ∉ S) : f x = 0 := not_ne_iff.mp fun h => hx (hs h)
  rw [I.intC_eq ((hf.gcd v).ni.onSet), intervalIntegral_dirDerivWithin hf,
    z _ hu, z _ hl, sub_self, smul_zero]

/-- Trading one factor of phase derivative against differentiating the amplitude. -/
private theorem parts {μ : CMeasure X} {S v} (h : μ.FreeDir S v)
    {φ : X → 𝓡} {a : X → 𝓒} (hr : Regular φ) (ha : Regular a)
    (hs : Function.support a ⊆ S) :
    ‖μ.intC (fun x => a x * (dirDerivWithin univ v φ x : 𝓡) * wave (φ x))‖ =
      ‖μ.intC (fun x => dirDerivWithin univ v a x * wave (φ x))‖ := by
  have e := h (ha.mul hr.wave) (fun _ hx => hs (left_ne_zero_of_mul hx))
  have d : dirDerivWithin univ v (fun x => a x * wave (φ x)) =
      fun x => dirDerivWithin univ v a x * wave (φ x) + cI *
        (a x * (dirDerivWithin univ v φ x : 𝓡) * wave (φ x)) := by
    funext x
    rw [ha.gcdr.dirDerivWithin_mul hr.wave.gcdr, hr.gcdr.dirDerivWithin_wave]
    simp only [mul_assoc, mul_left_comm (a x) cI]
  rw [d, intC_add, intC_const_mul] at e
  rw [eq_neg_of_add_eq_zero_left e, norm_neg, norm_mul, norm_cI, one_mul]

private theorem supp_dirDerivWithin {S : Set X} {a : X → Y} (hc : IsClosed S)
    (h : Function.support a ⊆ S) (v : X) :
    Function.support (dirDerivWithin univ v a) ⊆ S := by
  exact subset_closure.trans ((tsupport_dirDerivWithin_subset _ _ _).trans (closure_minimal h hc))

variable {ι : Type} [Fintype ι] {μ : CMeasure X}
  {S : Set X} {φ : X → 𝓡} {v : ι → X} {a : X → 𝓒} {A D : ℝ}

/-- Suppose 1 is a sum b + ∑ uᵢ ∂ᵢφ with coefficients b, uᵢ
small in jet norm. Then one IBP gains, and iterating gives vanishing. -/
private theorem annihilate
    (hr : Regular φ)
    (hc : IsClosed S) (hv : ∀ i, μ.FreeDir S (v i))
    {r : ℝ} (rn : 0 ≤ r) (rs : r < 1)
    {b : X → 𝓒} {u : ι → X → 𝓒}
    (br : Regular b) (ur : ∀ i, Regular (u i))
    (bj : ∀ x ∈ S, JetBound (range v) b x r)
    (uj : ∀ x ∈ S, ∀ i, JetBound (range v) (u i) x r)
    (e : ∀ x, b x + (∑ i, u i x * (dirDerivWithin univ (v i) φ x : 𝓡)) = 1)
    (ha : Regular a) (hs : Function.support a ⊆ S)
    (hj : ∀ x ∈ S, JetBound (range v) a x A) (an : 0 ≤ A) :
    μ.intC (fun x => a x * wave (φ x)) = 0 := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one rn rs).const_mul A).mul_const ‖μ.mass‖
  rw [mul_zero, zero_mul] at ht
  refine norm_le_zero_iff.mp (ge_of_tendsto ht (Eventually.of_forall fun n => ?_))
  clear ht
  -- Bound by A * r^n * norm(mass).
  induction n generalizing a A with
  | zero =>
    simp only [pow_zero, mul_one]
    refine μ.norm_intC_le ((ha.mul hr.wave).ni.onSet) (.const _)
      (fun _ _ => zero_le_one) an fun x _ => ?_
    rw [norm_mul, norm_wave, mul_one, norm_one, mul_one]
    by_cases h : a x = 0
    · rw [h, norm_zero]; exact an
    exact (hj _ (hs h)).norm
  | succ n ih =>
    have id (x) : a x * wave (φ x) =
        a x * b x * wave (φ x) +
          ∑ i, a x * u i x * (dirDerivWithin univ (v i) φ x : 𝓡) * wave (φ x) := by
      simp only [← Finset.sum_mul, ← add_mul, mul_assoc (a x), ← Finset.mul_sum,
        ← mul_add, e, one_mul]
    rw [μ.intC_congr (fun x _ => id x), intC_add, intC_sum, pow_succ', ← mul_assoc]
    have nn := mul_nonneg an rn
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      (ih (ha.mul br) (fun _ h => hs (left_ne_zero_of_mul h))
        (fun x hx => (hj x hx).mul (bj x hx)) nn) ?_)
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (mul_nonneg nn (pow_nonneg rn _)) (norm_nonneg _))
    intro i _
    have si : Function.support (fun x => a x * u i x) ⊆ S :=
      fun _ h => hs (left_ne_zero_of_mul h)
    rw [parts (hv i) hr (ha.mul (ur i)) si]
    exact ih ((ha.mul (ur i)).gcd _) (supp_dirDerivWithin hc si _)
      (fun x hx => ((hj x hx).mul (uj x hx i)).cd ⟨i, rfl⟩) nn

private theorem jetClosure {f : X → Y} (r : Regular f) {P : Set X}
    (j : ∀ x ∈ S, JetBound P f x A) :
    ∀ x ∈ closure S, JetBound P f x A :=
  fun _ hx => ⟨r.atPoint, fun vs hv =>
    closure_minimal (s := S) (t := {x | ‖cds univ vs f x‖ ≤ A})
      (fun x h => (j x h).bound vs hv)
      (isClosed_le (continuousOn_univ.mp
        (r.cds uniqueDiffOn_univ vs).continuousOn).norm continuous_const) hx⟩

/-- The nonstationary phase test. Support here is global, not restricted to
the integration domain. -/
theorem stationary
    (hr : Regular φ) (ha : Regular a)
    (hc : IsClosed S) (hv : ∀ i, μ.FreeDir S (v i))
    (hs : Function.support a ⊆ S)
    (hj : ∀ x, a x ≠ 0 → JetBound (range v) a x A)
    (hd : 1 < D)
    (higher : ∀ x, a x ≠ 0 → ∀ i j,
      JetBound (range v) (dirDerivWithin univ (v i) (dirDerivWithin univ (v j) φ)) x D)
    (ne : μ.intC (fun x => a x * wave (φ x)) ≠ 0) :
    ∃ x, a x ≠ 0 ∧ ∀ i, ‖dirDerivWithin univ (v i) φ x‖ < D := by
  by_contra! miss
  let d j := dirDerivWithin univ (v j) φ
  let B x := 1 + ∑ j, (d j x) ^ 2
  have lo x : 1 ≤ B x := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have nz x := (zero_lt_one.trans_le (lo x)).ne'
  have dr j : Regular (d j) := hr.gcd _
  have Br : Regular B := (RegularOn.const _).add (RegularOn.sum fun j _ => (dr j).pow _)
  let b x : 𝓒 := ((B x)⁻¹ : 𝓡)
  let u j x := b x * d j x
  have br : Regular b := (Br.inv fun x _ => nz x).ofReal
  have ur j : Regular (u j) := br.mul (dr j).ofReal
  have id x : b x + ∑ i, u i x * d i x = 1 := by
    simp only [u, b, ← map_mul, ← map_sum, ← map_add, mul_assoc, ← sq,
      ← Finset.mul_sum, ← mul_one_add]
    exact (congrArg _ (inv_mul_cancel₀ (nz x))).trans (map_one _)
  have dp := zero_lt_one.trans hd
  -- On support, ‖B‖ ≥ D²; the same size parameter controls derivatives.
  have jet x (hx : a x ≠ 0) :
      JetBound (range v) b x D⁻¹ ∧ ∀ i, JetBound (range v) (u i) x D⁻¹ := by
    let M := √‖B x‖
    have ms : M ^ 2 = ‖B x‖ := Real.sq_sqrt (norm_nonneg _)
    have dl i : ‖d i x‖ ≤ M := by
      apply Real.le_sqrt (norm_nonneg _) (norm_nonneg _) |>.mpr
      rw [← norm_pow]
      apply norm_mono (sq_nonneg _)
      exact (Finset.single_le_sum (f := fun j => d j x ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    obtain ⟨k, hk⟩ := miss x hx
    have dm : D ≤ M := hk.trans (dl k)
    have mp := dp.trans_le dm
    have mm : M ≤ M ^ 2 := le_self_pow₀ (hd.le.trans dm) (by decide)
    have dj i : JetBound (range v) (d i) x M := by
      apply JetBound.of_dirDerivWithin ((dr i).atPoint) (dl i)
      rintro _ ⟨j, rfl⟩
      exact (higher x hx j i).mono dm
    have Bj : JetBound (range v) B x (M ^ 2) :=
      ((JetBound.const _).add (JetBound.sum (sq_nonneg M)
        (fun i _ => (dj i).pow 2))).mono
          (max_le (norm_one.trans_le (hd.le.trans (dm.trans mm))) le_rfl)
    have bj : JetBound (range v) b x (M ^ 2)⁻¹ := (Bj.inv (nz x) ms.le).ofReal
    refine ⟨bj.mono (inv_anti₀ dp (dm.trans mm)), fun i =>
      (bj.mul (dj i).ofReal).mono ?_⟩
    rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ mp.ne', mul_one]
    exact inv_anti₀ dp dm
  -- Extend the bounds to the closed support.
  have aj : ∀ x ∈ closure (Function.support a), JetBound (range v) a x (max 0 A) :=
    jetClosure ha fun x hx => (hj x hx).mono (le_max_right ..)
  exact ne (annihilate hr isClosed_closure
    (fun i => (hv i).mono (closure_minimal hs hc))
    (inv_nonneg.mpr dp.le) (inv_lt_one_of_one_lt₀ hd) br ur
    (jetClosure br fun x hx => (jet x hx).1)
    (fun x hx i => jetClosure (ur i) (fun y hy => (jet y hy).2 i) x hx)
    id ha subset_closure aj (le_max_left ..))

end CMeasure
end NearlyInternalMeasure

end

end OAI.Analysis.AsymptoticField
