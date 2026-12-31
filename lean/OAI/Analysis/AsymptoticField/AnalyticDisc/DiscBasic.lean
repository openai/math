module

public import OAI.Analysis.NormEstimates.ScopedInstances
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Basic
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Disc calculus

* Division and differentiation for Tate functions.
* `BDisc`: bounded analytic discs (open unit disc; Tate on every smaller
  closed disc). We assume an infinite residue field, and for open discs we
  use surjectivity of the norm. By exhausting the open disc by these
  smaller closed discs, division preserves `BDisc` with its bound.
* Consequently the Taylor coefficients (`dcoeff`, by iterated division)
  are bounded too, with geometric control of the remainders.
* This gives diagonal restriction and limit principles (`diag`, `affine`,
  `dominated`, `of_pointwise_limit`) all from the same interpolation trick:
  on each smaller closed disc we have polynomial approximation of degree
  controlled just by the bound and the error.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace AnalyticDisc

open Filter IsUltrametricDist
open scoped Topology FastNormed

namespace IsTate

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup E] [IsUltrametricDist E] [NormedSpace K E]
variable {f g : K → E} {x y : K} {B : ℝ}

/-! ## Division on the closed disc

To divide f(x)-f(y) by (x-y), divide first up to a small uniform error by
approximating f by a polynomial. The resulting quotients are Cauchy:
apply the lossless estimate `unscale` to their differences. Hence exact division.

Now continuity is immediate by boundedness of the quotient. So *it* is
also continuous, and we can identify it with `dslope f y`.
-/

private theorem approx_divide (hf : IsTate f) (hy : ‖y‖ ≤ 1) (hB : 0 < B) :
    ∃ g : K → E, IsTate g ∧ ∀ x, ‖x‖ ≤ 1 → ‖f x - f y - (x - y) • g x‖ ≤ B := by
  obtain ⟨n, _, hp, h⟩ := hf.translate hy _ hB
  obtain ⟨a, g, hg, rfl⟩ := (hp.mono (Nat.le_succ n)).succ
  refine ⟨fun x => g (x - y), hg.isTate.compose (id.sub (.const y)) (fun _ hx => um_sub hx hy),
    fun x hx => ?_⟩
  have e := um_sub (h _ (um_sub hx hy)) (h 0 (by simp))
  rw [sub_sub_sub_comm] at e
  simpa using e

variable [InfResidue K]

-- Division by (x-y) doesn't increase bounds: obvious on the boundary, then extrapolate.
private theorem unscale (hg : IsTate g) (hy : ‖y‖ ≤ 1)
    (h : ∀ x, ‖x‖ ≤ 1 → ‖(x - y) • g x‖ ≤ B) (hx : ‖x‖ ≤ 1) : ‖g x‖ ≤ B := by
  obtain ⟨u, hu, e⟩ := InfResidue.boundary hy
  exact hg.norm_le hu (fun i => by simpa [norm_smul, e] using h _ (hu.norm_le i)) hx

variable [CompleteSpace E]

private theorem divide (hf : IsTate f) (hy : ‖y‖ ≤ 1) :
    ∃ g : K → E, IsTate g ∧ ∀ x, ‖x‖ ≤ 1 → (x - y) • g x = f x - f y := by
  obtain ⟨ε, ha, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g hg e using fun n => hf.approx_divide hy (hp n)
  have lim (x) (hx : ‖x‖ ≤ 1) :=
    limit_of_le hz (u := (g · x)) fun {i j} hij =>
      ((hg j).sub (hg i)).unscale hy (fun t ht => by
        rw [smul_sub]
        exact um_trans (um_symm ((e j t ht).trans (ha.antitone hij))) (e i t ht)) hx
  refine ⟨fun x => limUnder atTop (g · x), of_approx (fun δ hd => ?_), fun x hx => ?_⟩
  · obtain ⟨n, hn⟩ := (hz.eventually (gt_mem_nhds hd)).exists
    exact ⟨_, hg n, fun x hx => ((lim x hx).2 n).trans hn.le⟩
  · exact tendsto_nhds_unique (tendsto_const_nhds.smul (lim x hx).1)
      (squeeze_norm_sub hz fun n => e n x hx)

private theorem continuousAt (hf : IsTate f) (hy : ‖y‖ ≤ 1) : ContinuousAt f y := by
  obtain ⟨g, hg, e⟩ := hf.divide hy
  obtain ⟨B, _, hB⟩ := hg.bound_on_unit
  refine continuousAt_of_locally_lipschitz zero_lt_one B fun x h => ?_
  have hx := um_pass ((dist_eq_norm x y) ▸ h.le) hy
  rw [dist_eq_norm, dist_eq_norm, ← e x hx, mul_comm]
  exact norm_smul_le_of_le le_rfl (hB x hx)

theorem dslope_tate (hf : IsTate f) (hy : ‖y‖ ≤ 1) : IsTate (dslope f y) := by
  obtain ⟨g, hg, e⟩ := hf.divide hy
  have eq {x} (hne : x ≠ y) (hx : ‖x‖ ≤ 1) : g x = slope f y x := by
    rw [slope_def_module, ← e x hx, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
  refine hg.congr fun x hx => ?_
  rcases eq_or_ne x y with rfl | ne
  · rw [dslope_same]
    symm
    refine (hasDerivAt_iff_tendsto_slope.mpr ?_).deriv
    refine (hg.continuousAt hx).continuousWithinAt.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x zero_lt_one)] with t ht htx
    exact eq ht (um_pass (mem_ball_iff_norm.mp htx).le hx)
  · rw [dslope_of_ne _ ne, eq ne hx]

theorem differentiableAt (hf : IsTate f) (hx : ‖x‖ ≤ 1) :
    DifferentiableAt K f x :=
  continuousAt_dslope_same.mp ((hf.dslope_tate hx).continuousAt hx)

theorem norm_dslope_le (hf : IsTate f)
    (hB : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ B) (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖dslope f y x‖ ≤ B :=
  (hf.dslope_tate hy).unscale hy (fun x hx => by
    rw [sub_smul_dslope]
    exact um_sub (hB x hx) (hB y hy)) hx

theorem norm_deriv_le (hf : IsTate f)
    (hB : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ B) (hx : ‖x‖ ≤ 1) : ‖deriv f x‖ ≤ B := by
  simpa using hf.norm_dslope_le hB hx hx

theorem norm_sub_le (hf : IsTate f)
    (hB : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ B) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖f x - f y‖ ≤ ‖x - y‖ * B := by
  rw [← sub_smul_dslope]
  exact norm_smul_le_of_le le_rfl (hf.norm_dslope_le hB hy hx)

theorem deriv (hf : IsTate f) : IsTate (deriv f) := by
  obtain ⟨B, hp, hB⟩ := hf.bound_on_unit
  refine of_approx fun ε he => ?_
  obtain ⟨t, ht, hε⟩ := NormedField.exists_norm_lt K (lt_min zero_lt_one (div_pos he hp))
  have h1 := hε.le.trans (min_le_left ..)
  refine ⟨_, (const t⁻¹).smul ((hf.translate h1).sub hf), fun x hx => ?_⟩
  have h := (hf.dslope_tate hx).norm_sub_le (fun _ => hf.norm_dslope_le hB hx) (um_add h1 hx) hx
  rw [add_sub_cancel_right] at h
  rw [← sub_smul_dslope, add_sub_cancel_right, inv_smul_smul₀ (norm_pos_iff.mp ht),
    ← dslope_same, norm_sub_rev]
  exact h.trans ((le_div_iff₀ hp).mp (hε.le.trans (min_le_right ..)))

end IsTate

/-! ## Bounded open discs: elementary properties -/

theorem NormSurj.normalize (K : Type*) [NormedField K] [NormSurj K]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
    {r : ℝ} (hr : 0 < r) (v : X) :
    ∃ (s : K) (w : X), v = s • w ∧ ‖s‖ = ‖v‖ / r ∧ ‖w‖ ≤ r := by
  rcases eq_or_ne v 0 with rfl | ne
  · exact ⟨0, 0, by simp, by simp, by simpa using hr.le⟩
  have hv := norm_pos_iff.mpr ne
  obtain ⟨s, hs⟩ := NormSurj.exists_eq (K := K) (div_pos hv hr)
  have hpos : 0 < ‖s‖ := hs.symm ▸ div_pos hv hr
  refine ⟨s, s⁻¹ • v, (smul_inv_smul₀ (norm_pos_iff.mp hpos) _).symm, hs, ?_⟩
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ hpos, hs, div_mul_cancel₀ _ hr.ne']

variable {K E F : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup E] [NormedSpace K E]
variable {A B : ℝ} {f g : K → E} {r x y : K}

namespace BDisc

theorem norm_rescale (hr : ‖r‖ < 1) (hx : ‖x‖ ≤ 1) : ‖r * x‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt hr

theorem norm_le_rescale (hf : BDisc f A) (hr : ‖r‖ < 1) :
    ∀ x, ‖x‖ ≤ 1 → ‖f (r * x)‖ ≤ A :=
  fun _ hx => hf.norm_le (norm_rescale hr hx)

theorem congr (hf : BDisc f A) (he : ∀ x, ‖x‖ < 1 → f x = g x) : BDisc g A :=
  ⟨fun hr => (hf.tate hr).congr fun _ hx => he _ (norm_rescale hr hx),
    fun hx => (he _ hx) ▸ hf.norm_le hx⟩

theorem const (c : E) : BDisc (fun _ : K => c) ‖c‖ :=
  ⟨fun _ => IsTate.const _, fun _ => le_rfl⟩

theorem id : BDisc (fun x : K => x) 1 :=
  ⟨fun {r} _ => (IsTate.const r).mul IsTate.id, fun hx => hx.le⟩

theorem neg (hf : BDisc f A) : BDisc (fun x => - f x) A :=
  ⟨fun hr => (hf.tate hr).neg, fun hx => (norm_neg _).trans_le (hf.norm_le hx)⟩

theorem add [IsUltrametricDist E] (hf : BDisc f A) (hg : BDisc g B) :
    BDisc (fun x => f x + g x) (max A B) :=
  ⟨fun hr => (hf.tate hr).add (hg.tate hr),
    fun hx => um_add' (hf.norm_le hx) (hg.norm_le hx)⟩

theorem sub [IsUltrametricDist E] (hf : BDisc f A) (hg : BDisc g B) :
    BDisc (fun x => f x - g x) (max A B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul {a : K → K} (ha : BDisc a A) (hf : BDisc f B) :
    BDisc (fun x => a x • f x) (A * B) :=
  ⟨fun hr => (ha.tate hr).smul (hf.tate hr),
    fun hx => (norm_smul _ _).trans_le
      (mul_le_mul (ha.norm_le hx) (hf.norm_le hx) (norm_nonneg _) ha.nonneg)⟩

theorem const_smul (hf : BDisc f A) (a : K) : BDisc (fun x => a • f x) (‖a‖ * A) :=
  (const _).smul hf

theorem mul {a b : K → K} (ha : BDisc a A) (hb : BDisc b B) :
    BDisc (fun x => a x * b x) (A * B) :=
  ha.smul hb

theorem const' {c : E} (h : ‖c‖ ≤ A) : BDisc (fun _ : K => c) A :=
  (const _).weaken h

section
variable [IsUltrametricDist E] {ι : Type*}

theorem add_same (hf : BDisc f A) (hg : BDisc g A) :
    BDisc (fun z => f z + g z) A :=
  (hf.add hg).weaken (max_le le_rfl le_rfl)

theorem sub_same (hf : BDisc f A) (hg : BDisc g A) :
    BDisc (fun z => f z - g z) A :=
  (hf.sub hg).weaken (max_le le_rfl le_rfl)

theorem sum {f : ι → K → E} {s : Finset ι} (ha : 0 ≤ A) (h : ∀ i ∈ s, BDisc (f i) A) :
    BDisc (fun z => ∑ i ∈ s, f i z) A := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction f (fun g => BDisc g A) (fun _ _ => add_same)
    (const' (c := (0 : E)) (by simpa using ha)) h

end

section
variable [NormedAddCommGroup F] [NormedSpace K F]

theorem linear (hf : BDisc f A) (L : E →ₗ[K] F) (hB : 0 ≤ B)
    (hL : ∀ x, ‖L x‖ ≤ B * ‖x‖) : BDisc (fun z => L (f z)) (B * A) :=
  ⟨fun hr => (hf.tate hr).comp_left (L.mkContinuous B hL), fun hz =>
    (hL _).trans (mul_le_mul_of_nonneg_left (hf.norm_le hz) hB)⟩

theorem contract (hf : BDisc f A) (L : E →ₗ[K] F)
    (hL : ∀ x, ‖L x‖ ≤ ‖x‖) : BDisc (fun z => L (f z)) A :=
  (hf.linear L zero_le_one (fun x => by rw [one_mul]; exact hL _)).weaken (one_mul _).le

theorem fst {f : K → E × F} (hf : BDisc f A) : BDisc (fun z => (f z).1) A :=
  hf.contract (LinearMap.fst ..) fun _ => le_max_left ..

theorem snd {f : K → E × F} (hf : BDisc f A) : BDisc (fun z => (f z).2) A :=
  hf.contract (LinearMap.snd ..) fun _ => le_max_right ..

theorem map (hf : BDisc f A) (L : E →L[K] F) : BDisc (fun x => L (f x)) (‖L‖ * A) :=
  hf.linear L.toLinearMap (norm_nonneg _) L.le_opNorm

theorem prod {g : K → F} (hf : BDisc f A) (hg : BDisc g A) :
    BDisc (fun z => (f z, g z)) A :=
  ⟨fun hr => (hf.tate hr).prodMk (hg.tate hr),
    fun hx => max_le (hf.norm_le hx) (hg.norm_le hx)⟩

variable {ι : Type*} [Fintype ι]
variable {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)] {p : K → ∀ i, X i}

theorem apply (hp : BDisc p A) (i : ι) : BDisc (fun z => p z i) A :=
  hp.contract (LinearMap.proj i) fun _ => norm_le_pi_norm _ i

theorem pi (ha : 0 ≤ A) (h : ∀ i, BDisc (fun z => p z i) A) : BDisc p A :=
  ⟨fun hr => IsTate.pi fun i => (h i).tate hr,
    fun hx => (pi_norm_le_iff_of_nonneg ha).mpr fun i => (h i).norm_le hx⟩

end

theorem of_approx (h : ∀ ε > 0, ∃ g, BDisc g A ∧ ∀ x, ‖x‖ < 1 → ‖f x - g x‖ ≤ ε) :
    BDisc f A := by
  constructor
  · intro r hr
    refine IsTate.of_approx fun ε he => ?_
    obtain ⟨g, hg, fg⟩ := h ε he
    exact ⟨_, hg.tate hr, fun _ hx => fg _ (norm_rescale hr hx)⟩
  · intro x hx
    refine le_of_forall_gt_imp_ge_of_dense fun ε he => ?_
    obtain ⟨g, hg, fg⟩ := h _ (sub_pos.mpr he)
    exact (norm_le_norm_sub_add ..).trans
      ((add_le_add (fg x hx) (hg.norm_le hx)).trans_eq (sub_add_cancel ..))

end BDisc

/-! ## Division on the open disc -/

theorem dslope_rescale (f : K → E) (a x y : K) :
    dslope (fun z => f (a * z)) y x = a • dslope f (a * y) (a * x) := by
  obtain rfl | h := eq_or_ne x y
  · rw [dslope_same, dslope_same, deriv_comp_mul_left]
  · rw [← smul_right_inj (sub_ne_zero.mpr h), sub_smul_dslope,
      smul_smul, mul_comm (x - y), mul_sub, sub_smul_dslope]

namespace BDisc

variable [NormSurj K]

private theorem of_scaled (hy : ‖y‖ < 1)
    (h : ∀ r : K, ‖r‖ < 1 → r ≠ 0 → ‖y / r‖ ≤ 1 →
      IsTate (fun t => r • f (r * t)) ∧ ∀ t, ‖t‖ ≤ 1 → ‖r • f (r * t)‖ ≤ A) :
    BDisc f A := by
  have ev {x : K} (hx : ‖x‖ < 1) :
      ∀ᶠ s : ℝ in 𝓝[<] 1, IsTate (fun t => f (x * t)) ∧ s * ‖f x‖ ≤ A := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx),
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hy)] with s hs xs ys
    have hp := (norm_nonneg _).trans_lt xs
    obtain ⟨r, rfl⟩ := NormSurj.exists_eq (K := K) hp
    have nr := norm_pos_iff.mp hp
    obtain ⟨ht, hb⟩ := h r hs nr (by rw [norm_div, div_le_one hp]; exact ys.le)
    have hxr : ‖x / r‖ ≤ 1 := by rw [norm_div, div_le_one hp]; exact xs.le
    constructor
    · simpa only [← mul_assoc, mul_div_cancel₀ _ nr, inv_smul_smul₀ nr] using
        (IsTate.const (K := K) r⁻¹).smul (ht.compose ((IsTate.const (x / r)).mul IsTate.id)
          (fun _ ht => um_mul_left hxr ht))
    · simpa only [mul_div_cancel₀ _ nr, norm_smul] using hb _ hxr
  refine ⟨fun hx => (ev hx).exists.choose_spec.1, fun {x} hx => ?_⟩
  rw [← one_mul ‖f x‖]
  exact le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _))
    ((ev hx).mono fun _ => And.right)

theorem exists_larger (hx : ‖x‖ < 1) :
    ∃ r : K, ‖r‖ < 1 ∧ r ≠ 0 ∧ ‖x / r‖ < 1 := by
  obtain ⟨t, ht, ht'⟩ := exists_between hx
  have hp := (norm_nonneg _).trans_lt ht
  obtain ⟨r, rfl⟩ := NormSurj.exists_eq (K := K) hp
  exact ⟨r, ht', norm_pos_iff.mp hp, by rwa [norm_div, div_lt_one hp]⟩

variable [IsUltrametricDist K] [IsUltrametricDist E] [InfResidue K] [CompleteSpace E]

theorem dslope_disc (hf : BDisc f A) (hy : ‖y‖ < 1) : BDisc (dslope f y) A := by
  refine of_scaled hy fun r hr nr hyr => ?_
  rw [← mul_div_cancel₀ y nr]
  simp only [← dslope_rescale]
  exact ⟨(hf.tate hr).dslope_tate hyr,
    fun _ => (hf.tate hr).norm_dslope_le (hf.norm_le_rescale hr) hyr⟩

theorem deriv_disc (hf : BDisc f A) : BDisc (deriv f) A := by
  refine of_scaled (y := 0) (by simp) fun r hr _ _ => ?_
  simp only [← deriv_comp_mul_left]
  exact ⟨(hf.tate hr).deriv, fun _ => (hf.tate hr).norm_deriv_le (hf.norm_le_rescale hr)⟩

theorem norm_deriv_le (hf : BDisc f A) (hx : ‖x‖ < 1) : ‖deriv f x‖ ≤ A :=
  hf.deriv_disc.norm_le hx

theorem norm_sub_le (hf : BDisc f A) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖f x - f y‖ ≤ ‖x - y‖ * A := by
  rw [← sub_smul_dslope]
  exact norm_smul_le_of_le le_rfl ((hf.dslope_disc hy).norm_le hx)

theorem norm_sub_sub_deriv_le (hf : BDisc f A) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖f x - f y - (x - y) • deriv f y‖ ≤ ‖x - y‖ ^ 2 * A := by
  rw [← sub_smul_dslope, ← smul_sub, ← dslope_same, sq, mul_assoc]
  exact norm_smul_le_of_le le_rfl ((hf.dslope_disc hy).norm_sub_le hx hy)

variable (K) in
/-- To bound a difference at fraction r of the budget, it suffices
(for r < 1) to put the line from y through x on a disc, normalizing
the separation to r. -/
theorem line_bound {X : Type*} [AddCommGroup X] [Module K X]
    (f : X → E) {x y : X} {r : ℝ} (hr : 0 < r) (hx : ‖f x‖ ≤ A) (hy : ‖f y‖ ≤ A)
    (line : ∀ z : K, ‖z‖ = r → ‖z‖ < 1 →
      BDisc (fun t : K => f (y + t • (z⁻¹ • (x - y)))) A) :
    ‖f x - f y‖ ≤ r * A := by
  rcases lt_or_ge r 1 with h | h
  · obtain ⟨z, rfl⟩ := NormSurj.exists_eq (K := K) hr
    simpa [smul_inv_smul₀ (norm_pos_iff.mp hr)] using
      (line z rfl h).norm_sub_le h (y := 0) (by simp)
  · exact (um_sub hx hy).trans (le_mul_of_one_le_left ((norm_nonneg _).trans hx) h)

theorem differentiableAt_of_tate
    (hf : ∀ {r : K}, ‖r‖ < 1 → IsTate (fun z => f (r * z)))
    (hx : ‖x‖ < 1) :
    DifferentiableAt K f x := by
  obtain ⟨r, hr, ne, hxr⟩ := exists_larger hx
  simpa only [Function.comp_def, mul_div_cancel₀ _ ne] using
    ((hf hr).differentiableAt hxr.le).comp x (f := fun u => u / r)
      ((hasDerivAt_id' x).div_const r).differentiableAt

theorem differentiableAt (hf : BDisc f A) (hx : ‖x‖ < 1) : DifferentiableAt K f x :=
  differentiableAt_of_tate hf.tate hx

end BDisc

/-! ## Coefficients and remainders -/

namespace Tate

/-- Subtract the value at zero and divide by x. -/
abbrev shift (f : K → E) := dslope f 0

end Tate

/-- Taylor coefficient at zero via iterated divided differences.
No division by factorials needed even in positive characteristic. -/
def dcoeff (f : K → E) (n : ℕ) : E :=
  (fun g => dslope g 0)^[n] f 0

theorem dcoeff_zero (f : K → E) : dcoeff f 0 = f 0 := rfl

theorem dcoeff_succ (f : K → E) (n : ℕ) : dcoeff f (n + 1) = dcoeff (dslope f 0) n := rfl

theorem smul_dslope_zero (f : K → E) (x : K) : x • dslope f 0 x = f x - f 0 := by
  simpa only [sub_zero] using sub_smul_dslope f 0 x

theorem Tate.remainder (f : K → E) (n : ℕ) (x : K) :
    f x - ∑ i ∈ Finset.range n, x ^ i • dcoeff f i = x ^ n • shift^[n] f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, pow_succ, mul_smul,
      Function.iterate_succ_apply', shift, smul_dslope_zero, smul_sub]
    rfl

variable [IsUltrametricDist K] [IsUltrametricDist E]
  [InfResidue K] [CompleteSpace E]

theorem IsTate.shift (hf : IsTate f) : IsTate (Tate.shift f) :=
  hf.dslope_tate (by simp)

namespace BDisc
variable [NormSurj K]

theorem dslope_zero (hf : BDisc f A) : BDisc (dslope f 0) A :=
  hf.dslope_disc (by simp)

theorem iter_shift (hf : BDisc f A) (n : ℕ) : BDisc (Tate.shift^[n] f) A := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.dslope_zero

theorem norm_dcoeff_le (hf : BDisc f A) (n : ℕ) : ‖dcoeff f n‖ ≤ A :=
  (hf.iter_shift n).norm_zero_le

theorem remainder_le (hf : BDisc f A) (n : ℕ) (hx : ‖x‖ < 1) :
    ‖f x - ∑ i ∈ Finset.range n, x ^ i • dcoeff f i‖ ≤ ‖x‖ ^ n * A := by
  rw [Tate.remainder, ← norm_pow]
  exact norm_smul_le_of_le le_rfl ((hf.iter_shift n).norm_le hx)

/-! ## Uniform approximation and applications -/

theorem approx_rescale (hf : BDisc f A) (hr : ‖r‖ < 1) (n : ℕ) :
    TateApprox n (‖r‖ ^ n * A) (fun x => f (r * x)) :=
  ⟨_, PolyFn.rescale ⟨dcoeff f, rfl⟩ r, fun _ hx =>
    (hf.remainder_le n (norm_rescale hr hx)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (um_mul_right le_rfl hx) n) hf.nonneg)⟩

theorem uniform_approx (hr : ‖r‖ < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∀ f : K → E, BDisc f A → TateApprox n ε (fun x => f (r * x)) := by
  have lim : Tendsto (fun n : ℕ => ‖r‖ ^ n * A) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hr).mul_const A
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds he)).exists
  exact ⟨n, fun _ hf => (hf.approx_rescale hr n).mono le_rfl hn.le⟩

theorem diag {g : K → K → E}
    (h₁ : ∀ y, ‖y‖ < 1 → BDisc (fun x => g x y) A)
    (h₂ : ∀ x, ‖x‖ < 1 → BDisc (g x) A) :
    BDisc (fun x => g x x) A := by
  refine ⟨fun {r} hr => ?_, fun hx => (h₂ _ hx).norm_le hx⟩
  refine IsTate.of_approx fun ε he => ?_
  obtain ⟨n, hn⟩ := uniform_approx (E := E) (A := A) hr he
  obtain ⟨u, hu⟩ := InfResidue.fin K n
  refine ⟨fun x => ∑ i, Tate.cardinal u i x • g (r * u i) (r * x),
    IsTate.sum (fun i _ => ?_), fun x hx => ?_⟩
  · exact (Tate.poly_cardinal _ _).isTate.smul
      ((h₂ _ (norm_rescale hr (hu.norm_le i))).tate hr)
  · exact (hn _ (h₁ _ (norm_rescale hr hx))).interpolate hu hx

variable [NormedAddCommGroup F] [NormedSpace K F]

/-- Affine-combination control implies analyticity: interpolate on fixed
samples uniformly in the family, with the same coefficients. -/
theorem affine {ι : Type*} {f : ι → K → E} {g : K → F} {c : ℝ}
    (hf : ∀ i, BDisc (f i) A) (hc : 0 ≤ c)
    (h : ∀ n (y : Fin n → K), (∀ j, ‖y j‖ < 1) →
      ∀ (a : Fin n → K), (∑ j, a j) = 0 → ∀ b, 0 ≤ b → (∀ i, ‖∑ j, a j • f i (y j)‖ ≤ b) →
      ‖∑ j, a j • g (y j)‖ ≤ c * b)
    {r : K} (hr : ‖r‖ < 1) :
    IsTate (fun x => g (r * x)) := by
  intro ε he
  have hc' : 0 < c + 1 := by positivity
  have hp := div_pos he hc'
  obtain ⟨d, hd⟩ := uniform_approx (E := E) (A := A) hr hp
  let n := d + 1
  obtain ⟨u, hu⟩ := InfResidue.fin K n
  refine ⟨n, _, Tate.poly_interp u (fun j => g (r * u j)), fun x hx => ?_⟩
  have one : ∑ j, Tate.cardinal u j x = 1 := by
    simpa using Tate.cardinal_moment hu.injective x (0 : Fin n)
  have est := h (n + 1) (Fin.cons (r * x) (fun j => r * u j))
    (Fin.cases (norm_rescale hr hx) (fun j => norm_rescale hr (hu.norm_le j)))
    (Fin.cons 1 fun j => -Tate.cardinal u j x) (by
      simp [Fin.sum_univ_succ, one]) _ hp.le
  simp only [Fin.sum_univ_succ, Fin.cons_zero, one_smul, Fin.cons_succ, neg_smul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg] at est
  exact (est (fun i => ((hd _ (hf i)).mono (Nat.le_succ d) le_rfl).interpolate hu hx)).trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le).trans
      (mul_div_cancel₀ ε hc'.ne').le)

/-- Transfer a family of discs by linear domination:
compare every finite linear combination of values against the corresponding
combinations for the input family. Allow empty index set; to transfer even a
vacuous negative bound require the domination hypothesis down to `min 0 A`. -/
theorem dominated {ι : Type*} {f : ι → K → E} {g : K → F} {c : ℝ}
    (hf : ∀ i, BDisc (f i) A) (hc : 0 ≤ c)
    (h : ∀ n (y : Fin n → K), (∀ j, ‖y j‖ < 1) →
      ∀ (a : Fin n → K) b, min 0 A ≤ b → (∀ i, ‖∑ j, a j • f i (y j)‖ ≤ b) →
      ‖∑ j, a j • g (y j)‖ ≤ c * b) :
    BDisc g (c * A) where
  norm_le {x} hx := by
    simpa using h 1 (fun _ => x) (fun _ => hx) (fun _ => 1) A (min_le_right ..)
      (fun i => by simpa using (hf i).norm_le hx)
  tate hr := affine hf hc
    (fun n y hy a _ b hb => h n y hy a b ((min_le_left ..).trans hb)) hr

/-- Averages of uniformly bounded families preserve disc bounds. The averaging
operator may be an arbitrary linear map provided it is bounded in sup norm. -/
theorem via_linear {ι : Type*}
    {p : K → ι → E} (ha : 0 ≤ A) (h : ∀ i, BDisc (fun z => p z i) A)
    (L : (ι → E) →ₗ[K] F) (hb : 0 < B)
    (hL : ∀ f t, 0 ≤ t → (∀ i, ‖f i‖ ≤ t) → ‖L f‖ ≤ B * t) :
    BDisc (fun z => L (p z)) (B * A) := by
  refine dominated h hb.le ?_
  intro n y _ a b he hy
  simp only [← map_smul, ← map_sum]
  refine hL _ _ (by simpa only [min_eq_left ha] using he) fun i => ?_
  simpa only [Finset.sum_apply, Pi.smul_apply] using hy i

theorem of_pointwise_limit {ι : Type*} {l : Filter ι} [NeBot l] {F : ι → K → E}
    (hF : ∀ᶠ i in l, BDisc (F i) A)
    (hl : ∀ x, ‖x‖ < 1 → Tendsto (fun i => F i x) l (𝓝 (f x))) :
    BDisc f A := by
  rw [← one_mul A]
  refine dominated (fun i : {i // BDisc (F i) A} => i.2) zero_le_one ?_
  intro n y hy a b _ h
  rw [one_mul]
  have lim := tendsto_finsetSum Finset.univ fun j _ => (hl _ (hy j)).const_smul (a j)
  exact le_of_tendsto lim.norm (hF.mono fun i hi => h ⟨i, hi⟩)

/-- Recognition by a norming family of linear projections. -/
theorem of_family {ι : Type*} (L : ι → F →ₗ[K] E) {c : ℝ} (hc : 0 < c)
    (hL : ∀ y, ∀ B : ℝ, 0 ≤ B → (∀ i, ‖L i y‖ ≤ B) → ‖y‖ ≤ B / c)
    (ha : 0 ≤ A) {f : K → F}
    (hf : ∀ i, BDisc (fun x => L i (f x)) A) :
    BDisc f (A / c) := by
  rw [div_eq_inv_mul]
  refine dominated hf (inv_nonneg.mpr hc.le) ?_
  intro n y _ a b hb h
  rw [← div_eq_inv_mul]
  refine hL _ _ (by simpa only [min_eq_left ha] using hb) fun i => ?_
  simpa only [map_sum, map_smul] using h i

theorem clm_of_ball {f : K → F →L[K] E} {r : ℝ} (hr : 0 < r)
    (hf : ∀ v, ‖v‖ ≤ r → BDisc (fun x => f x v) A) :
    BDisc f (A / r) := by
  let L (v : {v : F // ‖v‖ ≤ r}) := (ContinuousLinearMap.apply K E v.val).toLinearMap
  refine of_family L hr ?_ (hf 0 (by simpa using hr.le)).nonneg (fun v => hf _ v.property)
  intro T B hb h
  refine T.opNorm_le_bound (div_nonneg hb hr.le) fun v => ?_
  obtain ⟨s, w, rfl, hs, hw⟩ := NormSurj.normalize K hr v
  have hTw : ‖T w‖ ≤ B := h ⟨w, hw⟩
  rw [map_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left hTw (norm_nonneg _)).trans
    (by rw [hs, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm B])

end BDisc

omit [IsUltrametricDist K] [InfResidue K] in
instance {E F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace K F]
    [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] :
    IsUltrametricDist (F →L[K] E) := by
  refine isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
    (x + y).opNorm_le_bound (le_max_of_le_left (norm_nonneg _)) fun v => ?_
  exact um_add
    ((x.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))
    ((y.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))

end AnalyticDisc

end

end OAI.Analysis.AsymptoticField
