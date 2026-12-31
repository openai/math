module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Families of analytic discs

Operations on open discs: change of radius; composition; pointwise
sequential limits; detection by a norming family of projections;
geometric series and reciprocals.

Two key principles are `Disc.of_tendsto`/`RigOn.of_tendsto` and
`Disc.of_family`/`disc_iff_family`. Both are pointwise criteria —
no uniform bounds on the disc are needed. The strong uniformity
required in each proof comes from the uncountable residue field:
interpolate from an infinite set of nodes with common bounds.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section

namespace AnalyticDisc
open Set Filter Topology

/-! ## Bounded discs and rescaling -/

section
variable [Scale] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : 𝓡 → E} {g : 𝓡 → 𝓡} {A : ℝ}

theorem BDisc.disc (hf : BDisc f A) : Disc f :=
  fun _ hr => hf.tate hr

theorem Disc.bdisc (hf : Disc f) (hb : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ A) : BDisc f A :=
  ⟨fun hr => hf _ hr, fun hz => hb _ hz⟩

namespace Disc

variable {r : 𝓡}

lemma scale_any (hf : Disc f) (hr : ‖r‖ ≤ 1) : Disc (fun z => f (r * z)) := by
  intro s hs
  simpa only [mul_assoc] using hf (r * s) (by rw [mul_comm]; exact BDisc.norm_rescale hs hr)

lemma local_bound (hf : Disc f) (hr : ‖r‖ < 1) :
    ∃ C, BDisc (fun z => f (r * z)) C := by
  obtain ⟨C, _, h⟩ := (hf r hr).bound_on_unit
  exact ⟨C, (hf.scale_any hr.le).bdisc fun _ hx => h _ hx.le⟩

lemma of_radius (h : ∀ r, ‖r‖ < 1 → Disc (fun z => f (r * z))) : Disc f := by
  intro r hr
  obtain ⟨t, ht, ne, hrt⟩ := BDisc.exists_larger hr
  simpa only [← mul_assoc, mul_div_cancel₀ _ ne] using h t ht _ hrt

lemma of_local_bound (h : ∀ r, ‖r‖ < 1 → ∃ A, BDisc (fun z => f (r * z)) A) : Disc f :=
  of_radius fun r hr => (h r hr).choose_spec.disc

end Disc

section
variable
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y] [CompleteSpace Y]

theorem Disc.norm_sub_zero_le {f : 𝓡 → Y} (hf : Disc f) {r : ℝ}
    (hm : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ r)
    {z : 𝓡} (hz : ‖z‖ < 1) :
    ‖f z - f 0‖ ≤ ‖z‖ * r := by
  simpa using (hf.bdisc hm).norm_sub_le hz (y := 0) (by simp)
end

theorem Disc.compose_open
    (hf : Disc f) (hg : Disc g) (hb : ∀ z, ‖z‖ < 1 → ‖g z‖ < 1) :
    Disc (fun z => f (g z)) := by
  intro r hr
  obtain ⟨R, ha, hR⟩ := exists_between (max_lt hr (hb 0 (by simp)))
  have hs : 0 < R := lt_of_le_of_lt (by positivity) ha
  obtain ⟨s, rfl⟩ := NormSurj.exists_eq (K := 𝓡) hs
  have bd z (hz : ‖z‖ ≤ 1) : ‖s⁻¹ * g (r * z)‖ ≤ 1 := by
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hs, mul_one]
    have hz' : ‖r * z‖ ≤ ‖r‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hz
    obtain ⟨hr', hg0⟩ := max_le_iff.mp ha.le
    rw [← sub_add_cancel (g (r * z)) (g 0)]
    refine um_add (le_trans ?_ hr') hg0
    exact (hg.norm_sub_zero_le (fun _ h => (hb _ h).le) (BDisc.norm_rescale hr hz)).trans
      (by simpa using hz')
  refine ((hf s hR).compose ((IsTate.const s⁻¹).mul (hg r hr)) bd).congr ?_
  intro z _
  simp [mul_inv_cancel_left₀ (norm_pos_iff.mp hs)]

end

/-! ## Pigeonhole uniformity -/

private lemma UnitNodes.select {K ι : Type*} [NontriviallyNormedField K] [Uncountable ι]
    {u : ι → K} (hu : UnitNodes u) (p : ℕ → K → Prop)
    (h : ∀ z, ‖z‖ ≤ 1 → ∃ n, p n z) :
    ∃ n, ∃ v : ℕ → K, UnitNodes v ∧ ∀ i, p n (v i) := by
  have : ∃ n, {i | p n (u i)}.Infinite := by
    by_contra! hg
    apply Set.not_countable_univ (α := ι)
    exact (countable_iUnion fun n => (hg n).countable).mono
      (fun i _ => mem_iUnion.mpr (h _ (hu.norm_le i)))
  obtain ⟨n, hn⟩ := this
  let e := hn.natEmbedding _
  exact ⟨n, _, hu.comp (Subtype.val_injective.comp e.injective), fun i => (e i).property⟩

section Family
variable [Scale] {ι E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable [NormedAddCommGroup F] [NormedSpace 𝓡 F] [IsUltrametricDist F]

theorem Disc.uniform_bound {f : ι → 𝓡 → F} (hf : ∀ i, Disc (f i))
    (hb : ∀ z, ‖z‖ < 1 → ∃ A, ∀ i, ‖f i z‖ ≤ A)
    {r : 𝓡} (hr : ‖r‖ < 1) :
    ∃ A, 0 ≤ A ∧ ∀ i, BDisc (fun z => f i (r * z)) A := by
  obtain ⟨n, v, hv, h⟩ := unitNodes_fixed.select (fun n z => ∀ i, ‖f i (r * z)‖ ≤ n) (by
    intro z hz
    obtain ⟨A, hA⟩ := hb _ (BDisc.norm_rescale hr hz)
    obtain ⟨n, hn⟩ := exists_nat_gt A
    exact ⟨n, fun i => (hA i).trans hn.le⟩)
  exact ⟨n, Nat.cast_nonneg _, fun i => ((hf i).scale_any hr.le).bdisc fun _ hz =>
    (hf i r hr).norm_le hv (fun j => h j i) hz.le⟩

/-! Recognition by a norming family -/

variable [CompleteSpace F]

theorem Disc.of_family (L : ι → E →ₗ[𝓡] F) {c : ℝ} (hc : 0 < c)
    (hL : ∀ y, ∀ B : ℝ, 0 ≤ B → (∀ i, ‖L i y‖ ≤ B) → ‖y‖ ≤ B / c)
    {f : 𝓡 → E} (hf : ∀ i, Disc (fun z => L i (f z)))
    (hb : ∀ z, ‖z‖ < 1 → ∃ A, ∀ i, ‖L i (f z)‖ ≤ A) :
    Disc f := by
  refine Disc.of_local_bound (fun r hr => ?_)
  obtain ⟨A, ha, hA⟩ := Disc.uniform_bound hf hb hr
  exact ⟨_, BDisc.of_family L hc hL ha hA⟩

/-- Weak detection by a family whose sup norm equals the original norm. -/
theorem disc_iff_family {f : 𝓡 → E} (L : ι → E →L[𝓡] F)
    (hL : ∀ (y : E) (B : ℝ), ‖y‖ ≤ B ↔ ∀ i, ‖L i y‖ ≤ B) :
    Disc f ↔ ∀ i, Disc (fun z => L i (f z)) := by
  refine ⟨fun h i => h.map (L i), fun h => ?_⟩
  exact Disc.of_family (fun i => (L i).toLinearMap) one_pos
    (fun y B _ hb => by rw [div_one]; exact (hL y B).mpr hb) h
    (fun z _ => ⟨‖f z‖, (hL _ _).mp le_rfl⟩)

/-- Detection on a subspace by a bounded linear map that controls the norm there.
No closedness of the subspace needed. -/
lemma Disc.lift_of_detect {f : 𝓡 → E} (D : Submodule 𝓡 E)
    (hmem : ∀ z, ‖z‖ < 1 → f z ∈ D)
    (L : E →L[𝓡] F) {C : ℝ} (hc : 0 < C)
    (bound : ∀ x ∈ D, ‖x‖ ≤ ‖L x‖ * C)
    (hf : Disc (fun z => L (f z))) :
    ∃ p : 𝓡 → D, Disc p ∧ ∀ z, ‖z‖ < 1 → D.subtypeL (p z) = f z := by
  let p (z : 𝓡) : D := if hz : ‖z‖ < 1 then ⟨f z, hmem z hz⟩ else 0
  have cast (z) (hz : ‖z‖ < 1) : D.subtypeL (p z) = f z := by simp [p, hz]
  refine ⟨p, Disc.of_family (fun _ : Unit => (L.comp D.subtypeL).toLinearMap)
    (inv_pos.mpr hc) ?_ ?_ (fun _ _ => ⟨_, fun _ => le_rfl⟩), cast⟩
  · intro x B _ hb
    rw [div_inv_eq_mul]
    exact (bound x x.property).trans (mul_le_mul_of_nonneg_right (hb ()) hc.le)
  · exact fun _ => hf.congr (fun z hz => congrArg L (cast z hz).symm)

end Family

/-! ## Sequential limits -/

section
variable {K X ι : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] [Uncountable ι]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    {u : ι → K} (hu : UnitNodes u)
    {f : ℕ → K → X} {g : K → X}
    (hf : ∀ n, IsTate (f n))
    (h : ∀ z, ‖z‖ ≤ 1 → Tendsto (fun n => f n z) atTop (𝓝 (g z)))

include hu hf h

/-- Pointwise sequential convergence for Tate functions over a field with
uncountable residue field implies uniform convergence. For each accuracy,
interpolate from an infinite family of points with a common Cauchy modulus. -/
theorem IsTate.uniform_of_pointwise :
    TendstoUniformlyOn f g atTop {z | ‖z‖ ≤ 1} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hd => ?_
  obtain ⟨ε, he, hed⟩ := exists_between hd
  obtain ⟨N, v, hv, hN⟩ := hu.select
    (fun N z => ∀ n ≥ N, ∀ m ≥ N, ‖f n z - f m z‖ < ε) fun z hz => by
      simp only [← dist_eq_norm]
      exact Metric.cauchySeq_iff.mp (h z hz).cauchySeq ε he
  filter_upwards [eventually_ge_atTop N] with m hm z hz
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (le_of_tendsto (((h z hz).sub tendsto_const_nhds).norm)
    ((eventually_ge_atTop N).mono fun n hn => ?_)) hed
  exact ((hf n).sub (hf m)).norm_le hv (fun i => (hN i n hn m hm).le) hz

/-- Tate functions over a field with uncountable residue field are closed under
pointwise sequential limits. -/
theorem IsTate.of_pointwise : IsTate g := by
  refine .of_approx fun ε he => ?_
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp
    (IsTate.uniform_of_pointwise hu hf h)) ε he).exists
  exact ⟨_, hf n, fun z hz => by rw [← dist_eq_norm]; exact (hn _ hz).le⟩

end

section Limit
variable [Scale]
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y]
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]

theorem Disc.of_tendsto {f : ι → 𝓡 → Y} {g : 𝓡 → Y}
    (hf : ∀ n, Disc (f n))
    (h : ∀ z, ‖z‖ < 1 → Tendsto (fun n => f n z) l (𝓝 (g z))) :
    Disc g := by
  obtain ⟨v, hv⟩ := exists_seq_tendsto l
  intro r hr
  refine IsTate.of_pointwise unitNodes_fixed (fun n => hf (v n) r hr) (fun z hz => ?_)
  exact (h _ (BDisc.norm_rescale hr hz)).comp hv

theorem RigOn.of_tendsto {s : Set X} {f : ι → X → Y} {g : X → Y}
    (hf : ∀ n, RigOn (f n) s)
    (h : ∀ x ∈ s, Tendsto (fun n => f n x) l (𝓝 (g x))) :
    RigOn g s :=
  fun _ hp hm => Disc.of_tendsto (fun n => hf n hp hm) (fun z hz => h _ (hm z hz))

theorem Disc.tsum [Countable ι] {f : ι → 𝓡 → Y}
    (hf : ∀ n, Disc (f n))
    (h : ∀ z, ‖z‖ < 1 → Summable (fun n => f n z)) :
    Disc (fun z => ∑' n, f n z) :=
  Disc.of_tendsto (l := atTop) (fun s => Disc.sum s (fun n _ => hf n))
    (fun z hz => (h z hz).hasSum)

theorem RigOn.tsum [Countable ι] {s : Set X} {f : ι → X → Y}
    (hf : ∀ n, RigOn (f n) s)
    (h : ∀ x ∈ s, Summable (fun n => f n x)) :
    RigOn (fun x => ∑' n, f n x) s :=
  fun _ hp hm => Disc.tsum (fun n => hf n hp hm) (fun z hz => h _ (hm z hz))

end Limit

/-! ## Inversion

Near the unit (e.g. `2Y` for area-coordinate `Y`).
-/

section

variable {R : Type*} [NormedRing R] [CompleteSpace R] {x y : R}

theorem hasSum_inverse (h : ‖x - 1‖ < 1) : HasSum (fun n : ℕ => (1 - x) ^ n) (Ring.inverse x) := by
  rw [norm_sub_rev] at h
  simpa using hasSum_geom_series_inverse (1 - x) h

theorem near_unit (h : ‖x - 1‖ < 1) : IsUnit x := by
  rw [norm_sub_rev] at h
  simpa using isUnit_one_sub_of_norm_lt_one h

/-- Propagate a closed subring property to the inverse of a near-unit. -/
theorem inverse_induction {P : R → Prop} (h : ‖x - 1‖ < 1)
    (hx : P x) (hc : IsClosed {a | P a}) (hone : P 1)
    (hs : ∀ ⦃a b⦄, P a → P b → P (a - b))
    (hm : ∀ ⦃a b⦄, P a → P b → P (a * b)) :
    P (Ring.inverse x) := by
  have hzero : P 0 := by simpa using hs hone hone
  have hp (n : ℕ) : P ((1 - x) ^ n) := by
    induction n with
    | zero => simpa
    | succ _ ih => rw [pow_succ]; exact hm ih (hs hone hx)
  refine hc.mem_of_tendsto (hasSum_inverse h).tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  exact Finset.sum_induction _ P (fun _ _ ha hb => by simpa using hs ha (hs hzero hb))
    hzero (fun i _ => hp i)

variable [IsUltrametricDist R]

section
variable [NormOneClass R]

theorem norm_inverse_le (h : ‖x - 1‖ < 1) : ‖Ring.inverse x‖ ≤ 1 := by
  rw [← (hasSum_inverse h).tsum_eq]
  rw [norm_sub_rev] at h
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun n =>
    (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) h.le)

theorem norm_inverse_sub_le (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) :
    ‖Ring.inverse x - Ring.inverse y‖ ≤ ‖x - y‖ := by
  rw [Ring.inverse_sub_inverse (iff_of_true (near_unit hx) (near_unit hy)), norm_sub_rev x y]
  apply (norm_mul_le ..).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (norm_inverse_le hy)).trans
  exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_inverse_le hx))

theorem norm_inverse_sub_one_le (hx : ‖x - 1‖ < 1) :
    ‖Ring.inverse x - 1‖ ≤ ‖x - 1‖ := by
  simpa using norm_inverse_sub_le hx (y := 1) (by simp)

end

variable [Scale] [NormedAlgebra 𝓡 R]

@[fun_prop] theorem Disc.inverse {f : 𝓡 → R}
    (hf : Disc f) (h : ∀ x, ‖x‖ < 1 → ‖f x - 1‖ < 1) :
    Disc (fun x => Ring.inverse (f x)) :=
  Disc.of_tendsto (fun t => Disc.sum t fun n _ => ((Disc.const 1).sub hf).pow n)
    (fun a ha => hasSum_inverse (h a ha))

@[fun_prop] theorem RigOn.inverse {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {s : Set X} {f : X → R}
    (hf : RigOn f s) (h : ∀ x ∈ s, ‖f x - 1‖ < 1) :
    RigOn (fun x => Ring.inverse (f x)) s :=
  fun _ hp hm => (hf hp hm).inverse fun z hz => h _ (hm z hz)

end

variable [Scale]
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable [NormedAlgebra 𝓡 K] [CompleteSpace K] {u : 𝓡 → K}

theorem Disc.inv_of_norm_le (hu : Disc u) (hb : ∀ z, ‖z‖ < 1 → ‖u z‖ ≤ ‖u 0‖) :
    Disc (fun z => (u z)⁻¹) := by
  by_cases hzero : u 0 = 0
  · refine (Disc.const (0 : K)).congr fun z hz => ?_
    have : u z = 0 := by simpa [hzero] using hb z hz
    rw [this, inv_zero]
  have hp := norm_pos_iff.mpr hzero
  have near z (hz : ‖z‖ < 1) : ‖u z * (u 0)⁻¹ - 1‖ < 1 := by
    rw [← mul_inv_cancel₀ hzero, ← sub_mul, norm_mul, norm_inv]
    rw [mul_inv_lt_iff₀ hp, one_mul]
    exact (hu.norm_sub_zero_le hb hz).trans_lt (mul_lt_of_lt_one_left hp hz)
  refine (((hu.mul (.const _)).inverse near).mul (.const (u 0)⁻¹)).congr fun z _ => ?_
  rw [Ring.inverse_eq_inv, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hzero, mul_one]

end AnalyticDisc

end

end OAI.Analysis.AsymptoticField
