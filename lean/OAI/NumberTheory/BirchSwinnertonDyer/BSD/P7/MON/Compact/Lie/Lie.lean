module
public import Mathlib.Topology.Algebra.OpenSubgroup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Matrices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Mean
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.TangentCone.ProperSpace
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Compact: infinitesimal algebra and openness of the component
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

namespace Lie
variable {K : Subgroup (G n)} {x y : M n}

def rep (K : Subgroup (G n)) : Set (M n) := Units.val '' (K : Set (G n))

/-- Real tangent space (span of limiting directions). -/
def LieR (K : Subgroup (G n)) : Submodule ℝ (M n) :=
  Submodule.span ℝ (tangentConeAt ℝ (rep K) 1)

omit [Fintype n] in
private lemma kills {S : Set (M n)} {F : M n → ℝ} {d : M n →L[ℝ] ℝ}
    (h : HasFDerivAt F d 1) (hc : ∀ z ∈ S, F z = F 1)
    (hx : x ∈ tangentConeAt ℝ S 1) : d x = 0 := by
  have h' : HasFDerivWithinAt F (0 : M n →L[ℝ] ℝ) S 1 :=
    (hasFDerivWithinAt_const ..).congr (fun _ => hc _) rfl
  exact h.hasFDerivWithinAt.unique_on h' hx

private lemma motion {F : M n → ℝ} (h : Differentiable ℝ F)
    (hc : ∀ z (k : K), F (z * k.val.val) = F z) (hx : x ∈ LieR K) :
    F (ex x).val = F 1 := by
  have der (t : ℝ) : HasDerivAt (fun s => F (ex (s • x)).val) 0 t := by
    let z := (ex (t • x)).val
    let d := fderiv ℝ F z
    refine ((h z).hasFDerivAt.comp_hasDerivAt _ (deriv_ex x t)).congr_deriv ?_
    let L := ContinuousLinearMap.mul ℝ (M n) z
    have hz : HasFDerivAt F d (L 1) := by
      rw [show L 1 = z from mul_one _]
      exact (h z).hasFDerivAt
    have le : LieR K ≤ LinearMap.ker (d.comp L).toLinearMap := by
      refine Submodule.span_le.mpr (fun y hy =>
        kills (hz.comp 1 L.hasFDerivAt) ?_ hy)
      rintro _ ⟨k, hk, rfl⟩
      change F (z * k.val) = F (z * 1)
      rw [mul_one]; exact hc z ⟨k, hk⟩
    exact le hx
  simpa using static der 1

lemma ex_mem [CompactSpace K] (hx : x ∈ LieR K) : ex x ∈ K := by
  have hc : IsClosed (rep K) := ((compact K).image Units.continuous_val).isClosed
  by_contra hn
  have no : (ex x).val ∉ rep K := by
    rintro ⟨k, hk, eq⟩
    exact hn ((Units.ext eq : k = ex x) ▸ hk)
  obtain ⟨f, supp, -, fs, b, fe⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (hc.isOpen_compl.mem_nhds no)
  let F (z : M n) := mean (fun k : K => f (z * k.val.val))
  let R := (ContinuousLinearMap.mul ℝ (M n)).flip
  have h : Differentiable ℝ F := by
    intro z
    refine (mean_fderiv (fun a (k : K) => f (a * k.val.val))
      (fun a k => (fderiv ℝ f (a * k.val.val)).comp (R k.val.val))
      (fun a => fs.continuous.comp (by fun_prop)) ?_ ?_ z).differentiableAt
    · exact ((fs.continuous_fderiv (by simp)).comp (by fun_prop)).clm_comp
        (R.continuous.comp (by fun_prop))
    · intro a k
      exact ((fs.differentiable (by simp)) _).hasFDerivAt.comp a (R k.val.val).hasFDerivAt
  have pos : 0 < F (ex x).val :=
    mean_pos (fs.continuous.comp (by fun_prop))
      (fun _ => (b (Set.mem_range_self _)).1) (x := 1) (by simp [fe])
  have zero : F 1 = 0 := by
    refine (mean_congr ?_).trans mean_zero
    intro k
    rw [one_mul]
    by_contra ne
    exact supp (subset_tsupport _ ne) ⟨k.val, k.property, rfl⟩
  rw [motion h _ hx, zero] at pos
  · exact lt_irrefl _ pos
  intro z k
  dsimp [F]
  simp_rw [mul_assoc]
  exact mean_left (fun t : K => f (z * t.val.val)) k

lemma of_ex (h : ∀ t : ℝ, ex (t • x) ∈ K) : x ∈ LieR K := by
  let f (t : ℝ) := (ex (t • x)).val
  have one : (1 : ℝ) ∈ tangentConeAt ℝ Set.univ 0 := by simp [tangentConeAt_univ]
  have hit := (deriv_ex_zero x).hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone one
  change (1 : ℝ) • x ∈ tangentConeAt _ _ _ at hit
  simpa [LieR] using (Submodule.subset_span
    (R := ℝ) (tangentConeAt_mono (show f '' Set.univ ⊆ rep K by
      rintro _ ⟨t, -, rfl⟩; exact ⟨_, h t, rfl⟩) hit))

variable [CompactSpace K]

lemma skew (hu : K ≤ U n) (hx : x ∈ LieR K) : Skew x := by
  have e (s : ℝ) : star (ex (s • x)).val = (ex (s • x))⁻¹.val :=
    star_val (hu (ex_mem ((LieR K).smul_mem s hx)))
  have h := (deriv_ex_zero x).star
  simp_rw [e] at h
  exact h.unique (deriv_ex_inv_zero x)

lemma adj_mem {k : G n} (hk : k ∈ K) (hx : x ∈ LieR K) : adj k x ∈ LieR K := by
  refine of_ex (fun s => ?_)
  rw [← adj_real, ex_adj, act_apply]
  exact K.mul_mem (K.mul_mem hk (ex_mem ((LieR K).smul_mem s hx))) (K.inv_mem hk)

lemma br (hx : x ∈ LieR K) (hy : y ∈ LieR K) : ⁅x, y⁆ ∈ LieR K := by
  apply (LieR K).closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp (deriv_adj x y))
  have h (s : ℝ) := adj_mem (ex_mem ((LieR K).smul_mem s hx)) hy
  exact Eventually.of_forall fun t =>
    (LieR K).smul_mem ((t - 0)⁻¹) ((LieR K).sub_mem (h t) (h 0))

def alg (K : Subgroup (G n)) : Submodule ℂ (M n) where
  carrier := {x | ∃ a ∈ LieR K, ∃ b ∈ LieR K, x = a + Complex.I • b}
  zero_mem' := ⟨0, (LieR K).zero_mem, 0, (LieR K).zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨_, (LieR K).add_mem ha hc, _, (LieR K).add_mem hb hd, by module⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨_, (LieR K).sub_mem ((LieR K).smul_mem c.re ha) ((LieR K).smul_mem c.im hb),
      _, (LieR K).add_mem ((LieR K).smul_mem c.im ha) ((LieR K).smul_mem c.re hb), ?_⟩
    conv_lhs => rw [← Complex.re_add_im c]
    simp only [← Complex.coe_smul]
    match_scalars
    · ring
    · linear_combination (c.im : ℂ) * Complex.I_sq

omit [CompactSpace K] in
lemma of_real (hx : x ∈ LieR K) : x ∈ alg K :=
  ⟨_, hx, 0, (LieR K).zero_mem, by simp⟩

lemma alg_star (hu : K ≤ U n) (hx : x ∈ alg K) : star x ∈ alg K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  refine ⟨_, (LieR K).neg_mem ha, b, hb, ?_⟩
  rw [star_add, star_smul, skew hu ha, skew hu hb, Complex.star_def, Complex.conj_I, neg_smul_neg]

lemma alg_br (hx : x ∈ alg K) (hy : y ∈ alg K) : ⁅x, y⁆ ∈ alg K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨c, hc, d, hd, rfl⟩ := hy
  rw [add_lie, smul_lie, lie_add, lie_smul, lie_add, lie_smul]
  exact (alg K).add_mem
    ((alg K).add_mem (of_real (br ha hc)) ((alg K).smul_mem _ (of_real (br ha hd))))
    ((alg K).smul_mem _
      ((alg K).add_mem (of_real (br hb hc)) ((alg K).smul_mem _ (of_real (br hb hd)))))

lemma real_of (hu : K ≤ U n) (hx : x ∈ alg K) (sx : Skew x) : x ∈ LieR K := by
  obtain ⟨a, ha, b, hb, eq⟩ := hx
  have e : sk x = a := by
    rw [sk, eq, star_add, star_smul, skew hu ha, skew hu hb, Complex.star_def, Complex.conj_I]
    module
  rwa [← sx.sk_eq, e]

private def ht : M n →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap

omit [DecidableEq n] in
private lemma ht_star (x : M n) : ht (star x) = ht x := by
  change (Matrix.trace (star x)).re = _
  rw [trace_star]
  rfl

private lemma ht_sq (x : M n) : ht (star x * x) = ‖x‖ ^ 2 := by
  change (Matrix.trace (star x * x)).re = _
  rw [hs_sq, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma ht_dist {x : M n} (hx : star x * x = 1) :
    dist x 1 ^ 2 = 2 * (ht (1 : M n) - ht x) := by
  rw [dist_eq_norm, ← ht_sq, star_sub, star_one, mul_sub, sub_mul, hx, one_mul, mul_one,
    map_sub, map_sub, map_sub, ht_star]
  ring

private def critical (K : Subgroup (G n)) :=
  {z ∈ rep K | ∀ x ∈ LieR K, ht (z * x) = 0}

private lemma isolated (hu : K ≤ U n) :
    ∃ ε > 0, ∀ z ∈ critical K, dist z 1 < ε → z = 1 := by
  suffices ¬ AccPt 1 (𝓟 (critical K)) by
    rw [accPt_iff_nhds] at this
    push Not at this
    obtain ⟨s, hs, h⟩ := this
    obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨ε, hε, fun z hz d => h _ ⟨he d, hz⟩⟩
  intro acc
  obtain ⟨x, hx, nx⟩ := tangentConeAt_nonempty_of_properSpace (𝕜 := ℝ) acc
  have hl : x ∈ LieR K :=
    Submodule.subset_span (tangentConeAt_mono (fun _ hz => hz.1) hx)
  have h0 := ht_star x
  rw [skew hu hl, map_neg] at h0
  have z : ht (x * x) = 0 := by
    let d := ht.comp ((ContinuousLinearMap.mul ℝ (M n)).flip x)
    change d x = 0
    refine kills d.hasFDerivAt (fun y hy => ?_) hx
    change ht (y * x) = ht (1 * x)
    rw [hy.2 x hl, one_mul]; linarith
  have : ‖x‖ ^ 2 = 0 := by rw [← ht_sq, skew hu hl, neg_mul, map_neg, z, neg_zero]
  exact nx (by simpa using this)

private lemma maxima (H : Subgroup K)
    (hex : ∀ x (hx : x ∈ LieR K), (⟨_, ex_mem hx⟩ : K) ∈ H)
    (k t : K) (ht' : t ∈ H)
    (h : IsMaxOn (fun u => ht (k * u).val.val) (H : Set K) t) :
    (k * t).val.val ∈ critical K := by
  refine ⟨⟨_, (k * t).property, rfl⟩, fun x hx => ?_⟩
  let z := (k * t).val.val
  have peak : IsLocalMax (fun s : ℝ => ht (z * (ex (s • x)).val)) 0 := by
    apply Eventually.of_forall
    intro s
    change ht (z * _) ≤ ht (z * _)
    rw [zero_smul, ex_zero, Units.val_one, mul_one]
    let v : K := ⟨_, ex_mem ((LieR K).smul_mem s hx)⟩
    change ht (k * t * v).val.val ≤ _
    rw [mul_assoc]
    exact h (H.mul_mem ht' (hex _ ((LieR K).smul_mem s hx)))
  exact peak.hasDerivAt_eq_zero
    (ht.hasFDerivAt.comp_hasDerivAt _ ((deriv_ex_zero x).const_mul z))

private lemma opens (hu : K ≤ U n) (H : Subgroup K) (hc : IsClosed (H : Set K))
    (hex : ∀ x (hx : x ∈ LieR K), (⟨_, ex_mem hx⟩ : K) ∈ H) :
    IsOpen (H : Set K) := by
  obtain ⟨ε, hε, iso⟩ := isolated hu
  apply H.isOpen_of_mem_nhds (g := 1)
  have h : ∀ᶠ k : K in 𝓝 1, dist k.val.val 1 < ε :=
    (Units.continuous_val.comp continuous_subtype_val).continuousAt
      (Metric.ball_mem_nhds _ hε)
  filter_upwards [h] with k hk
  obtain ⟨t, ht', hm⟩ := hc.isCompact.exists_isMaxOn ⟨1, H.one_mem⟩
    (f := fun u => ht (k * u).val.val) (by fun_prop)
  have d : dist (k * t).val.val 1 ≤ dist k.val.val 1 := by
    have w : ht k.val.val ≤ ht (k * t).val.val := by simpa using hm H.one_mem
    apply le_of_sq_le_sq _ dist_nonneg
    rw [ht_dist (hu (k * t).property).1, ht_dist (hu k.property).1]
    linarith
  have e : k * t = 1 := Subtype.ext (Units.ext
    (iso _ (maxima H hex k t ht' hm) (lt_of_le_of_lt d hk)))
  rw [eq_inv_iff_mul_eq_one.mpr e]
  exact H.inv_mem ht'

lemma component_open (hu : K ≤ U n) : IsOpen (connectedComponent (1 : K)) := by
  refine opens hu (Subgroup.connectedComponentOfOne K) isClosed_connectedComponent ?_
  intro x hx
  let f (s : ℝ) : K := ⟨_, ex_mem ((LieR K).smul_mem s hx)⟩
  have cf : Continuous f := by unfold f; fun_prop
  exact (isPreconnected_range cf).subset_connectedComponent
    (show (1 : K) ∈ Set.range f from ⟨0, Subtype.ext (by simp [f])⟩)
    (show (⟨_, ex_mem hx⟩ : K) ∈ Set.range f from ⟨1, Subtype.ext (by simp [f])⟩)

lemma le_of_ex [ConnectedSpace K] (hu : K ≤ U n)
    (H : Subgroup (G n)) (hc : IsClosed (H : Set (G n)))
    (hex : ∀ x ∈ LieR K, ex x ∈ H) : K ≤ H := by
  let J := H.comap K.subtype
  have h : IsClosed (J : Set K) := hc.preimage continuous_subtype_val
  have all : (J : Set K) = Set.univ :=
    IsClopen.eq_univ ⟨h, opens hu J h (fun x hx => hex x hx)⟩ ⟨1, J.one_mem⟩
  intro k hk
  change (⟨k, hk⟩ : K) ∈ (J : Set K)
  rw [all]
  trivial

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Lie
