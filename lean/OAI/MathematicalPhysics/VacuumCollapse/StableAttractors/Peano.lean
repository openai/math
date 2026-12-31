-- From Tube; generalized to non-autonomous systems.
module

import Mathlib.Topology.UniformSpace.Ascoli
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFixedPoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Peano

set_option autoImplicit false

noncomputable section

open Set Filter Topology

/-!
# Local Peano theorem

For a merely continuous vector field obtain a *compact family* of solutions,
on a common interval through every nearby point. Used to shoot through the
conformal boundary (continuous rescaled field).

Proof by Arzelà–Ascoli and Schauder: taking primitives along paths gives an
operator `J` with bounded values and Lipschitz constants. We solve that
`p - J(p)` is constant, with various one-point conditions on `p`.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

public structure Pool (V : ℝ × E → E) (U : Set E) (x : E) where
  b : ℝ
  pos : 0 < b
  paths : Set C(ℝ, E)
  compact : IsCompact paths
  stays : ∀ p ∈ paths, MapsTo p (Icc 0 b) U
  solves : ∀ p ∈ paths, ∀ t ∈ Icc 0 b, HasDerivAt p (V (t, p t)) t
  fills : ∀ᶠ y in 𝓝 x, ∀ a ∈ Icc 0 b, ∃ p ∈ paths, p a = y

open Metric intervalIntegral

/-- Variant where the function is only defined on the compact convex set. -/
lemma fixed {s : Set E} (hne : s.Nonempty) (hc : IsCompact s) (hcv : Convex ℝ s)
    {f : s → E} (cf : Continuous f) (m : ∀ x, f x ∈ s) : ∃ x : s, f x = x := by
  let g := Function.extend Subtype.val f id
  have e : s.domRestrict g = f := funext (Subtype.val_injective.extend_apply f id)
  rw [← e] at cf m ⊢
  obtain ⟨x, h, hx⟩ := fixedPoint hne hc hcv (fun x h => m ⟨x, h⟩)
    (continuousOn_iff_continuous_domRestrict.mpr cf)
  exact ⟨⟨x, h⟩, hx⟩

def paths (I : Set ℝ) (x : E) (r : ℝ) (L : NNReal) :=
  {p : C(I, E) | (∀ t, p t ∈ closedBall x r) ∧ LipschitzWith L p}

lemma pathFamily (I : Set ℝ) [ProperSpace E] (x : E) {r : ℝ} (hr : 0 ≤ r) (L : NNReal) :
    let K := paths I x r L
    K.Nonempty ∧ IsCompact K ∧ Convex ℝ K := by
  intro K
  refine ⟨⟨ContinuousMap.const _ x, fun _ => mem_closedBall_self hr,
    (LipschitzWith.const x).weaken bot_le⟩, ?_, ?_⟩
  · apply ArzelaAscoli.isCompact_of_equicontinuous
    · have eq : ContinuousMap.toFun '' K =
          {p | ∀ t, p t ∈ closedBall x r} ∩ {p | LipschitzWith L p} := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact hq
        · rintro ⟨hq, hl⟩
          exact ⟨⟨p, hl.continuous⟩, ⟨hq, hl⟩, rfl⟩
      rw [eq]
      exact (isCompact_pi_infinite (fun _ => isCompact_closedBall ..)).inter_right
        (isClosed_setOfPred_lipschitzWith _)
    · have h : Tendsto (fun r : ℝ => L * r) (𝓝 0) (𝓝 0) := by
        simpa using tendsto_id (x := (𝓝 (0 : ℝ))) |>.const_mul (L : ℝ)
      exact equicontinuous_of_continuity_modulus _ h _ (fun a b p =>
        p.2.2.dist_le_mul a b)
  · intro p hp q hq a b ha hb e
    refine ⟨fun t => convex_closedBall _ _ (hp.1 t) (hq.1 t) ha hb e, ?_⟩
    apply (((lipschitzWith_smul a).comp hp.2).add ((lipschitzWith_smul b).comp hq.2)).weaken
    rw [← add_mul, ← NNReal.coe_le_coe]
    simp [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, e]

/-- A path problem: find `p` with `p-J(p)` constant.
`J` is a general operator taking paths to paths, defined on `L`-Lipschitz
paths valued in a given ball, returning `L`-Lipschitz paths. -/
lemma solve {I : Set ℝ} [CompactSpace I] [ProperSpace E]
    {x : E} {r : ℝ} (hr : 0 < r) {L : NNReal}
    (small : ∀ a t : I, L * dist t a ≤ r/2)
    (J : paths I x r L → I → E) (cJ : Continuous (Function.uncurry J))
    (lip : ∀ p, LipschitzWith L (J p)) :
    let s := {p : paths I x r L | ∀ t a, p.val t - J p t = p.val a - J p a}
    IsCompact s ∧ ∀ᶠ y in 𝓝 x, ∀ a : I, ∃ p ∈ s, p.val a = y := by
  intro s
  let K := paths I x r L
  obtain ⟨ne, compact, cv⟩ : K.Nonempty ∧ IsCompact K ∧ Convex ℝ K :=
    pathFamily _ x hr.le L
  constructor
  · have := isCompact_iff_compactSpace.mp compact
    apply IsClosed.isCompact
    have c t := (continuous_subtype_val.eval (continuous_const (y := t))).sub (cJ.uncurry_right t)
    simp only [s, ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun a => isClosed_eq (c t) (c a)
  · filter_upwards [closedBall_mem_nhds x (half_pos hr)] with y hy a
    let step : C(K, C(I, E)) := ContinuousMap.curry
      ⟨fun (p, t) => y - J p a + J p t,
        (continuous_const.sub ((cJ.uncurry_right a).comp continuous_fst)).add cJ⟩
    have at_a p : step p a = y := sub_add_cancel _ _
    have maps p : step p ∈ K := by
      have h : LipschitzWith L (step p) := LipschitzWith.of_dist_le_mul fun t u =>
        (dist_add_left _ _ _).trans_le ((lip p).dist_le_mul t u)
      refine ⟨fun t => (dist_triangle _ (step p a) x).trans ?_, h⟩
      exact (add_le_add ((h.dist_le_mul t a).trans (small ..)) (by rw [at_a]; exact hy)).trans
        (add_halves r).le
    obtain ⟨p, hp⟩ := fixed ne compact cv step.continuous maps
    have h t : p.val t - J p t = y - J p a :=
      sub_eq_iff_eq_add.mpr (DFunLike.congr_fun hp.symm t)
    exact ⟨p, fun t u => (h t).trans (h u).symm, by rw [← hp, at_a]⟩

/-- Compact-pool Peano existence theorem. -/
public theorem exists_pool [ProperSpace E] {V : ℝ × E → E} {U : Set E} {x : E}
    (hc : ContinuousOn V (Prod.snd ⁻¹' U)) (hn : U ∈ 𝓝 x) : Nonempty (Pool V U x) := by
  have hx : Prod.snd ⁻¹' U ∈ 𝓝 ((0 : ℝ), x) := continuousAt_snd hn
  -- Pick a box small enough.
  let l := ‖V (0,x)‖+1
  have hl : 0 < l := by unfold l; positivity
  have h := (hc.continuousAt hx).norm.eventually
    (ge_mem_nhds (show ‖V (0,x)‖ < l from lt_add_one _))
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hx h)
  rw [← closedBall_prod_same] at hsub
  have sub : closedBall x r ⊆ U := fun y hy =>
    (hsub (show (0, y) ∈ _ from ⟨mem_closedBall_self hr.le, hy⟩)).1
  let b := (r/2/l)/2
  have hb : 0 < b := half_pos (div_pos (half_pos hr) hl)
  have br : b ≤ r := by
    exact (half_le_self (div_nonneg (half_pos hr).le hl.le)).trans
      ((div_le_self (half_pos hr).le (le_add_of_nonneg_left (norm_nonneg _))).trans
        (half_le_self hr.le))
  let I := Icc (-b) b
  let L : NNReal := ⟨l, hl.le⟩
  have small (a t : I) : L * dist t a ≤ r/2 := by
    apply (mul_le_mul_of_nonneg_left
      (Real.dist_le_of_mem_Icc t.property a.property) hl.le).trans
    rw [sub_neg_eq_add, show b+b = _ from add_halves _, mul_div_cancel₀ _ hl.ne']
  -- Primitive operator on paths; extend to the line by freezing at the ends.
  let K := paths I x r L
  let clip : C(ℝ, I) := ⟨projIcc _ _ (_root_.neg_le_self hb.le), continuous_projIcc⟩
  have clip_eq {t} (ht : t ∈ I) : clip t = ⟨t, ht⟩ :=
    projIcc_of_mem (_root_.neg_le_self hb.le) ht
  let rhs (p : K) (t : ℝ) := V (t, p.val (clip t))
  have cf : Continuous (fun z : K × ℝ => z.1.val (clip z.2)) :=
    (continuous_subtype_val.comp continuous_fst).eval (clip.continuous.comp continuous_snd)
  have cont : Continuous (Function.uncurry rhs) :=
    hc.comp_continuous (continuous_snd.prodMk cf) (fun z => sub (z.1.property.1 _))
  let J (p : K) (t : I) := ∫ s in (0 : ℝ)..t.val, rhs p s
  have cJ : Continuous (Function.uncurry J) := by
    refine continuous_parametric_intervalIntegral_of_continuous ?_ continuous_snd.subtype_val
    exact cont.comp (continuous_fst.fst.prodMk continuous_snd)
  have lip p : LipschitzWith L (J p) := by
    have c := cont.uncurry_left p
    refine LipschitzWith.of_dist_le_mul fun t a => ?_
    rw [dist_eq_norm, show J p t - J p a = ∫ s in a.val..t.val, rhs p s from
      integral_interval_sub_left (c.intervalIntegrable ..) (c.intervalIntegrable ..)]
    refine norm_integral_le_of_norm_le_const (fun u hu => ?_)
    have h : u ∈ I := uIcc_subset_Icc a.property t.property ⟨hu.1.le, hu.2⟩
    have d : dist u 0 ≤ r := by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr h).trans br
    exact (hsub (show (u, p.val (clip u)) ∈ _ from ⟨d, p.property.1 _⟩)).2
  -- Solve; take as family the extensions of paths differing from J by a constant.
  obtain ⟨compact, fills⟩ := solve hr small J cJ lip
  let f : C(K, C(ℝ, E)) := ContinuousMap.curry ⟨_, cf⟩
  refine ⟨⟨b/2, half_pos hb, _, compact.image f.continuous, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨p, -, rfl⟩ t _
    exact sub (p.property.1 _)
  · rintro _ ⟨p, hp, rfl⟩ t ht
    have c := cont.uncurry_left p
    have d := integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      (c.stronglyMeasurableAtFilter ..) c.continuousAt
    refine (d.const_add (p.val (clip t)-J p (clip t))).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ((neg_lt_zero.mpr hb).trans_le ht.1)
      (ht.2.trans_lt (half_lt_self hb))] with u hu
    change p.val (clip u) = _
    rw [clip_eq hu]
    exact sub_eq_iff_eq_add.mp (hp _ (clip t))
  · filter_upwards [fills] with y hy a _
    obtain ⟨p, hp, e⟩ := hy (clip a)
    exact ⟨_, ⟨p, hp, rfl⟩, e⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Peano
