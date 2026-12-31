module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.BurstCore
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Negligibility as spacetime distribution

Lemmas about the local condition `Fades`. Multiplication
by ordinary smooth coefficients is inexpensive. We work with
fields continuous on fixed neighborhoods and test against fixed
compactly supported smooth functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Fades

set_option autoImplicit false

public section
noncomputable section

open MeasureTheory Set Filter Ultra
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : V 4} {U : Set (V 4)} {f g : Hy (V 4 → E)}

open scoped Ultra.Grow

private lemma tiny_congr {a b : Hy ℝ} (ha : a ≺[poly] 1) (h : Ev (b = a)) :
    b ≺[poly] 1 := by ugrow [ha, h]

lemma zero (x : V 4) : Fades (E := E) 0 x := by
  refine ⟨univ, univ_mem, .of_forall continuousOn_const, ?_⟩
  intro a _ _ _
  simp only [Pi.zero_apply, map_zero, integral_zero]
  ugrow []

lemma congr (hf : Fades f x) (hU : U ∈ 𝓝 x) (h : Ev (EqOn g f U)) : Fades g x := by
  obtain ⟨O, ho, hc, ht⟩ := hf
  refine ⟨O ∩ U, inter_mem ho hU, ?_, ?_⟩
  · filter_upwards [hc, h] with i hc hg
    exact (hc.mono inter_subset_left).congr (hg.mono inter_subset_right)
  · intro a ha hs hsub
    apply tiny_congr (ht a ha hs (hsub.trans inter_subset_left))
    filter_upwards [h] with i hg
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change a y (g y) = a y (f y)
    by_cases h0 : a y = 0
    · rw [h0]; rfl
    rw [hg (hsub (subset_closure h0)).2]

lemma eventually (hf : Fades f x) : ∀ᶠ y in 𝓝 x, Fades f y := by
  obtain ⟨O, ho, hr⟩ := hf
  filter_upwards [eventually_eventually_nhds.mpr ho] with y hy
  exact ⟨O, hy, hr⟩

private lemma integrable {u : V 4 → E} {a : V 4 → E →L[ℝ] ℝ}
    (hc : ContinuousOn u U) (ha : ContDiff ℝ ∞ a) (hs : HasCompactSupport a)
    (h : tsupport a ⊆ interior U) : Integrable (fun y => a y (u y)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport a
    · exact ha.continuous.continuousAt.clm_apply
        (hc.continuousAt (mem_interior_iff_mem_nhds.mp (h hy)))
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    rw [hz]; rfl
  · exact hs.mono fun y hy hh => hy (by dsimp only; rw [hh]; rfl)

private lemma tiny_add {a b : Hy ℝ} (ha : a ≺[poly] 1) (hb : b ≺[poly] 1) :
    a + b ≺[poly] 1 := by ugrow [ha, hb]

lemma add (hf : Fades f x) (hg : Fades g x) : Fades (f + g) x := by
  obtain ⟨M, hm, mc, ht⟩ := hf
  obtain ⟨N, hn, nc, kt⟩ := hg
  refine ⟨interior M ∩ interior N,
    inter_mem (interior_mem_nhds.mpr hm) (interior_mem_nhds.mpr hn), ?_, ?_⟩
  · filter_upwards [mc, nc] with i m n
    exact (m.mono (inter_subset_left.trans interior_subset)).add
      (n.mono (inter_subset_right.trans interior_subset))
  · intro a ha hs s
    have m := s.trans inter_subset_left
    have n := s.trans inter_subset_right
    apply tiny_congr (tiny_add (ht a ha hs (m.trans interior_subset))
      (kt a ha hs (n.trans interior_subset)))
    filter_upwards [mc, nc] with i mi ni
    simp only [Pi.add_apply, map_add]
    exact integral_add (integrable mi ha hs m) (integrable ni ha hs n)

lemma sum {ι : Type*} {h : Hy (ι → V 4 → E)} (s : Finset ι) (hh : ∀ i ∈ s, Fades (h i) x) :
    Fades (∑ i ∈ s, h i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (E := E) x)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self ..)).add (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

private lemma tiny_mul {a b : Hy ℝ} (ha : Modest a) (hb : b ≺[poly] 1) :
    a * b ≺[poly] 1 := by unfold Modest at ha; ugrow [ha, hb]

lemma smul (hf : Fades f x) {c : Hy ℝ} (hc : Modest c) : Fades (c • f) x := by
  obtain ⟨M, hm, mc, ht⟩ := hf
  refine ⟨M, hm, mc.mono (fun h => continuousOn_const.smul h), ?_⟩
  intro a ha hs s
  simp only [Pi.smul_apply, map_smul, smul_eq_mul, integral_const_mul]
  exact tiny_mul hc (ht a ha hs s)

lemma neg (hf : Fades f x) : Fades (-f) x := by
  simpa using hf.smul (Modest.const (-1))

lemma sub (hf : Fades f x) (hg : Fades g x) : Fades (f - g) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma smooth (hf : Fades f x) {b : V 4 → E →L[ℝ] F}
    (hb : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ b y) : Fades (fun y => b y (f y)) x := by
  obtain ⟨M, hm, mc, ht⟩ := hf
  let N := {y | ContDiffAt ℝ ∞ b y}
  refine ⟨M ∩ N, inter_mem hm hb, ?_, ?_⟩
  · have h : ContinuousOn b N := fun y hy =>
      (show ContDiffAt ℝ ∞ b y from hy).continuousAt.continuousWithinAt
    exact mc.mono fun m => (h.mono inter_subset_right).clm_apply (m.mono inter_subset_left)
  · intro a ha hs s
    have le : Function.support (fun y => (a y).comp (b y)) ⊆ Function.support a :=
      fun y hy hz => hy (by dsimp only; rw [hz]; rfl)
    refine ht (fun y => (a y).comp (b y)) ?_ (hs.mono le) ((closure_mono le).trans (s.trans inter_subset_left))
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport a
    · exact ha.contDiffAt.clm_comp (s hy).2
    refine (contDiffAt_const (c := (0 : E →L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    rw [hz]; rfl

lemma map (hf : Fades f x) (L : E →L[ℝ] F) : Fades (fun y => L (f y)) x :=
  hf.smooth (b := fun _ => L) (.of_forall fun _ => contDiffAt_const)

lemma mul (hf : Fades f x) {b : V 4 → ℝ}
    (hb : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ b y) : Fades (fun y => b y • f y) x := by
  apply hf.smooth (b := fun y => b y • ContinuousLinearMap.id ℝ E)
  exact hb.mono fun _ h => h.smul contDiffAt_const

lemma prod (hf : Fades f x) {k : Hy (V 4 → F)} (hk : Fades k x) :
    Fades (fun y => (f y, k y)) x := by
  refine ((hf.map (ContinuousLinearMap.inl ℝ E F)).add
    (hk.map (ContinuousLinearMap.inr ℝ E F))).congr univ_mem ?_
  exact .of_forall (by intro _ y _; simp)

lemma shift (z : V 4) (hf : Fades f (x + z)) : Fades (fun y => f (y + z)) x := by
  obtain ⟨M, hm, mc, ht⟩ := hf
  have c : Continuous (· + z) := continuous_id.add continuous_const
  refine ⟨(· + z) ⁻¹' M, c.continuousAt hm,
    mc.mono fun h => h.comp c.continuousOn (mapsTo_preimage ..), ?_⟩
  intro a ha hs s
  let t := Homeomorph.subRight z
  have hc : ContDiff ℝ ∞ t := contDiff_id.sub contDiff_const
  have sub : tsupport (a ∘ t) ⊆ M := by
    rw [tsupport_comp_eq_preimage]
    intro y hy
    have : (y - z) + z ∈ M := s hy
    simpa only [sub_add_cancel] using this
  apply tiny_congr (ht _ (ha.comp hc) (hs.comp_homeomorph _) sub)
  refine .of_forall ?_
  intro i
  rw [← integral_sub_right_eq_self _ z]
  simp only [sub_add_cancel]
  rfl

/-! ## Derivatives -/

lemma pi {ι : Type*} [Fintype ι] {p : Hy (V 4 → ι → E)}
    (h : ∀ i, Fades (fun y => p y i) x) : Fades p x := by
  classical
  let l := ContinuousLinearMap.single ℝ (fun _ : ι => E)
  refine (sum (h := fun i y => l i (p y i)) Finset.univ (fun i _ => (h i).map (l i))).congr
    univ_mem ?_
  refine .of_forall ?_
  intro k y _
  rw [Finset.sum_apply]
  exact (Finset.univ_sum_single (p y)).symm

private lemma tiny_neg {a : Hy ℝ} (ha : a ≺[poly] 1) : -a ≺[poly] 1 := by ugrow [ha]

lemma derivative (hf : Fades f x) (hU : U ∈ 𝓝 x)
    (h : Ev (∀ y ∈ U, ContDiffAt ℝ 1 f y)) (v : V 4) :
    Fades (fun y => fderiv ℝ f y v) x := by
  obtain ⟨M, hm, _, ht⟩ := hf
  have hc : Ev (ContinuousOn (fun y => fderiv ℝ f y v) U) := by
    filter_upwards [h] with i hi y hy
    exact (((hi y hy).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  refine ⟨M ∩ interior U, inter_mem hm (interior_mem_nhds.mpr hU),
    hc.mono (fun c => c.mono (inter_subset_right.trans interior_subset)), ?_⟩
  intro a ha hs s
  let d y := fderiv ℝ a y v
  have sub : tsupport d ⊆ tsupport a := tsupport_fderiv_apply_subset _ _

  have cd : ContDiff ℝ ∞ d := (ha.fderiv_right (by simp)).clm_apply contDiff_const
  have ds : HasCompactSupport d := IsCompact.of_isClosed_subset hs (isClosed_tsupport _) sub
  apply tiny_congr (tiny_neg (ht d cd ds ((sub.trans s).trans inter_subset_left)))
  have aU := s.trans inter_subset_right
  filter_upwards [h, hc] with i hi ci
  have c : ContinuousOn f U := fun y hy => (hi y hy).continuousAt.continuousWithinAt
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := volume) (f := a) (g := f) (v := v) (B := ContinuousLinearMap.id ℝ _)
    (integrable c cd ds (sub.trans aU))
    (integrable ci ha hs aU) (integrable c ha hs aU)
    (fun _ _ => ha.differentiable (by simp) _)
    (fun y hy => (hi y (interior_subset (aU hy))).differentiableAt one_ne_zero)

lemma j1 (hf : Fades f x) (hU : U ∈ 𝓝 x) (h : Ev (∀ y ∈ U, ContDiffAt ℝ 1 f y)) :
    Fades (WJ.j1 f) x :=
  hf.prod (k := grad f) (pi fun _ => hf.derivative hU h _)

/-! ## Varying forms -/

lemma of_dual [FiniteDimensional ℝ E]
    (h : ∀ a : E →L[ℝ] ℝ, Fades (fun y => a (f y)) x) : Fades f x := by
  let b := Module.finBasis ℝ E
  refine (sum (h := fun i y => b.repr (f y) i • b i) Finset.univ ?_).congr univ_mem ?_
  · intro i _
    exact (h (b.coord i).toContinuousLinearMap).map (.toSpanSingleton ℝ (b i))
  · refine .of_forall ?_
    intro k y _
    rw [Finset.sum_apply, b.sum_repr]

lemma substitute [FiniteDimensional ℝ E] {h : Hy (V 4 → E →ₗ[ℝ] F)}
    (hh : ∀ e, Fades (fun y => h y e) x) {p : V 4 → E}
    (hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ p y) : Fades (fun y => h y (p y)) x := by
  let b := Module.finBasis ℝ E
  refine (sum (h := fun i y => b.repr (p y) i • h y (b i)) Finset.univ ?_).congr univ_mem ?_
  · intro i _
    apply (hh (b i)).mul (b := fun y => b.repr (p y) i)
    filter_upwards [hp] with y hy
    exact (b.coord i).toContinuousLinearMap.contDiff.comp_contDiffAt y hy
  · refine .of_forall ?_
    intro k y _
    rw [Finset.sum_apply]
    have := congrArg (h y) (b.sum_repr (p y))
    simpa only [map_sum, map_smul] using this.symm

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {k : Hy (V 4 → F)}
    (h : ∀ b : E →L[ℝ] F →L[ℝ] ℝ, Fades (fun y => b (f y) (k y)) x)
    {p : V 4 → E →L[ℝ] F →L[ℝ] G}
    (hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ p y) :
    Fades (fun y => p y (f y) (k y)) x := by
  let l (u : E) (v : F) : (E →L[ℝ] F →L[ℝ] G) →ₗ[ℝ] G :=
    { toFun := fun b => b u v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply substitute (h := fun y => l (f y) (k y)) _ hp
  intro b
  apply of_dual
  intro a
  exact h (((ContinuousLinearMap.compL ℝ F G ℝ) a).comp b)

/-! ## Local to global for testing -/

private def Fine (f : Hy (V 4 → E)) (a : V 4 → E →L[ℝ] ℝ) : Prop :=
  Ev (Integrable (fun y => a y (f y))) ∧ (∫ y, a y (f y)) ≺[poly] 1

variable {a b : V 4 → E →L[ℝ] ℝ}

private lemma fine_add (ha : Fine f a) (hb : Fine f b) : Fine f (a + b) := by
  refine ⟨?_, tiny_congr (tiny_add ha.2 hb.2) ?_⟩
  · filter_upwards [ha.1, hb.1] with i ha hb using ha.add hb
  · filter_upwards [ha.1, hb.1] with i ha hb using integral_add ha hb

private def Patch (f : Hy (V 4 → E)) (S : Set (V 4)) : Prop :=
  ∀ c : V 4 → E →L[ℝ] ℝ, ContDiff ℝ ∞ c → HasCompactSupport c → tsupport c ⊆ S → Fine f c

private lemma patch_empty : Patch f ∅ := by
  intro c _ _ h
  rw [tsupport_eq_empty_iff.mp (subset_empty_iff.mp h)]
  refine ⟨.of_forall (integrable_zero ..), ?_⟩
  simp only [Pi.zero_apply, zero_apply, integral_zero]
  ugrow []

private lemma patch_insert (hf : Fades f x) :
    ∃ S ∈ 𝓝 x, ∀ U, Patch f U → Patch f (S ∪ U) := by
  obtain ⟨M, hm, mc, ht⟩ := hf
  obtain ⟨r, hr, sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (interior_mem_nhds.mpr hm)

  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have m : tsupport b ⊆ interior M := by rw [b.tsupport_eq]; exact sub
  let d : V 4 → ℝ := 1 - b
  refine ⟨(tsupport d)ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds ?_, ?_⟩
  · apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [b.eventuallyEq_one] with y hy
    exact sub_eq_zero.mpr hy.symm
  · intro U h c hc hs hsub
    have add : (⇑b • c) + d • c = c := by
      funext y
      simp [d]
    rw [← add]
    apply fine_add
    · have cd : ContDiff ℝ ∞ (⇑b • c) := b.contDiff.smul hc
      have s := (tsupport_smul_subset_left b c).trans m
      exact ⟨mc.mono (fun hi => integrable hi cd hs.smul_left s),
        ht _ cd hs.smul_left (s.trans interior_subset)⟩
    · refine h _ ((contDiff_const.sub b.contDiff).smul hc) hs.smul_left ?_
      intro y hy
      exact (hsub (tsupport_smul_subset_right d c hy)).resolve_left
        (fun n => n (tsupport_smul_subset_left d c hy))

lemma test (ha : ContDiff ℝ ∞ a) (hs : HasCompactSupport a)
    (hf : ∀ y ∈ tsupport a, Fades f y) :
    (∫ y, a y (f y)) ≺[poly] 1 := by
  choose S hS step using fun y hy => patch_insert (hf y hy)
  obtain ⟨t, ht⟩ := IsCompact.elim_nhds_subcover' hs S hS

  suffices h : Patch f (⋃ y ∈ t, S y y.prop) from (h _ ha hs ht).2
  clear ht
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (patch_empty (f := f))
  | @insert i t hi ih =>
    rw [Finset.set_biUnion_insert]
    exact step _ _ _ ih

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Fades
