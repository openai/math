module

public import OAI.Analysis.Nash.Basic
public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Operations on complex Nash germs

Complex Nash germs are closed under composition, elementary algebraic operations and
directional differentiation. For automation with semialgebraic side conditions, use `fun_prop
(disch := sadef)`.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Nash
namespace NashAt

open OAI.NumberTheory.Transcendence Filter Geo Topology

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [SACoord X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [SACoord Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [SACoord Z]
  {x : X}

variable {f g : X → Y}

lemma of_sa (ha : AnalyticAt ℂ f x) (hs : SA ∅ f) : NashAt x f :=
  ⟨ha, _, hs, .rfl⟩

lemma congr (hf : NashAt x f) (he : f =ᶠ[𝓝 x] g) : NashAt x g := by
  obtain ⟨f', hs, he'⟩ := hf.sa
  exact ⟨hf.analyticAt.congr he, _, hs, he.symm.trans he'⟩

protected lemma eventually [CompleteSpace Y] (hf : NashAt x f) :
    ∀ᶠ y in 𝓝 x, NashAt y f := by
  obtain ⟨f', hs, he⟩ := hf.sa
  filter_upwards [hf.analyticAt.eventually_analyticAt, he.eventuallyEq_nhds] with y ha he'
  exact ⟨ha, _, hs, he'⟩

lemma continuousAt (hf : NashAt x f) : ContinuousAt f x :=
  hf.analyticAt.continuousAt

lemma differentiableAt (hf : NashAt x f) : DifferentiableAt ℂ f x :=
  hf.analyticAt.differentiableAt

@[fun_prop] protected lemma id : NashAt x (fun y => y) :=
  .of_sa analyticAt_id SA.self

@[fun_prop] lemma const {c : Y} (hc : SA.Const ∅ c) : NashAt x (fun _ => c) :=
  .of_sa analyticAt_const (.const hc)

@[fun_prop] lemma comp {g : Y → Z} (hg : NashAt (f x) g) (hf : NashAt x f) :
    NashAt x (fun y => g (f y)) := by
  obtain ⟨f', sf, ef⟩ := hf.sa
  obtain ⟨g', sg, eg⟩ := hg.sa
  exact ⟨hg.analyticAt.comp hf.analyticAt, _, sg.comp sf,
    (eg.comp_tendsto hf.continuousAt).trans (ef.fun_comp g')⟩

lemma comp_of_eq {g : Y → Z} {y : Y} (hg : NashAt y g) (hf : NashAt x f) (he : f x = y) :
    NashAt x (fun u => g (f u)) :=
  comp (he.symm ▸ hg) hf

@[fun_prop] lemma prodMk {g : X → Z} (hf : NashAt x f) (hg : NashAt x g) :
    NashAt x (fun y => (f y, g y)) := by
  obtain ⟨f', sf, ef⟩ := hf.sa
  obtain ⟨g', sg, eg⟩ := hg.sa
  exact ⟨hf.analyticAt.prod hg.analyticAt, _, sf.prod_mk sg, ef.prodMk eg⟩

@[fun_prop] lemma fst {f : X → Y × Z} (hf : NashAt x f) :
    NashAt x (fun y => (f y).1) :=
  (of_sa analyticAt_fst SA.self.fst).comp hf

@[fun_prop] lemma snd {f : X → Y × Z} (hf : NashAt x f) :
    NashAt x (fun y => (f y).2) :=
  (of_sa analyticAt_snd SA.self.snd).comp hf

variable {ι : Type*}

section Pi

variable [Fintype ι] {W : ι → Type*}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℂ (W i)] [∀ i, SACoord (W i)]
  {f : X → ∀ i, W i}

@[fun_prop] lemma eval {v : ∀ i, W i} (i : ι) : NashAt v (fun u => u i) :=
  .of_sa ((ContinuousLinearMap.proj i : (∀ i, W i) →L[ℂ] W i).analyticAt _) (SA.self.app i)

lemma apply (hf : NashAt x f) (i : ι) : NashAt x (fun y => f y i) :=
  (eval i).comp hf

@[fun_prop] lemma pi (hf : ∀ i, NashAt x (fun y => f y i)) :
    NashAt x (fun y i => f y i) := by
  choose g sg eg using fun i => (hf i).sa
  refine ⟨analyticAt_pi_iff.mpr (fun i => (hf i).analyticAt),
    (fun y i => g i y), .pi sg, ?_⟩
  exact (eventually_all.mpr eg).mono (fun _ hy => funext hy)

end Pi

lemma zero [SAAdd ∅ Y] : NashAt x (fun _ => (0 : Y)) :=
  const SAAdd.zero

@[fun_prop] lemma neg [SANeg ∅ Y] (hf : NashAt x f) :
    NashAt x (fun y => -f y) :=
  (of_sa analyticAt_id.neg SANeg.neg).comp hf

@[fun_prop] lemma add [SAAdd ∅ Y] (hf : NashAt x f) (hg : NashAt x g) :
    NashAt x (fun y => f y + g y) :=
  (of_sa (analyticAt_fst.add analyticAt_snd) SAAdd.add).comp (hf.prodMk hg)

@[fun_prop] lemma sub [SAAdd ∅ Y] [SANeg ∅ Y] (hf : NashAt x f) (hg : NashAt x g) :
    NashAt x (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[fun_prop] lemma smul [SASMul ∅ ℂ Y] {c : X → ℂ} (hc : NashAt x c) (hf : NashAt x f) :
    NashAt x (fun y => c y • f y) :=
  (of_sa (analyticAt_fst.smul analyticAt_snd) SASMul.smul).comp (hc.prodMk hf)

@[fun_prop] lemma sum [SAAdd ∅ Y] {f : X → ι → Y} {s : Finset ι}
    (hf : ∀ i ∈ s, NashAt x (fun y => f y i)) :
    NashAt x (fun y => ∑ i ∈ s, f y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

section Complex

variable {f g : X → ℂ}

lemma one : NashAt x (fun _ => (1 : ℂ)) :=
  const SAMul.one

@[fun_prop] lemma mul (hf : NashAt x f) (hg : NashAt x g) :
    NashAt x (fun y => f y * g y) :=
  hf.smul hg

@[fun_prop] lemma inv (hf : NashAt x f) (h : f x ≠ 0) :
    NashAt x (fun y => (f y)⁻¹) :=
  (of_sa (analyticAt_id.inv h) SAInv.inv).comp hf

@[fun_prop] lemma div (hf : NashAt x f) (hg : NashAt x g) (h : g x ≠ 0) :
    NashAt x (fun y => f y / g y) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)

@[fun_prop] lemma pow (hf : NashAt x f) (n : ℕ) :
    NashAt x (fun y => f y ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

@[fun_prop] lemma prod {f : X → ι → ℂ} {s : Finset ι}
    (hf : ∀ i ∈ s, NashAt x (fun y => f y i)) :
    NashAt x (fun y => ∏ i ∈ s, f y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (by simp)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Complex

/-- Local semialgebraic description by a graph relation. -/
lemma of_graph [SAAdd ∅ Y] [SAObject ∅ Y] (ha : AnalyticAt ℂ f x)
    (p : X → Y → Prop) (sp : SA ∅ (fun v : X × Y => p v.1 v.2))
    (h : ∀ᶠ u in 𝓝 x, ∀ y, p u y ↔ f u = y) :
    NashAt x f := by
  classical
  let g u := if hu : ∃! y, p u y then hu.exists.choose else 0
  refine ⟨ha, g, ?_, ?_⟩
  · refine SA.of_iff (fun u y => if (∃! y, p u y) then p u y else 0 = y)
      (by unfold ExistsUnique; sadef) (fun u y => ?_)
    dsimp only [g]
    split
    · rename_i hu
      exact ⟨fun e => e ▸ hu.exists.choose_spec, hu.unique hu.exists.choose_spec⟩
    · rfl
  · filter_upwards [h] with u hu
    have he : ∃! y, p u y := by simp [hu]
    simpa only [g, dite_eq_left he] using (hu _).mp he.exists.choose_spec

section Derivative

variable [SAAdd ∅ X] [SASMul ∅ ℂ X]
  [SAAdd ∅ Y] [SASMul ∅ ℂ Y] [SADist ∅ Y] [SAObject ∅ Y] [CompleteSpace Y]

@[fun_prop]
lemma differential {x : X × X} (hf : NashAt x.1 f) :
    NashAt x (fun u => fderiv ℂ f u.1 u.2) := by
  obtain ⟨g, sg, eg⟩ := hf.sa
  refine of_graph ?_ (fun u y => HasLineDerivAt ℂ g y u.1 u.2) ?_ ?_
  · exact ((ContinuousLinearMap.id ℂ (X →L[ℂ] Y)).analyticAt_bilinear _).comp
      ((hf.analyticAt.fderiv.comp analyticAt_fst).prod analyticAt_snd)
  · let : SANeg ∅ Y := SA.hasNeg
    simp only [hasLineDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    sadef
  · filter_upwards [continuousAt_fst.eventually (hf.eventually.and eg.eventuallyEq_nhds)]
      with u ⟨hu, eu⟩ y
    have hd := (hu.differentiableAt.hasFDerivAt.congr_of_eventuallyEq eu.symm).hasLineDerivAt u.2
    exact ⟨hd.unique, fun e => e ▸ hd⟩

lemma fderiv_apply {v : X → X} (hf : NashAt x f) (hv : NashAt x v) :
    NashAt x (fun u => fderiv ℂ f u (v u)) :=
  (differential (x := (x, v x)) hf).comp (f := fun u => (u, v u)) (.prodMk .id hv)

end Derivative

end NashAt
end OAI.Analysis.Nash
