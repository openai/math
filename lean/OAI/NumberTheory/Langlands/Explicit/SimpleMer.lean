module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.Basic

import OAI.NumberTheory.Langlands.MerLogDeriv

/-!
# Simple-pole meromorphic functions and boundary jumps

We keep track of residues as an explicit function.
-/

@[expose] public section

open Complex Filter Set
open scoped Topology

namespace OAI.NumberTheory.Langlands.Explicit

/-- At most a simple pole at z, with residue c. -/
def HasResidue (f : ℂ → ℂ) (z c : ℂ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ h z = c ∧
    (fun w ↦ (w-z)*f w) =ᶠ[𝓝[≠] z] h

/-- Simple-pole meromorphic function, with residues. -/
def SimpleMer (f r : ℂ → ℂ) : Prop := ∀ z, HasResidue f z (r z)

variable {f g r s : ℂ → ℂ} {z c d : ℂ}

namespace HasResidue

lemma tendsto (hf : HasResidue f z c) :
    Tendsto (fun w ↦ (w-z)*f w) (𝓝[≠] z) (𝓝 c) := by
  obtain ⟨h,ha,rfl,e⟩ := hf
  exact ha.continuousAt.continuousWithinAt.tendsto.congr' e.symm

lemma unique (hf : HasResidue f z c) (hg : HasResidue f z d) : c = d :=
  tendsto_nhds_unique hf.tendsto hg.tendsto

lemma analytic (hf : AnalyticAt ℂ f z) : HasResidue f z 0 :=
  ⟨_, (analyticAt_id.sub analyticAt_const).mul hf, by simp, EventuallyEq.rfl⟩

lemma meromorphicAt (hf : HasResidue f z c) : MeromorphicAt f z := by
  obtain ⟨h,ha,_,e⟩ := hf
  have hd : MeromorphicAt (fun w ↦ w-z) z :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  apply (ha.meromorphicAt.div hd).congr
  filter_upwards [e, self_mem_nhdsWithin] with w ew hw
  change h w / (w-z) = f w
  rw [← ew, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hw)]

lemma removable (hf : HasResidue f z 0) : ∃ a, Tendsto f (𝓝[≠] z) (𝓝 a) := by
  obtain ⟨h,ha,hz,e⟩ := hf
  refine ⟨_, ha.differentiableAt.hasDerivAt.tendsto_slope.congr' ?_⟩
  filter_upwards [e, self_mem_nhdsWithin] with w ew hw
  rw [slope_def_field, hz, sub_zero, ← ew, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hw)]

lemma add (hf : HasResidue f z c) (hg : HasResidue g z d) :
    HasResidue (fun w ↦ f w + g w) z (c+d) := by
  obtain ⟨h,ha,rfl,e⟩ := hf
  obtain ⟨k,ka,rfl,v⟩ := hg
  refine ⟨_, ha.add ka, rfl, ?_⟩
  simp only [mul_add]; exact e.add v

lemma sub (hf : HasResidue f z c) (hg : HasResidue g z d) :
    HasResidue (fun w ↦ f w - g w) z (c-d) := by
  obtain ⟨h,ha,rfl,e⟩ := hf
  obtain ⟨k,ka,rfl,v⟩ := hg
  refine ⟨_, ha.sub ka, rfl, ?_⟩
  simp only [mul_sub]; exact e.sub v

lemma mul (hf : HasResidue f z c) (hg : AnalyticAt ℂ g z) :
    HasResidue (fun w ↦ f w * g w) z (c * g z) := by
  obtain ⟨h,ha,rfl,e⟩ := hf
  refine ⟨_, ha.mul hg, rfl, ?_⟩
  simp only [← mul_assoc]; exact e.mul EventuallyEq.rfl

end HasResidue

namespace SimpleMer

open Langlands

lemma of_order (hf : Meromorphic f)
    (ho : ∀ z, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z) :
    ∃ r, SimpleMer f r := by
  choose h ha he using fun z ↦ (hf z).simple_iff.mp (ho z)
  exact ⟨_, fun z ↦ ⟨_, ha z, rfl, he z⟩⟩

lemma meromorphic (hf : SimpleMer f r) : Meromorphic f :=
  fun z ↦ (hf z).meromorphicAt

lemma add (hf : SimpleMer f r) (hg : SimpleMer g s) :
    SimpleMer (fun w ↦ f w + g w) (fun w ↦ r w + s w) := fun z ↦ (hf z).add (hg z)

lemma sub (hf : SimpleMer f r) (hg : SimpleMer g s) :
    SimpleMer (fun w ↦ f w - g w) (fun w ↦ r w - s w) := fun z ↦ (hf z).sub (hg z)

lemma mul (hf : SimpleMer f r) (hg : ∀ z, AnalyticAt ℂ g z) :
    SimpleMer (fun w ↦ f w * g w) (fun w ↦ r w * g w) := fun z ↦ (hf z).mul (hg z)

lemma zero : SimpleMer (fun _ ↦ 0) (fun _ ↦ 0) := fun _ ↦ .analytic analyticAt_const

lemma pole (a c : ℂ) :
    SimpleMer (fun w ↦ c / (w-a)) (fun w ↦ if a = w then c else 0) := by
  intro z
  dsimp only
  split
  next e =>
    subst a
    refine ⟨_, analyticAt_const, rfl, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr hw)
  next e =>
    exact .analytic (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr (Ne.symm e)))

lemma sum {ι : Type*} {F R : ι → ℂ → ℂ} (h : ∀ i, SimpleMer (F i) (R i)) (s : Finset ι) :
    SimpleMer (fun z ↦ ∑ i ∈ s, F i z) (fun z ↦ ∑ i ∈ s, R i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih => simpa [hi] using (h i).add ih

lemma eventually_regular (hf : SimpleMer f r) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, r w = 0 :=
  (hf.meromorphic z).eventually_analyticAt.mono fun w hw ↦
    (hf w).unique (.analytic hw)

lemma finite_inter (hf : SimpleMer f r) {K : Set ℂ} (hk : IsCompact K) :
    (K ∩ Function.support r).Finite := by
  have h : {z | r z = 0} ∈ codiscreteWithin K :=
    mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr
      (fun z _ ↦ mem_of_superset (hf.eventually_regular z) subset_union_left)
  exact hk.finite_sdiff_of_mem_codiscreteWithin h

lemma countable_support (hf : SimpleMer f r) : (Function.support r).Countable := by
  rw [← univ_inter (Function.support r), ← Metric.iUnion_closedBall_nat (0 : ℂ), iUnion_inter]
  exact countable_iUnion fun n ↦ (hf.finite_inter (isCompact_closedBall ..)).countable

end SimpleMer

/-- Punctured identity theorem for meromorphic functions. -/
lemma meromorphic_identity {U : Set ℂ} (hf : MeromorphicOn f U) (hg : MeromorphicOn g U)
    (hu : IsPreconnected U) (hz : z ∈ U) (h : f =ᶠ[𝓝[≠] z] g) {w} (hw : w ∈ U) :
    f =ᶠ[𝓝[≠] w] g := by
  have he (z : ℂ) : meromorphicOrderAt (f - g) z = ⊤ ↔ f =ᶠ[𝓝[≠] z] g := by
    simp [meromorphicOrderAt_eq_top_iff, sub_eq_zero, EventuallyEq]
  rw [← he] at h ⊢
  exact of_not_not fun hn ↦
    (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hu hw hz hn h

/-- Agreement with f as meromorphic germs, on an open set where g is analytic. -/
structure ElementOn (f g : ℂ → ℂ) (U : Set ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g U
  germ {z : ℂ} : z ∈ U → f =ᶠ[𝓝[≠] z] g

namespace ElementOn

variable {U : Set ℂ}

lemma mk_of_agree (hf : Meromorphic f) (hg : AnalyticOnNhd ℂ g U)
    (hu : IsPreconnected U) (hz : z ∈ U) (h : f =ᶠ[𝓝 z] g) : ElementOn f g U :=
  ⟨hg, fun {_} hw ↦ meromorphic_identity (fun z _ ↦ hf z) (fun z hz ↦ (hg z hz).meromorphicAt)
    hu hz (h.filter_mono nhdsWithin_le_nhds) hw⟩

lemma self (hf : AnalyticOnNhd ℂ f U) : ElementOn f f U :=
  ⟨hf, fun {_} _ ↦ EventuallyEq.rfl⟩

lemma sub {f' g'} (h : ElementOn f g U) (h' : ElementOn f' g' U) :
    ElementOn (fun z ↦ f z - f' z) (fun z ↦ g z - g' z) U :=
  ⟨h.analytic.sub h'.analytic, fun {_} hw ↦ (h.germ hw).sub (h'.germ hw)⟩

lemma residue_eq_zero (h : ElementOn f g U) (hf : HasResidue f z c) (hz : z ∈ U) : c = 0 := by
  apply tendsto_nhds_unique hf.tendsto
  refine (HasResidue.analytic (h.analytic _ hz)).tendsto.congr' ?_
  filter_upwards [h.germ hz] with w hw
  rw [hw]

/-- Pointwise agreement near any boundary point (using meromorphicity there). -/
lemma boundary (h : ElementOn f g U) (hf : MeromorphicAt f z) (hz : z ∉ U) :
    f =ᶠ[𝓝[U] z] g := by
  have hs : U ⊆ {z}ᶜ := subset_compl_singleton_iff.mpr hz
  filter_upwards [hf.eventually_analyticAt.filter_mono (nhdsWithin_mono _ hs),
    self_mem_nhdsWithin] with w hw hw'
  have tf : Tendsto f (𝓝[≠] w) (𝓝 (f w)) := hw.continuousAt.continuousWithinAt.tendsto
  have tg : Tendsto g (𝓝[≠] w) (𝓝 (g w)) :=
    (h.analytic w hw').continuousAt.continuousWithinAt.tendsto
  exact tendsto_nhds_unique (tf.congr' (h.germ hw')) tg

end ElementOn
end OAI.NumberTheory.Langlands.Explicit
