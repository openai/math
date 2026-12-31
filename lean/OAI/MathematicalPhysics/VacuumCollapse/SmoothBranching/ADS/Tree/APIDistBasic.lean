module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Test functions (quartic tree calculation)

Conventions for tests, distributions and pushforward under submersions.
Smoothness on the ambient space, including at any boundary of support sheeting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology FastInstances

variable {E F G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Smooth function with compact support in `U`. -/
structure Test (U : Set E) (f : E → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  sub : tsupport f ⊆ U

/-- Submersion on an open set. -/
structure Submerses (U : Set E) (p : E → G) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ p U
  surj : ∀ x ∈ U, Function.Surjective (fderiv ℝ p x)

/-- Agreement of distributions on `U`. -/
def SameOn {X : Type} (U : Set E) (T S : (E → F) → X) : Prop :=
  ∀ ⦃f⦄, Test U f → T f = S f

section

variable [MeasureSpace E] [MeasureSpace G]

/-- Smooth compactly supported pushforward of a test; characterized by duality.
Auxiliary. -/
structure IsPush (p : E → G) (f : E → F) (g : G → F) : Prop where
  test : Test Set.univ g
  dual (w : G → ℝ) : Continuous w →
    ∫ x, w (p x) • f x = ∫ y, w y • g y

/-- Pushforward of tests (only used for submersions). -/
def pushD (p : E → G) (f : E → F) : G → F :=
  Classical.epsilon (IsPush p f)

/-- Directed delta derivative, `(−1)ʲ ∂ᵥʲ` at the origin of the pushforward. -/
def deltaD (p : E → G) (v : G) (j : ℕ) (f : E → F) : F :=
  ((fun g : G → F => fun x => -(fderiv ℝ g x v))^[j] (pushD p f)) 0

end

variable {U V : Set E} {W : Set G} {f g : E → F}

namespace Test

theorem mono (hf : Test U f) (h : U ⊆ V) : Test V f :=
  { hf with sub := hf.sub.trans h }

theorem on_tsupport (hf : Test U f) : Test (tsupport f) f :=
  { hf with sub := Subset.rfl }

theorem univ (hf : Test U f) : Test Set.univ f :=
  hf.mono (subset_univ _)

protected theorem continuous (hf : Test U f) : Continuous f := hf.smooth.continuous

protected theorem differentiable (hf : Test U f) : Differentiable ℝ f :=
  hf.smooth.differentiable (by simp)

theorem out (hf : Test U f) {x : E} (hx : x ∉ U) : f x = 0 :=
  not_not.mp (mt (fun h => hf.sub (subset_closure h)) hx)

theorem eventually_out (hf : Test U f) {x : E} (hx : x ∉ U) : f =ᶠ[𝓝 x] 0 := by
  filter_upwards [isClosed_tsupport f |>.isOpen_compl.mem_nhds (notMem_subset hf.sub hx)] with y hy
  exact hf.on_tsupport.out hy

theorem of_compact {K : Set E} (hK : IsCompact K) (hs : ContDiff ℝ ∞ f)
    (he : ∀ x ∉ K, f x = 0) : Test K f := by
  have hsupp : tsupport f ⊆ K := closure_minimal (fun x hx => by
    by_contra h; exact hx (he x h)) hK.isClosed
  exact ⟨hs, hK.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp⟩

theorem of_tsupport (hf : Test U f) {j : E → G}
    (hs : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ j x)
    (he : ∀ x ∉ tsupport f, j x = 0) : Test U j := by
  refine (of_compact hf.compact ?_ he).mono hf.sub
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport f
  · exact hs x hx
  · refine contDiffAt_const (c:=0) |>.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy using he y hy

protected theorem zero : Test U (0 : E → F) :=
  (of_compact isCompact_empty contDiff_const (fun _ _ => rfl)).mono (empty_subset _)

protected theorem add (hf : Test U f) (hg : Test U g) : Test U (f + g) :=
  ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact,
    (tsupport_add f g).trans (union_subset hf.sub hg.sub)⟩

theorem post (hf : Test U f) (L : F →L[ℝ] G) : Test U (fun x => L (f x)) :=
  hf.of_tsupport (fun _ _ => (L.contDiff.comp hf.smooth).contDiffAt)
    (fun x hx => by simp [hf.on_tsupport.out hx])

protected theorem neg (hf : Test U f) : Test U (-f) :=
  hf.post (-ContinuousLinearMap.id ℝ F)

theorem subtract (hf : Test U f) (hg : Test U g) : Test U (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

protected theorem fderiv (hf : Test U f) : Test U (fderiv ℝ f) :=
  ⟨hf.smooth.fderiv_right (by simp),
   (show IsCompact _ from hf.compact).of_isClosed_subset (isClosed_tsupport _)
     (tsupport_fderiv_subset ℝ), (tsupport_fderiv_subset ℝ).trans hf.sub⟩

theorem fderiv_apply (hf : Test U f) (v : E) :
    Test U (fun x => fderiv ℝ f x v) :=
  hf.fderiv.post (ContinuousLinearMap.apply ℝ F v)

theorem vf (hf : Test U f) {v : E → E}
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) :
    Test U (fun x => fderiv ℝ f x (v x)) :=
  hf.fderiv.of_tsupport
    (fun x hx => hf.fderiv.smooth.contDiffAt.clm_apply (hv x (hf.fderiv.sub hx)))
    (fun x hx => by simp [hf.fderiv.on_tsupport.out hx])

theorem tensor {j : G → H} {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (hf : Test U f) (hj : Test W j) (L : F →L[ℝ] H →L[ℝ] K) :
    Test (U ×ˢ W) (fun x => L (f x.1) (j x.2)) := by
  refine (of_compact ((show IsCompact _ from hf.compact).prod hj.compact) ?_ ?_).mono
    (prod_mono hf.sub hj.sub)
  · exact (L.contDiff.comp (hf.smooth.comp contDiff_fst)).clm_apply
      (hj.smooth.comp contDiff_snd)
  · intro x hx
    rcases not_and_or.mp hx with h|h
    · simp [hf.on_tsupport.out h]
    · simp [hj.on_tsupport.out h]

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {w z : E → R}

section

variable [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]

protected theorem smul (hf : Test U f) (r : R) : Test U (r • f) :=
  hf.post (ContinuousLinearMap.lsmul ℝ R r)

theorem smul_left (hf : Test U f) (hw : ∀ x ∈ U, ContDiffAt ℝ ∞ w x) :
    Test U (fun x => w x • f x) :=
  hf.of_tsupport (fun x hx => (hw x (hf.sub hx)).smul hf.smooth.contDiffAt)
    (fun x hx => by simp [hf.on_tsupport.out hx])

theorem smul_right (hw : Test U w) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) :
    Test U (fun x => w x • f x) :=
  hw.of_tsupport (fun x hx => hw.smooth.contDiffAt.smul (hf x (hw.sub hx)))
    (fun x hx => by simp [hw.on_tsupport.out hx])

theorem smul_inter (hw : Test U w) (hf : Test V f) :
    Test (U ∩ V) (fun x => w x • f x) :=
  { hw.smul_right (fun _ _ => hf.smooth.contDiffAt) with
    sub := subset_inter ((tsupport_smul_subset_left ..).trans hw.sub)
      ((tsupport_smul_subset_right ..).trans hf.sub) }

end

theorem mul_left (hw : Test U w) (hz : ∀ x ∈ U, ContDiffAt ℝ ∞ z x) :
    Test U (z * w) :=
  hw.smul_left hz

theorem mul_right (hw : Test U w) (hz : ∀ x ∈ U, ContDiffAt ℝ ∞ z x) :
    Test U (w * z) :=
  hw.smul_right hz

theorem tensor_mul (hw : Test U w) {j : G → R} (hj : Test W j) :
    Test (U ×ˢ W) (fun x => w x.1 * j x.2) :=
  hw.tensor hj (ContinuousLinearMap.mul ℝ R)

theorem «conj» {a : E → ℂ} (ha : Test U a) :
    Test U (fun x => starRingEnd ℂ (a x)) :=
  ha.post Complex.conjCLE.toContinuousLinearMap

theorem pre (hf : Test U f) (e : G ≃L[ℝ] E) :
    Test (e ⁻¹' U) (fun x => f (e x)) := by
  have hc : IsCompact (e ⁻¹' tsupport f) :=
    e.toHomeomorph.isCompact_preimage.mpr hf.compact
  exact (of_compact hc (hf.smooth.comp e.contDiff) (fun _ hx => hf.on_tsupport.out hx)).mono
    (preimage_mono hf.sub)

end Test

theorem test_sum {ι : Type*} {a : ι → E → F} {s : Finset ι} (h : ∀ i ∈ s, Test U (a i)) :
    Test U (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Test.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

section Cutoff

variable [FiniteDimensional ℝ E]

/-- A test equal to one on a neighborhood of a given compact. -/
theorem test_cutoff {K : Set E} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ χ : E → ℝ, Test U χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧ (∀ x ∈ K, χ =ᶠ[𝓝 x] 1) := by
  obtain ⟨L, hL, hk, hL'⟩ := exists_compact_between hK hU h
  obtain ⟨M, hM, hm, hM'⟩ := exists_compact_between hL hU hL'
  obtain ⟨a, ha, ac, ap⟩ := (isOpen_interior (s:=M)).exists_contDiff_support_eq (n:=⊤)
  obtain ⟨b, hb, bc, bp⟩ := hL.isClosed.isOpen_compl.exists_contDiff_support_eq (n:=⊤)
  have ap' (x) : 0 ≤ a x := (ap (mem_range_self _)).1
  have bp' (x) : 0 ≤ b x := (bp (mem_range_self _)).1
  have an {x} (hx : x ∈ L) : a x ≠ 0 := show x ∈ Function.support a from ha.symm ▸ hm hx
  have hd (x) : 0 < a x + b x := by
    by_cases hx : x ∈ L
    · exact add_pos_of_pos_of_nonneg ((ap' x).lt_of_ne (an hx).symm) (bp' x)
    · have : x ∈ Function.support b := hb.symm ▸ hx
      exact add_pos_of_nonneg_of_pos (ap' x) ((bp' x).lt_of_ne (Ne.symm this))
  refine ⟨fun x => a x / (a x + b x), ?_, ?_, ?_⟩
  · refine (Test.of_compact hM (ac.div (ac.add bc) (fun x => (hd x).ne')) ?_).mono hM'
    intro x hx
    have ha0 : a x = 0 := not_not.mp (fun h => hx (interior_subset (ha ▸ h)))
    simp [ha0]
  · intro x
    exact ⟨div_nonneg (ap' x) (hd x).le,
      (div_le_one (hd x)).mpr (le_add_of_nonneg_right (bp' x))⟩
  · intro x hx
    filter_upwards [mem_interior_iff_mem_nhds.mp (hk hx)] with y hy
    have hb0 : b y = 0 := not_not.mp (fun h => (show y ∈ Lᶜ from hb ▸ h) hy)
    simp [hb0, an hy]

/-- Localize a test by a smooth-cutoff argument on its compact support.
`U` needn't be open. -/
theorem Test.induction {P : (E → F) → Prop} (hf : Test U f)
    (hzero : P 0)
    (hadd : ∀ ⦃g₁ g₂⦄, Test U g₁ → Test U g₂ → P g₁ → P g₂ → P (g₁ + g₂))
    (hloc : ∀ x ∈ tsupport f, ∃ A ∈ 𝓝 x, ∀ ⦃g⦄, Test (U ∩ A) g → P g) :
    P f := by
  let Q (K : Set E) : Prop :=
    ∃ A, IsOpen A ∧ K ⊆ A ∧ ∀ ⦃g⦄, Test (U ∩ A) g → P g
  suffices q : Q (tsupport f) by
    obtain ⟨_, _, h, h'⟩ := q
    exact h' (hf.on_tsupport.mono (subset_inter hf.sub h))
  refine (show IsCompact _ from hf.compact).induction_on (p:=Q) ?_ ?_ ?_ ?_
  · refine ⟨∅, isOpen_empty, Subset.rfl, fun g hg => ?_⟩
    have : g = 0 := funext fun x => hg.out (by simp)
    exact this.symm ▸ hzero
  · rintro S T h ⟨A, ha, hs, h'⟩
    exact ⟨A, ha, h.trans hs, h'⟩
  · rintro S T ⟨A, ha, hs, h₁⟩ ⟨B, hb, ht, h₂⟩
    refine ⟨A ∪ B, ha.union hb, union_subset_union hs ht, fun g hg => ?_⟩
    obtain ⟨χ, hχ, _, eq⟩ := test_cutoff ((show IsCompact _ from hg.compact).diff hb) ha
      (fun _ hk => (hg.sub hk.1).2.resolve_right hk.2)
    let i x := χ x • g x
    have hi := hχ.smul_inter hg.on_tsupport
    have hj := hg.on_tsupport.subtract (hi.mono inter_subset_right)
    have hi' : Test (U ∩ A) i := hi.mono fun x hx => ⟨(hg.sub hx.2).1, hx.1⟩
    have hj' : Test (U ∩ B) (g-i) := by
      refine hj.on_tsupport.mono (fun x hx => ⟨(hg.sub (hj.sub hx)).1, ?_⟩)
      by_contra hn
      refine (notMem_tsupport_iff_eventuallyEq (f:=g-i)).mpr ?_ hx
      filter_upwards [eq x ⟨hj.sub hx, hn⟩] with y hy
      simp [i, hy]
    simpa only [add_sub_cancel] using
      hadd (hi'.mono inter_subset_left) (hj'.mono inter_subset_left) (h₁ hi') (h₂ hj')
  · intro x hx
    obtain ⟨A, h, h'⟩ := hloc x hx
    exact ⟨interior A, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr h),
      _, isOpen_interior, Subset.rfl, fun _ hg => h' (hg.mono (inter_subset_inter_right _ interior_subset))⟩

end Cutoff

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
