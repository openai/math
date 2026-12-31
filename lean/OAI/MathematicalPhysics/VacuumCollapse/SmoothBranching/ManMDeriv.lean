module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCm

/-!
# Derivative of an E-valued field

Companion to Jac for targets in a normed vector space.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section
open Extensions

open Set Filter Topology
open scoped Matrix ContDiff

variable {m n : ℕ} (M : Mfd m) {N : Mfd n}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative within, in the preferred chart. -/
structure HasMDerivWithinAt (f : M → E) (A : V m →L[ℝ] E) (s : Set M) (x : M) : Prop where
  hasFDerivWithinAt : HasFDerivWithinAt (f ∘ (M.chart x).symm) A
    ((M.chart x).symm ⁻¹' s) (M.chart x x)

def HasMDerivAt (f : M → E) (A : V m →L[ℝ] E) (x : M) : Prop :=
  HasMDerivWithinAt M f A univ x

@[irreducible]
def mderivWithin (f : M → E) (s : Set M) (x : M) : V m →L[ℝ] E :=
  fderivWithin ℝ (f ∘ (M.chart x).symm) ((M.chart x).symm ⁻¹' s) (M.chart x x)

variable {M} {s t : Set M} {x : M} {k : ℕ∞ω}
  {f f' : M → E} {A A' : V m →L[ℝ] E}

lemma hasMDerivWithinAt_univ :
    HasMDerivWithinAt M f A univ x ↔ HasMDerivAt M f A x := Iff.rfl

lemma hasMDerivAt_iff_chart :
    HasMDerivAt M f A x ↔
    HasFDerivAt (f ∘ (M.chart x).symm) A (M.chart x x) :=
  ⟨fun h => hasFDerivWithinAt_univ.mp h.1, fun h => ⟨hasFDerivWithinAt_univ.mpr h⟩⟩

lemma HasMDerivAt.hasFDerivAt (h : HasMDerivAt M f A x) :
    HasFDerivAt (f ∘ (M.chart x).symm) A (M.chart x x) :=
  hasMDerivAt_iff_chart.mp h

lemma HasMDerivWithinAt.continuousWithinAt (h : HasMDerivWithinAt M f A s x) :
    ContinuousWithinAt f s x := by
  let e := M.chart x
  have hx : x ∈ e.source := M.mem x
  have he : e.source ∈ 𝓝[s] x := mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx)
  have hm : MapsTo e (s ∩ e.source) (e.symm ⁻¹' s) := by
    intro y hy
    simpa only [mem_preimage, e.left_inv hy.2] using hy.1
  have H := (h.1.continuousWithinAt.comp
    (e.continuousAt hx).continuousWithinAt hm).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin he)
  exact H.congr_of_eventuallyEq (mem_of_superset he (fun _ hy =>
    congrArg f (e.left_inv hy).symm)) (congrArg f (e.left_inv hx).symm)

lemma HasMDerivAt.continuousAt (h : HasMDerivAt M f A x) : ContinuousAt f x :=
  (continuousWithinAt_univ ..).mp (HasMDerivWithinAt.continuousWithinAt h)

lemma HasMDerivWithinAt.mono_of_mem_nhdsWithin (h : HasMDerivWithinAt M f A s x)
    (hs : s ∈ 𝓝[t] x) : HasMDerivWithinAt M f A t x :=
  ⟨h.1.mono_of_mem_nhdsWithin
    ((M.chart x).tendsto_symm_nhdsWithin _ (M.mem x) hs)⟩

lemma HasMDerivWithinAt.mono (h : HasMDerivWithinAt M f A s x) (ht : t ⊆ s) :
    HasMDerivWithinAt M f A t x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin ht)

lemma HasMDerivAt.hasMDerivWithinAt (h : HasMDerivAt M f A x) : HasMDerivWithinAt M f A s x :=
  HasMDerivWithinAt.mono h (subset_univ _)

lemma HasMDerivWithinAt.hasMDerivAt (h : HasMDerivWithinAt M f A s x) (hs : s ∈ 𝓝 x) :
    HasMDerivAt M f A x :=
  h.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)

lemma HasMDerivWithinAt.congr_of_eventuallyEq (h : HasMDerivWithinAt M f A s x)
    (he : f' =ᶠ[𝓝[s] x] f) (hx : f' x = f x) : HasMDerivWithinAt M f' A s x :=
  ⟨h.1.congr_of_eventuallyEq
    (he.comp_tendsto ((M.chart x).tendsto_symm_nhdsWithin _ (M.mem x)))
    (by simp only [Function.comp_apply, (M.chart x).left_inv (M.mem x), hx])⟩

lemma HasMDerivWithinAt.congr_of_eventuallyEq_of_mem (h : HasMDerivWithinAt M f A s x)
    (he : f' =ᶠ[𝓝[s] x] f) (hx : x ∈ s) : HasMDerivWithinAt M f' A s x :=
  h.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hx)

lemma HasMDerivAt.congr_of_eventuallyEq (h : HasMDerivAt M f A x)
    (he : f' =ᶠ[𝓝 x] f) : HasMDerivAt M f' A x :=
  HasMDerivWithinAt.congr_of_eventuallyEq h (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds

lemma mderivWithin_of_mem_nhds (hs : s ∈ 𝓝 x) : mderivWithin M f s x = mderiv M f x := by
  rw [mderivWithin, mderiv]
  exact fderivWithin_of_mem_nhds ((M.chart x).tendsto_symm (M.mem x) hs)

lemma mderivWithin_univ : mderivWithin M f univ x = mderiv M f x :=
  mderivWithin_of_mem_nhds univ_mem

lemma mderivWithin_congr (he : f =ᶠ[𝓝[s] x] f') (hx : f x = f' x) :
    mderivWithin M f s x = mderivWithin M f' s x := by
  rw [mderivWithin, mderivWithin]
  exact (he.comp_tendsto ((M.chart x).tendsto_symm_nhdsWithin _ (M.mem x))).fderivWithin_eq
    (by simp only [Function.comp_apply, (M.chart x).left_inv (M.mem x), hx])

lemma mderiv_congr (he : f =ᶠ[𝓝 x] f') : mderiv M f x = mderiv M f' x := by
  rw [← mderivWithin_univ, ← mderivWithin_univ]
  exact mderivWithin_congr (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds

lemma HasMDerivWithinAt.mderivWithin (h : HasMDerivWithinAt M f A s x) (hs : UniqueJacWithinAt M s x) :
    mderivWithin M f s x = A := by
  rw [SmoothBranching.mderivWithin, h.1.fderivWithin hs]

lemma HasMDerivWithinAt.unique (h : HasMDerivWithinAt M f A s x) (hs : UniqueJacWithinAt M s x)
    (h' : HasMDerivWithinAt M f A' s x) : A = A' :=
  (h.mderivWithin hs).symm.trans (h'.mderivWithin hs)

lemma HasMDerivAt.mderiv (h : HasMDerivAt M f A x) : mderiv M f x = A :=
  mderivWithin_univ.symm.trans
    (HasMDerivWithinAt.mderivWithin h (uniqueJacWithinAt_of_mem_nhds univ_mem))

lemma HasMDerivAt.unique (h : HasMDerivAt M f A x) (h' : HasMDerivAt M f A' x) : A = A' :=
  h.mderiv.symm.trans h'.mderiv

lemma CmWithinAt.hasMDerivWithinAt (h : CmWithinAt M k f s x) (hk : 1 ≤ k) :
    HasMDerivWithinAt M f (mderivWithin M f s x) s x := by
  rw [mderivWithin]
  exact ⟨((h.chart (M.mem x)).differentiableWithinAt
    (zero_lt_one.trans_le hk).ne').hasFDerivWithinAt⟩

lemma CmAt.hasMDerivAt (h : CmAt M k f x) (hk : 1 ≤ k) :
    HasMDerivAt M f (mderiv M f x) x := by
  rw [← mderivWithin_univ]
  exact CmWithinAt.hasMDerivWithinAt h hk

lemma hasMDerivAt_const {y : E} : HasMDerivAt M (fun _ => y) 0 x :=
  ⟨hasFDerivWithinAt_const y _ _⟩

lemma mderiv_const {y : E} : mderiv M (fun _ => y) x = 0 := hasMDerivAt_const.mderiv

/-! ### Composition -/

section
variable {g : N → E} {B : V n →L[ℝ] E} {u : Set N}
  {p : M → N} {L : Mat n m}

lemma HasMDerivWithinAt.comp (x : M) (hg : HasMDerivWithinAt N g B u (p x))
    (hp : HasJacWithinAt M N p L s x) (h : MapsTo p s u) :
    HasMDerivWithinAt M (g ∘ p) (B.comp (matCL n m L)) s x := by
  constructor
  let e := M.chart x
  let d := N.chart (p x)
  let S := e.symm ⁻¹' s ∩ e.symm ⁻¹' (p ⁻¹' d.source)
  have hx : S ∈ 𝓝[e.symm ⁻¹' s] (e x) := inter_mem self_mem_nhdsWithin
    (e.tendsto_symm_nhdsWithin s (M.mem x) (hp.1 (d.open_source.mem_nhds (N.mem _))))
  have hm : MapsTo (inCharts M N p x (p x)) S (d.symm ⁻¹' u) := by
    intro y hy
    change d.symm (d (p (e.symm y))) ∈ u
    rw [d.left_inv hy.2]
    exact h hy.1
  have he : N.chart (p x) (p x) = inCharts M N p x (p x) (M.chart x x) := by
    simp only [inCharts, Function.comp_apply, (M.chart x).left_inv (M.mem x)]
  have hg' := hg.1
  rw [he] at hg'
  have H := hg'.comp _ (hp.2.mono inter_subset_left) hm
  refine (H.congr ?_ ?_).mono_of_mem_nhdsWithin hx
  · exact fun _ hy => congrArg g (d.left_inv hy.2).symm
  · exact congrArg g (d.left_inv (by rw [e.left_inv (M.mem x)]; exact N.mem _)).symm

lemma HasMDerivAt.comp (x : M) (hg : HasMDerivAt N g B (p x)) (hp : HasJacAt M N p L x) :
    HasMDerivAt M (g ∘ p) (B.comp (matCL n m L)) x :=
  HasMDerivWithinAt.comp x hg hp (mapsTo_univ _ _)

lemma HasMDerivAt.comp_hasJacWithinAt (x : M) (hg : HasMDerivAt N g B (p x))
    (hp : HasJacWithinAt M N p L s x) :
    HasMDerivWithinAt M (g ∘ p) (B.comp (matCL n m L)) s x :=
  HasMDerivWithinAt.comp x hg hp (mapsTo_univ _ _)

lemma mderiv_comp (x : M) (hg : CmAt N 1 g (p x)) (hp : CdAt M N 1 p x) (v : V m) :
    mderiv M (g ∘ p) x v = mderiv N g (p x) (jac M N p x *ᵥ v) := by
  rw [((hg.hasMDerivAt le_rfl).comp x (hp.hasJacAt le_rfl)).mderiv]
  rfl

end

section
variable {p : E → F} {L : E →L[ℝ] F} {u : Set E}

lemma HasMDerivWithinAt.postcompWithin (hf : HasMDerivWithinAt M f A s x)
    (hp : HasFDerivWithinAt p L u (f x)) (h : MapsTo f s u) :
    HasMDerivWithinAt M (p ∘ f) (L.comp A) s x := by
  have he : f x = (f ∘ (M.chart x).symm) (M.chart x x) :=
    congrArg f ((M.chart x).left_inv (M.mem x)).symm
  rw [he] at hp
  exact ⟨hp.comp _ hf.1 (fun _ hy => h hy)⟩

lemma HasMDerivWithinAt.postcomp (hf : HasMDerivWithinAt M f A s x)
    (hp : HasFDerivAt p L (f x)) :
    HasMDerivWithinAt M (p ∘ f) (L.comp A) s x :=
  hf.postcompWithin hp.hasFDerivWithinAt (mapsTo_univ _ _)

lemma HasMDerivAt.postcomp (hf : HasMDerivAt M f A x) (hp : HasFDerivAt p L (f x)) :
    HasMDerivAt M (p ∘ f) (L.comp A) x :=
  HasMDerivWithinAt.postcomp hf hp

lemma mderiv_postcomp (hf : CmAt M 1 f x) (hp : DifferentiableAt ℝ p (f x)) (v : V m) :
    mderiv M (p ∘ f) x v = fderiv ℝ p (f x) (mderiv M f x v) := by
  rw [((hf.hasMDerivAt le_rfl).postcomp hp.hasFDerivAt).mderiv]
  rfl

lemma mderiv_clm (hf : CmAt M 1 f x) (L : E →L[ℝ] F) (v : V m) :
    mderiv M (fun x => L (f x)) x v = L (mderiv M f x v) :=
  DFunLike.congr_fun ((hf.hasMDerivAt le_rfl).postcomp L.hasFDerivAt).mderiv v

end

/-! ### Charts -/

section Flat
variable {g : V m → E} {S : Set (V m)} {z : V m}

lemma hasMDerivWithinAt_flat :
    HasMDerivWithinAt (flat m) g A S z ↔ HasFDerivWithinAt g A S z :=
  ⟨fun h => h.1, fun h => ⟨h⟩⟩

lemma hasMDerivAt_flat : HasMDerivAt (flat m) g A z ↔ HasFDerivAt g A z :=
  hasMDerivAt_iff_chart

lemma mderivWithin_flat : mderivWithin (flat m) g S z = fderivWithin ℝ g S z := by
  rw [mderivWithin]
  rfl

lemma mderiv_flat : mderiv (flat m) g z = fderiv ℝ g z := by
  rw [mderiv]
  rfl

end Flat

variable {e : OpenPartialHomeomorph M (V m)}

lemma hasMDerivWithinAt_iff (he : IsChart M 1 e) (hx : x ∈ e.source) :
    HasMDerivWithinAt M f A s x ↔
    HasFDerivWithinAt (f ∘ e.symm) (A.comp (matCL m m (jac (flat m) M e.symm (e x))))
      (e.symm ⁻¹' s) (e x) := by
  rw [← hasMDerivWithinAt_flat]
  constructor
  · intro h
    have h' : HasMDerivWithinAt M f A s (e.symm (e x)) := by rwa [e.left_inv hx]
    exact h'.comp _ ((he.symm_cdAt (e.map_source hx)).hasJacAt le_rfl).hasJacWithinAt (fun _ h => h)
  · intro h
    have hs : e.source ∈ 𝓝[s] x := mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx)
    have hm : MapsTo e (s ∩ e.source) (e.symm ⁻¹' s) := by
      intro y hy
      simpa only [mem_preimage, e.left_inv hy.2] using hy.1
    have H := (h.comp x ((he.cdAt hx).hasJacAt le_rfl).hasJacWithinAt hm).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin hs)
    rw [ContinuousLinearMap.comp_assoc, ← matCL_mul, he.jac_left_inv hx, matCL_one,
      ContinuousLinearMap.comp_id] at H
    exact H.congr_of_eventuallyEq
      (mem_of_superset hs (fun _ hy => congrArg f (e.left_inv hy).symm))
      (congrArg f (e.left_inv hx).symm)

lemma hasMDerivAt_iff (he : IsChart M 1 e) (hx : x ∈ e.source) :
    HasMDerivAt M f A x ↔
    HasFDerivAt (f ∘ e.symm) (A.comp (matCL m m (jac (flat m) M e.symm (e x)))) (e x) :=
  (hasMDerivWithinAt_iff he hx).trans hasFDerivWithinAt_univ

lemma CmAt.fderiv_symm (hf : CmAt M 1 f x) (he : IsChart M 1 e)
    (hx : x ∈ e.source) (v : V m) :
    fderiv ℝ (f ∘ e.symm) (e x) v = mderiv M f x (jac (flat m) M e.symm (e x) *ᵥ v) :=
  DFunLike.congr_fun ((hasMDerivAt_iff he hx).mp (hf.hasMDerivAt le_rfl)).fderiv v

lemma CmAt.mderiv_eq (hf : CmAt M 1 f x) (he : IsChart M 1 e)
    (hx : x ∈ e.source) (v : V m) :
    mderiv M f x v = fderiv ℝ (f ∘ e.symm) (e x) (jac M (flat m) e x *ᵥ v) := by
  rw [hf.fderiv_symm he hx, Matrix.mulVec_mulVec, he.jac_left_inv hx, Matrix.one_mulVec]

/-! ### Linear source or target -/

lemma hasMDerivWithinAt_iff_chart :
    HasMDerivWithinAt M f A s x ↔
    HasFDerivWithinAt (f ∘ (M.chart x).symm) A ((M.chart x).symm ⁻¹' s) (M.chart x x) :=
  ⟨fun h => h.1, fun h => ⟨h⟩⟩

section LinearSource
attribute [-instance] Mfd.top
variable (M) [NormedAddCommGroup M] [NormedSpace ℝ M] [LinearCharts (M := M)]

lemma hasMDerivWithinAt_iff_hasFDerivWithinAt :
    HasMDerivWithinAt M f A s x ↔ HasFDerivWithinAt f (A.comp (linChart M).toContinuousLinearMap) s x := by
  rw [hasMDerivWithinAt_iff_chart, linChart_symm_eq, linChart_eq,
    ContinuousLinearEquiv.comp_right_hasFDerivWithinAt_iff',
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma hasMDerivAt_iff_hasFDerivAt :
    HasMDerivAt M f A x ↔ HasFDerivAt f (A.comp (linChart M).toContinuousLinearMap) x :=
  (hasMDerivWithinAt_iff_hasFDerivWithinAt M).trans hasFDerivWithinAt_univ

lemma mderivWithin_eq_fderivWithin (hs : UniqueDiffWithinAt ℝ s x) (v : V m) :
    mderivWithin M f s x v = fderivWithin ℝ f s x ((linChart M).symm v) := by
  have hu := (uniqueDiff_preimage_symm_iff (linChart M) s x).mpr hs
  rw [mderivWithin, linChart_symm_eq, linChart_eq,
    ContinuousLinearEquiv.comp_right_fderivWithin _ hu,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma mderiv_eq_fderiv (v : V m) :
    mderiv M f x v = fderiv ℝ f x ((linChart M).symm v) := by
  rw [← mderivWithin_univ, mderivWithin_eq_fderivWithin M uniqueDiffWithinAt_univ,
    fderivWithin_univ]

end LinearSource

lemma HasMDerivAt.hasDerivAt {f : ℝ → E} {x : ℝ} {A : V 1 →L[ℝ] E}
    (h : HasMDerivAt line f A x) :
    HasDerivAt f (A 1) x :=
  ((hasMDerivAt_iff_hasFDerivAt line).mp h).hasDerivAt

section LinearTarget
variable (N) [NormedAddCommGroup N] [NormedSpace ℝ N] [LinearCharts (M := N)]
  {p : M → N} {L : Mat n m}

lemma hasJacWithinAt_iff_hasMDerivWithinAt :
    HasJacWithinAt M N p L s x ↔
    HasMDerivWithinAt M p (linCL (flat m) N L) s x :=
  (hasJacWithinAt_iff_hasFDerivWithinAt_chart N).trans hasMDerivWithinAt_iff_chart.symm

lemma hasJacAt_iff_hasMDerivAt :
    HasJacAt M N p L x ↔ HasMDerivAt M p (linCL (flat m) N L) x :=
  hasJacWithinAt_iff_hasMDerivWithinAt N

lemma jac_mulVec_eq_mderiv (v : V m) :
    jac M N p x *ᵥ v = linChart N (mderiv M p x v) := by
  rw [jac_eq_fderiv_chart, linCL_symm_mulVec, mderiv]
  rfl

end LinearTarget

lemma jac_mulVec_flat {p : M → V n} (v : V m) :
    jac M (flat n) p x *ᵥ v = mderiv M p x v :=
  jac_mulVec_eq_mderiv (flat n) v

lemma jac_mulVec_line {p : M → ℝ} (v : V m) (i : Fin 1) :
    (jac M line p x *ᵥ v) i = mderiv M p x v :=
  congrFun (jac_mulVec_eq_mderiv line v) i

/-! ### Algebra -/

lemma HasMDerivWithinAt.add (hf : HasMDerivWithinAt M f A s x)
    (hf' : HasMDerivWithinAt M f' A' s x) :
    HasMDerivWithinAt M (fun x => f x + f' x)
      (A + A') s x :=
  ⟨hf.1.add hf'.1⟩

lemma HasMDerivAt.add (hf : HasMDerivAt M f A x)
    (hf' : HasMDerivAt M f' A' x) :
    HasMDerivAt M (fun x => f x + f' x)
      (A + A') x :=
  HasMDerivWithinAt.add hf hf'

lemma mderiv_add (hf : CmAt M 1 f x) (hf' : CmAt M 1 f' x) (v : V m) :
    mderiv M (fun x => f x + f' x) x v =
    mderiv M f x v + mderiv M f' x v := by
  rw [((hf.hasMDerivAt le_rfl).add (hf'.hasMDerivAt le_rfl)).mderiv]
  rfl

lemma HasMDerivWithinAt.neg (hf : HasMDerivWithinAt M f A s x) :
    HasMDerivWithinAt M (fun x => -f x)
      (-A) s x :=
  ⟨hf.1.neg⟩

lemma HasMDerivAt.neg (hf : HasMDerivAt M f A x) :
    HasMDerivAt M (fun x => -f x)
      (-A) x :=
  HasMDerivWithinAt.neg hf

lemma mderiv_neg (hf : CmAt M 1 f x) (v : V m) :
    mderiv M (fun x => -f x) x v =
    -mderiv M f x v := by
  rw [((hf.hasMDerivAt le_rfl).neg).mderiv]
  rfl

lemma HasMDerivWithinAt.sub (hf : HasMDerivWithinAt M f A s x)
    (hf' : HasMDerivWithinAt M f' A' s x) :
    HasMDerivWithinAt M (fun x => f x - f' x)
      (A - A') s x :=
  ⟨hf.1.sub hf'.1⟩

lemma HasMDerivAt.sub (hf : HasMDerivAt M f A x)
    (hf' : HasMDerivAt M f' A' x) :
    HasMDerivAt M (fun x => f x - f' x)
      (A - A') x :=
  HasMDerivWithinAt.sub hf hf'

lemma mderiv_sub (hf : CmAt M 1 f x) (hf' : CmAt M 1 f' x) (v : V m) :
    mderiv M (fun x => f x - f' x) x v =
    mderiv M f x v - mderiv M f' x v := by
  rw [((hf.hasMDerivAt le_rfl).sub (hf'.hasMDerivAt le_rfl)).mderiv]
  rfl

section
variable {p : M → F} {B : V m →L[ℝ] F} {l : M → E →L[ℝ] F}
  {L : V m →L[ℝ] E →L[ℝ] F}

lemma HasMDerivWithinAt.prodMk (hf : HasMDerivWithinAt M f A s x)
    (hp : HasMDerivWithinAt M p B s x) :
    HasMDerivWithinAt M (fun x => (f x, p x))
      (A.prod B) s x :=
  ⟨hf.1.prodMk hp.1⟩

lemma HasMDerivAt.prodMk (hf : HasMDerivAt M f A x)
    (hp : HasMDerivAt M p B x) :
    HasMDerivAt M (fun x => (f x, p x))
      (A.prod B) x :=
  HasMDerivWithinAt.prodMk hf hp

lemma mderiv_prodMk (hf : CmAt M 1 f x) (hp : CmAt M 1 p x) (v : V m) :
    mderiv M (fun x => (f x, p x)) x v =
    (mderiv M f x v, mderiv M p x v) := by
  rw [((hf.hasMDerivAt le_rfl).prodMk (hp.hasMDerivAt le_rfl)).mderiv]
  rfl

lemma HasMDerivWithinAt.clm_apply (hl : HasMDerivWithinAt M l L s x)
    (hf : HasMDerivWithinAt M f A s x) :
    HasMDerivWithinAt M (fun x => l x (f x))
      ((l x).comp A + L.flip (f x)) s x := by
  have h := hl.1.clm_apply hf.1
  simp only [Function.comp_apply, (M.chart x).left_inv (M.mem x)] at h
  exact ⟨h⟩

lemma HasMDerivAt.clm_apply (hl : HasMDerivAt M l L x)
    (hf : HasMDerivAt M f A x) :
    HasMDerivAt M (fun x => l x (f x))
      ((l x).comp A + L.flip (f x)) x :=
  HasMDerivWithinAt.clm_apply hl hf

lemma mderiv_clm_apply (hl : CmAt M 1 l x) (hf : CmAt M 1 f x) (v : V m) :
    mderiv M (fun x => l x (f x)) x v =
    mderiv M l x v (f x) + l x (mderiv M f x v) := by
  rw [((hl.hasMDerivAt le_rfl).clm_apply (hf.hasMDerivAt le_rfl)).mderiv]
  rw [add_comm]
  rfl

end

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {a b : M → R} {B C : V m →L[ℝ] R}

lemma HasMDerivWithinAt.mul (ha : HasMDerivWithinAt M a B s x)
    (hb : HasMDerivWithinAt M b C s x) :
    HasMDerivWithinAt M (fun x => a x * b x)
      (a x • C + MulOpposite.op (b x) • B) s x := by
  have h := ha.1.mul' hb.1
  simp only [Function.comp_apply, (M.chart x).left_inv (M.mem x)] at h
  exact ⟨h⟩

lemma HasMDerivAt.mul (ha : HasMDerivAt M a B x)
    (hb : HasMDerivAt M b C x) :
    HasMDerivAt M (fun x => a x * b x)
      (a x • C + MulOpposite.op (b x) • B) x :=
  HasMDerivWithinAt.mul ha hb

lemma mderiv_mul (ha : CmAt M 1 a x) (hb : CmAt M 1 b x) (v : V m) :
    mderiv M (fun x => a x * b x) x v =
    mderiv M a x v * b x + a x * mderiv M b x v := by
  rw [((ha.hasMDerivAt le_rfl).mul (hb.hasMDerivAt le_rfl)).mderiv]
  rw [add_comm]
  rfl

variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

lemma HasMDerivWithinAt.smul (ha : HasMDerivWithinAt M a B s x)
    (hf : HasMDerivWithinAt M f A s x) :
    HasMDerivWithinAt M (fun x => a x • f x)
      (a x • A + B.smulRight (f x)) s x := by
  have h := ha.1.smul hf.1
  simp only [Function.comp_apply, (M.chart x).left_inv (M.mem x)] at h
  exact ⟨h⟩

lemma HasMDerivAt.smul (ha : HasMDerivAt M a B x)
    (hf : HasMDerivAt M f A x) :
    HasMDerivAt M (fun x => a x • f x)
      (a x • A + B.smulRight (f x)) x :=
  HasMDerivWithinAt.smul ha hf

lemma mderiv_smul (ha : CmAt M 1 a x) (hf : CmAt M 1 f x) (v : V m) :
    mderiv M (fun x => a x • f x) x v =
    mderiv M a x v • f x + a x • mderiv M f x v := by
  rw [((ha.hasMDerivAt le_rfl).smul (hf.hasMDerivAt le_rfl)).mderiv]
  rw [add_comm]
  rfl

end

variable {ι : Type*}

section
variable {g : ι → M → E} {B : ι → V m →L[ℝ] E} {I : Finset ι}

lemma HasMDerivWithinAt.sum (h : ∀ i ∈ I, HasMDerivWithinAt M (g i) (B i) s x) :
    HasMDerivWithinAt M (fun x => ∑ i ∈ I, g i x) (∑ i ∈ I, B i) s x :=
  ⟨HasFDerivWithinAt.fun_sum fun i hi => (h i hi).1⟩

lemma HasMDerivAt.sum (h : ∀ i ∈ I, HasMDerivAt M (g i) (B i) x) :
    HasMDerivAt M (fun x => ∑ i ∈ I, g i x) (∑ i ∈ I, B i) x :=
  HasMDerivWithinAt.sum h

lemma mderiv_sum (h : ∀ i ∈ I, CmAt M 1 (g i) x) (v : V m) :
    mderiv M (fun x => ∑ i ∈ I, g i x) x v = ∑ i ∈ I, mderiv M (g i) x v := by
  rw [(HasMDerivAt.sum (fun i hi => (h i hi).hasMDerivAt le_rfl)).mderiv,
    sum_apply]

end

lemma mderiv_apply [Fintype ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℝ (G i)] {p : M → ∀ i, G i}
    (hp : CmAt M 1 p x) (i : ι) (v : V m) :
    mderiv M (fun x => p x i) x v = mderiv M p x v i :=
  mderiv_clm hp (ContinuousLinearMap.proj i) v

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
