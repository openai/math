module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCd

/-!
# Jacobian matrices
Basic API (including within sets), chain rule, charts.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section
open Extensions

open Set Filter Topology
open scoped ContDiff

open scoped Matrix

variable {m n p : ℕ} {M : Mfd m} {N : Mfd n} {P : Mfd p} {k : ℕ∞ω}
  {f f' : M → N} {g : N → P} {s t : Set M} {u : Set N} {x : M}
  {A A' : Mat n m} {B : Mat p n}

/-! ### Topology -/

lemma Mfd.local_basis (hs : s ∈ 𝓝 x) :
    ∃ t ∈ 𝓝 x, t ⊆ s ∧ IsCompact t ∧ IsPathConnected t := by
  let e := M.chart x
  have hx : x ∈ e.source := M.mem x
  have hn := e.open_target.mem_nhds (e.map_source hx)
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hn (e.tendsto_symm hx hs))
  have hc := e.continuousOn_symm.mono (h.trans inter_subset_left)
  have ht := e.symm.image_mem_nhds (e.map_source hx) (Metric.closedBall_mem_nhds _ hr)
  rw [e.left_inv hx] at ht
  exact ⟨_, ht, image_subset_iff.mpr (h.trans inter_subset_right),
    (isCompact_closedBall ..).image_of_continuousOn hc,
    ((convex_closedBall ..).isPathConnected ⟨_, Metric.mem_closedBall_self hr.le⟩).image' hc⟩

instance : LocallyCompactSpace M := by
  constructor
  intro x s hs
  obtain ⟨t, ht, hts, hc, -⟩ := Mfd.local_basis hs
  exact ⟨t, ht, hts, hc⟩

instance : LocallyPathConnectedSpace M := by
  refine ⟨fun x => hasBasis_iff.mpr (fun s => ⟨?_, ?_⟩)⟩
  · intro hs
    obtain ⟨t, ht, hts, -, hp⟩ := Mfd.local_basis hs
    exact ⟨t, ⟨ht, hp⟩, hts⟩
  · rintro ⟨t, ⟨ht, -⟩, hts⟩
    exact mem_of_superset ht hts

/-! ### Matrix conversion -/

lemma matCL_apply (A : Mat n m) (x : V m) : matCL n m A x = A *ᵥ x := rfl

lemma matCL_mul (B : Mat p n) (A : Mat n m) :
    matCL p m (B * A) = (matCL p n B).comp (matCL n m A) :=
  ContinuousLinearMap.ext fun v => (Matrix.mulVec_mulVec v B A).symm

lemma matCL_one : matCL m m 1 = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v => Matrix.one_mulVec v

lemma matCL_symm_mulVec (f : V m →L[ℝ] V n) (x : V m) :
    (matCL n m).symm f *ᵥ x = f x := by
  rw [← matCL_apply, ContinuousLinearEquiv.apply_symm_apply]

lemma matCL_symm_apply (f : V m →L[ℝ] V n) (i : Fin n) (j : Fin m) :
    (matCL n m).symm f i j = f (Pi.single j 1) i := by
  rw [← matCL_symm_mulVec, Matrix.mulVec_single_one]; rfl

/-! ### Jacobians -/

lemma HasJacWithinAt.continuousWithinAt (h : HasJacWithinAt M N f A s x) :
    ContinuousWithinAt f s x := h.1

lemma HasJacAt.continuousAt (h : HasJacAt M N f A x) : ContinuousAt f x :=
  (continuousWithinAt_univ ..).mp h.1

lemma HasJacWithinAt.mono_of_mem_nhdsWithin (h : HasJacWithinAt M N f A s x)
    (hs : s ∈ 𝓝[t] x) : HasJacWithinAt M N f A t x :=
  ⟨h.1.mono_of_mem_nhdsWithin hs, h.2.mono_of_mem_nhdsWithin
    ((M.chart x).tendsto_symm_nhdsWithin _ (M.mem x) hs)⟩

lemma HasJacWithinAt.mono (h : HasJacWithinAt M N f A s x) (ht : t ⊆ s) :
    HasJacWithinAt M N f A t x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin ht)

lemma HasJacAt.hasJacWithinAt (h : HasJacAt M N f A x) : HasJacWithinAt M N f A s x :=
  HasJacWithinAt.mono h (subset_univ _)

lemma HasJacWithinAt.hasJacAt (h : HasJacWithinAt M N f A s x) (hs : s ∈ 𝓝 x) :
    HasJacAt M N f A x :=
  h.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)

private lemma ic_congr (he : f' =ᶠ[𝓝[s] x] f) (hx : f' x = f x) :
    let e := M.chart x
    let F := inCharts M N f x (f x)
    let F' := inCharts M N f' x (f' x)
    F' =ᶠ[𝓝[e.symm ⁻¹' s] (e x)] F ∧ F' (e x) = F (e x) := by
  rw [hx]
  constructor
  · exact (he.comp_tendsto ((M.chart x).tendsto_symm_nhdsWithin _ (M.mem x))).fun_comp _
  · simp only [inCharts, Function.comp_apply, (M.chart x).left_inv (M.mem x), hx]

lemma HasJacWithinAt.congr_of_eventuallyEq (h : HasJacWithinAt M N f A s x)
    (he : f' =ᶠ[𝓝[s] x] f) (hx : f' x = f x) : HasJacWithinAt M N f' A s x :=
  ⟨h.1.congr_of_eventuallyEq he hx,
    h.2.congr_of_eventuallyEq (ic_congr he hx).1 (ic_congr he hx).2⟩

lemma HasJacWithinAt.congr_of_eventuallyEq_of_mem (h : HasJacWithinAt M N f A s x)
    (he : f' =ᶠ[𝓝[s] x] f) (hx : x ∈ s) : HasJacWithinAt M N f' A s x :=
  h.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hx)

lemma HasJacAt.congr_of_eventuallyEq (h : HasJacAt M N f A x)
    (he : f' =ᶠ[𝓝 x] f) : HasJacAt M N f' A x :=
  HasJacWithinAt.congr_of_eventuallyEq h (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds

lemma jacWithin_of_mem_nhds (hs : s ∈ 𝓝 x) : jacWithin M N f s x = jac M N f x :=
  congrArg _ (fderivWithin_of_mem_nhds ((M.chart x).tendsto_symm (M.mem x) hs))

lemma jacWithin_univ : jacWithin M N f univ x = jac M N f x :=
  jacWithin_of_mem_nhds univ_mem

lemma jacWithin_congr (he : f =ᶠ[𝓝[s] x] f') (hx : f x = f' x) :
    jacWithin M N f s x = jacWithin M N f' s x :=
  congrArg _ ((ic_congr he hx).1.fderivWithin_eq (ic_congr he hx).2)

lemma jac_congr (he : f =ᶠ[𝓝 x] f') : jac M N f x = jac M N f' x := by
  rw [← jacWithin_univ, ← jacWithin_univ]
  exact jacWithin_congr (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds

lemma uniqueJacWithinAt_of_mem_nhds (hs : s ∈ 𝓝 x) : UniqueJacWithinAt M s x :=
  uniqueDiffWithinAt_of_mem_nhds ((M.chart x).tendsto_symm (M.mem x) hs)

lemma uniqueJacOn_of_isOpen (hs : IsOpen s) : UniqueJacOn M s :=
  fun _ hx => uniqueJacWithinAt_of_mem_nhds (hs.mem_nhds hx)

lemma UniqueJacWithinAt.mono_of_mem_nhdsWithin (hs : UniqueJacWithinAt M s x)
    (ht : t ∈ 𝓝[s] x) : UniqueJacWithinAt M t x :=
  (UniqueDiffWithinAt.inter' hs
    ((M.chart x).tendsto_symm_nhdsWithin _ (M.mem x) ht)).mono inter_subset_right

lemma UniqueJacWithinAt.mono (hs : UniqueJacWithinAt M s x) (ht : s ⊆ t) :
    UniqueJacWithinAt M t x :=
  UniqueDiffWithinAt.mono hs (preimage_mono ht)

lemma HasJacWithinAt.jacWithin (h : HasJacWithinAt M N f A s x) (hs : UniqueJacWithinAt M s x) :
    jacWithin M N f s x = A := by
  rw [SmoothBranching.jacWithin, h.2.fderivWithin hs, ContinuousLinearEquiv.symm_apply_apply]

lemma HasJacWithinAt.unique (h : HasJacWithinAt M N f A s x) (hs : UniqueJacWithinAt M s x)
    (h' : HasJacWithinAt M N f A' s x) : A = A' :=
  (h.jacWithin hs).symm.trans (h'.jacWithin hs)

lemma HasJacAt.jac (h : HasJacAt M N f A x) : jac M N f x = A :=
  jacWithin_univ.symm.trans
    (HasJacWithinAt.jacWithin h (uniqueJacWithinAt_of_mem_nhds univ_mem))

lemma HasJacAt.unique (h : HasJacAt M N f A x) (h' : HasJacAt M N f A' x) : A = A' :=
  h.jac.symm.trans h'.jac

lemma CdWithinAt.hasJacWithinAt (h : CdWithinAt M N k f s x) (hk : 1 ≤ k) :
    HasJacWithinAt M N f (jacWithin M N f s x) s x := by
  refine ⟨h.1, ?_⟩
  rw [jacWithin, ContinuousLinearEquiv.apply_symm_apply]
  exact ((h.2 _ _ (M.mem _) (N.mem _)).differentiableWithinAt
    (zero_lt_one.trans_le hk).ne').hasFDerivWithinAt

lemma CdAt.hasJacAt (h : CdAt M N k f x) (hk : 1 ≤ k) :
    HasJacAt M N f (jac M N f x) x := by
  rw [← jacWithin_univ]
  exact CdWithinAt.hasJacWithinAt h hk

lemma hasJacAt_id : HasJacAt M M id 1 x := by
  refine ⟨continuousWithinAt_id, ?_⟩
  rw [matCL_one, preimage_univ, hasFDerivWithinAt_univ]
  let e := M.chart x
  exact (hasFDerivAt_id _).congr_of_eventuallyEq
    (mem_of_superset (e.open_target.mem_nhds (e.map_source (M.mem x))) (fun _ h => e.right_inv h))

lemma hasJacAt_const {y : N} : HasJacAt M N (fun _ => y) 0 x := by
  refine ⟨continuousWithinAt_const, ?_⟩
  rw [map_zero]
  exact hasFDerivWithinAt_const (N.chart y y) _ _

lemma jac_id : jac M M id x = 1 := hasJacAt_id.jac

lemma jac_const {y : N} : jac M N (fun _ => y) x = 0 := hasJacAt_const.jac

/-! ### Chain rule -/

lemma HasJacWithinAt.comp (x : M) (hg : HasJacWithinAt N P g B u (f x))
    (hf : HasJacWithinAt M N f A s x) (h : MapsTo f s u) :
    HasJacWithinAt M P (g ∘ f) (B * A) s x := by
  refine ⟨hg.1.comp hf.1 h, ?_⟩
  rw [matCL_mul]
  obtain ⟨S, hS, hx, hm, he⟩ := inCharts_comp_aux (g := g) (M.mem x) (g (f x)) hf.1 h
  have hy : N.chart (f x) (f x) = inCharts M N f x (f x) (M.chart x x) := by
    simp only [inCharts, Function.comp_apply, (M.chart x).left_inv (M.mem x)]
  have hg' := hg.2
  rw [hy] at hg'
  have H := hg'.comp _ (hf.2.mono hS) hm
  exact (H.congr (fun _ hy => he (Or.inr hy)) (he (Or.inl rfl))).mono_of_mem_nhdsWithin hx

lemma HasJacAt.comp (x : M) (hg : HasJacAt N P g B (f x)) (hf : HasJacAt M N f A x) :
    HasJacAt M P (g ∘ f) (B * A) x :=
  HasJacWithinAt.comp x hg hf (mapsTo_univ _ _)

lemma HasJacAt.comp_hasJacWithinAt (x : M) (hg : HasJacAt N P g B (f x))
    (hf : HasJacWithinAt M N f A s x) : HasJacWithinAt M P (g ∘ f) (B * A) s x :=
  HasJacWithinAt.comp x hg hf (mapsTo_univ _ _)

lemma jac_comp (x : M) (hg : CdAt N P 1 g (f x)) (hf : CdAt M N 1 f x) :
    jac M P (g ∘ f) x = jac N P g (f x) * jac M N f x :=
  ((hg.hasJacAt le_rfl).comp x (hf.hasJacAt le_rfl)).jac

lemma jacWithin_comp (x : M) (hg : CdWithinAt N P 1 g u (f x))
    (hf : CdWithinAt M N 1 f s x) (h : MapsTo f s u) (hs : UniqueJacWithinAt M s x) :
    jacWithin M P (g ∘ f) s x = jacWithin N P g u (f x) * jacWithin M N f s x :=
  ((hg.hasJacWithinAt le_rfl).comp x (hf.hasJacWithinAt le_rfl) h).jacWithin hs

/-! ### Flat space -/

section Flat
variable {F : V m → V n} {S : Set (V m)} {z : V m}

lemma hasJacWithinAt_flat_iff :
    HasJacWithinAt (flat m) (flat n) F A S z ↔ HasFDerivWithinAt F (matCL n m A) S z :=
  ⟨fun h => h.2, fun h => ⟨h.continuousWithinAt, h⟩⟩

lemma hasJacAt_flat_iff :
    HasJacAt (flat m) (flat n) F A z ↔ HasFDerivAt F (matCL n m A) z :=
  hasJacWithinAt_flat_iff.trans hasFDerivWithinAt_univ

lemma jacWithin_flat :
    jacWithin (flat m) (flat n) F S z = (matCL n m).symm (fderivWithin ℝ F S z) := rfl

lemma jac_flat : jac (flat m) (flat n) F z = (matCL n m).symm (fderiv ℝ F z) := rfl

lemma jacWithin_flat_mulVec (v : V m) :
    jacWithin (flat m) (flat n) F S z *ᵥ v = fderivWithin ℝ F S z v :=
  matCL_symm_mulVec _ _

lemma jac_flat_mulVec (v : V m) : jac (flat m) (flat n) F z *ᵥ v = fderiv ℝ F z v :=
  matCL_symm_mulVec _ _

lemma uniqueJacWithinAt_flat_iff :
    UniqueJacWithinAt (flat m) S z ↔ UniqueDiffWithinAt ℝ S z := Iff.rfl

end Flat

/-! ### Charts -/

lemma jac_left_inv {h : N → M} (hf : CdAt M N 1 f x) (hh : CdAt N M 1 h (f x))
    (hi : h ∘ f =ᶠ[𝓝 x] id) : jac N M h (f x) * jac M N f x = 1 := by
  rw [← jac_comp x hh hf, jac_congr hi, jac_id]

variable {e : OpenPartialHomeomorph M (V m)} {d : OpenPartialHomeomorph N (V n)}

lemma IsChart.jac_left_inv (he : IsChart M 1 e) (hx : x ∈ e.source) :
    jac (flat m) M e.symm (e x) * jac M (flat m) e x = 1 :=
  SmoothBranching.jac_left_inv (he.cdAt hx) (he.symm_cdAt (e.map_source hx))
    (mem_of_superset (e.open_source.mem_nhds hx) (fun _ hy => e.left_inv hy))

lemma IsChart.jac_right_inv (he : IsChart M 1 e) (hx : x ∈ e.source) :
    jac M (flat m) e x * jac (flat m) M e.symm (e x) = 1 :=
  mul_eq_one_comm.mp (he.jac_left_inv hx)

lemma IsChart.det_jac_ne (he : IsChart M 1 e) (hx : x ∈ e.source) :
    (jac M (flat m) e x).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (he.jac_left_inv hx)

lemma IsChart.jac_symm (he : IsChart M 1 e) (hx : x ∈ e.source) :
    jac (flat m) M e.symm (e x) = (jac M (flat m) e x)⁻¹ :=
  (Matrix.inv_eq_left_inv (he.jac_left_inv hx)).symm

lemma hasJacAt_chart : HasJacAt M (flat m) (M.chart x) 1 x :=
  ⟨((M.chart x).continuousAt (M.mem x)).continuousWithinAt,
    (hasJacAt_id (M := M) (x := x)).2⟩

lemma jac_chart : jac M (flat m) (M.chart x) x = 1 := hasJacAt_chart.jac

lemma jac_chart_symm : jac (flat m) M (M.chart x).symm (M.chart x x) = 1 := by
  rw [(M.isChart x).jac_symm (M.mem x), jac_chart, inv_one]

lemma hasJacAt_chart_symm : HasJacAt (flat m) M (M.chart x).symm 1 (M.chart x x) :=
  jac_chart_symm (x := x) ▸
    ((M.isChart x).symm_cdAt ((M.chart x).map_source (M.mem x))).hasJacAt le_rfl

lemma hasJacWithinAt_iff_source (he : IsChart M 1 e) (hx : x ∈ e.source) :
    HasJacWithinAt M N f A s x ↔
      HasJacWithinAt (flat m) N (f ∘ e.symm) (A * jac (flat m) M e.symm (e x))
        (e.symm ⁻¹' s) (e x) := by
  constructor
  · intro h
    have h' : HasJacWithinAt M N f A s (e.symm (e x)) := by rwa [e.left_inv hx]
    exact h'.comp _ ((he.symm_cdAt (e.map_source hx)).hasJacAt le_rfl).hasJacWithinAt (fun _ h => h)
  · intro h
    have hs : e.source ∈ 𝓝[s] x := mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx)
    have hm : MapsTo e (s ∩ e.source) (e.symm ⁻¹' s) := by
      intro y hy
      simpa only [mem_preimage, e.left_inv hy.2] using hy.1
    have H := (h.comp x ((he.cdAt hx).hasJacAt le_rfl).hasJacWithinAt hm).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin hs)
    rw [Matrix.mul_assoc, he.jac_left_inv hx, Matrix.mul_one] at H
    exact H.congr_of_eventuallyEq
      (mem_of_superset hs (fun _ hy => congrArg f (e.left_inv hy).symm))
      (congrArg f (e.left_inv hx).symm)

lemma hasJacWithinAt_of_target (hd : IsChart N 1 d)
    (hx : f x ∈ d.source) (hs : f ⁻¹' d.source ∈ 𝓝[s] x)
    (h : HasJacWithinAt M (flat n) (d ∘ f) (jac N (flat n) d (f x) * A) s x) :
    HasJacWithinAt M N f A s x := by
  have H := ((hd.symm_cdAt (d.map_source hx)).hasJacAt le_rfl).comp_hasJacWithinAt x h
  rw [← Matrix.mul_assoc, hd.jac_left_inv hx, Matrix.one_mul] at H
  exact H.congr_of_eventuallyEq
    (mem_of_superset hs (fun _ hy => (d.left_inv hy).symm))
    (d.left_inv hx).symm

lemma hasJacWithinAt_iff_target (hd : IsChart N 1 d) (hx : f x ∈ d.source) :
    HasJacWithinAt M N f A s x ↔ ContinuousWithinAt f s x ∧
      HasJacWithinAt M (flat n) (d ∘ f) (jac N (flat n) d (f x) * A) s x := by
  refine ⟨fun h => ⟨h.1, ((hd.cdAt hx).hasJacAt le_rfl).comp_hasJacWithinAt x h⟩, ?_⟩
  rintro ⟨hc, h⟩
  exact hasJacWithinAt_of_target hd hx (hc (d.open_source.mem_nhds hx)) h

lemma hasJacAt_iff_source (he : IsChart M 1 e) (hx : x ∈ e.source) :
    HasJacAt M N f A x ↔
      HasJacAt (flat m) N (f ∘ e.symm) (A * jac (flat m) M e.symm (e x)) (e x) :=
  hasJacWithinAt_iff_source he hx

lemma hasJacAt_iff_target (hd : IsChart N 1 d) (hx : f x ∈ d.source) :
    HasJacAt M N f A x ↔ ContinuousAt f x ∧
      HasJacAt M (flat n) (d ∘ f) (jac N (flat n) d (f x) * A) x :=
  (hasJacWithinAt_iff_target hd hx).trans (and_congr (continuousWithinAt_univ ..) Iff.rfl)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
