module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyJetBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyPeterCompactIntegral

/-!
# Jet bounds through a compact integral

A jointly bounded family (`JetBound`) gives a locally bounded family of sliced
jets; the sliced jets control the jets of the integral.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section

open Set Filter MeasureTheory
open scoped ContDiff Topology

variable {ι : Type*}

lemma LocBound.tube {X Y : Type*} [TopologicalSpace Y] {l : Filter X}
    {t : Set Y} (ht : IsCompact t) {f : ι → X × Y → ℝ}
    (h : ∀ y ∈ t, LocBound (l ×ˢ 𝓝[t] y) f) :
    ∃ C, ∀ᶠ x in l, ∀ y ∈ t, ∀ i, f i (x,y) ≤ C := by
  apply ht.induction_on (p := fun s => ∃ C, ∀ᶠ x in l, ∀ y ∈ s, ∀ i, f i (x,y) ≤ C)
  · exact ⟨0, Eventually.of_forall fun _ _ hy => hy.elim⟩
  · rintro _ _ hs ⟨C,hC⟩
    exact ⟨C,hC.mono fun _ hx y hy => hx y (hs hy)⟩
  · rintro _ _ ⟨C,hC⟩ ⟨D,hD⟩
    exact ⟨C ⊔ D, (hC.and hD).mono fun _ hx y hy i =>
      hy.elim (fun h => (hx.1 y h i).trans le_sup_left) (fun h => (hx.2 y h i).trans le_sup_right)⟩
  · intro y hy
    obtain ⟨C,hC⟩ := h y hy
    obtain ⟨u,hu,v,hv,H⟩ := Filter.mem_prod_iff.mp hC
    exact ⟨v,hv,C,mem_of_superset hu (fun _ hx y hy => @H (_,y) ⟨hx,hy⟩)⟩

variable {d e : ℕ} {M : Mfd d} {N : Mfd e}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set M} {t : Set N} {k : ℕ∞ω} {n : ℕ}

namespace JetBound

private noncomputable def injectLeft (d e : ℕ) : V d →L[ℝ] V (d+e) :=
  (vprod d e).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

/-- Slicing the joint chart is affine-linear precomposition. -/
private lemma slice_est {x a : M} {y b : N} {f : M → N → E}
    (ha : x ∈ (M.chart a).source) (hb : y ∈ (N.chart b).source)
    (hf : CmAt (M ×ᵐ N) n (Function.uncurry f) (x,y)) :
    chartJet M n a (fun z => f z y) x ≤
      max 1 ‖injectLeft d e‖ ^ n *
        chartJet (M ×ᵐ N) n (a,b) (Function.uncurry f) (x,y) := by
  let P := (M ×ᵐ N).chart (a,b)
  let g := Function.uncurry f ∘ P.symm
  let c := vprod d e (0, N.chart b y)
  let L := injectLeft d e
  have eq z : c + L z = vprod d e (z, N.chart b y) := by
    change _ + vprod d e (z, 0) = _
    simp [c, ← map_add]
  have base : c + L (M.chart a x) = P (x,y) := eq _
  have val z : g (c + L z) = f ((M.chart a).symm z) y := by
    let h (p : V d × V e) := f ((M.chart a).symm p.1) ((N.chart b).symm p.2)
    change h ((vprod d e).symm _) = _
    rw [eq, ContinuousLinearEquiv.symm_apply_apply]
    simp only [h, (N.chart b).left_inv hb]
  have hd : ContDiffAt ℝ n g (c + L (M.chart a x)) := by
    rw [base]
    exact hf.chart_at (show (x,y) ∈ P.source from ⟨⟨ha,hb⟩, trivial⟩)
  have hd' : ContDiffAt ℝ n (fun w => g (c + w)) (L (M.chart a x)) :=
    hd.comp _ (contDiffAt_const.add contDiffAt_id)
  have h := jnorm_comp_clm L hd'
  rw [jnorm_comp_add_left, base] at h
  simp only [val] at h
  exact h

lemma bdd_slice {f : ι → M → N → E} {x a : M} {y : N}
    (h : JetBound (M ×ᵐ N) k n (fun i => Function.uncurry (f i)) (s ×ˢ t))
    (hx : x ∈ s) (hy : y ∈ t) (ha : x ∈ (M.chart a).source) :
    LocBound (𝓝[s ×ˢ t] (x,y))
      (fun i p => chartJet M n a (fun z => f i z p.2) p.1) := by
  let P := (M ×ᵐ N).chart (a,y)
  have hp : (x,y) ∈ P.source := ⟨⟨ha,N.mem y⟩,trivial⟩
  apply ((h.bdd (a,y) (x,y) ⟨hx,hy⟩ hp).const_mul
    (pow_nonneg (le_max_of_le_left zero_le_one) n)).of_le
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (P.open_source.mem_nhds hp)] with p hs hp i
  exact slice_est hp.1.1 hp.1.2 (h.cmAt_n i p hs)

/-! ### Differentiating in flat coordinates -/

private lemma pull_left {x a : M} {y : N} {f : M → N → E}
    (ha : x ∈ (M.chart a).source)
    (hf : CmAt (M ×ᵐ N) k (Function.uncurry f) (x,y)) :
    CmAt (flat d ×ᵐ N) k (Function.uncurry (f ∘ (M.chart a).symm)) (M.chart a x,y) :=
  ⟨fun p hp => hf.chart' (a,p.2) ⟨⟨ha,hp.1.2⟩,trivial⟩⟩

private lemma vprod_test {g : V d × V e → E} {z} :
    ContDiffAt ℝ k (g ∘ (vprod d e).symm) (vprod d e z) ↔ ContDiffAt ℝ k g z := by
  constructor
  · intro h
    have hd := h.comp z (vprod d e).contDiff.contDiffAt
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hd
  · intro h
    exact ContDiffAt.comp _ (by rwa [ContinuousLinearEquiv.symm_apply_apply])
      (vprod d e).symm.contDiff.contDiffAt

private lemma partial_diff {x : V d} {y : N} {f : V d → N → E} {l : ℕ∞ω}
    (hf : CmAt (flat d ×ᵐ N) k (Function.uncurry f) (x,y)) (hl : l+1 ≤ k) :
    CmAt (flat d ×ᵐ N) l (fun p => _root_.fderiv ℝ (fun z => f z p.2) p.1) (x,y) := by
  refine ⟨fun p hp => contDiffWithinAt_univ.mpr ?_⟩
  let c := N.chart p.2
  have hd : ContDiffAt ℝ k (fun w => f w.1 (c.symm w.2)) (x,c y) :=
    vprod_test.mp (hf.chart_at hp)
  have hd' : ContDiffAt ℝ l
      (fun w => _root_.fderiv ℝ (fun z => f z (c.symm w.2)) w.1) (x,c y) :=
    ContDiffAt.fderiv (f := fun w : V d × V e => fun z => f z (c.symm w.2))
      (hd.comp ((x,c y),x) (contDiffAt_snd.prodMk contDiffAt_fst.snd)) contDiffAt_fst hl
  exact vprod_test.mpr hd'

section
variable [MeasurableSpace N] [OpensMeasurableSpace N]
  {μ : Measure N} [IsFiniteMeasureOnCompacts μ]

omit [OpensMeasurableSpace N] in
private lemma value_bound {f : V d → N → E} {x : V d} {C : ℝ}
    (ht : IsCompact t)
    (hb : ∀ y ∈ t, jnorm n (fun z => f z y) x ≤ C) :
    ‖∫ y in t, f x y ∂μ‖ ≤ C * μ.real t :=
  norm_setIntegral_le_of_norm_le_const ht.measure_lt_top
    fun y hy => (norm_le_jnorm n (fun z => f z y) x).trans (hb y hy)

private lemma flat_integral {f : V d → N → E} {x : V d} {C : ℝ}
    (ht : IsCompact t)
    (hf : ∀ᶠ z in 𝓝 x, ∀ y ∈ t, CmAt (flat d ×ᵐ N) n (Function.uncurry f) (z,y))
    (hb : ∀ y ∈ t, jnorm n (fun z => f z y) x ≤ C) :
    jnorm n (fun z => ∫ y in t, f z y ∂μ) x ≤ C * μ.real t := by
  induction n generalizing E with
  | zero =>
    rw [jnorm_zero]
    exact value_bound ht hb
  | succ n ih =>
    rw [Nat.cast_succ] at hf
    let g z y := _root_.fderiv ℝ (fun a => f a y) z
    have he : _root_.fderiv ℝ (fun z => ∫ y in t, f z y ∂μ) =ᶠ[𝓝 x] fun z => ∫ y in t, g z y ∂μ := by
      filter_upwards [hf] with z hz
      have e := mderiv_setIntegral_compact (μ := μ) ht (fun y hy => (hz y hy).of_le le_add_self)
      unfold mderiv at e
      exact e
    rw [jnorm_succ', jnorm_congr he]
    exact max_le (value_bound ht hb)
      (ih (hf.mono fun _ hz y hy => partial_diff (hz y hy) le_rfl)
        fun y hy => jnorm_fderiv_le.trans (hb y hy))

lemma chartJet_integral {f : M → N → E} {x a : M} {C : ℝ}
    (ht : IsCompact t) (ha : x ∈ (M.chart a).source)
    (hf : ∀ᶠ z in 𝓝 x, ∀ y ∈ t, CmAt (M ×ᵐ N) n (Function.uncurry f) (z,y))
    (hb : ∀ y ∈ t, chartJet M n a (fun z => f z y) x ≤ C) :
    chartJet M n a (fun z => ∫ y in t, f z y ∂μ) x ≤ C * μ.real t := by
  refine flat_integral (f := f ∘ (M.chart a).symm) ht ?_ hb
  let c := M.chart a
  filter_upwards [c.open_target.mem_nhds (c.map_source ha),
    (c.tendsto_symm ha).eventually hf] with z hz h y hy
  have hd := pull_left (c.map_target hz) (h y hy)
  rwa [c.right_inv hz] at hd

lemma setIntegral {f : ι → M → N → E}
    (h : JetBound (M ×ᵐ N) k n (fun i => Function.uncurry (f i)) (s ×ˢ t))
    (hk : k ≤ ∞) (ht : IsCompact t) :
    JetBound M k n (fun i x => ∫ y in t, f i x y ∂μ) s := by
  have H (i x) (hx : x ∈ s) :
      ∀ᶠ z in 𝓝 x, ∀ y ∈ t, CmAt (M ×ᵐ N) k (Function.uncurry (f i)) (z,y) :=
    ht.eventually_forall_of_forall_eventually fun y hy => h.near i (x,y) ⟨hx,hy⟩
  refine ⟨h.le, fun i x hx => (H i x hx).mono fun _ => cmAt_setIntegral_compact hk ht, ?_⟩
  intro a x hx ha
  have B y hy := h.bdd_slice hx (y := y) hy ha
  simp only [nhdsWithin_prod_eq] at B
  obtain ⟨C,hC⟩ := LocBound.tube ht B
  refine ⟨C * μ.real t, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((M.chart a).open_source.mem_nhds ha),
    hC] with z hz ha hb i
  exact chartJet_integral ht ha
    ((H i z hz).mono fun _ hu y hy => (hu y hy).of_le h.le)
    (fun y hy => hb y hy i)

lemma integral [CompactSpace N] {f : ι → M → N → E}
    (h : JetBound (M ×ᵐ N) k n (fun i => Function.uncurry (f i)) (s ×ˢ univ))
    (hk : k ≤ ∞) :
    JetBound M k n (fun i x => ∫ y, f i x y ∂μ) s := by
  simpa only [setIntegral_univ] using h.setIntegral (μ := μ) hk isCompact_univ

end

lemma intervalIntegral {a b : ℝ} {f : ι → M → ℝ → E}
    (h : JetBound (M ×ᵐ line) k n (fun i => Function.uncurry (f i)) (s ×ˢ uIcc a b))
    (hk : k ≤ ∞) :
    JetBound M k n (fun i x => ∫ y in a..b, f i x y) s := by
  rcases le_total a b with he | he
  · rw [uIcc_of_le he] at h
    simp only [intervalIntegral.integral_of_le he, ← integral_Icc_eq_integral_Ioc]
    exact h.setIntegral hk isCompact_Icc
  · rw [uIcc_of_ge he] at h
    simp only [intervalIntegral.integral_of_ge he, ← integral_Icc_eq_integral_Ioc]
    exact (h.setIntegral hk isCompact_Icc).neg

end JetBound

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
