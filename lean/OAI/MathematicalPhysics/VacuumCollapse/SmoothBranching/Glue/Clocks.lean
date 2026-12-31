module
import Mathlib.Analysis.Calculus.ContDiff.RCLike

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Clock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Approximation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar

/-!
# Clocks in the gluing arguments

Common-side comparison by straightening the marked hypersurface using a
timelike transverse direction. Also: preserving clocks under smoothing,
using compactness of any family of directions to remain strictly positive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue

set_option autoImplicit false

section

open Set Filter
open scoped Topology Matrix ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

namespace Tab
open SmoothBranching.Extensions

variable {X : Tab} {m : V 3 → X.N} {z : V 3} {t t' : X.N → ℝ}

private lemma extend (hm : CdAt (flat 3) X.N 1 m z) (v : V 4) :
    ∃ F, CdAt (flat 4) X.N 1 F (tx 0 z) ∧
      jac (flat 4) X.N F (tx 0 z) = prependCol v (jac (flat 3) X.N m z) ∧
      ∀ᶠ y in 𝓝 z, F (tx 0 y) = m y := by
  let e := X.N.chart (m z)
  have he := X.N.isChart (m z)
  have hz : m z ∈ e.source := X.N.mem _
  have hc : ContDiffAt ℝ 1 (e ∘ m) z :=
    cdAt_flat_iff.mp ((he.cdAt hz).comp _ hm)
  have hj : HasFDerivAt (e ∘ m) (matCL 4 3 (jac (flat 3) X.N m z)) z := by
    have h := ((he.cdAt hz).hasJacAt le_rfl).comp _ (hm.hasJacAt le_rfl)
    rw [jac_chart, Matrix.one_mul] at h
    exact hasJacAt_flat_iff.mp h
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight v
  let g (p : V 4) := L p + (e ∘ m) (sp p)
  have z0 y : g (tx 0 y) = e (m y) := by
    change (0 : ℝ) • v + e (m (sp (tx 0 y))) = _
    rw [sp_tx, zero_smul, zero_add]
  have ht : g (tx 0 z) ∈ e.target := by rw [z0]; exact e.map_source hz
  rw [← sp_tx 0 z] at hc
  have cg : ContDiffAt ℝ 1 g (tx 0 z) :=
    L.contDiff.contDiffAt.add (hc.comp _ contDiff_sp.contDiffAt)
  refine ⟨e.symm ∘ g, (he.symm_cdAt ht).comp _ (cdAt_flat_iff.mpr cg), ?_, ?_⟩
  · have hj' : HasFDerivAt (e ∘ m) (matCL 4 3 (jac (flat 3) X.N m z)) (spCLM 3 (tx 0 z)) := by
      rwa [spCLM_apply, sp_tx]
    have dg := L.hasFDerivAt.add (hj'.comp _ (spCLM 3).hasFDerivAt)
    rw [jac_comp _ (he.symm_cdAt ht) (cdAt_flat_iff.mpr cg), z0, jac_chart_symm, one_mul]
    refine HasJacAt.jac (hasJacAt_flat_iff.mpr (dg.congr_fderiv ?_))
    ext1 p
    exact (prependCol_mulVec ..).symm
  · filter_upwards [hm.continuousAt (e.open_source.mem_nhds hz)] with y hy
    rw [Function.comp_apply, z0, e.left_inv hy]

private lemma direction {F : V 4 → X.N} {x}
    (hF : CdAt (flat 4) X.N 1 F x) (ht : CdAt X.N line 1 t (F x)) (a : V 4) :
    (jac X.N line t (F x) *ᵥ (jac (flat 4) X.N F x *ᵥ a)) 0 = fderiv ℝ (t ∘ F) x a := by
  rw [Matrix.mulVec_mulVec, ← jac_comp _ ht hF, jac_mulVec]
  rfl

private lemma exists_clock (hm : CdAt (flat 3) X.N 1 m z)
    (hp : (X.h.first (flat 3) m z).PosDef) (hg : (X.h.cone (m z)).Good) :
    ∃ t, X.Clock m z t := by
  obtain ⟨v, hv⟩ := hg.exists_time
  obtain ⟨F, hF, jF, germ⟩ := extend hm v
  have det : (jac (flat 4) X.N F (tx 0 z)).det ≠ 0 := by
    rw [jF]
    exact hg.prepend_det_ne hp hv
  obtain ⟨e, he, eq, cd⟩ := hF.local_inverse le_rfl det
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let t := L ∘ e.symm
  have hL (x) : CdAt (flat 4) line 1 L x :=
    (cdAt_iff_contDiffAt (flat 4) line).mpr L.contDiff.contDiffAt
  have ct : CdAt X.N line 1 t (F (tx 0 z)) := (hL _).comp _ cd
  have eq' : t ∘ F =ᶠ[𝓝 (tx 0 z)] L := by
    filter_upwards [e.open_source.mem_nhds he] with y hy
    exact congrArg L ((congrArg _ (eq hy)).trans (e.left_inv hy))
  refine ⟨t, ⟨germ.self_of_nhds ▸ ct, ?_⟩, ?_⟩
  · intro w hw nw
    obtain ⟨a, rfl⟩ := mulVec_surjective_iff_det_ne.mpr det w
    have ha : a ≠ 0 := by rintro rfl; exact nw (Matrix.mulVec_zero _)
    rw [← germ.self_of_nhds, direction hF ct, eq'.fderiv_eq, L.fderiv]
    have hc := ((X.h.cone (m z)).pull_causal det).mpr hw
    rw [jF, hg.pull_prepend hp hv] at hc
    exact (hg.sliced_prepend hp hv).causal_pos hc ha
  · have cont : ContinuousAt (tx 0) z := continuousAt_const.tx continuousAt_id
    filter_upwards [cont.eventually eq', germ] with y he hy
    rw [← hy]; exact he

private lemma sign (f : V 4 → ℝ)
    (hf : ContDiffAt ℝ 1 f (tx 0 z))
    (hz : ∀ᶠ y in 𝓝 z, f (tx 0 y) = 0)
    (hd : 0 < fderiv ℝ f (tx 0 z) (tx 1 0)) :
    ∀ᶠ p in 𝓝 (tx 0 z), (f p ≤ 0 ↔ p 0 ≤ 0) ∧ (0 ≤ f p ↔ 0 ≤ p 0) := by
  have hs : Tendsto sp (𝓝 (tx 0 z)) (𝓝 z) := by
    simpa using continuous_sp.tendsto (tx 0 z)
  have ht := (show ContinuousAt (tx 0) z from continuousAt_const.tx continuousAt_id).tendsto.comp hs
  filter_upwards [hs.eventually hz, (tendsto_id.prodMk_nhds ht).eventually
    ((hf.hasStrictFDerivAt one_ne_zero).isLittleO.bound (half_pos hd))] with p hz' h
  have diff : p - tx 0 (sp p) = p 0 • tx (n := 3) 1 0 := by
    rw [← tx_smul, mul_one, smul_zero]
    exact sub_eq_iff_eq_add.mpr (by rw [← tx_add, add_zero, zero_add, tx_sp])
  simp only [id_eq, Function.comp_apply, hz', sub_zero, diff, map_smul, smul_eq_mul,
    Real.norm_eq_abs, norm_smul, norm_tx] at h
  norm_num at h
  obtain ⟨lo, hi⟩ := abs_le.mp h
  rcases lt_trichotomy (p 0) 0 with hn | he | hp
  · rw [abs_of_neg hn] at hi
    have n : f p < 0 := by linarith only [hi, mul_neg_of_neg_of_pos hn hd]
    simp [hn.le, hn.not_ge, n.le, n.not_ge]
  · rw [he] at h ⊢
    simp at h
    simp [h]
  · rw [abs_of_pos hp] at lo
    have q : 0 < f p := by linarith only [lo, mul_pos hp hd]
    simp [hp.le, hp.not_ge, q.le, q.not_ge]

public lemma Clock.agree (ht : X.Clock m z t) (ht' : X.Clock m z t')
    (hm : CdAt (flat 3) X.N 1 m z)
    (hp : (X.h.first (flat 3) m z).PosDef) (hg : (X.h.cone (m z)).Good) :
    ∀ᶠ x in 𝓝 (m z), (t x ≤ 0 ↔ t' x ≤ 0) ∧ (0 ≤ t x ↔ 0 ≤ t' x) := by
  obtain ⟨v, hv⟩ := hg.exists_time
  obtain ⟨F, hF, jF, germ⟩ := extend hm v
  have det : (jac (flat 4) X.N F (tx 0 z)).det ≠ 0 := by
    rw [jF]
    exact hg.prepend_det_ne hp hv
  have H {t} (ht : X.Clock m z t) : ∀ᶠ p in 𝓝 (tx 0 z),
      (t (F p) ≤ 0 ↔ p 0 ≤ 0) ∧ (0 ≤ t (F p) ↔ 0 ≤ p 0) := by
    have c : CdAt X.N line 1 t (F (tx 0 z)) := germ.self_of_nhds.symm ▸ ht.1.cdAt
    apply sign (t ∘ F) ((cdAt_iff_contDiffAt (flat 4) line).mp (c.comp _ hF))
    · filter_upwards [ht.2, germ] with y hy he
      rwa [Function.comp_apply, he]
    · rw [← direction hF c, jF, germ.self_of_nhds, prependCol_mulVec, sp_tx, Matrix.mulVec_zero,
        add_zero, show tx 1 (0 : V 3) 0 = 1 from rfl, one_smul]
      exact ht.1.pos v (hg.causal_of_time hv) (hg.ne_zero hv)
  rw [← germ.self_of_nhds, ← hF.map_nhds_eq le_rfl det, eventually_map]
  filter_upwards [H ht, H ht'] with p h h' using ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩

end Tab

/-! ### Smoothing clocks with compact directional constraints -/

namespace Atlas

variable {M : Mfd 4} {k : ℕ∞ω} {t : M → ℝ} {D : Set (Tangent M)} {U B : Set M}

private noncomputable def slope (t : M → ℝ) (v : Tangent M) :=
  (jac M line t v.base *ᵥ v.vec) 0

private lemma slope_eq {e} (he : IsChart M 1 e)
    {v : Tangent M} (hv : v.base ∈ e.source)
    {d : V 4 → ℝ} (hd : CdAt (flat 4) line 1 d (e v.base))
    (eq : t =ᶠ[𝓝 v.base] d ∘ e) :
    slope t v = fderiv ℝ d (e v.base) (Tangent.coord M e v) := by
  rw [slope, jac_congr eq, jac_comp _ hd (he.cdAt hv), ← Matrix.mulVec_mulVec, jac_mulVec]
  rfl

private lemma test_at (hr : Reg M k) (hk₁ : 1 ≤ k) (hv : IsCompact D)
    (ht : ∀ v ∈ D, CdAt M line 1 t v.base)
    (hp : ∀ v ∈ D, 0 < slope t v)
    (x : M) :
    ∃ s : Test M k U, x ∈ s.R ∧
      ∀ v ∈ D, v.base ∈ s.R → s.ε * ‖Tangent.coord M s.e v‖ < slope t v := by
  let e := M.chart x
  have he : IsChart M 1 e := (hr.isChart x).of_le hk₁
  obtain ⟨K, hc, hx, hK⟩ := exists_compact_subset e.open_source (M.mem x)
  have cv := hv.inter_right (hc.isClosed.preimage Tangent.continuous_base)
  let S := D ∩ Tangent.base ⁻¹' K
  let w := Tangent.coord M e
  let d := t ∘ e.symm
  have cw : ContinuousOn w S := fun v hv =>
    ContinuousAt.continuousWithinAt ((Tangent.tendsto_iff_chart he (hK hv.2)).mp tendsto_id).2
  have cd v (hv : v ∈ S) : CdAt (flat 4) line 1 d (e v.base) :=
    (cdAt_iff_source he (hK hv.2)).mp (ht v hv.1)
  have cs : ContinuousOn (slope t) S := by
    have cj : ContinuousOn (fun v => fderiv ℝ d (e v.base)) S := fun v hv =>
      (((cdAt_iff_contDiffAt (flat 4) line).mp (cd v hv)).continuousAt_fderiv one_ne_zero
      |>.comp (f := e ∘ Tangent.base) ((e.continuousAt (hK hv.2)).comp Tangent.continuous_base.continuousAt)).continuousWithinAt
    refine (cj.clm_apply cw).congr (fun v hv => slope_eq he (hK hv.2) (cd v hv) ?_)
    filter_upwards [e.open_source.mem_nhds (hK hv.2)] with _ hy
    exact congrArg _ (e.left_inv hy).symm
  obtain ⟨ε, ep, bd⟩ := cv.exists_forall_le'
    (cs.div (cw.norm.add continuousOn_const) (fun v _ => show ‖w v‖+1 ≠ 0 from by positivity))
    (fun v hv => div_pos (hp v hv.1) (by positivity : 0 < ‖w v‖ + 1))
  refine ⟨⟨e, interior K, ε, ep, hr.isChart x, isOpen_interior, interior_subset.trans hK,
    fun _ hy => hK (closure_minimal interior_subset hc.isClosed hy.1)⟩, hx, fun v hv hx => ?_⟩
  have b : ε * (‖w v‖ + 1) ≤ slope t v :=
    (le_div_iff₀ (by positivity)).mp (bd v ⟨hv, show v.base ∈ K from interior_subset hx⟩)
  exact (mul_lt_mul_of_pos_left (lt_add_one _) ep).trans_le b

private lemma Test.Small.use (hk₁ : 1 ≤ k)
    {s : Test M k U} {c : M → ℝ} (h : s.Small B c) {x} (hx : x ∈ s.R) :
    CdAt M line k c x ∧
      (x ∈ B → c x = 0 ∧ jac M line c x = 0) ∧
      (∀ v : Tangent M, v.base = x → |slope c v| ≤ s.ε * ‖Tangent.coord M s.e v‖) := by
  obtain ⟨d, hd, bd, eq, hz⟩ := h
  have atx : c =ᶠ[𝓝 x] d ∘ s.e :=
    (eventually_mem_set.mpr (s.isOpen.mem_nhds hx)).mono fun _ hy => (eq hy).symm
  have cd := (cdAt_iff_contDiffAt (flat 4) line).mpr (hd.contDiffAt (x := s.e x))
  have ce := s.chart.cdAt (s.sub hx)
  refine ⟨(cd.comp _ ce).congr_of_eventuallyEq atx, ?_, ?_⟩
  · intro hb
    obtain ⟨h₁, h₂⟩ := hz x ⟨hb, hx⟩
    rw [jac_congr atx, jac_comp _ (cd.of_le hk₁) (ce.of_le hk₁),
      jac_eq_fderiv (flat 4) line, h₂, map_zero, Matrix.zero_mul]
    exact ⟨atx.self_of_nhds.trans h₁, rfl⟩
  · rintro v rfl
    rw [slope_eq (s.chart.of_le hk₁) (s.sub hx) (cd.of_le hk₁) atx, ← Real.norm_eq_abs]
    exact (fderiv ℝ d (s.e v.base)).le_of_opNorm_le (bd _) _

private lemma read_iff (hr : Reg M ∞) (hk : k ≤ ∞) (x : M) :
    Reads ({e | IsChart M ∞ e} : Atlas M) k t x ↔ CdAt M line k t x := by
  constructor
  · intro h
    exact (cdAt_iff_source ((hr.isChart x).of_le hk) (M.mem x)).mpr
      ((cdAt_iff_contDiffAt (flat 4) line).mpr (h _ (hr.isChart x) (M.mem x)))
  · intro h e he hx
    exact (cdAt_iff_contDiffAt (flat 4) line).mp
      ((cdAt_iff_source (IsChart.of_le he hk) hx).mp h)

end Atlas

open Atlas

public theorem clocks_provider : ClockAPI where
  exists_clock := Tab.exists_clock
  smooth_clock {M} hr {k} hk₁ hk {K} hc {t} ht {D} hv hs hp {B} hb hb' := by
    let A : Atlas M := {e | IsChart M ∞ e}
    have ha : A.Good k :=
      ⟨fun _ he => IsChart.of_le he hk.le, fun _ he _ hx _ hd => coord_transition he hd hx⟩
    let S := {x | CdAt M line k t x}
    let R := interior {x | CdAt M line ∞ t x}
    let U := S ∩ (Bᶜ ∪ R)
    have ho : IsOpen U :=
      (isOpen_iff_mem_nhds.mpr fun _ hx => CdAt.eventually hx (hr.of_le hk.le) reg_line hk.ne).inter
        (hb.isOpen_compl.union isOpen_interior)
    choose s mem bd using test_at (U := U) (hr.of_le hk.le) hk₁ hv
      (fun v hv => (ht v.base (hs hv)).of_le hk₁) hp
    obtain ⟨I, hI⟩ := hc.elim_finite_subcover _ (fun x => (s x).isOpen)
      (fun x _ => mem_iUnion.mpr ⟨x, mem x⟩)
    have hg (x) (hx : x ∈ U ∩ B) : ∀ᶠ y in 𝓝 x, A.Reads ∞ t y := by
      have hx' : x ∈ R := hx.1.2.resolve_left (fun h => h hx.2)
      filter_upwards [mem_interior_iff_mem_nhds.mp hx'] with y hy using (read_iff hr le_rfl y).mpr hy
    obtain ⟨c, smooth, germ, test⟩ := ha.approx hk₁ hk.le ho
      (fun x _ => ⟨_, hr.isChart x, M.mem x⟩)
      (fun x hx => (read_iff hr hk.le x).mpr hx.1) hb hg (fun i : I => s i)
    have result (x) (hx : x ∈ K) :
        CdAt M line k (t+c) x ∧
        (x ∈ B → (t+c) x = t x ∧ jac M line (t+c) x = jac M line t x) ∧
        ∀ v ∈ D, v.base = x → 0 < slope (t+c) v := by
      obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.mp (hI hx)
      obtain ⟨cd, hz, bound⟩ := (test ⟨i, hi⟩).use hk₁ hx'
      have eq : jac M line (t+c) x = jac M line t x + jac M line c x :=
        (((ht x hx).hasJacAt hk₁).add (cd.hasJacAt hk₁)).jac
      refine ⟨(ht x hx).add cd, fun hb => ?_, ?_⟩
      · rw [eq, (hz hb).2, Pi.add_apply, (hz hb).1]
        simp
      · rintro v hv rfl
        rw [Atlas.slope, eq, Matrix.add_mulVec, Pi.add_apply]
        have small := (bound v rfl).trans_lt (bd i v hv hx')
        exact neg_lt_iff_pos_add'.mp (abs_lt.mp small).1
    refine ⟨t+c, fun x hx => (result x hx).1, fun v hv => (result _ (hs hv)).2.2 v hv rfl,
      fun x hx => ((result x (hb' hx)).2.1 hx).1, fun x hx => ((result x (hb' hx)).2.1 hx).2, ?_, ?_⟩
    · intro x hx hg
      filter_upwards [germ x ⟨⟨ht x (hb' hx), .inr (mem_interior_iff_mem_nhds.mpr hg)⟩, hx⟩]
        with y hy
      rw [Pi.add_apply, hy, Pi.zero_apply, add_zero]
    · intro x hx
      filter_upwards [ho.mem_nhds ⟨ht x hx.1, .inl hx.2⟩] with y hy
      exact (read_iff hr le_rfl y).mp (smooth y hy)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Glue.clocks_provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue
