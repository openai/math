module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Continuity and regularity under pullback

A local isometry pulls back regularity of the metric (`LocalIso.regular`).
For continuity we use cone limits in varying metrics; this also gives
openness/closedness properties of the timelike/causal bundles.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

open Cone.Extensions

variable {M N : Mfd 4} {g g' : Lor M} {h : Lor N} {k : ℕ∞ω}
  {U : Set M} {W : Set N} {x : M} {f : M → N}
  {ι : Type*} {l : Filter ι} {G : ι → Lor M} {X : ι → M}
  {e : OpenPartialHomeomorph M (V 4)}

/-! ## Cone limits -/

theorem goodOn_iff_coneLimit :
    g.GoodOn U ↔ ∀ x ∈ U, g.ConeLimit (𝓝[U] x) (fun _ => g) id x where
  mp hg _ hx := hg.coneLimit hx nhdsWithin_le_nhds self_mem_nhdsWithin
  mpr h :=
    { good := fun x hx => (h x hx).good
      cont := fun x hx => (h x hx).chart }

theorem inChart_good (he : IsChart M 1 e) (hx : x ∈ e.source) (hg : (g.cone x).Good) :
    ((g.inChart e).cone (e x)).Good :=
  (g.isoEmb_chart_symm₁ he).good (e.map_source hx) (by rwa [e.left_inv hx])

theorem inChart_pullback (h : Lor N) (hf : CdAt M N 1 f x)
    {p : M} {q : N} (hp : x ∈ (M.chart p).source) (hq : f x ∈ (N.chart q).source) :
    ((h.pullback M f).inChart (M.chart p)).cone (M.chart p x) =
      ((h.inChart (N.chart q)).cone (N.chart q (f x))).pull
        (jac (flat 4) (flat 4) (inCharts M N f p q) (M.chart p x)) := by
  rw [jac_inCharts hf hp hq, Cone.pull_mul, Cone.pull_mul,
    (h.isoEmb_chart₁ (N.isChart q)).cone _ hq]
  change ((h.pullback M f).cone ((M.chart p).symm (M.chart p x))).pull _ = _
  rw [(M.chart p).left_inv hp]
  rfl

theorem ConeLimit.pullback {H : ι → Lor N}
    (hh : h.ConeLimit l H (f ∘ X) (f x))
    (hx : Tendsto X l (𝓝 x)) (hf : CdAt M N 1 f x) (hd : (jac M N f x).det ≠ 0) :
    (h.pullback M f).ConeLimit l (fun i => (H i).pullback M f) X x where
  good := hh.good.pull hd
  eventually_good := by
    filter_upwards [hh.eventually_good, hx.eventually (hf.eventually_det_ne le_rfl hd)]
      with i hg hd
    exact hg.pull hd
  base := hx
  chart p hp := by
    let q := f x
    have hq : f x ∈ (N.chart q).source := N.mem _
    rw [inChart_pullback h hf hp hq]
    have hj : ContinuousAt (jac (flat 4) (flat 4) (inCharts M N f p q)) (M.chart p x) :=
      (matCL 4 4).symm.continuous.continuousAt.comp
        ((hf.contDiffAt hp hq).continuousAt_fderiv one_ne_zero)
    have hj' := hj.tendsto.comp (((M.chart p).continuousAt hp).tendsto.comp hx)
    have hjd : (jac (flat 4) (flat 4) (inCharts M N f p q) (M.chart p x)).det ≠ 0 := by
      rw [jac_inCharts hf hp hq, Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero ((N.isChart q).det_jac_ne hq) hd)
        ((M.isChart p).det_jac_symm_ne ((M.chart p).map_source hp))
    apply ((hh.chart q hq).cone_pull hj'
      (inChart_good (N.isChart q) hq hh.good) hjd).congr'
    filter_upwards [hx.eventually (hf.eventually M.reg_one N.reg_one (by decide)),
      hx.eventually ((M.chart p).open_source.eventually_mem hp),
      hh.base.eventually ((N.chart q).open_source.eventually_mem hq)] with i hf hp hq
    exact (inChart_pullback (H i) hf hp hq).symm

theorem coneLimit_flat {a : Lor (flat 4)} {A : ι → Lor (flat 4)}
    {z : V 4} {Z : ι → V 4} :
    a.ConeLimit l A Z z ↔ (a.cone z).Good ∧ Tendsto Z l (𝓝 z) ∧
      Tendsto (fun i => (A i).cone (Z i)) l (𝓝 (a.cone z)) where
  mp h := by
    refine ⟨h.good, h.base, ?_⟩
    have t := h.chart z trivial
    rw [inChart_flat] at t
    exact t.congr (fun i => by rw [inChart_flat]; rfl)
  mpr := by
    rintro ⟨hg, hz, h⟩
    refine ⟨hg, h.eventually (Cone.isOpen_good.eventually_mem hg), hz, ?_⟩
    intro p _
    rw [inChart_flat]
    exact h.congr (fun i => by rw [inChart_flat]; rfl)

theorem ConeLimit.inChart (hg : g.ConeLimit l G X x)
    (he : IsChart M 1 e) (hx : x ∈ e.source) :
    (g.inChart e).ConeLimit l (fun i => (G i).inChart e) (e ∘ X) (e x) := by
  have hy := e.map_source hx
  have h : g.ConeLimit l G (e.symm ∘ (e ∘ X)) (e.symm (e x)) := by
    rw [e.left_inv hx]
    apply hg.congr_base
    filter_upwards [hg.base.eventually (e.open_source.eventually_mem hx)] with _ hx
    exact (e.left_inv hx).symm
  exact h.pullback ((e.continuousAt hx).tendsto.comp hg.base)
    (he.symm_cdAt hy) (he.det_jac_symm_ne hy)

/-- Check convergence in one chart. -/
theorem coneLimit_iff_inChart (he : IsChart M 1 e) (hx : x ∈ e.source) :
    g.ConeLimit l G X x ↔ (g.cone x).Good ∧ Tendsto X l (𝓝 x) ∧
      Tendsto (fun i => ((G i).inChart e).cone (e (X i))) l
        (𝓝 ((g.inChart e).cone (e x))) where
  mp h := ⟨h.good, h.base, (coneLimit_flat.mp (h.inChart he hx)).2.2⟩
  mpr := by
    rintro ⟨hg, hx', h⟩
    have hc : (g.inChart e).ConeLimit l (fun i => (G i).inChart e) (e ∘ X) (e x) :=
      coneLimit_flat.mpr ⟨inChart_good he hx hg, (e.continuousAt hx).tendsto.comp hx', h⟩
    apply (hc.pullback hx' (he.cdAt hx) (he.det_jac_ne hx)).congr
    · exact ((g.isoEmb_chart₁ he).cone x hx).symm
    · filter_upwards [hx'.eventually (e.open_source.eventually_mem hx)] with i hx
      exact (((G i).isoEmb_chart₁ he).cone _ hx).symm

/-! ## Pulling back metrics -/

theorem GoodOn.pullback (hh : h.GoodOn W) (hm : MapsTo f U W)
    (hf : ∀ x ∈ U, CdAt M N 1 f x) (hd : ∀ x ∈ U, (jac M N f x).det ≠ 0) :
    (h.pullback M f).GoodOn U := by
  refine goodOn_iff_coneLimit.mpr fun x hx => ?_
  have hfx := hf x hx
  have hc : h.ConeLimit (𝓝[U] x) (fun _ => h) (f ∘ id) (f x) :=
    hh.coneLimit (hm hx) (hfx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (mem_of_superset self_mem_nhdsWithin hm)
  exact hc.pullback (tendsto_id.mono_left nhdsWithin_le_nhds) hfx (hd x hx)

theorem LocalIso.goodOn (hf : g.LocalIso h k U W f) (hh : h.GoodOn W) : g.GoodOn U :=
  (hh.pullback hf.mapsTo (fun _ hx => hf.cdAt_one hx) hf.det).congr
    fun x hx => (hf.cone x hx).symm

theorem Regular.pullback (hh : h.Regular k W) (hr : Reg M 2) (ho : IsOpen U)
    (hm : MapsTo f U W) (hc : CdOn M N (k + 1) f U)
    (hd : ∀ x ∈ U, (jac M N f x).det ≠ 0) :
    (h.pullback M f).Regular k U := by
  have hi := localIso_pullback (h := h) ho hm hc hd
  exact ⟨hi.goodOn hh.toGoodOn, ho, hr, hi.reg, fun _ hx =>
    (hh.isMetricAt (hm hx)).tensorAt.pullback (hi.cdAt hx)⟩

theorem LocalIso.regular (hf : g.LocalIso h k U W f) (hh : h.Regular k W)
    (hr : Reg M 2) : g.Regular k U :=
  (hh.pullback hr hf.isOpen hf.mapsTo hf.cd hf.det).congr fun x hx => (hf.cone x hx).symm

theorem LocalIso.regular_image (hf : g.LocalIso h k U W f) (hg : g.Regular k U)
    (hr : Reg N 2) : h.Regular k (f '' U) := by
  apply regular_of_locally hr hf.isOpen_image
  intro y hy
  obtain ⟨S, hy, _, s, hs, _⟩ := hf.exists_section hy
  exact ⟨S, hy, hs.regular hg hr⟩

theorem GoodOn.inChart (hg : g.GoodOn U) (he : IsChart M 1 e)
    {S : Set (V 4)} (hs : S ⊆ e.target) (hm : MapsTo e.symm S U) :
    (g.inChart e).GoodOn S :=
  hg.pullback hm (fun _ hz => he.symm_cdAt (hs hz)) (fun _ hz => he.det_jac_symm_ne (hs hz))

theorem Regular.inChart (hg : g.Regular k U) (he : IsChart M (k + 1) e)
    (hs : e.source ⊆ U) :
    (g.inChart e).Regular k e.target :=
  ((g.isoEmb_chart_symm he).maps (e.symm.mapsTo.mono_right hs)).regular hg reg_flat

theorem Regular.inChartOn (hg : g.Regular k U) (he : IsChart M (k + 1) e) :
    (g.inChart e).Regular k (e.target ∩ e.symm ⁻¹' U) :=
  ((g.isoEmb_chart_symm he).mono (e.symm.isOpen_inter_preimage hg.isOpen)
    inter_subset_left (fun _ hz => hz.2)).regular hg reg_flat

/-! ## Reversal and positive scaling -/

theorem inChart_reverse (g : Lor M) (e : OpenPartialHomeomorph M (V 4)) :
    g.reverse.inChart e = (g.inChart e).reverse :=
  ext (funext fun _ => Cone.pull_reverse ..)

theorem ConeLimit.reverse (hg : g.ConeLimit l G X x) :
    g.reverse.ConeLimit l (fun i => (G i).reverse) X x where
  good := hg.good.reverse
  eventually_good := hg.eventually_good.mono fun _ h => h.reverse
  base := hg.base
  chart p hp := by
    simp only [inChart_reverse]
    exact (hg.chart p hp).cone_reverse

theorem GoodOn.reverse (hg : g.GoodOn U) : g.reverse.GoodOn U :=
  goodOn_iff_coneLimit.mpr fun x hx => (goodOn_iff_coneLimit.mp hg x hx).reverse

theorem Regular.reverse (hg : g.Regular k U) : g.reverse.Regular k U :=
  hg.congr_mat hg.toGoodOn.reverse (fun _ _ => rfl)

theorem inChart_scale (g : Lor M) (r : ℝ) (e : OpenPartialHomeomorph M (V 4)) :
    (g.scale r).inChart e = (g.inChart e).scale r :=
  ext (funext fun _ => Cone.pull_scale ..)

theorem ConeLimit.scale (hg : g.ConeLimit l G X x)
    {R : ι → ℝ} {r : ℝ} (hR : Tendsto R l (𝓝 r)) (hr : 0 < r) :
    (g.scale r).ConeLimit l (fun i => (G i).scale (R i)) X x := by
  refine (coneLimit_iff_inChart (M.isChart x) (M.mem x)).mpr ⟨hg.good.scale hr, hg.base, ?_⟩
  simp only [inChart_scale]
  exact (hg.chart x (M.mem x)).cone_scale hR
    (inChart_good (M.isChart x) (M.mem x) hg.good) hr

theorem GoodOn.scale (hg : g.GoodOn U) {r : ℝ} (hr : 0 < r) : (g.scale r).GoodOn U :=
  goodOn_iff_coneLimit.mpr fun x hx =>
    (goodOn_iff_coneLimit.mp hg x hx).scale tendsto_const_nhds hr

theorem Regular.scale (hg : g.Regular k U) {r : ℝ} (hr : 0 < r) : (g.scale r).Regular k U where
  toGoodOn := hg.toGoodOn.scale hr
  isOpen := hg.isOpen
  reg₂ := hg.reg₂
  reg := hg.reg
  smooth x hx p hp := by
    rw [inChart_scale]
    exact (contDiffAt_const (c := r)).smul (hg.smooth x hx p hp)

/-! ## Changing orientation -/

theorem GoodOn.eventually_ne (hg : g.GoodOn U) (hg' : g'.GoodOn U)
    (hx : x ∈ U) (hne : g.cone x ≠ g'.cone x) :
    ∀ᶠ y in 𝓝[U] x, g.cone y ≠ g'.cone y := by
  have h := (hg.cont x hx x (M.mem x)).tendsto
  have h' := (hg'.cont x hx x (M.mem x)).tendsto
  rw [inChart_chart_cone] at h h'
  have he := (h.prodMk_nhds h').eventually
    (isClosed_diagonal.isOpen_compl.eventually_mem hne)
  filter_upwards [he,
    mem_nhdsWithin_of_mem_nhds ((M.chart x).open_source.mem_nhds (M.mem x))]
    with y hne hy
  exact fun he => hne (inChart_congr_apply hy he)

theorem GoodOn.eqOn_of_mat (hg : g.GoodOn U) (hg' : g'.GoodOn U)
    (he : EqOn g.mat g'.mat U) (hU : IsPreconnected U)
    (hx : x ∈ U) (hx' : g.cone x = g'.cone x) :
    EqOn g.cone g'.cone U := by
  intro y hy
  apply hU.induction₂' (fun x y => g.cone x = g'.cone x → g.cone y = g'.cone y)
    _ (fun _ _ _ _ _ _ h h' he => h' (h he)) hx hy hx'
  intro z hz
  by_cases hez : g.cone z = g'.cone z
  · have hne : g.cone z ≠ g'.reverse.cone z := by
      rw [hez]
      exact (hg'.good z hz).reverse_ne.symm
    filter_upwards [hg.eventually_ne hg'.reverse hz hne, self_mem_nhdsWithin]
      with w hne hw
    exact ⟨fun _ => ((hg.good w hw).eq_or_reverse (hg'.good w hw) (he hw)).resolve_right hne,
      fun _ => hez⟩
  · filter_upwards [hg.eventually_ne hg' hz hez] with w hne
    exact ⟨fun h => (hez h).elim, fun h => (hne h).elim⟩

theorem GoodOn.eqOn_or_eqOn_reverse (hg : g.GoodOn U) (hg' : g'.GoodOn U)
    (he : EqOn g.mat g'.mat U) (hU : IsPreconnected U) :
    EqOn g.cone g'.cone U ∨ EqOn g.cone g'.reverse.cone U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact .inl (eqOn_empty ..)
  rcases (hg.good x hx).eq_or_reverse (hg'.good x hx) (he hx) with he' | he'
  · exact .inl (hg.eqOn_of_mat hg' he hU hx he')
  · exact .inr (hg.eqOn_of_mat hg'.reverse he hU hx he')

/-- A metric local isometry either preserves orientation or reverses it. -/
theorem localIso_or_reverse (hg : g.GoodOn U) (hh : h.GoodOn W)
    (ho : IsOpen U) (hU : IsPreconnected U)
    (hm : MapsTo f U W) (hc : CdOn M N (k + 1) f U)
    (he : ∀ x ∈ U, pull (h.mat (f x)) (jac M N f x) = g.mat x) :
    g.LocalIso h k U W f ∨ g.LocalIso h.reverse k U W f := by
  have hd (x) (hx : x ∈ U) : (jac M N f x).det ≠ 0 := by
    have h' : (g.mat x).det ≠ 0 := (hg.good x hx).det_ne
    rw [← he x hx] at h'
    exact (pull_det_ne_iff.mp h').2
  have hi : (h.pullback M f).LocalIso h k U W f := localIso_pullback ho hm hc hd
  rcases hg.eqOn_or_eqOn_reverse (hi.goodOn hh) (fun x hx => (he x hx).symm) hU with e | e
  · exact .inl (hi.congr_cone e (fun _ _ => rfl))
  · exact .inr (hi.reverse.congr_cone e (fun _ _ => rfl))

/-! ## Tangent bundles -/

section
open SmoothBranching.Extensions

variable {v w : V 4} {F H : ι → V 4}

private theorem tendsto_coord
    (hv : Tendsto (fun i => (⟨X i, F i⟩ : Tangent M)) l (𝓝 ⟨x, v⟩)) :
    Tendsto (fun i => jac M (flat 4) (M.chart x) (X i) *ᵥ F i) l
      (𝓝 (jac M (flat 4) (M.chart x) x *ᵥ v)) :=
  ((Tangent.tendsto_iff x (M.mem x)).mp hv).2

theorem ConeLimit.tendsto_bil (hg : g.ConeLimit l G X x)
    (hv : Tendsto (fun i => (⟨X i, F i⟩ : Tangent M)) l (𝓝 ⟨x, v⟩))
    (hw : Tendsto (fun i => (⟨X i, H i⟩ : Tangent M)) l (𝓝 ⟨x, w⟩)) :
    Tendsto (fun i => bil ((G i).mat (X i)) (F i) (H i)) l (𝓝 (bil (g.mat x) v w)) := by
  rw [← (g.isoEmb_chart₁ (M.isChart x)).bil (M.mem x)]
  apply ((hg.chart x (M.mem x)).cone_g.bil (tendsto_coord hv) (tendsto_coord hw)).congr'
  filter_upwards [hg.base.eventually ((M.chart x).open_source.eventually_mem (M.mem x))]
    with i hi
  exact ((G i).isoEmb_chart₁ (M.isChart x)).bil hi _ _

theorem ConeLimit.eventually_time (hg : g.ConeLimit l G X x)
    (hv : Tendsto (fun i => (⟨X i, F i⟩ : Tangent M)) l (𝓝 ⟨x, v⟩))
    (h : g.time x v) : ∀ᶠ i in l, (G i).time (X i) (F i) := by
  rw [← (g.isoEmb_chart₁ (M.isChart x)).time_iff (M.mem x)] at h
  have he := (hg.chart x (M.mem x)).eventually_time (tendsto_coord hv)
    (inChart_good (M.isChart x) (M.mem x) hg.good) h
  filter_upwards [hg.base.eventually ((M.chart x).open_source.eventually_mem (M.mem x)), he]
    with i hi he
  rwa [← ((G i).isoEmb_chart₁ (M.isChart x)).time_iff hi]

theorem GoodOn.isOpen_time (hg : g.GoodOn U) (ho : IsOpen U) :
    IsOpen {p : Tangent M | p.base ∈ U ∧ g.time p.base p.vec} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hb := Tangent.continuous_base.continuousAt (x := p)
  have hU := hb.eventually (ho.eventually_mem hp.1)
  have ht := (hg.coneLimit hp.1 hb hU).eventually_time
    (F := Tangent.vec) tendsto_id hp.2
  exact hU.and ht

theorem ConeLimit.eventually_not_causal (hg : g.ConeLimit l G X x)
    (hv : Tendsto (fun i => (⟨X i, F i⟩ : Tangent M)) l (𝓝 ⟨x, v⟩))
    (h : ¬ g.causal x v) : ∀ᶠ i in l, ¬ (G i).causal (X i) (F i) := by
  rw [← (g.isoEmb_chart₁ (M.isChart x)).causal_iff (M.mem x)] at h
  have he := ((hg.chart x (M.mem x)).prodMk_nhds (tendsto_coord hv)).eventually
    (Cone.isClosed_causal.isOpen_compl.eventually_mem h)
  filter_upwards [hg.base.eventually ((M.chart x).open_source.eventually_mem (M.mem x)), he]
    with i hi he
  rwa [← ((G i).isoEmb_chart₁ (M.isChart x)).causal_iff hi]

theorem GoodOn.isOpen_not_causal (hg : g.GoodOn U) (ho : IsOpen U) :
    IsOpen {p : Tangent M | p.base ∈ U ∧ ¬ g.causal p.base p.vec} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hb := Tangent.continuous_base.continuousAt (x := p)
  have hU := hb.eventually (ho.eventually_mem hp.1)
  have ht := (hg.coneLimit hp.1 hb hU).eventually_not_causal
    (F := Tangent.vec) tendsto_id hp.2
  exact hU.and ht

theorem ConeLimit.causal_of_frequently (hg : g.ConeLimit l G X x)
    (hv : Tendsto (fun i => (⟨X i, F i⟩ : Tangent M)) l (𝓝 ⟨x, v⟩))
    (h : ∃ᶠ i in l, (G i).causal (X i) (F i)) :
    g.causal x v := by
  by_contra h'
  exact h (hg.eventually_not_causal hv h')

theorem GoodOn.continuousOn_bil_self (hg : g.GoodOn U) :
    ContinuousOn (fun p : Tangent M => bil (g.mat p.base) p.vec p.vec)
      (Tangent.base ⁻¹' U) := by
  intro p hp
  have ht : Tendsto id (𝓝[Tangent.base ⁻¹' U] p) (𝓝 p) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hb := (Tangent.continuous_base.continuousAt (x := p)).tendsto.comp ht
  exact (hg.coneLimit hp hb self_mem_nhdsWithin).tendsto_bil
    (F := Tangent.vec) (H := Tangent.vec) ht ht

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
