module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.FlagCharts
public import OAI.AlgebraicGeometry.ZilberPink.Pink.AlignedPlots
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComponentAction
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.HPlot

/-!
# Complex charts of domains
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology Analytic QGrp Hodge

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant

open scoped RealApproximation Matrix.Norms.Operator Satin Plot

namespace PointedDomain

variable {m : PointedDomain}

lemma local_inj (x : m.dom) : ∀ᶠ z in 𝓝 (x,x), ∀ a : m.P, ∀ h,
    Align a h (m.h z.1) → Align a h (m.h z.2) → z.1 = z.2 := by
  filter_upwards [((continuous_subtype_val.prodMap continuous_subtype_val).tendsto
    (x,x)).eventually (m.D.local_inj x.val)] with z hz a h p q
  apply Subtype.ext
  apply hz
  have e := q.mul p.inv
  rw [mul_inv_cancel,align_one_iff] at e
  exact m.D.h_inj _ _ e

lemma hol_in {T : Type} [TopologicalSpace T] [Plots T] {f : T → m.dom} {t : T}
    (c : ∀ᶠ y in 𝓝 t, ContinuousAt f y) {g : T → m.P} (h : HolAt g t) (x : m.dom)
    (e : ∀ᶠ y in 𝓝 t, Align (g y) (m.h x) (m.h (f y))) :
    HolAt f t :=
  regAt_subtype.mpr (m.D.hol_in (c.mono fun _ cy => continuous_subtype_val.continuousAt.comp cy)
    h x.val e)

lemma align_act (x : m.dom) {g} (hg : g ∈ m.moves) :
    Align g (m.h x) (m.h (m.act g x)) :=
  align_of_conj (h_act hg x)

lemma flag_open (x : m.dom) :
    ∃ f : m.P → m.dom, f 1 = x ∧ HolAt f 1 ∧
      ∀ᶠ g in 𝓝 1, Align g (m.h x) (m.h (f g)) := by
  obtain ⟨s⟩ := (m.D.varnish x.val).sewing_horizon
  let u (g) : m.moves := ⟨m.P.ex (s.cut g).1,m.steam.ex (s.parts g).1.1⟩
  let f (g) := u g • x
  have uz : u 1 = 1 := Subtype.ext (by change m.P.ex _ = 1; rw [s.cut_one]; exact m.P.ex_zero)
  have e : ∀ᶠ g in 𝓝 1, Align g (m.h x) (m.h (f g)) := by
    filter_upwards [s.right] with g hg
    specialize hg trivial
    rw [stitch_one] at hg
    have k : Align (m.P.ex (s.cut g).2) (m.h x) (m.h x) :=
      (mem_dawn ..).mp ((m.h x).ex_dawn (s.parts g).2)
    nth_rw 1 [← hg]
    exact (align_act x (u g).property).mul k
  refine ⟨f,(congrArg (fun a => a • x) uz).trans (one_smul _ _),hol_in ?_ regAt_id x e,e⟩
  have := m.continuous_act
  filter_upwards [s.cont] with g cg
  have cu : ContinuousAt u g :=
    tendsto_subtype_rng.mpr (m.P.continuous_ex.continuousAt.comp cg.fst)
  exact cu.smul continuousAt_const

abbrev black (x : m.dom) := (m.h x).night

private lemma lens (x : m.dom) (w : FlagChart (m.h x)) :
    ∃ c : m.dom → black x, c x = 0 ∧ HolAt c x ∧
      (∀ᶠ y in 𝓝 x, Align (m.P.ex (c y).val) (m.h x) (m.h y)) ∧
      ∀ᶠ z in 𝓝 (x,1), Align z.2 (m.h x) (m.h z.1) → w.eye z.2 = c z.1 := by
  let g := stride x
  have cont : ∀ᶠ y in 𝓝 x, ContinuousAt g y := by
    filter_upwards [(continuous_subtype_val.tendsto x).eventually
      (m.D.stride_cont x.val (m.D.armature x.val))] with y cy
    exact continuous_subtype_val.continuousAt.comp (cy.comp continuous_subtype_val.continuousAt)
  have gz : g x = 1 := congrArg Subtype.val (m.D.stride_self x.val (m.D.armature x.val))
  have t : Tendsto g (𝓝 x) (𝓝 1) := stride_tendsto x
  have e : ∀ᶠ y in 𝓝 x, Align (g y) (m.h x) (m.h y) := by
    filter_upwards [stride_act x] with y hy
    have b := align_act x (m.warm_moves (stride_warm x y))
    rw [hy] at b
    exact b
  let c := w.eye ∘ g
  have k : ∀ᶠ z in 𝓝 (x,1), Align z.2 (m.h x) (m.h z.1) → w.eye z.2 = c z.1 := by
    have u := continuous_fst.tendsto (x,(1 : m.P))
    filter_upwards [u.eventually e, ((continuous_snd.tendsto _).prodMk_nhds
      (t.comp u)).eventually w.unique] with z hz ez a
    exact ez (a.inv.mul hz)
  refine ⟨c,(congrArg w.eye gz).trans w.eye_one,?_,?_,k⟩
  · filter_upwards [cont,e,t.eventually w.hol.eventually,
      (tendsto_id.prodMk_nhds t).eventually (eventually_eventually_nhds.mpr k)]
      with y cy ey wy ky
    refine ⟨wy.continuousAt.comp cy,?_⟩
    rintro l le n p a rfl hp
    have hv : PlotAt l (Subtype.val ∘ p) a :=
      regAt_subtype_val.comp_plot hp
    obtain ⟨b,hb,be,r⟩ := m.D.reg_balanced hv ey
    rw [← be] at wy ky
    refine ((wy.mono le).comp_plot (regAt_cn.mp hb)).congr ?_
    filter_upwards [(hp.continuousAt.prodMk_nhds hb.continuousAt).eventually ky,r] with z h hz
    exact h hz
  · filter_upwards [e,t.eventually w.right] with y ey r
    have h := ey.mul r.inv
    rw [_root_.mul_inv_rev,inv_inv,mul_inv_cancel_left] at h
    exact h

/-- Complex chart from the negative Lie space, moving flags by exponentials. -/
structure ComplexChart (x : m.dom) where
  chart : Chart (black x) m.dom
  valid : 0 ∈ chart.source
  center : chart 0 = x
  align : ∀ᶠ p in 𝓝 0, Align (m.P.ex p.val) (m.h x) (m.h (chart p))

lemma face_exists (x : m.dom) : Nonempty (ComplexChart x) := by
  obtain ⟨w⟩ := (m.h x).window
  obtain ⟨c,cz,hc,ec,k⟩ := lens x w
  obtain ⟨u,uz,hu,eu⟩ := flag_open x
  let g (p : black x) := m.P.ex p.val
  have gz : g 0 = 1 := m.P.ex_zero
  have hg : HolAt g 0 := (m.P.hol_ex _).comp regAt_subtype_val
  have t : Tendsto g (𝓝 0) (𝓝 1) := gz ▸ hg.continuousAt.tendsto
  let f := u ∘ g
  have fz : f 0 = x := (congrArg u gz).trans uz
  rw [← gz] at hu
  have hf : HolAt f 0 := hu.comp hg
  have ef : ∀ᶠ p in 𝓝 0, Align (g p) (m.h x) (m.h (f p)) := t.eventually eu
  have tf : Tendsto f (𝓝 0) (𝓝 x) := by simpa only [fz] using hf.continuousAt.tendsto
  have d : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ChartAt f 0 := by
    refine .of_inverse c hf (by rwa [fz]) ?_ ?_
    · filter_upwards [ef,(tf.prodMk_nhds t).eventually k,w.left] with p ep kp hp
      exact (kp ep).symm.trans hp
    · have tc : Tendsto c (𝓝 x) (𝓝 0) := cz ▸ hc.continuousAt.tendsto
      rw [fz]
      filter_upwards [ec,tc.eventually ef,
        ((tf.comp tc).prodMk_nhds tendsto_id).eventually (local_inj x)] with y e b h
      exact h _ _ b e
  obtain ⟨v,h,e⟩ := d
  exact ⟨v,h,by rwa [e],by rw [e]; exact ef⟩

lemma dim_black (x : m.dom) : HasDim x (Module.finrank ℂ (black x)) := by
  obtain ⟨v⟩ := face_exists x
  have k := (v.chart.hasDim_iff v.valid).mpr (pureDim_model (black x) 0)
  rwa [v.center] at k

lemma manifold (m : PointedDomain) : CManifold m.dom :=
  ⟨fun x => ⟨_,dim_black x⟩⟩

namespace ComplexChart

variable {x : m.dom} (v : ComplexChart x)

lemma hol : HolAt v.chart 0 := v.chart.regAt v.valid

lemma tendsto : Tendsto v.chart (𝓝 0) (𝓝 x) := by
  have h := v.hol.continuousAt.tendsto
  rwa [v.center] at h

lemma nhds : Filter.map v.chart (𝓝 0) = 𝓝 x :=
  (v.chart.map_nhds_eq v.valid).trans (congrArg _ v.center)

lemma symm_valid : x ∈ v.chart.target := by
  have h := v.chart.map_source v.valid
  rwa [v.center] at h

lemma symm_hol : HolAt v.chart.symm x := v.chart.symm_regAt v.symm_valid

lemma symm_center : v.chart.symm x = 0 := by
  have h := v.chart.left_inv v.valid
  rwa [v.center] at h

lemma symm_tendsto : Tendsto v.chart.symm (𝓝 x) (𝓝 0) := v.symm_center ▸ v.symm_hol.continuousAt.tendsto

lemma right : ∀ᶠ y in 𝓝 x, v.chart (v.chart.symm y) = y :=
  v.chart.eventually_right_inv v.symm_valid

lemma symm_align : ∀ᶠ y in 𝓝 x, Align (m.P.ex (v.chart.symm y).val) (m.h x) (m.h y) := by
  filter_upwards [v.symm_tendsto.eventually v.align,v.right] with y h e
  rwa [e] at h

end ComplexChart

lemma flag_chart (x : m.dom) :
    ∃ g : m.dom → m.P, g x = 1 ∧ HolAt g x ∧
      ∀ᶠ y in 𝓝 x, Align (g y) (m.h x) (m.h y) := by
  obtain ⟨v⟩ := face_exists x
  exact ⟨fun y => m.P.ex (v.chart.symm y).val,by dsimp only; rw [v.symm_center]; exact m.P.ex_zero,
    (m.P.hol_ex _).comp v.symm_hol.subtype_val,v.symm_align⟩

lemma hol_act (m : PointedDomain) (g : m.P) (x : m.dom) : HolAt (m.act g) x := by
  by_cases h : g ∈ m.moves
  · apply regAt_subtype.mpr
    exact ((m.D.hol_act ⟨_,m.moves_le h⟩ x.val).comp regAt_subtype_val).congr
      (.of_forall fun y => (act_val h y).symm)
  exact regAt_id.congr (.of_forall fun y => by simp [act,h])

end PointedDomain

lemma Datum.manifold (D : Datum) : CManifold D.X := by
  refine ⟨fun x => ?_⟩
  let m := PointedDomain.mk D x
  exact ⟨_,(hasDim_subtype ((D.component_open x).mem_nhds mem_connectedComponent)).mp
    (PointedDomain.dim_black m.pt)⟩
