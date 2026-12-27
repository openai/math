module
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Velocity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie.Norm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Velocity charts and construction of the exponential

We use an analytic chart from étale coordinates, with coordinates normalized to give
identity on tangent vectors. Integrate the velocity of each coordinate line to get
its logarithm. Adding the resulting one-dimensional families gives local analytic
maps from the tangent space to the group and back to the tangent space, with
matching velocities along every curve. Using the second map as new coordinate,
the first is a local hom preserving velocities. Extend by dyadic subdivision.
-/

@[expose] public section

noncomputable section


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.Common.GS

open scoped Analytic

variable {K : Type} [RCLike K] {G : GS K}

structure Frame (G : GS K) where
  e : OpenPartialHomeomorph (G.pt (.id K)) G.Lie
  src : 0 ∈ e.source
  zero : e 0 = 0
  chart : G.space.IsAnalyticChart e
  deriv : ∀ {x v}, G.HasVelocity x v → HasDerivAt (fun t => e (x t)) v 0

instance (G : GS K) [G.IsSmooth] : Nonempty (Frame G) := by
  obtain ⟨c,n,u,hc,het⟩ := G.space.exists_etale_chart (0 : G.pt (.id K))
  obtain ⟨e,he,eq,-,h⟩ := c.exists_chart u hc
  change OpenPartialHomeomorph (G.pt _) _ at e
  let L := (G.lieTangent.trans (c.etaleEquiv hc u het K)).toContinuousLinearEquiv
  let g := Homeomorph.subRight (e 0)
  refine ⟨⟨_,?_, ?_,
    (h.trans_homeomorph g (fun _ => analyticAt_id.sub analyticAt_const)
      (fun _ => analyticAt_id.add analyticAt_const)).trans_cle L.symm, ?_⟩⟩
  · exact ⟨⟨he, True.intro⟩, True.intro⟩
  · change L.symm (e 0 - e 0) = _
    rw [sub_self, map_zero]
  intro x v hx
  have dx : HasDerivAt (fun t => e (x t)) (L v) 0 := by
    rw [eq]
    exact hasDerivAt_pi.mpr fun i => c.hasDeriv_coord' hc hx (u i)
  rw [← L.symm_apply_apply v]
  exact (L.symm.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 (dx.sub_const (e 0))

namespace Frame

variable (f : Frame G)

lemma tgt : 0 ∈ f.e.target := f.zero ▸ f.e.map_source f.src

lemma inv_zero : f.e.symm 0 = 0 := by nth_rw 1 [← f.zero]; exact f.e.left_inv f.src

lemma analytic : G.AnalyticPtAt f.e.symm 0 := f.chart.symm_analyticPtAt f.tgt

lemma velocity {x : ℝ → G.pt (.id K)} {v : G.Lie} (hx : x 0 = 0)
    (hc : ContinuousAt x 0) (h : HasDerivAt (fun t => f.e (x t)) v 0) :
    G.HasVelocity x v := by
  obtain ⟨c,hc₀⟩ := G.space.exists_affChart_contains (x 0)
  have hd (s : c.S) : DifferentiableAt ℝ (fun t => c.coord s (x t)) 0 := by
    have k : AnalyticAt K (fun z => c.coord s (f.e.symm z)) (f.e (x 0)) := by
      rw [hx,f.zero]
      exact f.analytic.coord c (by rw [f.inv_zero, ← hx]; exact hc₀) s
    refine ((k.differentiableAt.restrictScalars ℝ).comp (f := fun t => f.e (x t)) _
      h.differentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (f.e.open_source.mem_nhds (hx.symm ▸ f.src))] with t ht
    exact congrArg (c.coord s) (f.e.left_inv ht).symm
  obtain ⟨w,hw⟩ := c.exists_velocity hx (hc.eventually (c.eventually_contains hc₀)) hd
  exact (f.deriv hw).unique h ▸ hw

end Frame

def HasVelocityAt (G : GS K) (x : ℝ → G.pt (.id K)) (v : G.Lie) (t : ℝ) :=
  G.HasVelocity (fun s => x (s + t) - x t) v

namespace HasVelocityAt

variable {x y : ℝ → G.pt (.id K)} {v w : G.Lie} {t : ℝ}

lemma add (h : G.HasVelocityAt x v t) (k : G.HasVelocityAt y w t) :
    G.HasVelocityAt (fun s => x s + y s) (v + w) t :=
  (HasVelocity.add h k).congr (.of_forall (fun _ => (add_sub_add_comm ..).symm))

lemma sub (h : G.HasVelocityAt x v t) (k : G.HasVelocityAt y w t) :
    G.HasVelocityAt (fun s => x s - y s) (v - w) t :=
  (HasVelocity.sub h k).congr (.of_forall (fun _ => sub_sub_sub_comm ..))

lemma const (c : G.pt (.id K)) (t : ℝ) : G.HasVelocityAt (fun _ => c) 0 t := by
  simpa [HasVelocityAt] using HasVelocity.zero G

lemma continuousAt (h : G.HasVelocityAt x v t) : ContinuousAt x t := by
  let y s := x (s+t) - x t
  have k : ContinuousAt y (t - t) := by rw [sub_self]; exact HasVelocity.continuousAt h
  refine (ContinuousAt.add (k.comp (f := fun s => s - t) (continuousAt_id.sub_const t))
    (g := fun _ => x t) continuousAt_const).congr (.of_forall ?_)
  intro s; simp [y]

lemma deriv (h : G.HasVelocityAt x v t) (f : Frame G) :
    HasDerivAt (fun s => f.e (x s - x t)) v t := by
  apply (HasDerivAt.comp_sub_const t t (sub_self t ▸ f.deriv h)).congr_of_eventuallyEq
  exact .of_forall fun s => congrArg (fun z => f.e (x z - x t)) (sub_add_cancel s t).symm

lemma eventually_source (h : G.HasVelocityAt x v t) (f : Frame G) :
    ∀ᶠ s in 𝓝 t, x s - x t ∈ f.e.source :=
  (h.continuousAt.sub_const (x t)).eventually (f.e.open_source.mem_nhds (by simpa using f.src))

lemma deriv_zero (h : G.HasVelocityAt x 0 t) (f : Frame G)
    (c : G.pt (.id K)) (hc : x t - c ∈ f.e.source) :
    HasDerivAt (fun s => f.e (x s - c)) 0 t := by
  let y s := f.e (x s - x t)
  have k : AnalyticAt K (fun z => f.e (f.e.symm z + (x t - c))) (y t) := by
    simp only [y, sub_self, f.zero]
    exact f.chart.analytic (by simpa [f.inv_zero] using hc)
      (f.analytic.add analyticPtAt_const)
  obtain ⟨L,hL⟩ := k.differentiableAt.restrictScalars ℝ
  have hd := hL.comp_hasDerivAt t (h.deriv f)
  rw [map_zero] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [h.eventually_source f] with s hs
  simp [y, f.e.left_inv hs]

variable [G.IsSmooth]

lemma locally_constant (h : ∀ᶠ s in 𝓝 t, G.HasVelocityAt x 0 s) :
    ∀ᶠ s in 𝓝 t, x s = x t := by
  obtain ⟨f⟩ := (inferInstance : Nonempty (Frame G))
  obtain ⟨r,hr,k⟩ := Metric.eventually_nhds_iff.mp
    (h.and (h.self_of_nhds.eventually_source f))
  have hd s (hs : s ∈ Metric.ball t r) := (k hs).1.deriv_zero f (x t) (k hs).2
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs
  have ht : t ∈ Metric.ball t r := Metric.mem_ball_self hr
  exact sub_left_inj.mp <| f.e.injOn (k hs).2 (k ht).2 <|
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t r).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun _ hz => (hd _ hz).deriv) hs ht

lemma eq_of_zero {S : Set ℝ} (ho : IsOpen S) (hc : IsPreconnected S)
    (h : ∀ s ∈ S, G.HasVelocityAt x 0 s) {t u} (ht : t ∈ S) (hu : u ∈ S) :
    x t = x u := by
  have := isPreconnected_iff_preconnectedSpace.mp hc
  have k : IsLocallyConstant (S.domRestrict x) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun s => continuous_subtype_val.continuousAt.eventually
      (locally_constant (mem_of_superset (ho.mem_nhds s.2) (fun z => h z)))
  exact k.apply_eq_of_preconnectedSpace ⟨_,ht⟩ ⟨_,hu⟩

end HasVelocityAt

namespace Impl

open FormalMultilinearSeries

lemma primitive {E : Type} [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
    {f : K → E} (hf : AnalyticAt K f 0) :
    ∃ g : K → E, AnalyticAt K g 0 ∧ g 0 = 0 ∧ ∀ᶠ t in 𝓝 (0:K), HasDerivAt g (f t) t := by
  obtain ⟨p,r,h⟩ := hf
  let q : FormalMultilinearSeries K K E
    | 0 => 0
    | n+1 => ContinuousMultilinearMap.mkPiRing K _ ((n.succ : K)⁻¹ • p.coeff n)
  have he n : q.coeff (n+1) = (n.succ : K)⁻¹ • p.coeff n := by
    simp [coeff, q, ContinuousMultilinearMap.mkPiRing_apply, -apply_eq_prod_smul_coeff]
  have hc n : q.derivSeries.coeff n 1 = p.coeff n := by
    rw [derivSeries_coeff_one, he, ← Nat.cast_smul_eq_nsmul K, smul_inv_smul₀]
    exact_mod_cast Nat.succ_ne_zero n
  have hr : r ≤ q.radius := by
    rw [← radius_shift]
    apply h.r_le.trans (radius_le_of_le _)
    intro n
    rw [shift, ContinuousMultilinearMap.curryRight_norm, norm_apply_eq_norm_coef,
        norm_apply_eq_norm_coef, he, norm_smul, norm_inv, norm_natCast]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by simp))
  have hq := (q.hasFPowerSeriesOnBall (h.r_pos.trans_le hr)).mono h.r_pos hr
  refine ⟨q.sum,hq.analyticAt,(hq.coeff_zero 1).symm, ?_⟩
  filter_upwards [Metric.eball_mem_nhds _ h.r_pos] with t ht
  let L := ContinuousLinearMap.apply K E (1 : K)
  have hd := L.hasSum (hq.fderiv.hasSum ht)
  have hs := h.hasSum ht
  simp [L, hc] at hd hs
  rw [hs.unique hd]
  exact (hq.analyticAt_of_mem ht).differentiableAt.hasFDerivAt.hasDerivAt

local instance complete [G.IsSmooth] : CompleteSpace G.Lie :=
  FiniteDimensional.complete K _

/-- For each curve through zero integrate its logarithmic derivative. -/
lemma curve_primitive [G.IsSmooth] (f : Frame G) (p : K → G.pt (.id K))
    (hp : G.AnalyticPtAt p 0) :
    ∃ q : K → G.Lie, AnalyticAt K q 0 ∧ q 0 = 0 ∧ ∀ᶠ a in 𝓝 (0:K), ∃ v,
      HasDerivAt q v a ∧ HasDerivAt (fun t => f.e (p t - p a)) v a := by
  let F (z : K × K) := f.e (p z.1 - p z.2)
  have h : AnalyticAt K F (0,0) := f.chart.analytic (by simpa using f.src)
    ((hp.comp (g := Prod.fst) (a := (0,0)) analyticAt_fst).sub
      (hp.comp (g := Prod.snd) (a := (0,0)) analyticAt_snd))
  let L := ContinuousLinearMap.apply K G.Lie ((1,0) : K × K)
  have diag : AnalyticAt K (fun a => (a,a)) (0:K) := analyticAt_id.prod analyticAt_id
  obtain ⟨q,hq,h0,hd⟩ := primitive ((L.analyticAt _).comp (h.fderiv.comp (f := fun a => (a,a)) diag))
  refine ⟨q,hq,h0,?_⟩
  filter_upwards [hd, diag.continuousAt.eventually ((isOpen_analyticAt _ _).mem_nhds h)]
    with a ha ha'
  exact ⟨_,ha,ha'.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun t => (t,a)) a ((hasDerivAt_id' a).prodMk (hasDerivAt_const ..))⟩

/-- Construct a local parameter together with a parameter on the Lie algebra
with matching differential. -/
def HasPair (L : G.Lie →L[K] G.Lie) : Prop :=
  ∃ (P : G.Lie → G.pt (.id K)) (Q : G.Lie → G.Lie),
    G.AnalyticPtAt P 0 ∧ AnalyticAt K Q 0 ∧
    P 0 = 0 ∧ Q 0 = 0 ∧ HasFDerivAt Q L 0 ∧
    ∀ᶠ z in 𝓝 (0:G.Lie), ∀ c : ℝ → G.Lie, c 0 = z → DifferentiableAt ℝ c 0 →
      ∃ v, G.HasVelocity (fun t => P (c t) - P z) v ∧ HasDerivAt (fun t => Q (c t)) v 0

lemma HasPair.add {L M : G.Lie →L[K] G.Lie} (h : HasPair L) (k : HasPair M) :
    HasPair (L + M) := by
  obtain ⟨p,q,hp,hq,hp₀,hq₀,d,h⟩ := h
  obtain ⟨p',q',kp,kq,kp₀,kq₀,e,k⟩ := k
  refine ⟨_,_,hp.add kp,hq.add kq,by simp [hp₀,kp₀],by simp [hq₀,kq₀],d.add e,?_⟩
  filter_upwards [h,k] with z hz kz c hc hd
  obtain ⟨v,hv,hv'⟩ := hz c hc hd
  obtain ⟨w,hw,hw'⟩ := kz c hc hd
  exact ⟨_,(hv.add hw).congr (.of_forall fun _ => (add_sub_add_comm ..).symm),hv'.add hw'⟩

variable [G.IsSmooth]

lemma HasPair.rankOne (l : G.Lie →L[K] K) (v : G.Lie) : HasPair (l.smulRight v) := by
  obtain ⟨f⟩ := (inferInstance : Nonempty (Frame G))
  let p (t : K) := f.e.symm (t • v)
  have ha : AnalyticAt K (fun t : K => t • v) 0 := analyticAt_id.smul analyticAt_const
  have hp : G.AnalyticPtAt p 0 := (AnalyticPtAt.comp · ha) (by simpa using f.analytic)
  have p₀ : p 0 = 0 := by simpa [p] using f.inv_zero
  obtain ⟨q,hq,q₀,hd⟩ := curve_primitive f p hp
  have d : HasDerivAt q v 0 := by
    obtain ⟨w,hw,hw'⟩ := hd.self_of_nhds
    suffices w = v from this ▸ hw
    apply hw'.unique
    have k : HasDerivAt (fun t : K => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0:K)).smul_const v
    refine k.congr_of_eventuallyEq ?_
    filter_upwards [ha.continuousAt.eventually (f.e.open_target.mem_nhds
      (by simpa using f.tgt))] with t ht
    rw [p₀, sub_zero]; exact f.e.right_inv ht
  have e := l.analyticAt 0
  refine ⟨p ∘ l,q ∘ l,(AnalyticPtAt.comp · e) (by simpa using hp),
    (AnalyticAt.comp · e) (by simpa using hq),by simp [p₀],by simp [q₀], ?_, ?_⟩
  · rw [← map_zero l] at d
    exact d.hasFDerivAt.comp 0 l.hasFDerivAt
  have hl : Tendsto l (𝓝 0) (𝓝 0) := by simpa using e.continuousAt.tendsto
  filter_upwards [hl.eventually hd, hl.eventually hp.eventually]
  rintro _ ⟨w,hw,hw'⟩ h c rfl hc
  have dlc := (l.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hc.hasDerivAt
  refine ⟨_,f.velocity (sub_self _) ?_ ?_,hw.scomp (h := l ∘ c) 0 dlc⟩
  · exact (h.continuousAt.comp (f := l ∘ c) dlc.continuousAt).sub continuousAt_const
  · exact hw'.scomp (h := l ∘ c) 0 dlc

lemma hasPairId (G : GS K) [G.IsSmooth] : HasPair (ContinuousLinearMap.id K G.Lie) := by
  let b := Module.finBasis K G.Lie
  let l i := (b.coord i).toContinuousLinearMap
  have e : ∑ i, (l i).smulRight (b i) = ContinuousLinearMap.id K G.Lie := by
    ext v : 1; rw [sum_apply]; exact b.sum_repr v
  rw [← e]
  refine Finset.sum_induction _ HasPair (fun _ _ => HasPair.add) ?_
    (fun i _ => HasPair.rankOne _ _)
  simpa using HasPair.rankOne 0 (0:G.Lie)


lemma ift {q : G.Lie → G.Lie} {x : G.Lie} (h : AnalyticAt K q x)
    (d : HasFDerivAt q (ContinuousLinearMap.id K _) x) :
    ∃ e : OpenPartialHomeomorph G.Lie G.Lie, x ∈ e.source ∧ q = e ∧
      AnalyticAt K e.symm (e x) := by
  let L := ContinuousLinearEquiv.refl K G.Lie
  have hs : HasStrictFDerivAt q L.toContinuousLinearMap x :=
    by simpa only [d.fderiv] using! h.hasStrictFDerivAt
  let e := hs.toOpenPartialHomeomorph q
  have hx : x ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨e,hx,rfl,e.analyticAt_symm (i := L) (e.map_source hx) ?_ ?_⟩
  · rw [e.left_inv hx]; exact h
  · rw [e.left_inv hx]; exact d.fderiv

omit [G.IsSmooth] in
lemma deriv_line (v : G.Lie) (t : ℝ) : HasDerivAt (fun s : ℝ => s • v) v t := by
  simpa using (hasDerivAt_id' t).smul_const v

lemma localExp (G : GS K) [G.IsSmooth] :
    ∃ f : G.Lie → G.pt (.id K), G.AnalyticPtAt f 0 ∧ f 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0:G.Lie), ∀ v (t : ℝ), t • v = z →
        G.HasVelocityAt (fun s => f (s • v)) v t := by
  obtain ⟨p,q,hp,hq,p₀,q₀,d,h⟩ := hasPairId G
  obtain ⟨e,he,rfl,ha⟩ := ift hq d
  rw [q₀] at ha
  have i₀ : e.symm 0 = 0 := (congrArg _ q₀.symm).trans (e.left_inv he)
  refine ⟨_,(AnalyticPtAt.comp · ha) (by rwa [i₀]),by simp [i₀,p₀],?_⟩
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa [i₀] using ha.continuousAt.tendsto
  filter_upwards [ht.eventually h, (isOpen_analyticAt _ _).mem_nhds ha,
    e.open_target.mem_nhds (q₀ ▸ e.map_source he)] with z hz dz ez v t htz
  let c (s : ℝ) := (s+t) • v
  have hc : HasDerivAt c v 0 := (deriv_line v _).comp_add_const 0 t
  have h0 : c 0 = z := by simpa [c]
  rw [← h0] at dz ez
  obtain ⟨w,hw,dw⟩ := hz (e.symm ∘ c) (congrArg e.symm h0)
    ((dz.differentiableAt.restrictScalars ℝ).comp _ hc.differentiableAt)
  have eq : w = v := dw.unique (hc.congr_of_eventuallyEq
    ((hc.continuousAt.eventually (e.open_target.mem_nhds ez)).mono fun _ hs => e.right_inv hs))
  rw [eq, ← htz] at hw
  exact hw

/-- Extend a local additive map on a convex open by dyadic subdivision. -/
lemma extend {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup A]
    (f : E → A) {U : Set E} (hu : U ∈ 𝓝 0) (hc : Convex ℝ U)
    (h : ∀ x ∈ U, ∀ y ∈ U, x+y ∈ U → f (x+y) = f x + f y) :
    ∃ g : E →+ A, Set.EqOn f g U := by
  let s (n : ℕ) (x : E) := ((2 : ℝ)⁻¹ ^ n) • x
  let p n x := (2 ^ n : ℕ) • f (s n x)
  have hu₀ := mem_of_mem_nhds hu
  have mem x : ∀ᶠ n in atTop, s n x ∈ U := by
    have ht : Tendsto (fun n => s n x) atTop (𝓝 0) := by
      simpa [s] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
          (by norm_num) (by norm_num)).smul_const x
    exact ht hu
  have compat x n (hn : s n x ∈ U) : ∀ᶠ m in atTop, p m x = p n x := by
    filter_upwards [eventually_ge_atTop n] with m hnm
    suffices s m x ∈ U ∧ p m x = p n x from this.2
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨hn,rfl⟩
    | succ m _ ih =>
      have e : s (m+1) x = (2 : ℝ)⁻¹ • s m x := by simp only [s, pow_succ', mul_smul]
      have hs : s (m+1) x ∈ U := by
        rw [e]; exact hc.smul_mem_of_zero_mem hu₀ ih.1 ⟨by norm_num,by norm_num⟩
      have eq : s (m+1) x + s (m+1) x = s m x := by rw [e, ← add_smul]; norm_num
      refine ⟨hs,Eq.trans ?_ ih.2⟩
      unfold p
      rw [pow_succ,mul_smul,two_smul,← h _ hs _ hs (eq ▸ ih.1), eq]
  have stable x : ∃ a, ∀ n, s n x ∈ U → p n x = a := by
    obtain ⟨m,hm⟩ := (mem x).exists
    refine ⟨p m x,fun n hn => ?_⟩
    obtain ⟨_,hx,hy⟩ := ((compat x n hn).and (compat x m hm)).exists
    exact hx.symm.trans hy
  choose g hg using stable
  have add x y : g (x+y) = g x + g y := by
    obtain ⟨n,hz,hx,hy⟩ := ((mem (x+y)).and ((mem x).and (mem y))).exists
    have e : s n (x+y) = s n x + s n y := smul_add ..
    rw [← hg _ n hz, ← hg _ n hx, ← hg _ n hy]
    unfold p
    rw [e,h _ hx _ hy (e ▸ hz),smul_add]
  have g₀ : g 0 = 0 := by simpa using (add 0 0).symm
  refine ⟨⟨⟨g,g₀⟩,add⟩, fun x hx => ?_⟩
  simpa [p,s] using hg x 0 (by simpa [s])

variable (G)

lemma existsExp : ∃ f, G.IsExp f ∧ G.AnalyticPtAt f 0 := by
  obtain ⟨f,hf,h₀,h⟩ := localExp G
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp h
  let U := Metric.ball (0:G.Lie) r
  have hu : U ∈ 𝓝 0 := Metric.ball_mem_nhds _ hr
  let S v := {t : ℝ | t • v ∈ U}
  have ho v : IsOpen (S v) :=
    Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
  have hc v : Convex ℝ (S v) :=
    (convex_ball _ _).linear_preimage (LinearMap.toSpanSingleton ℝ _ v)
  have zero v : 0 ∈ S v := by simpa [S] using mem_of_mem_nhds hu
  have one v (hv : v ∈ U) : 1 ∈ S v := by simpa [S]
  have add x (hx : x ∈ U) y (hy : y ∈ U) (hz : x+y ∈ U) : f (x+y) = f x + f y := by
    let c (t : ℝ) := f (t • (x+y)) - (f (t • x) + f (t • y))
    have d t (ht : t ∈ S (x+y) ∩ (S x ∩ S y)) : G.HasVelocityAt c 0 t := by
      rw [← sub_self (x+y)]
      exact (k ht.1 _ _ rfl).sub ((k ht.2.1 _ _ rfl).add (k ht.2.2 _ _ rfl))
    have e : c 1 = c 0 := HasVelocityAt.eq_of_zero
      ((ho _).inter ((ho _).inter (ho _)))
      (((hc _).inter ((hc _).inter (hc _))).isPreconnected) d
      ⟨one _ hz,one _ hx,one _ hy⟩ ⟨zero _,zero _,zero _⟩
    simpa [c,h₀,sub_eq_zero] using e
  obtain ⟨g,hg⟩ := extend f hu (convex_ball ..) add
  refine ⟨g, fun v => ?_, hf.congr (hg.eventuallyEq_of_mem hu)⟩
  refine HasVelocity.congr (k (zero v) v 0 rfl) ?_
  filter_upwards [(ho v).mem_nhds (zero v)] with t ht
  simp [h₀]; exact hg ht

lemma isExp_exp : G.IsExp G.exp :=
  Classical.epsilon_spec ((existsExp G).imp fun _ => And.left)

lemma eq_exp_of_hasVelocity (c : ℝ →+ G.pt (.id K)) (v : G.Lie)
    (h : G.HasVelocity c v) (t : ℝ) :
    c t = G.exp (t • v) := by
  have d s : G.HasVelocityAt (fun t => c t - G.exp (t • v)) 0 s := by
    rw [← sub_self v]
    exact HasVelocityAt.sub (h.congr (.of_forall fun _ => by simp))
      ((isExp_exp G v).congr (.of_forall fun _ => by simp [add_smul]))
  simpa [sub_eq_zero] using HasVelocityAt.eq_of_zero isOpen_univ isPreconnected_univ
    (fun s _ => d s) (Set.mem_univ t) (Set.mem_univ 0)

lemma analyticPtAt_exp (G : GS K) [G.IsSmooth] (v : G.Lie) : G.AnalyticPtAt G.exp v := by
  obtain ⟨f,hf,h⟩ := existsExp G
  have e : f = G.exp := by
    ext x : 1
    simpa using eq_exp_of_hasVelocity G
      (f.comp (LinearMap.toSpanSingleton ℝ _ x).toAddMonoidHom) x (hf x) 1
  rw [← e]
  have k : G.AnalyticPtAt (fun w => f (w-v)) v :=
    (AnalyticPtAt.comp · (analyticAt_id.sub analyticAt_const)) (by simpa)
  simpa using k.add (analyticPtAt_const (p := f v))

lemma isLocalHomeomorph_exp : IsLocalHomeomorph G.exp := by
  obtain ⟨f⟩ := (inferInstance : Nonempty (Frame G))
  intro v
  let g := (Homeomorph.subRight (G.exp v)).toOpenPartialHomeomorph.trans f.e
  have hv : G.exp v ∈ g.source :=
    ⟨True.intro,show G.exp v - G.exp v ∈ f.e.source from (sub_self (G.exp v) ▸ f.src)⟩
  have h : AnalyticAt K (g ∘ G.exp) v :=
    f.chart.analytic (by simpa using f.src)
      ((analyticPtAt_exp G v).sub (analyticPtAt_const (p := G.exp v)))
  obtain ⟨L,d⟩ := h.differentiableAt
  have e : L = ContinuousLinearMap.id K _ := by
    ext w : 1
    refine ((d.restrictScalars ℝ).comp_hasDerivAt_of_eq _
      ((deriv_line w 0).add_const v) (by simp)).unique ?_
    exact f.deriv ((isExp_exp G w).congr (.of_forall fun _ => by simp))
  rw [e] at d
  obtain ⟨q,hq,eq,-⟩ := ift h d
  have k : IsLocalHomeomorphOn (g ∘ G.exp) {v} := by
    rintro _ rfl; exact ⟨q,hq,eq⟩
  refine k.of_comp_left ?_ (fun _ _ => (analyticPtAt_exp G _).continuousAt) v rfl
  rw [Set.image_singleton]
  rintro _ rfl; exact ⟨g,hv,rfl⟩

end Impl
end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
