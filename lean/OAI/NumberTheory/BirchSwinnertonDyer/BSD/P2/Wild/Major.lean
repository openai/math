module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Geometry

/-!
# Continuous test profiles and strict majorants
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

open MeasureTheory Filter Topology Set Real Function
open scoped Pointwise

variable {F E : Level} {J K : Set F.Time}

/-- Continuous testing profiles, compactly supported away from 1. -/
@[ext]
structure Test (F : Level) where
  p : Profile
  reg : p.Regular F
  cont : Continuous (p.down F)
  quiet : p.down F =ᶠ[𝓝 1] 0

namespace Test

variable (t u : Test F)

def f : F.Time → ℝ := t.p.down F

lemma nonneg : 0 ≤ t.f := fun _ => t.reg.nonneg _

lemma good : Good (tsupport t.f) :=
  ⟨t.reg.compact.hasCompactSupport_down F, notMem_tsupport_iff_eventuallyEq.mpr t.quiet⟩

instance : Zero (Test F) := ⟨⟨0,.zero,continuous_const,.rfl⟩⟩

instance : Add (Test F) where
  add t u := ⟨t.p + u.p, t.reg.add u.reg, t.cont.add u.cont,
    (t.quiet.and u.quiet).mono fun _ ⟨h,k⟩ => (congrArg₂ (·+·) h k).trans (add_zero _)⟩

instance : Min (Test F) where
  min t u := ⟨t.p ⊓ u.p, t.reg.inf u.reg, t.cont.inf u.cont,
    (t.quiet.and u.quiet).mono fun _ ⟨h,k⟩ => (congrArg₂ min h k).trans (min_self _)⟩

def scale (a : ℝ) (h : 0 ≤ a) : Test F :=
  ⟨a • t.p, t.reg.smul h, continuous_const.mul t.cont,
    t.quiet.mono fun _ hx => (congrArg (a * ·) hx).trans (mul_zero _)⟩

@[simp] lemma zero_p : (0 : Test F).p = 0 := rfl
@[simp] lemma add_p : (t+u).p = t.p + u.p := rfl
@[simp] lemma inf_p : (t⊓u).p = t.p ⊓ u.p := rfl
@[simp] lemma scale_p (a h) : (t.scale a h).p = a • t.p := rfl
@[simp] lemma zero_f : (0 : Test F).f = 0 := rfl
@[simp] lemma add_f : (t+u).f = t.f + u.f := rfl
@[simp] lemma inf_f : (t⊓u).f = t.f ⊓ u.f := rfl
@[simp] lemma scale_f (a h) : (t.scale a h).f = a • t.f := rfl

def raise (t : Test F) (le : F ≤ E) : Test E :=
  ⟨t.p,t.reg.mono le,
    (t.cont.comp (Level.continuous_restrTime le)).congr (t.reg.atLevel.down_restrTime le),
    ((Level.continuous_restrTime le).continuousAt.eventually
      (show ∀ᶠ x in 𝓝 (Level.restrTime le 1), t.p.down F x = 0 by rw [map_one]; exact t.quiet)).mono
      fun x hx => (t.reg.atLevel.down_restrTime le x).symm.trans hx⟩

lemma raise_f (le : F ≤ E) (x) : (t.raise le).f x = t.f (Level.restrTime le x) :=
  (t.reg.atLevel.down_restrTime le x).symm

end Test

variable {H : F.Time → ℝ}

/-- Charges to be approximated from above. -/
structure High (H : F.Time → ℝ) : Prop where
  nonneg : 0 ≤ H
  meas : Measurable H
  good : Good (tsupport H)
  bound : ∃ b, ∀ x, H x ≤ b
  usc : ∀ᵐ x ∂(gammaTotal F), UpperSemicontinuousAt H x

lemma Test.high (t : Test F) : High t.f := by
  refine ⟨t.nonneg,t.cont.measurable,t.good,?_,
    .of_forall t.cont.upperSemicontinuous⟩
  obtain ⟨b,h⟩ := t.p.bounded
  exact ⟨b,fun _ => (le_abs_self _).trans (h _)⟩

lemma Good.tsupp (h : Good J) (he : support H ⊆ J) : Good (tsupport H) := by
  have sub : tsupport H ⊆ J := closure_minimal he h.1.isClosed
  exact h.mono (h.1.of_isClosed_subset (isClosed_tsupport _) sub) sub

lemma Good.high (h : Good J) {b : ℝ} (hb : 0 ≤ b) : High (J.indicator fun _ => b) :=
  ⟨indicator_nonneg (fun _ _ => hb),
    measurable_const.indicator h.meas,
    h.tsupp (support_indicator_subset ..), ⟨b, fun x => by
      by_cases m : x ∈ J <;> simp [m,hb]⟩,
    .of_forall (h.1.isClosed.upperSemicontinuous_indicator hb)⟩

lemma Good.integrable (h : Good J) (me : Measurable H) (su : support H ⊆ J)
    (bdd : ∃ b, ∀ x, |H x| ≤ b) :
    Integrable H (gammaTotal F) := by
  obtain ⟨b,bdd⟩ := bdd
  have i : Integrable (J.indicator fun _ => b) (gammaTotal F) :=
    (integrable_indicator_iff h.meas).mpr (integrableOn_const h.finite)
  refine i.mono' me.aestronglyMeasurable (.of_forall fun x => ?_)
  by_cases m : x ∈ J
  · simpa [m] using bdd x
  · simp [m, show H x = 0 from not_not.mp fun h => m (su h)]

lemma High.integrable (h : High H) : Integrable H (gammaTotal F) :=
  h.good.integrable h.meas subset_closure <|
    h.bound.imp fun _ b x => (abs_of_nonneg (h.nonneg x)).le.trans (b x)

def High.cls (h : High H) : F.Time →₁[gammaTotal F] ℝ := h.integrable.toL1 H

def Test.cls (t : Test F) := t.high.cls

namespace High

private def price (d h : ℝ) := d + (d+h)*exp d

private lemma price_mono (d : ℝ) : Monotone (price d) := by
  intro x y le
  unfold price
  gcongr

/-- Continuous strict majorant, itself controlled pointwise by nearby upper bounds. -/
private lemma thicken (h : High H) {d : ℝ} (hd : 0 < d)
    (big : Good (tube (3*d) (tsupport H))) :
    ∃ t : Test F, Over t.p H ∧ On t.p (tube (3*d) (tsupport H)) ∧
      ∀ x b, (∀ z ∈ tube (4*d) {x}, H z ≤ b) → t.f x ≤ price d b := by
  have nn {x : F.Time} {b} (hb : ∀ z ∈ tube (4*d) {x}, H z ≤ b) : 0 ≤ price d b := by
    have : 0 ≤ b := (h.nonneg x).trans (hb x (tube_self (by positivity) _ rfl))
    unfold price
    positivity
  let P (s : Set F.Time) := ∃ p : Profile, p.Regular F ∧ Continuous (p.down F) ∧
      On p (tube (3*d) (tsupport H)) ∧
      (∀ x b, (∀ z ∈ tube (4*d) {x}, H z ≤ b) → p.down F x ≤ price d b) ∧
      ∀ x ∈ s, ∀ w ∈ wind d, price d (H x) ≤ p.down F (w*x)
  suffices make : P (tsupport H) by
    obtain ⟨p,r,c,s,u,l⟩ := make
    exact ⟨⟨p,r,c,notMem_tsupport_iff_eventuallyEq.mp (big.tsupp s).2⟩,
      ⟨d,hd,fun x a => l x (subset_closure a.ne')⟩,s,u⟩
  apply h.good.1.induction_on (p := P)
  · exact ⟨0,.zero,continuous_const,fun _ ne => (ne rfl).elim,
      fun _ _ => nn, fun _ he => he.elim⟩
  · rintro _ _ sub ⟨p,pr,pc,ps,pu,pl⟩
    exact ⟨p,pr,pc,ps,pu,fun x hx => pl x (sub hx)⟩
  · rintro _ _ ⟨p,pr,pc,ps,pu,pl⟩ ⟨q,qr,qc,qs,qu,ql⟩
    refine ⟨p ⊔ q,pr.sup qr,pc.sup qc,?_,
      fun x b hb => max_le (pu x b hb) (qu x b hb), ?_⟩
    · intro x hx
      rw [Profile.down_sup] at hx
      rcases max_choice (p.down F x) (q.down F x) with e | e
      · exact ps (e.symm.trans_ne hx)
      · exact qs (e.symm.trans_ne hx)
    · rintro x (hx|hx) w hw
      · exact (pl x hx w hw).trans (le_max_left ..)
      · exact (ql x hx w hw).trans (le_max_right ..)
  intro x hx
  let s := tube d {x}
  refine ⟨s, mem_nhdsWithin_of_mem_nhds (tube_mem_nhds hd x), ?_⟩
  let b := sSup (H '' s)
  have bd : BddAbove (H '' s) := by
    obtain ⟨c,g⟩ := h.bound
    exact ⟨c, by rintro _ ⟨z,_,rfl⟩; exact g z⟩
  have upper z (hz : z ∈ s) : H z ≤ b := le_csSup bd (mem_image_of_mem H hz)
  have xs : x ∈ s := tube_self hd.le _ rfl
  have bn : 0 ≤ b := (h.nonneg x).trans (upper _ xs)
  obtain ⟨p,g,onp,fl,c⟩ := plateau_cont
    (show IsCompact (tube d s) from tube_compact (tube_compact isCompact_singleton)) hd
    (show 0 ≤ price d b by unfold price; positivity)
  have on' : On p (tube (3*d) {x}) :=
    onp.mono (tube_tube.trans (tube_tube.trans (tube_mono (by linarith) .rfl)))
  refine ⟨p,g.reg,c,on'.mono (tube_mono le_rfl (singleton_subset_iff.mpr hx)),
    ?_,fun z hz w hw => (price_mono d (upper z hz)).trans (fl ⟨w,hw,z,hz,rfl⟩)⟩
  intro y a ha
  by_cases ne : p.down F y = 0
  · exact ne.le.trans (nn ha)
  refine (g.bound y).trans (price_mono d (csSup_le ⟨_,mem_image_of_mem H xs⟩ ?_))
  rintro _ ⟨z,hz,rfl⟩
  have hor := tube_mono (le_refl d) (singleton_subset_iff.mpr (tube_swap (on' ne))) hz
  exact ha z (tube_mono (by linarith) .rfl (tube_tube hor))

private lemma sequence (h : High H) :
    ∃ (t : ℕ → Test F) (J : Set F.Time) (b : ℝ), Good J ∧
      (∀ n, Over (t n).p H) ∧
      (∀ n x, (t n).f x ≤ J.indicator (fun _ => b) x) ∧
      ∀ x, UpperSemicontinuousAt H x → Tendsto (fun n => (t n).f x) atTop (𝓝 (H x)) := by
  obtain ⟨r,hr,g⟩ := (eventually_pos.and
    ((mul_small (by norm_num : (0:ℝ) < 3)).eventually h.good.tube_eventually)).exists
  obtain ⟨d,lim,spec⟩ := exists_seq_forall_of_frequently
    (eventually_pos.and (small.eventually (ge_mem_nhds hr))).frequently
  have sub n : tube (3*d n) (tsupport H) ⊆ tube (3*r) (tsupport H) :=
    tube_mono (mul_le_mul_of_nonneg_left (spec n).2 (by norm_num)) .rfl
  choose t ov su bd using fun n => h.thicken (spec n).1
    (g.mono (tube_compact h.good.1) (sub n))
  obtain ⟨b,upper⟩ := h.bound
  refine ⟨t,_,price r b,g,ov,?_,?_⟩
  · intro n x
    by_cases hx : x ∈ tube (3*r) (tsupport H)
    · rw [indicator_of_mem hx]
      refine (bd n x b (fun _ _ => upper _)).trans ?_
      have le := (spec n).2
      have bn : 0 ≤ b := (h.nonneg x).trans (upper _)
      unfold price
      gcongr
    · rw [indicator_of_notMem hx]
      exact le_of_eq (not_not.mp fun ne => hx (sub n (su n ne)))
  · intro x c
    refine tendsto_order.mpr ⟨fun _ lt => .of_forall fun n =>
      lt.trans_le ((ov n).le (t n).reg x), ?_⟩
    intro a lt
    obtain ⟨k,hk,lt⟩ := exists_between lt
    have nh : {y | H y < k} ∈ 𝓝 x := c _ hk
    have tend : Tendsto (fun d => price d k) (𝓝[>] 0) (𝓝 k) := by
      simpa [price] using small.add ((small.add_const k).mul small.rexp)
    filter_upwards [((mul_small (by norm_num : (0:ℝ) < 4)).comp lim).eventually
      (tube_le_nhds nh), (tend.comp lim).eventually (gt_mem_nhds lt)] with n close low
    exact (bd n x k (fun _ hz => le_of_lt (close hz))).trans_lt low

end High

lemma distL {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    dist (hf.toL1 f) (hg.toL1 g) = ∫ x, |f x - g x| ∂μ := by
  rw [dist_eq_norm, ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm (hf.sub hg).aestronglyMeasurable]
  simp

lemma High.approx (h : High H) :
    ∃ t : ℕ → Test F, (∀ n, Over (t n).p H) ∧ Tendsto (fun n => (t n).cls) atTop (𝓝 h.cls) := by
  obtain ⟨t,J,b,g,ov,bd,lim⟩ := h.sequence
  refine ⟨t,ov,?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [Test.cls, cls, distL]
  rw [show (0 : ℝ) = ∫ _ : F.Time, (0 : ℝ) ∂(gammaTotal F) by simp]
  apply tendsto_integral_of_dominated_convergence (J.indicator fun _ => b)
  · intro n
    exact (continuous_abs.measurable.comp ((t n).high.meas.sub h.meas)).aestronglyMeasurable
  · exact (integrable_indicator_iff g.meas).mpr (integrableOn_const g.finite)
  · intro n
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_abs]
    have le : H x ≤ (t n).f x := (ov n).le (t n).reg x
    rw [abs_of_nonneg (sub_nonneg.mpr le)]
    exact (sub_le_self _ (h.nonneg x)).trans (bd n x)
  · filter_upwards [h.usc] with x hx
    simpa using ((lim x hx).sub_const (H x)).abs

lemma Test.ae (t : Test F) : t.cls =ᵐ[gammaTotal F] t.f :=
  t.high.integrable.coeFn_toL1

namespace Test

@[simp] lemma cls_zero : (0 : Test F).cls = 0 := Integrable.toL1_zero (by simp)

@[simp] lemma cls_add (t u : Test F) : (t+u).cls = t.cls + u.cls :=
  Integrable.toL1_add _ _ t.high.integrable u.high.integrable

def pair (p : Test F × Test F) := p.1.cls - p.2.cls

@[simp] lemma pair_add (p q : Test F × Test F) : pair (p + q) = pair p + pair q := by
  simp [pair]; abel

private lemma ind_approx (g : Good J) (b : ℝ) :
    indicatorConstLp 1 g.meas g.finite b ∈ closure (range pair) := by
  rw [← posPart_sub_negPart b, ← indicatorConstLp_sub]
  obtain ⟨u,_,hu⟩ := (g.high (posPart_nonneg b)).approx
  obtain ⟨v,_,hv⟩ := (g.high (negPart_nonneg b)).approx
  exact isClosed_closure.mem_of_tendsto (hu.sub hv)
    (.of_forall fun n => subset_closure ⟨(u n,v n),rfl⟩)

lemma dense : DenseRange (pair (F := F)) := by
  refine Lp.induction ENNReal.one_ne_top (fun f => f ∈ closure (range (pair (F := F))))
    ?_ ?_ isClosed_closure
  · intro b s hs hfin
    rw [Lp.simpleFunc.coe_indicatorConst]
    obtain ⟨r,_,rg,rl⟩ := exists_seq_strictAnti_tendsto' (show (0 : ENNReal) < 1 from zero_lt_one)
    choose K sub cp low using fun n => (hs.diff (measurableSet_singleton 1)).exists_isCompact_sdiff_lt
      ((measure_mono sdiff_subset).trans_lt hfin).ne (rg n).1.ne'
    have good n : Good (K n) := ⟨cp n, fun h => (sub n h).2 rfl⟩
    have err : Tendsto (fun n => gammaTotal F (symmDiff (K n) s)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds rl
        (fun _ => bot_le) (fun n => ?_)
      rw [symmDiff_of_le ((sub n).trans sdiff_subset),
        ← measure_sdiff_null (gammaTotal_one F), Set.sdiff_sdiff_comm]
      exact (low n).le
    exact isClosed_closure.mem_of_tendsto (tendsto_indicatorConstLp_set
      (ht := fun n => (good n).meas) (hμt := fun n => (good n).finite)
      ENNReal.one_ne_top err) (.of_forall fun n => ind_approx (good n) b)
  · intro _ _ _ _ _ hx hy
    refine map_mem_closure₂ continuous_add hx hy ?_
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    exact ⟨_,pair_add p q⟩

private lemma extend_additive
    {X Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [Add X]
    {i : X → Y} (dr : DenseRange i) (ia : ∀ x y, i (x+y) = i x + i y)
    {f : X → Z} (fa : ∀ x y, f (x+y) = f x + f y)
    (fd : ∀ x y, dist (f x) (f y) ≤ dist (i x) (i y)) :
    ∃ T : Y →L[ℝ] Z, ∀ x, T (i x) = f x := by
  let : PseudoMetricSpace X := .induced i inferInstance
  have ui := (show Isometry i from fun _ _ => rfl).isUniformInducing
  have uf : UniformContinuous f := LipschitzWith.uniformContinuous (K := 1)
    (.of_dist_le_mul (fun x y => by rw [NNReal.coe_one, one_mul]; exact fd x y))
  let e := (ui.isDenseInducing dr).extend f
  have ec : Continuous e := (uniformContinuous_uniformly_extend ui dr uf).continuous
  have ei x : e (i x) = f x := uniformly_extend_of_ind ui dr uf x
  have ea : ∀ x y, e (x+y) = e x + e y :=
    dr.induction_on₂ (isClosed_eq (ec.comp continuous_add)
      ((ec.comp continuous_fst).add (ec.comp continuous_snd)))
      (fun x y => by rw [← ia, ei, ei, ei, fa])
  have ez : e 0 = 0 := by simpa using (ea 0 0).symm
  exact ⟨(⟨⟨e,ez⟩,ea⟩ : Y →+ Z).toRealLinearMap ec,ei⟩

lemma integral_cls (t : Test F) : L1.integralCLM t.cls = ∫ x, t.f x ∂(gammaTotal F) :=
  by rw [← L1.integral_eq, L1.integral_eq_integral]; exact integral_congr_ae t.ae

lemma extension {Y : Type*} [CostSpace Y]
    (d : Test F → Y) (mono : ∀ t u, t.f ≤ u.f → d t ≤ d u)
    (charge : ∀ t, cost (d t) = ∫ x, t.f x ∂(gammaTotal F))
    (plus : ∀ t u, d (t+u) = d t + d u) :
    ∃ D : (F.Time →₁[gammaTotal F] ℝ) →L[ℝ] Y,
      (∀ t : Test F, D t.cls = d t) ∧
      (∀ x, cost (D x) = L1.integralCLM x) ∧
      (∀ x, ‖D x‖ ≤ ‖x‖) ∧ (∀ x, 0 ≤ x → 0 ≤ D x) := by
  have lip (t u : Test F) : ‖d t - d u‖ ≤ ‖t.cls - u.cls‖ := by
    let m := t ⊓ u
    rw [← dist_eq_norm, ← dist_eq_norm, cls, cls, High.cls, High.cls, distL]
    refine (dist_triangle _ (d m) _).trans ?_
    rw [dist_comm (d t),
      dist_eq_cost_sub (mono m t inf_le_left),
      dist_eq_cost_sub (mono m u inf_le_right), charge, charge, charge,
      ← integral_sub' t.high.integrable m.high.integrable,
      ← integral_sub' u.high.integrable m.high.integrable,
      ← integral_add (t.high.integrable.sub m.high.integrable)
        (u.high.integrable.sub m.high.integrable)]
    refine le_of_eq (integral_congr_ae (.of_forall fun x => ?_))
    change t.f x - min (t.f x) (u.f x) + (u.f x - min (t.f x) (u.f x)) = |t.f x - u.f x|
    rcases le_total (t.f x) (u.f x) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  let e (p : Test F × Test F) := d p.1 - d p.2
  have add p q : e (p+q) = e p + e q := by simp [e,plus]; abel
  have ed p q : dist (e p) (e q) ≤ dist (pair p) (pair q) := by
    have l := lip (p.1+q.2) (q.1+p.2)
    rw [plus, plus, cls_add, cls_add] at l
    rw [dist_eq_norm, dist_eq_norm, pair, pair]
    dsimp only [e]
    convert! l using 2 <;> abel
  obtain ⟨D,h⟩ := extend_additive dense pair_add add ed
  have c : ∀ x, cost (D x) = L1.integralCLM x := by
    intro x
    refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (fun p => ?_)
    rw [h]
    dsimp only [e]
    rw [map_sub,pair,map_sub,charge,charge,integral_cls,integral_cls]
  have n : ∀ x, ‖D x‖ ≤ ‖x‖ := by
    intro x
    refine dense.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) (fun p => ?_)
    rw [h]
    exact lip _ _
  refine ⟨D,?_,c,n,?_⟩
  · have z : d 0 = 0 := by
      have zz : (0:Test F) + 0 = 0 := Test.ext (add_zero _)
      simpa [zz] using (plus 0 0).symm
    intro t
    simpa [pair,e,z] using h (t,0)
  · intro x hx
    suffices D x = |D x| from this.symm ▸ abs_nonneg (D x)
    apply eq_of_cost (le_abs_self _)
    refine le_antisymm (cost_mono (le_abs_self _)) ?_
    rw [← norm_eq_cost (abs_nonneg _), norm_abs_eq_norm, c]
    refine (n x).trans ?_
    rw [L1.norm_eq_integral_norm, ← L1.integral_eq, L1.integral_eq_integral]
    exact le_of_eq (integral_congr_ae (((Lp.coeFn_nonneg x).mpr hx).mono
      fun _ h => Real.norm_of_nonneg h))

end Test

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
