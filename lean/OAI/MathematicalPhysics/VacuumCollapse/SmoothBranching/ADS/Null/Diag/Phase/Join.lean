module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase.Pressing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Opening
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIImage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIBlind

/-!
# Scalar potential assembly

Three parts:

* Opening ray kernels to obtain phase surfaces.
* Their costs.
* Assembly of the scalar potentials.

Compare ADS Xray ("Summation and the principal part of the action",
"The scalar phase on a high pair"),
and use of the ray budget (also here).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Micro RM Years Action Front WGeo Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Years.TimePrice RM.BudgetPrice

section Links

/-!
# Ray kernels at the open end

Opening a principal term at a hard pair leaves kernels to be
recorded in the scalar potential. We do this in the surface
formalism, to use `imprinting` later.

* A wire `w` addresses one of the two-ended kernels and which
  end is open.
* First event in `channel` is the open end. The mask (`joins`)
  decides which event pairs actually conduct.
* `link` feeds in a net of rays at the far end.
* `fans` sums over all far events; `wheel` also sums wires.
* Feeding nets at both ends gives back the original interaction
  (`link_principle`), by finite rank.

Here we include facts independent of asymptotic estimates, including
the effect of varying the duration parameter.
-/

/-! ## Finite ranks -/

theorem lin_l (F : RawField) : IsLinearMap ℂ (fun v => cbra v F) :=
  ⟨fun _ _ => cbra_add_left .., fun _ _ => cbra_smul_left ..⟩

theorem lin_r (F : RawField) : IsLinearMap ℂ (cbra F) :=
  ⟨fun _ _ => cbra_add_right .., fun _ _ => cbra_smul_right ..⟩

section
variable [CutAPI] {k : ℝ} (hk : 1 ≤ k) {E : Type} [TopologicalSpace E]
include hk

theorem cont_cut [Period] {f : E → RawField} (h : Continuous f)
    (g : ∀ x, ∃ v, cut k v = f x) {T : RawField → ℂ} (ht : IsLinearMap ℂ T) :
    Continuous (fun x => T (f x)) := by
  classical
  let s := (cut_laws hk).finite.rows.toFinset
  let a (i : CIdx × RawIx) : RawField := Pi.single i 1
  have hv x : f x = ∑ i ∈ s, f x i • a i := by
    obtain ⟨v, hv⟩ := g x
    rw [←hv]
    funext j
    by_cases hj : j ∈ s
    · simp [Finset.sum_apply,a,Pi.single_apply,hj]
    · have hz : cut k v j = 0 := by
        by_contra hn
        obtain ⟨i,hj',-⟩ := exists_of_ap_ne hn
        exact hj ((Set.Finite.mem_toFinset _).mpr ⟨i,hj'⟩)
      simp [Finset.sum_apply,a,Pi.single_apply,hj,hz]
  let L := ht.mk' _
  exact (continuous_finsetSum s (fun i _ =>
    (continuous_apply i |>.comp h).smul (continuous_const (y := L (a i))))).congr
      (fun x => by
        change (∑ i ∈ s, f x i • L (a i)) = L (f x)
        simpa only [map_sum,map_smul] using congrArg L (hv x).symm)

end

theorem conjugate_current_form [BaseAPI] {v : RawField} (h : FinSupp v) (w : RawField) :
    conj (cbra v w) = cbra (cbar v) (cbar w) := by rw [h.cbra_comm,conj_cbra]

variable [Request] [Design] [RawKit] [TieSym]

section
variable [Moment] [KitPt] [StagePt] [Horizon]

theorem lin_current (e : Event) (y a) : IsLinearMap ℂ (e.current .actual y a) where
  map_add x z := by simp only [Event.current,map_add,Pi.add_apply,dotProduct_add,smul_add]
  map_smul c x := by
    simp only [Event.current,map_smul,Pi.smul_apply,dotProduct_smul]
    exact smul_comm ..

theorem r_current (e : Event) (y a) (c : ℝ) (x) :
    e.current .actual y a (c • x) = c • e.current .actual y a x := by
  simpa only [Complex.coe_smul] using (lin_current e y a).map_smul c x

theorem current_zero (e : Event) (y a) : e.current .actual y a 0 = 0 :=
  map_zero ((lin_current e y a).mk' _)

theorem linA (e : Event) : IsLinearMap ℂ (seedA e) where
  map_add x z := by
    funext y a
    simp only [seedA,Event.probe,map_add,(lin_current ..).map_add,cbra_add_right,Pi.add_apply]
    exact add_add_add_comm ..
  map_smul c x := by
    funext y a
    simp only [seedA,Event.probe,map_smul,(lin_current ..).map_smul,(lin_r ..).map_smul,
      Pi.smul_apply,smul_add]

omit [RawKit] in
theorem linF (e : Event) : IsLinearMap ℂ (seedF e) where
  map_add _ _ := by funext y a; exact cbra_add_right ..
  map_smul _ _ := by funext y a; exact cbra_smul_right ..

variable [CutAPI] {e : Event} (hk : 1 ≤ e.k) (ho : Optics e .actual)
include hk ho

theorem principleF (F n) : Net.integral n (seedF e F) = cbra (emit e n) F :=
  (emit_through hk ho n _ (lin_l F)).symm

variable {E : Type} [TopologicalSpace E]

theorem contF {F : E → RawField} (h : Continuous F) (y a) :
    Continuous (fun t => seedF e (F t) y a) := by
  obtain ⟨v,hv⟩ := ho.response_range y a
  simp only [seedF,←hv,(cut_laws hk).cbra]
  exact cont_cut hk ((cut_laws hk).rowFin.continuous.comp h)
    (fun t => ⟨F t,rfl⟩) (lin_r v)

theorem contA {x : E → RunField} (hx : Continuous (fun t => injectPair (x t)))
    (h : Continuous (fun t => opK (injectPair (x t)))) (y a) :
    Continuous (fun t => seedA e (x t) y a) := by
  refine Continuous.add ?_ (contF hk ho h y a)
  exact cont_cut hk ((cut_laws hk).rowFin.continuous.comp hx)
    (fun _ => ⟨_,rfl⟩) (lin_current e y a)

/-- Continuity on the range of the band, with query varying instead. -/
theorem cont_current (v : RawField) :
    Continuous (fun z : ESU × S2 => e.current .actual z.1 z.2 (cut e.k v)) :=
  ((ho.probe_cont v).sub (cont_cut hk ho.response_cont
    (fun _ => ho.response_range ..) (lin_l (RayBG.actual.hessian v)))).congr
      fun _ => add_sub_cancel_right ..

variable [BaseAPI]

omit [CutAPI] hk in
theorem realF {F : RawField} (h : cbar F = F) (y a) :
    conj (seedF e F y a) = seedF e F y a := by
  rw [seedF,conjugate_current_form (ho.response_finite ..),ho.response_real,h]

variable [MirrorOK]

theorem conj_current {F : RawField} (h : ∃ v, cut e.k v = F) (y a) :
    conj (e.current .actual y a F) = e.current .actual y a (cbar F) := by
  obtain ⟨v,rfl⟩ := h
  rw [←(cut_laws hk).bar_ap, ho.current_test, ho.current_test, Complex.real_smul,
    map_mul, Complex.conj_ofReal, conjugate_current_form (ho.j_finite ..), ho.j_real]
  have g : cbar (e.turnRaw v) = e.turnRaw (cbar v) := by
    unfold Event.turnRaw; split; exact MirrorOK.state.cbar_ap ..; rfl
  rw [g]; rfl

theorem realA {x : RunField} (hx : cbar (injectPair x) = injectPair x)
    (h : cbar (opK (injectPair x)) = opK (injectPair x)) (y a) :
    conj (seedA e x y a) = seedA e x y a := by
  rw [seedA,Event.probe,map_add,conj_current hk ho ⟨_,rfl⟩,←(cut_laws hk).bar_ap,hx]
  exact congrArg _ (realF ho h y a)

end

/-! ## The three wires -/

inductive Wire
| read | write | couple

section
variable [Moment]

def joins (w : Wire) (e f : Event) : Prop :=
  match w with
  | .read => MaskB e f
  | .write => MaskB f e
  | .couple => MaskC f e

omit [RawKit] [TieSym] in
theorem joins_neighbors {w : Wire} {e f : Event} (h : joins w e f) :
    Neighbors e f ∨ Neighbors f e := by
  cases w
  · exact .inl h.1
  · exact .inr h.1
  · exact .inr h.1

variable [KitPt] [StagePt] [Horizon]

def channel (w : Wire) (e f : Event) (y : ESU) (a : S2) : Surface :=
  match w with
  | .read => seedB e f y a
  | .write => fun z c => seedB f e z c y a
  | .couple => fun z c => seedC f e z c y a

def link (w : Wire) (e f : Event) (m' : Net) : Surface :=
  fun y a => m'.integral (channel w e f y a)

def chargeWire (w : Wire) (e : Event) (n : Net) (f : Event) (m' : Net) : ℂ :=
  match w with
  | .read => crossB e n f m'
  | .write => crossB f m' e n
  | .couple => crossC f m' e n

theorem lin_ask (e : Event) (n : Net) : IsLinearMap ℂ (ask e n) where
  map_add x z := by simp only [ask,(lin_current ..).map_add,n.integral_add]
  map_smul c x := by simp only [ask,(lin_current ..).map_smul,n.integral_smul]

variable [CutAPI] {e f : Event} (hk : 1 ≤ e.k) (ho : Optics e .actual)
  (hk' : 1 ≤ f.k) (ho' : Optics f .actual)
include hk ho hk' ho'

theorem link_principle (w : Wire) (n m' : Net) :
    n.integral (link w e f m') = chargeWire w e n f m' := by
  cases w
  · exact (n.integral_congr fun y a =>
      emit_through hk' ho' m' _ (lin_current e y a)).symm
  · exact (emit_through hk ho n _ (lin_ask f m')).symm
  · refine Eq.trans ?_ (emit_through hk ho n _ (lin_l (opK (emit f m')))).symm
    refine n.integral_congr fun y a => ?_
    exact (emit_through hk' ho' m' _
      (((lin_r (e.response .actual y a)).mk' _).comp opK.run).isLinear).symm

variable {w : Wire}

omit hk in
theorem cont_channel (h : joins w e f) (y a) :
    Continuous (Function.uncurry (channel w e f y a)) := by
  cases w
  · exact cont_cut hk' ho'.response_cont (fun _ => ho'.response_range ..) (lin_current e y a)
  · obtain ⟨v,hv⟩ := ho.response_range y a
    rw [← h.2] at hv
    have g := cont_current hk' ho' v
    rw [hv] at g
    exact g
  · exact cont_cut hk' ho'.response_cont (fun _ => ho'.response_range ..)
      (((lin_r (e.response .actual y a)).mk' _).comp opK.run).isLinear

theorem real_channel [BaseAPI] [MirrorOK] (hK : cbarMat opK = opK)
    (h : joins w e f) (y a z c) :
    conj (channel w e f y a z c) = channel w e f y a z c := by
  cases w
  · rw [channel,seedB,conj_current hk ho _ y a,ho'.response_real]
    rw [h.2]
    exact ho'.response_range ..
  · simp only [channel,seedB]
    rw [conj_current hk' ho' _ z c,ho.response_real]
    rw [h.2]
    exact ho.response_range ..
  · have hb : cbar (opK (f.response .actual z c)) = opK (f.response .actual z c) := by
      rw [← cbarMat_ap_cbar (.of_finSupp (ho'.response_finite ..)), hK,ho'.response_real]
    exact realF ho hb y a

end

/-! ## Localization and silence -/

section
variable [Moment] [KitPt] [StagePt] [Horizon] {e f : Event} {y z : ESU} (hw : e.weight y = 0)
include hw

theorem nop_current (a v) : e.current .actual y a v = 0 := by
  rw [Event.current,hw,zero_mul,zero_smul]

omit [RawKit] in
theorem nop_response (a) : e.response .actual y a = 0 := by
  simp only [Event.response,hw,zero_mul,zero_smul]

theorem nopA (x a) : seedA e x y a = 0 := by
  rw [seedA,Event.probe,nop_current hw,nop_response hw,cbra_zero_left,add_zero]

omit [RawKit] in
theorem nopF (F a) : seedF e F y a = 0 := by
  rw [seedF,nop_response hw,cbra_zero_left]

theorem nop_channel (w : Wire) (f : Event) (a z c) :
    channel w e f y a z c = 0 ∧ channel w f e z c y a = 0 := by
  cases w <;> simp only [channel,seedB,seedC,nop_current hw,nop_response hw,current_zero,
    map_zero,cbra_zero_left,cbra_zero_right,and_self]

theorem nop_link (w : Wire) (f : Event) (m' : Net) (a) : link w e f m' y a = 0 :=
  (m'.integral_congr fun _ _ => (nop_channel hw w f a ..).1).trans m'.integral_zero

omit [Request] [Design] [RawKit] [TieSym] [Moment] [KitPt] [StagePt] hw in
theorem mute {e : Event} (h : e.tile.factor tT = 0) (y) : e.weight y = 0 := by
  rw [Event.weight, Tile.weight,h,zero_mul]

omit hw in
theorem mute_link (h : f.tile.factor tT = 0) (w : Wire) (m' : Net) : link w e f m' = 0 := by
  funext y a
  exact (m'.integral_congr fun z _ => (nop_channel (mute h z) w e ..).2).trans m'.integral_zero

end

/-! ## Changing the horizon -/

/-- Two horizons related by a factor at this event. -/
def Dimmer (e : Event) (s t c : ℝ) : Prop :=
  e.tile.factor t = c * e.tile.factor s

section

local macro:max "at[" s:term "] " x:term:arg : term =>
  `(letI : Horizon := ⟨$s⟩; $x)

namespace Dimmer
variable {e f : Event} {s t c d' : ℝ} (h : Dimmer e s t c)
include h

omit [Request] [Design] [RawKit] [TieSym] in
theorem weight (y) : at[t] (e.weight y) = c * at[s] (e.weight y) := by
  change e.tile.factor t * _ = c * (e.tile.factor s * _)
  rw [h,mul_assoc]

variable [Moment] [KitPt] [StagePt]

theorem current (y a v) :
    at[t] (e.current .actual y a v) = c • at[s] (e.current .actual y a v) := by
  simp only [Event.current,h.weight,mul_assoc,mul_smul]

omit [RawKit] in
theorem response (y a) :
    at[t] (e.response .actual y a) = c • at[s] (e.response .actual y a) := by
  simp only [Event.response,h.weight,mul_assoc,mul_smul]

theorem seed (x y a) :
    at[t] (seedA e x y a) = c • at[s] (seedA e x y a) := by
  simp only [seedA,Event.probe,h.current,h.response,cbra_rsmul_left,smul_add]; rfl

omit [RawKit] in
theorem force (F y a) :
    at[t] (seedF e F y a) = c • at[s] (seedF e F y a) := by
  simp only [seedF,h.response,cbra_rsmul_left]; rfl

theorem wire (g : Dimmer f s t d') (w y a z u) :
    at[t] (channel w e f y a z u) = (c*d') • at[s] (channel w e f y a z u) := by
  cases w
  · simp only [channel,seedB,h.current,g.response,r_current,mul_smul]
  · simp only [channel,seedB,g.current,h.response,r_current,mul_smul,smul_comm c d']
  · simp only [channel,seedC,h.response,g.response,cbra_rsmul_left,
      MatOp.ap_smul,cbra_rsmul_right,mul_smul,smul_comm c d']; rfl

end Dimmer

omit [Request] [Design] [RawKit] [TieSym] in
theorem dimming {e : Event} (h : Continuous e.tile.factor) :
    ∃ s : ℝ, ∃ c : ℝ → ℝ, Continuous c ∧ ∀ t, Dimmer e s t (c t) := by
  by_cases g : ∀ t, e.tile.factor t = 0
  · exact ⟨0,fun _ => 0,continuous_const,fun t => (g t).trans (zero_mul _).symm⟩
  · obtain ⟨s,hs⟩ := not_forall.mp g
    exact ⟨s,_,h.div_const _,fun _ => (div_mul_cancel₀ _ hs).symm⟩

variable [Moment] [KitPt] [StagePt] [CutAPI]

structure Lamp (e : Event) : Prop where
  k : 1 ≤ e.k
  smooth : Continuous e.tile.factor
  rays [Horizon] : Optics e .actual

variable {E : Type} [TopologicalSpace E] {e f : Event} (he : Lamp e)
variable {t : E → ℝ} (ht : Continuous t)
include he ht

theorem wetA {x : E → RunField}
    (hx : Continuous (fun p => injectPair (x p)))
    (h : Continuous (fun p => opK (injectPair (x p)))) :
    Continuous (fun p => at[t p] (seedA e (x p))) := by
  obtain ⟨s,c,hc,g⟩ := dimming he.smooth
  let : Horizon := ⟨s⟩
  exact continuous_pi fun y => continuous_pi fun a =>
    ((hc.comp ht).smul (contA he.k he.rays hx h y a)).congr
      fun p => ((g (t p)).seed ..).symm

theorem wetF {F : E → RawField} (h : Continuous F) :
    Continuous (fun p => at[t p] (seedF e (F p))) := by
  obtain ⟨s,c,hc,g⟩ := dimming he.smooth
  let : Horizon := ⟨s⟩
  exact continuous_pi fun y => continuous_pi fun a =>
    ((hc.comp ht).smul (contF he.k he.rays h y a)).congr
      fun p => ((g (t p)).force ..).symm

theorem wet_channel (hf : Lamp f) {w} (h : joins w e f) (y a) :
    Continuous (fun p : E × ESU × S2 => at[t p.1] (channel w e f y a p.2.1 p.2.2)) := by
  by_cases g : ∃ s, e.tile.factor s ≠ 0 ∧ f.tile.factor s ≠ 0
  · obtain ⟨s,hs,hs'⟩ := g
    let : Horizon := ⟨s⟩
    have hc := cont_channel he.rays hf.k hf.rays h y a
    have hm := (he.smooth.div_const (e.tile.factor s)).mul (hf.smooth.div_const (f.tile.factor s))
    refine (((hm.comp ht).comp continuous_fst).smul (hc.comp continuous_snd)).congr ?_
    intro p
    exact (Dimmer.wire (s := s) (div_mul_cancel₀ _ hs).symm
      (div_mul_cancel₀ _ hs').symm w ..).symm
  · refine (continuous_const (y := (0 : ℂ))).congr ?_
    intro p
    let : Horizon := ⟨t p.1⟩
    rcases eq_or_ne (e.tile.factor tT) 0 with h | h
    · exact (nop_channel (mute h y) w f ..).1.symm
    · have q : f.tile.factor tT = 0 := by_contra fun q => g ⟨_,h,q⟩
      exact (nop_channel (mute q _) w e ..).2.symm

end

/-! ## Summing links -/

variable [Scene] [Mosaic] [Kit] [Stage] [RakeData]

section
variable [UIdx]

open scoped Classical in
def spokes (w : Wire) (e : Event) := spine.filter (joins w e)

omit [Kit] [Stage] [RakeData] [RawKit] [TieSym] in
open scoped Classical in
theorem spoke (w e f) : f ∈ spokes w e ↔ f ∈ spine ∧ joins w e f :=
  Finset.mem_filter

section
variable [Horizon]

def fans (w : Wire) (e : Event) (x y : Wave) : Surface :=
  ∑ f ∈ spokes w e, link w e f (book f x y)

def wheel (e : Event) (x y : Wave) : Surface :=
  fans .read e x y + fans .write e x y + fans .couple e x y

variable (w : Wire) (e : Event)

theorem mute_fans (x y) (h : e.tile.factor tT = 0) : fans w e x y = 0 := by
  refine Finset.sum_eq_zero fun _ _ => ?_
  funext z c; exact nop_link (mute h z) ..

theorem mute_wheel (x y) (h : e.tile.factor tT = 0) : wheel e x y = 0 := by
  simp only [wheel,mute_fans _ _ _ _ h,add_zero]

theorem fans_add (x x' y) : fans w e (x+x') y = fans w e x y + fans w e x' y := by
  simp only [fans,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  funext z c; exact book_add ..

theorem fans_smul (r : ℂ) (x y) : fans w e (r • x) y = r • fans w e x y := by
  simp only [fans,Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  funext z c; exact book_smul ..

theorem wheel_add (x x' y) : wheel e (x+x') y = wheel e x y + wheel e x' y := by
  simp only [wheel,fans_add]
  rw [add_add_add_comm (fans .read e x y) (fans .read e x' y)]
  exact add_add_add_comm ..

theorem wheel_smul (r : ℂ) (x y) : wheel e (r • x) y = r • wheel e x y := by
  simp only [wheel,fans_smul,smul_add]

end

variable [Yard]

structure Lighting : Prop where
  lamps (u : Event) (hu : u ∈ events) : Lamp u
  volume (u : Event) (hu : u ∈ spine) : Volume u

namespace Lighting
variable (h : Lighting)
include h

theorem lit (u : Event) (hu : u ∈ spine) : Lamp u :=
  h.lamps u ((mem_spine u).mp hu).1

theorem fans_swap [Horizon] (w e x y) : fans w e x y = fans w e y x := by
  refine Finset.sum_congr rfl fun f hf => ?_
  funext z c; exact (h.volume _ ((spoke ..).mp hf).1).book_symm ..

theorem wheel_swap [Horizon] (e x y) : wheel e x y = wheel e y x := by
  simp only [wheel,h.fans_swap _ _ x y]

variable [CutAPI] [TimeAPI] [BaseAPI]
variable {e : Event} (he : e ∈ spine)
include he

theorem wheel_real [MirrorOK] [Horizon] (hK : cbarMat opK = opK)
    {x} (hx : Fits 1 x) (hb : cbar x = x) (y a) :
    conj (wheel e x x y a) = wheel e x x y a := by
  have r w : conj (fans w e x x y a) = fans w e x x y a := by
    simp only [fans,Finset.sum_apply,map_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    obtain ⟨hf,hj⟩ := (spoke ..).mp hf
    exact (h.volume f hf).book_real hx hb (real_channel (h.lit e he).k (h.lit e he).rays
      (h.lit f hf).k (h.lit f hf).rays hK hj y a)
  simp only [wheel,Pi.add_apply,map_add,r]

theorem wheel_wet [Ray.FlowTheory] {E : Type} [TopologicalSpace E]
    {t : E → ℝ} (ht : Continuous t)
    {x : E → Wave} (hx : WContinuousOn (temp 1) x univ) :
    Continuous (fun p => letI : Horizon := ⟨t p⟩; wheel e (x p) (x p)) := by
  have g w : Continuous (fun p => letI : Horizon := ⟨t p⟩; fans w e (x p) (x p)) := by
    refine continuous_finsetSum _ fun f hf => continuous_pi fun y => continuous_pi fun a => ?_
    obtain ⟨hf,hj⟩ := (spoke ..).mp hf
    exact (h.volume f hf).book_wet hx hx
      (wet_channel (h.lit e he) ht (h.lit f hf) hj y a)
  exact ((g _).add (g _)).add (g _)

end Lighting

end

/-! ## Plates and reading identities -/

section
variable [UIdx] [Horizon]

def rayPlate : RunField →ₗ[ℂ] Plates where
  toFun x e := seedA e x
  map_add' x y := funext fun e => (linA e).map_add x y
  map_smul' c x := funext fun e => (linA e).map_smul c x

def forcePlate : RawField →ₗ[ℂ] Plates :=
  -LinearMap.pi (fun e => (linF e).mk' _)

omit [RawKit] [Mosaic] [RakeData] in
theorem forcePlate_eq (F e) : forcePlate F e = -seedF e F := rfl

def linkPlate (y : Wave) : Wave →ₗ[ℂ] Plates where
  toFun x e := wheel e x y
  map_add' _ _ := funext fun _ => wheel_add ..
  map_smul' _ _ := funext fun _ => wheel_smul ..

omit [RakeData] in
theorem silent_ray (x) : Silent tT (rayPlate x) :=
  fun _ _ h => funext fun _ => funext fun _ => nopA (mute h _) ..

omit [RawKit] [RakeData] in
theorem silent_force (F) : Silent tT (forcePlate F) := by
  intro e _ h
  funext y a
  simp only [forcePlate_eq,Pi.neg_apply,nopF (mute h y),neg_zero,Pi.zero_apply]

theorem silent_link (x y) : Silent tT (linkPlate y x) :=
  fun _ _ h => mute_wheel _ _ _ h

omit [RawKit] [TieSym] [Kit] in
theorem reading_silent {K : Plates} (hs : Silent tT K) (x y) :
    reading tT K x y = ∑ e ∈ spine, ∑ z ∈ pairs e,
      (leaf e z.1 z.2 x y).integral (K e) := by
  unfold reading
  refine (Finset.sum_subset (Finset.filter_subset ..) ?_).trans ?_
  · intro e he hn
    rw [hs e he (by_contra fun h => hn (Finset.mem_filter.mpr ⟨he,h⟩))]
    exact Net.integral_zero _
  · exact Finset.sum_congr rfl fun _ _ => book_integral ..

theorem reading_ray (x y z) :
    reading tT (rayPlate x) y z = principalA x y z := by
  rw [reading_silent (silent_ray x),principalA]
  rfl

omit [Mosaic] in
theorem link_book (w e f x y) :
    link w e f (book f (wavePart x) (wavePart y)) =
      ∑ z ∈ pairs f, link w e f (leaf f z.1 z.2 x y) := by
  funext p c
  simp only [Finset.sum_apply]
  exact book_integral ..

omit [RawKit] [TieSym] [Kit] [Stage] [RakeData] [Horizon] in
theorem gather_swap (m' g) : gather₂ m' g =
    gather₂ (fun e f => m' f e) (fun e p q f r s => g f r s e p q) := by
  have a (f) : gather f = ∑ i ∈ spine.sigma pairs, f i.1 i.2.1 i.2.2 :=
    Finset.sum_sigma' spine pairs (fun e z => f e z.1 z.2)
  simp only [gather₂,a]
  exact Finset.sum_comm

namespace Lighting
variable [CutAPI] [Yard] (h : Lighting)
include h

theorem reading_force (F x y) :
    reading tT (forcePlate F) x y = -principalF F x y := by
  rw [reading_silent (silent_force F),principalF,gather]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun z _ => ?_
  rw [traceF, ← principleF (h.lit e he).k (h.lit e he).rays]
  exact Net.integral_neg ..

theorem reading_fans (w x y z t) :
    reading tT (fun e => fans w e (wavePart x) (wavePart y)) z t =
      gather₂ (joins w) (fun e p q f r s =>
        chargeWire w e (leaf e p q z t) f (leaf f r s x y)) := by
  classical
  rw [reading_silent (fun e _ he => mute_fans _ _ _ _ he)]
  simp only [gather₂,gather,fans,link_book,net_sum]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun _ _ => ?_
  rw [spokes,Finset.sum_filter]
  refine Finset.sum_congr rfl fun f hf => ?_
  split_ifs
  · exact Finset.sum_congr rfl fun _ _ =>
      link_principle (h.lit e he).k (h.lit e he).rays (h.lit f hf).k (h.lit f hf).rays ..
  · simp only [Finset.sum_const_zero]

theorem reading_link (x y z t) :
    reading tT (linkPlate (wavePart y) (wavePart x)) z t =
      principalB x y z t + principalB z t x y + principalC x y z t := by
  let r w := reading tT (fun e => fans w e (wavePart x) (wavePart y)) z t
  have h₁ : r .read = principalB z t x y := by
    rw [principalB]
    exact h.reading_fans .read x y z t
  have h₂ : r .write = principalB x y z t := by
    rw [principalB,gather_swap]
    exact h.reading_fans .write x y z t
  have h₃ : r .couple = principalC x y z t := by
    rw [principalC,gather_swap]
    exact h.reading_fans .couple x y z t
  rw [←h₁,←h₂,←h₃,add_comm (r .write)]
  change reading tT (fun e => wheel e _ _) _ _ = _
  simp only [r,reading,wheel,net_add,Finset.sum_add_distrib]

end Lighting
end

/-! ## Preparation -/

variable [Yard]

class Illuminated : Prop where
  lighting : Ev Lighting

theorem illuminated [Pace] [Pages] [SiteAPI] [OpticsAPI] : Illuminated where
  lighting := by
    have a : Ev (∀ u ∈ events, Lamp u) := by
      refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
      obtain ⟨_,_,hs⟩ := exists_site hu
      filter_upwards [OpticsAPI.actual,hu,hs] with _ ho hu hs
      exact ⟨hs.one, hs.factor_cont, ho _ hu⟩
    filter_upwards [a, volumes] with _ h v using ⟨h,v⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.illuminated

end Links

section Credits

/-!
# Costs at the open end

Single event and pair costs for potential ingredients. This
also gives the exclusions when using pane-local inputs in
the principal terms.

For the two-ended kernel, the point and Lipschitz bounds give
the surface regularity cost at the open end: for this we only
need to integrate absolutely over rays at the packed end. The
budget cost, on the other hand, uses the estimate on two rays.
We can then sum over the packed end. Agreement estimates work
here because wires connect events within a single galaxy.
-/

variable [Request] [Design] [Scene]
variable {e f : Hy Event} {w : Wire} {a : Hy ℝ}

local notation "R" => e.tile.R
local notation "G" => e.tile.G

theorem wire_galaxy [PaneAPI] (h : Ev (joins w e f)) : Galaxy (lord e) (lord f) := by
  rcases ev_or.mp (h.mono fun h => joins_neighbors h) with g | g
  · exact neighbors_galaxy g
  · exact (neighbors_galaxy g).symm

section UnitPrices
variable [Yard]

theorem weather [Climate] : Ev (Ray.Good Yard.dome) :=
  Climate.air.mono fun h => h.good

section
variable [Climate] [Ray.FlowTheory] {K : Hy Surface}

theorem from_query (hr : Ev (0 < R)) (hp : Ev (Pin e K)) {b : Hy ℝ}
    (hq : Ev (QueryLip e K b)) (hb : b * R ≲[faint] a) : Glow e K a := by
  have hf : Fine e K (a / softTax) := .of_query hp hq (by price [hr,hb,Coin.tax.pos])
  refine ⟨hf.trans ?_, (hf.gauss weather hr).trans ?_⟩
  · unfold softTax; price []
  · price [Coin.tax.pos]

theorem from_coarse (hr : Coin R) (hp : Ev (Pin e K))
    (h : ∃ b : Hy ℝ, (b ≲[coarse] 1) ∧ Ev (QueryLip e K b)) : Printed e K := by
  obtain ⟨_,hb,hq⟩ := h
  obtain ⟨c,hc,hc'⟩ := Coin.envelope (hb.mul_right hr.poly.1)
  exact ⟨_,hc,from_query hr.pos hp hq hc'⟩

theorem from_tiny (hr : Coin R) (hp : Ev (Pin e K))
    (h : ∃ b : Hy ℝ, (b ≺[coarse] 1) ∧ Ev (QueryLip e K b)) : Dark e K := by
  obtain ⟨_,hb,hq⟩ := h
  intro c hc
  exact from_query hr.pos hp hq (hc.of_tiny (by price [hr.poly,hb]))

end

variable [Kit] [Stage] [Mosaic] [RawKit] [TieSym]

/-- Costs at the open end of a single or double kernel.
The first two price the surface in terms of size of the input.
A wire charges the credit of its far input.
We include the reverse-direction section bound here too. -/
structure Rates [Span] (e' : Hy Event) : Prop where
  player {i : HPane} {x : Hy RunField} (hx : Player i x) : Glow e' (seedA e' x) 1
  probe {x : Hy RunField} (hx : Motif 8 x) : Printed e' (seedA e' x)
  agree {x : Hy RunField} (hx : Motif 8 x) (ha : Agree x 0 (lord e')) :
    Dark e' (seedA e' x)
  good {F : Hy RawField} (hF : GoodForce F) : Glow e' (seedF e' F) m
  force {F : Hy RawField} (hF : Motif 8 F) : Printed e' (seedF e' F)
  transmit {w : Wire} {f : Hy Event} (hf : Station f) (hj : Ev (joins w e' f))
      {n : Hy Net} {c : Hy ℝ} (hn : Paid f n c) :
    Glow e' (link w e' f n) c
  reverse {w : Wire} {f : Hy Event} (hf : Station f) (hj : Ev (joins w e' f))
      (y : Hy ESU) (u : Hy S2) :
    Fine f (channel w e' f y u) (1 / e'.tile.R)

class RatesAPI [Pace] : Prop where
  rates [Span] [GoodSpan] {e : Hy Event} (he : Station e) : Rates e

namespace Station
export RatesAPI (rates)
end Station

variable [Pace] [RakeData]

section
variable [Span] [SiteAPI]

omit [Yard] [Kit] [Stage] [RawKit] [TieSym] [RakeData] in
private theorem Station.pin {K : Hy Surface} (he : Station e)
    (h : Ev (∀ y, e.weight y = 0 → ∀ u, K y u = 0)) : Ev (Pin e K) := by
  obtain ⟨_,_,g⟩ := he.site
  filter_upwards [g,h] with _ g h
  exact fun y a hn => g.support (fun hw => hn (h y hw a))

variable [GoodSpan] (he : Station e) (hf : Station f) (hj : Ev (joins w e f))
include he hf hj

section
variable [KernelAPI]
omit [RakeData]

omit [Yard] [SiteAPI] in
private theorem wire_lip :
    Ev (QueryPair e f (channel w e f) (softTax / (R * f.tile.R))) := by
  cases w
  · exact KernelAPI.linkB he.cheap hf.cheap hj
  · filter_upwards [KernelAPI.linkB hf.cheap he.cheap hj] with _ h
    rw [mul_comm R]
    exact ⟨h.right,h.left⟩
  · filter_upwards [KernelAPI.linkC hf.cheap he.cheap hj] with _ h
    rw [mul_comm R]
    exact ⟨h.right,h.left⟩

omit [Yard] in
private theorem reverse_fine (y : Hy ESU) (u : Hy S2) :
    Fine f (channel w e f y u) (1/R) := by
  refine .of_query (hf.pin (.of_forall fun z hz c => (nop_channel hz ..).2))
    ((wire_lip he hf hj).mono fun h => h.right ..) ?_
  price []

variable [Climate] [Ray.FlowTheory]

private theorem link_fine {n' : Hy Net} (hn : Paid f n' a) :
    Fine e (link w e f n') a where
  pin := he.pin (.of_forall fun _ hz _ => nop_link hz ..)
  size y u :=
    (((reverse_fine he hf hj y u).gauss weather hf.radiusCoin.pos).testPaid hn).trans
      (by price [])
  diff y u z c := by
    have hc y' u' := ((reverse_fine he hf hj y' u').zone hf.radiusCoin.pos).mono
      fun h => h.continuous
    have hg : Gauss f (channel w e f y u - channel w e f z c) (softTax / R * queryDist e y u z c) := by
      refine gauss_abs weather hf.radiusCoin.pos
        (((hc y u).and (hc z c)).mono fun h => h.1.sub h.2) fun v b' => ?_
      refine (Budget.Bound.of_le (.of_forall (norm_nonneg _))
        ((wire_lip he hf hj).mono fun h => (h.left v b').diff ..)).trans ?_
      price []
    simp only [link,← Net.integral_sub]
    exact (hg.testPaid hn).trans (by price [])

end

private theorem link_test [PaneAPI] [Illuminated] [RayAPI] [CutAPI]
    {n' : Hy Net} (hn : Paid f n' a) :
    Gauss e (link w e f n') a where
  test {n} hg := by
    have pay : Paid e n (n.credit e) := ⟨hg,.rfl⟩
    have h := he.ready (.refl _)
    have k := hf.ready (wire_galaxy hj).halo
    have bound : ‖chargeWire w e n f n'‖ ≲[faint] a * n.credit e := by
      cases w
      · exact (RayAPI.pairB h k hj pay hn).cost.trans (by price [])
      · exact (RayAPI.pairB k h hj hn pay).cost
      · exact (RayAPI.pairC k h hj hn pay).cost
    refine (Budget.Bound.of_ev_eq ?_).trans bound
    filter_upwards [Illuminated.lighting,he.mem,hf.mem] with _ hl he hf
    rw [link_principle (hl.lit _ he).k (hl.lit _ he).rays (hl.lit _ hf).k (hl.lit _ hf).rays]

end

theorem ratesAPI [PaneAPI] [Illuminated] [RayAPI] [CutAPI] [SiteAPI]
    [KernelAPI] [Climate] [Ray.FlowTheory] : RatesAPI where
  rates {_ _ u} he :=
    have pre := KernelAPI.probe he.cheap
    have pin (x : Hy RunField) := he.pin (K := seedA u x) (.of_forall fun _ hw _ => nopA hw ..)
    have fin (F : Hy RawField) := he.pin (K := seedF u F) (.of_forall fun _ hw _ => nopF hw ..)
    have ready := he.ready (.refl _)
    {
      transmit := fun hf hj _ _ hn => ⟨link_fine he hf hj hn, link_test he hf hj hn⟩
      reverse := fun hf hj => reverse_fine he hf hj
      probe := fun hx => from_coarse he.radiusCoin (pin _) (pre.coarse_lip hx)
      force := fun hF => from_coarse he.radiusCoin (fin _) (KernelAPI.coarse_force he.cheap hF)
      agree := fun hx ha => from_tiny he.radiusCoin (pin _)
        (pre.agree (by price [lord_cost u]) hx ha)
      player := fun hx => {
        toFine := .of_query (pin _) (pre.player hx) (by price [])
        test hg := (RayAPI.solo ready ⟨hg,.rfl⟩ hx).trans (by price [])
      }
      good := fun hF => {
        toFine := .of_query (fin _) (KernelAPI.force he.cheap hF) .rfl
        test hg := by
          refine (Budget.Bound.of_ev_eq ?_).trans
            ((RayAPI.force ready ⟨hg,.rfl⟩ hF).cost.trans (by price []))
          filter_upwards [Illuminated.lighting,he.mem] with _ hl he
          rw [principleF (hl.lit _ he).k (hl.lit _ he).rays]
      }
    }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.ratesAPI

end UnitPrices

theorem Coin.base : Coin m where
  pos := by price []
  poly := by price []

variable {i : HPane} {x y : Hy RunField}

/-! ## Excluding exchanges away from the pane -/

section
variable [Mosaic]
variable {p q : Hy ℝ}

theorem scheduled_of_saved (he : Saved e p q) : Scheduled e :=
  ⟨(he.event.and he.keep).mono fun h => (mem_spine _).mpr ⟨h.1,h.2.1⟩⟩

theorem ticket_of_saved (he : Saved e p q) : Ticket e (p,q) :=
  he.keep.mono fun h => h.2

variable [Kit] [Stage] [Pace] [SiteAPI] [Yard] [RakeData]
variable [Pages] [Dues] [Ray.FlowTheory]

theorem leaf_paid (he : Saved e p q) (hx : Player i x) (hy : Player i y) :
    Paid e (leaf e p q x y) G := by
  have se := scheduled_of_saved he
  have hz := ticket_of_saved he
  obtain ⟨hg,hc⟩ := (se.shape hz).pay (Dues.paper_in hx.toAcceptable) (Dues.paper_in hy.toAcceptable)
  exact ⟨hg, hc.trans (by price [playing_cost hx, playing_cost hy, se.size hz])⟩

variable [SplitDeepAPI] [GalaxyAPI] [BrightSky]

private theorem exclusion [Span]
    (he : Saved e p q) (hx : Player i x) (hy : Player i y) (K : Hy Surface)
    {c : Hy ℂ} (hid : Ev ((leaf e p q x y).integral K = c))
    (hs : Ev (e.tile.factor tT = 0 → K = 0))
    (h : Ev (K ≠ 0) → Station e → Printed e K ∧ ¬Halo i (lord e)) :
    ‖c‖ ≺[coarse] 1 := by
  have se := scheduled_of_saved he
  rcases ev_or.mp (.of_forall (eq_or_ne K 0)) with hz | hn
  · have hz' : Ev (‖c‖ = 0) := (hid.and hz).mono fun ⟨hc,hz⟩ => by
      rw [←hc,hz,norm_eq_zero]; exact Net.integral_zero _
    price [hz']
  obtain ⟨⟨_,ha,hk⟩,hi⟩ := h hn
    ⟨se, (hs.and hn).mono fun ⟨hs,hn⟩ hw => hn (hs hw)⟩
  have ht : (leaf e p q x y).credit e ≺[coarse] 1 :=
    (se.shape (ticket_of_saved he)).tiny (Dues.paper_in hx.toAcceptable) (Dues.paper_in hy.toAcceptable)
      (.inl (.inl (agree_wave hx.motif.ball (hx.around.away hi))))
  have g := hk.test (leaf_paid he hx hy).good
  price [hid.mono (congrArg norm),ht,ha.poly,g.mono (Budget.subpow_le_poly ..)]

variable [RawKit] [TieSym] [Illuminated] [CutAPI] [PaneAPI] [RatesAPI]

private theorem wire_exclusion [Span] [GoodSpan] {r s : Hy ℝ}
    (he : Saved e p q) (hf : Saved f r s) (hj : Ev (joins w e f))
    (h : Playing i e → Playing i f → False) {z t : Hy RunField}
    (hx : Player i x) (hy : Player i y) (hz : Player i z) (ht : Player i t) :
    ‖chargeWire w e (leaf e p q x y) f (leaf f r s z t)‖ ≺[coarse] 1 := by
  refine exclusion he hx hy (link w e f (leaf f r s z t)) ?_ ?_ ?_
  · filter_upwards [Illuminated.lighting,he.event,hf.event] with _ g he hf
    exact link_principle (g.lamps _ he).k (g.lamps _ he).rays
      (g.lamps _ hf).k (g.lamps _ hf).rays ..
  · exact .of_forall fun h => funext fun _ => funext fun _ => nop_link (mute h _) ..
  · intro hn se
    have sf : Station f :=
      ⟨scheduled_of_saved hf, hn.mono fun h hw => h (mute_link hw ..)⟩
    refine ⟨⟨_,sf.gearCoin,se.rates.transmit sf hj (leaf_paid hf hz ht)⟩, fun hi => ?_⟩
    exact h (se.play hi) (sf.play (hi.trans (wire_galaxy hj).halo))

theorem exclusionAPI : ExclusionAPI where
  a {_ _ i e _ _} he h x _ _ hx hy hz :=
    exclusion he hy.toPlayer hz.toPlayer (seedA e x) (.of_forall rfl)
      (.of_forall fun hw => funext fun _ => funext fun _ => nopA (mute hw _) ..)
      (fun _ se => ⟨⟨_,Coin.one,se.rates.player hx.toPlayer⟩, fun hi => h (se.play hi)⟩)
  b he hf hj h _ _ _ _ hx hy hz ht :=
    wire_exclusion (w := .read) he hf hj (fun a b => h ⟨a,b⟩)
      hx.toPlayer hy.toPlayer hz.toPlayer ht.toPlayer
  c he hf hj h _ _ _ _ hx hy hz ht :=
    wire_exclusion (w := .couple) hf he hj (fun a b => h ⟨b,a⟩)
      hz.toPlayer ht.toPlayer hx.toPlayer hy.toPlayer
  force {_ _ i e _ _} he h F hF _ _ hx hy := by
    refine exclusion he hx.toPlayer hy.toPlayer (seedF e F) ?_
      (.of_forall fun hw => funext fun _ => funext fun _ => nopF (mute hw _) ..)
      (fun _ se => ⟨⟨_,Coin.base,se.rates.good hF⟩, fun hi => h (se.play hi)⟩)
    filter_upwards [Illuminated.lighting,he.event] with _ g he
    exact principleF (g.lamps _ he).k (g.lamps _ he).rays ..

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.exclusionAPI

/-! ## Deposits -/

abbrev deposit [Stage] [RakeData] [UIdx] (u : Event) (x y : RunField) : Net :=
  book u (wavePart x) (wavePart y)

variable [Kit]

def purse [UIdx] (z : RunField) := X opPath (wavePart z)

variable {l j : Hy ℝ}

theorem native_unit (hx : Player i x) : Native i x 1 where
  pos := .of_forall zero_lt_one
  poly := ⟨.rfl,.rfl⟩
  player := by simpa only [inv_one,one_smul] using hx

theorem native_restore (hx : Native i x l) : Ev (l • l⁻¹ • x = x) :=
  hx.pos.mono fun hl => smul_inv_smul₀ hl.ne' _

theorem native_coin (hx : Native i x l) : Coin l := ⟨hx.pos,hx.poly⟩

theorem native_cost (hx : Native i x l) : purse x ≲[faint] l := by
  refine (Budget.Bound.of_ev_eq ((native_restore hx).mono fun h => congrArg purse h.symm)).trans ?_
  have g [UIdx] (c : ℝ) (z) : purse (c • z) = |c| * purse z := by
    simp only [purse,MatOp.ap_smul,X,← Complex.coe_smul,Xr_smul,
      Complex.norm_real,Real.norm_eq_abs]
  refine (Budget.Bound.of_ev_eq (.of_forall (g l _))).trans ?_
  exact Budget.Bound.mul_right (.abs .rfl) (playing_cost hx.player)

variable [Pace]

theorem native_accept [CastAPI] (hx : Native i x l) : Acceptable x :=
  (hx.player.toAcceptable.rsmul hx.poly.1).congr (native_restore hx)

variable [Yard] [Stage] [RakeData] [Mosaic]

/-- Deposits at each station have polynomial credit, paid at the
event rate times input costs; local for galaxy agreement and
insensitive to frequencies far below the event rate. -/
class Books : Prop where
  purse_coarse {x : Hy RunField} (hx : Acceptable x) : purse x ≲[coarse] 1
  paid {e : Hy Event} (he : Scheduled e) {x y : Hy RunField}
      (hx : Acceptable x) (hy : Acceptable y) :
    Paid e (deposit e x y) (e.tile.G * purse x * purse y)
  agree {e : Hy Event} (he : Scheduled e) {x y : Hy RunField}
      (hx : Acceptable x) (hy : Acceptable y)
      (h : Agree x 0 (lord e) ∨ Agree y 0 (lord e)) :
    (deposit e x y).credit e ≺[coarse] 1
  confined [Span] [GoodSpan] {e : Hy Event} (he : Station e) {i : HPane} (hi : Halo i (lord e))
      {x y : Hy RunField} (hx : Acceptable x) (hy : Acceptable y)
      (h : Confined lam (P (mark i) * N ^ (-0.1 : ℝ)) (wavePart x)) :
    (deposit e x y).credit e ≺[coarse] 1

theorem books [Pages] [Dues] [Ray.FlowTheory] [DyadAPI] [SiteAPI]
    [SplitDeepAPI] [GalaxyAPI] [BrightSky] [PaneAPI] : Books where
  purse_coarse hx := Dues.crude (Dues.paper_in hx)
  paid he _ _ hx hy := by
    simp only [mul_assoc]; exact he.book_pay (Dues.paper_in hx) (Dues.paper_in hy)
  agree he _ _ hx hy h :=
    he.book_tiny (Dues.paper_in hx) (Dues.paper_in hy) fun _ _ =>
      h.imp (fun a => .inl (agree_wave hx.motif.ball a))
        (fun a => .inl (agree_wave hy.motif.ball a))
  confined he _ hi _ _ hx hy h := by
    refine he.book_tiny (Dues.paper_in hx) (Dues.paper_in hy)
      fun z hz => .inl (.inr ⟨_,?_,h⟩)
    price [hz.ends,he.same hi,he.gearCoin.pos]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.books

variable [SiteAPI]

theorem Scheduled.poly_book [Books] (he : Scheduled e) (hx : Acceptable x) (hy : Acceptable y) :
    (deposit e x y).credit e ≲[coarse] 1 := by
  price [(Books.paid he hx hy).credit.mono (Budget.subpow_le_poly ..), he.gearCoin.poly,
    Books.purse_coarse hx, Books.purse_coarse hy]

/-! ## Cost of a plate -/

variable [RawKit] [TieSym]

abbrev duoPlate [UIdx] [Horizon] (x y : RunField) := linkPlate (wavePart y) (wavePart x)

variable [Span]

omit [Yard] [Pace] [SiteAPI] in
private theorem on_spoke (hf : Ev (f ∈ spokes w e)) :
    (Station f ∧ Ev (joins w e f)) ∨ Ev (link w e f (deposit f x y) = 0) := by
  rcases ev_or.mp (.of_forall (ne_or_eq (f.tile.factor tT) 0)) with hn | hz
  · exact .inl ⟨⟨⟨hf.mono fun h => ((spoke ..).mp h).1⟩, hn⟩,
      hf.mono fun h => ((spoke ..).mp h).2⟩
  · exact .inr (hz.mono fun h => mute_link h ..)

theorem wheel_gauss
    (h : ∀ (w : Wire) (f : Hy Event), Station f → Ev (joins w e f) →
      Gauss e (link w e f (deposit f x y)) a) :
    Gauss e (duoPlate x y e) a := by
  have g w : Gauss e (fans w e (wavePart x) (wavePart y)) a := by
    refine Gauss.sum (few_spine.subset (.of_forall fun h => ((spoke ..).mp h).1)) fun f hf => ?_
    rcases on_spoke (x := x) (y := y) hf with ⟨hf,hj⟩ | hz
    · exact h w f hf hj
    · exact Glow.zero.toGauss.congr (hz.mono Eq.symm)
  exact ((g _).add (g _)).add (g _)

variable [GoodSpan] [PaneAPI] [Books] [RatesAPI]

namespace Station
variable (he : Station e)
include he

private theorem duo_glow (hx : Acceptable x) (hy : Acceptable y)
    (h : ∀ f : Hy Event, Station f → Galaxy (lord e) (lord f) →
      (deposit f x y).credit f ≲[faint] a) :
    Glow e (duoPlate x y e) a := by
  have g w : Glow e (fans w e (wavePart x) (wavePart y)) a := by
    refine Glow.sum (few_spine.subset (.of_forall fun h => ((spoke ..).mp h).1))
      fun f hf => ?_
    rcases on_spoke (x := x) (y := y) hf with ⟨hf,hj⟩ | hz
    · exact he.rates.transmit hf hj ⟨(Books.paid hf.toScheduled hx hy).good,
        h f hf (wire_galaxy hj)⟩
    · exact Glow.zero.congr (hz.mono Eq.symm)
  exact ((g _).add (g _)).add (g _)

theorem duo_near (hi : Halo i (lord e)) (hx : Acceptable x) (hy : Acceptable y) :
    Glow e (duoPlate x y e) (P (mark i) * purse x * purse y) :=
  he.duo_glow hx hy fun _ hf hg =>
    (Books.paid hf.toScheduled hx hy).credit.trans (by price [hf.same (hi.trans hg.halo)])

theorem duo_agree (hx : Acceptable x) (hy : Acceptable y)
    (h : Agree x 0 (lord e) ∨ Agree y 0 (lord e)) :
    Dark e (duoPlate x y e) :=
  fun _ hc => he.duo_glow hx hy fun _ hf hg => hc.of_tiny (Books.agree hf.toScheduled hx hy
    (h.imp (·.center hg) (·.center hg)))

theorem duo_confined (hi : Halo i (lord e)) (hx : Acceptable x) (hy : Acceptable y)
    (h : Confined lam (P (mark i) * N ^ (-0.1 : ℝ)) (wavePart x)) :
    Dark e (duoPlate x y e) :=
  fun _ hc => he.duo_glow hx hy fun _ hf hg => hc.of_tiny
    (Books.confined hf (hi.trans hg.halo) hx hy h)

theorem duo_native [CastAPI] (hi : Halo i (lord e)) (hx : Native i x l) (hy : Native i y j) :
    Glow e (duoPlate x y e) (P (mark i) * l * j) :=
  (he.duo_near hi (native_accept hx) (native_accept hy)).trans
    (.mul (.mul .rfl (native_cost hx)) (native_cost hy))

theorem duo_coarse [Timing] (hx : Acceptable x) (hy : Acceptable y) :
    Printed e (duoPlate x y e) := by
  obtain ⟨_,hc,h⟩ := Coin.envelope
    (((Coin.pace (mark (lord e))).poly.1.mul_right (Books.purse_coarse hx)).mul_right
      (Books.purse_coarse hy))
  exact ⟨_,hc,(he.duo_near (.refl _) hx hy).trans h⟩

omit [RakeData] [SiteAPI] [PaneAPI] [Books] in
theorem ray_native (hx : Native i x l) : Glow e (rayPlate x e) l := by
  have h : Glow e (rayPlate (l⁻¹ • x) e) 1 := he.rates.player hx.player
  refine ((h.smul l).trans (by price [])).congr ((native_restore hx).mono fun h => ?_)
  exact (congrFun ((rayPlate.map_smul_of_tower l _).symm.trans (congrArg rayPlate h)) e)

end Station

theorem grade_duo [Timing] [CastAPI] (hx : Native i x l) (hy : Native i y j) :
    Grade i (duoPlate x y) (P (mark i) * l * j) where
  coin := ((Coin.pace _).mul (native_coin hx)).mul (native_coin hy)
  coarse _ he := he.duo_coarse (native_accept hx) (native_accept hy)
  near _ he hi := he.duo_native hi hx hy

omit [RakeData] [SiteAPI] [PaneAPI] [Books]

theorem grade_ray (hx : Native i x l) : Grade i (rayPlate x) l where
  coin := native_coin hx
  coarse _ he := ⟨_,native_coin hx,he.ray_native hx⟩
  near _ he _ := he.ray_native hx

theorem Station.good {F : Hy RawField} (he : Station e) (hF : GoodForce F) :
    Glow e (forcePlate F e) m :=
  (he.rates.good hF).neg

theorem Station.crude {F : Hy RawField} (he : Station e) (hF : Motif 8 F) :
    Printed e (forcePlate F e) :=
  let ⟨_,hc,g⟩ := he.rates.force hF
  ⟨_,hc,g.neg⟩

theorem grade_force (i : HPane) {F : Hy RawField} (hF : GoodForce F) : Grade i (forcePlate F) m where
  coin := Coin.base
  coarse _ he := ⟨_, Coin.base,he.good hF⟩
  near _ he _ := he.good hF

end Credits

section Join

/-!
# The scalar potentials

The construction and initial certifications.

* `recipe` makes the potentials for use in estimates of the
  critical action and its gradient. Each contribution is made
  from surfaces on event phase space.
* The algebraic and continuity properties.
* Reading them back: agreement with the original principal sums
  when opening a hard pair.
* Bounds, agreement and the blind test estimate for the soft term.
* Initial budget bounds from pane-localized information.
-/

section
variable [Request] [Design] [Scene] [Kit] [Stage] [RakeData] [TieSym] [RawKit] [Mosaic]

@[instance_reducible] def recipe : Potentials where
  linearVeil x := imprinting tT (rayPlate x)
  pairVeil x y := imprinting tT (linkPlate y x)
  forceVeil F := imprinting tT (forcePlate F)
  softForm t x y := ∑ e ∈ stops tT, (book e x y).integral (rayPlate (testMirror t) e)

attribute [local instance] recipe
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.recipe

/-! ## Algebra -/

section
variable [UIdx] [Horizon]

theorem soft_eq (x y z) :
    softTerm x y z = reading tT (rayPlate (testMirror z)) x y := rfl

def amplitude (F : RawField) (x : RunField) :=
  rayPlate x + duoPlate x x + forcePlate F

variable [Press]

def roller : Plates →ₗ[ℂ] COp WaveIx WaveIx where
  toFun L := (imprinting tT L).op
  map_add' _ _ := imprinting_add ..
  map_smul' _ _ := imprinting_smul ..

omit [Press] in
theorem potential_form (F x) :
    potential F x =
      imprinting tT (rayPlate x) ++ imprinting tT (duoPlate x x) ++
      imprinting tT (forcePlate F) := rfl

theorem potential_op (F x) : (potential F x).op = roller (amplitude F x) := by
  rw [potential_form,Veil.op_append,Veil.op_append,amplitude,map_add,map_add]
  rfl

theorem potential_read (F x y t) : potentialTerm F x y t = dip tT (amplitude F x) y t := by
  rw [potentialTerm,potential_op]; rfl

end

def looking : RunField →ₗ[ℂ] RunField :=
  (2 : ℂ)⁻¹ • (LinearMap.id + (reflectRun .wall).run)

section
variable [UIdx] [Horizon]

theorem soft_left (y t) : IsLinearMap ℂ (fun x => softTerm x y t) where
  map_add x z := by
    simp only [soft_eq,reading,map_add,book_add,Finset.sum_add_distrib]
  map_smul c x := by
    simp only [soft_eq,reading,map_smul,book_smul,Finset.smul_sum]

theorem soft_test (x y) : IsLinearMap ℂ (softTerm x y) := by
  have h : IsLinearMap ℂ (fun K => reading tT K x y) :=
    ⟨fun z z' => by simp only [reading,Pi.add_apply,net_add,Finset.sum_add_distrib],
     fun c z => by
       simp only [reading,Pi.smul_apply,Finset.smul_sum]
       exact Finset.sum_congr rfl fun _ _ => Net.integral_smul ..⟩
  exact ((h.mk' _).comp (rayPlate.comp looking)).isLinear

namespace Lighting
variable [Yard] (h : Lighting)
include h

theorem link_swap (x y) : linkPlate x y = linkPlate y x :=
  funext fun _ => h.wheel_swap ..

theorem duo_swap (x y) : duoPlate x y = duoPlate y x := h.link_swap ..

theorem soft_swap (x y t) : softTerm x y t = softTerm y x t := by
  rw [soft_eq,soft_eq,reading,reading]
  exact Finset.sum_congr rfl fun e he =>
    (h.volume e ((mem_stops ..).mp he).1).book_symm ..

theorem laws [Press] : PotentialLaws where
  linear := (roller.comp rayPlate).isLinear
  pair_left y := (roller.comp (linkPlate y)).isLinear
  pair_right x := by
    change IsLinearMap ℂ (fun y => roller (linkPlate y x))
    simp_rw [fun y => h.link_swap y x]
    exact (roller.comp (linkPlate x)).isLinear
  force := (roller.comp forcePlate).isLinear
  soft_left := soft_left
  soft_right x t := by
    simp_rw [h.soft_swap x]
    exact soft_left x t
  soft_test := soft_test
  soft_symm := h.soft_swap

end Lighting
end

variable [Yard] [Illuminated]

theorem potentialAlgebra [Press] : PotentialAlgebra where
  laws := Illuminated.lighting.mono fun h => h.laws

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.potentialAlgebra

end

/-! ## Continuous and real potentials -/

theorem see_wet {I E : Type} [TopologicalSpace E] {w : Wt I} {f : E → Arr I}
    (h : WContinuousOn w f univ) : Continuous f :=
  continuous_pi fun i => continuousOn_univ.mp (h.coord i)

theorem wave_temp [Period] : MMaps (temp 1) (temp 1) wavePart :=
  ⟨_,mbd_sumLeft (tempFreq 1)⟩

variable [Request] [Design] [Scene]

attribute [local instance] recipe

section
variable [Kit]

theorem inject_temp [RunAPI] [RoughAPI] :
    Ev (MMaps (temp 1) (temp 0.5) injectPair) := by
  have h := (rough_injectPair.shift.bound 0.5).maps
  rw [show (0.5 : ℝ) + 0.5 = 1 by norm_num] at h; exact h

theorem k_temp [KitCost] [RoughAPI] :
    Ev (MMaps (temp 0.5) (temp 0.5) opK) := by
  have h := (KitCost.k.shift.bound 0.5).maps
  rw [add_zero] at h; exact h

section
variable [KitCost] [RunAPI] [RoughAPI] [Stage] [RakeData] [TieSym] [RawKit] [Mosaic]
variable [Yard] [Illuminated] [BaseAPI] [TimeAPI] [CutAPI]

theorem potentialWet [Press] [PressAPI] [Ray.FlowTheory] : PotentialWet where
  cont := by
    filter_upwards [Illuminated.lighting, PressAPI.rules,inject_temp,k_temp]
      with _ h hr hi hk
    intro E _ t F x ht hF hx j k
    let a (p : E) := letI : Horizon := ⟨t p⟩; rayPlate (x p)
    let w (p : E) := letI : Horizon := ⟨t p⟩; duoPlate (x p) (x p)
    let f (p : E) := letI : Horizon := ⟨t p⟩; forcePlate (F p)
    have ha p : Silent (t p) (a p) := by let : Horizon := ⟨t p⟩; exact silent_ray _
    have hw p : Silent (t p) (w p) := by let : Horizon := ⟨t p⟩; exact silent_link _ _
    have hf p : Silent (t p) (f p) := by let : Horizon := ⟨t p⟩; exact silent_force _
    have gi := hx.map hi
    simp only [potentialAt,potential_form,Veil.space_append,Pi.add_apply,MatOp.add_get]
    refine Continuous.add (Continuous.add (imprinting_continuous hr ha ?_ j k)
      (imprinting_continuous hr hw ?_ j k)) (imprinting_continuous hr hf ?_ j k)
    · exact fun _ he => wetA (h.lit _ he) ht (see_wet gi) (see_wet (gi.map hk))
    · exact fun _ he => h.wheel_wet he ht (hx.map wave_temp)
    · exact fun _ he => (wetF (h.lit _ he) ht (see_wet hF)).neg

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.potentialWet

theorem scalar [KitBasic] [MirrorOK] [Span] {F : Hy RawField} (rF : Ev (cbar F = F))
    {x : Hy RunField} (hx : Conorm x) (rx : Ev (cbar x = x)) :
    Veil.Scalar (potential F x) := by
  simp only [potential_form]
  refine Veil.Every.append (Veil.Every.append (imprinting_scalar ?_) (imprinting_scalar ?_))
    (imprinting_scalar ?_)
  · intro e he
    filter_upwards [Illuminated.lighting,he.mem,KitBasic.k_bar,inject_temp,k_temp,rx,
      hx.fits 1,inject_bar hx] with _ h he hK hi hk rx hx hr
    rw [rx] at hr
    have d := cbarMat_ap_cbar (.of_mmaps hk (hi.ap hx))
    rw [hK,← hr] at d
    exact realA (h.lit _ he).k (h.lit _ he).rays hr.symm d.symm
  · intro e he
    filter_upwards [Illuminated.lighting,he.mem,KitBasic.k_bar,rx,hx.fits 1] with _ h he hK rx hx
    refine h.wheel_real he hK ((wave_temp.ap hx).wmono (temp.one_le zero_le_one)) ?_
    rw [wavePart,←sumLeft_cbar,rx]
  · intro e he
    filter_upwards [Illuminated.lighting,he.mem,rF] with _ h he rF
    intro y a
    simp only [forcePlate_eq,Pi.neg_apply,map_neg,realF (h.lit _ he).rays rF]

end

variable [Stage] [RakeData] [TieSym] [RawKit] [Mosaic]

theorem mirror [MirrorOK] [Press] [PressAPI] :
    Ev (∀ [Horizon] (F : RawField) (x : RunField),
      reflectWave .wall ⊚ (potential F x).op = (potential F x).op ⊚ reflectWave .wall) :=
  PressAPI.rules.mono fun g _ _ _ => by rw [potential_op]; exact imprinting_mirror _ _ g

/-! ## Reading opened pairs -/

variable [Pace] [Yard]

theorem openingAPI [Press] [Receipt] [RatesAPI] [Books] [Timing] [SiteAPI] [PaneAPI] [CastAPI]
    [Illuminated] [CutAPI] : OpeningAPI where
  soft h _ _ := by
    unfold Reflected at h
    filter_upwards [h] with _ hr
    rw [soft_eq,testMirror,hr,← two_smul ℂ,inv_smul_smul₀ (by norm_num),reading_ray]
  mirror x y z := by
    exact .of_forall (by
      intro; rw [soft_eq,soft_eq]; unfold testMirror
      rw [Cast.Wall.reflect_inv,add_comm (reflectRun _ x)])
  linear {_ _ i x y z} hx hy hz ry rz := by
    have h := (Receipt.readout (grade_ray (native_unit hx.toPlayer)) hy.toPlayer hz.toPlayer).2.2 ry rz
    simp only [reading_ray] at h
    exact h.trans (by unfold nullGain; price [])
  pair {_ _ i x y z t} hx hy hz ht rz rt := by
    have h := (Receipt.readout (grade_duo (native_unit hx.toPlayer) (native_unit hy.toPlayer))
      hz.toPlayer ht.toPlayer).2.2 rz rt
    refine (Budget.Bound.of_ev_eq ?_).trans (h.trans (by unfold nullGain; price []))
    filter_upwards [Illuminated.lighting] with _ g
    rw [←g.reading_link]
    rfl
  force {_ _ i F} hF x y hx hy rx ry := by
    have h := (Receipt.readout (grade_force i hF) hx.toPlayer hy.toPlayer).2.2 rx ry
    refine (Budget.Bound.of_ev_eq ?_).trans (h.trans (by unfold nullGain; price []))
    filter_upwards [Illuminated.lighting] with _ g
    rw [g.reading_force,mul_neg,sub_neg_eq_add]
    rfl
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.openingAPI
end

/-! ## Combining costs -/

theorem placed_append [Pace] [Span] {v w : Hy Veil}
    (hv : Veil.Basic v ∧ Veil.Placed v) (hw : Veil.Basic w ∧ Veil.Placed w) :
    Veil.Basic (v ++ w) ∧ Veil.Placed (v ++ w) := by
  refine ⟨⟨?_,hv.1.pieces.append hw.1.pieces⟩,Veil.Every.append hv.2 hw.2⟩
  simp only [List.length_append, Nat.cast_add]
  exact hv.1.length.add hw.1.length

variable {a b : Hy ℝ} {e : Hy Event} {K L : Hy Surface} {i : HPane}

theorem Coin.add (ha : Coin a) (hb : Coin b) : Coin (a + b) where
  pos := by price [ha.pos,hb.pos]
  poly := by price [ha.pos,hb.pos,ha.poly,hb.poly]

variable [Yard]

theorem Glow.plus (h : Glow e K a) (g : Glow e L b) (ha : Coin a) (hb : Coin b) :
    Glow e (K + L) (a + b) :=
  (h.trans (by price [ha.pos,hb.pos])).add (g.trans (by price [ha.pos,hb.pos]))

theorem Printed.add (h : Printed e K) (g : Printed e L) : Printed e (K + L) :=
  let ⟨_,ha,h⟩ := h
  let ⟨_,hb,g⟩ := g
  ⟨_, ha.add hb,h.plus g ha hb⟩

theorem Printed.neg (h : Printed e K) : Printed e (-K) :=
  let ⟨_,ha,h⟩ := h
  ⟨_, ha,h.neg⟩

theorem Printed.zone (h : Printed e K) (hr : Ev (0 < e.tile.R)) : Ev (Zone e K) :=
  let ⟨_,_,h⟩ := h
  h.toFine.zone hr

theorem Dark.congr (h : Dark e K) (g : Ev (K = L)) : Dark e L :=
  fun _ ha => (h _ ha).congr g

theorem Dark.add (h : Dark e K) (g : Dark e L) : Dark e (K + L) :=
  fun _ ha => (h _ ha).add (g _ ha)

/-- Transfer an estimate across a negligible error. -/
theorem dark_shift (ha : Coin a) (h : Glow e K a) (g : Dark e (L - K)) : Glow e L a := by
  simpa only [sub_add_cancel] using (g _ ha).add h

theorem dark_gauss (ha : Coin a) (h : Gauss e K a) (g : Dark e (L - K)) : Gauss e L a := by
  simpa only [sub_add_cancel] using (g _ ha).toGauss.add h

variable [Mosaic]

theorem Grade.add [Span] {K L : Hy Plates} (h : Grade i K a) (g : Grade i L b) :
    Grade i (K + L) (a + b) where
  coin := h.coin.add g.coin
  coarse _ he := (h.coarse _ he).add (g.coarse _ he)
  near _ he hi := (h.near _ he hi).plus (g.near _ he hi) h.coin g.coin

variable [Kit] [Stage] [TieSym] [RawKit] [Pace] {x y t : Hy RunField} {F : Hy RawField}

section
variable [Span] [GoodSpan] [RatesAPI] [CastAPI]

theorem Station.shadow_ray (he : Station e) (hx : Acceptable x) (hy : Acceptable y)
    (h : Agree x y (lord e)) : Dark e (rayPlate x e - rayPlate y e) := by
  simp only [← Pi.sub_apply, ← map_sub]
  exact he.rates.agree (hx.sub hy).motif h.sub_zero_right

variable [RakeData] [Books] [SiteAPI] [PaneAPI]

theorem Station.shadow_duo [Illuminated] (he : Station e)
    (hx : Acceptable x) (hy : Acceptable y) (h : Agree x y (lord e)) :
    Dark e (duoPlate x x e - duoPlate y y e) := by
  have h₁ := he.duo_agree (hx.sub hy) hx (.inl h.sub_zero_right)
  have h₂ := he.duo_agree (hx.sub hy) hy (.inl h.sub_zero_right)
  refine (h₁.add h₂).congr ?_
  filter_upwards [Illuminated.lighting] with _ g
  simp only [duoPlate,map_sub,Pi.sub_apply]
  rw [g.link_swap (wavePart x) (wavePart y),sub_add_sub_cancel]

theorem Station.shadow_amp [Illuminated] (he : Station e) (hx : Acceptable x) (hy : Acceptable y)
    (h : Agree x y (lord e)) : Dark e ((amplitude F x - amplitude F y) e) := by
  simp only [amplitude,add_sub_add_right_eq_sub,Pi.add_apply,Pi.sub_apply]
  simpa only [sub_add_sub_comm] using (he.shadow_ray hx hy h).add (he.shadow_duo hx hy h)

variable [Timing]

omit [CastAPI] in
theorem Station.printed_amp (he : Station e) (hF : Motif 8 F) (hx : Acceptable x) :
    Printed e (amplitude F x e) :=
  ((he.rates.probe hx.motif).add (he.duo_coarse hx hx)).add (he.crude hF)

theorem grade_amp (hF : GoodForce F) (hx : Native i x a) :
    Grade i (amplitude F x) (a + P (mark i) * a * a + m) :=
  ((grade_ray hx).add (grade_duo hx hx)).add (grade_force i hF)

variable [Press] [Receipt]

theorem potential_pay (hF : GoodForce F) (hx : Native i x a) (hy : Player i y) (ht : Player i t) :
    ‖potentialTerm F x y t‖ ≲[faint] P (mark i) * (m + a + P (mark i) * a ^ 2) := by
  simp only [potential_read,sq,← mul_assoc]
  refine ((Receipt.readout (grade_amp hF hx) hy ht).2.1).trans (.of_ev_eq (.of_forall ?_))
  intro; rw [add_comm _ m,add_assoc m]

theorem potential_agree [Illuminated] (hF : Motif 8 F) {x' y' : Hy RunField}
    (hx : Acceptable x) (hx' : Acceptable x') (ax : Agree x x' i)
    (hy : Acceptable y) (hy' : Acceptable y') (ay : Agree y y' i)
    (ht : Acceptable t) (nt : RM.Near t i) :
    ‖potentialTerm F x y t - potentialTerm F x' y' t‖ ≺[coarse] 1 := by
  have hb : ‖dip tT (amplitude F x - amplitude F x') y t‖ ≺[coarse] 1 := by
    refine (Receipt.localize hy ht ?_).2
    intro e he
    refine ⟨?_,?_⟩
    · simp only [Pi.sub_apply,sub_eq_add_neg]
      exact (he.printed_amp hF hx).add (he.printed_amp hF hx').neg
    by_cases g : Galaxy i (lord e)
    · exact .inl (he.shadow_amp hx hx' (ax.center g))
    exact .inr (.inr (nt.away g))
  have hc : ‖dip tT (amplitude F x') (y-y') t‖ ≺[coarse] 1 :=
    (Receipt.localize (hy.sub hy') ht fun e he => ⟨he.printed_amp hF hx',
      .inr (by
        by_cases g : Galaxy i (lord e)
        · exact .inl (ay.sub_zero_right.center g)
        · exact .inr (nt.away g))⟩).2
  have hd [UIdx] (L y t) : dip tT L y t = cbra (wavePart t) (roller L (wavePart y)) := rfl
  simpa only [potential_read,hd,map_sub,MatOp.sub_ap,cbra_sub_right,sub_add_sub_cancel]
    using tiny_add hb hc

end

/-! ## Blind tests -/

section
variable [Span] [GoodSpan] [RatesAPI] [SiteAPI] [KernelAPI] [Climate] [Ray.FlowTheory]

theorem Station.dim (he : Station e) (hx : Motif 8 x)
    (h : ∀ z : Hy RunField, Leak.Bw N e.k z → ‖cbra x z‖ ≺[coarse] 1)
    (ha : Coin a) : Gauss e (rayPlate x e) a := by
  have hz := (he.rates.probe hx).zone he.radiusCoin.pos
  refine gauss_abs weather he.radiusCoin.pos (hz.mono fun g => g.continuous) fun y u => ?_
  obtain ⟨z,bw,hz⟩ := (KernelAPI.probe he.cheap).beacon y u
  exact (Budget.Bound.of_ev_eq ((hz hx).mono (congrArg norm))).trans
    ((ha.div he.radiusCoin).of_tiny (h z bw))

end

variable [RakeData]

section
variable [Span] [GoodSpan] [RatesAPI] [CastAPI]

theorem soft_pay [Press] [Receipt] (hx : Player i x) (hy : Player i y) (ht : Player i t) :
    ‖softTerm x y t‖ ≲[faint] P (mark i) :=
  (Receipt.readout (grade_ray (native_unit ht.mirror)) hx hy).1.trans (by price [])

variable [SiteAPI] [Books]

theorem soft_tiny (hx : Player i x) (hy : Player i y) (ht : Player i t)
    (h : ∀ u : Hy Event, Station u → Halo i (lord u) →
      (deposit u x y).credit u ≺[coarse] 1 ∨
        ∀ a : Hy ℝ, Coin a → Gauss u (rayPlate (testMirror t) u) a) :
    coarse.Little ‖softTerm x y t‖ 1 := by
  simp only [soft_eq,reading]
  refine few_stops.norm_sum_tiny fun e he => ?_
  have g := station_of_mem he
  have hh := (Books.paid g.toScheduled hx.toAcceptable hy.toAcceptable).good
  have quiet (hc : (deposit e x y).credit e ≺[coarse] 1) :
      coarse.Little ‖(deposit e x y).integral (rayPlate (testMirror t) e)‖ 1 := by
    change coarse.Little ‖(deposit e x y).integral (seedA e (testMirror t))‖ 1
    have hb := (g.rates.player ht.mirror).test hh
    exact Budget.StrictBound.little (by price [hb.mono (Budget.subpow_le_poly ..), hc])
  by_cases hi : Halo i (lord e)
  · rcases h e g hi with hc | hd
    · exact quiet hc
    · exact (Coin.tiny_mul (g.poly_book hx.toAcceptable hy.toAcceptable)
        (fun _ ha => (hd _ ha).test hh)).little
  exact quiet (Books.agree g.toScheduled hx.toAcceptable hy.toAcceptable
    (.inl (hx.around.away hi)))

variable [KernelAPI] [Climate] [Ray.FlowTheory] [PaneAPI]

theorem soft_blind (hx : Player i x) (hy : Player i y) (ht : Player i t)
    (q : Hy ℝ) (hq : P (mark i) * N ^ (-0.98 : ℝ) ≲[faint] q) (hc : q ≲[coarse] 1)
    (hb : ∀ z : Hy RunField, Leak.Bw N q z → coarse.Little ‖cbra t z‖ 1) :
    coarse.Little ‖softTerm x y t‖ 1 := by
  refine soft_tiny hx hy ht fun e he hi => .inr fun _ ha => he.dim ht.mirror.motif ?_ ha
  intro z hz
  have hk : e.k ≲[faint] q := by price [he.head hi,hq]
  have ax : Leak.Axes N q :=
    ⟨hz.axes.l_lo,hz.axes.l_hi,hz.axes.p_lo.trans hk,hc⟩
  have g := strict_of_little_one (hb _ (Cast.Wall.mirror_bw (hz.widen ax .rfl hk)))
  have hr : Ev (‖cbra (testMirror t) z‖ = ‖cbra t (testMirror z)‖) :=
    (ht.motif.ball.fits.and hz.fits).mono fun h => by rw [Cast.Wall.mirror_cbra h.1 h.2]
  price [g,hr]

end

section
variable [RatesAPI] [Books] [Timing] [SiteAPI] [PaneAPI] [CastAPI]
variable [KernelAPI] [Climate] [Ray.FlowTheory]

theorem blindAPI : BlindAPI where
  blind {_ _ i _ _ _} hx hy ht hb :=
    soft_blind hx hy ht _ (by price []) (by price [(Coin.pace (mark i)).poly]) hb

theorem principalBounds [Press] [Receipt] [Illuminated] : PrincipalBounds where
  potential := potential_pay
  potential_agree hF hx hx' ax hy hy' ay ht nt :=
    (potential_agree hF hx hx' ax hy hy' ay ht nt).little
  soft := soft_pay
  low_blind {_ _ i _ _ _} hx hy ht hb :=
    soft_blind hx hy ht _ (by price []) (by price [(Coin.pace (mark i)).poly]) hb
  confined hx hy ht h :=
    soft_tiny hx hy ht fun _ he hi => .inl (Books.confined he hi hx.toAcceptable hy.toAcceptable h)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Null.Diag.Phase.blindAPI SmoothBranching.ADS.Null.Diag.Phase.principalBounds

/-! ## Initial budget and reduction of the sharp budget -/

structure LampBudget [Span] (u : Hy Event) (z : Hy RunField) (cost : Hy ℝ) : Prop where
  accept : Acceptable z
  ray : Gauss u (rayPlate z u) (cost / P (mark (lord u)))
  duo : Gauss u (duoPlate z z u) (cost / P (mark (lord u)))

/-- Certification through the initial budget. To sharpen, it
suffices to improve two local surface budgets for localized inputs. -/
class Certification [Press] : Prop where
  mirror : Ev (∀ [Horizon] (F : RawField) (x : RunField),
    reflectWave .wall ⊚ (potential F x).op = (potential F x).op ⊚ reflectWave .wall)
  scalar [Span] {F : Hy RawField} (rF : Ev (cbar F = F))
      {x : Hy RunField} (hx : Conorm x) (rx : Ev (cbar x = x)) :
    Veil.Scalar (potential F x)
  budget [Span] [GoodSpan] {F : Hy RawField} {x : Hy RunField} (hF : GoodForce F) (hx : Acceptable x)
      {a : Hy ℝ} (ha : Coin a) (hb : N ^ Years.b ≲[faint] a)
      (h : ∀ e : Hy Event, Station e → LampBudget e (Wide (lord e) x) a) :
    Veil.LightOn (potential F x) (Ray.flow Yard.dome) a
  pilot [Span] [GoodSpan] {F : Hy RawField} {x : Hy RunField} {u : Hy ℝ}
      (hF : GoodForce F) (hx : Acceptable x)
      (hu : Ev (1 ≤ u ∧ u ≤ N ^ (0.000001 : ℝ)))
      (wide : ∀ i : HPane, Native i (Wide i x) (u / P (mark i))) :
    Veil.Basic (potential F x) ∧ Veil.Placed (potential F x) ∧
    Veil.LightOn (potential F x) (Ray.flow Yard.dome) ((u + N ^ Years.b) ^ 2)

variable [RatesAPI] [Books] [Illuminated] [CastAPI] [SiteAPI] [PaneAPI] [Timing]
  [GalaxyAPI] [BrightSky]

section
variable [Span] [GoodSpan]

omit [RakeData] [Books] [Illuminated] [CastAPI] [GalaxyAPI] [BrightSky] in
theorem Station.force_glow (he : Station e) (hF : GoodForce F) (hb : N ^ Years.b ≲[faint] a) :
    Glow e (forcePlate F e) (a / e.tile.G) :=
  (he.good hF).trans (by price [he.same (.refl (lord e)),Timing.P_upper (mark (lord e)),hb,he.gearCoin.poly])

theorem reduced_budget [Climate] [Ray.FlowTheory] [Ray.GaugeTheory] [Pages]
    (hF : GoodForce F) (hx : Acceptable x) (ha : Coin a) (hb : N ^ Years.b ≲[faint] a)
    (h : ∀ e : Hy Event, Station e → LampBudget e (Wide (lord e) x) a) :
    Veil.LightOn (potential F x) (Ray.flow Yard.dome) a := by
  simp only [potential_form]
  refine Veil.Every.append (Veil.Every.append (imprinting_light ?_) (imprinting_light ?_))
    (imprinting_light ?_)
  · intro e he
    refine ⟨(he.rates.probe hx.motif).zone he.radiusCoin.pos,?_⟩
    exact dark_gauss (ha.div he.gearCoin)
      ((h e he).ray.trans (by price [he.same (.refl (lord e))]))
      (he.shadow_ray hx (h e he).accept (agree_Wide _ hx.motif.ball).symm)
  · intro e he
    refine ⟨(he.duo_coarse hx hx).zone he.radiusCoin.pos,?_⟩
    exact dark_gauss (ha.div he.gearCoin)
      ((h e he).duo.trans (by price [he.same (.refl (lord e))]))
      (he.shadow_duo hx (h e he).accept (agree_Wide _ hx.motif.ball).symm)
  · exact fun e he => ⟨(he.crude hF.motif).zone he.radiusCoin.pos,(he.force_glow hF hb).toGauss⟩

omit [Illuminated] [Timing] [GalaxyAPI] [BrightSky] in
theorem Station.paid (he : Station e) {l : Hy ℝ} (hx : Native (lord e) x l)
    (hl : P (mark (lord e)) * l ≲[faint] a) (hh : (P (mark (lord e)) * l)^2 ≲[faint] a) :
    LampBudget e x a ∧ Glow e (rayPlate x e) (a / e.tile.G) ∧
      Glow e (duoPlate x x e) (a / e.tile.G) := by
  have h := he.same (.refl (lord e))
  have hp := he.gearCoin.pos
  have A := he.ray_native hx
  have B := he.duo_native (.refl (lord e)) hx hx
  refine ⟨⟨native_accept hx,A.toGauss.trans ?_,B.toGauss.trans ?_⟩,A.trans ?_,B.trans ?_⟩
  · price [h,hp,hl]
  · price [h,hp,hh]
  · price [h,hp,hl]
  · price [h,hp,hh]

end

theorem certification [KitCost] [RunAPI] [RoughAPI] [KitBasic] [MirrorOK]
    [Press] [PressAPI] [BaseAPI] [TimeAPI] [CutAPI]
    [DyadAPI] [CovSizeAPI] [MosaicOK] [Leak.Rays.Stripe]
    [Climate] [Ray.FlowTheory] [Ray.GaugeTheory] [Pages] : Certification where
  mirror := mirror
  scalar := scalar
  budget hF hx _ ha hb h := reduced_budget hF hx ha hb h
  pilot {_ _ F x u} hF hx hu wide := by
    let a : Hy ℝ := (u + N ^ Years.b)^2
    have ha : Coin a := ⟨by unfold a; price [hu],by unfold a; price [hu]⟩
    have hb : N ^ Years.b ≲[faint] a := by unfold a; price [hu]
    have hc : a ≲[faint] N ^ (0.00001 : ℝ) := by unfold a; price [hu]
    have g e (he : Station e) := he.paid (a := a) (wide _)
      (by unfold a; price [hu]) (by unfold a; price [hu])
    rw [← and_assoc]
    refine ⟨?_,reduced_budget hF hx ha hb (fun e he => (g e he).1)⟩
    simp only [potential_form]
    refine placed_append (placed_append (imprinting_basic hc ?_) (imprinting_basic hc ?_))
      (imprinting_basic hc (fun _ he => (he.force_glow hF hb).toFine))
    · exact fun e he => (dark_shift (ha.div he.gearCoin) (g e he).2.1
        (he.shadow_ray hx (g e he).1.accept (agree_Wide _ hx.motif.ball).symm)).toFine
    · exact fun e he => (dark_shift (ha.div he.gearCoin) (g e he).2.2
        (he.shadow_duo hx (g e he).1.accept (agree_Wide _ hx.motif.ball).symm)).toFine

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.certification

end Join

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase
