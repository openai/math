module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.SenseDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.SensePanelLabel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic

/-!
# Label sampling

A finite batch at an event. An equation at each direction reads some
smooth function of the comoving label on the panel, regular on phase space.
We show there can be no finite-rank rule on a nontrivial combination plus
plateau fees.

Choose one direction with nonzero coefficient, pull the differential through
the ray via symplecticity. A sampling volley just before the event measures
the combination: by privacy, it reads only the chosen equation and this
through the endpoint of a ray through the probe. Thus a rule implies blindness
to this differential, contradicting the sky test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

@[expose] public section

noncomputable section

open Bichar Kick Sense Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

namespace FieldGlass

variable [Frame.ZoomAPI] {f : FieldGlass} {A B : ℝ} {z : Phase}

lemma Ready.eventually_on (r : f.Ready) (o : f.On A z) :
    ∀ᶠ z' in 𝓝 z, f.On A z' :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    ((Frame.HasLabel.spec o).facts r).eventually_hasLabel

lemma Ready.diff (r : f.Ready) (o : f.On A z) : DifferentiableAt ℝ (f.view A) z :=
  (((Frame.HasLabel.spec o).facts r).cd_label.differentiableAt one_ne_zero).comp _
    ((differentiableAt_const _).prodMk differentiableAt_id)

def SeenAs (f : FieldGlass) (A : ℝ) (z : Phase) (F : Phase → ℝ) (v : Phase) : Prop :=
  ∀ w, fderiv ℝ (F ∘ f.view A) z w = -dtaut v w

lemma Ready.sees (r : f.Ready) (o : f.On A z) {F : Phase → ℝ}
    (d : DifferentiableAt ℝ F (f.view A z))
    (n : fderiv ℝ F (f.view A z) ≠ 0) :
    ∃ v, v ≠ 0 ∧ f.SeenAs A z F v := by
  obtain ⟨v,h⟩ := bijective_dtaut.surjective (-fderiv ℝ (F ∘ f.view A) z)
  refine ⟨v,?_,?_⟩
  · rintro rfl
    rw [map_zero,fderiv_comp _ d (r.diff o),eq_comm,neg_eq_zero] at h
    refine n (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨w,rfl⟩ := r.surj o w
    exact DFunLike.congr_fun h w
  · intro w
    rw [dtaut_eq,h,neg_apply,neg_neg]

lemma Ready.transport (r : f.Ready) (o : f.On A z) {F : Phase → ℝ} {v}
    (d : DifferentiableAt ℝ F (f.view A z)) (s : f.SeenAs A z F v) (l : Lives f.g A z B) :
    f.SeenAs B (ray f.g A z B) F (phaseD (ray f.g) A z B v) := by
  obtain ⟨o',e⟩ := r.shift o l
  rw [← e] at d
  have de := (d.comp _ (r.diff o')).hasFDerivAt.comp z (phaseD_deriv l.cd1)
  have g : F ∘ f.view A =ᶠ[𝓝 z] (F ∘ f.view B) ∘ (fun x => ray f.g A x B) := by
    filter_upwards [r.eventually_on o,l.eventually_phase] with x ox lx
    exact congrArg F (r.shift ox lx).2.symm
  intro w
  obtain ⟨w,rfl⟩ := l.bijective_phaseD.surjective w
  rw [l.symplectic,← s,(de.congr_of_eventuallyEq g).fderiv]
  rfl

end FieldGlass

namespace Panel

/-- Isolated label tests plus plateau fees. -/
structure Strip (h : Panel) (ι : Type) [Fintype ι] where
  d : Frame.Rates
  A : ℝ
  z : ι → Phase
  f : ι → Phase → ℝ
  L : (ι → ℝ) →L[ℝ] ℝ
  w : h.Fees

namespace Strip

variable {h : Panel} {ι : Type} [Fintype ι] (s : Strip h ι)

def label (x) (i) := (h.glass x s.d).view s.A (s.z i)

def bill (x : h.Space) := s.L (fun i => s.f i (s.label x i)) + h.tax s.w x

open Classical in
def coeff (i : ι) := s.L (Pi.single i 1)
def parse (i) (l) := s.coeff i * s.f i l

def price (i) (B) (y : h.Space × Phase) := s.parse i ((h.glass y.1 s.d).view B y.2)

structure Fitted (x : h.Space) : Prop where
  aperture : s.d.normsOK
  lamp (i) : (h.glass x s.d).On s.A (s.z i)
  cd (i) : ContDiffAt ℝ 3 (s.f i) (s.label x i)
  regular (i) : fderiv ℝ (s.f i) (s.label x i) ≠ 0
  nonzero : s.L ≠ 0

def Eye (x : h.Space) (i) (v) :=
  (h.glass x s.d).SeenAs s.A (s.z i) (s.parse i) v

def exit (i) (B) (x) := ray (h.metric x) s.A (s.z i) B

def court (x : h.Space) (i : ι) (B t : ℝ) : Passage :=
  ⟨h.metric x,s.A,B,s.z i,t⟩

lemma sum (v) : s.L v = ∑ i, s.coeff i * v i := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single v,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Pi.single i (v i) = (v i) • (Pi.single i 1 : ι → ℝ) by
        funext j; by_cases e : j = i <;> simp [e],
      map_smul,smul_eq_mul,mul_comm,coeff]

open Hb hiding Phase

/-- Privacy except between B and A on the target direction. -/
structure Cloak (p : Program) (x : h.Space) (i : ι) (B : ℝ) (y : h.Space) : Prop where
  shy : h.Shy p x y
  hides (j t) : t ≤ s.A → (j = i → t ≤ B) →
    h.metric x =ᶠ[𝓝 (tx t (s.exit j t x).1)] h.metric y

namespace Fitted

variable {s} {x : h.Space} (f : s.Fitted x)
include f

lemma lives {B} (b : B ≤ s.A) (i) : Lives (h.metric x) s.A (s.z i) B :=
  (Frame.HasLabel.spec (f.lamp i)).lives B b

lemma cd_parse (i) : ContDiffAt ℝ 3 (s.parse i) (s.label x i) :=
  contDiffAt_const.mul (f.cd i)

lemma diff_parse (i) : DifferentiableAt ℝ (s.parse i) (s.label x i) :=
  (f.cd_parse i).differentiableAt (by decide)

lemma chosen : ∃ i, s.coeff i ≠ 0 := by
  by_contra! n
  refine f.nonzero (ContinuousLinearMap.ext fun v => ?_)
  simp [s.sum,n]

variable [Frame.ReadingAPI] [Frame.ZoomAPI] [MarkAPI]
  {p : Program} {Ω : Set (V 4)} (hx : h.Base x Ω p) {i : ι} {B}
include hx

lemma sees : ∃ i v, v ≠ 0 ∧ s.Eye x i v := by
  obtain ⟨j,n⟩ := f.chosen
  refine ⟨j,(hx.ready f.aperture).sees (f.lamp j) (f.diff_parse j) ?_⟩
  change fderiv ℝ (fun l => s.coeff j * s.f j l) (s.label x j) ≠ 0
  rw [((f.cd j).differentiableAt (by decide)).hasFDerivAt.const_mul (s.coeff j) |>.fderiv]
  exact smul_ne_zero n (f.regular j)

lemma shift (b : B ≤ s.A) (i) :
    (h.glass x s.d).On B (s.exit i B x) ∧
    (h.glass x s.d).view B (s.exit i B x) = s.label x i :=
  (hx.ready f.aperture).shift (f.lamp i) (f.lives b i)

lemma cd_price (b : B ≤ s.A) (i) :
    ContDiffAt ℝ 3 (s.price i B) (x,s.exit i B x) := by
  obtain ⟨o,e⟩ := f.shift hx b i
  have d := f.cd_parse i
  rw [← e] at d
  have g : ContDiffAt ℝ 3 (fun y : h.Space × Phase => (h.glass y.1 s.d).view B y.2)
      (x,s.exit i B x) :=
    (hx.clear f.aperture o).1.comp (f := fun y => ((y.1,s.d),B,y.2)) (x,_)
      ((contDiffAt_fst.prodMk contDiffAt_const).prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  exact d.comp (f := fun y => (h.glass y.1 s.d).view B y.2) (x,_) g

lemma derivative (b : B ≤ s.A) {v} (eye : s.Eye x i v) (w) :
    fderiv ℝ (s.price i B) (x,s.exit i B x) (0,w) =
    -dtaut (phaseD (ray (h.metric x)) s.A (s.z i) B v) w := by
  have t := (hx.ready f.aperture).transport (f.lamp i) (f.diff_parse i) eye (f.lives b i) w
  change fderiv ℝ (s.price i B ∘ Prod.mk x) (s.exit i B x) w = _ at t
  rw [(((f.cd_price hx b i).differentiableAt (by decide)).hasFDerivAt.comp _
    ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))).fderiv] at t
  exact t

variable [Frame.IntrinsicAPI]

lemma quote (b : B ≤ s.A) (i) :
    ∀ᶠ y in 𝓝 x, Lives (h.metric y) s.A (s.z i) B ∧
      (s.Cloak p x i B y →
        s.bill y - s.bill x = s.price i B (y,s.exit i B y) - s.price i B (y,s.exit i B x)) := by
  filter_upwards [(hx.clear f.aperture (f.lamp i)).2] with y hy
  have l := (Frame.HasLabel.spec hy.2).lives B b
  refine ⟨l,fun c => ?_⟩
  rw [bill,bill,c.shy.toHushed.tax,add_sub_add_right_eq_sub,s.sum,s.sum,← Finset.sum_sub_distrib]
  have static (j) (n : j ≠ i) : s.label y j = s.label x j :=
    hx.view_copy f.aperture (f.lamp j) c.shy fun t h => c.hides _ _ h (fun e => (n e).elim)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ n => by rw [static j n,sub_self])]
  obtain ⟨o,e⟩ := f.shift hx b i
  have past : (h.glass y s.d).view B (s.exit i B x) = s.label x i := by
    refine (hx.view_copy f.aperture o c.shy (fun t ht => ?_)).trans e
    unfold exit
    rw [(f.lives b i).comp (f.lives (ht.trans b) i)]
    exact c.hides _ _ (ht.trans b) (fun _ => ht)
  have own : (h.glass y s.d).view B (s.exit i B y) = s.label y i := (hy.1.shift hy.2 l).2
  dsimp only [price]
  rw [own,past]
  rfl

end Fitted

open Ultra
open Sense.Point

def small (y : HC h.Space) := Dim (coef duo (s.bill y))

def Mute (x : h.Space) (i : ι) (v : Phase) (B t : ℝ) (y : HC h.Space) : Prop :=
  let d := s.court x i B t
  let g : HC Met := h.metric y
  Flight d g ∧
    (Dart (endpt d g) (endpt d d.g) →
      (s.small y ↔ Dim (-dtaut (Jac d d.g v) (tug d g))))

lemma Fitted.mute [Frame.ReadingAPI] [Frame.ZoomAPI] [MarkAPI] [Frame.IntrinsicAPI]
    {s : Strip h ι} {x} (f : s.Fitted x) {p : Program} {Ω : Set (V 4)} (hx : h.Base x Ω p)
    {i v} (eye : s.Eye x i v) {B} (b : B ≤ s.A)
    {y : HC h.Space} (reg : Regular duo y) (rt : Ev (vertex ∅ y = x))
    (c : Ev (OnCube duo (s.Cloak p x i B y))) (t) :
    s.Mute x i v B t y := by
  have near {P : h.Space → Prop} (n : ∀ᶠ z in 𝓝 x, P z) : Ev (OnCube duo (P y)) :=
    ev_cube.mpr fun a ha => show Ev (P (vertex a y)) from
      ((reg.close_vertex ha).trans (.of_ev rt)).tendsto.eventually n
  have q := near (f.quote hx b i)
  refine ⟨⟨rt.mono (fun e => congrArg h.metric e),q.mono (fun h _ a => (h a).1)⟩, fun dart => ?_⟩
  change Dart (s.exit i B y) (s.exit i B x) at dart
  have close : Close (coef duo (s.bill y)) (-dtaut (phaseD (ray (h.metric x)) s.A (s.z i) B v)
      (coef duo (s.exit i B y))) := by
    refine Close.trans (.of_ev ?_) ((dart.slip reg rt (f.cd_price hx b i)).trans
      (.of_ev (.of_forall (f.derivative hx b eye _))))
    filter_upwards [c,q] with _ c' q'
    have hh : OnCube duo (s.bill y - s.bill x =
        s.price i B (y,s.exit i B y) - s.price i B (y,s.exit i B x)) :=
      fun _ a => (q' a).2 (c' a)
    have e := coef_congr hh
    rwa [coef_sub,coef_const (by decide),sub_zero] at e
  exact ⟨fun m => Dim.close m close.symm,fun m => Dim.close m close⟩

end Strip
end Panel

open Panel Ultra Stab

variable {ι : Type} [Fintype ι]

open Classical in
def cluster (q : ι → V 3) := Finset.univ.image q

lemma cluster_mem (q) (i : ι) : q i ∈ cluster q := by simp [cluster]

structure Sampled [Tracks] (u : Arena) (p : Page) (e : V 4) (q : ι → V 3) : Prop where
  inj : Function.Injective q
  batch : Batch u p e (cluster q)

structure Concert [Tracks] (u : Arena) (p : Page) (e : V 4) (q : ι → V 3)
    (s : u.panel.Strip ι) : Prop extends Sampled u p e q where
  time : s.A = e 0
  launch : ∀ i, s.z i = (sp e,q i)
  fitted : s.Fitted (u.G (p,0))

namespace Concert

variable [Tracks] {u : Arena} {p : Page} {e : V 4} {q : ι → V 3}
  {s : u.panel.Strip ι} (c : Concert u p e q s)
  [Stadium] [ScreenAPI] (h : u.Good) (hp : u.Has p)
include c h hp

lemma sample (i) :
    ∀ᶠ B in 𝓝[<] s.A, ∃ t U, SkyVolley u p (SampleRest u p e (cluster q) (q i) B)
      (s.court (u.G (p,0)) i B t) U := by
  unfold Strip.court
  rw [c.time,c.launch i,h.starMetric hp]
  exact c.batch.sample _ (cluster_mem q i)

variable [Hb.MarkAPI]

lemma cloak {r i B} {x : Chord u}
    (w : Kick.Ready u p r (SampleRest u p e (cluster q) (q i) B) x) :
    Ev (OnCube duo (s.Cloak (u.star p).site.program (u.G (p,0)) i B x.1)) := by
  obtain ⟨_,_,ex⟩ := w.extra
  obtain ⟨S,⟨cov,past⟩,tg,_⟩ := w.tubes
  rw [← h.starMetric hp] at cov past tg
  filter_upwards [ex.trial.hushed (h.screen hp).toBase w.fixed cov tg,tg.agrees] with _ sh a
  intro _ z
  refine ⟨⟨sh z,cov.quiet (a z)⟩,fun j t ht f => (a z _ ?_).symm⟩
  rw [Strip.exit,c.time,c.launch j]
  exact past _ (cluster_mem q j) _ (c.time ▸ ht) (fun e => f (c.inj e))

variable [Frame.ReadingAPI] [Frame.IntrinsicAPI] [Frame.ZoomAPI]
  {i v} (eye : s.Eye (u.G (p,0)) i v)
include eye

lemma blind {B} (b : B ≤ s.A) (t r z) :
    Point.Blind (s.court (u.G (p,0)) i B t)
      (goal u p r (SampleRest u p e (cluster q) (q i) B) z (fun x => s.small x.1)) v := by
  have m {x : Chord u} (w : Kick.Ready u p r (SampleRest u p e (cluster q) (q i) B) x) :
      s.Mute (u.G (p,0)) i v B t x.1 :=
    let ⟨_,_,ex⟩ := w.extra
    c.fitted.mute (h.screen hp).toBase eye b ex.trial.reg ex.trial.root (c.cloak h hp w) t
  exact ⟨fun a => (m a).1,fun a => (m a).2⟩

variable (rule : Rule (p,0) (u.panel.Trial u.G p) s.small)
include rule

lemma caps :
    ∀ᶠ B in 𝓝[<] s.A, ∃ t ∈ Ioo B s.A,
      footD (u.panel.metric (u.G (p,0))) s.A (s.z i) t v = 0 ∧
      ∀ a : ℝ, v = a • radial (s.z i) → a = 0 := by
  filter_upwards [c.sample h hp i,self_mem_nhdsWithin] with B vol b
  change B < s.A at b
  obtain ⟨t,U,w⟩ := vol
  have btw : t ∈ uIoo s.A B := w.between
  rw [uIoo_of_gt b] at btw
  obtain ⟨g,n,ne⟩ := w.sky_ok
  refine ⟨t,btw,(c.blind h hp eye b.le t _ _).cap
    (w.volley (Choir.ok_empty _) ?_) g n ne⟩
  exact rule.transfer fun _ _ x a => ⟨x.1,a.trial,Iff.rfl⟩

omit eye in
lemma absurd : False := by
  obtain ⟨i,v,n,eye⟩ := c.fitted.sees (h.screen hp).toBase
  have caps := c.caps h hp eye rule
  have nr : ∀ a : ℝ, v ≠ a • radial (s.z i) := by
    obtain ⟨_,_,_,_,r⟩ := caps.exists
    intro a e
    rw [r a e,zero_smul] at e
    exact n e
  have z := ((c.fitted.lives le_rfl i).eventually_nonvertical nr).filter_mono
    (nhdsLT_le_nhdsNE _)
  obtain ⟨a,ha,az⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp z
  obtain ⟨B,⟨t,ht,e,_⟩,b⟩ := (caps.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha))).exists
  exact az (show t ∈ Ioo _ _ from ⟨lt_trans b ht.1,ht.2⟩) e

end Concert

/-- Test equations with shared nuisance. -/
structure Script (ι A : Type) where
  event : A → V 4
  launch : A → ι → V 3
  eqn : ι → A × Phase → ℝ

namespace Script

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  (s : Script ι A) (u : Arena)

abbrev Aux (A : Type) := A × Frame.Rates

def observe (y : u.panel.Space × Aux A) (i : ι) :=
  let e := s.event y.2.1
  let q := s.launch y.2.1 i
  s.eqn i (y.2.1,(u.panel.glass y.1 y.2.2).view (e 0) (sp e,q))

def strip (p : Page) (a : A) (L : (ι → ℝ) →L[ℝ] ℝ) (w : u.panel.Fees) : u.panel.Strip ι :=
  ⟨u.aperture p,s.event a 0,fun i => (sp (s.event a),s.launch a i),
    fun i v => s.eqn i (a,v),L,w⟩

def mark (p : Page) (a : A) (i) := u.label p (s.event a) (s.launch a i)

variable [Tracks]

structure Hit (p : Page) (a : A) : Prop where
  sampled : Sampled u p (s.event a) (s.launch a)
  launch (i) : ContDiffAt ℝ 3 (fun y => s.launch y i) a
  event : ContDiffAt ℝ 3 s.event a
  cd (i) : ContDiffAt ℝ 3 (s.eqn i) (a,s.mark u p a i)
  regular (i) : fderiv ℝ (fun v => s.eqn i (a,v)) (s.mark u p a i) ≠ 0
  zero (i) : s.eqn i (a,s.mark u p a i) = 0

end Script

open Cal

variable [Tracks] [Stadium] [SiteCore] [SiteData] [SiteAssets] [Entrance]
  [ScreenAPI] [Frame.IntrinsicAPI] [Frame.ReadingAPI]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {u : Arena} {p : Page}
  (h : u.Good) (hp : u.Has p)
include h hp

namespace Script.Hit
open SmoothBranching.Extensions

variable {s : Script ι A} {a} (hit : s.Hit u p a)
include hit

lemma observe_zero : s.observe u (u.G (p,0),a,u.aperture p) = 0 := by
  funext i
  change s.eqn i (a,(u.scope p).view (s.event a 0) (sp (s.event a),s.launch a i)) = 0
  rw [h.scope_label hp]
  exact hit.zero i

lemma on (i) : (u.scope p).On (s.event a 0) (sp (s.event a),s.launch a i) :=
  h.scope_on hp (hit.sampled.batch.spot _ (cluster_mem _ i))

lemma concert {L} (ne : L ≠ 0) (w) :
    Concert u p (s.event a) (s.launch a) (s.strip u p a L w) := by
  have e i : (s.strip u p a L w).label (u.G (p,0)) i = s.mark u p a i :=
    h.scope_label hp
  refine ⟨hit.sampled,rfl,fun _ => rfl, h.aperture hp, hit.on h hp, fun i => ?_, fun i => ?_, ne⟩
  · rw [e]
    exact (hit.cd i).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  · rw [e]
    exact hit.regular i

lemma cd_observe [Frame.ZoomAPI] [Hb.MarkAPI] :
    ContDiffAt ℝ 3 (s.observe u) (u.G (p,0),a,u.aperture p) := by
  let y := (u.G (p,0),a,u.aperture p)
  refine contDiffAt_pi.mpr fun i => ?_
  let read (x : u.panel.Focus × ℝ × Phase) :=
    (u.panel.glass x.1.1 x.1.2).view x.2.1 x.2.2
  let port (x : u.panel.Space × Aux A) :=
    ((x.1,x.2.2),s.event x.2.1 0,sp (s.event x.2.1),s.launch x.2.1 i)
  have da : ContDiffAt ℝ 3 (fun x => x.2.1) y := contDiffAt_snd.fst
  have de := hit.event.comp y da
  have dc : ContDiffAt ℝ 3 port y :=
    (contDiffAt_fst.prodMk contDiffAt_snd.snd).prodMk
      ((contDiffAt_pi.mp de 0).prodMk (de.sp.prodMk ((hit.launch i).comp (g := fun x => s.launch x i) y da)))
  have dr : ContDiffAt ℝ 3 read (port y) :=
    ((h.screen hp).toBase.clear (h.aperture hp) (hit.on h hp i)).1
  have di : ContDiffAt ℝ 3 (s.eqn i) (a,read (port y)) := by
    rw [show read (port y) = s.mark u p a i from h.scope_label hp]
    exact hit.cd i
  exact di.comp y (da.prodMk (dr.comp y dc))

end Script.Hit

namespace Arena.Good
open scoped Weyl

omit hp in
lemma sampling [Frame.ZoomAPI] [Hb.MarkAPI] [FiniteDimensional ℝ A]
    (s : Script ι A) (dim : Module.finrank ℝ (Script.Aux A) < Fintype.card ι) :
    ∀ᶠ p in residual Page, u.Has p → ∀ a, ¬ s.Hit u p a := by
  filter_upwards [residual_fat (fun p y => s.observe u (u.G (p,0),y) = 0)] with p fp hp a hit
  obtain ⟨I,l,n,x,y,hx,hr,hy,hz⟩ := fp _ (hit.observe_zero h hp)
  obtain ⟨L,ne,w,r⟩ := (h.screen hp).rule (hit.cd_observe h hp) (by simpa using dim) hx hy hr hz
  exact (hit.concert h hp ne w).absurd h hp r

end Arena.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
