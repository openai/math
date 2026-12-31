module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Entrance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericMusic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.IntrinsicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteAssets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Smooth label observation on panel parameters

The slot normalizations are allowed as finite-dimensional nuisance variables.
Actual slot choice yields the true comoving label. Under privacy along the
red ray the alignment is static; the observation is unchanged at any launch
with agreement along its past. No uniform-width privacy is used.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

@[expose] public section

noncomputable section

open Hb hiding Phase
open Bichar Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

structure FieldGlass where
  a : ℕ
  P : ℝ
  g : Met
  source : Phase
  d : Frame.Rates

namespace FieldGlass

variable (f : FieldGlass)

def rates := Frame.read f.a f.P f.g f.source
def slots := Frame.readSlots f.a f.P f.g f.source f.d

def view := Frame.label f.g f.rates f.slots
def On := Frame.HasLabel f.g f.rates f.slots

def Ready := Frame.Ready f.P f.g f.rates f.slots

structure Built : Prop where
  red : Frame.Present f.a f.P f.g f.source
  reg : Frame.RayReg f.P f.g f.source (f.a + 2 : ℕ)
  norms : f.d.normsOK

def Agrees (h : Met) : Prop :=
  Function.Periodic h (tx f.P 0) ∧
  ∀ t ∈ Icc 0 f.P, f.g =ᶠ[𝓝 (Frame.point f.g f.source t)] h

variable [Frame.IntrinsicAPI] [Frame.ReadingAPI] {f} (b : f.Built)
include b

lemma Built.frame {h} (a : f.Agrees h) :
    Frame.read f.a f.P h f.source = f.rates ∧
    Frame.readSlots f.a f.P h f.source f.d = f.slots := by
  have e := Frame.agree_germ b.red (.inr b.reg) a.1 a.2
  have L := Frame.locality (by omega) b.red e
  exact ⟨L.red.facts.read_eq,L.slots_eq le_rfl b.norms⟩

lemma Built.on_copy {t z h} (o : f.On t z) (a : f.Agrees h)
    (e : ∀ u ≤ t, f.g =ᶠ[𝓝 (tx u (ray f.g t z u).1)] h) :
    {f with g := h}.view t z = f.view t z := by
  obtain ⟨r,s⟩ := b.frame a
  dsimp only [view,rates,slots]
  rw [r,s]
  exact (Frame.label_congr (Frame.HasLabel.spec o) e).label_eq

lemma Built.reflect {g h} (a : f.Agrees h)
    {k P r} {s : ℝ → Frame.Slot k} (align : Frame.Aligned P h r s)
    (ka : k = f.a) (p : P = f.P) (src : Frame.seam s = f.source)
    (d : (s 0).norms = f.d) (metric : f.g = g) :
    f.view = Frame.label g r s ∧ f.On = Frame.HasLabel g r s := by
  subst k P g
  obtain ⟨r',s'⟩ := b.frame a
  rw [← src, align.facts.red.facts.read_eq] at r'
  rw [← src, ← d, align.facts.readSlots_eq] at s'
  rw [r',s']
  exact ⟨rfl,rfl⟩

end FieldGlass

namespace FieldGlass

variable [Frame.ZoomAPI] {f : FieldGlass} {t : ℝ} {z : Phase}

lemma Ready.shift (b : f.Ready) (o : f.On t z) {u}
    (l : Lives f.g t z u) :
    f.On u (ray f.g t z u) ∧ f.view u (ray f.g t z u) = f.view t z := by
  have o' := ((Frame.HasLabel.spec o).facts b).shift l
  exact ⟨o'.hasLabel,o'.label_eq⟩

lemma Ready.surj (b : f.Ready) (o : f.On t z) :
    Function.Surjective (fderiv ℝ (f.view t) z) := by
  let L := f.view t z
  let R := Frame.ofLabel f.g f.rates f.slots t
  have q := (Frame.HasLabel.spec o).facts b
  have e : R L = z := q.ofLabel_eq
  have d : DifferentiableAt ℝ (f.view t) (R L) := by
    rw [e]
    exact (q.cd_label.differentiableAt one_ne_zero).comp _
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have r : DifferentiableAt ℝ R L :=
    (q.cd_ofLabel.differentiableAt one_ne_zero).comp _
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have g : f.view t ∘ R =ᶠ[𝓝 L] id :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually q.eventually_reaches).mono
      fun _ h => h.spec.label_eq
  have eq := g.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ d r, e, fderiv_id] at eq
  intro v
  exact ⟨_,DFunLike.congr_fun eq v⟩

end FieldGlass

namespace Panel
open SmoothBranching.Extensions

variable (h : Panel)

def source (x : h.Space) := h.kit.source h.j (h.metric x)

def glass (x : h.Space) (d : Frame.Rates) : FieldGlass :=
  ⟨h.j.a,h.j.P,h.metric x,h.source x,d⟩

abbrev Focus := h.Space × Frame.Rates

lemma periodic (x : h.Space) : Function.Periodic (h.metric x) (tx h.j.P 0) :=
  congrFun x.1.shape.period

variable {h} {x : h.Space} {Ω : Set (V 4)} {p : Program} {d : Frame.Rates}

local notation "bot" => (⊥ : Filter Unit)

lemma ray_plot {t z s} (l : Lives (h.metric x) t z s) (d) :
    PlotAt h.M bot (fun _ y => h.metric y.1) (fun y : h.Focus => h.metric y.1)
      ((x,d),tx s (ray (h.metric x) t z s).1) := by
  apply plotAt_of_symm
  · exact (h.metric_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt.tendsCAt
  · exact_mod_cast (by unfold M; omega : 2 ≤ h.M)
  · exact l.finish.1.sliced
  · exact .of_forall fun y => y.1.1.1.shape.symm y.2
  · simp

namespace Base

variable (hx : h.Base x Ω p)
include hx

lemma zoom_room : 7 + h.j.a ≤ h.M := by
  unfold M Job.loss
  rw [ite_eq_left hx.top]
  omega

lemma src : h.source x = p.source := hx.mounted.represents.source

variable [Frame.ReadingAPI]

lemma present : Frame.Present h.j.a h.j.P (h.metric x) (h.source x) :=
  let ⟨_,r⟩ := hx.mounted.accepts.valid.red
  r.facts.present

lemma built (d₀ : d.normsOK) : (h.glass x d).Built :=
  ⟨hx.present,fun _ _ => x.1.cd.contDiffAt.of_le (by
    exact_mod_cast (by have := hx.zoom_room; omega : h.j.a + 2 ≤ h.M)),d₀⟩

variable [MarkAPI]

lemma follow (d) :
    Frame.Follow h.j.a h.M bot (fun _ _ => h.j.P) (fun _ y => h.metric y.1)
      (fun _ y => h.source y.1) (fun _ : h.Focus => h.j.P) (fun y => h.metric y.1)
      (fun y => h.source y.1) (x,d) where
  periodic := .of_forall fun _ => h.periodic _
  eventually_periodic := by simp
  tends_period := tendsCAt_const tendsto_const_nhds
  present := hx.present
  plot t _ := ray_plot (hx.present.facts.lives t) d
  fixed := (continuous_fst.continuousAt.eventually hx.run.accepts).mono fun _ a =>
    let ⟨_,r⟩ := a.valid.red; r.toFixed
  eventually_fixed := by simp
  continuous := ContinuousAt.comp (g := h.source) (f := Prod.fst)
    hx.run.source.contDiffAt.continuousAt continuous_fst.continuousAt
  tendsto := by simp

lemma zoom (d₀ : d.normsOK) :
    Frame.ZoomPlot 3 bot (fun _ _ => h.j.P) (fun _ y => h.metric y.1)
      (fun _ y => (h.glass y.1 y.2).rates) (fun _ y => (h.glass y.1 y.2).slots)
      (fun _ : h.Focus => h.j.P) (fun y => h.metric y.1)
      (fun y => (h.glass y.1 y.2).rates) (fun y => (h.glass y.1 y.2).slots)
      (x,d) :=
  (hx.follow d).zoomPlot (by decide) (by have := hx.zoom_room; omega)
    contDiffAt_snd.tendsCAt d₀

lemma ready (d₀ : d.normsOK) : (h.glass x d).Ready :=
  (hx.zoom d₀).ready.self_of_nhds

variable [Frame.ZoomAPI]

lemma clear (d₀ : d.normsOK) {t z} (o : (h.glass x d).On t z) :
    ContDiffAt ℝ 3 (fun y : h.Focus × ℝ × Phase =>
      (h.glass y.1.1 y.1.2).view y.2.1 y.2.2) ((x,d),t,z) ∧
    ∀ᶠ y in 𝓝 x, (h.glass y d).Ready ∧ (h.glass y d).On t z := by
  have zoom := hx.zoom d₀
  have lab := Frame.HasLabel.spec o
  have spot := (zoom.facts (by decide)).labeled lab fun u hu =>
    (ray_plot (lab.lives u hu) d).of_le (by
      exact_mod_cast (by have := hx.zoom_room; omega : 3+1 ≤ h.M))
  exact ⟨spot.tends_label.contDiffAt, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (zoom.ready.and ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually spot.hasLabel))⟩

end Base

/-- Full privacy, including red-ray locality. -/
structure Shy (h : Panel) (p : Program) (x y : h.Space) : Prop extends h.Hushed univ x y where
  quiet : Quiet h.j p univ (h.metric x) (h.metric y)

lemma Base.view_copy [Frame.IntrinsicAPI] [Frame.ReadingAPI] (hx : h.Base x Ω p)
    (d₀ : d.normsOK) {t z} (o : (h.glass x d).On t z) {y} (sh : h.Shy p x y)
    (e : ∀ u ≤ t, h.metric x =ᶠ[𝓝 (tx u (ray (h.metric x) t z u).1)] h.metric y) :
    (h.glass y d).view t z = (h.glass x d).view t z := by
  have a : (h.glass x d).Agrees (h.metric y) :=
    ⟨h.periodic _,by dsimp [glass]; rw [hx.src]; exact sh.quiet.red⟩
  have s : h.source y = h.source x := sh.priv.source
  rw [show h.glass y d = {h.glass x d with g := h.metric y} from by simp [glass,s]]
  exact (hx.built d₀).on_copy o a e

end Panel

open Stab Cal

namespace Arena

def aperture (u : Arena) (p : Page) := ((u.star p).slots 0).frame.norms

def scope (u : Arena) (p : Page) := u.panel.glass (u.G (p,0)) (u.aperture p)

namespace Good

variable [Stadium] [SiteCore] [SiteData] [Entrance] {u : Arena} {p : Page} (h : u.Good) (hp : u.Has p)
include h hp

lemma aperture : (u.aperture p).normsOK := ((h.story hp).aligned.good 0).ok.normsOK

variable [ScreenAPI] [Frame.IntrinsicAPI] [Frame.ReadingAPI] [SiteAssets]

lemma sharp :
    let v := u.star p
    (u.scope p).view = Frame.label v.I v.rates (fun t => (v.slots t).frame) ∧
    (u.scope p).On = Frame.HasLabel v.I v.rates (fun t => (v.slots t).frame) := by
  have s := (h.screen hp).toBase
  have b : (u.scope p).Built := s.built (h.aperture hp)
  have a := (h.story hp).aligned
  have j : u.panel.j = u.env.job _ := (h.cast hp).job.symm.trans (h.keyed hp).job
  have per : (u.star p).P = (u.scope p).P := by
    change _ = u.panel.j.P
    rw [j]
    exact (h.story hp).period
  have eq : (u.scope p).Agrees (u.star p).site.i := by
    refine ⟨per ▸ a.periodic_g,fun t ht => ?_⟩
    have nh : keyhole ∈ 𝓝 (Frame.point (u.scope p).g (u.scope p).source t) :=
      mem_interior_iff_mem_nhds.mp
        ((s.mounted.accepts.safe _ le_rfl).1.mem t (Icc_subset_uIcc ht))
    filter_upwards [nh] with z hz
    exact (congrFun (h.starMetric hp) z).trans (h.eqOn hp hz).symm
  apply b.reflect eq a _ per _ rfl (h.starMetric hp)
  · change _ = u.panel.j.a
    rw [j]
    rfl
  · rw [(h.story hp).seam, ← (h.site hp).source]
    exact s.src.symm

lemma scope_on {e q} (spotted : Spot (u.star p).toTake u.R e q) :
    (u.scope p).On (e 0) (sp e,q) := by
  rw [(h.sharp hp).2]
  exact spotted.has

lemma scope_label {e q} : (u.scope p).view (e 0) (sp e,q) = u.label p e q := by
  rw [(h.sharp hp).1]; rfl

end Good
end Arena

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
