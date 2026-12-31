module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SeedStep
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Match
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Neck
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhaseMemoryOperations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.FastRig

/-!
# From rail geometry to cylinder variables

Recipe to splice the long packets into the input of the short focusing
solver. The long packets themselves are available (in the seam and hence
after retiming). Besides the change of coordinates and units we use a mask
on the corrections to restrict the handoff, so that the key estimates will
only be needed within the neck and the seam time interval.

The scalar geometry factors will have bounds on larger sets and on
common 'seam directions' (which include cap directions).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.CylinderCoordinates
open Analysis.AsymptoticField ThroughLayer Set Filter Topology Packet Memory
open scoped FastPack CylinderEvolution.FastFlight FastHandoff

variable [Scale]

/-! ## Mask and geometry -/

section

def lab (x : TZ) : 𝓡 := x.2 - U * x.1

theorem regular_lab : Regular lab := by unfold lab; fun_prop

open Neck

abbrev sqr (r : ℝ) := steps r ×ˢ steps r
abbrev step := ‖Dawn‖ / ‖B‖
abbrev dir := sqr step

theorem step_pos : 0 < step := by tfast

theorem zero_dir : 0 ∈ dir :=
  ⟨zero_mem_steps step_pos.le, zero_mem_steps step_pos.le⟩

theorem cap_dir : slab.cap ⊆ dir := by
  have h : steps ‖K‖⁻¹ ⊆ steps step := fun _ k => le_trans k (by tfast : ‖K‖⁻¹ ≤ step)
  exact prod_mono h h

theorem lab_jet (x : TZ) {r} (hr : 0 ≤ r) : CJetOffset (sqr r) lab x r := by
  have hm := PositiveOrderJetBound.id (x := x)
    (show 0 ∈ sqr r from ⟨norm_zero.trans_le hr, norm_zero.trans_le hr⟩) subset_rfl
  exact ((hm.snd.toOffset hr).sub ((hm.fst.toOffset hr).const_mul U)).mono
    (max_le le_rfl (mul_le_of_le_one_left hr (by tfast)))

abbrev tiny := scalePowerNorm (-0.65)
abbrev hood := ns 0.13
abbrev limit := ‖hood‖

structure Patch (x : TZ) : Prop where
  seam : Seam x.1
  near : ‖lab x‖ ≤ limit

structure Smooth (f : TZ → 𝓡) (m : ℝ) : Prop where
  reg : Regular f
  jet (x) : JetBound dir f x m

def mask (x : TZ) := quietBrake.fade x.1 * ccut hood (lab x)

theorem smooth_mask : Smooth mask 1 where
  reg := (quietBrake.regular_fade.after RegularOn.id.fst).mul ((regular_ccut _).after regular_lab)
  jet x := by
    have ht := (PositiveOrderJetBound.id (x := x) zero_dir subset_rfl).fst
    have hs := (quietBrake.jet_fade _).comp (ht.mono fun _ h => le_trans h (by tfast : step ≤ _))
    have hj := cjet_ccut_of_le (cpowN_pos _) (by tfast : step ≤ limit) (lab x)
    exact hs.mul_one_left (hj.comp (lab_jet x step_pos.le).toMap)

theorem mask_one {x} (ht : Keep x.1) (hm : ‖lab x‖ < limit) : mask x = 1 := by
  rw [mask, ht.quiet, one_mul, ccut_eq_one_of_lt (cpowN_pos _) hm]

theorem mask_zero {x} (h : ¬ Patch x) : ∀ᶠ y in 𝓝 x, mask y = 0 := by
  by_cases hs : Seam x.1
  · have ha : limit < ‖lab x‖ := lt_of_not_ge (fun k => h ⟨hs, k⟩)
    filter_upwards [regular_lab.atPoint.diff.continuousAt.norm.eventually (lt_mem_nhds ha)] with y hy
    rw [mask, ccut_eq_zero_of_lt (cpowN_pos _) hy, mul_zero]
  · filter_upwards [continuous_fst.continuousAt.eventually (screen_zero hs)] with y hy
    rw [mask, hy, zero_mul]

theorem neck_step : step ≤ EmissionCurve.neck := by tfast

variable [EmissionCurve]

/-- Meridional coordinate from axial. -/
def mer (x : TZ) := EmissionCurve.unz (lab x)
def err (x : TZ) := mer x - lab x

def dr (x : TZ) := shift (mer x)
def dzeta (x : TZ) := Neck.jac (mer x) - 1
def dzi (x : TZ) := (Neck.jac (mer x))⁻¹ - 1

variable [Params] [EmissionCurve.Props]

theorem regular_mer : Regular mer := EmissionCurve.regular_unz.after regular_lab

theorem smooth_err : Smooth err tiny where
  reg := regular_mer.sub regular_lab
  jet x := (EmissionCurve.unz_small _).comp ((lab_jet x step_pos.le).mono neck_step).toMap

theorem mer_jet (x : TZ) {r} (h : 0 < r) (hr : r ≤ EmissionCurve.neck) :
    PositiveOrderJetBound (sqr r) mer x (steps r) :=
  (unz_steps h hr _).comp (lab_jet x h.le).toMap (fun _ a _ b => um_add a b)

theorem mer_map (x) : PositiveOrderJetBound dir mer x (steps EmissionCurve.neck) :=
  (mer_jet x step_pos neck_step).mono fun _ h => le_trans h neck_step

variable [FarApart]

theorem smooth_dr : Smooth dr tiny :=
  ⟨regular_shift.after regular_mer, fun x => (shift_jet _).comp (mer_map x)⟩

theorem smooth_dzeta : Smooth dzeta tiny :=
  ⟨(regular_jac.after regular_mer).sub (.const 1), fun x => (jac_diff _).comp (mer_map x)⟩

theorem smooth_dzi : Smooth dzi tiny :=
  ⟨(regular_recip.after regular_mer).sub (.const 1), fun x => (recip_diff _).comp (mer_map x)⟩

end

/-!
## Crossing from rail packets to cylinder packets

For layer variables we give a comparison relation for the memory
estimates; for base/vacuum variables we prove plain estimates here.
-/

section
open FiberEquations.Column

section Pull

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {a : Tile X} {b : Tile Y}
  {φ : X → Y}

abbrev pull (h : a.Maps b φ) : Packet b →L[𝓒] Packet a :=
  Pack.map (TrigonometricField.pull h)

theorem ev_pull (h : a.Maps b φ) (f : Packet b) {x} (hx : x ∈ a.dom) :
    ev x (pull h f) = ev (φ x) f :=
  Pack.ext fun i => by rw [ev_apply, pull, Pack.map_apply,
    TrigonometricField.pull_apply _ _ hx, ev_apply]

theorem eval_of_ev {f : Packet a} {g : Packet b} {x y} (h : ev x f = ev y g) (θ) :
    eval x θ f = eval y θ g :=
  eval_congr (DFunLike.congr_fun h)

theorem pull_real (h : a.Maps b φ) {f : Packet b} (hf : star f = f) :
    star (pull h f) = pull h f :=
  ext_ev fun _ hx => by rw [ev_star, ev_pull _ _ hx, ← ev_star, hf]

theorem pays_box {x} (hx : x ∈ a.dom) {P Q} {f : Packet a} {g : Packet b} {m}
    (h : Pays (.box Q (φ x)) g m) (hQ : 0 ∈ Q) (hp : PositiveOrderJetBound P φ x Q)
    (he : ∀ᶠ y in 𝓝 x, ev y f = ev (φ y) g) :
    Pays (.box P x) f m := by
  let := b.model
  refine .box hx fun i => ((h.cjet hQ i).comp hp).congr ?_
  filter_upwards [he] with _ h using DFunLike.congr_fun h i

end Pull

theorem S_seam (c : Chart) (hc : c.base = ‖emissionTimescale‖) {t} (h : ‖t‖ = ‖Dawn‖) :
    c.S t = ‖Dawn‖ := by
  rw [Chart.S, h, hc, max_eq_left (by tfast)]

theorem dir_seam (c : Chart) (hc : c.base = ‖emissionTimescale‖) (hb : c.B = ‖B‖) (hm : c.mode = none)
    {x} (h : ‖x.1‖ = ‖Dawn‖) : c.dir x = dir := by
  have hs := S_seam c hc h
  have hz : c.Z x = ‖Dawn‖ := by
    rw [Chart.Z, hs, hm]
    exact max_eq_left ((min_le_left ‖P‖ _).trans (by tfast))
  rw [Chart.dir, Chart.τ, Chart.ζ, hs, hz, hb, inv_div]

theorem pre_dir {x} (h : ‖x.1‖ = ‖Dawn‖) : FocusingFixedPoint.chart.dir x = dir :=
  dir_seam _ rfl rfl rfl h

variable [EmissionCurve]

def over (x : TZ) : TZ := (x.1, mer x)
def atOne (x : TZ) : TZY := (over x, -dr x)

/-- Point on the rail, with a specified shift from the straight translation. -/
def via (x : TZYQ) (d : 𝓡) : TZYQ :=
  (((x.1.1.1, lab x.1.1 + d), x.1.2), x.2)

def overQ (x : TZYQ) : TZYQ :=
  ((over x.1.1, x.1.2), x.2)

theorem overQ_eq (x) : overQ x = via x (err x.1.1) := by
  rw [via, err, add_sub_cancel]
  rfl

variable [Params] [EmissionCurve.Props]

theorem maps_over : slab.Maps slab over :=
  .prodMk .fst (.of_cjetMap (fun _ _ => trivial) (regular_mer.mono (subset_univ _))
    (fun x _ => mer_jet x (by tfast : 0 < ‖K‖⁻¹) (by tfast)))

theorem dir_over (x) : PositiveOrderJetBound dir over x dir :=
  (PositiveOrderJetBound.id zero_dir subset_rfl).fst.prod (mer_jet x step_pos neck_step)

theorem maps_overQ : slab.qSlab.Maps slab.qSlab overQ :=
  (maps_over.comp_fst.prodMk .snd).comp_fst.prodMk .snd

abbrev takeOver : FocusingFixedPoint.Sea →L[𝓒] FocusingFixedPoint.Sea := pull maps_over

abbrev takeLane : FocusingFixedPoint.Lanelet →L[𝓒] FocusingFixedPoint.Lanelet := pull maps_overQ

variable [FarApart]

theorem dir_height (x) : PositiveOrderJetBound dir (fun y => -dr y) x heightTile.cap :=
  (smooth_dr.jet x).neg.toOffset.toMap.mono fun _ h => lt_of_le_of_lt h (by tfast : tiny < reach)

theorem maps_atOne : slab.Maps slab.sky atOne := by
  refine .prodMk maps_over (.of_cjetMap ?_ (smooth_dr.reg.neg.mono (subset_univ _))
    (fun x _ => (dir_height x).mono_set cap_dir))
  exact fun x _ => (smooth_dr.jet x).neg.norm.trans_lt (by tfast : tiny < reach)

abbrev takeTrace : Sky →L[𝓒] FocusingFixedPoint.Sea := pull maps_atOne

theorem long_dir {x} (h : ‖x.1‖ = ‖Dawn‖) : CylinderEvolution.chart.dir x = dir :=
  dir_seam _ rfl rfl rfl h

theorem plain_take {f m} (h : CylinderEvolution.Plain f m) {x}
    (hx : x ∈ slab.dom) (hs : Seam x.1) :
    Pays (FocusingFixedPoint.chart.box x) (takeOver (takeZ f)) (m (over x)) := by
  have ho : over x ∈ CylinderEvolution.whole := ⟨hs.mem hx.1, trivial⟩
  have hp := h.pays ho
  rw [long_dir (x := over x) (hs.norm hx.1)] at hp
  rw [Chart.box, pre_dir (hs.norm hx.1)]
  refine pays_box hx hp zero_dir (dir_over x) ?_
  filter_upwards [slab.isOpen.mem_nhds hx,
    continuous_fst.continuousAt.eventually hs.eventually] with y hy sy
  rw [takeOver, ev_pull _ _ hy, takeZ, (up_plain h).adapts.ev (maps_over.mapsTo hy),
    sy.retZ (x := over y)]

theorem high_take {f m} (h : CylinderEvolution.High f m) {x}
    (hx : x ∈ slab.dom) (hs : Seam x.1) :
    Pays (FocusingFixedPoint.chart.box x) (takeTrace (takeSky f)) (m (over x)) := by
  have ho : over x ∈ CylinderEvolution.whole := ⟨hs.mem hx.1, trivial⟩
  have hp := h.pays (x := atOne x) ⟨ho, (maps_atOne.mapsTo hx).2⟩
  rw [CylinderEvolution.skyDir, long_dir (x := (atOne x).1) (hs.norm hx.1)] at hp
  rw [Chart.box, pre_dir (hs.norm hx.1)]
  refine pays_box hx hp ⟨zero_dir, heightTile.zero_mem_cap⟩
    ((dir_over x).prod (dir_height x)) ?_
  filter_upwards [slab.isOpen.mem_nhds hx,
    continuous_fst.continuousAt.eventually hs.eventually] with y hy sy
  rw [takeTrace, ev_pull _ _ hy, takeSky, (up_high h).adapts.ev (maps_atOne.mapsTo hy),
    sy.retY (x := atOne y)]

/-- Coefficient matching on the seam region at all points of the open tile. -/
def Ferries (f : FocusingFixedPoint.Lanelet) (g : CylinderEvolution.win.slab.Qpkt) : Prop :=
  ∀ x ∈ slab.qSlab.dom, Seam x.1.1.1 → ev x f = ev (overQ x) g

section
omit [EmissionCurve.Props]

theorem Ferries.germ {f g} (h : Ferries f g) (i) {x}
    (hx : x ∈ slab.qSlab.dom) (hs : Seam x.1.1.1) :
    ∀ᶠ y in 𝓝 x, f i y = g i (overQ y) := by
  filter_upwards [slab.qSlab.isOpen.mem_nhds hx,
    continuous_fst.fst.fst.continuousAt.eventually hs.eventually] with y hy sy
  exact DFunLike.congr_fun (h y hy sy) i

theorem Ferries.sub {f g f' g'} (h : Ferries f g) (k : Ferries f' g') :
    Ferries (f - f') (g - g') :=
  fun x hx hs => congrArg₂ (· - ·) (h x hx hs) (k x hx hs)

theorem Ferries.one : Ferries 1 1 := fun _ _ _ => (map_one _).trans (map_one _).symm

omit [EmissionCurve] in
theorem via_mem {x} (hx : x ∈ slab.qSlab.dom) (hs : Seam x.1.1.1) (d) :
    via x d ∈ CylinderEvolution.win.slab.qSlab.dom := by
  rw [← change_q (b := slab)]
  exact ⟨⟨⟨hs.mem hx.1.1.1, trivial⟩, hx.1.2⟩, hx.2⟩

end

theorem UpQ.ferries {f} (h : UpQ f) (b i) :
    Ferries (takeLane (takeQ f b i)) (f b i) := by
  intro x hx hs
  rw [takeLane, ev_pull _ _ hx, takeQ, (h b i).adapts.ev (maps_overQ.mapsTo hx),
    hs.retQ (x := overQ x)]

end

/-! ## Packing smooth scalar factors

Into both kinds of Pre packets, with memory/plain estimates on the seam.
-/

open FocusingFixedPoint

section
variable {f : TZ → 𝓡} {m : ℝ}

def base (f : TZ → 𝓡) : Sea :=
  realPkt slab f

def lane (f : TZ → 𝓡) : Lanelet :=
  liftQ (liftY (base f))

theorem ev_lane (f : TZ → 𝓡) {x} (hx : x ∈ slab.qSlab.dom) :
    ev x (lane f) = ev x.1.1 (base f) :=
  Pack.ext fun i => by rw [ev_apply, lane, liftQ_apply _ _ hx, liftY_apply _ _ hx.1, ev_apply]

namespace Smooth

theorem const (c : 𝓡) : Smooth (fun _ => c) ‖c‖ :=
  ⟨.const _, fun _ => JetBound.const _⟩

theorem rep (h : Smooth f m) : OfReal (base f) f :=
  (RealJet.pack cap_dir (h.reg.mono (subset_univ _)) fun x _ => h.jet x).toOfReal

theorem ev_base (h : Smooth f m) {x} (hx : x ∈ slab.dom) :
    ev x (base f) = Pack.single 0 (f x : 𝓒) := h.rep.ev hx

theorem eval_base (h : Smooth f m) (θ) {x} (hx : x ∈ slab.dom) :
    eval x θ (base f) = f x := by
  rw [eval_sector, h.ev_base hx]
  exact Pack.sector_embed _ _

theorem eval_lane (h : Smooth f m) (θ) {x} (hx : x ∈ slab.qSlab.dom) :
    eval x θ (lane f) = f x.1.1 :=
  (eval_of_ev (ev_lane _ hx) _).trans (h.eval_base _ hx.1.1)

theorem real_lane (h : Smooth f m) : star (lane f) = lane f :=
  ext_ev fun x hx => by rw [ev_star, ev_lane _ hx, ← ev_star, h.rep.real]

theorem pays_base (h : Smooth f m) {x} (hx : x ∈ slab.dom) (hs : Seam x.1) :
    Pays (chart.box x) (base f) m := by
  rw [Chart.box, pre_dir (hs.norm hx.1)]
  rw [h.rep.sole.single]
  exact .single_zero hx (.box (h.rep.cjet hx (h.jet x)))

theorem pays_lane [Layout] [LayoutBounds] [Differential]
    (h : Smooth f m) {x} (hx : x ∈ slab.qSlab.dom) (hs : Seam x.1.1.1) (b i) :
    Pays (memBox b i x) (lane f) m :=
  (((h.pays_base hx.1.1 hs).liftY hx.1.2).liftQ hx.2).to_mem _

end Smooth

end

/-! ## Recipe for seam data given the boost

The variables and fees are normalized for the Pre focus solver,
so most variables in that solver must be supplied as corrections.
We name these differences before multiplying by the mask.
-/

variable [Capacity]

section

abbrev half (_ : Memory.TZ) := (2 : 𝓡)⁻¹

variable [Params] [FarApart] [CylinderEvolution.Route] [EmissionCurve] [EmissionCurve.Props]

def height (n : Note) : Sea :=
  base dr + takeOver (rawStory n).outer.h

/-- Radius through the layer. -/
def radius (n : Note) (b : Block) (i : Strip) : Lanelet :=
  1 + lane dr + takeLane ((rawStory n).film.h b i)

def diffL (n : Note) (b : Block) (i : Strip) : Lanelet :=
  radius n b i * radius n b i * takeLane ((rawStory n).film.v b i)

def diffX (n : Note) (b : Block) (i : Strip) : Lanelet :=
  (1 + lane dzeta) * takeLane ((rawStory n).thread.wx b i)

def diffA (n : Note) (b : Block) (i : Strip) : Lanelet :=
  takeLane ((rawStory n).thread.wa b i) - 1

variable [Nominal]

def diffY (n : Note) : Sea :=
  base half * ((height n * height n + (height n + height n)) - (2 * nominal.oY - 1))

abbrev drift (_ : Memory.TZ) := U

def diffU (n : Note) (b : Block) (i : Strip) : Lanelet :=
  (1 + lane dzeta) * takeLane ((rawStory n).film.u b i)
    + lane drift - nominal.u b i

variable (boost : Note → Bulk)

def diffM (n : Note) (b : Block) (i : Strip) : Lanelet :=
  (1 + lane dzi) * takeLane ((rawStory n).film.m b i)
    - (nominal.m b i + boost n b i)

def diffLane (n : Note) : FocusingFixedPoint.Seed :=
  .mk (diffM boost n) (diffU n) (diffL n) (diffX n) (diffA n)

def layer (n : Note) : FocusingFixedPoint.Seed :=
  fun k b i => lane mask * diffLane boost n k b i

abbrev splice : Notch where
  boost := boost
  β := layer boost
  yD n := base mask * diffY n
  H n s := base mask * takeTrace (rawAir n s).φ
  W n s := base mask * takeTrace (rawAir n s).v.r

end

/-! ## Reality and regular dependence -/

section
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Params] {a : Tile X} {f g : Note → Packet a}

structure Valid (f : Note → Packet a) : Prop where
  rig : RigOn f noteSet
  real {n} (hn : n ∈ noteSet) : IsSelfAdjoint (f n)

theorem Valid.const {x : Packet a} (h : IsSelfAdjoint x) : Valid (fun _ => x) :=
  ⟨.const _, fun _ => h⟩

theorem Valid.one : Valid (fun _ => (1 : Packet a)) := .const (.one _)

theorem Valid.add (h : Valid f) (k : Valid g) : Valid (fun n => f n + g n) :=
  ⟨Asymptotic.RigOn.padd h.rig k.rig, fun hn => (h.real hn).add (k.real hn)⟩

theorem Valid.sub (h : Valid f) (k : Valid g) : Valid (fun n => f n - g n) :=
  ⟨Asymptotic.RigOn.psub h.rig k.rig, fun hn => (h.real hn).sub (k.real hn)⟩

theorem Valid.mul (h : Valid f) (k : Valid g) : Valid (fun n => f n * g n) :=
  ⟨Asymptotic.RigOn.pmul h.rig k.rig, fun hn => (h.real hn).mul (k.real hn)⟩

end

variable [Params] [FarApart] [CylinderEvolution.Route] [EmissionCurve] [EmissionCurve.Props]
  [Layout] [LayoutBounds] [CylinderEvolution.Route.Law]

section
variable [Nominal] (boost : Note → Bulk)

theorem rig_traces : RigOn (splice boost).H noteSet ∧ RigOn (splice boost).W noteSet :=
  ⟨.pi fun s => Asymptotic.RigOn.pmul (.const _)
    (Asymptotic.RigOn.pmap (rig_rawAir.apply s).fst takeTrace),
    .pi fun s => Asymptotic.RigOn.pmul (.const _)
      (Asymptotic.RigOn.pmap (rig_rawAir.apply s).snd.fst takeTrace)⟩

end

variable [Differential] [FiberEquations.PagesTheory]

theorem valid_cell (b i j) : Valid fun n => takeLane ((rawStory n).cell j b i) where
  rig :=
    have h : RigOn (fun n => (rawStory n).cell j) noteSet :=
      fun _ hf hg => (FiberEquations.Story.disc_iff.mp (rig_rawStory hf hg)).1 j
    (Asymptotic.RigOn.pmap ((h.apply b).apply i)) takeLane
  real hn := by
    rw [rawStory, FiberEquations.Story.cell_via]
    exact pull_real _ ((cargo hn).cell j b i).real

theorem valid_radius (b i) : Valid (fun n => radius n b i) :=
  .add (.add .one (.const smooth_dr.real_lane)) (valid_cell _ _ .h)

theorem valid_height : Valid height :=
  .add (.const smooth_dr.rep.real)
    ⟨Asymptotic.RigOn.pmap rig_rawStory.snd.snd.fst takeOver,
      fun hn => pull_real _ ((cargo hn).rimH .outer).real⟩

variable [Nominal]

theorem valid_diffY (g : nominal.Good) : Valid diffY :=
  .mul (.const (Smooth.const _).rep.real)
    (.sub ((valid_height.mul valid_height).add (valid_height.add valid_height))
      (.const (.sub (.mul (.ofNat _) g.single_oY.real) (.one _))))

theorem rig_splice_yD (boost) (g : nominal.Good) : RigOn (splice boost).yD noteSet :=
  Asymptotic.RigOn.pmul (.const _) (valid_diffY g).rig

theorem valid_layer {boost : Note → Bulk} (g : nominal.Good)
    (hr : RigOn boost noteSet) (hv : ∀ n ∈ noteSet, star (boost n) = boost n) (k b i) :
    Valid fun n => layer boost n k b i := by
  refine .mul (.const smooth_mask.real_lane) ?_
  cases k
  · change Valid fun n => diffM boost n b i
    exact .sub (.mul (.add .one (.const smooth_dzi.real_lane)) (valid_cell b i .m))
      (.add (.const (g.single_m b i).real)
        ⟨(hr.apply b).apply i, fun hn => congrFun (congrFun (hv _ hn) b) i⟩)
  · change Valid fun n => diffU n b i
    exact .sub (.add (.mul (.add .one (.const smooth_dzeta.real_lane)) (valid_cell b i .u))
      (.const (Smooth.const _).real_lane)) (.const (g.single_u b i).real)
  · change Valid fun n => diffL n b i
    exact .mul ((valid_radius b i).mul (valid_radius b i)) (valid_cell b i .v)
  · change Valid fun n => diffX n b i
    exact .mul (.add .one (.const smooth_dzeta.real_lane)) (valid_cell b i .wx)
  · change Valid fun n => diffA n b i
    exact .sub (valid_cell b i .wa) .one

end HarmonicTransfer.CylinderCoordinates

end

end OAI.MathematicalPhysics.NavierStokes
