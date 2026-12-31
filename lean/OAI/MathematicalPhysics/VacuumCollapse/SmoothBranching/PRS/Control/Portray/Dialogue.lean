module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSpot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Play
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Portrait
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Processor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Portray.LinkAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.PrismAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasPadding
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Exterior dialogue on a stage of the laser expansion

Implementation of `Portray.LinkAPI` and `Optic.PortrayAPI`.
Compare PRS III.E (especially “Free annulus data and the controlled
response” and “Pinned data and the phase equation”).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Portray

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Optic Games Ultra Cyl Stab.Laser Stab.Laser.GlobalK Set Filter
open Way (maxT)
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Linking exterior costs to zoom costs -/

structure Station (s : Site) : Prop extends s.Focused where
  geo : s.way.Good
  effective {i} (hi : s.has i) : s.way.Effective s.T i

/-- Inverse re-scaling of accelerations. -/
def sheet (s : Site) (i : UnitID) (f : Fabric) (x : V 4) : EAlg.Ten ℝ :=
  let z := s.way.zoom i (getAt i.origin x)
  (s.way.span i ^ 2)⁻¹ • ((s.way.link i z)⁻¹ *ᵥ f z)

namespace Station

variable {s : Site} (a : Station s) {i : UnitID} (hi : s.has i)
include a hi

lemma sheet_iff [Bank.ZoomAPI] {z} (hz : z ∈ (s.inlet i).c.diamond maxT)
    (g f : Fabric) :
    g (s.way.here i z) = sheet s i f (s.way.here i z) ↔ s.way.liftR i g z = f z := by
  dsimp only [sheet, Way.liftR, Way.liftU, Way.here]
  rw [getAt_putAt, a.geo.zoom_blow hi]
  have hs := pow_ne_zero 2 (a.geo.span_pos hi).ne'
  have hl := isUnit_iff_ne_zero.mpr
    ((a.effective hi).laws (a.zoom_small hi hz)).link_det
  constructor
  · intro e
    rw [e, Matrix.mulVec_smul, smul_inv_smul₀ hs, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hl, Matrix.one_mulVec]
  · intro e
    rw [← e, Matrix.mulVec_smul, inv_smul_smul₀ hs, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hl, Matrix.one_mulVec]

lemma tile {z} (hz : z ∈ (s.inlet i).c.diamond maxT) :
    rad (sp (s.way.blow i z)) ≤ 0.14 ∧
      (s.home i → s.way.blow i z 0 ∈ Icc 0 s.period) := by
  have hr := (a.effective hi).core z (a.zoom_small hi hz)
  have hr' := hr.trans (by norm_num : (0.121 : ℝ) ≤ 0.14)
  have hd := a.zoom_diamond hi le_rfl hz
  have hy := (a.diamond_put hi le_rfl hd hr').2
  exact ⟨hr', (a.diamond_home hi le_rfl hy).mp⟩

end Station

open Stab.Laser.Polar (TameAt)
local notation "N" => Mat 10 10
local notation "tier" => Budget.level 1

lemma tame_mv {B : Budget} {a : Hy (V 4 → N)} {u : Hy Fabric} {x : Hy (V 4)}
    (ha : TameAt B a x) (hu : TameAt B u x) :
    TameAt B (fun y => a y *ᵥ u y) x := by
  refine JAt.pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine JAt.sum fun j _ => ?_
  simpa only [mul_one] using ((ha.apply i).apply j).mul (hu.apply j)

section

variable (w : Theater)
local notation "S" => w.scale.sub

structure OnZoom (i : Hy UnitID) (z : Hy (V 4)) : Prop where
  station : Ev (Station w.site)
  home : Ev (w.site.home i)
  dia : Ev (z ∈ (w.site.inlet i).c.diamond maxT)
  fare : Way.Fare w.site.way i
  link : TameAt S (w.site.way.link i) z
  link_inv : TameAt S (fun t => (w.site.way.link i t)⁻¹) z

namespace OnZoom
open scoped Ultra.Grow

variable {w} {i : Hy UnitID} {z : Hy (V 4)} (h : OnZoom w i z)
include h

local notation "Y" => w.site.way.blow i z
local notation "Z" => w.site.way.here i z

lemma tile : Ev (rad (sp Y) ≤ 0.14 ∧ Y 0 ∈ Icc 0 w.site.period) := by
  filter_upwards [h.station, h.home, h.dia] with _ a hi hz
  exact ⟨(a.tile hi.1 hz).1, (a.tile hi.1 hz).2 hi⟩

lemma blow' : TameAt tier (fun t => w.site.way.blow i t - w.site.way.event i) z := by
  refine h.fare.blow (.of_le (.of_forall (norm_nonneg _)) ?_)
  filter_upwards [h.station, h.home, h.dia] with _ a hi hz
  exact (a.zoom_small hi.1 hz).le

lemma blow : TameAt S (fun t => w.site.way.blow i t - Y) z := by
  simpa only [sub_sub_sub_cancel_right] using
    (h.blow'.sub (.const h.blow'.val)).mono_budget w.level_le_sub

lemma zoom : TameAt S (w.site.way.zoom i) Y :=
  (h.fare.zoom h.blow'.val).mono_budget w.level_le_sub

lemma span : w.site.way.span i ≐[S] 1 :=
  h.fare.span.mono w.level_le_sub

variable [FieldAPI]

lemma wide {r} (hr : Wind w r) {g : Hy (Duo Fabric)}
    (hg : Wide w r g) (b : Bool) :
    TameAt S (w.site.way.liftU i (g b)) z ∧
      TameAt S (w.site.way.liftR i (g b)) z := by
  have t : w.site.weight r.z Z ≲[S] 1 :=
    (hr.weight_tile h.tile.left h.tile.right).1
  have c := (cj_put h.tile.left).mp ((hg.jets b Z (.of_forall (putAt_ne _ _))).mono t)
  have u : TameAt S (w.site.way.liftU i (g b)) z :=
    tame_mv h.link (c.comp_centered h.blow)
  refine ⟨u, ?_⟩
  simpa only [one_mul] using!
    (JAt.const (show ‖w.site.way.span i ^ 2‖ ≲[S] 1 by ugrow [h.span])).smul u

lemma sheet_jet {f : Hy Fabric} (hf : TameAt S f z) :
    CJ S 1 (sheet w.site i f) Z := by
  have hs : ‖(w.site.way.span i ^ 2)⁻¹‖ ≲[S] 1 := by ugrow [h.span]
  have t := (JAt.const hs).smul (tame_mv h.link_inv hf)
  simp only [mul_one] at t
  have e : Ev (z = w.site.way.zoom i Y) := by
    filter_upwards [h.station, h.home] with _ a hi
    exact (a.geo.zoom_blow hi.1 z).symm
  refine (cj_put h.tile.left).mpr ((h.zoom.comp_left (t.congr_point e)).congr ?_)
  refine .of_forall (.of_forall fun y => ?_)
  simp only [Function.comp_apply, sheet, getAt_putAt]

end OnZoom

end

/-! ## Gluing the mean input

At a live edge we can receive a forcing (zoom acceleration) matching
our target on the overlap. It's convenient to work at the game radius T
so the live diamonds are open and match exactly where we quilt. This
produces a regular whole-cylinder problem. The home-tile hypothesis
is why the cost bounds work: even in a response with twist, there's
no large factor on those diamonds.
-/

lemma fifteen : 15 * Way.L ≤ maxT := by norm_num [Way.L, maxT]

lemma top {T} (h : Range Way.L T) : T ≤ maxT :=
  h.2.le.trans fifteen

local notation "Mail" => Multi UnitID

structure Linked (w : Theater) (r : Ask) : Prop where
  station : Ev (Station w.site)
  wind : Wind w r
  zoom {i : Hy UnitID} {z : Hy (V 4)} (hi : Ev (w.site.home i))
    (hz : Ev (z ∈ (w.site.inlet i).c.diamond maxT)) : OnZoom w i z

def glue (s : Site) (c : Cue) (z : ℂ) (e : Duo Fabric) (f : Mail Fabric) : Duo Fabric :=
  quilt s c z e (fun i b => sheet s i (f (i, b)))

structure Glued (w : Theater) (r : Ask) (T : ℝ) (e : Hy (Duo Fabric)) (f : Hy (Mail Fabric))
    (p : Hy (Duo Fabric)) : Prop where
  wide : Wide w r p
  exterior : Ev (∀ x ∈ w.site.exterior, ∀ b, p b x = e b x)
  link (q : HSlot UnitID) (hq : Ev (r.cue.uses w.site q.idx)) :
    Ev (EqOn (w.site.way.liftR q.idx (p q.bit)) (f q.val) ((w.site.inlet q.idx).c.diamond T))

namespace Linked

variable [FieldAPI] {w : Theater} {r : Ask} (h : Linked w r)
include h

lemma wide {g : Hy (Duo Fabric)} (hg : Wide w r g) (b : Bool)
    {i : Hy UnitID} (hi : Ev (w.site.home i)) {z : Hy (V 4)}
    (hz : Ev (z ∈ (w.site.inlet i).c.diamond (15 * Way.L))) :
    TameAt w.scale.sub (w.site.way.liftU i (g b)) z ∧
      TameAt w.scale.sub (w.site.way.liftR i (g b)) z :=
  (h.zoom hi (hz.mono fun hz => (w.site.inlet i).c.diamond_mono fifteen hz)).wide h.wind hg b

lemma cj_sheet {T} (hT : Range Way.L T) {i : Hy UnitID} (hi : Ev (w.site.home i))
    {f : Hy Fabric} (hf : TameOn w.scale.sub ((w.site.inlet i).c.diamond T) f)
    {x : Hy (V 4)} (hx : Ev (x ∈ w.site.diamond i T)) :
    CJ w.scale.sub 1 (sheet w.site i f) x := by
  have t : Ev (x ∈ w.site.way.here i '' (w.site.inlet i).c.diamond T) := by
    filter_upwards [h.station, hi, hx] with _ a hi hx
    rwa [a.zoom_image hi.1 (top hT)]
  obtain ⟨z, hz⟩ := ev_exists.mp t
  have c := (h.zoom hi (hz.left.mono fun hz => (w.site.inlet i).c.diamond_mono (top hT) hz)).sheet_jet
    (hf z hz.left)
  exact (c.congr_point (hz.right.mono fun e => congrArg dir e)).congr
    (hz.right.mono fun e => by simp only [e]; exact .rfl)

lemma glued [Bank.ZoomAPI] {T} (hT : Range Way.L T)
    {e : Hy (Duo Fabric)} (he : Slow w r e)
    {f : Hy (Mail Fabric)}
    (hf : ∀ q : HSlot UnitID, Ev (r.cue.uses w.site q.idx) →
      TameOn w.scale.sub ((w.site.inlet q.idx).c.diamond T) (f q.val) ∧
        Ev (EqOn (w.site.way.liftR q.idx (e q.bit)) (f q.val) ((w.site.inlet q.idx).overlap T))) :
    Glued w r T e f (glue w.site r.cue r.z e f) := by
  let g : Hy (UnitID → Duo Fabric) := fun i b => sheet w.site i (f (i, b))
  have u : Ev (∀ i, r.cue.uses w.site i → ∀ x ∈ w.site.diamond i T, x ∈ w.site.exterior →
      ∀ b, g i b x = e b x) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_forall.mpr fun x =>
      ev_imp.mpr fun hd => ev_imp.mpr fun hx => eventually_all.mpr fun b => ?_
    filter_upwards [h.station, hi, hd, hx, (hf ⟨i,b⟩ hi).2] with _ a hi hd hx hf
    rw [← a.zoom_image hi.home.1 (top hT)] at hd
    obtain ⟨z, hz, ez⟩ := hd
    rw [← ez] at hx ⊢
    exact ((a.sheet_iff hi.home.1 ((w.site.inlet i).c.diamond_mono (top hT) hz) _ _).mpr
      (hf ((a.zoom_overlap hi.home.1 (top hT) hz).mpr hx))).symm
  obtain ⟨wide, sewn⟩ := quilt_slow (T := T) (h.station.mono fun a => a.toPlotted) h.wind.fair
    h.wind.lower h.wind.upper (.of_forall ⟨hT.1, top hT⟩) he u
    (fun i hi _ hx b => h.cj_sheet hT (hi.mono fun h => h.home) (hf ⟨i,b⟩ hi).1 hx)
  refine ⟨wide, .of_forall (fun x hx b => quilt_exterior _ _ _ _ _ hx b), ?_⟩
  intro q hq
  filter_upwards [h.station, hq, sewn] with _ a hq sewn z hz
  exact (a.sheet_iff hq.home.1 ((w.site.inlet q.idx).c.diamond_mono (top hT) hz) _ _).mp
    (sewn.diamond hq (a.zoom_diamond hq.home.1 (top hT) hz) q.bit)

end Linked

lemma linked [FocusAPI] [SightAPI] [Bank.SpotAPI] {w : Theater} {r : Ask}
    {d : Hy (Bool → ℝ)} (hr : Proper w r d) : Linked w r := by
  have hw := hr.online
  have st : Ev (Station w.site) := by
    filter_upwards [hw.focused, hw.climate.rig.good, hw.equipped] with _ f g e
    exact ⟨f, g, e.effective⟩
  refine ⟨st, hr.wind, fun {i z} hi hz => ?_⟩
  have sm : Ev (‖z‖ < 1) := by
    filter_upwards [st, hi, hz] with _ a hi hz using a.zoom_small hi.1 hz
  have seat := hw.seat hi.left
  exact ⟨st, hi, hz, hw.climate.rig.fare hi.left,
    (seat.link sm).mono_budget w.level_le_sub,
    (seat.linkInv sm).mono_budget w.level_le_sub⟩

public theorem makeLink [FocusAPI] [SightAPI] [FieldAPI] [Bank.SpotAPI] :
    LinkAPI where
  liftU hr hg _ hi b _ hz := ((linked hr).wide hg b hi hz).1
  liftR hr hg _ hi b _ hz := ((linked hr).wide hg b hi hz).2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Portray.makeLink

/-! ## Interpolation of pinned messages

The wave message may itself depend polynomially on log. We can do
transport and check matching on finitely many samples: first obtain
a uniform standard degree by saturation.
-/

lemma degree (v : Venue UnitID) (B : Hy (Mail (ℝ → WaveFn)))
    (h : ∀ q : HSlot UnitID, v.Live q → ∃ d : ℕ, Ev (P1 d (B q.val))) :
    ∃ d : ℕ, ∀ q : HSlot UnitID, v.Live q → Ev (P1 d (B q.val)) := by
  have t (z : Hy (Games.Slot UnitID)) :
      ∃ d : ℕ, Ev (v.board.uses z.1 → P1 d (B z)) := by
    obtain ⟨q,e⟩ := HSlot.surj z
    by_cases l : Ev (v.board.uses z.1)
    · obtain ⟨d, hd⟩ := h q (by
        filter_upwards [l,e] with _ l e
        exact show v.board.uses q.val.1 from e ▸ l)
      refine ⟨d, ?_⟩
      filter_upwards [hd,e] with _ hd e _
      rw [e]
      exact hd
    · exact ⟨0, ev_imp.mpr (fun h => (l h).elim)⟩
  obtain ⟨d,hd⟩ := uniformize (fun d (z : Games.Slot UnitID) => v.board.uses z.1 → P1 d (B z))
    (.of_forall fun _ _ _ e h l => (h l).mono e) t
  exact ⟨d, fun q l => ev_imp.mp (hd.all q.val) l⟩

open Stab.Laser.Polar.Reef

lemma pin_face (φ : Film →ₗ[ℝ] View) {q : Inlet} {T b : ℝ} {g : Fabric} {ψb ψo : PhaseFn}
    {n d : ℕ} {c : Bool} {h : Duo Film} {v : Fin (d+1) → Duo WaveFn} {B : ℝ → WaveFn}
    (hm : Games.Face q T (φ (raise n h b c)) (Games.meanMove q n g ψb ψo b))
    (hp : P1 d B)
    (hv : ∀ j, Games.Face q T (φ (raise (n-1) (spin (v j)) b c))
      (waveMove (n-1) (B j.val) b)) :
    Games.Face q T
      (φ (raise n h b c + sweep (n-1) (fun j => spin (v j)) b c))
      (Games.pinMove q n g ψb ψo B b) := by
  have e : Games.pinMove q n g ψb ψo B b =
      Games.meanMove q n g ψb ψo b + waveMove (n-1) (B (Real.log b)) b := by
    simp [Games.pinMove, Games.meanMove, waveMove]
  rw [map_add, e]
  apply hm.add
  let L : WaveFn →ₗ[ℝ] View :=
    { toFun := fun u => waveMove (n-1) u b
      map_add' := by simp [waveMove, smul_add]
      map_smul' := fun _ _ => Prod.ext (smul_zero _).symm
        (Prod.ext (smul_zero _).symm (smul_comm _ _ _)) }
  change Games.Face _ _ _ (L _)
  rw [← pmix_eq hp, map_pmix, sweep, logmix, pmix_apply, map_pmix]
  exact Games.Face.sum fun j _ => (hv j).smul _

/-! ## Exterior pressure versus dust

Lane computation (`cross_lane`): in a relevant radiation packet,
use that we're in a single chamber core, then use the Bank cross-term
identity (Lorenz constraint on the first harmonics). `cross_off`:
aspect of the same computation that also works outside the lanes, for
amplitude vanishing at the given point.
-/

section
open Matrix WJ EAlg
open scoped Real

local notation "Cd" => ContDiffAt ℝ ∞

lemma theta_zero {v : WaveFn} {x} (hv : ∀ θ, Cd v (x, θ))
    (e : ∀ θ, v (x, θ) = 0) (θ) : dTheta v (x, θ) = 0 := by
  have h := dTheta_slice ((hv θ).differentiableAt (by decide))
  change HasDerivAt (fun t => v (x,t)) _ θ at h
  rw [show (fun t => v (x,t)) = fun _ => 0 from funext e] at h
  exact h.unique (hasDerivAt_const _ _)

lemma cross_zero {v : WaveFn} {y} (hv : ∀ θ, Cd v (y, θ))
    (e : ∀ θ, v (y, θ) = 0) (θ p ξ J) :
    Bank.qform.cross p ξ J (jFast v (y, θ)) = 0 := by
  have t := theta_zero (fun a => cd_dTheta (hv a) (by decide)) (theta_zero hv e) θ
  have mg : modGrad ξ (0 : Ten ℝ) = 0 := by
    funext i; exact smul_zero _
  simp only [QForm.cross_eq, QForm.fastBil_apply, jFast, t, theta_zero hv e, e,
    mg, Prod.mk_zero_zero, map_zero, _root_.zero_apply,
    smul_zero, sub_zero]
  simp [symb, boxJet]

variable {s : Site} {u v : WaveFn}

lemma cross_off {x} (hx : x ≠ 0)
    (hv : ∀ θ, Cd v (x, θ)) (e : ∀ θ, v (x, θ) = 0) :
    s.crossAvg u v x = 0 := by
  let c := chart x
  let y := getAt c x
  have he : putAt c y = x := chart_put hx
  have d (θ) : Cd (fun z : V 4 × ℝ => v (putAt c z.1, z.2)) (y, θ) :=
    (show Cd v (putAt c y, θ) from he.symm ▸ hv θ).comp (y, θ)
      (((contDiff_putAt c).comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)
  refine Eq.trans ?_ circleMean_zero
  unfold Site.crossAvg
  exact congrArg circleMean (funext fun θ => cross_zero d (fun t => he.symm ▸ e t) θ _ _ _)

lemma emit_smul (k : ℝ) (b : Ten ℝ) (ξ : V 4) :
    Reduced.emit b (k • ξ) = k^2 • Reduced.emit b ξ := by
  rw [Reduced.emit, Reduced.emit, sq, smul_vecMulVec, vecMulVec_smul,
    smul_smul, map_smul, mulVec_smul, smul_comm]

variable [Bank.API] (a : Station s) {c : Bool} {y : V 4} {i : UnitID}
include a

local notation "tone(" f ")" => cmul (s.mint.T c y) (firstHarmonic f (putAt c y))
local notation "k" => grad (s.carrier ∘ putAt c) y
local notation "B" => s.mint.base c y

lemma cross_lane {l} (hx : putAt c y ∈ s.exterior) (ho : s.way.On c i l y)
    (hout : s.way.Out c i l (y 0)) (hs : s.way.size i l < 10)
    (ha : i.age (y 0) < 1.5 * s.H i)
    (hu : ∀ θ, Cd u (putAt c y, θ))
    (hv : ∀ θ, Cd v (putAt c y, θ))
    (hp : Function.Periodic (fun θ => v (putAt c y, θ)) (2 * π))
    (eu : ∀ θ, u (putAt c y, θ) = carrier 1 (firstHarmonic u (putAt c y)) θ)
    (cu : lorOK B k tone(u)) (cv : lorOK B k tone(v))
    (Λ : ℝ) (e : intensity B tone(u) tone(v) = s.way.ζ i ^ 2 * Λ) :
    s.crossAvg u v (putAt c y) =
      -(s.mint.via c y *ᵥ (Λ • Reduced.emit B (s.way.k c y))) := by
  have hr : rad (sp y) < 0.11 := by
    obtain rfl := hout.1
    have h := a.geo.out_rad ho.has ho.small hout.2.le
    rwa [ho.eq] at h
  have ch : chart (putAt c y) = c :=
    chart_eq ⟨_, hr.le.trans (by norm_num), rfl⟩
  have hy := a.geo.on_field ho
  have hq := a.aperture_surround (a.beam_aperture le_rfl
    ((a.beam_iff hy).mpr ⟨hx, i, l, ho, hs, ha⟩))
  have h : s.mint.Here c y :=
    ⟨(a.effective ho.has).domain, hr.le.trans (by norm_num)⟩
  have d (θ) : ContDiffAt ℝ 2 (fun z : V 4 × ℝ => (putAt c z.1, z.2)) (y,θ) :=
    (((contDiff_putAt c).comp contDiff_fst).prodMk contDiff_snd).contDiffAt.of_le (by decide)
  have hcross :
      s.crossAvg u v (putAt c y) =
        (-intensity B tone(u) tone(v)) • (s.mint.via c y *ᵥ Reduced.emit B k) := by
    simp only [Site.crossAvg, project, ch, getAt_putAt]
    exact h.wave_cross (a.null hy hq) cu eu cv
      (fun θ => ((hu θ).of_le (by decide)).comp (y, θ) (d θ))
      (fun θ => ((hv θ).of_le (by decide)).comp (y, θ) (d θ)) hp
  rw [hcross, e, a.carrier_grad hy hq ho, emit_smul, mulVec_smul, mulVec_smul,
    neg_smul, smul_smul, mul_right_comm, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ (a.geo.ζ_pos ho.has).ne'), one_mul]

lemma cross_dust {d : Games.Gain} {v : Duo WaveFn} {Z : Mail Density}
    {f : Fabric} {b : Bool} (hf : Payload.Dust s c b Z f)
    (hr : Light.Radiates s c d Z v) (hu : Light.Circular s (s.lantern d))
    {x} (hx : x ∈ s.exterior)
    (h1 : ∀ θ, Cd (s.lantern d) (x, θ)) (h2 : ∀ θ, Cd (v b) (x, θ))
    (hp : Function.Periodic (fun θ => v b (x, θ)) (2 * π))
    (hl : x ∉ s.beam 10 → ∀ θ, v b (x, θ) = 0) :
    s.crossAvg (s.lantern d) (v b) x = -f x := by
  have hn := a.exterior_X hx
  by_cases packet : ∃ y j l, x = putAt c y ∧ s.way.On c j l y ∧
      s.way.Out c j l (y 0) ∧ s.way.size j l < 10
  · obtain ⟨z, j, l, rfl, ho, hout, hs⟩ := packet
    have hz := a.geo.on_field ho
    rw [hf.lane _ _ _ hx hs ho hout]
    by_cases ha : j.age (z 0) < 1.5 * s.H j
    · have h := hr.lane b _ _ _ hx ho hout hs ha
      exact cross_lane a hx ho hout hs ha h1 h2 hp (hu.1 _ hx)
        (hu.2 c _ hz hx).1 h.1 _ (h.2.trans (by simp only [mul_assoc]))
    · have zero : Replay.veil (j.slot + s.wait j) (z 0) = 0 := by
        apply Replay.veil_zero
        rw [Cyl.shift_add]
        have high := a.age_high ho.has
        unfold UnitID.age at ha
        unfold Site.H at ha high
        linarith only [ha, high]
      have off : putAt c z ∉ s.beam 10 := by
        intro hb
        obtain ⟨-, j', l', ho', -, ha'⟩ := (a.beam_iff hz).mp hb
        obtain rfl := (a.geo.unique ho ho').1
        exact ha ha'
      rw [cross_off hn h2 (hl off), zero]
      simp
  · have hf0 : f x = 0 := by_contra fun h => packet (hf.support x hx h)
    have hv0 (θ) : v b (x, θ) = 0 :=
      by_contra fun h => packet (hr.support b _ hx h)
    rw [cross_off hn h2 hv0, hf0, neg_zero]

end

/-! ## Reading at the edges

Our datum gives readings at interior diamonds, matching the current
sources on overlaps. Here are the message conversions we need in
exchanges with interiors. In particular, how to pay the mean
correction's contribution to phase on the overlap; and how to send
a solution of the through problem (tapes don't interfere).
-/

local notation "GainFn" => Games.Gain
local notation "Sources" => Duo View
local notation "People" => HSlot UnitID

structure Datum (w : Theater) (r : Ask) (d : Hy GainFn) (T : ℝ) (n : ℕ)
    (S : Hy Sources) (P : People → Hy View) : Prop extends Proper w r d where
  link : Linked w r
  range : Range Way.L T
  style : Style w r n S
  legible : Legible w r T S P

def target (S : Sources) : Duo Fabric := fun i => -(S i).1
def issue (S : Sources) : Duo PhaseFn := fun i => (S i).2.1
def swell (S : Sources) : Duo WaveFn := fun i => (S i).2.2

def travel (s : Site) (S : Sources) (g : Duo Fabric) : Duo PhaseFn :=
  fun i => issue S i + s.drift (g i)

def letter (s : Site) (g : Duo Fabric) : Mail Fabric :=
  fun q => s.way.liftU q.1 (g q.2)

section

variable {w : Theater} {r : Ask} {d : Hy GainFn} {T : ℝ} {n : ℕ}
    {S : Hy Sources} {P : People → Hy View}

local notation "hall" => venue w r

namespace Datum

variable (h : Datum w r d T n S P)
include h

lemma travel_slow [FocusAPI] {g : Hy (Duo Fabric)} (hg : Wide w r g) :
    Slow w r (travel w.site S g) :=
  h.style.phase.add (h.online.drift_slow hg.slow)

section

variable {q : People} (l : (venue w r).Live q)
include l
local notation "harbor" => Venue.harbor hall q.idx
local notation "inlet" => w.site.inlet q.idx
local notation "e" => w.site.way.liftSe q.idx
local notation "cv" => Inlet.c inlet

lemma phase {g : Hy (Duo Fabric)} {a} {ψ : Hy PhaseFn} :
    PhaseAt harbor T (P q) a (letter w.site g q.val) ψ ↔
      PhaseAt harbor T (0, e (travel w.site S g q.bit), 0) a 0 ψ := by
  have u : Ev (∀ z ∈ (inlet).overlap T ∩ (inlet).lane a 10, ∀ t,
      (t + (cv).h ((cv).φ a) (letter w.site g q.val) z = -(P q).2.1 z) ↔
      (t + (cv).h ((cv).φ a) 0 z = -(e (travel w.site S g q.bit) z))) := by
    filter_upwards [h.link.station, live_home l, h.legible q l] with _ s hi hf z hz t
    have hd := s.zoom_drift hi.1
      ((inlet).overlap_mono (top h.range) hz.1) ((inlet).lane_mono a (by norm_num) hz.2)
      (g q.bit)
    have hs : (P q).2.1 z = e (issue S q.bit) z := hf.phase ⟨hz.1, _, hz.2⟩
    have zero : (cv).h ((cv).φ a) 0 z = 0 := by simp [Cove.h, WJ.symb, WJ.boxJet]
    change _ + (cv).h _ (w.site.way.liftU q.idx (g q.bit)) _ = _ ↔ _
    rw [hs, hd, zero, add_zero, travel]
    simp only [Way.liftSe, Pi.add_apply, mul_add]
    rw [neg_add, ← sub_eq_add_neg, eq_sub_iff_add_eq]

  constructor
  · intro p
    refine ⟨p.regular, ?_⟩
    filter_upwards [u, p.eqn] with _ u p z hz using (u z hz _).mp (p z hz)
  · intro p
    refine ⟨p.regular, ?_⟩
    filter_upwards [u, p.eqn] with _ u p z hz using (u z hz _).mpr (p z hz)

local notation "fromWave" => (0, 0,
  w.site.way.span q.idx ^ 2 • w.site.way.liftV q.idx (swell S q.bit))

lemma driven {a} {ψ : Hy WaveFn} :
    WaveDriven harbor T n (P q) a ψ ↔ WaveDriven harbor T n fromWave a ψ := by
  constructor
  · intro p
    refine ⟨p.reg, ?_⟩
    filter_upwards [h.legible q l, p.eqn] with _ hf p z hz
    rw [p z hz, hf.wave hz.1]
    rfl
  · intro p
    refine ⟨p.reg, ?_⟩
    filter_upwards [h.legible q l, p.eqn] with _ hf p z hz
    rw [p z hz, hf.wave hz.1]
    rfl

end

lemma received [FieldAPI] [Bank.ZoomAPI] {f : Hy (Mail Fabric)}
    (hf : ∀ q : People, (hall).Live q →
      SendF ((hall).harbor q.idx) T (P q) (f q.val)) :
    Glued w r T (target S) f (glue w.site r.cue r.z (target S) f) := by
  refine h.link.glued h.range h.style.mean.neg fun q l =>
    ⟨(hf q l).regular, ?_⟩
  filter_upwards [(hf q l).edge, h.legible q l] with _ hf he z hz
  rw [hf z hz, he.mean hz]
  simp [display, Matrix.mulVec_neg, Way.liftR, Way.liftU]

omit h in
lemma case_zero {f : Hy (Mail Fabric)} (hz : Ev (S = 0))
    (hf : ∀ q : People, (hall).Live q → Ev (f q.val = 0)) :
    Glued w r T (target S) f 0 := by
  refine ⟨Wide.zero, ?_, fun q l => ?_⟩
  · filter_upwards [hz] with _ hz x _ b
    simp [hz, target]
  · filter_upwards [hf q l] with _ hf z _
    simp [Way.liftR, Way.liftU, hf]

lemma dispatch [LinkAPI] {g p j : Hy (Duo Fabric)} {β : Hy (Duo Cmd)} {f : Hy (Mail Fabric)}
    (hp : Glued w r T (target S) f p) (hg : Wide w r g) (hβ : Tape w r β) (hj : Tape w r j)
    (e : Ev (∀ b, w.site.Lin (g b) (β b) (j b) = p b))
    (q : People) (l : (hall).Live q) :
    SendG ((hall).harbor q.idx) T (f q.val) (letter w.site g q.val) := by
  refine ⟨LinkAPI.liftU h.toProper hg q.idx (live_home l) q.bit, ?_⟩
  filter_upwards [h.link.station, live_home l, hp.link q l, hg.sm, e,
    hβ.quiet, hj.quiet, h.online.diamond_reserve] with _ a hi hf hg e hβ hj reserve z hz
  have hz' := (w.site.inlet q.idx).c.diamond_mono (top h.range) hz
  have hx := a.zoom_diamond hi.1 (top h.range) hz
  have hu := w.site.diamond_X q.idx T hx
  have sub : w.site.diamond q.idx T ⊆ w.settle.reserve r.pin :=
    (w.site.diamond_mono q.idx h.range.2.le).trans (reserve _ hi.1 _)
  have hh := a.zoom_Lin hi.1 hz' (hg _ hu hu q.bit)
    (((a.open_diamond hi.1 (top h.range)).eventually_mem hx).mono (fun x hx => hβ x (sub hx) q.bit))
    (hj _ (sub hx) q.bit)
  rw [e] at hh
  exact hh.trans (hf hz)

end Datum

/-! ## Single-row views -/

def knobPart (k : ℂ) (b : Bool) : ℝ := if b then k.im else k.re

def stillRow (g : Duo Fabric) (p : Duo PhaseFn) (β : Duo Cmd) (j : Duo Fabric)
    (k : ℂ) : Duo Film :=
  fun b => Film.mk (g b) (p b) 0 (β b) (j b) (knobPart k b)

section

variable (s : Site) (i : UnitID) (b : Bool) (a : ℝ)
local notation "u" => s.inlet i

lemma mean_face {g j : Duo Fabric} {β : Duo Cmd} {p : Duo PhaseFn}
    {k : ℂ} {ψb ψo : PhaseFn}
    (hp : EqOn (s.way.liftPhi i (p b)) (combine u ψb ψo) ((u).aperture T)) :
    Games.Face u T
      (s.eView i (raise n (stillRow g p β j k) a b))
      (Games.meanMove u n (s.way.liftU i (g b)) ψb ψo a) := by
  rw [raise, Pi.smul_apply, map_smul, s.eView_apply, stillRow, Film.g_mk, Film.p_mk, Film.v_mk]
  refine ⟨fun _ _ => rfl, fun _ hx => congrArg (a^n • ·) (hp hx), ?_⟩
  intro z _
  change a^n • s.way.liftV i 0 z = 0
  simp [Way.liftV]

lemma wave_face {v : Duo WaveFn} {B : WaveFn}
    (e : EqOn (s.way.liftV i (v b)) B (Prod.fst ⁻¹' (u).overlap T)) :
    Games.Face u T
      (s.eView i (raise n (spin v) a b))
      (waveMove n B a) := by
  rw [raise, Pi.smul_apply, map_smul, s.eView_apply]
  refine ⟨?_, ?_, fun _ hz => congrArg (a^n • ·) (e hz)⟩
  · intro x _
    change a^n • s.way.liftU i 0 x = 0
    simp [Way.liftU]
  · intro x _
    change a^n • (0 : ℝ) = 0
    exact smul_zero _

end

lemma still {g j : Hy (Duo Fabric)} {p : Hy (Duo PhaseFn)}
    {β : Hy (Duo Cmd)} {k : Hy ℂ} {ψb ψo : Hy (Mail PhaseFn)}
    (hg : Wide w r g) (hj : Tape w r j) (hβ : Tape w r β)
    (hk : ‖k‖ ≲[w.scale.sub] 1)
    (pin : r.pin → Ev (β = 0) ∧ Faint w r j)
    (free : ¬r.pin → Ev (k = 0))
    (h : Light.PhaseReply w r T (travel w.site S g) ψb ψo p) :
    FocusRow w r S (stillRow g p β j k) := by
  refine ⟨⟨hg.slow, h.phase, hβ, hj, ?_, fun l => (pin l).1.mono fun e => congrFun e,
    fun l => (pin l).2, ?_⟩, .of_forall fun _ => rfl, ?_⟩
  · exact knob_bound_iff.mp hk
  · intro l
    filter_upwards [free l] with _ e b
    cases b <;> rw [e] <;> rfl
  · filter_upwards [h.solve] with _ s i x hx
    change w.site.D (p i) x + _ = _
    rw [s i x hx]
    rw [travel, Pi.add_apply, neg_add]
    exact neg_add_cancel_right _ _

end

/-! ## Exterior scripts

Note dependence only on low data in `script`, not on the
theater's anchor or gain.
-/

structure Machine where
  hand : Site → Cue → ℂ → Light.Hand
  rim : Rim.Player

def cast (M : Machine) (s : Site) (c : Cue) (n : ℕ)
    (bg : ℝ → Film) (x : ℝ → Duo Film) (ℓ : ℝ) : Duo WaveFn :=
  if c.pin then 0 else M.rim.cast s c n bg x ℓ

def script (M : Machine) : Actor := fun t c z _ n _ bg x ℓ S =>
  let s := t.site
  let h := M.hand s c z
  let brim := cast M s c n bg x ℓ
  let rise := fun f => M.rim.rise t c z n bg x ℓ (glue s c z (target S) f)
  { freeG f := letter s (rise f).1
    free f ψb ψo :=
      let g := rise f
      let p := h.phase (travel s S g.1) ψb ψo
      raise n (stillRow g.1 p g.2.1 g.2.2 0)
    driveBack := h.launch (swell S) brim
    drive B := raise n (spin (h.drive (swell S) brim B))
    serve B := raise n (spin (h.serve B))
    idle := 0 }

section

variable (M : Machine) (w : Theater) (r : Ask) (d : Hy GainFn) (T : ℝ) (n : ℕ)
    (bg : Hist Film) (x : Hist (Duo Film)) (ℓ : ℝ) (S : Hy Sources)
    (P : People → Hy View)

structure Sample (s : Stage) : Prop extends Datum w r d T n S P where
  lead : Light.Leading w d
  light : Light.Wins w r d (M.hand w.site r.cue r.z)
  low : 2 ≤ n
  play : ¬r.pin → Rim.Play M.rim w r bg x
  ready : Ready w r d n s bg x
  test : Optic.special r n → s = .a → Ev (S = 0)

def Success (m : Games.Mode) : Prop :=
  EActs (venue w r) T n m (w.site.seed d) (Optic.special r n)
    (Optic.exchange w r n) P
    (script M w.settle r.cue r.z T n .a bg x ℓ S)
    (fun δ U =>
      Ticket w r d n bg x ℓ S m δ ∧
      ∀ q : People, (venue w r).Live q →
        Games.Seen ((venue w r).harbor q.idx) T
          (fun b => w.site.eView q.idx (δ b q.bit)) (U q))

namespace Sample

variable {M w r d T n bg x S P} {s : Stage}

lemma idle : Success M w r d T n bg x ℓ S P .idle :=
  ⟨.of_forall rfl, fun _ _ => Games.Seen.of_ev (.of_forall fun _ => map_zero _)⟩

lemma serve (h : Sample M w r d T n bg x S P s) :
    Success M w r d T n bg x ℓ S P .serve := by
  intro B hB
  have t := h.light.serve h.range hB
  refine ⟨⟨_, ⟨t.wave, ?_, ?_⟩, .of_forall rfl⟩, fun q l => ?_⟩
  · filter_upwards [t.solve] with _ e i y hy θ
    rw [e i _ hy]
    exact neg_zero
  · filter_upwards [t.launch] with _ e i y hy θ using e i _ hy
  · filter_upwards [t.edge q l] with _ e b _
    exact wave_face w.site q.idx q.bit b e

local notation "brim" => cast M w.site r.cue n bg x ℓ

lemma drive (h : Sample M w r d T n bg x S P .b) (hn : 3 ≤ n) :
    Success M w r d T n bg x ℓ S P .drive := by
  have hw : Wave w r n brim := by
    by_cases hp : r.pin
    · simpa only [cast, ite_eq_left hp] using Wave.zero
    · simpa only [cast, ite_eq_right hp] using
        ((h.play hp).cast hn (h.ready.rim hp) ℓ).1
  have hs : Wave w r n (swell S) := h.style.wave
  refine ⟨fun q l => (h.driven l).mpr (h.light.launch h.range hs hw q l), ?_⟩
  intro B hB
  have t := h.light.drive h.range hs hw (fun q l => (h.driven l).mp (hB q l))
  refine ⟨⟨_, ⟨t.wave, ?_, fun hp => ?_⟩, .of_forall rfl⟩, fun q l => ?_⟩
  · filter_upwards [t.solve] with _ s i y hy θ using s i _ hy
  · apply ((h.play hp).cast hn (h.ready.rim hp) ℓ).2
    filter_upwards [t.launch] with _ e i y hy θ
    exact (e i _ hy).trans (by rw [cast, ite_eq_right hp])
  · filter_upwards [t.edge q l] with _ e b _
    exact wave_face w.site q.idx q.bit b e

lemma free [FocusAPI] [LinkAPI] [FieldAPI] [Bank.ZoomAPI]
    (h : Sample M w r d T n bg x S P .a)
    (hp : ¬r.pin) (hn : Even n) :
    Success M w r d T n bg x ℓ S P .free := by
  intro f hf
  have sent := h.received hf
  obtain ⟨g, β, j, e, rim⟩ :=
    (h.play hp).rise h.low hn (h.ready.rim hp) ℓ _ sent.wide
  refine ⟨h.dispatch sent g β j e, ?_⟩
  intro ψb ψo hb ho
  have t := h.light.phase h.range (h.travel_slow g)
    (fun _ q l => (h.phase l).mp (hb q l)) (fun l => (hp l).elim)
    (fun q l => (h.phase l).mp (ho q l))
  have focus := still (k := 0) g j β (by simp only [norm_zero]; exact .zero)
    (fun l => (hp l).elim) (fun _ => .of_forall rfl) t
  refine ⟨⟨_, ⟨focus, ?_, rim⟩, .of_forall rfl⟩, fun q l => ?_⟩
  · filter_upwards [e, sent.exterior] with _ e u i y hy
    exact (congrFun (e i) y).trans (u y hy i)
  · filter_upwards [t.edge q l] with _ t b _
    exact mean_face w.site q.idx q.bit b t

/-! ## The feedback exchange

Here we can play nondeterministically. First the request; then the
payoff for an interpolation sample of a wave message after an
exchange (`pin_row`); then putting the exchange together.
-/

section

open Payload

variable {j : Job} (h : Sample M w (.reply j) d T n bg x S P .a)
    (hp : j.pin) (hn : Even n) {f : Hy (Mail Fabric)}
include h hp

local notation "r₀" => Ask.reply j
local notation "pureCase" => (j.Special ∧ n = 4)
local notation "goal" => ite (n = 4) j.goal (0 : ℂ)
local notation "hand" => M.hand w.site (Ask.cue r₀) (Ask.z r₀)
local notation "start" => Light.Hand.read hand (issue S)

lemma request [FieldAPI] [Bank.ZoomAPI]
    (hf : ∀ q : People, (venue w r₀).Live q →
      SendF ((venue w r₀).harbor q.idx) T (P q) (f q.val))
    (hz : pureCase → ∀ q : People, (venue w r₀).Live q → Ev (f q.val = 0)) :
    ∃ p : Hy (Duo Fabric), Glued w r₀ T (target S) f p ∧
      Request w j pureCase T f p start goal := by
  obtain ⟨p, hg, ht⟩ : ∃ p : Hy (Duo Fabric), Glued w r₀ T (target S) f p ∧
      (pureCase → Ev (p = 0)) := by
    by_cases l : pureCase
    · exact ⟨_, Datum.case_zero (h.test l rfl) (hz l), fun _ => .of_forall rfl⟩
    · exact ⟨_, h.received hf, fun s => (l s).elim⟩
  have hs : Slow w r₀ (issue S) := h.style.phase
  refine ⟨p, hg, hg.wide, hg.link, ?_, ?_, ?_, ?_⟩
  · intro q l y hy
    apply (h.light.inbox hp h.range hs q l).regular
    filter_upwards [hy] with _ hy
    exact ⟨hy.1, (w.site.inlet q.idx).lane_mono _ (by norm_num) hy.2⟩
  · filter_upwards [(h.valid j rfl).goal] with _ v
    split
    · exact v
    · simp
  · intro l
    filter_upwards [ht l, l.1.2] with _ t u
    exact ⟨t, (ite_eq_left l.2).trans u.2⟩
  · intro l q _
    refine (h.light.zero hp hs ?_).mono fun e => congrFun e _
    filter_upwards [h.test l rfl] with _ e y _ b
    simp [issue, e]

include hn
variable [Bank.API]

lemma pin_row
    {p g τ : Hy (Duo Fabric)} {k : Hy ℂ} {Z : Hy (Mail Density)}
    {ψb ψo : Hy (Mail PhaseFn)} {u : Hy (Duo PhaseFn)}
    {A : Hy (Mail WaveFn)} {v : Hy (Duo WaveFn)}
    (hg : Glued w r₀ T (target S) f p)
    (hr : Return w j pureCase p goal g τ k Z)
    (phase : Light.PhaseReply w r₀ T (travel w.site S g) ψb ψo u)
    (hv : Light.WaveReply w r₀ T 1 0 0 A v)
    (rad : Ev (Light.Radiates w.site j.side d Z v)) :
    PinRow w r₀ d n S (stillRow g u 0 τ k) v := by
  have ft := still hr.wide hr.tape Tape.zero hr.size
    (fun _ => ⟨.of_forall rfl, hr.negl⟩) (fun l => (l hp).elim) phase
  obtain ⟨m, hm⟩ := hv.wave.music
  refine ⟨ft, ⟨hv.wave.toRoll, m, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hodd : Odd (n - 1) := by
      have low := h.low
      rw [Nat.even_iff] at hn
      rw [Nat.odd_iff]
      omega
    filter_upwards [hm] with _ hm y hy b
    exact (hm y hy b).of_pow_eq (by rw [pow_one, hodd.neg_one_pow])
  · filter_upwards [hv.solve] with _ e i y hy θ
    exact (e i _ hy).trans neg_zero
  · filter_upwards [h.link.station, hg.exterior, hr.exterior, rad,
      h.lead.circular, h.lead.wave.sm, hv.wave.sm, hv.wave.lane 10 (by norm_num), hm]
      with _ a hp dust rad c s t lane hm b y hy
    have ny := a.exterior_X hy
    rw [cross_dust a (dust b) rad c hy (s y hy ny b) (t y hy ny b)
      (hm y hy b).trig.periodic (fun hn => (lane y hy hn).self_of_nhds b)]
    simp only [Pi.sub_apply]
    rw [sub_right_comm _ (p b y), neg_sub, ← add_sub_assoc]
    rw [add_comm _ (p b y)]
    exact (add_sub_cancel_right ..).trans (hp y hy b)
  · rintro _ ⟨⟩; exact hr.obs
  · rintro _ ⟨⟩; exact hr.inactive
  · rintro _ ⟨⟩ l e; exact hr.test ⟨l, e⟩

lemma pin [FocusAPI] [FieldAPI] [Bank.ZoomAPI] :
    Success M w r₀ d T n bg x ℓ S P .pin := by
  intro f hf hz
  obtain ⟨p, hg, req⟩ := h.request hp hf hz
  refine ⟨p, start, goal, req, ?_⟩
  intro g τ k Z hr
  let e : Hy (Duo PhaseFn) := travel w.site S g
  let ψb : Hy (Mail PhaseFn) := (hand).read e
  have he := h.travel_slow hr.wide
  refine ⟨ψb, h.light.pays hp rfl h.style.phase he hr.wide
    (.of_forall fun _ _ _ => rfl), fun _ => ⟨?_, ?_⟩⟩
  · exact fun q l => (h.phase l).mpr (h.light.inbox hp h.range he q l)
  intro ψo B ho emits
  let u : Hy (Duo PhaseFn) := (hand).phase e ψb ψo
  have phase : Light.PhaseReply w r₀ T e ψb ψo u :=
    h.light.phase h.range he (fun l => (l hp).elim) (fun _ => .of_forall rfl)
      (fun q l => (h.phase l).mp (ho q l))
  obtain ⟨m, poly⟩ := degree (venue w r₀) B fun q l => (emits q l).poly
  let A (a : Fin (m+1)) : Hy (Mail WaveFn) := fun q => B q a.val
  let v (a : Fin (m+1)) : Hy (Duo WaveFn) := (hand).serve (A a)
  have send a : Light.Send w r₀ T 1 (A a) := fun q l => (emits q l).wave _
  have wave a : Light.WaveReply w r₀ T 1 0 0 (A a) (v a) :=
    h.light.serve h.range (send a)
  let row : Hy (Duo Film) := stillRow g u 0 τ k
  refine ⟨raise n row + sweep (n-1) (fun a => spin (v a)),
    ⟨row, m, v, ?_, .of_forall rfl⟩, ?_⟩
  · exact fun a => h.pin_row hp hn hg hr phase (wave a)
      (h.light.radiates hp h.range (send a)
        ⟨hr.repeats, fun q l => (emits q l).pressure _⟩)
  · intro q l
    filter_upwards [poly q l, phase.edge q l,
      eventually_all.mpr fun a => (wave a).edge q l] with _ poly phase wave b _
    exact pin_face _ (mean_face w.site q.idx q.bit b phase) poly
      (fun a => wave_face w.site q.idx q.bit b (wave a))

end

lemma pin_iff : r.kind = .pin ↔ r.pin := by
  cases r
  · exact iff_of_false (by decide) (by decide)
  · simp [Ask.kind, Ask.pin, Ask.cue]

lemma success [FocusAPI] [LinkAPI] [FieldAPI] [Bank.ZoomAPI] [Bank.API]
    (h : Sample M w r d T n bg x S P s) :
    Success M w r d T n bg x ℓ S P (Games.mode r.kind n s) := by
  cases s with
  | a =>
    rw [Games.mode]
    split_ifs with even pin
    · replace pin := pin_iff.mp pin
      cases r with
      | run => contradiction
      | reply j => exact h.pin ℓ pin even
    · exact h.free ℓ (pin ∘ pin_iff.mpr) even
    · exact idle ℓ
  | b =>
    rw [Games.mode]
    split
    · exact idle ℓ
    · exact h.drive ℓ (by have := h.low; omega)
  | c =>
    rw [Games.mode]
    split
    · exact idle ℓ
    · exact h.serve ℓ

end Sample
end

public theorem makePortray [FieldAPI] [SightAPI] [FocusAPI]
    [Bank.API] [Bank.ZoomAPI] [Bank.SpotAPI]
    [LinkAPI] [Light.API] [Rim.ProcessorAPI] :
    PortrayAPI := by
  obtain ⟨l, hl⟩ := Light.API.player
  obtain ⟨p, hp⟩ := Rim.ProcessorAPI.plays
  refine ⟨script ⟨l, p⟩, ?_⟩
  intro w r d T n s bg x ℓ S P hr range low _ ready style legible test
  have h : Sample ⟨l, p⟩ w r d T n bg x S P s :=
    ⟨⟨hr, linked hr, range, style, legible⟩,
      Light.API.leading hr.online hr.limited, hl _ _ _ hr,
      low, fun free => hp hr free ready.form, ready, test⟩
  exact h.success ℓ

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Portray.makePortray

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Portray
