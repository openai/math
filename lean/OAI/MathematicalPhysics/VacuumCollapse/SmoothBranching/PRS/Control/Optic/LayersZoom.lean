module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Plain.LayersCompare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSpot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Ports
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismFocus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasPadding
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.PrismAlgebra

/-!
# Reading layers in the zooms

The diamond radar reads the exterior coefficients, transformed with
the exact acceleration and eikonal links of `Bank.ZoomAPI`.

Only those phases on the aperture have to agree. Off the aperture
the actual exterior phase inputs still transport the equation correctly
and changing the zoom phase arguments does not affect the deleted wave
equation, since there is no wave amplitude jet there.

Also final assembly of `LayerAPI` and `Plain.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK WJ EAlg
open Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed
open scoped ContDiff Topology

sb_fix_matrix

local notation "X4" => V 4
local notation "Cd" => ContDiffAt ℝ ∞

open Games
open scoped Matrix

/-! ## Ordinary zoom links -/

structure Lit (s : Site) (i : UnitID) (T : ℝ) (z : X4) : Prop where
  overlap : z ∈ (s.inlet i).overlap T
  laws : s.way.ZoomLaws s.T i z
  look : Look s i.origin (s.way.blow i z)
  carrier_cd : Cd s.carrier (s.way.here i z)
  aperture (ha : z ∈ (s.inlet i).aperture T) : s.way.here i z ∈ s.aperture
  carrier (ha : z ∈ (s.inlet i).aperture T) :
    (s.inlet i).c.φ (Games.leg (s.inlet i) z) =ᶠ[𝓝 z] s.way.liftPhi i s.carrier
  young (ha : z ∈ (s.inlet i).aperture T) : s.way.here i z ∈ s.young
  dark (ha : z ∉ (s.inlet i).aperture T) : s.way.here i z ∉ s.beam 1

def Film.Untaped (u : Film) (x : X4) : Prop :=
  u.β =ᶠ[𝓝 x] 0 ∧ u.j x = 0

section

variable [Bank.API] {u : Film} {c : Bool} {y : X4}

lemma Film.Untaped.quiet (h : u.Untaped (putAt c y)) :
    Bank.dp c u.β (-u.j) y = Bank.dp c 0 0 y :=
  Bank.dp_congr h.1 (by simp [h.2])

lemma Film.Untaped.args (h : u.Untaped (putAt c y)) (s : Site) (b θ : ℝ) :
    u.args s c b (y, θ) = s.mint.args c (b^4) u.g (s.carrier + u.p) u.v 0 0 (y, θ) := by
  simp only [Film.args, Bank.Mint.args, Bank.Mint.param, h.quiet]

lemma Film.Untaped.dargs (h : u.Untaped (putAt c y)) (θ : ℝ) :
    u.dargs c (y, θ) = Bank.dargs c u.g u.p u.v 0 0 (y, θ) := by
  simp only [Film.dargs, Bank.dargs, h.quiet]

end

private abbrev Args := QForm.Args Reduced.Param SymIx

open Classical in
private def mask (P : Prop) (j : Args) : Args :=
  (j.1, if P then j.2.1 else 0, j.2.2)

private lemma mask_Del {P : Prop} {j : Args} (e : ¬P → j.2.2 = 0) :
    Reduced.qform.Del (mask P j) = Reduced.qform.Del j := by
  rcases j with ⟨⟨p, j⟩, ξ, v⟩
  simp only [mask]
  split
  · rfl
  · rename_i hn
    rw [show v = 0 from e hn, QForm.Del_no_amp, QForm.Del_no_amp]

private lemma mask_dDel {P : Prop} {j j' : Args}
    (e : ¬P → j.2.2 = 0) (e' : ¬P → j'.2.2 = 0)
    (g : Reduced.Good j.1.2.2.1.1) :
    Reduced.qform.dDel (mask P j) (mask P j') = Reduced.qform.dDel j j' := by
  rcases j with ⟨⟨p, j⟩, ξ, v⟩
  rcases j' with ⟨⟨p', j'⟩, ξ', v'⟩
  simp only [mask]
  split
  · rfl
  · rename_i hn
    rw [show v = 0 from e hn, show v' = 0 from e' hn, QForm.dDel_no_amp, QForm.dDel_no_amp] <;>
      exact Reduced.qform_smooth g

def transmit (s : Site) (i : UnitID) (z : X4) : Ten ℝ →L[ℝ] Ten ℝ :=
  s.way.span i ^ 2 • mulVecB (s.way.link i z)

namespace Lit

variable {s : Site} {i : UnitID} {T : ℝ} {z : X4} (h : Lit s i T z)

local notation "I" => s.inlet i
local notation "A" => z ∈ Polar.Reef.Inlet.aperture (I) T
local notation "X" => s.way.here i z
local notation "Y" => s.way.blow i z
local notation "c" => i.origin
local notation "V₀" => s.eView i
local notation "F" => Games.full (I) (Games.leg (I) z)
local notation "P" => s.way.zoomParam s.T i z

include h

lemma jCov_full (ha : A) (u : Film) :
    jCov (F (V₀ u)).2.1 z = jCov (s.way.liftPhi i (s.carrier + u.p)) z :=
  jCov_congr ((h.carrier ha).add (EventuallyEq.refl _ (s.way.liftPhi i u.p)))

private lemma masked (p : ℝ) (u : Film) (θ : ℝ) :
    Games.waveArgs I T p P (F (V₀ u)) (z, θ) =
      mask A (s.way.zoomArgs s.T i p u.g (s.carrier + u.p) u.v (z, θ)) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp only [Games.waveArgs, mask, Way.zoomArgs]
  split
  · exact h.jCov_full ‹_› u
  · rfl

lemma phaseJet (ha : A) (u : Film) :
    Key.phaseJet (F (V₀ u)) z =
      (s.way.fullU i u.g z, grad (s.way.liftPhi i (s.carrier + u.p)) z) :=
  Prod.ext rfl (congrArg Prod.fst (h.jCov_full ha u))

lemma fast {v : WaveFn} (hv : ∀ᶠ y in 𝓝 X, ∀ θ, v (y, θ) = 0) (θ : ℝ) :
    jFast (s.way.liftV i v) (z, θ) = 0 := by
  refine (jFast_congr ?_).trans (jFast_zero _)
  filter_upwards [continuousAt_fst.eventually (h.laws.here_cd.continuousAt.eventually hv)]
    with _ e
  simp [Way.liftV, e]

/-- Conditions for transporting a history value. -/
structure Tests (s : Site) (i : UnitID) (T : ℝ) (z : X4) (u : Film) (b θ : ℝ) : Prop where
  clean : u.Clean (s.way.here i z) θ
  free : u.Untaped (s.way.here i z)
  good : s.mint.Open i.origin (b^4) u.g u.v (s.way.blow i z) θ
  fast : z ∉ (s.inlet i).aperture T → jFast (s.way.liftV i u.v) (z, θ) = 0

variable {u v : Film} {b θ : ℝ}

lemma regular (hu : Tests s i T z u b θ) :
    Bank.Regular u.g (s.carrier + u.p) u.v 0 X θ :=
  ⟨hu.clean.g, h.carrier_cd.add hu.clean.p, hu.clean.v, contDiffAt_const⟩

variable [Bank.API]

lemma modulate (hu : Tests s i T z u b θ) :
    Reduced.qform.Del (Games.waveArgs I T (b^4) P (F (V₀ u)) (z, θ)) =
      transmit s i z (Bank.qform.Del (u.args s c b (Y, θ))) ∧
    (A → eik (Key.phaseJet (F (V₀ u)) z) =
      s.way.span i ^ 2 * Bank.Eik (u.args s c b (Y, θ))) := by
  obtain ⟨w, p⟩ := h.laws.modulated (h.regular hu) hu.good
  rw [Film.Untaped.args hu.free]
  constructor
  · rw [h.masked, mask_Del]
    · exact w
    · exact hu.fast
  · intro ha
    rw [h.phaseJet ha]
    exact p

lemma dmodulate (hu : Tests s i T z u b θ) (hv : Tests s i T z v b θ) :
    Reduced.qform.dDel (Games.waveArgs I T (b^4) P (F (V₀ u)) (z, θ))
        (Games.waveArgs I T 0 0 (V₀ v) (z, θ)) =
      transmit s i z (Bank.qform.dDel (u.args s c b (Y, θ)) (v.dargs c (Y, θ))) ∧
    (A → dEik (Key.phaseJet (F (V₀ u)) z) (Key.phaseJet (V₀ v) z) =
      s.way.span i ^ 2 * Bank.dEik (u.args s c b (Y, θ)) (v.dargs c (Y, θ))) := by
  have r : Bank.Regular v.g v.p v.v 0 X θ :=
    ⟨hv.clean.g, hv.clean.p, hv.clean.v, contDiffAt_const⟩
  obtain ⟨w, p⟩ := h.laws.dmodulated (h.regular hu) hu.good r
  rw [Film.Untaped.args hu.free, Film.Untaped.dargs hv.free]
  constructor
  · have e : Games.waveArgs I T 0 0 (V₀ v) (z, θ) =
        mask A (s.way.incArgs i v.g v.p v.v (z, θ)) := rfl
    rw [h.masked, e, mask_dDel]
    · exact w
    · exact hu.fast
    · exact hv.fast
    · exact h.laws.fullU_good hu.good.1
  · intro ha
    rw [h.phaseJet ha]
    exact p

end Lit

/-! ## Applying the links to layers -/

namespace Shot

structure Feed (q : Shot) (n : ℕ) (k : Kind) (f : MeanFn) (i : UnitID) (j : Bool)
    (T : ℝ) (z : X4) : Prop extends Lit q.site i T z where
  captures : q.Captured n
  kind : k = .nonlinear ↔ ¬ q.linear
  force : f z = transmit q.site i z (q.force j (q.site.way.here i z))
  post (a : ℂ) : q.post a j (q.site.way.here i z) = 0
  back (b : ℝ) : (q.bg b).Untaped (q.site.way.here i z)
  active (b : ℝ) : (q.u b j).Untaped (q.site.way.here i z)

variable {q : Shot} {n : ℕ} {k : Kind} {f : MeanFn} {i : UnitID} {j : Bool} {T : ℝ} {z : X4}

local notation "I" => q.site.inlet i
local notation "A" => z ∈ Polar.Reef.Inlet.aperture (I) T
local notation "X" => q.site.way.here i z
local notation "Y" => q.site.way.blow i z
local notation "c" => i.origin
local notation "S" => q.site.way.span i ^ 2
local notation "bg" => (fun b => q.site.eView i (q.bg b))
local notation "u" => (fun b => q.site.eView i (q.u b j))
local notation "L₀" => transmit q.site i z
local notation "R" => Games.reading I T k f n bg u
local notation "D" => (fun ℓ => display q.site i (q.src n ℓ j))

namespace Feed

variable (h : q.Feed n k f i j T z)
include h

lemma mem : X ∈ q.site.exterior := h.look.mem

lemma hush (ha : ¬ A) : q.Hush X := h.captures.hush h.mem (h.dark ha)

lemma fresh : q.Fresh X := by
  by_cases ha : A
  · exact .inl (h.young ha)
  · exact .inr (h.hush ha)

lemma power (b : ℝ) : L₀ ((b^4 • q.force + q.post (knob (q.u b))) j X) = b^4 • f z := by
  simp only [Pi.add_apply, Pi.smul_apply, h.post, add_zero, map_smul, h.force]

variable [Bank.API]

lemma tests (θ : ℝ) :
    ∀ᶠ b in 𝓝[≠] 0, Lit.Tests q.site i T z (q.bg b) b θ ∧
      Lit.Tests q.site i T z (q.u b j) b θ := by
  have a := h.captures.back
  have d := h.captures.active j
  have hy := h.captures.here h.look
  filter_upwards [a.aired hy θ, d.aired hy θ] with b ha hd
  refine ⟨⟨a.clean h.mem θ b, h.back b, ha, fun m => h.fast ?_ θ⟩,
    ⟨d.clean h.mem θ b, h.active b, hd, fun m => h.fast ?_ θ⟩⟩
  · filter_upwards [h.hush m] with _ e t using (e b j t).2
  · filter_upwards [h.hush m] with _ e t using (e b j t).1

lemma commute (θ : ℝ) :
    ∀ᶠ b in 𝓝[≠] 0, Games.waveDefect I T k f b (bg b) (u b) (z, θ) =
        L₀ (q.W c j b (Y, θ)) ∧
      (A → Games.phaseDefect I k (bg b) (u b) z = S * q.P c j b Y) := by
  filter_upwards [h.tests θ] with b ht
  rw [W, Head.wave, q.P_eq _ _ _ _ θ]
  by_cases m : q.linear
  · have mk : k ≠ .nonlinear := fun e => h.kind.mp e m
    simp only [ite_eq_left m, Games.waveDefect, Games.phaseDefect, ite_eq_right mk]
    obtain ⟨w, p⟩ := h.dmodulate ht.1 ht.2
    refine ⟨?_, p⟩
    rw [map_sub, show putAt c (Y, θ).1 = X from rfl, h.power]
    exact congrArg (· - _) w
  · simp only [ite_eq_right m, Games.waveDefect, Games.phaseDefect, ite_eq_left (h.kind.mpr m)]
    exact h.modulate ht.2

lemma phase (ha : A) (ℓ : ℝ) : (R ℓ).2.1 z = (D ℓ).2.1 z := by
  change _ = S * (q.src n ℓ j).2.1 X
  rw [phase_src h.mem]
  have t := h.captures.phase j c Y h.look (h.aperture ha)
  apply Games.reading_phase («c» := fun ℓ => S * q.pc n ℓ j X) ha
  refine (t.clm (S • ContinuousLinearMap.id ℝ ℝ)).congr ?_
  filter_upwards [h.commute 0] with _ e using (e.2 ha).symm

lemma wave (ℓ : ℝ) :
    (R ℓ).1 z = (D ℓ).1 z ∧ ∀ θ, (R ℓ).2.2 (z, θ) = (D ℓ).2.2 (z, θ) := by
  obtain ⟨d, hd⟩ := h.captures.score
  have tr θ : Trace n (fun b => Games.waveDefect I T k f b (bg b) (u b) (z, θ))
      (fun ℓ => L₀ (q.wc n ℓ j (X, θ))) := by
    refine ((h.captures.wave j c Y h.look h.fresh θ).clm L₀).congr ?_
    filter_upwards [h.commute θ] with _ e using e.1.symm
  have read := Games.reading_wave h.overlap tr ℓ
  rw [circleMean_clm _ ((hd j X h.mem).trig ℓ).continuous, ← hd.mean_eq h.mem] at read
  refine ⟨read.1, fun θ => (read.2 θ).trans ?_⟩
  rw [← map_sub, ← wave_src h.mem]
  rfl

end Feed

lemma face [Bank.API] (h : ∀ z ∈ (I).overlap T, q.Feed n k f i j T z) (ℓ : ℝ) :
    Games.Face I T (R ℓ) (D ℓ) :=
  ⟨fun z hz => ((h z hz).wave ℓ).1, fun z ha => (h z ha.1).phase ha ℓ,
    fun _ hz => ((h _ hz).wave ℓ).2 _⟩

end Shot

/-- Every overlap is lit; it is contained in each reserve. -/
def LitSettle (s : Settle) (T : ℝ) : Prop :=
  ∀ i, s.site.has i → ∀ z ∈ (s.site.inlet i).overlap T,
    Lit s.site i T z ∧ ∀ p, s.reserve p ∈ 𝓝 (s.site.way.here i z)

lemma untaped {u : Film} {x : X4} {A : Set X4} (hx : A ∈ 𝓝 x)
    (h : ∀ y ∈ A, u.β y = 0 ∧ u.j y = 0) : u.Untaped x :=
  ⟨mem_of_superset hx (fun _ hy => (h _ hy).1), (h x (mem_of_mem_nhds hx)).2⟩

section

variable {w : Theater} {r : Ask} {bg : Hist Film} {u : Hist (Duo Film)}
  {n : ℕ} {T : ℝ}

private lemma legible_kind (r : Ask) : r.kind = .nonlinear ↔ ¬ r.linear := by
  cases r
  · change _ ↔ ¬ false = true
    simp [Ask.kind]
  · change _ ↔ ¬ true = true
    rw [Ask.kind]
    split <;> simp

private lemma legible_force (q : Games.HSlot UnitID) :
    Ev (∀ z, force w r q.val z =
      transmit w.site q.idx z (r.f q.bit (w.site.way.here q.idx z))) := by
  cases r
  · exact Ev.of_forall fun z => (map_zero _).symm
  · exact Ev.of_forall fun _ => rfl

lemma Sharp.legible [Bank.API] [Bank.SafeAPI] [FieldAPI] (e : Sharp w r bg u n)
    (g : Ev (LitSettle w.settle T)) (ℓ : ℝ) :
    Legible w r T (source w r n bg u ℓ) (screen w r T n bg u ℓ) := by
  intro q hq
  change Ev (r.cue.uses w.site q.idx) at hq
  filter_upwards [g, hq, e.captured, e.columns, e.back.reserve_quiet, e.active.reserve_quiet,
    legible_force (w := w) (r := r) q] with _ g hq shot post back active f
  refine Shot.face (q := Optic.shot w r bg u) ?_ ℓ
  intro z hz
  have hi : w.site.home q.idx := by
    unfold Cue.uses at hq
    split at hq
    · exact hq.1
    · exact hq
  obtain ⟨l, a⟩ := g q.idx hi.1 z hz
  exact ⟨l, shot, legible_kind r, f z, fun c => (post c).2 _ (mem_of_mem_nhds (a _)) _,
    fun b => untaped (a _) fun _ hx => back _ hx b false,
    fun b => untaped (a _) fun _ hx => active _ hx b _⟩

end

/-! ## Assembly -/

variable {w : Theater}

lemma backdrop [SightAPI] (hw : w.Online) :
    Ev (Backdrop w.site ∧ Echo w.site.ticks (fun x => x ∈ w.site.exterior)) := by
  filter_upwards [hw.sighted] with _ h
  refine ⟨⟨h.open_exterior, h.exterior_X, fun hx => h.dy_tick.mpr hx, h.carrier_cd, ?_⟩,
    fun _ => propext h.dy_tick⟩
  intro _ hx
  simpa only [one_mul] using h.carrier_echo (k := 1) hx

namespace Plain
open scoped Ultra.Grow

variable [Bank.SafeAPI] {a : Theater}

lemma tapePrice (hw : w.Online) : TapePrice w := by
  intro x hx
  have pay := hw.safe.paid w.level_le_sub (u := 0) ?_ ?_
  · rw [cj_iff hx]
    constructor
    · filter_upwards [pay.back_cd (.of_forall IsCd.zero), hx] with _ h hx
      exact h.2 hx
    · intro n
      obtain ⟨s, hs, b⟩ := pay.back n
      exact (Budget.Bound.of_le (.of_forall (cnorm_nonneg ..))
        ((hs.and hx).mono fun ⟨h, hx⟩ => h.bound hx)).trans b
  · exact fun n => ⟨0, .of_forall (cdGauge_valid n).zero, .const _⟩
  · intro x
    simp only [Pi.zero_apply, norm_zero]
    ugrow []

variable [SightAPI]

lemma twin (hw : w.Online) (ha : a.Online) {side : Bool} (h : w.Inherits a side) :
    Twin w a where
  geom := backdrop ha
  old := ha.safe
  new := hw.safe
  inherits := ⟨_, h⟩
  fade c y hy n := by
    have f := (ha.safe.fade w.level_le_poly (m' := w.site.mint) h.base h.tilt).par c hy
    rw [h.poly] at f
    refine ⟨fun k => ⟨(f k).1, ?_⟩, fun _ =>
      ((hw.safe.chamber c hy).par.sub (ha.safe.chamber c hy).par).sm⟩
    suffices jnorm k (w.site.mint.par c - a.site.mint.par c) y ≺[a.scale.sub] a.scale.a ^ n from this.bound
    intro e
    have d : 1 ≲[a.scale.poly] a.scale.a ^ n := by
      simpa only [one_pow] using a.scale.a_poly.2.pow n
    exact (f k).2 (d.trans (e.mono a.scale.sub_le))

theorem api [FieldAPI] [Bank.API] : API where
  lift hw ha h hu d := ((twin hw ha h).pair hu d).lift
  start hw ha h hu d := ((twin hw ha h).pair hu d).start
  changeBoth hw ha h hn hu d s hδ := ((twin hw ha h).pair hu d).changeBoth hn s hδ
  correct hw ha h hn hu d s m he :=
    Pass.correct ⟨(twin hw ha h).pair hu d, m, he, hn, s⟩ (tapePrice hw)

end Plain

private lemma lane_leg (q : Polar.Reef.Inlet) {T : ℝ} {z} (ha : z ∈ q.aperture T) :
    z ∈ q.lane (Games.leg q z) 10 := by
  rw [Games.leg]
  obtain ⟨_, l, hl⟩ := ha
  cases l
  · rwa [ite_eq_left hl]
  · split <;> assumption

lemma litSettle [FocusAPI] [Bank.SpotAPI] [Bank.ZoomAPI] (hw : w.Online)
    {T : ℝ} (hT : Games.Range Way.L T) : Ev (LitSettle w.settle T) := by
  filter_upwards [hw.focused, hw.equipped, hw.diamond_reserve] with _ g k p i hi z hz
  have m : 15 * Way.L ≤ Way.maxT := by norm_num [Way.maxT, Way.L]
  let q := w.site.inlet i
  have h := q.overlap_mono (hT.2.le.trans m) hz
  have a : w.site.way.here i z ∈ w.site.aperture ↔ z ∈ q.aperture T :=
    (g.zoom_aperture hi h).trans ⟨fun h => ⟨hz, h⟩, And.right⟩
  have hx := g.zoom_exterior hi h
  have sm := g.zoom_small hi h.1
  have e := k.effective hi
  constructor
  · exact
      { overlap := hz
        laws := e.laws sm
        look := ⟨(e.core _ sm).trans_lt (by norm_num), hx⟩
        carrier_cd := g.carrier_cd hx
        aperture := a.mpr
        carrier := fun ha =>
          g.zoom_carrier hi h (q.lane_mono _ (by norm_num) (lane_leg q ha))
        young := fun ha => g.zoom_young hi h (a.mpr ha)
        dark := fun h hx => h (a.mp (g.beam_aperture (by norm_num) hx)) }
  · intro pin
    exact mem_of_superset ((g.open_diamond hi m).mem_nhds
      (g.zoom_diamond hi m (q.overlap_mono hT.2.le hz).1)) (p i hi pin)

variable [SightAPI] [Bank.SafeAPI] [Payload.Ports]

lemma exposure {r : Ask} {d : Hy Games.Gain} {Γ : Hy WaveFn}
    {bg : Hist Film} {u : Hist (Duo Film)} (h : Proper w r d) (f : Form w r Γ bg u) :
    Exposure w r bg u where
  active := f.u_shift
  back := f.back_shift
  force := by
    cases r
    · exact Wide.zero
    · exact (h.valid _ rfl).wide
  post hq := by
    cases r
    · exact Tape.zero
    · exact Payload.Ports.post _ _ _ _ h hq
  backdrop := (backdrop h.online).mono (·.1)
  carrier hx := h.online.carrier_cj hx
  safe := h.online.safe

theorem layerAPI [FieldAPI] [FocusAPI] [Bank.API] [Bank.SpotAPI] [Bank.ZoomAPI] : LayerAPI where
  facts {w r d Γ bg u} h f := by
    have e := exposure h f
    have g := h.online.sighted
    have sharp {n} (a : Accuracy w r n n bg u) : Sharp w r bg u n :=
      ⟨e, a, h.online.climate.toFair, g.mono (·.open_young), g.mono (·.open_aperture)⟩
    exact
      { style := fun n ℓ => ⟨e.mean_style n ℓ, e.phase_style n ℓ, e.wave_style n ℓ⟩
        poly := e.poly
        odd := e.odd
        legible := fun a hT => (sharp a).legible (litSettle h.online hT)
        rate := fun a => (sharp a).rate }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Optic.Plain.api SmoothBranching.PRS.Control.Optic.layerAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
