module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Readout
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacementNeck
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.CabinetEncore
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Request.UniquenessOfFlow
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Pulse
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.TwoRoomGeometry
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.SharpEstimatesForLaunchAndMatching
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Story.MixingHyperfinitePulseSequence

/-!
# Crossing with a protected room

From just after the split we slide the B room high, then
invert the split move, arriving at the dock. A lanes are in
their exact pre-split position. Use the day drum to dip, with
quiet requested on a ball covering these lanes; the B lane is
far out of the way.

The construction:

* Keys for the split and slide: playable, and thus reversible.
* Mooring: core and setup for the dip. Fix the core first,
  covering the split and the drums (support here is bounded in
  the order; radius `clen`); *then* we can arrange for a high
  enough slide.
* Four walks telling a `Story`.
  * `inwards`: from T2, rewind to split by the encore drum;
    slide then inverse split to dock.
  * `dive_down`, `dive_up`: by day drum, with the same dock
    the whole time (the reset chart); the actual positions swing
    on the thread.
  * `outwards`: split, undo slide, undo split;
    rewind by day drum straight to T1.

Finally, the Nest wiring steps.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.WindingPlacement
open Analysis.AsymptoticField Asymptotic.Wind LaunchLabels LaunchLabels.Address Cadence
open BufferedCylinder LaunchDepth Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section

namespace Story
open Quiet (Sound Supported)
open scoped Built

/-- Choosing the height of the slide. -/
private theorem height {c r : 𝓡} (hc : 100 ≤ c) (cn : ‖c‖ = 1)
    (rp : 0 < r) (rn : ‖r‖ = 1) :
    ∃ d : 𝓡, 100 ≤ d ∧ ‖d‖ = 1 ∧
      ∀ x : AsymptoticVector3, clen x ≤ c / 4 → 100 * c < clen (x + r • mk3 0 d) := by
  let d := max 100 (200 * c / r)
  have dp : 0 ≤ d := (by norm_num : (0 : 𝓡) ≤ 100).trans (le_max_left ..)
  refine ⟨d, le_max_left .., ?_, ?_⟩
  · unfold d
    rcases max_choice 100 (200 * c / r) with e | e
    · rw [e, norm_ofNat_col]
    rw [e, norm_div, norm_mul, norm_ofNat_col, cn, rn, one_mul, div_one]
  intro x hx
  have step : clen (mk3 0 d) = d := by
    apply (sq_eq_sq₀ (clen_nonneg _) dp).mp
    rw [sq_clen, dotProduct_mk3, zero_dotProduct, zero_add, sq]
  have h := clen_sub_le (x + r • mk3 0 d) x
  rw [add_sub_cancel_left, clen_smul, step, abs_of_pos rp] at h
  have low : 200 * c ≤ r * d := (div_le_iff₀' rp).mp (le_max_right ..)
  linarith only [low, h, hx, hc]

private theorem obtain_core {a b u v : 𝓡} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ∃ c : 𝓡, 100 ≤ c ∧ ‖c‖ = 1 ∧ a ≤ c / 4 ∧ b ≤ c / 4 ∧ u ≤ c / 4 ∧ v ≤ c / 4 := by
  have step {x y : 𝓡} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖max x y‖ ≤ 1 :=
    (max_choice x y).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
  let r := max 25 (max (max a b) (max u v))
  have low : 25 ≤ r := le_max_left ..
  have n : ‖r‖ = 1 := le_antisymm (step (norm_ofNat_col _).le (step (step ha hb) (step hu hv)))
    ((norm_ofNat_col _).symm.trans_le (norm_mono (by norm_num) low))
  refine ⟨r * 4, by linarith only [low], by rw [norm_mul, n, norm_ofNat_col, mul_one], ?_⟩
  rw [mul_div_cancel_right₀ _ (by norm_num), ← max_le_iff, ← and_assoc, ← max_le_iff, ← max_le_iff]
  exact le_max_right ..

variable [w : Params]

/-- Workspace equivalence achievable in a single pulse,
with bounded support. -/
structure Key (g : AsymptoticVector3 ≃ AsymptoticVector3) : Prop where
  plays : ∃ P, Audible P ∧ P.f 1 = ⇑g
  support : ∃ R, 1 ≤ R ∧ ‖R‖ ≤ 1 ∧ Supported R g

variable [Play.Laws]
variable {g : AsymptoticVector3 ≃ AsymptoticVector3}

theorem Key.symm (h : Key g) : Key g.symm := by
  obtain ⟨P, p, e⟩ := h.plays
  obtain ⟨R, r, n, s⟩ := h.support
  refine ⟨⟨Sound.flip P, flip_sound p r n (e.symm ▸ s), ?_⟩, R, r, n, ?_⟩
  · rw [p.finishFlip]
    exact funext fun x => (g.symm_apply_eq.mpr
      (e ▸ ((p.good.atAll 1).right x).symm)).symm
  · exact fun _ hx => g.symm_apply_eq.mpr (s hx).symm

theorem Key.move [Separated w] (h : Key g) : Move g := by
  obtain ⟨P, p, e⟩ := h.plays
  obtain ⟨R, r, n, s⟩ := h.support
  rw [← e]
  refine solo p ?_
  rw [e]
  intro x hx
  apply s
  exact lt_of_not_ge fun l => hx.not_ge ((norm_clen _).symm.trans_le
    ((norm_mono (clen_nonneg x) l).trans n))

theorem make_key [Separated w] [Funded] {r z : 𝓡} {m}
    (r1 : 1 ≤ r) (rn : ‖r‖ ≤ 1) (req : AsymptoticSynthesis.Request 0 r m)
    (zp : 0 < z) (zn : ‖z‖ = 1) :
    ∃ g : AsymptoticVector3 ≃ AsymptoticVector3, Key g ∧ ∀ x, g (z • x) = z • m.f 1 x := by
  obtain ⟨P, p⟩ := Play.exists_pulse Funded.budget r1 rn req
  have h : P.Pulse encoreW 1 neckT (m.f 1) :=
    ⟨p.good.time (Real.exp_pos _) (by tfast), p.before, p.after⟩
  let Q := P.conj 1 z
  have q : Audible Q := resize h.sound zn
  have a := q.good.atAll 1
  let g : AsymptoticVector3 ≃ AsymptoticVector3 := ⟨_, _, a.left, a.right⟩
  have map x : g (z • x) = z • m.f 1 x := by
    change (P.conj 1 z).f 1 _ = _
    rw [resize_map, inv_smul_smul₀ zp.ne', (p.after (by norm_num)).f]

  refine ⟨g, ⟨⟨Q, q, rfl⟩, 1 + z * r, le_add_of_nonneg_right
    (mul_nonneg zp.le (zero_le_one.trans r1)), um_add (by rw [norm_one])
      (by rw [norm_mul, zn, one_mul]; exact rn), ?_⟩, map⟩
  intro x
  obtain ⟨y, rfl⟩ : ∃ y, z • y = x := ⟨_, smul_inv_smul₀ zp.ne' x⟩
  intro hx
  have far : r < clen y := by
    rw [clen_smul, abs_of_pos zp] at hx
    exact (mul_lt_mul_iff_right₀ zp).mp ((le_add_of_nonneg_left zero_le_one).trans_lt hx)
  rw [map, req.support _ far]

variable [Address] {F : AsymptoticVector3 → AsymptoticVector3} {d : ℝ}

omit [Play.Laws] in
theorem Key.shelf (h : Key g) (s : Shelf disk d F) : Shelf disk d (g ∘ F) :=
  let ⟨_, p, e⟩ := h.plays
  e ▸ s.post p.good 1

variable [Day] [Act]

/-! ## Two tuned drums -/

variable [Encore] [Hall] [LaunchDepth.Cabinet] [b : Built] {n m : Hyper ℕ} {p : AsymptoticVector3}

def axle := dial Day.deck dayUnit
def spindle := dial Encore.deck GridOK.norm_after

/-- Just before split, all labels in the single room; use as refuge. -/
def home := dayX toSplit

include b

theorem axle_tuned : Tuned Day.deck.s toSplit axle := by
  have t := GridOK.timed₁
  have l := t.laws.pause_le.trans (t.speed.trans_le (show _ ≤ 1 by tfast))
  exact dial_tuned dayLaw (by tfast) (by tfast)
    (t.wide.le.trans (mul_le_of_le_one_left dayLaw.pulse.good.time_pos.le l))
    _ GridOK.fits_split

theorem spindle_tuned : Tuned Encore.deck.s Act.extra' spindle :=
  dial_tuned EncoreOK.deck le_rfl le_rfl (le_trans (by tfast) EncoreOK.width) _
    GridOK.fits_extra'

section
omit [Play.Laws]

theorem axle_map (hn : Day.deck.s.fits n) (hm : Day.deck.s.fits m) :
    EqOn (beat axle n m ∘ dayX n) (dayX m) disk := by
  intro p hp
  rw [Function.comp_apply, ← dayGear hn hp, ← dayGear hm hp]
  exact beat_map ..

theorem spindle_map : EqOn (beat spindle n m ∘ encoreX n) (encoreX m) disk := by
  intro p _
  rw [Function.comp_apply, encoreX, Function.comp_apply, encoreX, Function.comp_apply,
    spindle, beat_map]

theorem home_shelf : Shelf disk splitDepth home :=
  beforeDepth ▸ dayShelf GridOK.fits_split

omit [Address] [Day] [Act] [Hall] [LaunchDepth.Cabinet] b in
theorem encore_base : encoreD 0 = splitDepth := by rw [encoreD, ratio_zero, mul_one]

theorem split_shelf : Shelf disk splitDepth splitX := splitStamp.shelf disk_margin

end

/-! ## Setup -/

/-- All setup including the two keys. -/
structure Mooring where
  cut : AsymptoticVector3 ≃ AsymptoticVector3
  slide : AsymptoticVector3 ≃ AsymptoticVector3
  cut_key : Key cut
  slide_key : Key slide
  c : 𝓡
  big : 100 ≤ c
  norm : ‖c‖ = 1
  base : Treble c toSplit axle
  high : Treble c Act.extra' spindle
  inside {p : AsymptoticVector3} : p ∈ disk → clen (home p) ≤ c / 4
  cut_map : EqOn (cut ∘ home) splitX disk
  supported : Supported (c / 4) cut
  keeps {p : AsymptoticVector3} : p ∈ disk ∩ lanes false → slide (splitX p) = splitX p
  lifts {p : AsymptoticVector3} : p ∈ disk ∩ lanes true → 100 * c < clen (slide (splitX p))

namespace Mooring

variable (M : Mooring)

/-- After split, with B shifted high. -/
def loft := M.slide ∘ splitX

def harbor : Harbor := ⟨M.c, M.cut.symm ∘ M.loft, home⟩

omit [Play.Laws] in
theorem loft_shelf : Shelf disk splitDepth M.loft := M.slide_key.shelf split_shelf

omit [Play.Laws] in
theorem moored (hp : p ∈ disk ∩ lanes false) : M.harbor.dock p = home p :=
  M.cut.symm_apply_eq.mpr ((M.keeps hp).trans (M.cut_map hp.1).symm)

theorem sheltered : Sheltered M.harbor where
  norm := M.norm
  ge := M.big
  left := fun _ => M.moored
  inside := M.inside
  right {p} hp := by
    have h : 100 * M.c < clen (M.loft p) := M.lifts hp
    have far := M.supported ((show M.c / 4 ≤ _ by linarith [M.big]).trans_lt h)
    rw [show M.harbor.dock p = M.loft p from M.cut.symm_apply_eq.mpr far.symm]
    exact h
  shelf := M.cut_key.symm.shelf M.loft_shelf

end Mooring

/-! ## Construction -/

variable [Funded]

/-- Playing the split on the needed disk of labels. -/
theorem obtain_cut : ∃ g : AsymptoticVector3 ≃ AsymptoticVector3,
    Key g ∧ EqOn (g ∘ home) splitX disk := by
  obtain ⟨g, key, eq⟩ := make_key Built.split.rad_ge Built.split.rad_norm.le Built.split.request
    GridOK.pos_before GridOK.norm_before
  refine ⟨g, key, fun p hp => ?_⟩
  change g (beforeSplit • ring (beforeU p)) =
    afterSplit • ring (splitU p)
  rw [eq, Built.split.placed _ (beforeLarge hp), smul_smul, afterSplit, Built.ratio_eq]
  rfl

theorem mooring : Nonempty Mooring := by
  obtain ⟨g, G, map⟩ := obtain_cut
  obtain ⟨_, _, ga, cut⟩ := G.support
  obtain ⟨_, _, gb, sb⟩ := tight AddressOK.region home_shelf.reg.ni.clen
    (fun _ hp => by rw [norm_clen]; exact home_shelf.unit hp)
  obtain ⟨_, _, gu, su⟩ := axle_tuned.support
  obtain ⟨_, _, gv, sv⟩ := spindle_tuned.support
  obtain ⟨c, hc, nc, ha, hb, hu, hv⟩ := obtain_core ga gb gu gv
  have one : 1 ≤ c := (by norm_num : (1 : 𝓡) ≤ 100).trans hc
  have small : Supported (c / 4) g := cut.mono ha
  have inside {p} (hp : p ∈ disk) := (sb _ hp).trans hb

  obtain ⟨d, hd, nd, far⟩ := height hc nc GridOK.pos_after GridOK.norm_after
  obtain ⟨m, _, req, r1, rn, left, right⟩ := slide_room d hd nd
  obtain ⟨k, K, slide_eq⟩ := make_key r1 rn.le req GridOK.pos_after GridOK.norm_after

  refine ⟨g, k, G, K, c, hc, nc,
    ⟨one, nc.le, fun hj => (su _ hj).mono hu⟩,
    ⟨one, nc.le, fun hj => (sv _ hj).mono hv⟩,
    inside, map, small, ?_, ?_⟩

  · intro p hp
    have h := splitRooms _ hp
    rw [show desk false = 0 from rfl, sub_zero] at h
    rw [splitX, pose, slide_eq, left _ (small_strip h)]
  · intro p hp
    have h := splitRooms _ hp
    have e : k (splitX p) = splitX p + afterSplit • mk3 0 d := by
      rw [splitX, pose, slide_eq, ring_room h, right _
        (small_strip h), shift, smul_add]
    rw [e, ← map hp.1]
    exact far _ (small.inside g.injective (inside hp.1))

end Story

end

/-!
## The neck crossing
-/

namespace Story
open scoped Built

variable [w : Params] [Address] [Day] [Act] [Encore] [Hall] [LaunchDepth.Cabinet]
variable [b : Built] [Play.Laws]

def dayNode (n : Hyper ℕ) : Node := { depth := dayD n, chart := dayX n }
def encoreNode (n : Hyper ℕ) : Node := { depth := encoreD n, chart := encoreX n }
def berth (F : AsymptoticVector3 → AsymptoticVector3) : Node := { depth := splitDepth, chart := F }

namespace Mooring

variable (M : Mooring) {i : Hyper ℕ}

/-- Dipped pose, labelled by remaining winding length. -/
def dive (n : Hyper ℕ) : Node where
  depth := dayD n
  chart := M.harbor.dock
  thread := beat axle toSplit n

include b

omit [Play.Laws] in
theorem dive_top : M.dive toSplit = berth M.harbor.dock := by
  rw [dive, beforeDepth, beat, Equiv.symm_trans_self]; rfl

theorem submerged (le : i ≤ toSplit) : Submerged M.harbor (M.dive i) := by
  have fi := GridOK.fits_split.mono le
  have eq : EqOn (beat axle toSplit i ∘ home) (dayX i) disk :=
    axle_map GridOK.fits_split fi
  have small := M.base.on (n := toSplit) le_rfl le
  refine ⟨rfl, small, ?_, (dayShelf fi).congr eq⟩
  change Warp (beat axle i toSplit) ((splitDepth / dayD i) ^ 2)
  rw [← beforeDepth]
  unfold dayD
  rw [ratio_diff GridOK.fits_split le, mul_div_cancel_right₀ _ (ratio_pos fi).ne',
    ratio, Real.sq_sqrt (norm_nonneg _)]
  exact axle_tuned.warp le le_rfl

theorem dock_in :
    Walk (surface M.harbor) 2 (encoreNode 0) (M.dive toSplit) := by
  rw [M.dive_top, encoreNode, encore_base, encoreZero]
  have near : Near splitDepth splitDepth := .refl (Real.exp_pos _).le
  refine Walk.trans (m := 1) (n := 1) (v := berth M.loft) (.one ?_) (.one ?_)
  · exact dry M.slide_key.move near le_rfl split_shelf rfl rfl (fun _ _ => rfl)
  · exact dry M.cut_key.symm.move near le_rfl M.loft_shelf rfl rfl (fun _ _ => rfl)

theorem dock_out :
    Walk (surface M.harbor) 3 (M.dive toSplit) (dayNode toSplit) := by
  rw [M.dive_top, dayNode, beforeDepth]
  have near : Near splitDepth splitDepth := .refl (Real.exp_pos _).le
  refine Walk.trans (m := 1) (n := 2) (v := berth M.loft) (.one ?_)
    (Walk.trans (m := 1) (n := 1) (v := berth splitX) (.one ?_) (.one ?_))
  · exact dry M.cut_key.move near le_rfl M.sheltered.shelf rfl rfl
      (fun _ _ => M.cut.apply_symm_apply _)
  · exact dry M.slide_key.symm.move near le_rfl M.loft_shelf rfl rfl
      (fun _ _ => M.slide.symm_apply_apply _)
  · exact dry M.cut_key.symm.move near le_rfl split_shelf rfl rfl
      (fun _ hp => M.cut.symm_apply_eq.mpr (M.cut_map hp).symm)

variable [Quiet.API] [Funded]

theorem inwards :
    Walk (surface M.harbor) (count + 2) (encoreNode Act.extra') (M.dive toSplit) := by
  refine (encoreSpan.descending encoreNode ?_).trans M.dock_in
  intro i j h le
  have pos : 0 ≤ splitDepth := (Real.exp_pos _).le
  exact dry (spindle_tuned.down h le M.high) (h.near.symm.mul pos)
    (mul_le_mul_of_nonneg_left (ratio_mono h.fits h.lt.le) pos)
    (encoreShelf h.fits) rfl rfl spindle_map

theorem outwards :
    Walk (surface M.harbor) (3 + count) (M.dive toSplit) (dayNode (length₁ 0)) := by
  refine M.dock_out.trans (daySpan.descending dayNode ?_)
  intro i j h le
  exact dry (axle_tuned.down h le M.base) h.near.symm
    (ratio_mono h.fits h.lt.le) (dayShelf h.fits) rfl rfl (axle_map h.fits h.start)

theorem dive_down (p : Span Day.deck.s i toSplit) :
    Walk (dip M.harbor False) count (M.dive toSplit) (M.dive i) :=
  p.descending M.dive fun _ _ h le =>
    wet (axle_tuned.down h le M.base) h.near.symm
      (fun _ => ratio_mono h.fits h.lt.le) False.elim
      (M.submerged le) (M.submerged (h.lt.le.trans le)) (beat_trans ..)

theorem dive_up (p : Span Day.deck.s i toSplit) :
    Walk (dip M.harbor True) count (M.dive i) (M.dive toSplit) :=
  p.ascending M.dive fun _ _ h le =>
    wet (axle_tuned.up h le M.base) h.near
      (fun k => (k trivial).elim) (fun _ => ratio_mono h.fits h.lt.le)
      (M.submerged (h.lt.le.trans le)) (M.submerged le) (beat_trans ..)

include M in
theorem story : Nonempty Board := by
  obtain ⟨i, p, depth⟩ := dipSpan
  have du := depth₂ t2.m
  rw [lengthPark] at du
  exact stitch M.sheltered (by omega) count_pos (by omega) count_le
    M.inwards (M.dive_down p) (M.dive_up p) M.outwards
    park.symm (fun _ _ => rfl) du beforeDepth depth (depth₁ 0)

end Mooring

include b in
theorem crossing [Quiet.API] [Funded] :
    ∃ _ : Interlude, Recorded :=
  let ⟨M⟩ := mooring
  let ⟨story⟩ := M.story
  story.recorded

end Story

end PressureFeedback.WindingPlacement

end

/-!
## Nest construction steps
-/

@[expose] public noncomputable section

namespace PressureFeedback.WindingPlacement
open Analysis.AsymptoticField Asymptotic.Wind LaunchLabels LaunchLabels.Address Cadence
open BufferedCylinder LaunchDepth Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

theorem choose_slots : WStep () (LaunchDepth.Roster : PlanOK) := by
  filter_upwards with w
  intro _
  let r : LaunchDepth.Roster := ⟨casting⟩
  exact ⟨r, ⟨rfl⟩⟩

theorem prepare [Play.API] [Quiet.API] :
    WStep (GridOK Routes AddressOK PlanOK LaunchDepth.Stocked EncoreOK LaunchDepth.Compatible)
      (ArcOK Ready₁ Ready₂ Sharp Readout₁ Readout₂ Interlude : Recorded) := by
  have hc : Earlier 0 (fun _ => AsymptoticSynthesis.cost) := fun _ _ _ => rfl
  filter_upwards [eventually_isSeparated, hc.eventually_lt_B] with w sep hc
  intros
  have : Built := {
    sep := sep
    addr := inferInstance
    grid := inferInstance
    routes := inferInstance
    encore := inferInstance
    ward := by rw [Compatible.twin]; exact Stocked.valid.ward
    split := by rw [← PlanOK.cast]; exact Stocked.valid.split
    ratio_eq := Compatible.ratio
  }
  have funded : Story.Funded :=
    ⟨Play.Budget.create hc.le (by tfast) (by tfast) (by tfast) (by tfast) (Real.exp_pos _)⟩
  exact ⟨Fans.arcOK, ready₁, ready₂, sharp, readout₁, readout₂, Story.crossing⟩

end PressureFeedback.WindingPlacement

end

end OAI.MathematicalPhysics.NavierStokes
