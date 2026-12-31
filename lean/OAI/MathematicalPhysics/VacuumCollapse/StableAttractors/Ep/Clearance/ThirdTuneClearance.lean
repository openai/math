module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutDrafts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpacious
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSeatSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitBackdrop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.NominalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshopAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSeatAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowExact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitCenters

/-!
# Clearance on the filled metric

A ray (and its small neighborhood) missing nominal visible
ruling encounters isn't necessarily in a literal hole: near
the axis it can encounter a very deep tape; there is also the
cavity. Here we collect the estimates needed at
* gates, and regular free rays off the axis
* the axis tube and printing rays
* the detector ray.

The two main cases for `regular`, after tuning:
* `Clear`, no encounter with a tape (of the interior uncut metric).
  This is the sharpest kind of clearance on the wedge.
* `Quiet`, no visible encounter (nominal). At such points all
  tape hits are cold. Here we also impose a cone condition,
  which prevents hits or at least pushes them very deep.

Either case gives low-order regularity and comparison to the
station (`Regular`). To retain the sharper comparisons to the
aligned host (key for printing!), we want `Clear` **and** wedge
membership, as in `Clear.sharp`. Best of all, being `Quiet` and
`Spacious` with an ordinary margin from the axis gives literal holes
in which the low pass equals the smoothed host (`window`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance

set_option autoImplicit false

public section
noncomputable section
open scoped Accelerate
open scoped Dominance EvRW Price Tactic.Generic VDom

open ER Ribbon Wedge Kit Topology

section
variable [Epoch]

def RibbonInput : Prop := Workshop ∧ Reels ∧ TapeBook tuned

/-- Standard background assumptions used here and downstream.
The input on actual tapes (`RibbonInput`) is wrapped so as not to
re-export their APIs. -/
structure Desk : Prop where
  good : Source.Good cfg rates
  κ_eq : rates.κ = κ
  station_good : Ev station.Good
  reg : ∃ C : ℝ, Ev (Ray.Regular stationI C)
  backdrop : Backdrop
  spacing : Spacing
  seated : Seated
  host : UncutBook tuned
  ribbon : RibbonInput
  wedge : Wedges
  fill : Fill.Nominal
  low : LowBook

private theorem Desk.workshop (d : Desk) : Workshop := d.ribbon.1
private theorem Desk.reels (d : Desk) : Reels := d.ribbon.2.1
private theorem Desk.tape (d : Desk) : TapeBook tuned := d.ribbon.2.2

end

theorem desk : Usually Desk := by
  generic[16] e =>
    have : StationBounds := demand% station_bounds
    exact {
      good := demand% rates_good
      κ_eq := demand% rates_κ
      station_good := demand% station_good
      reg := StationBounds.wide_regular .inner
      backdrop := demand% backdrop
      spacing := demand% spacing
      seated := demand% seated
      host := (demand% uncutBook) tuned (.all tuned_norm)
      ribbon := ⟨demand% workshop, demand% reels, (demand% tapeBook) tuned (.all tuned_norm)⟩
      wedge := demand% wedges
      fill := demand% Fill.nominal
      low := demand% lowBook
    }

variable [Epoch]

/-- There is no visible-portion crossing with a nominal ruling. -/
@[expose] def Quiet (x : ℋ (X 4)) : Prop :=
  ∀ {l : ℋ Kit.Lens} {t : ℋ ℝ}, Cast.Live (.rule l) t →
    ¬ Close ((Cast.rule l).pt t) x

/-- Not on any actual tape. -/
def Clear (x : ℋ (X 4)) : Prop :=
  Ev (x ∉ album.zone (uTubeOn tuned))

variable {x y : ℋ (X 4)}

theorem Quiet.near (hx : Quiet x) (h : Close y x) : Quiet y := by
  intro l t live hc
  apply hx live
  vdom [hc, h]

theorem Clear.germ (d : Desk) (hx : Clear x) : Ev (gU =ᶠ[𝓝 x] gHost) := by
  have sound : Ev (album.Sound (uTubeOn tuned)) :=
    (d.reels.support d.tape.full.toValid d.tape.center).sound.mono fun h => h.sound
  unfold Clear at hx
  evt [sound, hx, d.tape.total] with hs hx ht
  have hw : uWavesOn tuned =ᶠ[𝓝 x] 0 := by unfold uWavesOn Album.waves; exact hs.absent hx _
  unfold gU
  rw [ht]
  exact ((Filter.EventuallyEq.refl _ (gHostOn tuned)).add hw).trans (by rw [add_zero])

private theorem encounter (hx : ¬ Clear x) :
    ∃ (l : ℋ Kit.Lens) (w : ℋ (X 4)), (uReel tuned).On l w x :=
  (uReel tuned).cover_iff.mp (not_not.mp fun h => hx (Ev.not_iff.mpr h))

omit [Epoch] in
theorem dist_split {n : ℕ} (x y : ℋ (X (n+1))) :
    Ev (dist x y = max (dist (x 0) (y 0)) (dist (X.tail x) (X.tail y))) := by
  evt []
  simp only [dist_eq_norm_sub]
  rw [← X.norm_cons, X.cons_sub, X.cons_tail, X.cons_tail]

omit [Epoch] in
theorem dist_cons {n : ℕ} (x : ℋ (X (n+1))) (t : ℋ ℝ) (z : ℋ (X n)) :
    Ev (dist x (X.cons t z) = max (dist (x 0) t) (dist (X.tail x) z)) := by
  exact (dist_split x (X.cons t z)).mono fun h => by simpa only [X.cons_zero, X.tail_cons] using h

/-! ## Cold encounters -/

/-- Spatial displacement from axis in the aligned chart. -/
@[expose] def rel (y : X 4) := X.tail y - Cyl.focus

variable {l : ℋ Kit.Lens} {w : ℋ (X 4)}

/-- What we need to know when meeting a tape at a quiet point:
we're deep in the aligned chart and the tape coordinates, there's
still proximity to a nominal ruling in the sense of `Mimic`, and the
comoving coordinates are subpower with a lower bound in the tail. -/
private structure Cold (x : ℋ (X 4)) (l : ℋ Kit.Lens) (w : ℋ (X 4)) : Prop where
  deep : ¬ K.Lo 0 (rel (chartInv x))
  small : ¬ K.g.Dom (1 : ℋ ℝ) ((album l).s.d (w 3))
  mimic : Mimic (.rule l) (w 3 + l.t) (chartInv x)
  upper : K.Bd 0 (X.tail (uncom Cyl.focus rates l.t (chartInv x)))
  lower : K.Lo 0 (X.tail (X.tail (uncom Cyl.focus rates l.t (chartInv x))))

private theorem cold (d : Desk) (q : Quiet x) (h : (uReel tuned).On l w x) : Cold x l w := by
  let z : ℋ (X 4) := album.place (uTubeOn tuned) l w
  have he : Ev (z = x) := h.place
  have valid := d.tape.full.toValid
  have prod := d.workshop.inner h.ok (valid.inner h.ok) (valid.seed h.ok)
  have hm : On (rail l) w := by
    unfold On
    evt [h.box, h.ok, d.workshop.legit] with hb ho hl
    exact ⟨hb.1, hb.2.1, hb.2.2.trans (sub_le_self _ (hl.width l ho).le)⟩
  have hf : Footprint (rail l) (uLoomOn tuned) (w 3) z := prod.footprint hm
  have labelled := d.workshop.per h.ok
  obtain ⟨here, eq⟩ := labelled.line (w 3) hf.range
  have near := hf.near
  unfold Fleck at near
  -- If warm, the nominal crossing would be visible.
  have cold : Frost (rail l) (w 3) := by
    by_contra nw
    exact q (labelled.magnitude _ hf.range nw) (by vdom [near, eq, he])
  -- In comoving coordinates, read off tail label.
  have ice : Fleck (uncom Cyl.focus rates l.t (chartInv z))
      (X.cons (w 3 + l.t) (rail l).key.1) := hf.ice cold
  unfold Fleck at ice
  evrw [he] at ice
  have sep := dist_cons (uncom Cyl.focus rates l.t (chartInv x)) (w 3 + l.t) (rail l).key.1
  simp only [time_uncom] at sep
  have time : Close (w 3 + l.t) (chartInv x 0) := by vdom [ice, sep]
  have tail : Close (X.tail (uncom Cyl.focus rates l.t (chartInv x))) (rail l).key.1 := by
    vdom [ice, sep]
  refine ⟨?_, cold, ⟨here, time, ?_⟩, ?_, ?_⟩
  · evrw [← he]; exact ((prod.placed hm).2.2.1 cold).deep
  · have sample := labelled.sample _ hf.range cold
    unfold Fleck at sample
    change Close _ (X.tail (uncom Cyl.focus rates l.t (chartInv x)))
    vdom [sample, tail]
  · vdom [tail, labelled.key.1]
  · vdom! [tail, labelled.label.1, dist_split
      (X.tail (uncom Cyl.focus rates l.t (chartInv x))) (rail l).key.1]

theorem Clear.of_far (d : Desk) (q : Quiet x) (h : OffAxis x) : Clear x := by
  by_contra hx
  obtain ⟨l, w, on⟩ := encounter hx
  exact (cold d q on).deep ((d.wedge.off_actual x).mp h)

theorem quiet_probe (d : Desk) {a : ℋ Addr} {j : ℋ ℤ} {t : ℋ ℝ}
    (h : Cast.Here (.probe a j) t) : Quiet ((Cast.probe a j).pt t) := by
  intro _ _ live close
  exact close (d.spacing.silence.probe live h)

theorem Clear.of_probe (d : Desk) (q : Quiet x) {a : ℋ Addr} {j : ℋ ℤ} {t : ℋ ℝ}
    (h : Mimic (.probe a j) t (chartInv x)) : Clear x := by
  by_contra hx
  obtain ⟨l, w, on⟩ := encounter hx
  exact d.spacing.deep.probe (cold d q on).mimic h

/-! ## Cone clearance

A cold encounter has aligned axial displacement ≪ angular
displacement, since comoving angular coordinate ≠ 0 (quantitatively)
and angular dilation shrinks very slowly. Thus can't be on a narrow
cone with tip on axis; and within a radius H^(-.01) of that cone it
must be very deep. -/

@[expose] def Cone (y : ℋ (X 4)) (r : ℋ ℝ) : Prop :=
  K.g.Dom (rel y) (|rel y 0| + |r|)

theorem αs_close (d : Desk) (i : Fin 2) : |αs rates i - α| < α ^ 3 :=
  d.good.near i

variable {r : ℋ ℝ}

private theorem squeezed [Ladder] (d : Desk) (cone : Cone y r) (u : ℋ ℝ)
    (hs : ¬ K.Lo 0 (depth rates u (y 0)))
    (hu : K.Bd 0 (X.tail (uncom Cyl.focus rates u y)))
    (hl : K.Lo 0 (X.tail (X.tail (uncom Cyl.focus rates u y)))) :
    K.g.Dom (depth rates u (y 0) ^ (0.001 : ℝ)) r := by
  let δ : ℋ ℝ := depth rates u (y 0)
  simp only [tail_uncom] at hu hl
  change K.Bd 0 (dil rates δ⁻¹ (rel y)) at hu
  change K.Lo 0 (X.tail (dil rates δ⁻¹ (rel y))) at hl
  change ¬ K.Lo 0 δ at hs
  have hδ : Ev (0 < δ) := .all (Real.exp_pos _)
  have hv : K.g.Dom (rel y 0) δ := by
    have : K.Bd 0 (dil rates δ⁻¹ (rel y) 0) := by vdom [hu]
    simp only [dil_first] at this
    dominance only [this, hδ]
  have ha : K.g.Dom (X.tail (dil rates δ⁻¹ (rel y))) ((δ⁻¹) ^ (0.001 : ℝ) * ‖rel y‖) := by
    refine Gauge.Dom.pi fun i => ?_
    simp only [tail_dil, adil_apply]
    simp only [X.tail_apply]
    have : K.g.Dom (rel y i.succ) ‖rel y‖ := by vdom []
    dominance only [this, hs, hδ, αs_close d i]
  have hm : K.g.Dom (δ ^ (0.001 : ℝ)) ‖rel y‖ := by dominance only [ha, hl, hδ]
  unfold Cone at cone
  change K.g.Dom (δ ^ (0.001 : ℝ)) r
  dominance! only [hs, hδ, hm, cone, hv]

omit [Epoch] in
private theorem exp_bd {t : ℋ ℝ} (ht : ordinary.Dom t 1) :
    ordinary.Dom (Real.exp t) 1 ∧ ordinary.Dom (1 : ℋ ℝ) (Real.exp t) := by
  obtain ⟨x, h⟩ := ht.exists_cv
  exact ⟨Cv.dom h.rexp, Cv.lower_dom h.rexp (Real.exp_ne_zero x)⟩

private theorem depth_span {s t : ℋ ℝ} (h : ordinary.Dom (t-s) 1) :
    ordinary.Dom (depth rates s t) 1 ∧ ordinary.Dom (1 : ℋ ℝ) (depth rates s t) :=
  exp_bd (by dominance only [h])

private theorem pos (l : ℋ Kit.Lens) (w : ℋ (X 4)) :
    Ev (0 < (album l).s.d (w 3)) := .all (Real.exp_pos _)

private theorem Cold.squeeze [Ladder] (d : Desk) (c : Cold x l w)
    (cone : Cone (chartInv x) r) :
    K.g.Dom ((album l).s.d (w 3) ^ (0.001 : ℝ)) r := by
  -- Convert clock to tape depth: dates are close, so second factor is order one.
  have he : Ev (depth rates l.t (chartInv x 0) * depth rates (chartInv x 0) (w 3 + l.t) =
      (album l).s.d (w 3)) := by
    evt []
    rw [depth_mul, depth, add_sub_cancel_right]; rfl
  obtain ⟨hi, lo⟩ := depth_span
    (show ordinary.Dom (w 3 + l.t - chartInv x 0) 1 by vdom [c.mimic.time])
  have hp : Ev (0 < depth rates l.t (chartInv x 0)) := .all (Real.exp_pos _)
  have hs := squeezed d cone l.t (by dominance only [he, lo, c.small]) c.upper c.lower
  dominance only [he, hp, pos l w, hs, hi]

theorem Clear.of_cone [Ladder] (d : Desk) (q : Quiet x) (cone : Cone (chartInv x) 0) :
    Clear x := by
  by_contra hx
  obtain ⟨l, w, on⟩ := encounter hx
  dominance only [(cold d q on).squeeze d cone, pos l w]

private theorem Cold.depth [Ladder] (d : Desk) (c : Cold x l w)
    (cone : Cone (chartInv x) (H.val ^ (-0.01 : ℝ))) :
    H.Bd (-10) ((album l).s.d (w 3)) := by
  dominance only [c.squeeze d cone, pos l w]

/-! ## Low-order gaps -/

abbrev cut := root / 7

abbrev Gap (f g : ℋ TenF) (x : ℋ (X 4)) (v : ℋ ℝ) : Prop :=
  K.g.Sym cut (f - g) x 1 v

variable {f g j : ℋ TenF} {u v : ℋ ℝ}

theorem Gap.trans (h : Gap f g x u) (h' : Gap g j x u) : Gap f j x u := by
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using! h.add h'

theorem Gap.symm (h : Gap f g x u) : Gap g f x u := by
  simpa only [Pi.sub_apply, neg_sub] using! h.neg

theorem Gap.widen (h : Gap f g x u) (hu : K.g.Dom u v) : Gap f g x v :=
  h.mono hu

theorem Gap.of_germ (he : Ev (f =ᶠ[𝓝 x] g)) : Gap f g x u :=
  Gauge.Sym.zero.congr <| he.mono fun h => h.mono fun _ e => sub_eq_zero.mpr e

omit [Epoch] in
theorem read_gap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (X 4 → F)}
    {k : ℕ∞} (h : K.g.Sym k f x 1 u) (hu : ¬ K.g.Dom v u) : ordinary.Sym k f x 1 v := by
  refine Gauge.Sym.of_one_cost h.uc fun w hw _ => ?_
  dominance only [hu, Gauge.Sym.bound_one h w hw]

theorem Gap.ordinary (h : Gap f g x u) (hu : ¬ K.Lo 0 u)
    (hg : StableAttractors.ordinary.Sym cut g x 1 1) :
    StableAttractors.ordinary.Sym cut f x 1 1 := by
  simpa using! (read_gap (v := 1) h (by dominance only [hu])).add hg

/-! ## The uncut waves -/

open Reel (speed gain)

theorem Desk.left (d : Desk) (y : ℋ (X 4)) : Ev (chartInv (chart y) = y) :=
  d.host.raw.maps.left.mono fun f => f _

theorem Desk.right (d : Desk) (x : ℋ (X 4)) : Ev (chart (chartInv x) = x) :=
  d.host.raw.maps.right.mono fun f => f _

private theorem wave (d : Desk) (h : (uReel tuned).On l w x) :
    let δ : ℋ ℝ := (album l).s.d (w 3)
    K.g.Sym ⊤ (gU - gHost) x (fun _ => speed / δ) (gain * δ ^ Source.m rates) := by
  dsimp only
  have hc : (uReel tuned).On l w (chart (chartInv x)) :=
    ⟨h.ok, h.box, by evrw [d.right x]; exact h.place⟩
  have ledger := d.reels.ledger d.tape.full d.tape.center
  have paid : (uReel tuned).Paid 1 (chart (chartInv x)) := fun _ _ _ j => j.elim0
  have hw := ((ledger.waves (x := chartInv x) paid).lab_tape hc).curryRight (n := ⊤)
    (by simp [Mask.left, Mask.mem_via, List.filterMap_map])
  have he : Ev (gU - gHost = uWavesOn tuned) :=
    d.tape.total.mono fun h => sub_eq_of_eq_add' h
  evrw [he, ← d.right x]
  exact hw

section
variable [Ladder]

private theorem m_lower (d : Desk) (n : ℕ) (hn : n ≤ root / 7) :
    2 * (n : ℝ) + 1 ≤ Source.m rates := by
  have hs : rates.s = s := by change 1 / 2 + 1 / rates.κ = _; rw [d.κ_eq]; rfl
  have ha (i : Fin 2) : rates.α i < 0.01 := (d.good.weights i).2
  rw [Source.m, hs]
  have hs' : 2 * (n : ℝ) + 3 ≤ s := by price only [hn]
  linarith only [ha 0, ha 1, hs']

private theorem wave_price (d : Desk) {δ : ℋ ℝ} (hp : Ev (0 < δ))
    (hs : H.Bd (-10) δ) (n : ℕ) (hn : n ≤ root / 7) :
    K.g.Dom (gain * δ ^ Source.m rates * (speed / δ) ^ n) (H.val ^ (-1 : ℝ)) := by
  unfold Reel.speed Reel.gain
  dominance only [hp, hs, m_lower d n hn]

private theorem wave_small (d : Desk)
    (h : Clear x ∨ (Quiet x ∧ Cone (chartInv x) (H.val ^ (-0.01 : ℝ)))) :
    Gap gU gHost x (H.val ^ (-1 : ℝ)) := by
  by_cases clear : Clear x
  · exact Gap.of_germ (clear.germ d)
  obtain ⟨q, cone⟩ := h.resolve_left clear
  obtain ⟨l, w, on⟩ := encounter clear
  have hs := (cold d q on).depth d cone
  have hw := wave d on
  dsimp only at hw
  refine Gauge.Sym.of_one_cost (hw.uc.lower le_top) fun v hv _ => ?_
  exact (hw.bound_iso v le_top).trans (wave_price d (pos l w) hs _ (by exact_mod_cast hv))

end

/-! ## Passing through the fill and low pass -/

theorem wide_germ (d : Desk) (hw : Ev (x ∈ work 60)) :
    Ev (stationI =ᶠ[𝓝 x] station.G .inner) := by
  have hw' := d.wedge.toRims.work_interior (levN 60) (levN 70) (by norm_num)
  evt [hw, hw', d.station_good] with hw hw' hs
  have h := hs.bg.geometry.geo
  have e := station.wide_eq (k := 4*cfg.M)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.good) h.pos h.periodic .inner
  filter_upwards [mem_interior_iff_mem_nhds.mp (hw' hw)] with y hy
  exact e hy.1

theorem cut_le_host : (cut : ℕ∞) ≤ kHost := by
  unfold cut kHost
  exact_mod_cast (by omega : root / 7 ≤ 30 * root / 100)

theorem host_close (d : Desk) (hw : Ev (x ∈ work 60)) :
    Gap gHost (station.g .inner) x (H.val ^ (-0.55 : ℝ)) :=
  (d.host.raw.host.close_tube x (hw.mono fun h => h.1)).lower cut_le_host

theorem host_ord (d : Desk) (x : ℋ (X 4)) : ordinary.Sym cut gHost x 1 1 :=
  (d.host.raw.host.low x).lower cut_le_host

section
variable [Ladder]

omit [Ladder] in
theorem station_ord (d : Desk) (hw : Ev (x ∈ work 60)) :
    ordinary.Sym cut (station.g .inner) x 1 1 :=
  (host_close d hw).symm.ordinary (by dominance only) (host_ord d x)

theorem low_gap (d : Desk) (x : ℋ (X 4)) : Gap g0 gStar x (K.val ^ (-80 * theta)) := by
  have hk : (cut : ℕ∞) ≤ ((root / 5 : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.div_le_div_left (by decide : 5 ≤ 7) (by decide : 0 < 5)
  apply Gap.symm
  refine ((d.low.gap x trivial).lower hk).mono ?_
  change K.g.Dom (1 * K.val ^ (-(0.7 * s * z))) _
  dominance only

theorem wedge_gap (d : Desk) (hw : Ev (x ∈ wedge 60)) :
    Gap gStar gU x (K.val ^ (-80 * theta)) := by
  refine (d.fill.wedge_low x hw).mono ?_
  change K.g.Dom (1 * K.val ^ (-90 * theta)) _
  dominance only

omit [Ladder] in
theorem cavity_gap (d : Desk) (hw : Ev (x ∈ work 60 \ wedge 60)) :
    Gap gStar (station.g .inner) x (H.val ^ (-0.30 : ℝ)) := by
  have hk : (cut : ℕ∞) ≤ ((root / 4 : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.div_le_div_left (by decide : 4 ≤ 7) (by decide : 0 < 4)
  have h60 : Ev ((60 : ℝ) ∈ Set.Icc 0.1 60) := .all ⟨by norm_num, le_rfl⟩
  refine ((d.fill.cavity_close 60 h60 x hw).lower hk).mono ?_
  change K.g.Dom (1 * K.val ^ (-0.31 * a)) _
  dominance only

/-- Sharp comparison at a point of genuine clearance. -/
theorem Clear.sharp (d : Desk) (h : Clear x) (hw : Ev (x ∈ wedge 60)) :
    Gap g0 gHost x (K.val ^ (-80 * theta)) :=
  (low_gap d x).trans <| (wedge_gap d hw).trans <| Gap.of_germ (h.germ d)

end

/-- Ordinary bounds and station comparison to low order. -/
structure Regular (x : ℋ (X 4)) : Prop where
  low : ordinary.Sym cut g0 x 1 1
  star : ordinary.Sym cut gStar x 1 1
  gap : Gap g0 (station.g .inner) x (H.val ^ (-0.30 : ℝ))
  star_gap : Gap gStar (station.g .inner) x (H.val ^ (-0.30 : ℝ))
  wide : Ev (stationI =ᶠ[𝓝 x] station.G .inner)

theorem regular [Ladder] (d : Desk) (hw : Ev (x ∈ work 60))
    (h : Clear x ∨ (Quiet x ∧ Cone (chartInv x) (H.val ^ (-0.01 : ℝ)))) :
    Regular x := by
  have shift : K.g.Dom (K.val ^ (-80 * theta)) (H.val ^ (-0.30 : ℝ)) := by dominance only
  have hs : Gap gStar (station.g .inner) x (H.val ^ (-0.30 : ℝ)) := by
    by_cases hi : Ev (x ∈ wedge 60)
    · exact ((wedge_gap d hi).widen shift).trans <|
        ((wave_small d h).widen (by dominance only)).trans <|
        (host_close d hw).widen (by dominance only)
    · exact cavity_gap d (hw.and <| Ev.not_iff.mpr hi)
  have hg := ((low_gap d x).widen shift).trans hs
  have tiny : ¬ K.Lo 0 (H.val ^ (-0.30 : ℝ)) := by dominance only
  have ord := station_ord d hw
  exact ⟨hg.ordinary tiny ord, hs.ordinary tiny ord, hg, hs, wide_germ d hw⟩

/-! ## Geometry tools -/

theorem work_larger {a b : ℝ} (hw : Ev (x ∈ work a)) (h : a ≤ b) : Ev (x ∈ work b) :=
  hw.mono fun hy => mono_work h hy

namespace Desk

variable (d : Desk)
include d

theorem work_near {a b : ℝ} (ha : a ∈ levels) (hb : b ∈ levels) (hab : a < b)
    (hw : Ev (x ∈ work a)) (h : Close x y) : Ev (y ∈ work b) := by
  obtain ⟨c, hc, bd⟩ := Scale.not_lo_iff.mp h
  exact d.wedge.toRims.work_near ha hb hab hw (by vdom [bd]) hc

theorem pole_wedge (t : ℋ ℝ) {a : ℝ} (ha : a ∈ levels) : Ev (poleAxis t ∈ Ep.wedge a) := by
  obtain ⟨_, h⟩ := d.wedge.geom
  exact h.mono fun h => (h.level _ ha).pole _

theorem wedge_work {a : ℝ} (ha : a ∈ levels) (hw : Ev (x ∈ Ep.wedge a)) :
    Ev (x ∈ work a) := by
  obtain ⟨_, h⟩ := d.wedge.geom
  evt [h, hw]
  exact (h.level _ ha).subset hw

theorem lip (x y : ℋ (X 4)) : ordinary.Dom (dist (chart x) (chart y)) (dist x y) :=
  d.wedge.toRims.chart_dist_dom d.wedge.near_actual x y

theorem lip_inv (x y : ℋ (X 4)) : ordinary.Dom (dist (chartInv x) (chartInv y)) (dist x y) :=
  d.wedge.toRims.unchart_dist_dom d.wedge.near_actual x y

theorem chart_gap (y : ℋ (X 4)) : H.Bd (-0.55) (dist (chart y) (station.orbit.phi y)) := by
  have h : K.g.Dom (chart y - station.orbit.phi y) (H.val ^ (-0.55 : ℝ)) :=
    (d.host.raw.maps.close_chart y).val
  vdom [h]

theorem chart_gap_inv (x : ℋ (X 4)) : H.Bd (-0.55) (dist (chartInv x) (station.orbit.psi x)) := by
  have h : K.g.Dom (chartInv x - station.orbit.psi x) (H.val ^ (-0.55 : ℝ)) :=
    (d.host.raw.maps.close_inv x).val
  vdom [h]

theorem pole_gap (t : ℋ ℝ) : H.Bd (-0.55) (dist (poleAxis t) (station.orbit.ray t)) :=
  d.chart_gap _

end Desk

theorem Desk.off_near (d : Desk) (hx : OffAxis x) (h : Close x y) : OffAxis y := by
  unfold OffAxis at *
  vdom! [hx, h, d.wedge.lip_ray (x 0) (y 0)]

theorem quiet_axis (d : Desk) (hx : ¬ OffAxis x) : Quiet x := by
  intro l t live h
  have hl := (d.spacing.depth.axis live.toHere rule_not_printing).mp live
  exact hx (d.off_near (by exact hl) h)

/-! ## Tube of the axis -/

theorem axis_aligned (d : Desk) (h : H.Bd (-0.01) (rel y)) :
    H.Bd (-0.01) (chart y - station.orbit.ray (chart y 0)) := by
  unfold rel at h
  have hy : H.Bd (-0.01) (dist y (X.cons (y 0) Cyl.focus)) := by
    vdom! [h, dist_cons y (y 0) Cyl.focus]
  have hs : H.Bd (-0.01) (dist (station.orbit.phi y) (station.orbit.ray (chart y 0))) := by
    change H.Bd _ (dist (station.orbit.phi y) (station.orbit.phi (X.cons (y 0) Cyl.focus)))
    vdom [hy, d.wedge.lip_stat y (X.cons (y 0) Cyl.focus)]
  vdom [hs, d.chart_gap y]

theorem axis_inv (d : Desk) (x : ℋ (X 4)) :
    K.g.Dom (rel (chartInv x))
      (H.val ^ (-0.55 : ℝ) + dist x (station.orbit.ray (x 0))) := by
  have pole := d.pole_gap (x 0)
  have hs := d.lip_inv x (poleAxis (x 0))
  unfold poleAxis at hs pole
  evrw [d.left (X.cons (x 0) Cyl.focus)] at hs
  unfold rel
  vdom! [hs, pole, dist_cons (chartInv x) (x 0) Cyl.focus]

theorem axis_regular [Ladder] (d : Desk) (h : H.Bd (-0.01) (x - station.orbit.ray (x 0))) :
    Ev (x ∈ work 1) ∧ Regular x := by
  have hw : Ev (x ∈ work 1) := by
    have half : (0.5 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩
    have hx : Close (poleAxis (x 0)) x := by vdom [h, d.pole_gap (x 0)]
    exact d.work_near half levOne (by norm_num)
      (d.wedge_work half (d.pole_wedge _ half)) hx
  refine ⟨hw, regular d (work_larger hw (by norm_num)) (Or.inr ⟨quiet_axis d ?_, ?_⟩)⟩
  · unfold OffAxis
    vdom! [h]
  · unfold Cone
    vdom! [h, axis_inv d x]

theorem pole_sharp [Ladder] (d : Desk) (t : ℋ ℝ) :
    Gap g0 gHost (poleAxis t) (K.val ^ (-80 * theta)) := by
  have he : Ev (rel (chartInv (poleAxis t)) = 0) := by
    unfold poleAxis rel
    evrw [d.left (X.cons t Cyl.focus)]
    simp [X.tail_cons]
  have q : Quiet (poleAxis t) := by
    apply quiet_axis d
    rw [d.wedge.off_actual]
    change ¬ K.Lo 0 (rel _)
    dominance only [he]
  exact (Clear.of_cone d q (by unfold Cone; dominance only [he])).sharp d (d.pole_wedge t (levN 60))

private theorem axis_zone (t : ℋ ℝ) :
    Ev (X.cons t Cyl.focus ∈ Spool.plain.slow.zone) := by
  evt []
  change rho rates (X.tail (rel _)) ≤ rimTail ∧ |rel _ 0| ≤
    (0.01 * 100 * rimWidth - -0.05 * rimWidth + 2) * rimTail
  simp only [rel, X.tail_cons, sub_self, X.tail_zero, rho_zero, Pi.zero_apply, abs_zero]
  exact ⟨rimTail_pos.le, mul_nonneg (by price only [rimWidth_pos]) rimTail_pos.le⟩

theorem pole_part [Ladder] (d : Desk) (t : ℋ ℝ) :
    Gap g0 (gPartOn tuned) (poleAxis t) (K.val ^ (-80 * theta)) := by
  apply (pole_sharp d t).trans
  have hz : Ev (chartInv (poleAxis t) ∈ Spool.plain.slow.zone) := by
    unfold poleAxis
    evrw [d.left (X.cons t Cyl.focus)]
    exact axis_zone t
  have hg := host_ord d (poleAxis t)
  have hp := (d.tape.part.low_lab hz).lower cut_le_host
  refine ⟨(hg.sub hp).uc, fun w hw _ => ?_⟩
  have he : Ev (pds w (gHost - gPartOn tuned) (poleAxis t) = 0) := by
    evt [d.tape.part.axis_tape, hg.uc _ hw, hp.uc _ hw] with eqn hg hp
    exact (pds_sub w hg hp).trans <| sub_eq_zero.mpr <|
      congrFun (eqn t) ⟨w, by exact_mod_cast hw.trans cut_le_host⟩
  dominance only [he]

/-! ## Literal holes -/

theorem nice_germ (d : Desk) (hx : OffAxis x) (q : Quiet x) :
    Ev (gUNiceOn tuned =ᶠ[𝓝 x] gHostNiceOn tuned) := by
  have he : Ev (∀ y, y ∈ Metric.ball x glossRad → gU y = gHost y) := by
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
    have hr : ¬ K.Lo 0 glossRad := by
      unfold glossRad
      dominance only [narrowSize_negl]
    have hn : Close x y := by vdom [hy, hr]
    have clear := Clear.of_far d (q.near (by vdom [hn])) (d.off_near hx hn)
    exact (clear.germ d).mono fun h => h.eq_of_nhds
  exact he.mono fun h => narrow_local (fun _ => h _)

structure Window (x : ℋ (X 4)) : Prop extends Regular x where
  macro_at : EuMacro tuned x
  eq_host : Ev (g0 =ᶠ[𝓝 x] gHostNiceOn tuned)
  eq_uncut : Ev (g0 =ᶠ[𝓝 x] gUNiceOn tuned)

theorem window [Ladder] (d : Desk) (q : Quiet x) (hx : Spacious x) (hw : Ev (x ∈ work 58)) :
    Window x := by
  have sep : ¬ Cv (dist x (station.orbit.ray (x 0))) 0 :=
    fun h => cv_zero_iff.mp h (hx.trans .self_norm)
  obtain ⟨hm, he⟩ := low_exact d.low d.wedge d.fill hw sep
  refine ⟨regular d (work_larger hw (by norm_num)) (.inl (Clear.of_far d q hx.off)), hm, ?_, he⟩
  exact (he.and (nice_germ d hx.off q)).mono fun h => h.1.trans h.2

/-! ## Gates -/

theorem Desk.knot (d : Desk) {k : ℋ Knot} (hk : Ev k.Ok) :
    Spacious k.pt ∧ Ev (k.pt ∈ work 1) := by
  obtain ⟨C, hc, ha⟩ := d.spacing.atlas_pos
  refine ⟨.knot d.spacing hk, ?_⟩
  obtain ⟨B, hr⟩ := d.wedge.point
  evt [ha, hk, hr]
  have ins := (ha.knot hk).inside.trans (neg_nonpos.mpr <| inv_nonneg.mpr hc.le)
  exact interior_subset <| (hr.work _ levOne).inside _ ins
    (Metric.mem_closedBall_self (div_nonneg hr.delta.le (zero_le_one.trans hr.one_le)))

variable {a : ℋ Addr}

theorem Desk.gate (d : Desk) (ha : Ev (a ∈ board.gates)) (j : ℋ ℤ) :
    Quiet (gatePt a j) ∧ Spacious (gatePt a j) ∧ Ev (gatePt a j ∈ work 1) := by
  have hk : Ev (Knot.gate a j).Ok := ha
  have kp := d.knot hk
  refine ⟨?_, kp⟩
  intro l t live close
  have he := d.spacing.silence.knot live.toHere hk close
  exact Ev.const_iff.mp (he.mono fun h => by cases h)

theorem gate_window [Ladder] (d : Desk) (ha : Ev (a ∈ board.gates)) (j : ℋ ℤ)
    (hx : ¬ K.Lo 0 (x - ((seat a).x + X.cons (mark j) 0))) :
    Window x := by
  have h : Close (gatePt a j) x := by vdom [hx, d.seated.gate_pt ha j]
  have e : Close x (gatePt a j) := by vdom [h]
  obtain ⟨q, away, hw⟩ := d.gate ha j
  exact window d (q.near e) (away.move d.wedge.toRims e)
    (d.work_near levOne (levN 58) (by norm_num) hw h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance
