module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Base
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Panel
import OAI.Analysis.AsymptoticField.Tropical.Matrix
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.MovingDomain.KernelBoundsOnDiscs

/-!
# Companion placements: through-slip and frame estimates

Geometry for the resetting, flat and dipping pieces (Paper III RX.e).
A companion lives at **one depth**, so can be treated just like a
well-controlled pure leg. On the dip we'll use two different
companions, one to *extend* each active-lane placement.

Here:

* `Companion` and core estimates (panel, slip),
* depth-stamp effects and frame estimates from tolerances,
* geometry for the offset prices,
* slip inversion.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters
open SpatialIntegral Tropical
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Sloop
open Analysis.AsymptoticField MovingDomain Asymptotic.Wind Cadence WindingPlacement BufferedCylinder
open VorticityClearance NonlinearStack Set
open scoped FastCol Matrix Matrix.Norms.Elementwise
namespace Helm

section Placement

/-!
## Active placements on the short legs of the clearance

A common geometry for three placements:

* the pure panel itself,
* the actual motion in resetting coordinates (panel with slip),
* its analogue in dipping coordinates (traversing the ball), as needed
  on active labels in the dipping room.

Each such placement, on **all** labels (perhaps as an extension), is
a companion to its panel: regular at orientation offsets, at the
section widths, and in time. It agrees to a given tolerance with the
panel. The tolerance is chosen so *even after differentiating to
get depth-normalized distortion* we retain a close approximation.
-/

variable [Scale] [p : Params]

open Metric

/-- Temporal × aperture (unturned) widths. -/
def broad (Z : ℝ) : Set (𝓡 × AsymptoticVector3) :=
  closedBall 0 spanT ×ˢ rowDirs Z

/-- Temporal × section widths. -/
def narrow (Z : ℝ) : Set (𝓡 × AsymptoticVector3) :=
  closedBall 0 spanT ×ˢ lineDirs Z

/-- Factor to go from narrow-width position costs to normalized
frame costs. -/
def gear (v : Voyage) := max (v.R * rate 485) (v.Z / v.R ^ 2)

/-- Position tolerance. -/
abbrev error (v : Voyage) := Real.exp (-0.007 * Cadence.delta) / gear v

variable {I : Type} {J : ℕ}

/-- Ignore offset. -/
def still (S : Path) : Scroll I := fun p => S (p.1, p.2.2)

/-- Seat seen at one time. -/
abbrev see (Y : Scroll I) (t : 𝓡) : VorticityClearance.Field I AsymptoticVector3 :=
  fun σ x => Y (t, σ, x)

wvariable LaunchLabels.Address

/-- A weaker form of Afloat: allow also depths and prices as in
the dipping room. -/
structure Smooth (v : Voyage) : Prop where
  time : Timely spanT v.leg
  pane : Pane (fun _ => v.R) v.leg.J (Function.curry v.S) v.c
  deep : 1 ≤ v.R
  wax : waxZ ≤ v.Z
  wide : v.R ^ 2 * rate 490 ≤ v.Z

section
wvariable Material.Farm

/-- Change from a panel which retains aperture regularity, label
injectivity, and a small position error. Each condition is stable
under controlled slip. -/
structure Companion [Fintype I] [DecidableEq I] (b : Banner I J)
    (v : Voyage) (Y : Scroll I) : Prop extends Smooth v where
  named : Named b
  tame : Tame (v.leg.J ×ˢ stage I) (closedBall 0 spanT ×ˢ stageDirs I v.Z) Y 1
  good {t} : t ∈ v.leg.J → Good b workspace v.Z (see Y t)
  inj {t} : t ∈ v.leg.J → ∀ σ, InjOn (see Y t σ) workspace
  close {t} : t ∈ v.leg.J → ∀ σ, ∀ x ∈ workspace,
    ‖Y (t, σ, x) - v.S (t, x)‖ ≤ error v

end

variable {v : Voyage} {t : 𝓡}

lemma Smooth.pos (h : Smooth v) : 0 < v.R := lt_of_lt_of_le one_pos h.deep

lemma Smooth.zpos (h : Smooth v) : 0 < v.Z :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) h.wax

lemma Smooth.gear_pos (h : Smooth v) : 0 < gear v :=
  lt_of_lt_of_le (mul_pos h.pos (Real.exp_pos _)) (le_max_left ..)

omit [LaunchLabels.Address] in
private lemma balanced_row {Z} {v : AsymptoticVector3} (hv : v ∈ rowDirs Z)
    {r : 𝓡} (hr : ‖r‖ ≤ 1) : r • v ∈ rowDirs Z := by
  exact ⟨um_smul_left hr hv.1, um_smul_left hr hv.2⟩

wvariable HarmonicTransfer.FarApart

theorem seaworthy (h : Afloat v) : Smooth v :=
  ⟨h.time, h.pane, h.one, h.wax, h.wide⟩

namespace Smooth

variable (h : Smooth v)
include h

private lemma pair_width : broad v.Z ⊆ pairPanel v.R :=
  fun _ m =>
    ⟨(mem_closedBall_zero_iff.mp m.1).trans (by tfast),
     (norm_hor_le _).trans (m.2.1.trans (by tfast)),
     m.2.2.trans (by trop [h.wide, h.pos])⟩

theorem widths : broad v.Z ⊆ widePanel v.R :=
  h.pair_width.trans (panel_mono (by trop [h.deep]) (by trop [h.pos]))

section
wvariable YardLaws

theorem region : DiscRegion 𝓡 (v.leg.J ×ˢ workspace) (broad v.Z) := by
  refine h.time.region.prod ⟨?_, fun _ _ hx hd _ hr => work_row hx (balanced_row hd hr.le)⟩
  exact Filter.mem_of_superset (lineRegion h.zpos).nhds line_row

lemma broad_date {d : 𝓡} (hd : ‖d‖ ≤ spanT) : (d, 0) ∈ broad v.Z :=
  ⟨mem_closedBall_zero_iff.mpr hd, (mem_of_mem_nhds h.region.nhds).2⟩

end

wvariable ReferenceMotion.Plate.OnScreen LaunchLabels.AddressOK

theorem broad_tame : Tame (v.leg.J ×ˢ workspace) (broad v.Z) v.S 1 where
  reg := h.pane.reg.mono (prod_mono .rfl work_disk)
  jet m := ((h.pane.at' m.1).jet (work_disk m.2)).mono_set h.widths

wvariable YardLaws

theorem discs : DiscMap 𝓡 (v.leg.J ×ˢ workspace) (broad v.Z) v.S 1 :=
  DiscMap.of_cjet h.region h.broad_tame.reg (@h.broad_tame.jet)

theorem pair (ht : t ∈ v.leg.J) {x y} (hx : x ∈ workspace) (hy : y ∈ workspace)
    {a} (ha : a ∈ broad v.Z) :
    BDisc (fun z : 𝓡 => v.S ((t, x) + z • a) - v.S ((t, y) + z • a))
      ‖v.S (t, x) - v.S (t, y)‖ :=
  Asymptotic.pair_bdisc h.region h.broad_tame.reg (@h.broad_tame.jet) ht hx hy
    (((h.pane.at' ht).pair (work_disk hx) (work_disk hy)).mono_set h.pair_width) ha

end Smooth

/-! ## Companions -/

wvariable YardLaws

variable [Fintype I] [DecidableEq I] {b : Banner I J} {Y w : Scroll I}

lemma Companion.region (c : Companion b v Y) :
    DiscRegion 𝓡 (v.leg.J ×ˢ workspace) (narrow v.Z) :=
  c.time.region.prod (lineRegion c.zpos)

lemma Companion.section_tame (c : Companion b v Y) (σ) :
    Tame (v.leg.J ×ˢ workspace) (narrow v.Z) (sectionAt Y σ) 1 where
  reg := c.tame.reg.comp
    (RegularOn.id.fst.prod ((RegularOn.const σ).prod RegularOn.id.snd))
    (fun _ m => ⟨m.1, trivial, m.2⟩)
  jet m :=
    have h := mem_of_mem_nhds c.region.nhds
    JetBound.comp (f := fun z : 𝓡 × AsymptoticVector3 => (z.1, σ, z.2)) (g := Y)
      (c.tame.jet ⟨m.1, trivial, m.2⟩)
      ((positiveOrderJetBound_fst (S := narrow v.Z) h.1 (fun _ d => d.1)).prod
        ((PositiveOrderJetBound.const σ
          (mem_closedBall_self (by tfast : 0 ≤ VorticityClearance.angularRate⁻¹))).prod
          (positiveOrderJetBound_snd (S := narrow v.Z) h.2 (fun _ d => d.2))))

wvariable Optics

private lemma tame_of_slices (n : Named b) (h : Smooth v) {g : Scroll I}
    (ni : NearlyInternalOn g (v.leg.J ×ˢ stage I))
    (bound : ∀ p ∈ v.leg.J ×ˢ stage I, ‖g p‖ ≤ 1)
    (cost : ∀ x ∈ stage I,
      Reads v.leg.J (closedBall 0 spanT) (fun t => g (t, x)))
    (good : ∀ t ∈ v.leg.J, Good b workspace v.Z (see g t)) :
    Tame (v.leg.J ×ˢ stage I) (closedBall 0 spanT ×ˢ stageDirs I v.Z) g 1 :=
  have stage := stageRegion (I := I) h.zpos
  Reads.tamePair h.time.region stage ni bound cost (fun t ht =>
    (tame_of_good (f := slice g t) (n.lens h.wax) (good t ht) zero_le_one
      (fun _ hx => bound _ ⟨ht, hx⟩)).reads stage)

/-- Criterion in the yaw-independent case. -/
theorem companion_still (n : Named b) (h : Smooth v) {S : Path}
    (s : Tame (v.leg.J ×ˢ workspace) (broad v.Z) S 1)
    (inj : ∀ t ∈ v.leg.J, InjOn (MovingDomain.freeze S t) workspace)
    (close : ∀ p ∈ v.leg.J ×ˢ workspace, ‖S p - v.S p‖ ≤ error v) :
    Companion b v (still S) := by
  have good t (ht : t ∈ v.leg.J) : Good b workspace v.Z (see (still S) t) :=
    let right := s.right (mem_of_mem_nhds h.region.nhds) ht
    (n.lens h.wax).book.base right.reg (@right.jet)
  refine ⟨h, n, tame_of_slices n h ?_ (fun _ m => s.bound ⟨m.1, m.2.2⟩) ?_ good,
    fun ht => good _ ht, fun ht _ => inj _ ht,
    fun ht _ _ hx => close _ ⟨ht, hx⟩⟩
  · exact s.reg.ni.comp
      (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.snd) fun _ m => ⟨m.1, m.2.2⟩
  · exact fun _ m =>
      (s.left (mem_of_mem_nhds h.region.nhds) m.2).reads h.time.region

section Canonical
wvariable ReferenceMotion.Plate.OnScreen LaunchLabels.AddressOK

theorem companion_panel (n : Named b) (h : Smooth v) :
    Companion b v (still v.S) :=
  companion_still n h h.broad_tame (fun _ ht => (h.pane.at' ht).inj.mono work_disk)
    (fun _ _ => by rw [sub_self, norm_zero]; exact div_nonneg (Real.exp_pos _).le h.gear_pos.le)

end Canonical

omit [LaunchLabels.Address] in
/-- Fund a constant slip (also used on the dipping extension). -/
theorem fund_const (n : Named b) {R Z} (g : Prices R Z) {w : State I}
    (hw : Stowed b Z R w) (l) :
    Funded spanT l (stage I) (Stowed b Z R) (fun p => w p.2) where
  ni := (hw.tame n g).reg.ni.comp NearlyInternalOn.id.snd fun _ mp => mp.2
  spent _ := hw
  cost _ _ _ x _ := Disc.const (w x)

/-- Move by a slip. -/
def shift (Y w : Scroll I) : Scroll I :=
  fun p => Y (p.1, p.2.1, p.2.2 + w p)

/-- The geometry follows the slip, if the panel itself charges
at most the tolerance for the label change. -/
theorem Companion.slipped (c : Companion b v Y)
    {R} (g : Prices R v.Z)
    (hw : Funded spanT v.leg (stage I) (Stowed b v.Z R) w)
    (inj : ∀ t ∈ v.leg.J, ∀ σ, InjOn (fun x => x + w (t, σ, x)) workspace)
    (charge : ∀ t ∈ v.leg.J, ∀ x ∈ workspace, ∀ a ∈ reach R,
      ‖v.S (t, x + a) - v.S (t, x)‖ ≤ error v) :
    Companion b v (shift Y w) := by
  have bound t (ht : t ∈ v.leg.J) σ x (hx : x ∈ workspace) : w (t, σ, x) ∈ reach R :=
    (hw.spent ht).bound (σ, x) ⟨trivial, hx⟩
  have m t (ht : t ∈ v.leg.J) σ : MapsTo (fun x => x + w (t, σ, x)) workspace workspace :=
    fun _ hx => (hw.spent ht).work g σ hx
  have eye := c.named.lens c.wax
  have good t (ht : t ∈ v.leg.J) : Good b workspace v.Z (see (shift Y w) t) :=
    (eye.book.rules (c.good ht)).shift eye.width le_rfl (hw.spent ht).good
      (fun σ _ hx => (g.reach_norm (bound t ht σ _ hx)).trans_lt g.reach_x)
      (fun σ _ hx => (bound t ht σ _ hx).2.trans_lt g.reach_z)
  refine ⟨c.toSmooth, c.named, tame_of_slices c.named c.toSmooth ?_ ?_ ?_ good,
    fun ht => good _ ht, fun ht σ => (c.inj ht σ).comp (inj _ ht σ) (m _ ht σ), ?_⟩
  · exact c.tame.reg.ni.comp (NearlyInternalOn.id.fst.prod
      (NearlyInternalOn.id.snd.fst.prod (NearlyInternalOn.id.snd.snd.add hw.ni)))
      fun _ mp => ⟨mp.1, trivial, m _ mp.1 _ mp.2.2⟩
  · exact fun _ mp => c.tame.bound ⟨mp.1, trivial, m _ mp.1 _ mp.2.2⟩
  · rintro ⟨σ, x⟩ mx t ht d hd
    have s := c.section_tame σ
    have zero := mem_of_mem_nhds c.region.nhds
    exact disc_shift c.zpos
      (f := fun z => see Y (t + z * d) σ)
      (fun _ hz => s.right zero (c.time.region.add_smul ht hd hz))
      (fun _ hy => (s.left zero hy).reads c.time.region ht d hd)
      (hw.cost ht d (mem_closedBall_zero_iff.mp hd) _ mx)
      (fun _ hz => g.reach_line (bound _ (c.time.region.add_smul ht hd hz) σ x mx.2))
      mx.2
  · intro t ht σ x hx
    exact um_trans (c.close ht σ _ (m _ ht σ hx))
      (charge t ht x hx _ (bound t ht σ x hx))

end Placement

section Frames

/-!
## Frames through resetting coordinates

Normalization by a depth stamp. The stamp can also be a nearby one
(two stamps across a cut differ by at most a buckle). The price
of passing to the frame is figured at the spatial clearance widths
on the **difference**, hence against a small physical amplitude budget.
In contrast the panel frame itself comes with wide-width prices.

This pays for both the frame and its velocity to good tolerance,
including comparisons across label moves and arbitrary pitch changes.
-/

variable [Scale] [p : Params]

open Metric
open scoped MatRules

/-- Scale ambiguity from neighboring cuts. -/
def Buckled (v : Voyage) (d : ℝ) :=
  d ≤ buckle * v.R ∧ v.R ≤ buckle * d

/-- Step costing C in wide panel units and well within workspace
horizontal tolerances. -/
structure Step (v : Voyage) (C : ℝ) (a : AsymptoticVector3) : Prop where
  pos : 0 < C
  near : ‖a‖ ≤ Real.exp (-p.B 281)
  hor : ‖PlanarIsometry.hor a‖ ≤ C * (v.R * spaceW)
  axis : ‖a 2‖ ≤ C * ((v.R ^ 2)⁻¹ * spaceW)

variable {v : Voyage} {t : 𝓡} {x : AsymptoticVector3} {d C : ℝ}

open scoped Topology

section Across

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E]
variable {f g : 𝓡 × AsymptoticVector3 → E} {A : ℝ}

omit p in
private lemma temporal_diff {P : Set (𝓡 × AsymptoticVector3)} {T} {x : 𝓡 × AsymptoticVector3}
    (h : JetBound P (f - g) x A) (rf : RegularAt f x) (rg : RegularAt g x) (hp : 0 < T)
    (hs : ∀ t, ‖t‖ ≤ T → (t, 0) ∈ P) :
    ‖MovingDomain.dot f x - MovingDomain.dot g x‖ ≤ A / T := by
  rw [← rf.cdr.dirDerivWithin_sub rg.cdr]
  exact (h.dirDerivWithin_left_one hp hs).norm

omit p in
private lemma vel_frame {Y : Path} {q}
    (r : RegularAt Y q) :
    normFrame (MovingDomain.dot Y) d q = MovingDomain.dot (normFrame Y d) q :=
  (Geo.dirDerivWithin_fb r d (1, 0)).symm

wvariable YardLaws

private lemma across [ModelVectorSpace E E₀]
    (time : Timely spanT v.leg)
    (h : Tame (v.leg.J ×ˢ workspace) (widePanel v.R) f A)
    (ht : t ∈ v.leg.J) (hx : x ∈ workspace)
    {a} (s : Step v C a) :
    ‖f (t, x + a) - f (t, x)‖ ≤ A * C := by
  have seg (u : 𝓡) (hu : u ∈ Icc 0 1) :
      (t, x) + u • ((0, a) : 𝓡 × AsymptoticVector3) ∈ v.leg.J ×ˢ workspace := by
    have n : ‖u‖ ≤ 1 := (norm_mono hu.1 hu.2).trans_eq norm_one
    refine ⟨by simpa, YardLaws.add hx ?_⟩
    exact um_smul_left n s.near
  rw [show (t, x + a) = (t, x) + (0, a) by simp]
  obtain ⟨r, e⟩ := NormSurj.exists_eq (K := 𝓡) (inv_pos.mpr s.pos)
  rw [← div_inv_eq_mul, ← e]
  refine (h.reg.translate_jetNorm (time.op.isOpen.prod work_open.isOpen) seg
    (fun u hu => h.jet (seg u hu))
    (norm_pos_iff.mp (e.symm ▸ inv_pos.mpr s.pos)) ?_).norm
  rw [Prod.smul_mk, smul_zero]
  exact ⟨norm_zero.trans_le (Real.exp_pos _).le,
    by rw [map_smul, norm_smul, e]; exact (inv_mul_le_iff₀ s.pos).mpr s.hor,
    by dsimp only; rw [Pi.smul_apply, norm_smul, e]; exact (inv_mul_le_iff₀ s.pos).mpr s.axis⟩

end Across

abbrev trim := Real.exp (p.S 224)

wvariable HarmonicTransfer.FarApart LaunchLabels.Address

namespace Smooth
variable (h : Smooth v)
include h

theorem buckle_self : Buckled v v.R :=
  let le : v.R ≤ buckle * v.R := by trop [h.deep]
  ⟨le, le⟩

omit [HarmonicTransfer.FarApart] in
theorem pos_of (b : Buckled v d) : 0 < d :=
  pos_of_mul_pos_right (lt_of_lt_of_le h.pos b.2) (Real.exp_pos _).le

wvariable ReferenceMotion.Plate.OnScreen LaunchLabels.AddressOK

private theorem wide_tame : Tame (v.leg.J ×ˢ workspace) (widePanel v.R) v.S 1 :=
  ⟨h.broad_tame.reg, fun m => (h.pane.at' m.1).jet (work_disk m.2)⟩

wvariable YardLaws

theorem lip (ht : t ∈ v.leg.J) (hx : x ∈ workspace)
    {a} (s : Step v C a) : ‖v.S (t, x + a) - v.S (t, x)‖ ≤ C := by
  simpa only [one_mul] using across h.time h.wide_tame ht hx s

theorem frame_tame (b : Buckled v d) :
    Tame (v.leg.J ×ˢ workspace) (widePanel v.R) (normFrame v.S d) trim where
  reg := Geo.reg_fb h.wide_tame.reg h.region.isOpen d
  jet m := by
    rw [← mul_one trim]
    exact panel_bar (h.wide_tame.jet m) (h.pos_of b) (by tfast)
      (by trop [h.deep, b.1]) (by trop [h.deep, b.2, h.pos_of b])

private theorem vel_tame (b : Buckled v d) :
    Tame (v.leg.J ×ˢ workspace) (widePanel v.R)
      (MovingDomain.dot (normFrame v.S d)) (trim / timeW) where
  reg := (h.frame_tame b).reg.timeDot h.region.isOpen
  jet m := ((h.frame_tame b).jet m).dirDerivWithin_left_one (Real.exp_pos _) (fun _ ht =>
    ⟨ht, (h.widths (mem_of_mem_nhds h.region.nhds)).2⟩)

end Smooth

section Narrow
omit [LaunchLabels.Address]

theorem narrow_le (Z) : narrow Z ⊆ broad Z := prod_mono .rfl line_row

end Narrow

wvariable YardLaws ReferenceMotion.Plate.OnScreen LaunchLabels.AddressOK

namespace Companion
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J} {Y : Scroll I}

variable (c : Companion b v Y) (σ : Yaw I)
include c

private theorem gap :
    Tame (v.leg.J ×ˢ workspace) (narrow v.Z) (sectionAt Y σ - v.S) (error v) := by
  have a := c.section_tame σ
  have b := c.broad_tame
  refine Tame.revalue (A := max 1 1) ⟨a.reg.sub b.reg,
    fun m => (a.jet m).sub ((b.jet m).mono_set (narrow_le _))⟩
    c.region (fun _ m => c.close m.1 σ _ m.2)

private theorem bar_gap (bk : Buckled v d) {q} (m : q ∈ v.leg.J ×ˢ workspace) :
    JetBound (narrow v.Z) (normFrame (sectionAt Y σ) d - normFrame v.S d) q
      (Real.exp (-0.006 * Cadence.delta)) := by
  have f := (c.gap σ).jet m
  have pd := c.pos_of bk
  have pk : 0 < buckle ^ 2 * gear v := mul_pos (by tfast) c.gear_pos
  have costs : ∀ a ∈ window (d / (buckle ^ 2 * gear v)) ((d ^ 2)⁻¹ / (buckle ^ 2 * gear v)),
      ((0, a) : 𝓡 × AsymptoticVector3) ∈ narrow v.Z := by
    rw [narrow, line_eq c.wax]
    exact fun _ h => ⟨mem_closedBall_self (by tfast), window_mono
      (by unfold gear; trop [bk.1, c.deep]) (by unfold gear; trop [bk.2, c.deep, c.zpos]) h⟩
  have e := window_bar f pd pk costs
  refine (e.mono (by trop [c.gear_pos])).congr ?_
  filter_upwards [c.region.isOpen.mem_nhds m] with y hy
  have s := MovingDomain.frame_sub ((c.section_tame σ).jet hy).reg (c.broad_tame.jet hy).reg
  change _ * _ - _ * _ = MovingDomain.frame (fun x => _ - _) y * _
  rw [s, sub_mul]

theorem near (bk : Buckled v d) (ht : t ∈ v.leg.J) (hx : x ∈ workspace) :
    Near (sectionAt Y σ) v.S t x d := by
  have m : (t, x) ∈ v.leg.J ×ˢ workspace := ⟨ht, hx⟩
  have narrow_time : ∀ r, ‖r‖ ≤ spanT → (r, 0) ∈ narrow v.Z :=
    fun _ h => ⟨mem_closedBall_zero_iff.mpr h, (mem_of_mem_nhds c.region.nhds).2⟩
  have ry := ((c.section_tame σ).jet m).reg
  have rs := (c.broad_tame.jet m).reg
  have pd := c.pos_of bk
  have gap := (c.gap σ).jet m
  have bgap := c.bar_gap σ bk m
  have paid : error v / spanT ≤ tiny / d := by
    unfold error gear
    trop [pd, bk.1, c.deep]
  have cheap : error v ≤ error v / spanT := by trop [c.gear_pos]
  refine ⟨gap.norm.trans (cheap.trans paid),
    (temporal_diff gap ry rs c.time.pos narrow_time).trans paid,
    bgap.norm.trans (by tfast), ?_⟩
  rw [vel_frame ry, vel_frame rs]
  exact (temporal_diff bgap (ry.frame.matMul (.const _)) (rs.frame.matMul (.const _))
    c.time.pos narrow_time).trans (by tfast)

private lemma bar_jet (bk : Buckled v d) {q} (m : q ∈ v.leg.J ×ˢ workspace) :
    JetBound (narrow v.Z) (normFrame (sectionAt Y σ) d) q trim := by
  have a := ((c.frame_tame bk).jet m).mono_set ((narrow_le _).trans c.widths)
  exact (((c.bar_gap σ bk m).add a).mono (by trop [])).congr
    (Filter.Eventually.of_forall (fun _ => (sub_add_cancel _ _).symm))

theorem norm_det (ht : t ∈ v.leg.J) (hx : x ∈ workspace) :
    ‖(MovingDomain.frame (sectionAt Y σ) (t, x)).det‖ = 1 := by
  have m : (t, x) ∈ v.leg.J ×ˢ workspace := ⟨ht, hx⟩
  let A := normFrame (sectionAt Y σ) v.R (t, x)
  let B := normFrame v.S v.R (t, x)
  have nB : ‖B‖ ≤ trim := (c.frame_tame c.buckle_self).bound m
  have sub : ‖A - B‖ ≤ tiny := (c.near σ c.buckle_self ht hx).mat
  have detB : B.det = 1 :=
    (Geo.det_bar ..).trans ((c.pane.at' ht).det (work_disk hx))
  rw [← Geo.det_bar v.R]
  change ‖A.det‖ = _
  have unit : ‖B.det‖ = 1 := by rw [detB, norm_one]
  have diff : ‖A.det - B.det‖ < 1 := by trop [nB, sub]
  trop [unit, diff]

theorem low_price (bk : Buckled v d) {Z} (hz : v.Z ≤ Z)
    (ht : t ∈ v.leg.J) (hx : x ∈ workspace) :
    Low (sectionAt Y σ) t x d Z := by
  have m : (t, x) ∈ v.leg.J ×ˢ workspace := ⟨ht, hx⟩
  have widths : levels secX Z ⊆ narrow v.Z := by
    rw [narrow, line_eq c.wax]
    exact prod_mono (fun _ h => mem_closedBall_zero_iff.mpr (le_trans h (by tfast)))
      (window_mono (by tfast) (inv_anti₀ c.zpos hz))
  have frame := c.bar_jet σ bk m
  refine ⟨((c.section_tame σ).jet m).mono_set widths,
    (frame.mono_set widths).mono (by tfast), ?_⟩
  have det : ‖(normFrame (sectionAt Y σ) d (t, x)).det‖ = 1 := by
    rw [normFrame, Geo.det_bar, c.norm_det σ ht hx]
  trop [det, frame.norm]

theorem stable (bk : Buckled v d) {Z} (hz : v.Z ≤ Z)
    (τ : Yaw I) (ht : t ∈ v.leg.J) (hx : x ∈ workspace) :
    Stable workspace (sectionAt Y σ) (sectionAt Y τ) t x d Z := by
  intro y hy he
  have step : Step v (rate 430)⁻¹ (y - x) := by
    refine ⟨by tfast, ?_, he.1.trans (by trop [c.deep]), he.2.trans (by trop [hz, c.wide, c.deep])⟩
    rw [norm_asymptoticVector3]
    exact max_le (he.1.trans (by tfast)) (he.2.trans (by trop [hz, c.wax]))
  have left := c.near σ bk ht hx
  have right := c.near τ bk ht hy
  have save : tiny ≤ Real.exp (-p.B 400) := by tfast
  constructor
  · refine um_trans' (left.mat.trans save) (um_trans (right.mat.trans save) ?_)
    have p := across c.time (c.frame_tame bk) ht hx step
    rw [add_sub_cancel] at p
    exact p.trans (by tfast)
  · refine um_trans' (left.mat_dot.trans save) (um_trans (right.mat_dot.trans save) ?_)
    rw [vel_frame (c.broad_tame.jet ⟨ht, hy⟩).reg, vel_frame (c.broad_tame.jet ⟨ht, hx⟩).reg]
    have p := across c.time (c.vel_tame bk) ht hx step
    rw [add_sub_cancel] at p
    exact p.trans (by tfast)

end Companion

end Frames

section Roses

/-!
## Roses and the pure-panel aperture estimate

The extension on which lanes are evaluated has the needed relative
orientations: all perturbations through offsets are close after
normalization in the same frame. If testing vertical shifts as well,
this uses narrower vertical widths. For the pure panel we have instead
the direct synchronized pair argument all the way through.
-/

variable [Scale] [p : Params]

open Metric
open scoped MatRules

wvariable HarmonicTransfer.FarApart YardLaws ReferenceMotion.Plate.OnScreen LaunchLabels.AddressOK

variable {v : Voyage} {t : 𝓡} {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J}

namespace Companion
variable {Y : Scroll I} (c : Companion b v Y) (ht : t ∈ v.leg.J)
include c ht

lemma pose (σ) : IsChange workspace (see Y t σ) where
  op := work_open
  reg := ((c.section_tame σ).right (mem_of_mem_nhds c.region.nhds) ht).reg
  inj := c.inj ht σ
  det _ hx := norm_pos_iff.mp (one_pos.trans_le (c.norm_det σ ht hx).ge)

lemma angles (i σ τ) {x} (hx : x ∈ workspace) :
    ‖see Y t σ x - see Y t τ x‖ ≤ length b i * rate 468 / v.R := by
  have r : tiny / v.R ≤ length b i * rate 468 / v.R := by
    trop [c.named.ticket.long i, c.pos]
  exact um_trans' ((c.near σ c.buckle_self ht hx).pos.trans r)
    ((c.near τ c.buckle_self ht hx).pos.trans r)

/-- All comparisons are through arbitrary orientations; no need
for turned offsets. -/
lemma rose {tall : Prop} {Z} (hz : v.Z ≤ Z) (extra : tall → v.R ^ 3 * rate 490 ≤ Z) :
    Rose b Z v.R (see Y t) tall where
  deep := c.deep
  pose σ := c.named.stage.symm ▸ c.pose ht σ
  horizontal σ x mx j hj := by
    have hx : x ∈ workspace := c.named.stage ▸ mx
    let F := jacobianWithin univ (see Y t σ) x
    have bnd : ‖Geo.bar v.R F‖ ≤ low := (c.low_price σ c.buckle_self hz ht hx).frame.norm
    have e : F.col j = F *ᵥ asymptoticUnitVec j := by simp [asymptoticUnitVec, Matrix.mulVec_single]
    rw [e]
    exact (Geo.bar_mulVec_box c.pos bnd (Geo.box_horizontal c.pos hj)).trans
      (by trop [c.pos])
  inverse σ x mx := by
    have hx : x ∈ workspace := c.named.stage ▸ mx
    exact (Geo.norm_inv_of_bar c.deep (c.low_price σ c.buckle_self hz ht hx).inv).trans
      (by trop [c.pos])
  fee {x y σ τ} mx my hs h _ := by
    have hx : x ∈ workspace := c.named.stage ▸ mx
    have hy : y ∈ workspace := c.named.stage ▸ my
    constructor
    · have step : Step v (rate 390 * v.R)⁻¹ (y - x) := by
        have r := c.pos
        refine ⟨by positivity, hs.1.le.trans (by tfast),
          (norm_hor_le _).trans (hs.1.le.trans (by trop [r])), ?_⟩
        rcases h with h | h
        · rw [Pi.sub_apply, h, sub_self, norm_zero]; positivity
        · exact hs.2.le.trans (by trop [extra h, r])
      have r : tiny / v.R ≤ (rate 390 * v.R)⁻¹ := by trop [c.pos]
      apply um_trans ((c.near τ c.buckle_self ht hy).pos.trans r)
      have u := c.lip ht hx step
      rw [add_sub_cancel] at u
      exact um_trans' u ((c.near σ c.buckle_self ht hx).pos.trans r)
    · let A := Geo.bar v.R (jacobianWithin univ (see Y t σ) x)
      let B := Geo.bar v.R (jacobianWithin univ (see Y t τ) y)
      rw [← Geo.bar_ratio v.R]
      change ‖B * A⁻¹‖ ≤ _
      have sub : ‖B - A‖ ≤ Real.exp (-p.B 400) := by
        rw [norm_sub_rev]
        exact (c.stable σ c.buckle_self hz τ ht hx y hy
          ⟨(norm_hor_le _).trans (hs.1.le.trans (by tfast)), hs.2.le⟩).1
      have inv : ‖A⁻¹‖ ≤ low := (c.low_price σ c.buckle_self hz ht hx).inv
      have dn : IsUnit A.det := by
        unfold A
        rw [Geo.det_bar]
        exact ((c.pose ht σ).det x hx).isUnit
      rw [← sub_add_cancel B A, add_mul, Matrix.mul_nonsing_inv _ dn]
      exact um_add (by trop [sub, inv]) (by simp)

end Companion

wvariable Optics

lemma clear (n : Named b) (g : Smooth v) (ht : t ∈ v.leg.J) :
    ClearPane b workspace v.Z (fun _ => MovingDomain.freeze v.S t) := by
  have c := companion_panel n g
  refine ⟨c.good ht, c.pose ht, Or.inr ⟨?_, ?_⟩⟩
  · intro x hx
    exact ⟨workspace, v.R, see (still v.S) t, hx, .rfl, (n.width g.wax).move,
      (fun _ _ _ => rfl), c.rose ht le_rfl False.elim, (fun _ _ m h => (h m).elim),
      (fun i σ τ _ => c.angles ht i σ τ hx)⟩
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro x hx y hy h hh
  obtain ⟨r, er⟩ := NormSurj.exists_eq (K := 𝓡) (inv_pos.mpr g.zpos)
  have pr : 0 < ‖r‖ := er.symm ▸ inv_pos.mpr g.zpos
  have cost : ‖h / r‖ < 1 := by rw [norm_div, div_lt_one pr, er]; exact hh
  let a : AsymptoticVector3 := r • asymptoticUnitVec 2
  have dir : (0, a) ∈ broad v.Z := by
    have s : ‖a‖ = v.Z⁻¹ := by simp [a, norm_smul, norm_asymptoticUnitVec, er]
    exact ⟨mem_closedBall_self g.time.pos.le, s.trans_le
      (inv_anti₀ (by tfast) (le_trans (by tfast) g.wax)),
      (norm_le_pi_norm _ _).trans_eq s⟩
  let ray (z : 𝓡) := v.S (t, x + z • a) - v.S (t, y + z • a)
  have disk : BDisc ray ‖ray 0‖ := by simpa [ray] using g.pair ht hx hy dir
  have rescale (z : 𝓡) : (h / r * z) • a = z • (h • asymptoticUnitVec 2) := by
    rw [mul_comm _ z, mul_smul]
    simp [a, smul_smul, div_mul_cancel₀ _ (norm_pos_iff.mp pr)]
  simpa only [ray, rescale] using Keel.of_bdisc disk cost

end Roses

section Inversion

/-!
## Inverting a slip

On each cell of rectangular clearance, solve for the preimage by
fixed point in displacement. Use analytic-disc contraction on the
box; strictness comes just from the value bound on the slip.
-/

variable [Scale] [p : Params]

open scoped Pointwise
open Metric

section General
omit p
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [IsUltrametricDist X] [CompleteSpace X]

private theorem bijOn_displace {S P : Set X} (box : IsBox P)
    (stable : ∀ x ∈ S, ∀ v ∈ P, x + v ∈ S)
    {w : X → X} (rig : ∀ x ∈ S, RigOn (fun v => w (x + v)) P)
    {a : 𝓡} (ha : ‖a‖ < 1) (small : ∀ x ∈ S, w x ∈ a • P) :
    BijOn (fun x => x + w x) S S := by
  let f x := x + w x
  have maps : MapsTo f S S := fun x hx =>
    stable x hx _ (box.smul_subset ha.le (small x hx))
  have law (x) (hx : x ∈ S) : ∃! y, y ∈ S ∧ f y = x := by
    let F v := -w (x + v)
    have sm (v) (hv : v ∈ P) : F v ∈ a • P :=
      (box.scale a).neg (small _ (stable x hx v hv))
    obtain ⟨v, hv, e, tend⟩ := box.fixed (F := F) (rig x hx).neg ha
      (fun _ hu => box.smul_subset ha.le (sm _ hu))
      (fun _ hu => (box.scale a).sub (sm _ hu) (sm _ box.zero))
    refine ⟨x + v, ⟨stable x hx v hv, ?_⟩, ?_⟩
    · change x + v + _ = _
      change -_ = _ at e
      rw [add_assoc, add_comm v, neg_eq_iff_add_eq_zero.mp e, add_zero]
    rintro y ⟨hy, eq⟩
    have ex : x + -w y = y := by rw [← eq]; exact add_neg_cancel_right _ _
    have fp : Function.IsFixedPt F (-w y) := by change -w _ = _; rw [ex]
    have lim := tend _ (box.neg (box.smul_subset ha.le (small y hy)))
    simp only [(fp.iterate _).eq] at lim
    rw [tendsto_nhds_unique lim tendsto_const_nhds, ex]
  exact ⟨maps,
    fun _ hx _ hy e => (law _ (maps hy)).unique ⟨hx, e⟩ ⟨hy, rfl⟩,
    fun y hy => (law y hy).exists⟩

end General

variable {R Z : ℝ}

wvariable HarmonicTransfer.FarApart

private lemma loose (g : Prices R Z) : ∃ a : 𝓡, ‖a‖ < 1 ∧ reach R ⊆ a • lineDirs Z := by
  obtain ⟨a, ea⟩ := NormSurj.exists_eq (K := 𝓡) (Real.exp_pos (-0.01 * Cadence.delta))
  have ne : a ≠ 0 := norm_pos_iff.mp (by rw [ea]; exact Real.exp_pos _)
  refine ⟨a, by trop [ea], fun x hx => ⟨a⁻¹ • x, ⟨?_, ?_⟩, smul_inv_smul₀ ne _⟩⟩
  · rw [norm_smul]
    trop [ea, g.deep, g.reach_norm hx]
  · rw [Pi.smul_apply, norm_smul]
    trop [ea, g.slim, g.deep, g.zpos, hx.2]

wvariable Day LaunchLabels.Address Act GridOK YardLaws Optics

/-- Slip inversion: slip preserves workspace and spark core bijectively. -/
theorem slip {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J}
    {w : State I} (n : Named b) (g : Prices R Z) (h : Stowed b Z R w) (σ : Yaw I) :
    BijOn (fun x => x + w (σ, x)) workspace workspace ∧
    BijOn (fun x => x + w (σ, x)) sparkCore sparkCore := by
  obtain ⟨a, ha, sub⟩ := loose g
  have reg := stageRegion (I := I) g.zpos
  have tame := (h.tame n g).right (mem_of_mem_nhds reg.nhds) (mem_univ σ)
  have rig : ∀ x ∈ workspace, RigOn (fun v => w (σ, x + v)) (lineDirs Z) :=
    fun _ hx _ dd dm => disc_shift g.zpos (fun _ _ => tame)
      (fun _ _ => Disc.const _) dd dm hx
  have small : ∀ x ∈ workspace, w (σ, x) ∈ a • lineDirs Z :=
    fun _ hx => sub (h.bound _ ⟨trivial, hx⟩)
  have box := line_box g.zpos
  exact ⟨bijOn_displace box (fun _ hx _ => work_line hx) rig ha small,
    bijOn_displace box (fun _ hx _ hv => (soft_row g.wax (line_row hv)).spark hx)
      (fun _ hx => rig _ (spark_work hx)) ha (fun _ hx => small _ (spark_work hx))⟩

end Inversion

end Helm
end PressureFeedback.Sloop

end

end OAI.MathematicalPhysics.NavierStokes
