module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.Vacuum
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.Frame
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Refill
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.RibbonSeparationPrinciple


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cavity
open Analysis.AsymptoticField Set MovingLoop LayerPotential Gap
open scoped Matrix

section Problem
variable [Scale]

/-- Time and auxiliary parameter. -/
abbrev Sheet := Gap.Panel

/-- Working unit for jump data and axial velocity. -/
abbrev fee := scalePowerNorm (-0.995)
/-- Target cost (in particular for final velocity-gradient control). -/
abbrev bound := scalePowerNorm (-0.99)
/-- Smallness scale for bank heights relative to radius. -/
abbrev shift := scalePowerNorm (-0.84)

/-- Stronger than final psiAmp. -/
def phiCost (t : 𝓡) : ℝ := if ChargingGeometry.join ≤ t then fee else scalePowerNorm 1

/-- Instantaneous jump data. -/
structure Signal where
  /-- Jump in scalar potential. -/
  j : 𝓡 → 𝓡
  /-- Its arclength derivative. -/
  c : 𝓡 → 𝓡
  /-- Jump in flux per arclength and angle. -/
  f : 𝓡 → 𝓡

/-- Auxiliary parameter domain and rates. -/
structure Batch where
  base : Set Sheet
  isOpen : IsOpen base
  R : ℝ
  pos : 0 < R
  slow : Bool
  one {p} : p ∈ base → 1 ≤ LayerCharging.tempo slow p.1
  upper : ∃ T : ℝ, ∀ p ∈ base, LayerCharging.tempo slow p.1 ≤ T

/-- Batch parameters and meridian label. -/
abbrev Tag := Sheet × 𝓡

/-- Time and meridian label. -/
abbrev tx (u : Tag) := (u.1.1, u.2)

variable [MovingLoop]

/-- Parameter directions as in vacuum estimate; label direction normalized to arclength. -/
def Batch.cap (b : Batch) (u : Tag) : Set Tag :=
  control b.slow b.R u.1.1 ×ˢ {d | ‖d‖ ≤ ‖g (tx u)‖⁻¹}

/-- Smooth periodic family with joint jet estimates in label and parameters. -/
structure Spool (b : Batch) (h : Tag → 𝓡) (A : (𝓡 × 𝓡) → ℝ) : Prop where
  reg : RegularOn h (b.base ×ˢ univ)
  period {p} : p ∈ b.base → ∀ x, h (p, x + 1) = h (p, x)
  jet {u} : u.1 ∈ b.base → JetBound (b.cap u) h u (A (tx u))

/-- Basic estimates and consistency on reference jump data. -/
structure Ready (b : Batch) (σ : Sheet → Signal) : Prop where
  j : Spool b (fun u => (σ u.1).j u.2) (fun _ => fee)
  c : Spool b (fun u => (σ u.1).c u.2) (fun p => weight p * fee)
  f : Spool b (fun u => (σ u.1).f u.2) (fun p => weight p * fee)
  deriv {p} : p ∈ b.base → ∀ x, dirDerivWithin univ 1 (σ p).j x = g (p.1, x) * (σ p).c x

/-- Enhanced flux hypothesis (in particular, with A = bound). -/
structure Funded (b : Batch) (σ : Sheet → Signal) (p : Sheet) (A : ℝ) : Prop where
  le : fee ≤ A
  jet (x) : JetBound (b.cap (p, x)) (fun u => (σ u.1).f u.2)
    (p, x) (weight (p.1, x) * ‖r (p.1, x)‖ * A)

/-- At one instant, extra strength for gradient control. -/
def Tight (t : 𝓡) (σ : Signal) : Prop :=
  ∀ x, ‖σ.f x‖ ≤ ‖r (t, x)‖ ^ 2 * bound

/-- Potential jump on the surface parameter torus. -/
def Signal.J (σ : Signal) (z : Coord) := σ.j z.1

/-- Normal flux jump in surface parameter coordinates. -/
def Signal.D (σ : Signal) (t : 𝓡) (z : Coord) := g (t, z.1) * σ.f z.1

/-- Directions in parameters and physical space, at adjustable transverse scale. -/
abbrev Batch.physical (b : Batch) (s : Spot) := physCap b.slow b.R s.1.1
/-- Directions in parameters and chart coordinates at local natural scale. -/
abbrev Batch.tube (b : Batch) (s : Spot) := tubeCap b.slow b.R s.1.1 (s.2 0)

/-- Solution on the physical side with estimates: velocity may cost inverse
transverse scale, but no loss on axial velocity, or with enhanced funding. -/
structure Fresh (b : Batch) (σ : Sheet → Signal) (v : Water) : Prop where
  fluid : Fluid Prod.snd (sea b.base) v
  phi {s W} : s ∈ sea b.base → Focus (b.physical s W) s W →
    JetBound (b.physical s W) (fun y => (v y).1) s (phiCost s.1.1 / rangeFee s)
  vel {s W} : s ∈ sea b.base → Focus (b.physical s W) s W → 0 < W →
    JetBound (b.physical s W) (fun y => (v y).2) s (fee / W)
  axial {s W} : s ∈ sea b.base → Focus (b.physical s W) s W →
    JetBound (b.physical s W) (fun y => (v y).2 2) s fee
  funded {s W A} : s ∈ sea b.base → Focus (b.physical s W) s W → Funded b σ s.1 A →
    JetBound (b.physical s W) (fun y => (v y).2) s (A / rangeFee s ^ 2)

/-- Reference jump conditions. -/
def JumpsAt (b : Batch) (σ : Sheet → Signal) (w : Sheet → Site) : Prop :=
  ∀ {p}, p ∈ b.base → ∀ z : Coord,
    let V := (w p).2
    let d := V .outer (coord z 0) - V .inner (coord z 0)
    d.1 = (σ p).J z ∧
    d.2 ⬝ᵥ normal (surface p.1) z = (σ p).D p.1 z ∧
    d.2 ⬝ᵥ dirDerivWithin univ Xdir (surface p.1) z = g (p.1, z.1) * (σ p).c z.1

/-- Axisymmetry also on the physical side. -/
def SpinsFree (v : Pool) (t : 𝓡) : Prop :=
  ∀ (x : 𝓡 × 𝓡) (θ), exterior t (rev θ x) →
    ∃ (φ : 𝓡) (w : 𝓡 × 𝓡), ∀ α, v (rev α x) = (φ, rev α w)

variable [Wind]

/-- Solution with reference jumps: physical fields accompanied by branches
extended into wide chart; estimates in physical space and on these branches. -/
structure Raw (b : Batch) (σ : Sheet → Signal) (w : Sheet → Site) : Prop where
  ready : Ready b σ
  brine : Brine b.base (waterSet w)
  jumps : JumpsAt b σ w
  spins {p} : p ∈ b.base → Spins (w p) p.1
  spinsFree {p} : p ∈ b.base → SpinsFree (w p).1 p.1
  fresh : Fresh b σ (waterSet w).1
  phi (i) {s} : s ∈ Gap.wide b.base →
    JetBound (b.tube s) (fun y => ((waterSet w).2 i y).1) s (phiCost s.1.1)
  vel (i) {s} : s ∈ Gap.wide b.base →
    JetBound (b.tube s) (fun y => ((waterSet w).2 i y).2) s (fee / ‖r (s.1.1, s.2 0)‖)
  axial (i) {s} : s ∈ Gap.wide b.base →
    ‖((waterSet w).2 i s).2 2‖ ≤ fee
  funded (i) {s A} : s ∈ Gap.wide b.base → Funded b σ s.1 A →
    JetBound (b.tube s) (fun y => ((waterSet w).2 i y).2) s A

end Problem

/-!
## Common estimates for batches, signals and apertures
-/

open scoped FastCol
section Estimates

theorem fee_pos : 0 < fee := Real.exp_pos _
theorem bound_pos : 0 < bound := Real.exp_pos _
theorem fee_le : fee ≤ bound := by trop []
theorem shift_pos : 0 < shift := Real.exp_pos _
theorem shift_lt : shift < 1 := by trop []

variable [Scale]

theorem fee_phi (t) : fee ≤ phiCost t := by
  unfold phiCost
  split
  · exact le_rfl
  · trop []

theorem phi_one (t) : phiCost t ≤ scalePowerNorm 1 := by
  unfold phiCost
  split
  · trop []
  · exact le_rfl

theorem phi_amp (t) : phiCost t ≤ psiAmp t := by
  unfold phiCost psiAmp
  split
  · exact fee_le
  · exact le_rfl

namespace Batch
variable {b : Batch} {p : Sheet}

theorem time (hp : p ∈ b.base) {d} (hd : d ∈ control b.slow b.R p.1) :
    ‖d.1‖ ≤ 1 :=
  hd.1.trans (inv_le_one_of_one_le₀ (b.one hp))

theorem zero (hp : p ∈ b.base) : 0 ∈ control b.slow b.R p.1 := by
  exact ⟨by simp; exact le_trans zero_le_one (b.one hp), by simpa using b.pos.le⟩

variable [MovingLoop] {s : Spot} {u : Tag}

theorem cap_zero (hu : u.1 ∈ b.base) : 0 ∈ b.cap u :=
  ⟨zero hu, by simp⟩

theorem tube_zero (hs : s.1 ∈ b.base) : 0 ∈ b.tube s :=
  ⟨zero hs, by simp⟩

theorem focus {W} (hs : s.1 ∈ b.base) (h0 : 0 ≤ W)
    (hsz : (∀ x, W ≤ ‖r (s.1.1, x)‖) ∨
    (ChargingGeometry.join ≤ s.1.1 ∧ ∃ z, ‖rel (s, z)‖ < 1 ∧ W ≤ ‖r (s.1.1, z.1)‖)) :
    Focus (b.physical s W) s W where
  zero := ⟨zero hs, by simp [h0]⟩
  time hd := time hs hd.1
  space hd := hd.2.1
  perp hd := max_le hd.2.2.1 hd.2.2.2
  small := hsz

end Batch

variable [MovingLoop] [Params] [Wind] [Room]

theorem neck {p} (h : ‖r p‖ < 1) : ChargingGeometry.join ≤ p.1 :=
  le_of_not_gt fun hd => h.ne (Room.r_disk hd.le)

theorem weight_lo (p) : scalePowerNorm (-1.2) ≤ weight p := by
  unfold weight
  split
  next h => trop [Room.g_disk h, one_le_g p]
  next => trop []

theorem r_lo [FarApart] (p) : scalePowerNorm (-1) ≤ ‖r p‖ := by
  refine le_trans ?_ (Room.r_lower p)
  trop []

theorem Focus.one {s W C} (h : Focus C s W) : W ≤ 1 := by
  rcases h.small with ha | ⟨-, z, -, h⟩
  · exact (ha 0).trans (Room.r_upper _)
  · exact h.trans (Room.r_upper _)

theorem Ready.disk {b σ} (h : Ready b σ) {p} (hp : p ∈ b.base) (hd : p.1 ≤ ChargingGeometry.join) :
    Funded b σ p fee where
  le := le_rfl
  jet x := by rw [Room.r_disk (p := (p.1, x)) hd, mul_one]; exact h.f.jet hp

/-- Wide aperture includes all bank heights. -/
theorem of_shift {t x} (h : ‖x 2‖ ≤ ‖r (t, x 0)‖ * shift) : Wide t x := by
  refine col_abs_lt (broad_pos _).le ?_
  rw [norm_broad]
  trop [h, r_norm_pos (t, x 0)]

theorem Wide.small {t x} (h : Wide t x) : ‖x 2‖ < ‖r (t, x 0)‖ :=
  wide_lt (B := univ) (s := ((t, 0), x)) ⟨trivial, h⟩

omit [Params] [Wind] [Room] in
theorem exterior_iff {t x} : exterior t x ↔ x ∈ vacuum (surface t) :=
  not_exists.symm

omit [Params] [Room] in
theorem world_coord (t z h) :
    world t (coord z h) = surface t z + h • rev z.2 (nu (t, z.1)) := by
  change rev z.2 (MovingLoop.Y (t, z.1) + h • nu (t, z.1)) = _
  rw [spin_add, rev_smul]; rfl

omit [Params] [Room] in
theorem world_zero (t z) : world t (coord z 0) = surface t z := by
  rw [world_coord, zero_smul, add_zero]

section Gap

theorem Thin.wide {t x} (h : Thin t x) : Wide t x :=
  lt_trans h (Gap.width_lt (t, x 0))

omit [Params] [Room] in
theorem thin_iff {s : Spot} : Thin s.1.1 s.2 ↔ s ∈ (reference univ).tube := by
  simp [Thin, Collar.tube, reference, width, Gap.label]

omit [Params] [Room] in
theorem outside_iff {s : Spot} : exterior s.1.1 s.2 ↔
    s ∈ (reference univ).outside (reference univ).center := by
  change (∀ z, surface s.1.1 z ≠ s.2) ↔ s.1 ∈ univ ∧ ∀ z, world s.1.1 (coord z 0) ≠ s.2
  simp [world_zero]

theorem open_sea {B} (h : IsOpen B) : IsOpen (sea B) := by
  simp_rw [sea, outside_iff]
  have v := Gap.valid OpenRep.univ
  exact (h.preimage continuous_fst).inter (Collar.Valid.open_outside v v.center).isOpen

theorem clear_sea {B} (h : IsOpen B) : ClearWater (sea B) where
  isOpen := open_sea h
  rel {w} hw := sub_ne_zero.mpr (hw.2 w.2).symm

theorem open_thin : IsOpen {s : Spot | Thin s.1.1 s.2} := by
  simp_rw [thin_iff]
  exact (Collar.Valid.open_tube (Gap.valid OpenRep.univ)).isOpen

theorem Thin.exterior {t x} (h : Thin t x) (hne : x 2 ≠ 0) :
    exterior t (world t x) :=
  have v := Gap.valid OpenRep.univ
  outside_iff.mpr <| (v.move_outside_iff v.center
    ((thin_iff (s := ((t, 0), x))).mp h)).mpr hne

end Gap

end Estimates

/-!
## Chart estimates

Pullback to meridian label, angle and collar height.
-/

variable [Scale]

theorem reg_coord {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {f : E → Coord} {h : E → 𝓡} {S} (hf : RegularOn f S) (hh : RegularOn h S) :
    RegularOn (fun y => coord (f y) (h y)) S :=
  Gap.regular_coord.comp (hf.prod hh) (mapsTo_univ _ _)

variable [MovingLoop] [Wind]

/-- Associated point on the reference meridian in (time, label) coordinates. -/
abbrev center (s : Spot) := (s.1.1, s.2 0)

/-- Its radius scale. -/
abbrev sliceR (s : Spot) := ‖r (center s)‖

/-- Meridian part of chart. -/
def mer (t : 𝓡) (x : AsymptoticVector3) := MovingLoop.chart ((t, x 0), x 2)

/-- Chart including batch parameters. -/
def reach (s : Spot) : Spot := (s.1, world s.1.1 s.2)

/-- Label derivative of physical meridian, normalized by reference metric. -/
def shear (p) (h : 𝓡) := tangent p + (h / g p) • dirDerivWithin univ (0, 1) nu p

variable [Params] [Room]

theorem nu_le (p) : ‖nu p‖ ≤ 1 := (Room.jet_nu p).norm

theorem regular_mer (t) : Regular (mer t) :=
  MovingLoop.regular_chart.after (f := fun x : AsymptoticVector3 => ((t, x 0), x 2)) (by fun_prop)

theorem regular_world (t) : Regular (world t) := reg_rev (by fun_prop) (regular_mer t)

theorem dirDerivWithin_mer (t x d) :
    dirDerivWithin univ d (mer t) x = (d 0 * g (t, x 0)) • shear (t, x 0)
      (x 2) + d 2 • nu (t, x 0) := by
  have hp : HasRegularDerivAlongAt x d (fun y => (t, y 0)) (d 0 • (0, 1)) := by jets; simp
  have hh : HasRegularDerivAlongAt x d (fun y => y 2) (d 2) := by jets; rfl
  refine ((hp.prod hh).after MovingLoop.chart MovingLoop.regular_chart.atPoint).eqn.trans ?_
  rw [Sheet.dirDerivWithin_chart, dirDerivWithin_smul_dir, dirDerivWithin_smul_dir, shear, deriv_Y]
  have := (g_pos (t, x 0)).ne'
  match_scalars <;> field_simp

theorem dirDerivWithin_world (t x d) :
    dirDerivWithin univ d (world t) x =
    rev (x 1) (dirDerivWithin univ d (mer t) x) + ((mer t x).1 * d 1) • az (x 1) :=
  (cd_rev (HasRegularDerivAlongAt.id.apply 1) ((regular_mer t).atPoint.cdat d)).eqn

theorem world_height (t x) :
    dirDerivWithin univ (coord 0 1) (world t) x = rev (x 1) (nu (t, x 0)) := by
  rw [dirDerivWithin_world, dirDerivWithin_mer]
  simp [coord]

theorem world_angle (t x) :
    dirDerivWithin univ (coord Adir 0) (world t) x = (mer t x).1 • az (x 1) := by
  rw [dirDerivWithin_world, dirDerivWithin_mer]
  simp [coord, Adir, rev_zero]

namespace Wide
variable {t : 𝓡} {x : AsymptoticVector3}

theorem r_eq (h : Wide t x) :
    ‖(mer t x).1‖ = ‖r (t, x 0)‖ := (meridian_radial h.small).2

theorem r_positive (h : Wide t x) : 0 < (mer t x).1 := (meridian_radial h.small).1

end Wide

namespace Batch
variable {b : Batch} {s : Spot}

/-- At a collar target use collar's own transverse scale for layer estimate. -/
theorem focus_world (hs : s ∈ Gap.wide b.base) :
    Focus (b.physical (reach s) (sliceR s)) (reach s) (sliceR s) := by
  refine focus hs.1 (r_norm_pos _).le ?_
  rcases le_total s.1.1 ChargingGeometry.join with hd | hn
  · exact Or.inl fun x => (Room.r_upper _).trans_eq (Room.r_disk (p := (s.1.1, x)) hd).symm
  refine Or.inr ⟨hn, label s.2, ?_, le_rfl⟩
  change ‖world s.1.1 s.2 - surface s.1.1 (label s.2)‖ < 1
  have he := world_coord s.1.1 (label s.2) (s.2 2)
  rw [coord_label] at he
  rw [he, add_sub_cancel_left, norm_smul, Gap.rev_norm]
  exact (mul_le_of_le_one_right (norm_nonneg _) (nu_le _)).trans_lt
    ((Wide.small (t := s.1.1) (x := s.2) hs.2).trans_le (Room.r_upper _))

omit [Params] [Wind] [Room] in
theorem center_jet (hs : s.1 ∈ b.base) :
    PositiveOrderJetBound (b.tube s) center s (MovingLoop.cap (center s)) :=
  affJet center (fun _ _ => HasRegularDerivAlongAt.id.fst.fst.prod
    (HasRegularDerivAlongAt.id.snd.apply 0))
    (.inl (tube_zero hs)) fun d hd => ⟨time (d := d.1) hs hd.1, hd.2.1⟩

omit [Params] [Wind] [Room] in
theorem angle_jet (hs : s.1 ∈ b.base) :
    PositiveOrderJetBound (b.tube s) (fun y => y.2 1) s {d | ‖d‖ ≤ 1} :=
  affJet _ (fun _ _ => HasRegularDerivAlongAt.id.snd.apply 1)
    (.inl (tube_zero hs)) fun _ hd => hd.2.2.1

theorem height_jet (hs : s ∈ Gap.wide b.base) :
    JetBound (b.tube s) (fun y => y.2 2) s (sliceR s) := by
  refine PositiveOrderJetBound.cjet ?_ (Wide.small (t := s.1.1) (x := s.2) hs.2).le
  exact affJet _ (fun _ _ => HasRegularDerivAlongAt.id.snd.apply 2)
    (.inl (tube_zero hs.1)) fun _ hd => hd.2.2.2

theorem slide_jet (hs : s ∈ Gap.wide b.base) :
    JetBound (b.tube s) (fun y => y.2 2 • nu (center y)) s (sliceR s) :=
  ((height_jet hs).smul ((Room.jet_nu _).comp (center_jet hs.1))).mono (by simp)

theorem r_jet (hs : s ∈ Gap.wide b.base) :
    JetBound (b.tube s) (fun y => (mer y.1.1 y.2).1) s (sliceR s) :=
  (((Room.jet_r _).comp (center_jet hs.1)).add (slide_jet hs).fst).mono (le_of_eq (max_self _))

theorem world_jet (hs : s ∈ Gap.wide b.base) :
    JetBound (b.tube s) Gap.chart s 1 :=
  jet_rev (angle_jet hs.1) ((((Room.jet_Y _).comp (center_jet hs.1)).add
    (slide_jet hs)).mono (max_le le_rfl (Room.r_upper _)))

/-- Transverse chart derivatives have extra smallness, matching physical directions. -/
theorem reach_jet (hs : s ∈ Gap.wide b.base) :
    PositiveOrderJetBound (b.tube s) reach s (b.physical (reach s) (sliceR s)) := by
  have hx : JetBound (b.tube s) (fun y => Gap.chart y 0) s (sliceR s) :=
    ((r_jet hs).mul ((cjet_ccos _).comp (angle_jet hs.1))).mono (by simp)
  have hy : JetBound (b.tube s) (fun y => Gap.chart y 1) s (sliceR s) :=
    ((r_jet hs).mul ((cjet_csin _).comp (angle_jet hs.1))).mono (by simp)
  have hw := world_jet hs
  refine PositiveOrderJetBound.prod (f := Prod.fst) (g := Gap.chart) (affJet Prod.fst
    (fun _ _ => HasRegularDerivAlongAt.id.fst) (.inl (tube_zero hs.1)) fun _ hd => hd.1) ⟨hw.reg, ?_⟩
  intro vs hvs _
  refine ⟨hw.bound _ hvs, ?_, ?_⟩ <;> rw [← hw.reg.cdr.cds_apply]
  · exact hx.bound _ hvs
  · exact hy.bound _ hvs

end Batch

omit [Params] [Room] [MovingLoop] [Wind] in
theorem reg_slice {v : Water} {p x} (h : RegularAt v (p, x)) :
    RegularAt (slice v p) x := h.comp (f := fun y => (p, y)) ((RegularAt.const _).prod .id)

theorem thin_zero (t z) : Thin t (coord z 0) := by
  change |(0 : 𝓡)| < width (t, z.1)
  rw [abs_zero]
  exact Gap.width_pos _

omit [Params] [Room] in
theorem Brine.reg {V B} (h : Brine B V) (hb : IsOpen B) {p} (hp : p ∈ B)
    (i) {x} (hx : Wide p.1 x) : RegularAt (slice (V.2 i) p) x :=
  reg_slice ((h.branch i).reg.regAt ((isOpen_wide hb).mem_nhds ⟨hp, hx⟩))

omit [Params] [Room] in
theorem Brine.harm {V B} (h : Brine B V) {p} (hp : p ∈ B)
    (i) {x} (hx : Wide p.1 x) :
    HarmonicAt (world p.1) (fun y => (V.2 i (p, y)).1) (fun y => (V.2 i (p, y)).2) x :=
  (h.branch i).harm (p := p) (x := x) ⟨hp, hx⟩

end HarmonicTransfer.Cavity

end

end OAI.MathematicalPhysics.NavierStokes
