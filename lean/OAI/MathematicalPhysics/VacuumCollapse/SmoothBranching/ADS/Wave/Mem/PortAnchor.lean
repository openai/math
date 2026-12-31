module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortSlope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Bud

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar

/-!
# Rotation, phase and axial rest

Reflecting proof. (ADS hcell.) Equivariance of the cell system.
A primary point at rest cannot force even harmonic rows that are
not excluded by equivariance alone: we use AF isolation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Axial translation in chart variables

Shape invariance under longitude shift and base change.
-/

section
open ZoomCalc

open Pack

variable [Request] [Design] [Block] [Loom]

open scoped Matrix

namespace GeoVec
variable (θ : K) (u v : GeoVec)

theorem turn_add : turn θ (u+v) = turn θ u + turn θ v := by
  funext i k
  fin_cases k <;> simp [turn] <;> ring

theorem turn_zero : turn θ 0 = 0 := by
  simpa using (turn_add θ 0 0).symm

theorem turn_blank {i} (h : u i = 0) : turn θ u i = 0 := by
  rw [turn, h]
  ext k; fin_cases k <;> simp

theorem turn_scale (a : Word) :
    turn θ (fun i => a i • u i) = fun i => a i • turn θ u i := by
  funext i k
  fin_cases k <;> simp [turn] <;> ring

theorem turn_price {t} (h : Price t u) : Price t (turn θ u) := by
  intro i k
  have c j := ((Price.cos θ).mul (h i j)).mono (show t ≤ _ by linarith)
  have s j := ((Price.sin θ).mul (h i j)).mono (show t ≤ _ by linarith)
  fin_cases k
  · exact h i 0
  · exact h i 1
  · exact (c 2).sub (s 3)
  · exact (s 2).add (c 3)
end GeoVec

namespace Vars

variable (θ : K) (x y : Vars)

theorem port_turn_add : (x+y).turn θ = x.turn θ + y.turn θ := by
  apply Vars.ext
  case geo => exact GeoVec.turn_add ..
  all_goals rfl

theorem port_turn_price {t} (h : Price t x) : Price t (x.turn θ) :=
  ⟨fun _ _ _ => h.1 _ _ _, fun _ _ _ => h.2.1 _ _ _, fun _ _ _ => h.2.2.1 _ _ _,
   h.2.2.2.1, h.2.2.2.2.1, GeoVec.turn_price _ _ h.2.2.2.2.2.1,
   fun _ _ _ => h.2.2.2.2.2.2 _ _ _⟩

end Vars

omit [Loom] in
theorem Chirps.Reg.slide {p x} (h : Reg p x) (θ : K) : Reg p (fun j ψ => x j (ψ-θ)) where
  ribbon j := by simpa only [sub_eq_add_neg] using (h.ribbon j).translate (-θ)
  flip j ψ := by rw [add_sub_right_comm, h.flip]

omit [Loom] in
theorem Sheets.Reg.slide {p e s x} (h : Reg p e s x) (θ : K) :
    Reg p e s (fun j ψ => x j (ψ-θ)) where
  web j := by simpa only [sub_eq_add_neg] using (h.web j).translate (-θ)
  flip j ψ y := by rw [add_sub_right_comm, h.flip]

namespace Venue
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

variable {v : Venue} {x : Vars}

theorem Shape.slide (h : v.Shape x) (θ) : v.Shape (x.turn θ) where
  m i := (h.m i).slide θ
  f i := (h.f i).slide θ
  u i := (h.u i).slide θ
  harm w := (h.harm w).slide θ
  geo hi := GeoVec.turn_blank _ _ (h.geo hi)
  off hi := by
    obtain ⟨a, b, c, d⟩ := h.off hi
    simp only [Vars.turn, a, b, c, d]
    exact ⟨rfl, rfl, rfl, trivial⟩
  shot e := h.shot fun k => e (by dsimp [Vars.turn]; rw [k]; rfl)
  lifts j := by dsimp only [Vars.turn]; zmove [h.lifts]; zside

variable [IntegrationTheory]

theorem Fit.slide (h : v.Fit x) (θ) : v.Fit (x.turn θ) where
  toShape := h.toShape.slide θ
  mean i j := by
    have b := (h.f i).ribbon j
    simp only [Vars.turn, sub_eq_add_neg]
    rw [circleZ_translate _ b.periodic b.lifts, h.mean]

theorem Visit.slide (h : v.Visit x) (θ) : v.Visit (x.turn θ) where
  toFit := h.toFit.slide θ
  small :=
    let ⟨_, l, k⟩ := h.small
    ⟨_, l, Vars.port_turn_price _ _ k⟩
  fsmall i j ψ := h.fsmall i j _
  flip_small i ψ := h.flip_small i _
  fder i j ψ := by
    change Price 0 (difZ (fun a => x.f i j (a-θ)) ψ 1)
    rw [← difZ_line]
    simp only [add_sub_right_comm ψ _ θ, difZ_line]
    exact h.fder ..

end Venue

namespace Seat

variable (s : Seat) (θ : K) (M : KS3) (χ : Word)
local notation "t" => s.next θ M χ

theorem next_actual (z) : (t).atZ (z.turn θ) = (s.atZ z).turn θ := by
  apply Vars.ext
  case geo => exact (GeoVec.turn_add ..).symm
  all_goals rfl

theorem next_excess (z) : (t).excess (z.turn θ) = (s.excess z).turn θ := by
  apply Vars.ext
  case geo => exact (GeoVec.turn_zero _).symm
  all_goals rfl

theorem next_harm (h : s.base.harm = 0) : (t).base.harm = 0 := by
  dsimp only [next, Vars.turn]; rw [h]; rfl

variable [IntegrationTheory]
variable {s} {primary : Bool} {r sat p : ℝ}

theorem Sound.wind_next (h : s.Sound primary r sat) : (t).wind (t).base = s.wind s.base := by
  funext i
  have b := (Ribbon.const (s.β i)).mul ((h.shape.f i).ribbon 0)
  simpa only [Menu.wind, Menu.g, next, Vars.turn, sub_eq_add_neg] using!
    congrArg (· / s.ell^2) (circleZ_translate (-θ) b.periodic b.lifts)

theorem Sound.energy_next (h : s.Sound primary r sat) :
    (t).base.energy = s.base.energy := by
  funext i
  apply Finset.sum_congr rfl
  intro j _
  have b := (h.shape.m i).ribbon j
  simpa only [next, Vars.turn, sub_eq_add_neg] using! circleZ_translate (-θ) b.periodic b.lifts

variable [WallTheory] [KGeom]

theorem Sound.step (h : s.Sound primary r sat) (l : 0 ≤ r) :
    (t).Sound primary r sat where
  left := h.left
  sat_ge := h.sat_ge
  sat_le := h.sat_le
  ell_pos := h.ell_pos
  ell := h.ell
  scales := (WallTheory.next h θ M χ).2
  valid := (WallTheory.next h θ M χ).1
  beta := h.beta
  sign_sq := h.sign_sq
  pin_one := h.pin_one
  nosat := h.nosat
  central := h.central
  price := h.price
  field := port_rotate_even h.field l _
  harm := s.next_harm _ _ _ h.harm
  shape :=
    { (h.shape.slide θ) with
      shot := fun e => False.elim (e (by rw [s.next_harm _ _ _ h.harm]; rfl)) }
  twin i := by
    obtain ⟨m, f, u⟩ := h.twin i
    simp only [next, Vars.turn, m, f, u]; exact ⟨trivial, trivial, trivial⟩
  mass hi j ψ := h.mass hi j _
  unit hi j ψ := h.unit hi j _
  u i j ψ := h.u i j _
  rough := ⟨Vars.port_turn_price _ _ h.rough.1, fun _ => h.rough.2.1 _,
    ((port_rotate _).mulVec h.rough.2.2).mono (by norm_num)⟩
  wind_even i := by rw [h.wind_next]; exact h.wind_even i
  geo := by dsimp only [next, Vars.turn]; rw [h.geo, GeoVec.turn_zero]

theorem Stop.step {z} (h : s.Stop primary r sat p z) :
    (t).Stop primary r sat p (z.turn θ) := by
  have b := h.toSound.step θ M χ (by linarith [h.floor])
  refine ⟨b, h.aperture, h.top, ?_⟩
  have g := h.visit.slide θ
  refine ⟨?_, g.small, g.fsmall, g.flip_small, g.fder⟩
  rw [port_carry b h.toSound rfl rfl (h.toSound.wind_next ..)]
  exact g.toFit

end Seat

end

/-!
## Kinematics under a frequency frame change

Angular phase includes the rotation of the stamped wind.
-/

section
open ZoomCalc

open Pack

open scoped Matrix ComplexConjugate

section
variable [Zoom]

theorem port_comp_rot (a b : KS3) (x) :
    a.rotate *ᵥ b.rotate *ᵥ x = (a * b).rotate *ᵥ x :=
  ((Reads.rep a).rotate_mulVec ((Reads.rep b).rotate_mulVec (.rep x))).eq
    (((Reads.rep a).mul (.rep b)).rotate_mulVec (.rep x))
    (.of_forall (by intro; rw [S3.rotate_mul, Matrix.mulVec_mulVec]))

theorem port_comp_sky (a b : KS3) (n) :
    KS2.rotate a (KS2.rotate b n) = KS2.rotate (a*b) n :=
  Subtype.ext (port_comp_rot ..)

/-- Angle translation and a constant phase multiplier. -/
def rowRoll (θ : K) (c : KC) (a : Sheets) : Sheets :=
  fun j ψ => c • a j (ψ-θ)

/-- Kinematic conditions for the rotation. -/
structure Orbit (s s' : RayRow) (p r e : ℝ) (ℓ : K) (L L' : Line)
    (g g' : Chirps) (θ : K) (R : KS3) (N : K) : Prop where
  tune : TunedPair s p r e ℓ L g
  tune' : TunedPair s' p r e ℓ L' g'
  row : s'.reframe θ = s.rotate R
  frm : L'.frm * KS3.az θ = R * L.frm
  time : L'.τ = L.τ
  radius : L'.β = L.β
  chirp : g' = fun j ψ => g j (ψ-θ)
  wind (j) : integralZ circleZ (g j) / ℓ^2 = N

namespace Orbit
variable [TubeTheory] {s s' : RayRow} {p r e : ℝ} {ℓ L L' g g' θ R N}
    (h : Orbit s s' p r e ℓ L L' g g' θ R N)
include h

theorem tube {b} (hb : Tube p s b) : Tube p s' (rspin R b) := by
  rw [← tube_reframe (h.tune' 0).row θ, h.row]
  exact hb.rspin (h.tune 0).row R

theorem unpack (b j) : L'.unpackOne ℓ j (g' j) (rspin R b) =
    L.unpackOne ℓ j (fun ψ => g j (ψ-θ)) (rspin (L.frm * KS3.az θ * L.frm⁻¹) b) := by
  have a : R⁻¹ * L'.frm = (L.frm * KS3.az θ * L.frm⁻¹)⁻¹ * L.frm := by
    have r : R = L'.frm * KS3.az θ * L.frm⁻¹ := by rw [h.frm]; group
    rw [r]; group
  funext ψ y
  simp only [Line.unpackOne, Line.unpack, radiation_rspin, a, h.chirp, Line.developFilm, Line.screen,
    Line.σ, Line.factor, h.time, h.radius]

variable [Kinematics]

theorem recover {b} (hb : Tube p s b) (φ) :
    L'.recover ℓ g' (KC.phase (φ + θ*N) • rspin R b) =
      rowRoll θ (KC.phase φ) (L.recover ℓ g b) := by
  funext j ψ y
  rw [Line.recover, Line.unpackOne_smul, h.unpack, (h.tune j).spin j θ hb, h.wind]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← KC.phase_add, neg_mul,
    add_neg_cancel_right]
  rfl

theorem render {a} (ha : ∀ j, CutWeb p r e (a j)) (φ) :
    L'.render ℓ g' (rowRoll θ (KC.phase φ) a) =
      KC.phase (φ + θ*N) • rspin R (L.render ℓ g a) := by
  have t := h.tune.render_tube ha
  have f := h.recover t φ
  rw [h.tune.recover_render ha] at f
  rw [← f, h.tune'.render_recover ((h.tube t).smul _)]

end Orbit
end

variable [Request] [Design] [Block] [Loom]

namespace Seat

variable (s : Seat) (θ : K) (M : KS3) (χ : Word)
local notation "t" => s.next θ M χ

def orb := M * KS3.az θ * s.frm⁻¹

def dyeStep (w : Word) : KC := KC.phase ((χ - s.χ) ⬝ᵥ w)

def ride (b : Sheaf) :=
  Sheaf.act (s.orb θ M) (χ - s.χ + θ • s.wind s.base) b

theorem ride_add (a b) : s.ride θ M χ (a+b) = s.ride θ M χ a + s.ride θ M χ b := by
  funext w y
  simp [ride, Sheaf.act, rspin, smul_add]

theorem ride_eq (a w) : s.ride θ M χ a w =
    KC.phase ((χ - s.χ) ⬝ᵥ w + θ * (s.wind s.base ⬝ᵥ w)) • rspin (s.orb θ M) (a w) := by
  rw [ride, Sheaf.act, add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem ride_blank {a w} (e : a w = 0) : s.ride θ M χ a w = 0 := by
  funext y
  rw [ride_eq, e]
  simp [rspin]

theorem phase_step (w) : (t).phase w = s.dyeStep χ w * s.phase w := by
  change KC.phase (χ ⬝ᵥ w) = _
  rw [dyeStep, Menu.phase, ← KC.phase_add, sub_dotProduct, sub_add_cancel]

theorem orb_frame : M * KS3.az θ = s.orb θ M * s.frm := by
  rw [orb, inv_mul_cancel_right]

theorem row_next (primary : Bool) (x : Vars) (w) :
    (((t).roof primary (x.turn θ)).row false w).reframe θ =
      ((s.roof primary x).row false w).rotate (s.orb θ M) := by
  cases primary <;>
    simp only [RayRow.reframe, RayRow.rotate, Canopy.row, Bool.false_eq_true,
      ↓reduceIte, roof, form, board, next, Menu.can, Vars.turn, Canopy.F, Canopy.G,
      add_sub_cancel_right, orb, inv_mul_cancel_right] <;> rfl

theorem tint_step (x : Vars) (i j ψ) :
    (t).tint (x.turn θ) i j ψ = s.dyeStep χ (Stem.car i) * s.tint x i j (ψ-θ) := by
  dsimp only [Seat.tint]
  rw [s.phase_step, mul_assoc, mul_smul_comm]
  rfl

theorem amp_step (x : Vars) (i) :
    (t).amp (x.turn θ) i = rowRoll θ (s.dyeStep χ (Stem.car i)) (s.amp x i) := by
  funext j ψ
  rw [amp, tint_step, mul_smul, smul_comm]
  rfl

theorem ampH_step (x : Vars) (w) :
    (t).ampH (x.turn θ) w = rowRoll θ (s.dyeStep χ w) (s.ampH x w) := by
  funext j ψ
  rw [Menu.ampH, s.phase_step, mul_smul]
  rfl

variable {s} {primary : Bool} {r sat p : ℝ} {z : Vars}
local notation "x" => s.atZ z
local notation "x'" => Seat.atZ t (z.turn θ)
local notation "C" => s.roof primary x
local notation "D" => Seat.roof t primary x'
local notation "v" => s.venue r sat 1.1

namespace Stop

variable [WallTheory] [KGeom] [IntegrationTheory]
    (g : s.Stop primary r sat p z)
    {w : Word} {i : Clr}
include g

theorem positive_next (hu : s.board.Pure w) :
    s.board.Positive w ↔ (t).board.Positive w :=
  WallTheory.positive g.toSound (g.step θ M χ).toSound rfl (g.toSound.wind_next ..).symm hu

theorem orbit (hi : s.Active i) :
    Orbit ((C).row false (Stem.car i)) ((D).row false (Stem.car i)) ((v).pc i)
      r ((v).ec i) s.ell (s.line i) ((t).line i) (s.g x i) ((t).g x' i)
      θ (s.orb θ M) (s.wind s.base ⬝ᵥ Stem.car i) where
  tune := g.walls.tuned g.panorama hi
  tune' :=
    let b := g.step θ M χ
    b.walls.tuned b.panorama hi
  row := by rw [s.next_actual]; exact s.row_next ..
  frm := s.orb_frame ..
  time := rfl
  radius := rfl
  chirp := by rw [s.next_actual]; rfl
  wind j := by simpa [Stem.car] using g.walls.wind i j

theorem orbitH (hp : s.board.Positive w) (hu : s.board.Pure w) :
    Orbit ((C).row false w) ((D).row false w) ((v).pw w)
      r ((v).ew w) s.ell (s.lineH w) ((t).lineH w) (s.gH x w) ((t).gH x' w)
      θ (s.orb θ M) (s.wind s.base ⬝ᵥ w) where
  tune := g.walls.tunedH g.panorama hp hu
  tune' :=
    let b := g.step θ M χ
    b.walls.tunedH b.panorama ((g.positive_next θ M χ hu).mp hp) hu
  row := by rw [s.next_actual]; exact s.row_next ..
  frm := s.orb_frame ..
  time := rfl
  radius := rfl
  chirp := by rw [s.next_actual]; rfl
  wind j := g.walls.windH hp hu j

variable [Kinematics] [TubeTheory] [PayloadTheory]

theorem ride_car (i) : (t).waves x' (Stem.car i) = s.ride θ M χ (s.waves x) (Stem.car i) := by
  have b := g.step θ M χ
  rw [b.waves_car, s.ride_eq, g.waves_car]
  by_cases hi : s.Active i
  · have e : (t).amp x' i = rowRoll θ (s.dyeStep χ (Stem.car i)) (s.amp x i) := by
      rw [s.next_actual, s.amp_step]
    rw [Seat.pack, e]
    refine (g.orbit θ M χ hi).render ?_ _
    intro j
    have l := Venue.pc_mono («v» := s.venue r sat p) g.panorama.ge i
    exact (g.skin.amp i j).mono l (by linarith!) (by linarith!)
  · rw [b.pack_off hi, g.pack_off hi, show rspin _ 0 = 0 from rfl, smul_zero]

theorem ride : (t).waves x' = s.ride θ M χ (s.waves x) := by
  funext w
  rcases port_words w with h|⟨i, rfl⟩
  swap
  · exact g.ride_car ..
  by_cases k : s.board.Positive w ∧ s.board.Pure w
  · have e : (t).ampH x' w = rowRoll θ (s.dyeStep χ w) (s.ampH x w) := by
      rw [s.next_actual, s.ampH_step]
    rw [waves_other _ _ h, s.ride_eq, s.waves_other _ h, Menu.packH, e]
    exact (g.orbitH θ M χ k.1 k.2).render
      ((g.pair_ampH w).cut_mono (Venue.pw_mono g.panorama.ge _)).web _
  · rw [s.ride_blank _ _ _ (not_not.mp fun nz => k (g.stamp nz).2)]
    by_contra nz
    obtain ⟨_, hp, hu⟩ := (g.step θ M χ).stamp nz
    exact k ⟨(g.positive_next θ M χ hu).mpr hp, hu⟩

theorem spin (lam) :
    (s.form primary lam x).Spin ((t).form primary lam x') (s.orb θ M) θ
      (χ - s.χ + θ • s.wind s.base) := by
  refine ⟨?_, by cases primary <;> exact s.orb_frame .., by cases primary <;> rfl,
    by cases primary <;> rfl, by cases primary <;> rfl⟩
  apply Bud.ext
  case X => exact g.ride ..
  all_goals dsimp only [form, bud, Bud.act]
  case b => rw [s.next_actual]; rfl
  case nu => rw [s.next_actual]; rfl
  case w =>
    dsimp only [next]
    rw [port_comp_rot, port_comp_rot, s.orb_frame θ M]
  case W =>
    funext n
    dsimp only [next, Function.comp_apply]
    rw [port_comp_sky, port_comp_sky, ← mul_inv_rev, ← mul_inv_rev, s.orb_frame θ M]

end Stop
end Seat

end

/-!
## Turns of row codecs

Covariance of the frequency, carrier and harmonic row tests.
-/

section
open ZoomCalc

open Pack

open scoped Matrix ComplexConjugate
variable [Request] [Design] [Block]

theorem port_kip_phase {c : KC} (hc : conj c * c = 1) (u v : Y → KC) :
    kip2 (c • u) (c • v) = kip2 u v := by
  rw [kip2_smul_left, kip2_smul_right, ← mul_assoc, hc, one_mul]

theorem port_freq_phase [ArcTheory] {c : KC} (hc : conj c * c = 1) {p q u}
    (b : PhaseBand p q u) (f) :
    freqTest f (c • u) = c • freqTest f u := by
  have e : (fun y => (2*f)⁻¹ • difZ (c • u) y y) =
      c • (fun y => (2*f)⁻¹ • difZ u y y) := by
    funext y
    have h := (b.hol y).atZ (.disc ..)
    have k : difZ (c • u) y y = c • difZ u y y := by
      simpa only [difZ_const, zero_mul, zero_add] using! (HolAt.const c).difZ_mul h y
    rw [k, smul_comm]; rfl
  dsimp only [freqTest]
  rw [e, port_kip_phase hc, port_kip_phase hc, smul_sub, smul_comm _ c]

theorem port_crest_roll [ArcTheory] [RibbonTheory] [IntegrationTheory]
    {q f a z} (g : Gauge q f a) (w : Coarse z) {c : KC} (hc : conj c * c = 1)
    (β k θ ψ) :
    let a' := fun x => c • a (x-θ)
    let z' := fun x => c • z (x-θ)
    crest β k (glint a' z') (gust (fun x => f (x-θ)) a' z') ψ =
      crest β k (glint a z) (gust f a z) (ψ-θ) := by
  simp only [sub_eq_add_neg]
  symm
  apply crest.translate (g.gust_ribbon w)
  · intro x; rw [glint, glint, port_kip_phase hc]
  · intro x; rw [gust, gust, port_freq_phase hc (g.coarse.band _), port_kip_phase hc]

theorem port_std_phase {c : KC} (hc : conj c * c = 1) (b : KC) (β f u) :
    conj (c*b) • qStd β f (c • u) = conj b • qStd β f u := by
  have e : qStd β f (c • u) = c • qStd β f u := by
    funext y
    simp only [qStd, Pi.smul_apply, qDil]
    rw [smul_comm _ c, smul_comm _ c]
  rw [e, smul_smul, mul_comm c b, map_mul, mul_assoc, hc, mul_one]

variable [Loom]

omit [Loom] in
theorem roll_real (k : K) (θ c a) :
    k • rowRoll θ c a = rowRoll θ c (k • a) := by
  funext j ψ; simp only [rowRoll, Pi.smul_apply]; rw [smul_comm]

namespace Seat

variable (s : Seat) (θ : K) (M : KS3) (χ : Word)

theorem step_unit (w) : conj (s.dyeStep χ w) * s.dyeStep χ w = 1 := by
  rw [dyeStep, KC.conj_phase, ← KC.phase_add, neg_add_cancel, KC.phase_zero]

namespace Strand

variable {s} {primary : Bool} {r sat p : ℝ} {z : Vars} {P}
    (h : s.Strand primary r sat p z 1.1 P)
    {i : Clr} {w : Word}
include h

local notation "t" => s.next θ M χ
local notation "x" => s.atZ z
local notation "x'" => Seat.atZ t (z.turn θ)
local notation "R" => s.ride θ M χ P
local notation "y" => s.rows x P
local notation "y'" => Seat.rows t x' R

variable [WallTheory] [IntegrationTheory] [KGeom] [Kinematics] [TubeTheory]

theorem amp_step (hi : s.Active i) :
    (t).rawAmp x' R i = rowRoll θ (s.dyeStep χ (Stem.car i)) (s.rawAmp x P i) := by
  rw [rawAmp, ride_eq]
  change s.ell^2 • (Line.recover _ s.ell _ _) = _
  rw [(h.stop.orbit θ M χ hi).recover (h.tube (port_car_pure _ i)), roll_real]; rfl

theorem ampH_step (hp : s.board.Positive w) (hu : s.board.Pure w) :
    (t).rawAmpH x' R w = rowRoll θ (s.dyeStep χ w) (s.rawAmpH x P w) := by
  rw [rawAmpH, ride_eq]
  change s.ell^2 • (Line.recover _ s.ell _ _) = _
  rw [(h.stop.orbitH θ M χ hp hu).recover (h.tube hu), roll_real]; rfl

theorem state_step (i j ψ) :
    (t).rawState x' R i j ψ = s.rawState x P i j (ψ-θ) := by
  by_cases hi : s.Active i
  · rw [rawState, h.amp_step θ M χ hi, Bowl.as_std, next_actual, s.tint_step, rowRoll,
      port_std_phase (s.step_unit χ _)]
    rfl
  · rw [((t).rows_blank _ _ (s.ride_blank _ _ _ (h.off hi))).2.1,
      (s.rows_blank _ _ (h.off hi)).2.1]; rfl

theorem harm_step (w j ψ) : (y').harm w j ψ = (y).harm w j (ψ-θ) := by
  by_cases k : Harm w ∧ s.board.Pure w ∧ P w ≠ 0
  · obtain ⟨b, u, e⟩ := k
    have u' : (t).board.Pure w := u
    simp only [rows, ite_eq_left (And.intro b u'), ite_eq_left (And.intro b u), rawStateH]
    rw [h.ampH_step θ M χ (h.shot e) u, Bowl.as_std, next_actual, s.phase_step, rowRoll,
      port_std_phase (s.step_unit χ _)]
    rfl
  · rw [show (y).harm w = 0 from not_not.mp (mt (s.rows_harm_nonzero _ _) k)]
    have e : (y').harm w = 0 := by
      by_contra n
      obtain ⟨b, u, f⟩ := (t).rows_harm_nonzero _ _ n
      exact k ⟨b, u, fun a => f (s.ride_blank _ _ _ a)⟩
    rw [e]; rfl

variable [RibbonTheory] [ArcTheory] [PayloadTheory] [BowlTheory] [MoldTheory]

theorem rows_step : y' = Vars.turn θ y := by
  apply Vars.ext
  case m =>
    funext i j ψ
    dsimp only [rows]
    rw [h.state_step, next_actual]; rfl
  case u =>
    funext i j ψ
    dsimp only [rows]
    rw [h.state_step, next_actual]; rfl
  case harm =>
    funext w j ψ
    exact h.harm_step ..
  case geo => exact (GeoVec.turn_zero _).symm
  case f =>
    funext i j ψ
    change (y').f i j ψ = (y).f i j (ψ-θ)
    by_cases hi : s.Active i
    · dsimp only [rows]
      rw [h.amp_step θ M χ hi, s.next_actual, s.amp_step]
      exact port_crest_roll (h.stop.gauge hi j)
        (h.stop.coarse_cut h.hole ((h.amp hi).web j))
        (s.step_unit χ (Stem.car i)) (s.β i) (-2/s.ell^2) θ ψ
    · rw [(h.blank hi).2.1, ((t).rows_blank _ _ (s.ride_blank _ _ _ (h.off hi))).2.2.2.1]
      rfl
  all_goals rfl

end Strand
end Seat

end

/-!
## Cell turns

Equivariance at all visits.
-/

section
open ZoomCalc

open Pack

variable [Request] [Design] [Block] [Loom]

theorem slots_turn (θ u g b) :
    (slots u g b).turn θ = slots u (GeoVec.turn θ g) b := rfl

namespace Seat.Stop

variable [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [ArcTheory] [RibbonTheory] [LinChangeTheory]
variable [KIPTheory] [IntegrationTheory] [GenericTheory] [FitKit.Core]
variable [Through] [CellarTheory] [BarTheory]
variable [KGeom] [MomentTheory] [TubeTheory]

variable {s : Seat} {primary : Bool} {r sat p : ℝ} {z : Vars} {lam : K}
    (h : s.Stop primary r sat p z)
    (k : s.Permit sat p lam)
    (θ : K) (M : KS3) (χ : Word)
include h k

local notation "t" => s.next θ M χ
local notation "z'" => z.turn θ
local notation "x" => s.atZ z
local notation "x'" => Seat.atZ t z'

theorem turns : s.Turns primary r sat p z lam θ M χ := by
  have g := h.step θ M χ
  have a := h.ledger k
  have b := g.ledger (lam := lam) k
  have u := h.spin θ M χ lam
  have spin := BarTheory.spin (a.buffer h.panorama) u
  have wt :
      (fun i => waveMass ((t).pack x' i) / (t).ell) =
      (fun i => waveMass (s.pack x i) / s.ell) := by
    funext i
    rw [← b.wave, ← a.wave, spin.mass]; rfl
  have knob : (t).knobs x' = GeoVec.turn θ (s.knobs x) := by
    unfold knobs
    rw [GeoVec.turn_scale]
    funext i
    rw [congrFun wt i, s.next_actual]; rfl
  refine ⟨g, s.next_actual .., u.bud, knob, fun lock => ?_⟩
  have raw : (t).raw lam x' = s.ride θ M χ (s.raw lam x) := by
    have bud : (t).bud lam x' = Bud.act _ _ (s.bud lam x) := u.bud
    rw [form_raw _ primary, s.form_raw primary, bud, (CellarTheory.solo a.air).G_act,
      knob, spin.rod, s.ride_add]; rfl
  have ctrl :
      (t).control lock lam x' = (s.control lock lam x).turn θ := by
    rw [b.control, a.control, spin.ears, h.toSound.energy_next, spin.pins, spin.virial,
      spin.σ, slots_turn, GeoVec.turn_scale]
    apply congrArg₂ (slots _)
    · funext i; rw [congrFun wt i]
    · split; · rfl
      rw [s.next_actual]; rfl
  dsimp only [eqn]
  rw [raw, (a.strand h.panorama).rows_step, ctrl, next_excess, Vars.port_turn_add, Vars.port_turn_add]

end Seat.Stop

end

/-!
## Axial stationarity

Carriers remain unmixed at rest.
-/

open ZoomCalc

open Pack

variable [Request] [Design] [Block] [Loom]

theorem Stem.rod_harm (x : Stem) (g) {w} (hw : Harm w) : x.rod g w = 0 := by
  classical
  have h i k : x.geoCol i k w = 0 := by
    rw [geoCol]
    split_ifs
    · exact Pi.single_eq_of_ne (Ne.symm (hw i)) _
    · rfl
  simp [rod_eq, h]

theorem Vars.port_rest {x : Vars} (h : ∀ θ, x.turn θ = x) (k : x.harm = 0) :
    x.Rest where
  harm := k
  m i j ψ := by simpa [turn] using congrArg (fun a => a.m i j ψ) (h ψ).symm
  f i j ψ := by simpa [turn] using congrArg (fun a => a.f i j ψ) (h ψ).symm
  u i j ψ := by simpa [turn] using congrArg (fun a => a.u i j ψ) (h ψ).symm
  geo i := by
    have a := congrArg (fun b => b.geo i 2) (h K.pi)
    have b := congrArg (fun b => b.geo i 3) (h K.pi)
    simp [turn, GeoVec.turn, K.cos_pi, K.sin_pi] at a b
    constructor <;> linarith

namespace Seat

theorem Rest.port_next {s : Seat} (h : s.Rest) (θ) :
    s.next θ s.frm s.χ = s := by
  apply Seat.ext
  case base => exact h.base.turn θ
  case w =>
    dsimp only [next]
    rw [KS3.az_mulVec]
    funext i; fin_cases i <;> simp [h.w]
  case W =>
    funext n
    have e : KS2.rotate 1 n = n :=
      (Reads.one.ks2_rotate (.rep n)).eq (.rep n) (.of_forall (S2.rotate_one _))
    dsimp only [next, Function.comp_apply]
    rw [← h.W θ (KS2.rotate _ n), port_comp_sky, mul_inv_cancel, e]
  all_goals rfl

theorem Permit.port_zero (s : Seat) (sat p) : s.Permit sat p 0 :=
  ⟨High.zero, fun e => (e rfl).elim⟩

variable [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [ArcTheory] [RibbonTheory] [LinChangeTheory]
variable [KIPTheory] [IntegrationTheory] [GenericTheory] [FitKit.Core]
variable [Through] [CellarTheory] [BarTheory]
variable [KGeom] [MomentTheory] [TubeTheory]
variable [ChaseTheory] [AFTheory]

theorem Stop.rest {s : Seat} {r sat p z} (h : s.Stop true r sat p z)
    (k : s.Rest) (d : z.Rest) (lock) : (s.eqn lock 0 z).Rest := by
  have pe := Permit.port_zero s sat p
  apply Vars.port_rest
  · intro θ
    have u := (h.turns pe θ s.frm s.χ).eqn lock
    rw [k.port_next, d.turn] at u
    exact u.symm
  let x := s.atZ z
  have a := h.ledger pe
  have f := a.fits h.panorama
  have car w (nz : (s.bud 0 x).X w ≠ 0) : ∃ i, Stem.car i = w := by
    refine (port_words w).resolve_left fun hw => nz ?_
    change s.waves _ _ = _
    have e : x.harm = 0 := by change s.base.harm + z.harm = 0; rw [k.base.harm, d.harm, zero_add]
    rw [waves_other _ _ hw, packH_nil _ (by rw [e]; rfl)]
  have b : (s.rows x (s.raw 0 x)).harm = 0 := by
    funext w
    by_contra nz
    obtain ⟨hw, _, g⟩ := s.rows_harm_nonzero _ _ nz
    have pos := (a.raw_fit h.panorama).shot g
    rw [form_raw _ true, Pi.add_apply, Stem.rod_harm _ _ hw, add_zero] at g
    obtain ⟨i, eq⟩ := Bud.G_car a.view.deck.valid le_rfl f.X car pos g
    exact hw i eq
  dsimp only [eqn, Vars.add_harm]
  rw [b, zero_add]
  exact zero_add 0

end Seat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
