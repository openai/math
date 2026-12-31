module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolPulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolTrip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeIncline
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude

/-!
# Probe response

## The leading row forces

Reflecting proof, probe response in membrane profile coordinates (ADS hcell,
iprice). Leading right-hand sides before Jacobian inversion: we show these fit
the profile spaces (`strike_fit`) and are exactly what's read from a principal
symbol (`strike_reading`). In particular:

* The chirp force of the even probes comes through scale variation of a
  multiplier (`Piper.edge`).
* The odd probes excite only the transverse state row (using parity
  and symbol calibration).

The symbol calculated here will serve as an intermediate between the
leading and exact equations. We also launch that comparison: a
`Recital` is an estimation task including leading and true forcing.
We resolve the local part of the forcing into symbols (exact drift
and leading "fair" symbol), and have a setup lemma for applying
the `Pr.Symbols` theory to the remaining (tidal) part.

## Comparing probe responses

The basic tide estimates are in `Recital.sail`. The difference between
exact tide action and symbol action becomes a priced tail on the tour,
taken constant in "time" (path parameter), as now we're solving at one
seat. We have a sharp Lipschitz price in longitude.

`noise` is a reading which gives exact probe-induced forces (on each
carrier). We beat `note` (leading) against `noise`, through
`middle` — principal symbol at actual solution variables. The earlier
calculus of symbol estimates means we can price errors relatively
easily; we can read symbols all along a tour when we only have to
consider actual probe forces at one point. Again we get a spin gain
from the common symbol.

This achieves row estimates (`Recital.clear`, `box`, `near`).
Then `gong` passes to the actual linear responses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

section

open ZoomCalc Pack Pr

section
variable [Request] [Design] [Block]

/-- Basic probe symbol. -/
def Rune.peck (c : Call) (β ψ : K) : Rune :=
  fun y => (c.drive ψ y, 0, -c.slope,
    -(2 / β * (-c.mix 0 * K.sin ψ + c.mix 1 * K.cos ψ)))

namespace Rune
variable (c : Call) (β f ψ : K) (A : Orbital)

theorem key : act f A (peck c β ψ) = c.key β f ψ A := by
  have r : Pi.single 0 (1 : K) = arr2 1 0 := by funext i; fin_cases i <;> rfl
  have z : Pi.single 1 (1 : K) = arr2 0 1 := by funext i; fin_cases i <;> rfl
  funext y
  simp [act_apply, peck, Call.key, pOp, r, z, ←mul_smul, mul_comm _ f]
  abel

@[simp] theorem peck_zero : peck 0 β ψ = 0 := by
  funext; change (_, _, -(0 : K), _) = _
  have e (y) : (0 : Call).drive ψ y = 0 := by
    change 0 - y 1 * (0 * _ + 0 * _) = _
    ring
  simp [e, show (0 : Call).mix = 0 from rfl]

theorem peck_tap (t) :
    peck (Piper.tap t) β ψ = note (fun y => (Piper.tap t).tap (y 0)) := by
  funext; simp [peck, note, Call.drive, Piper.tap]

theorem peck_odd :
    let a i := note (fun y => y i)
    let pair (v w : K) := v • a 1 - (2 / β * w) • mom 1
    (fun k => peck (Piper.odd k) β ψ) =
      arr4 (a 0) (mom 0) (pair (-K.sin ψ) (K.cos ψ)) (pair (K.cos ψ) (K.sin ψ)) := by
  dsimp only
  funext k y
  fin_cases k <;> simp [peck, Call.drive, Piper.odd, note, mom] <;> exact mul_comm ..
end Rune

namespace Piper

def mate (t z : K) :=
  (tap t).tap z - (tap t).tap z ^ 2

theorem tap_deriv (t z : K) :
    HasDifZ (tap t).tap z z (-2 * mate t z) := by
  have a := (HasDifZ.const t).mul (HasDifZ.id (x := z) (v := z))
  have h := (((HasDifZ.const 1).add (a.mul a)).inv (by rw [←pow_two]; positivity))
  simp only [←pow_two] at h
  refine h.congr_value ?_
  simp only [mate, tap]
  field_simp
  ring

theorem mate_reg {t} (h : (tap t).Gentle) : RegularZ 0 (mate t) Set.univ :=
  h.tap.sub (h.tap.pow 2)

private theorem soft {u : Orbital} (hu : SoftZ u) {f : K → K}
    (hf : RegularZ 0 f Set.univ) : SoftZ (fun y => f (y 0) • u y) := by
  obtain ⟨p, hp, hp0⟩ := (hu.bands.and (Filter.eventually_ge_atTop 0)).exists
  exact (hp.smul_of_right
    (hf.liftsOn.comp (LiftsOn.id.apply 0) (Set.mapsTo_univ ..))
    (fun y _ a b => hf.hol (y 0) trivial (a 0)
      (fun _ ht => ((mem_disc.mp (b ht)).mono hp0).apply 0))).softZ

def bending (R σ ψ d : K) (u : Orbital) : Fin 4 → Orbital :=
  let pair (v w : K) :=
    d • (v • yOp 1 u) - (2 * w) • d • σ • pOp 1 u
  arr4
    (d • yOp 0 u)
    (d • R • pOp 0 u)
    (pair (-K.sin ψ) (K.cos ψ))
    (pair (K.cos ψ) (K.sin ψ))

theorem bowed_eq (k a ψ u) :
    bowed k a ψ u =
      bending |a.β| a.sign ψ (a.D ψ)⁻¹ u k := by
  have e0 : Pi.single 0 (1 : K) = arr2 1 0 := by funext i; fin_cases i <;> rfl
  have e1 : Pi.single 1 (1 : K) = arr2 0 1 := by funext i; fin_cases i <;> rfl
  funext
  fin_cases k <;> simp [bowed, bending, yOp, pOp, Bowl.width, e0, e1, div_eq_mul_inv] <;> module
end Piper

namespace Face.Centered
variable [ArcTheory] [QuadTheory] [BowlTheory] {x : Face} (hx : x.Centered)
include hx

theorem flat (v : K) :
    x.score (Ticket.rune (Rune.note (fun _ => v))) = (v, 0, 0) := by
  rw [(hx.match_note_const v).score, map_smul, map_smul, hx.mass_u, hx.side_u]
  simp

theorem cap {t} (h : (Piper.tap t).Gentle) (ψ) :
    let c := Piper.cap t x.D x.u
    let d := Piper.edge t x.D x.u
    x.score (Ticket.rune (Rune.peck (Piper.tap t) x.β ψ)) =
      (x.mass c, (x.m / x.f) * x.mass d, across x.u c) := by
  dsimp only
  rw [Rune.peck_tap]
  let f := (Piper.tap t).tap
  let g z := -2 * Piper.mate t z
  have e := hx.match_note (fun y => f (y 0)) (fun y => g (y 0))
    (fun y => (Piper.tap_deriv t (y 0)).congr_line (Filter.Eventually.of_forall fun _ => rfl))
    (Piper.soft hx.soft_A h.tap)
    (Piper.soft hx.soft_A ((RegularZ.const (-2)).mul (Piper.mate_reg h)))

  have c : (fun y => f ((x.D⁻¹ • y : Y) 0) • x.u y) = Piper.cap t x.D x.u := by
    funext; simp [f, Piper.cap, div_eq_mul_inv, mul_comm]
  have d : (fun y => g ((x.D⁻¹ • y : Y) 0) • x.u y) = (-2 : K) • Piper.edge t x.D x.u := by
    funext; simp [Piper.edge, g, Piper.mate, div_eq_mul_inv, mul_comm _ x.D⁻¹, mul_smul]
  rw [c, d, map_smul] at e
  rw [e.score, hx.side, smul_eq_mul]
  congr 2
  ring

theorem bend [IntegrationTheory] [GenericTheory] (k ψ) :
    x.score (Ticket.rune (Rune.peck (Piper.odd k) x.β ψ)) =
      (0, 0, Piper.bending |x.β| (x.β/|x.β|) ψ x.D⁻¹ x.u k) := by
  have y i := hx.score_odd (hx.half_note i) (by simp [kip2_real_right, hx.y])
  have p i := hx.score_odd (hx.half_p i) (by simp [kip2_real_right, hx.p])
  have pair (v w: K) :
      x.score (Ticket.rune (v • Rune.note (fun y => y 1) - (2 / x.β * w) • Rune.mom 1)) =
        (0, 0, x.D⁻¹ • v • yOp 1 x.u - (2 * w) • x.D⁻¹ • (x.β / |x.β|) • pOp 1 x.u) := by
    simp [y, p, smul_smul, mul_comm v]
    congr 1
    field_simp [hx.β, abs_ne_zero.mpr hx.β, hx.Dpos.ne']
    rw [sq_abs, mul_comm]
  rw [congrFun (Rune.peck_odd x.β ψ) k]
  fin_cases k
  · exact y 0
  · simpa [Piper.bending, smul_smul, div_eq_mul_inv, mul_comm] using p 0
  · exact pair (-K.sin ψ) (K.cos ψ)
  · exact pair (K.cos ψ) (K.sin ψ)

end Face.Centered
end

variable [Request] [Design] [Block] [Loom]

open Classical

def Tune.level (s : Seat) : Tune → K
  | .sky => integralZ circleZ s.rimLight
  | .hush => 1
  | _ => 0

def Tune.air : Tune → K
  | .sky => 1
  | _ => 0

namespace Seat
variable (s : Seat)

/-- Principal probe symbol. -/
def peck (t : Tune) (c : Call) (β ψ : K) : Rune :=
  Rune.note (fun _ => t.level s - t.air * s.rimLight ψ) - Rune.peck c β ψ

def bell (t : Tune) (i : Clr) (ψ : K) :=
  s.peck t (t.call s.board i) (s.β i) ψ

/-- A centered face. -/
def baseFace (i : Clr) (j : Fin 2) (ψ : K) (v : KC) : Face :=
  ⟨s.β i, s.base.m i j ψ, s.base.f i j ψ, s.base.u i j ψ, v, s.base.u i j ψ⟩

theorem strike_fields (t) :
    (s.strike t).nu = t.ears ∧ (s.strike t).geo = 0 ∧
    (s.strike t).b = 0 ∧ (s.strike t).harm = 0 := by
  cases t <;> exact ⟨rfl, rfl, rfl, rfl⟩

section
variable [ArcTheory] [QuadTheory] [BowlTheory] [IntegrationTheory] [GenericTheory]

/-- The principal symbol reads the leading forcing at the base. -/
theorem strike_reading (t : Tune) {i : Clr} (hi : s.Active i)
    (g : t.vocal = true → (t.call s.board i).Gentle)
    (j : Fin 2) (v : K → KC) (h : ∀ ψ, (s.baseFace i j ψ (v ψ)).Centered) :
    Tour.Reading (fun ψ => (s.baseFace i j ψ (v ψ)).score (Ticket.rune (s.bell t i ψ)))
      (s.strike t) i j := by
  let x ψ := s.baseFace i j ψ (v ψ)
  have f : s.board.flag = s.flag := rfl
  change Tour.Reading (fun ψ => (x ψ).score (Ticket.rune
    (s.peck t (t.call s.board i) (x ψ).β ψ))) _ _ _
  change ∀ ψ, (x ψ).Centered at h
  simp only [peck, map_sub, fun ψ => (h ψ).flat]
  have z : rebase (fun _ => 0) = 0 := map_zero _
  cases t with
  | tap l a =>
    simp only [Tune.call, f, Tune.level, Tune.air]
    by_cases e : |s.flag i| = |s.flag l|
    · have k : (Piper.tap a).Gentle := by
        have u := g rfl
        rwa [Tune.call, f, ite_eq_left e] at u
      simp only [ite_eq_left e, fun ψ => (h ψ).cap k]
      constructor <;> simp [strike, peal, hi, e] <;> (intros; rfl)
    · constructor <;> simp [e, strike, peal, z]
  | odd l k =>
    simp only [Tune.call, f, Tune.level, Tune.air]
    by_cases e : |s.flag i| = |s.flag l|
    · simp only [ite_eq_left e, fun ψ => (h ψ).bend k]
      constructor <;> simp [e, z, strike, bow, hi, Piper.bowed_eq]
      exact fun _ => rfl
    · constructor <;> simp [e, strike, bow, z]
  | hush =>
    have r (β ψ) : Rune.peck (Piper.tap 0) β ψ = Rune.note (fun _ => 1) := by
      rw [Rune.peck_tap]; simp [Piper.tap]
    simp [Tune.call, Tune.level, Tune.air, r, fun ψ => (h ψ).flat]
    exact ⟨fun _ => rfl, z, fun _ => rfl⟩
  | sky =>
    simp [Tune.call, Tune.level, Tune.air]
    refine ⟨fun _ => ?_, z, fun _ => rfl⟩
    simp [strike, hi, lon, KS2.rotate_one]; rfl
  | shove _ =>
    simp [Tune.call, Tune.level, Tune.air]
    exact ⟨fun _ => rfl, z, fun _ => rfl⟩

end
end Seat

/-! ## Compatibility -/

section
omit [Loom]

variable {p e : ℝ} {s : K}

theorem Chirps.Reg.meanFlip [IntegrationTheory] {f : Chirps} (h : Chirps.Reg p f) (j : Fin 2) :
    integralZ circleZ (f j.rev) = integralZ circleZ (f j) := by
  have g := h.ribbon j.rev
  rw [←circleZ_translate K.pi g.periodic g.lifts]
  simp only [h.flip]

theorem Chirps.Reg.center [IntegrationTheory] {f : Chirps} (h : Chirps.Reg p f) :
    Chirps.Reg p (fun j => rebase (f j)) where
  ribbon j := (h.ribbon j).rebase
  flip j ψ := by rw [rebase_apply, rebase_apply, h.flip, h.meanFlip]

namespace Sheets.Reg

section
variable [LinChangeTheory] [IntegrationTheory] {u v : Sheets}
  (hu : Sheets.Reg p e s u) (hv : Sheets.Reg p e s v) (hs : s ^ 2 = 1)

include hu hv hs

private theorem ipFlip (j : Fin 2) (ψ) :
    kip2 (u j.rev (ψ + K.pi)) (v j.rev (ψ + K.pi)) =
      kip2 (u j ψ) (v j ψ) := by
  have k : KOrth yflip := by
    intro a b
    rw [pairZ_pi, pairZ_pi]
    simp [Fin.sum_univ_two, yflip]
  have e : kip2 (fun y => u j.rev (ψ + K.pi) (yflip y))
      (fun y => v j.rev (ψ + K.pi) (yflip y)) =
      kip2 (u j.rev (ψ + K.pi)) (v j.rev (ψ + K.pi)) :=
    k.integralZ_comp ((((hu.web _).band _).softZ.bilinear ((hv.web _).band _).softZ
      kipLinear).integrableZ)
  rw [←e]; simp only [hu.flip, hv.flip]
  change kip2 (s • _) (s • _) = _
  rw [kip2_real_left, kip2_real_right, smul_smul, ←pow_two, hs, one_smul]

variable [RibbonTheory]

theorem pairing :
    Chirps.Reg p (fun j ψ => (kip2 (u j ψ) (v j ψ)).re) where
  ribbon j := ((hu.web j).kip2 (hv.web j)).re
  flip j ψ := congrArg KC.re (hu.ipFlip hv hs j ψ)

theorem project : Sheets.Reg p e s (fun j ψ => across (u j ψ) (v j ψ)) where
  web j := (hv.web j).sub (((hu.web j).kip2 (hv.web j)).smul_web (hu.web j))
  flip j ψ y := by simp [across, alongside, hu.ipFlip hv hs, hu.flip, hv.flip, smul_sub]

end

end Sheets.Reg

variable [ArcTheory]

/-- Apply a cap depending on scaled coordinate zero. -/
theorem Web.window {u} (hu : Web p 0 0 u) {d} (hd : Ribbon p d) (dp : Price 0 d)
    {f : K → K} (hf : RegularZ 0 f Set.univ) :
    Web p 0 0 (fun ψ y => f (y 0 * d ψ) • (u ψ y : KC)) where
  lifts :=
    (hf.liftsOn.comp
      ((LiftsOn.id.snd.apply 0).mul (hd.lifts.comp LiftsOn.id.fst (Set.mapsTo_univ ..)))
      (Set.mapsTo_univ ..)).smul hu.lifts
  periodic ψ m hm := by simp only [hd.periodic ψ hm, hu.periodic ψ hm]
  support ψ y h := hu.support ψ y (fun z => h (by rw [z, smul_zero]))
  hol ψ y g ga gm := by
    let x t := (g t).2 0 * d (g t).1
    have ya (t) (ht : t ∈ delta) := (mem_disc.mp (gm ht).2).price
    by_cases h : Price 0 y
    · have a : Arc x := (ga.2 0).mul (hd.hol ψ ga.1 (fun _ ht => (gm ht).1))
      have xp (t) (ht : t ∈ delta) : Price 0 (x t) := by
        have p : Price 0 (g t).2 := sub_add_cancel (g t).2 y ▸ (ya t ht).add h
        exact ((p 0).mul (dp _)).mono (by simp)
      exact (hf.hol (x 0) trivial a (fun _ ht => a.high_sub xp ht zero_mem_delta)).smul
        (hu.hol ψ y ga gm)
    · refine (Arc.const (0 : KC)).congr fun t ht => ?_
      have z : u (g t).1 (g t).2 = 0 := hu.eq_zero _ fun p =>
        h (sub_sub_cancel _ y ▸ (p.mono (by simp)).sub (ya t ht))
      simp [Function.uncurry, z]

namespace Sheets.Reg

variable {u} (hu : Sheets.Reg p e s u)
include hu

theorem window (hp : p = e) {D : Chirps} (hd : Chirps.Reg p (fun j ψ => (D j ψ)⁻¹))
    (dp : Price 0 (fun j ψ => (D j ψ)⁻¹)) {f : K → K} (hf : RegularZ 0 f Set.univ) :
    Sheets.Reg p e s (fun j ψ y => f (y 0 / D j ψ) • u j ψ y) where
  web j := by
    have h := hu.web j
    rw [sub_eq_zero.mpr hp] at h ⊢
    simp only [div_eq_mul_inv]
    exact h.window (hd.ribbon j) (dp j) hf
  flip j ψ y := by
    simp only [div_eq_mul_inv, hd.flip j ψ, hu.flip, show yflip y 0 = y 0 from rfl, smul_comm _ s]

theorem bend [RibbonTheory] [ElemTheory] (hp : 0 ≤ p) {d} (hd : Chirps.Reg p d) (R σ k) :
    Sheets.Reg p e s (fun j ψ => Piper.bending R σ ψ (d j ψ) (u j ψ) k) where
  web j := by
    have h := hu.web j
    have f := Duo.ribbon_sin hp
    have g := Duo.ribbon_cos hp
    have m := hd.ribbon j
    have w := m.smul_web ((h.momentum 1).const_smul σ)
    fin_cases k
    · exact m.smul_web (h.coordinate 0)
    · exact m.smul_web ((h.momentum 0).const_smul R)
    · exact (m.smul_web (f.neg.smul_web (h.coordinate 1))).sub
        (((Ribbon.const 2).mul g).smul_web w)
    · exact (m.smul_web (g.smul_web (h.coordinate 1))).sub
        (((Ribbon.const 2).mul f).smul_web w)
  flip j ψ y := by
    fin_cases k <;> simp [Piper.bending, hu.p_flip_one, hu.p_flip_zero, yOp, hu.flip, hd.flip,
      show yflip y 1 = -y 1 from rfl, show yflip y 0 = y 0 from rfl,
      K.cos_add_pi, K.sin_add_pi, smul_comm s, sub_eq_add_neg, smul_add]

end Sheets.Reg
end

/-- Ears only change on active colors. -/
theorem Tune.ears_off {t : Tune} {C} (h : t.Fits C) {i} (hi : ¬ C.Active i) : t.ears i = 0 := by
  cases t with
  | shove δ =>
    have a : i ≠ 1 := fun e => hi (e.symm ▸ h.1)
    have b : i ≠ 2 := fun e => hi (e.symm ▸ h.2)
    simp [Tune.ears, Pi.single_eq_of_ne, a, b]
  | _ => rfl

omit [Loom] in
private theorem duet {p} {f g} (h : Chirps.Reg p f) (k : Chirps.Reg p g) :
    Chirps.Reg p (fun j ψ => f j ψ * g j ψ) :=
  ⟨fun j => (h.ribbon j).mul (k.ribbon j), fun j ψ => congrArg₂ (· * ·) (h.flip j ψ) (k.flip j ψ)⟩

private def Suits (v : Venue) (i : Clr) (m f : Chirps) (u : Sheets) : Prop :=
  Chirps.Reg (v.pc i) m ∧ Chirps.Reg (v.pc i) f ∧
  (∀ j, integralZ circleZ (f j) = 0) ∧
  Sheets.Reg (v.pc i) (v.ec i) (v.sign i) u

private theorem suits_m {v i m} (h : Chirps.Reg (v.pc i) m) :
    Suits v i m 0 0 :=
  ⟨h, .zero, fun _ => integralZ_zero _, .zero⟩

private theorem suits_zero {v i} : Suits v i 0 0 0 :=
  suits_m .zero

namespace Seat.Sturdy

variable {s : Seat} {M : Meter} (h : s.Sturdy M) {i : Clr}
local notation "v" => s.venue M.r M.sat M.r

include h

theorem width (i) : M.r ≤ (v).ec i ∧ (v).pc i = (v).ec i := by
  simp only [Venue.ec, Venue.pc, Venue.ew, Venue.pw, Seat.venue]
  rw [max_eq_right h.sat_ge]; split <;> simp [h.sat_ge]

variable [Through] [CoverTheory] [Echo.Rays.RowSeparation]

theorem center_freq (hi : s.Active i) (j ψ) :
    ExactPrice (2 * M.r - 2 * (v).ec i) (s.base.f i j ψ) := by
  have g : h.lounge.On (h.lounge.car i) := .car hi
  rw [←add_zero s.base.f]
  exact (g.freq zero_mem_delta j ψ).2

variable [ArcTheory]

theorem ratio (hi : s.Active i) :
    Chirps.Reg ((v).pc i) (fun j ψ => s.base.m i j ψ / s.base.f i j ψ) := by
  have f := h.shape.f i
  simp only [div_eq_mul_inv]
  exact duet (h.shape.m i)
    ⟨fun j => (f.ribbon j).inv_of_exact (h.center_freq hi j),
     fun j ψ => congrArg Inv.inv (f.flip j ψ)⟩

variable [ElemTheory] [RibbonTheory] [IntegrationTheory] [LinChangeTheory]

local notation "U" => s.base.u i
local notation "D" => size s i

private theorem suits_peal (hi : s.Active i) {a} (g : (Piper.tap a).Gentle) :
    let m := fun j ψ => -(kip2 (U j ψ) (Piper.cap a (D j ψ) (U j ψ))).re
    let f := fun j => rebase (fun ψ => -(s.base.m i j ψ / s.base.f i j ψ) *
      (kip2 (U j ψ) (Piper.edge a (D j ψ) (U j ψ))).re)
    let u := fun j ψ => -across (U j ψ) (Piper.cap a (D j ψ) (U j ψ))
    Suits (v) i m f u := by
  have p : Price 0 (fun j ψ => (D j ψ)⁻¹) :=
    fun j ψ => (h.round hi j ψ).2.inv.price.mono (by rarith [(h.width i).1])
  have hd := h.inv_size_reg hi
  have hu := h.shape.u i
  have c := hu.window (h.width i).2 hd p g.tap
  have d := hu.window (h.width i).2 hd p (Piper.mate_reg g)
  exact ⟨(hu.pairing c (h.sign_sq i)).neg,
    (duet (h.ratio hi).neg (hu.pairing d (h.sign_sq i))).center,
    fun _ => rebase_mean _, (hu.project c (h.sign_sq i)).neg⟩

private theorem suits (hi : s.Active i) (t : Tune)
    (g : t.vocal = true → (t.call s.board i).Gentle) :
    Suits (v) i ((s.strike t).m i) ((s.strike t).f i) ((s.strike t).u i) := by
  cases t with
  | tap l a =>
    by_cases e : |s.flag i| = |s.flag l|
    · have u := g rfl
      rw [Tune.call, show s.board.flag = s.flag from rfl, ite_eq_left e] at u
      simp [strike, peal, hi, e, -neg_mul]
      exact h.suits_peal hi u
    · simp [strike, peal, e]
      exact suits_zero
  | odd l k =>
    by_cases e : |s.flag i| = |s.flag l|
    · simp [strike, bow, hi, e, Piper.bowed_eq]
      exact ⟨.zero, .zero, fun _ => integralZ_zero _,
        ((h.shape.u i).bend (h.pc_pos i) (h.inv_size_reg hi)
          |s.β i| (s.β i/|s.β i|) k).neg⟩
    · simp [strike, bow, e]
      exact suits_zero
  | sky =>
    simp [strike, hi, lon, KS2.rotate_one]
    have r := h.rimRibbon.mono (show M.r ≤ (v).pc i by rarith [h.width i])
    apply suits_m
    refine ⟨fun _ => (Ribbon.const _).sub r, fun j ψ => ?_⟩
    have k := KS2.longitude_neg ψ 0
    rw [neg_zero] at k
    rw [k, h.field.even]
  | _ => exact suits_zero

theorem strike_fit {t : Tune} (ht : t.Fits s.board)
    (g : t.vocal = true → ∀ i, s.Active i → (t.call s.board i).Gentle) :
    (v).Fit (s.strike t) := by
  obtain ⟨n, p, _, k⟩ := s.strike_fields t
  have off i (hi : ¬ s.Active i) :
      (s.strike t).m i = 0 ∧ (s.strike t).f i = 0 ∧
      (s.strike t).u i = 0 ∧ (s.strike t).nu i = 0 := by
    rw [n, Tune.ears_off ht hi]
    cases t <;> simp [strike, bow, peal, hi]
  have a i : Suits (v) i ((s.strike t).m i) ((s.strike t).f i) ((s.strike t).u i) := by
    by_cases hi : s.Active i
    · exact h.suits hi t (fun e => g e i hi)
    · obtain ⟨r, s₁, u, _⟩ := off i hi
      rw [r, s₁, u]
      exact suits_zero
  exact {
    m := fun i => (a i).1
    f := fun i => (a i).2.1
    mean := fun i => (a i).2.2.1
    u := fun i => (a i).2.2.2
    off := off _
    geo := fun _ => by rw [p]; rfl
    shot := by rw [k]; exact fun h => False.elim (h rfl)
    harm := by rw [k]; exact fun _ => .zero
    lifts := by rw [k]; exact fun _ => .const 0 }

end Seat.Sturdy

/-! ## Regularity of the basic symbol -/

section
omit [Loom]

theorem Web.applique {p q s : ℝ} {u : Pattern KC} (hu : Web p q s u)
    {f : Y → K} (hf : RegularZ q f Set.univ) :
    Web p q s (fun ψ y => f y • u ψ y) where
  lifts := (hf.liftsOn.comp LiftsOn.id.snd (Set.mapsTo_univ ..)).smul hu.lifts
  periodic ψ m hm := by simp only [hu.periodic ψ hm]
  hol ψ y _ a g := (hf.hol y trivial a.2 (fun _ h => (g h).2)).smul (hu.hol ψ y a g)
  support ψ y h := hu.support ψ y (fun z => h (by rw [z, smul_zero]))

private theorem slot {f : K → K} {p} (hf : RegularZ p f Set.univ) :
    RegularZ p (fun y : Y => f (y 0)) Set.univ :=
  hf.comp (RegularZ.id'.apply 0) (Set.mapsTo_univ ..)
    (fun _ _ _ hy => (mem_disc.mp hy).apply 0)

namespace Web
variable [ElemTheory] {p q s : ℝ} {u : Pattern KC} (hu : Web p q s u)
  (hp : 0 ≤ p) (hq : 0 ≤ q) {c : Call} (g : c.Gentle)
include hu hp hq g

theorem drive : Web p q s (fun ψ y => c.drive ψ y • u ψ y) := by
  let f ψ := c.mix 0 * K.cos ψ + c.mix 1 * K.sin ψ
  have r : Ribbon p f :=
    ((Ribbon.const _).mul (Duo.ribbon_cos hp)).add ((Ribbon.const _).mul (Duo.ribbon_sin hp))
  simp only [Call.drive, sub_smul, mul_comm _ (_ + _ : K), mul_smul]
  exact (hu.applique (slot (g.tap.weaken hq))).sub (r.smul_web (hu.coordinate 1))

theorem peck [RibbonTheory] {f} (hf : Ribbon p f) (β) :
    Web p q s (fun ψ => Rune.act (f ψ) (u ψ) (Rune.peck c β ψ)) := by
  have d ψ y : Rune.act (f ψ) (u ψ) (Rune.peck c β ψ) y =
      f ψ • c.drive ψ y • u ψ y + (-c.slope) • pOp 0 (u ψ) y +
        (-(2 / β * (-c.mix 0 * K.sin ψ + c.mix 1 * K.cos ψ))) • pOp 1 (u ψ) y := by
    simp [Rune.act_apply, Rune.peck, smul_comm (f ψ)]
  simp only [fun ψ => funext (d ψ)]
  exact ((hf.smul_web (hu.drive hp hq g)).add ((hu.momentum 0).const_smul _)).add
    (((Ribbon.const _).mul (((Ribbon.const _).mul (Duo.ribbon_sin hp)).add
      ((Ribbon.const _).mul (Duo.ribbon_cos hp)))).neg.smul_web (hu.momentum 1))

end Web

theorem Coast.peck {c : Call} (g : c.Gentle) {β b} (k : ExactPrice 0 β) (hb : 0 ≤ b) :
    Coast b (-b) (-b) (fun _ ψ => Rune.peck c β ψ) := by
  have tap : Coast b (-b) (-b) (fun _ _ y => c.tap (y 0)) :=
    .still ⟨fun _ => (slot (g.tap.weaken hb)).mono (Set.subset_univ ..),
      fun hy => .const (g.growth _ (neg_nonpos.mpr hb) (hy 0))⟩
  have z : Coast b (-b) (-b) (fun _ _ y => y 1) :=
    .still ⟨fun _ => RegularZ.id'.apply 1, fun hy => .const (hy 1)⟩
  have a : Coast b 0 0 (fun _ ψ _ => K.sin ψ) :=
    .uniform ⟨.const (fun _ => .sin _), fun _ _ _ _ _ hy => by simpa using Price.sin_sub hy⟩
  have d : Coast b 0 0 (fun _ ψ _ => K.cos ψ) :=
    .uniform ⟨.const (fun _ => .cos _), fun _ _ _ _ _ hy => by simpa using Price.cos_sub hy⟩
  have mx i : Coast b 0 0 (fun _ _ _ => c.mix i) := .constant (.const (g.mix i))
  have k' : Coast b 0 0 (fun _ _ _ => 2 / β) := .constant (.const (by zprice [k]))
  refine (tap.sub ((z.mul (((mx 0).mul d).add ((mx 1).mul a))).relax (by simp))).pair ?_
  refine zero.pair ((constant (.const g.slope.neg)).relax (neg_nonpos.mpr hb) |>.pair ?_)
  exact (k'.mul (((mx 0).neg.mul a).add ((mx 1).mul d))).neg.relax (by rarith [hb])
end

/-! ## The local part of probe forcing -/

open Screen

variable [Tide] [Chime]

def Tour.cell (T : Tour) : Stem :=
  (T.s 0).form T.M.primary 0 (T.x 0)

omit [Tide] [Chime] in
theorem Tour.cell_frame (T : Tour) : T.cell.can.frm = (T.s 0).frm := by
  unfold cell Seat.form; split <;> rfl

omit [Tide] in
/-- We can transfer playability to the base board (the canopy frequency
data aren't used). -/
theorem Seat.play_board (s : Seat) {r t χ prim a x}
    (h : Tune.Play (s.form prim a x).can r s.ell t χ) :
    Tune.Play s.board r s.ell t χ := by
  unfold form at h
  split at h
  · exact h
  change t.Play (s.can x) _ _ χ at h
  have e i : t.call s.board i = t.call (s.can x) i := by cases t <;> rfl
  exact ⟨by cases t <;> exact h.fits, h.broad,
    fun v i hi => (e i).symm ▸ h.rings v i hi,
    fun v i hi => (e i).symm ▸ h.gentle v i hi⟩

/-- Request for row estimates at one seat (`0` on a tour).
No analytic variation of the forcing or of its response is needed! -/
structure Recital (T : Tour) where
  t : Tune
  χ : Signal
  here : 0 ∈ T.S.samples
  play : t.Play (T.s 0).board T.M.r T.ℓ χ
  ears : Price T.M.k t.ears
  fits : T.Fits 0 (T.cell.blow (t.kick T.cell χ))

namespace Recital
variable {T : Tour} (G : Recital T)

def level := G.t.level (T.s 0)
def air := G.t.air

def blown := T.cell.blow (G.t.kick T.cell G.χ)
def source := (T.s 0).coded (T.z 0) G.t.ears G.blown
def lead := (T.s 0).strike G.t

def wave (w : Word) : Rad :=
  if G.t.vocal then Tide.op G.χ (T.X 0 w) else 0

def localOp : Rad → Rad :=
  G.level • mADens 1 - G.air • T.fieldOp 0

def drift (P : Rail) :=
  G.level • P.flame T.ℓ - G.air • T.pool P

def fair (P : Rail) :=
  G.level • P.flame 0 - G.air • T.rim

theorem blown_eq (w : Word) : G.blown w = G.localOp (T.X 0 w) - G.wave w := by
  let s := T.cell
  let a := G.t.kick s G.χ
  have sky : s.skyMean = Tune.sky.level (T.s 0) := by
    simp only [Stem.skyMean, lon, s, Tour.cell_frame]
    simp only [Tour.cell, Seat.form, Seat.bud, Function.comp_apply,
      ←KS2.rotate_mul, inv_mul_cancel, KS2.rotate_one]
    rfl
  have b : a.y.b = G.level := by
    unfold a level; cases G.t <;> first | rfl | exact sky
  have x : a.y.X w = -G.wave w := by
    unfold a wave
    cases G.t <;> simp [Tune.vocal] <;> rfl
  have d : mADens (fun n => (a.y.W n : KC)) (s.X w) =
      G.air • T.fieldOp 0 (s.X w) := by
    have z : mADens (fun _ => ((0 : K) : KC)) (s.X w) = (0 : K) • T.fieldOp 0 (s.X w) := by
      rw [Tour.dens_const, zero_smul, zero_smul]
    unfold a air
    cases G.t with
    | sky => exact (one_smul _ _).symm
    | _ => exact z

  change a.y.X w - mADens _ (s.X w) = _
  rw [x, Tour.dens_sub, d, Tour.dens_const, b]
  change _ = G.level • mADens 1 (s.X w) - G.air • T.fieldOp 0 (s.X w) - G.wave w
  abel

theorem air_price : Price 0 G.air := by
  unfold air Tune.air; split
  · exact .one
  · exact .zero

theorem level_price [GenericTheory] [IntegrationTheory] [ElemTheory] : Price 0 G.level := by
  have h := T.sturdy zero_mem_delta
  unfold level Tune.level
  split
  · exact price_circleZ (h.rimRibbon.lifts.mono (Set.subset_univ ..))
      (fun _ _ => h.edge.price _)
  · exact .one
  · exact .zero

theorem fair_eq (P : Rail) (ψ) :
    G.fair P 0 ψ = Rune.note (fun _ => G.level - G.air * (T.s 0).rimLight ψ) := by
  funext; simp [fair, Tour.rim, Rune.note, Rail.flame, Rune.flame]
  rfl

theorem source_fields :
    G.source.nu = G.t.ears ∧ G.source.geo = 0 ∧ G.source.b = 0 ∧
    G.source.harm = (T.rows 0 G.blown).harm :=
  ⟨zero_add _, zero_add _, zero_add _, add_zero _⟩

theorem source_reads {f i j} (h : Tour.Reading f (T.rows 0 G.blown) i j) :
    Tour.Reading f G.source i j where
  mass ψ := (h.mass ψ).trans (add_zero _).symm
  state ψ := (h.state ψ).trans (add_zero _).symm
  freq := h.freq.trans (add_zero _).symm

theorem lead_fields :
    G.lead.nu = G.t.ears ∧ G.lead.geo = 0 ∧ G.lead.b = 0 ∧ G.lead.harm = 0 :=
  (T.s 0).strike_fields G.t

theorem source_fit [Through] [CoverTheory] : (T.v 0).Fit G.source := by
  have z : (T.v 0).Fit 0 := .zero
  have b : (T.v 0).Fit (T.rows 0 G.blown) := (T.window G.here).rows (by simp) G.fits
  exact b.add (show (T.v 0).Fit { (0 : Vars) with nu := G.t.ears } from
    { z with off := fun hi => ⟨rfl, rfl, rfl, Tune.ears_off G.play.fits hi⟩ })

variable [ArcTheory] [ElemTheory] [IntegrationTheory] {P : Rail} (h : T.On P)

include h

theorem drift_cost [GenericTheory] :
    Coast T.band 0 0 (G.drift P) :=
  ((h.flame.stretch (.const G.level_price)).sub
    (h.pool_coast.stretch (.const G.air_price))).relax (by simp)

theorem drift_err [GenericTheory] :
    Coast T.band (T.M.r - T.cost) (T.M.L - T.cost) (G.drift P - G.fair P) := by
  have e : G.drift P - G.fair P =
      G.level • (P.flame T.ℓ - P.flame 0) - G.air • (T.pool P - T.rim) := by
    funext t ψ y
    simp only [drift, fair, Pi.sub_apply, Pi.smul_apply, smul_sub]
    exact sub_sub_sub_comm ..
  rw [e]
  refine ((h.flame_err.stretch (.const G.level_price)).mono ?_ ?_).sub
    ((h.pool_err.stretch (.const G.air_price)).mono (by simp) (by simp))
  all_goals rarith [T.budget]

theorem fair_cost [GenericTheory] :
    Coast T.band 0 0 (G.fair P) := by
  rw [← sub_sub_cancel (G.drift P) (G.fair P)]
  exact (G.drift_cost h).sub ((G.drift_err h).mono
    (by rarith [T.budget]) (by rarith [T.budget]))

variable [Through] [CoverTheory] [Echo.Rays.RowSeparation] [Kinematics] [MomentTheory]
  [TubeTheory] [RibbonTheory] [KIPTheory]

theorem drift_emit :
    T.Emit 0 P (G.localOp (T.X 0 P.w)) (fun j => T.pluck P j (G.drift P)) :=
  h.emit G.here (fun _ => G.drift P)
    (((h.ready G.here).flame_rule.smul G.level).sub ((h.pool_rule G.here).smul G.air))

theorem wave_tube : T.tube 0 P (G.wave P.w) := by
  rw [←sub_sub_cancel (G.localOp _) (G.wave P.w), ←G.blown_eq]
  exact (h.ready G.here).packets.sub_mem (G.drift_emit h).tube (h.tube G.here G.fits)
end Recital

/-! ## Applicability of the probe estimates -/

namespace Recital
variable {T : Tour} (G : Recital T)

def color (P : Rail) : Clr :=
  Classical.epsilon (fun i => P.w i ≠ 0)

def call (P : Rail) :=
  G.t.call (T.s 0).board (color P)

variable {P : Rail}

theorem silent_call (v : G.t.vocal = false) : G.call P = 0 := by
  unfold call
  generalize G.t = t at *
  cases t <;> first | rfl | cases v

theorem call_car (i : Clr) : G.call (T.car i) = G.t.call (T.s 0).board i := by
  have k : color (T.car i) = i := Tour.car_support
    (Classical.epsilon_spec (show ∃ k, Stem.car i k ≠ 0 from ⟨_, Tour.car_self_ne i⟩))
  rw [call, k]

variable (h : T.On P)
include h

omit [Tide] [Chime] in
theorem on_color : P.w (color P) ≠ 0 := Classical.epsilon_spec h.support

theorem gentle : (G.call P).Gentle := by
  cases v : G.t.vocal
  · rw [G.silent_call v]
    exact ⟨.const 0, fun _ _ _ _ => Price.zero, Price.zero, Price.zero⟩
  · exact G.play.gentle v _ (h.active (on_color h))

theorem setup [Through] [CoverTheory] [Echo.Rays.RowSeparation]
    (v : G.t.vocal = true) :
    Focal.SetUp (T.row 0 P) (4 * T.M.a) P.p T.M.r P.e T.ℓ
      (P.L 0) (P.d 0).g (G.call P) G.χ (P.d 0).U where
  pos := by rarith [T.good.ledger]
  tiny := by price [T.M.a_cost]
  p_ok := by rw [abs_le]; constructor <;> rarith [T.good.ledger, h.width, T.M.m_cost T.p]
  r_ok := by rw [abs_le]; constructor <;> rarith [T.good.ledger]
  e_ok := by rw [abs_le]; constructor <;> rarith [T.good.ledger, h.width, T.M.m_cost T.p]
  tuned := (h.ready G.here).tune
  web := (h.ready G.here).amp
  gentle := G.gentle h
  rings := by
    have k := on_color h
    rw [h.line zero_mem_delta k]
    have g := G.play.rings v _ (h.active k)
    rw [(T.sound zero_mem_delta).beta (h.active k)] at g
    exact g
  broad :=
    let b := G.play.broad v
    ⟨b.cut, b.price, b.reg.weaken (h.width.1.trans h.width.2.1)⟩
end Recital

end

section

open ZoomCalc Pack Pr

variable [Request] [Design] [Block] [Loom]

namespace Tour
variable {T : Tour} {P : Rail} {t : K}

omit [Request] [Design] [Block] [Loom] in
private theorem additive_sub {A B : Type} [AddGroup A] [AddGroup B] {f : A → B}
    (h : ∀ x y, f (x + y) = f x + f y) (x y) : f (x - y) = f x - f y :=
  eq_sub_of_add_eq ((h _ _).symm.trans (congrArg f (sub_add_cancel ..)))

theorem Emit.sub [Through] [CoverTheory] [Echo.Rays.RowSeparation] [Kinematics]
    (h : T.On P) (ht : t ∈ T.S.samples)
    {b b' u u'} (e : T.Emit t P b u) (e' : T.Emit t P b' u') :
    T.Emit t P (b - b') (u - u') where
  tube := (h.ready ht).packets.sub_mem e.tube e'.tube
  raw j := by rw [additive_sub (Duo.raw_add _ _ _), e.raw, e'.raw]; rfl
  chirp j := by
    change _ • pulse _ _ (soundPart (u j) t - soundPart (u' j) t) = _
    rw [additive_sub (pulse_add _ _), smul_sub, e.chirp, e'.chirp, ←map_sub]
    rfl

/-- Target loss for probe estimates. -/
abbrev leash (T : Tour) := T.M.H / 10 ^ 6

theorem leash_budget (T : Tour) :
    100 * T.fee ≤ T.leash ∧ 10 ^ 50 * (4 * T.M.a) ≤ T.leash ∧
    0 < T.leash ∧ 10 ^ 6 * T.leash ≤ T.M.H := by
  unfold leash
  price [T.M.losses T.p, T.M.a_cost]

end Tour

/-! ## Exact and leading currents -/

variable [Chime] [Tide]

namespace Recital
open Tour

variable {T : Tour} (G : Recital T) (P : Rail)

/-- Positive principal tide symbol (we'll subtract it). -/
def motif : Chord Rune :=
  fun _ ψ => Rune.peck (G.call P) (P.L 0).β ψ

/-- Principal total symbol. -/
def theme := G.fair P - G.motif P

variable (j : Fin 2)

def raw := (P.d 0).raw T.ℓ j (G.wave P.w)
def beat := pulse T.ℓ (P.U j 0) (G.raw P j)
def chink (ψ) := (P.play j (G.motif P) 0 ψ).2
def phase := rebase (fun ψ => G.chink P j ψ / (P.L 0).β)

/-- Difference current for the tides. -/
def diff : Chord Slip :=
  fun _ ψ =>
    (G.raw P j ψ - (P.play j (G.motif P) 0 ψ).1,
      (P.L 0).β * (G.beat P j ψ - G.phase P j ψ))

def sounding := P.play j (G.motif P) + G.diff P j

/-- Entire probe current. Exactness understood at zero. -/
def song := T.pluck P j (G.drift P) - G.sounding P j

theorem sound : soundPart (G.sounding P j) 0 = G.raw P j :=
  funext fun _ => add_sub_cancel ..

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [KIPTheory]
  [Through] [CoverTheory] [Echo.Rays.RowSeparation] [Kinematics] [TubeTheory]
  [MomentTheory] [RibbonTheory] {P} (h : T.On P)
include h

theorem cloth_raw : P.Cloth T.M.r (G.raw P j) :=
  (h.ready G.here).raw (G.wave_tube h) j

theorem sound_emit :
    T.Emit 0 P (G.wave P.w) (G.sounding P) where
  tube := G.wave_tube h
  raw j := (G.sound P j).symm
  chirp j := by
    rw [G.sound]
    let β := (P.L 0).β
    have a := h.ready G.here
    have b : rebase (G.beat P j) = G.beat P j :=
      rebase_of_mean (pulse_mean ((a.amp j).kip2 (G.cloth_raw j h)).im _)
    have p : rebase (G.phase P j) = G.phase P j := rebase_of_mean (rebase_mean _)
    have k : rebase (G.chink P j) = β • G.phase P j := by
      rw [phase, ←map_smul]
      apply congrArg rebase
      funext ψ
      exact (mul_div_cancel₀ _ h.β₀.ne_zero).symm
    change β • G.beat P j = rebase (G.chink P j + β • (G.beat P j - G.phase P j))
    rw [map_add, k, map_smul, map_sub, b, p, smul_sub, add_sub_cancel]

theorem song_emit : T.Emit 0 P (G.blown P.w) (G.song P) := by
  rw [G.blown_eq]
  exact (G.drift_emit h).sub h G.here (G.sound_emit h)

end Recital

/-! ## Sharp tide symbol estimates -/

namespace Recital
open Tour Pr.Focal

variable {T : Tour} (G : Recital T) {P : Rail}

private theorem silent_raw (v : G.t.vocal = false) (j) : G.raw P j = 0 := by
  have z : G.wave P.w = 0 := by simp [wave, v]
  rw [raw, z]
  simpa using additive_sub ((P.d 0).raw_add T.ℓ j) 0 0

private theorem silent_play (v : G.t.vocal = false) (j) : P.play j (G.motif P) = 0 := by
  funext t ψ
  rw [Rail.play, motif, G.silent_call v, Rune.peck_zero]
  exact map_zero _

variable (h : T.On P)
include h

theorem motif_cost :
    Coast T.band (-T.band) (-T.band) (G.motif P) :=
  .peck (G.gentle h) h.β₀ T.band_cost.1

theorem theme_cost [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] :
    Coast T.band (-T.band) (-T.band) (G.theme P) :=
  ((G.fair_cost h).relax (by rarith [T.budget])).sub (G.motif_cost h)

/-- Shear and frequency conventions agree. -/
private theorem act_eq :
    act (P.L 0) (P.d 0).g (G.call P) (P.d 0).U =
      fun j => soundPart (P.play j (G.motif P)) 0 := by
  funext j ψ
  change (G.call P).key _ ((P.L 0).β * P.f j 0 ψ / _) _ _ =
    Rune.act _ _ (Rune.peck _ _ _)
  rw [mul_div_cancel_left₀ _ h.β₀.ne_zero, Rune.key]
  rfl

omit h in
private theorem silent_diff (v : G.t.vocal = false) (j) :
    G.diff P j = 0 := by
  have k : G.phase P j = 0 := by
    simp [phase, chink, G.silent_play v]
    exact map_zero _
  have b : G.beat P j = 0 := by
    rw [beat, G.silent_raw v]
    simpa using additive_sub (pulse_add T.ℓ (P.U j 0)) 0 0
  funext t ψ
  simp [diff, G.silent_play v, G.silent_raw v, k, b]

variable [Through] [CoverTheory]

private theorem row_eq (v : G.t.vocal = true) :
    Focal.row (P.L 0) T.ℓ (P.d 0).g G.χ (P.d 0).U = G.raw P := by
  funext j
  rw [raw, wave, ite_eq_left v, h.wave zero_mem_delta]
  rfl

variable [Echo.Rays.RowSeparation] [Symbols]

theorem raw_price :
    Price (T.weight P.w - T.leash) (G.raw P) := by
  cases v : G.t.vocal
  · intro j; rw [G.silent_raw v]; exact .zero
  · rw [←G.row_eq h v]
    exact (Symbols.harmonic (G.setup h v) (h.price_U zero_mem_delta)).mono
      (by rarith [T.leash_budget])

private theorem membrane (v : G.t.vocal = true) {q} (k : clear q (P.d 0).U) :
    clear (q + T.M.r - 10 ^ 50 * (4 * T.M.a)) (fun j => soundPart (G.diff P j) 0) ∧
    clearBeat (q + q + T.M.r - 10 ^ 50 * (4 * T.M.a)) (G.beat P - G.phase P) := by
  have a := Symbols.membrane (G.setup h v) k
  rw [G.row_eq h v, G.act_eq h] at a
  exact a

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [KIPTheory] [Kinematics]
  [TubeTheory] [MomentTheory] [RibbonTheory]

/-- The membrane estimate prints usable tail data. To exploit the single
longitude derivative, also prove ribbon/web regularity. -/
theorem sail (k : clear (-T.cost) (P.d 0).U) (j) :
    Sail T.band (T.M.r - 2 * T.leash) (T.M.r - 2 * T.leash)
      (fun a ψ => Ticket.tail (G.diff P j a ψ)) := by
  cases v : G.t.vocal
  · rw [G.silent_diff v]
    exact Sail.tail (fun _ _ _ => .zero) .zero .zero
  obtain ⟨amp, b⟩ := G.membrane h v k

  have u := h.cloth zero_mem_delta j
  have y := G.cloth_raw j h
  have p : 0 ≤ P.p := by rarith [T.budget, h.width]
  have q : 0 ≤ P.p - T.M.r := by rarith [h.width]
  have r : P.p < 100 := by rarith [T.good.ledger, h.width, T.M.m_cost T.p]
  have w : P.Cloth T.M.r (soundPart (G.diff P j) 0) :=
    y.sub (u.peck p q (G.gentle h) (h.ribbon_f zero_mem_delta j) _)
  have a : Ribbon P.p ((G.beat P - G.phase P) j) := by
    have c : Ribbon P.p (G.chink P j) := (u.kip2 (u.drive p q (G.gentle h))).re
    have d := pulse_ribbon (u.kip2 y).im T.ℓ
    refine d.sub ?_
    unfold phase
    simp only [div_eq_mul_inv]
    exact (c.mul (.const _)).rebase

  refine Sail.tail (u := fun _ => soundPart (G.diff P j) 0)
    (z := fun _ ψ => (P.L 0).β * (G.beat P - G.phase P) j ψ)
    (fun _ _ => h.band w) ?_ ?_
  · exact Trot.relax
      ⟨.const (amp.1 j), fun _ => w.stroll_difZ r (fun z ψ => amp.2 j ψ z)⟩
      (by rarith [T.budget, T.leash_budget])
  · exact ((Trot.const h.β₀.price).mul
      ⟨.const (b.1 j), fun _ => a.stroll_difZ r (b.2 j)⟩).relax
      (by rarith [T.budget, T.leash_budget])

variable [PayloadTheory] [GenericTheory]

/- Harmonic estimate at a word on the tour. -/

omit h in
private theorem harmonic {w} (hw : Harm w) (hc : w ∈ T.cast) (j) :
    Price (T.weight w - T.leash) (G.source.harm w j) := by
  let R := T.harm w
  have a : T.On R := .harm hw hc
  rw [G.source_fields.2.2.2]
  intro ψ
  rw [← (G.song_emit a).harm zero_mem_delta G.blown hw hc]
  have e : soundPart (G.song R j) 0 ψ =
      soundPart (T.pluck R j (G.drift R)) 0 ψ - G.raw R j ψ :=
    congrArg (_ - ·) (congrFun (G.sound R j) ψ)
  have b : Silk T.band (T.weight w - T.leash)
      (fun t => soundPart (T.pluck R j (G.drift R)) t ψ - G.raw R j ψ) :=
    (((a.veil_pluck j (G.drift_cost a)).silk ψ).mono
      (by change T.weight w - T.leash ≤ 0 + T.weight w - _; rarith [T.budget, T.leash_budget])).sub
      ⟨.const (G.raw_price a j ψ), fun _ => a.band (G.cloth_raw j a) ψ⟩
  rw [e]
  exact (a.unwrap_bound j ψ b).price 0 zero_mem_delta

omit h in
theorem harmonics :
    Price (2 * T.M.r - 2 * T.M.H) G.source.harm := by
  intro w
  by_cases z : G.source.harm w = 0
  · rw [z]; exact .zero
  obtain ⟨hw, _, hc⟩ := G.source_fit.shot z
  exact fun j => (G.harmonic hw hc j).mono (by
    rw [T.weight_harm hw]; rarith [T.leash_budget])
end Recital

/-! ## Carrier errors -/

namespace Recital
open Tour
variable {T : Tour} (G : Recital T) (i : Clr) (j : Fin 2)
local notation "R" => T.car i

def noise := T.listen i j (G.song R j)

/-- Principal reading on the actual front. -/
def middle := T.heard i j (symbol (G.theme R))

/-- On the plinth (the base state). -/
def note := T.quiet i j (symbol (G.theme R))

def fuzz : Chord Ticket :=
  fun a ψ => Ticket.tail (G.diff R j a ψ)

set_option synthInstance.maxSize 4096 in -- nested modules on chords
theorem debt :
    G.noise i j - G.middle i j =
      T.debt i j (G.drift R) (G.fair R) - T.heard i j (G.fuzz i j) := by
  have a : (R).out j (G.fuzz i j) = G.diff R j :=
    funext₂ fun _ _ => Ticket.out_tail ..
  have b : (R).out j (symbol (G.theme R)) =
      (R).play j (G.fair R) - (R).play j (G.motif R) :=
    funext₂ fun _ _ => (Ticket.out_rune ..).trans (map_sub ..)
  rw [noise, middle, ←listen_out, b, ←listen_out, a, Tour.debt, ←map_sub, ←map_sub,
    song, sounding]
  congr 1
  abel

theorem theme_origin (ψ) : G.theme R 0 ψ = (T.s 0).bell G.t i ψ := by
  simp only [theme, motif, G.call_car, Pi.sub_apply, G.fair_eq]
  rfl

variable [ArcTheory] [IntegrationTheory] [PayloadTheory] [MoldTheory]
  {i} (hi : T.Active i)
include hi

theorem note_reading [QuadTheory] [BowlTheory] [GenericTheory] :
    Reading (G.note i j 0) G.lead i j := by
  let v ψ := T.plinth i j 0 ψ
  have e : G.note i j 0 = fun ψ => (v ψ).score (Ticket.rune ((T.s 0).bell G.t i ψ)) :=
    funext fun ψ => congrArg (fun r => (v ψ).score (Ticket.rune r)) (G.theme_origin i ψ)
  rw [e]
  exact (T.s 0).strike_reading G.t hi (fun u => G.play.gentle u i hi) j
    (fun ψ => (v ψ).tint) (T.plinth_good zero_mem_delta hi j)

variable [ElemTheory] [RibbonTheory]

theorem middle_cost [GenericTheory] :
    Trot (-T.leash) (-T.leash) (G.middle i j) :=
  (T.trot_symbol j hi (G.theme_cost (.car hi)) le_rfl).relax
    (by rarith [T.budget, T.leash_budget])

variable [KIPTheory] [Through] [CoverTheory] [Echo.Rays.RowSeparation] [Kinematics]
  [TubeTheory] [MomentTheory]

theorem noise_reading [QuadTheory] [BowlTheory] :
    Reading (G.noise i j 0) G.source i j :=
  G.source_reads ((G.song_emit (.car hi)).reading zero_mem_delta hi G.blown j)

variable [Symbols]

theorem heard_fuzz :
    Trot (T.M.r - 3 * T.leash) (T.M.r - 3 * T.leash) (T.heard i j (G.fuzz i j)) := by
  have h : T.On R := .car hi
  have k : Focal.clear (-T.cost) ((R).d 0).U :=
    ⟨fun l => (h.price_U zero_mem_delta l).mono
      (by change _ ≤ T.weight (Stem.car i); rw [T.weight_car hi]; rarith [T.budget]),
      fun l ψ y => (((h.cloth zero_mem_delta l).speed_of_stroll
        (T.stroll_car hi zero_mem_delta l) y).price ψ).mono (by rarith [T.budget])⟩
  exact (T.heard_trot hi (G.sail h k j) le_rfl j).mono
    (by rarith [T.budget, T.leash_budget]) (by rarith [T.budget, T.leash_budget])

variable [GenericTheory]

theorem noise_err :
    Trot (T.M.r - T.M.H) (T.M.L - T.M.H) (G.noise i j - G.middle i j) := by
  have h : T.On R := .car hi
  rw [G.debt]
  refine ((T.debt_size j hi ((G.drift_cost h).relax ?_) (G.drift_err h)).mono ?_ ?_).sub
    ((G.heard_fuzz j hi).mono ?_ ?_)
  all_goals rarith [T.budget, T.leash_budget]

theorem noise_cost : Trot (-T.leash) (-T.leash) (G.noise i j) := by
  rw [←sub_add_cancel (G.noise i j) (G.middle i j)]
  exact ((G.noise_err j hi).mono (by rarith [T.budget, T.leash_budget])
    (by rarith [T.budget, T.leash_budget])).add (G.middle_cost j hi)

theorem compare :
    Trot T.M.H T.M.H (G.noise i j - G.note i j) := by
  rw [←sub_add_sub_cancel (G.noise i j) (G.middle i j)]
  refine ((G.noise_err j hi).mono ?_ ?_).add
    ((T.heard_shift hi (.rune (G.theme_cost (.car hi))) le_rfl j ?_ ?_).mono ?_ le_rfl)
  all_goals rarith [T.budget]

theorem spin : Price (T.M.r - 3 * T.M.H) (G.noise i 1 0 - G.noise i 0 0) := by
  have a : BoundArc (T.M.r - 3 * T.M.H) (G.middle i 1 - G.middle i 0) :=
    (T.heard_spin hi (G.theme_cost (.car hi)).dart).mono (by rarith [T.budget])
  have b j := (G.noise_err j hi).toBoundArc.mono (show T.M.r - 3 * T.M.H ≤ _ by rarith [T.budget])
  have e := (((b 1).sub (b 0)).add a).price _ zero_mem_delta
  simp only [Pi.sub_apply] at e
  rw [sub_sub_sub_comm, sub_add_cancel] at e
  exact e
end Recital

/-! ## From readings to row bounds -/

namespace Tour

section
omit [Chime] [Tide]

variable [IntegrationTheory] [GenericTheory] {p : ℝ}

omit [Loom] in
private theorem center_price {a b} (e : rebase a = b) (h : Price p a) (g : Lifts b) :
    Price p b := by
  subst b
  have k : Lifts a :=
    (g.add (.const (integralZ circleZ a))).congr (fun _ _ => sub_add_cancel ..)
  exact fun ψ => (h ψ).sub (price_circleZ (k.mono (Set.subset_univ _)) (fun ψ _ => h ψ))

private theorem Reading.spin {v : Venue} {y} (k : v.Fit y) {i f g}
    (h : Reading f y i 1) (l : Reading g y i 0) (d : Price p (f - g)) :
    Price p (helDiff y.m i, helDiff y.f i, helDiff y.u i) := by
  have u := k.f i
  refine ⟨fun ψ => ?_, ?_, fun ψ => ?_⟩
  · simp only [helDiff, Pi.sub_apply, ←h.mass, ←l.mass]
    exact (d ψ).1
  · refine center_price (a := (fun ψ => (f ψ).2.1) - fun ψ => (g ψ).2.1)
      ?_ (fun ψ => (d ψ).2.1) (((u.ribbon 1).sub (u.ribbon 0)).lifts)
    rw [map_sub, h.freq, l.freq]; rfl
  · simp only [helDiff, Pi.sub_apply, ←h.state, ←l.state]
    exact (d ψ).2.2

variable [ArcTheory]

private theorem clearer {v : Venue} {M : Meter} {y} (k : v.Fit y) (hk : 0 ≤ M.k)
    (hr : ∀ i, v.board.Active i → ∀ j, ∃ f, Reading f y i j ∧ Price p f ∧ Stroll p f)
    (hn : Price (p + M.k) y.nu) (hg : y.geo = 0) (hb : y.b = 0) (hh : Price p y.harm) :
    M.Clear p y := by
  have a i j : ∃ f, Reading f y i j ∧ Price p f ∧ Stroll p f := by
    by_cases hi : v.board.Active i
    · exact hr i hi j
    · obtain ⟨r, s, t, _⟩ := k.off hi
      refine ⟨0, ⟨fun _ => ?_, ?_, fun _ => ?_⟩, Price.zero, Stroll.const _⟩
      · rw [r]; rfl
      · rw [s]; exact map_zero _
      · rw [t]; rfl
  choose u b pu su using a
  have pm : Price p y.m := fun i j ψ => by rw [←(b i j).mass]; exact (pu i j ψ).1
  have pf : Price p y.f := fun i j =>
    center_price (b i j).freq (fun ψ => (pu i j ψ).2.1) ((k.f i).ribbon j).lifts
  have py : Price p y.u := fun i j ψ => by rw [←(b i j).state]; exact (pu i j ψ).2.2
  refine ⟨⟨Vars.price_iff.mpr ⟨pm, pf, py, hn.mono (by rarith [hk]),
    hb.symm ▸ Price.zero, hg.symm ▸ Price.zero, hh⟩, hn⟩,
    fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · refine ((k.m i).ribbon j).speed_of_stroll (fun _ _ _ l d => ?_)
    rw [← (b i j).mass, ← (b i j).mass]
    exact (su i j l d).1
  · refine ((k.f i).ribbon j).speed_of_stroll (fun _ _ _ l d => ?_)
    rw [← (b i j).freq, rebase_apply, rebase_apply, sub_sub_sub_cancel_right]
    exact (su i j l d).2.1
  · refine ((k.u i).web j).speed_of_stroll (fun _ _ _ l d => ?_)
    rw [← (b i j).state, ← (b i j).state]
    exact (su i j l d).2.2
end
end Tour

namespace Recital
open Tour
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [Through] [CoverTheory] [Echo.Rays.RowSeparation] [Kinematics] [MomentTheory]
  [TubeTheory] [RibbonTheory] [MoldTheory] [PayloadTheory] [QuadTheory]
  [BowlTheory] [Symbols] {T : Tour} (G : Recital T)

/-- Source clear, with strong control of one derivative. -/
theorem clear : T.M.Clear (-T.leash) G.source := by
  obtain ⟨n, g, b, _⟩ := G.source_fields
  refine clearer G.source_fit T.good.budget.1
    (fun i hi j => ?_) ?_ g b
    (G.harmonics.mono (by rarith [T.budget, T.leash_budget]))
  · have h := G.noise_cost j hi
    exact ⟨_, G.noise_reading j hi, h.price _ zero_mem_delta, h.stroll zero_mem_delta⟩
  · rw [n]; exact G.ears.mono (by rarith [T.leash_budget])

/-- Strong comparison with the principal source. -/
theorem near (k : (T.v 0).Fit G.lead) : T.M.Clear T.M.H (G.source - G.lead) := by
  obtain ⟨n, g, b, _⟩ := G.source_fields
  obtain ⟨r, q, z, w⟩ := G.lead_fields
  refine clearer (G.source_fit.sub k) T.good.budget.1
    (fun i hi j => ?_) ?_ (by simp [g, q]) (by simp [b, z]) ?_
  · have h := G.compare j hi
    exact ⟨_, (G.noise_reading j hi).sub (G.note_reading j hi),
      h.price _ zero_mem_delta, h.stroll zero_mem_delta⟩
  · simp [n, r]
  · rw [Vars.sub_harm, w, sub_zero]
    exact G.harmonics.mono (by rarith [T.budget])

/-- The exact source also fits the box (harmonic and spin estimates). -/
theorem box : T.M.Box (-T.M.D - T.leash) G.source := by
  have s i : Price (T.M.r - 3 * T.M.H)
      (helDiff G.source.m i, helDiff G.source.f i, helDiff G.source.u i) := by
    by_cases hi : T.Active i
    · exact (G.noise_reading 1 hi).spin G.source_fit (G.noise_reading 0 hi) (G.spin hi)
    · obtain ⟨a, b, c, _⟩ := G.source_fit.off hi
      simp [helDiff, a, b, c]
      exact ⟨.zero, .zero, .zero⟩
  exact {
    load := G.clear.toLoad.mono (by rarith [])
    clear := G.clear.mono (by rarith [T.budget])
    harm := G.harmonics.mono (by rarith [T.budget, T.leash_budget])
    spin_m := fun i => (s i).1.mono (by rarith [T.budget, T.leash_budget])
    spin_f := fun i => (s i).2.1.mono (by rarith [T.budget, T.leash_budget])
    spin_u := fun i => (s i).2.2.mono (by rarith [T.budget, T.leash_budget]) }

end Recital

/-- Passing through the inverse Jacobian. This completes the
comparison of pulse responses in profile coordinates. -/
theorem gong [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
    [Through] [CoverTheory] [Echo.Rays.RowSeparation] [Kinematics] [MomentTheory]
    [TubeTheory] [RibbonTheory] [MoldTheory] [PayloadTheory] [QuadTheory]
    [BowlTheory] [Symbols] [LinChangeTheory] [Wheels] :
    PulseClearTheory where
  pulse {s M t χ} h g e f := by
    have c := h.cabin_any h.good.r (Bool.false_le _) (Bool.false_le _)
    have b := c.base
    let T := Seat.fixedTour h.toSturdy h.good.r
      (.const (s.solve M)) (.const 0) (fun _ _ => b.pool.1)
      (fun _ _ => b.ball.mono (by unfold Meter.pad; rarith [M.H_pos]))
      (fun _ _ => b.splash) zero_lt_one (fun _ _ => b.static)
    have k := s.play_board g
    let G : Recital T := ⟨t, χ, T.S.zero_mem, k, e, f⟩
    have u := h.toSturdy.strike_fit k.fits k.gentle
    have a : M.Box (-M.D - M.H / 20000) G.source :=
      (show M.Box (-M.D - M.H / 10 ^ 6) G.source from G.box).mono (by rarith [M.H_pos])
    have d : M.Clear M.H (G.source - s.strike t) := G.near u
    have hy : M.Clear (-(M.H / 10 ^ 6)) G.source := G.clear
    have bz : M.Clear (-M.H / 20000) (s.strike t) := by
      rw [←sub_sub_cancel G.source (s.strike t)]
      exact (hy.mono (by rarith [M.H_pos])).sub (d.mono (by rarith [M.H_pos]))
    obtain ⟨r, o, l, z⟩ := c.brilliance ⟨G.source_fit, by simp⟩ a
      ⟨u, by simp⟩ bz (d.mono (by rarith [M.H_pos]))
    exact ⟨r, u, o, l, z.mono (by rarith [M.H_pos])⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.gong

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
