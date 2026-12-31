module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolHarp

/-!
# Tour estimates on the equation error

## Reading the currents

Reflecting proof (hcell). Connect our estimates on current slips to
the equation rows — exact versus leading.

* `Emit`: identify a packet's two amplitude and chirp readings on a
  given rail. At exact parameters it goes with `Reading`, which
  identifies row data on the carrier. We supply exact emissions
  (`Tour.concerto`).
* We identify the corresponding leading readings, calibrating
  the symbols against the specific principal row formulas of
  `Seat.j`.
* `Concert` brings together emissions at all samples and the
  AF estimates. We verify estimates in carrier and harmonic rows of
  the equation error, reducing the `Tour.Report` to the scalar controls
  (`TunedRows`).
* For the controls we test packets against the original wave at
  each label — the *charge* — reducing again to estimates on the
  currents. Here we handle the individual labels; this suffices for
  the pin constraints (`marks_geo`).

## Closing the estimate on tours

Reflecting proof (hcell).

We conclude the control estimates (energy constraints and virial).
* Lattice sum step: `Display.compare`, applied to energy and to
  `haul` (charge per label for field + interaction). This latter
  sum gives the nontrivial part of the virial formula.
* `Audit`: essentially, marks on total energies and haul sum and on
  their errors. Combine to get the controls.
* `report_complete`: the full error estimate along tours.
* Finally check shape and regularity of the tilt term, completing
  `TripTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

section

open ZoomCalc Pack

section
variable [Zoom]

theorem pulse_add (ℓ) (A Z Y : Pattern KC) :
    pulse ℓ A (Z + Y) = pulse ℓ A Z + pulse ℓ A Y := by
  funext ψ
  simp only [Pi.add_apply, pulse, kip2_add_right, KC.add_im]
  rw [show (fun t => (kip2 (A t) (Z t)).im + (kip2 (A t) (Y t)).im)
      = (fun t => (kip2 (A t) (Z t)).im) + (fun t => (kip2 (A t) (Y t)).im) from rfl,
    saw_add, Pi.add_apply, mul_add]

theorem rebase_of_mean {f : K → K} (h : integralZ circleZ f = 0) : rebase f = f := by
  funext; rw [rebase_apply, h, sub_zero]
end

variable [Request] [Design] [Block] [Loom]

namespace Tour

variable (T : Tour) (t : K) (P : Rail)

/-- Exact reading of a packet. -/
structure Emit (b : Rad) (u : Fin 2 → Chord Slip) : Prop where
  tube : T.tube t P b
  raw (j) : (P.d t).raw T.ℓ j b = soundPart (u j) t
  chirp (j) : (P.L t).β • pulse T.ℓ (P.U j t) (soundPart (u j) t) =
    rebase fun ψ => (u j t ψ).2

/-- Intensity to integrate when charging against the original wave. -/
def intensity (P : Rail) (j : Fin 2) (u : Chord Slip) : Chord K :=
  fun t ψ => (kip2 (P.U j t ψ) (soundPart u t ψ)).re

section
variable [Through] [CoverTheory] [Echo.Rays.RowSeparation] [Kinematics]
  {T t P} (h : T.On P) (ht : t ∈ T.S.samples)
include h ht

theorem Emit.add {b b' u u'} (e : T.Emit t P b u) (e' : T.Emit t P b' u') :
    T.Emit t P (b + b') (u + u') where
  tube := (h.ready ht).packets.add_mem e.tube e'.tube
  raw j := by rw [Duo.raw_add, e.raw, e'.raw]; rfl
  chirp j := by
    change _ • pulse _ _ (soundPart (u j) t + soundPart (u' j) t) = _
    rw [pulse_add, smul_add, e.chirp, e'.chirp, ←map_add]
    rfl

namespace Emit
variable {b u} (e : T.Emit t P b u)
include e

theorem cloth (j) : P.Cloth T.M.r (soundPart (u j) t) := e.raw j ▸ (h.ready ht).raw e.tube j

theorem charge :
    (kip2 (T.X t P.w) b).re = ∑ j, integralZ circleZ (intensity P j (u j) t) := by
  have k := h.ready ht
  rw [h.wave (T.S.samples_subset ht), Duo.wave, k.nip e.tube k.amp, KC.re_sum]
  simp only [Zone.circleIP, re_integralZ, e.raw]
  rfl

theorem ribbon [RibbonTheory] (j) : Ribbon P.p (intensity P j (u j) t) :=
  (((h.ready ht).amp j).kip2 (e.cloth h ht j)).re

end Emit

variable [ArcTheory] [RibbonTheory] [ElemTheory] [IntegrationTheory] [KIPTheory]

theorem On.emit (c : Fin 2 → Chord Rune) {L}
    (a : (h.ready ht).Rule L (fun j => c j t)) :
    T.Emit t P (L (T.X t P.w)) (fun j => T.pluck P j (c j)) := by
  rw [h.wave (T.S.samples_subset ht)]
  have w j : (P.d t).raw T.ℓ j (L ((P.d t).wave T.ℓ)) = soundPart (T.pluck P j (c j)) t :=
    funext (a.wave j)
  refine ⟨a.tube (h.ready ht).wave, w, fun j => ?_⟩
  rw [←w]
  refine (a.pulse_wave j (by rarith [h.width, T.budget])).trans
    (congrArg rebase (funext fun ψ => ?_))
  exact (add_zero _).symm
end

/-! ## Carrier and harmonic row readings -/

/-- Folding the chord of readings back into the three rows, including
subtracting the mean for the frequency row. -/
structure Reading (f : K → Pip) (y : Vars) (i : Clr) (j : Fin 2) : Prop where
  mass (ψ) : (f ψ).1 = y.m i j ψ
  freq : rebase (fun ψ => (f ψ).2.1) = y.f i j
  state (ψ) : (f ψ).2.2 = y.u i j ψ

theorem Reading.sub {i j f g y z} (h : Reading f y i j) (k : Reading g z i j) :
    Reading (f - g) (y - z) i j where
  mass ψ := congrArg₂ (· - ·) (h.mass ψ) (k.mass ψ)
  state ψ := congrArg₂ (· - ·) (h.state ψ) (k.state ψ)
  freq := by rw [Vars.sub_f, Pi.sub_apply, Pi.sub_apply, ←h.freq, ←k.freq, ←map_sub]; rfl

def rows (Y : Sheaf) := (T.s t).rows (T.x t) Y

namespace Emit
variable {T t} {u : Fin 2 → Chord Slip} (ht : t ∈ delta)
include ht

section
variable (Y : Sheaf)

theorem harm {w} (e : T.Emit t (T.harm w) (Y w) u) (hw : Harm w) (hc : w ∈ T.cast) (j ψ) :
    T.unwrap (T.harm w) j t ψ (soundPart (u j) t ψ) = (T.rows t Y).harm w j ψ := by
  have k := (T.pure_iff ht).mpr hc.2
  simp only [rows, Seat.rows, ite_eq_left (And.intro hw k), Seat.rawStateH]
  rw [←e.raw, Seat.rawAmpH, T.ell_eq ht]
  rfl
end

variable [PayloadTheory] [MoldTheory] [QuadTheory] [BowlTheory] {i} (hi : T.Active i)
include hi

theorem reading (Y : Sheaf) (e : T.Emit t (T.car i) (Y (Stem.car i)) u) (j) :
    Reading (T.listen i j (u j) t) (T.rows t Y) i j := by
  let s := T.s t
  let x := T.x t
  let a := s.rawAmp x Y i j
  let v ψ := (T.front i j t ψ)
  have ea : a = soundPart (u j) t := by rw [←e.raw, ←T.ell_eq ht]; rfl
  have d ψ : (v ψ).read (u j t ψ) = s.rawState x Y i j ψ :=
    congrArg (v ψ).decode (congrFun ea.symm ψ)
  refine ⟨fun ψ => congrArg (v ψ).mass (d ψ), ?_, fun ψ => congrArg (v ψ).side (d ψ)⟩
  let b ψ := (u j t ψ).2
  let z ψ := 2 * (kip2 (freqTest (v ψ).f (v ψ).A) (a ψ)).re
  change rebase (fun ψ => b ψ + 2 * (kip2 (v ψ).pick (soundPart (u j) t ψ)).re) =
    s.β i • pulse s.ell (s.amp x i j) a + rebase z
  have f ψ : (v ψ).pick = freqTest (v ψ).f (v ψ).A := (T.front_good ht hi j ψ).pick
  rw [←ea]
  simp only [f]
  change rebase (b + z) = _
  rw [map_add, ea, show s.ell = T.ℓ from T.ell_eq ht]
  exact congrArg (· + rebase z) (e.chirp j).symm

variable [Through] [CoverTheory] [Echo.Rays.RowSeparation] [Kinematics]

omit ht in
theorem paid {b} (e : T.Emit t (T.car i) b u) (ht : t ∈ T.S.samples) (j ψ) :
    intensity (T.car i) j (u j) t ψ = (T.x t).m i j ψ * (T.listen i j (u j) t ψ).1 :=
  (T.front_good (T.S.samples_subset ht) hi j ψ).stake
    (((e.cloth (.car hi) ht j).band ψ).softZ)
end Emit
end Tour

/-! ## Exact decomposition -/

namespace Tour
open Classical

variable (T : Tour) (t : K)

def stem := (T.s t).form true (T.lam t) (T.x t)
def lamp (w : Word) := mADens 1 (T.X t w)
def point (i k) := ((T.car i).L t).pin T.ℓ k (T.X t (Stem.car i))
def knobs : Aux := { (0 : Aux) with geo := (T.s t).knobs (T.x t) }

variable [Through]

def offer : Sheaf := fun w => T.fieldOp t (T.X t w) + T.af t w

def raw := (T.s t).raw (T.lam t) (T.x t)

def control := (T.s t).control T.lock (T.lam t) (T.x t)

def jCore := (T.s t).jCore T.lock (T.lam t) (T.x t)

theorem error_eq :
    T.error t = T.rows t (T.raw t) + T.control t - T.jCore t :=
  add_sub_add_right_eq_sub ..

section
variable [CoverTheory] {t} (ht : t ∈ delta)
include ht

theorem stem_wave (i) : (T.stem t).wave i = (T.s t).pack (T.x t) i := (T.view ht).waves_car i

variable {i} (hi : T.Active i)
include hi

theorem stem_mass_ne : waveMass ((T.stem t).wave i) ≠ 0 := by
  rw [T.stem_wave ht]
  exact ((T.view ht).mass_pack ((T.active_iff ht).mpr hi)).1.ne'

omit [Through] [CoverTheory] in
theorem point_eq (k) :
    T.point t i k = (T.s t).ell⁻¹ • (T.stem t).pinOp i ((T.stem t).wave i) k := by
  have a : (T.stem t).can.impact i = (T.s t).β i := (T.sound ht).beta ((T.active_iff ht).mpr hi)
  rw [Stem.pinOp, a, T.ell_eq ht]
  fin_cases k <;> rfl

omit hi in
theorem control_geo (h : (T.s t).Pin i) (k) :
    (T.control t).geo i k = (kip2 (T.X t (Stem.car i)) (T.point t i k)).re := by
  have a := (T.active_iff ht).mp h.1
  let s := T.stem t
  change _ / _ * s.pins i k = (kip2 (s.wave i) _).re
  rw [←T.stem_wave ht, T.point_eq ht a, kip2_real_right, KC.smul_re, Stem.pins,
    ite_eq_left (show s.Pin i from h)]
  dsimp only [s]
  field_simp [T.stem_mass_ne ht a, (T.sound ht).ell.ne_zero]

theorem knob_column (k) :
    (T.knobs t).geo i k • (T.stem t).geoCol i k (Stem.car i) =
      (T.x t).geo i k • T.point t i k := by
  rw [Stem.geoCol]
  split
  · rw [Pi.single_eq_same, T.point_eq ht hi]
    change (waveMass _ / (T.s t).ell * (T.x t).geo i k) • _ = _
    rw [← T.stem_wave ht, smul_smul, smul_smul]
    congr 1
    field_simp [T.stem_mass_ne ht hi, (T.sound ht).ell.ne_zero]
  · rename_i h
    rw [(T.view ht).shape.geo h]
    simp

end

omit [Through] in
theorem col_off (w i k) (h : Stem.car i ≠ w) : (T.stem t).geoCol i k w = 0 := by
  rw [Stem.geoCol]
  split
  · exact Pi.single_eq_of_ne h.symm _
  · rfl

variable [CoverTheory] {t} (ht : t ∈ delta)
include ht

theorem On.cols {P} (h : T.On P) :
    (T.stem t).cols (T.knobs t) P.w =
      ∑ k, T.pins P.w t k • (P.L t).pin T.ℓ k (T.X t P.w) := by
  have e : (T.knobs t).phase = 0 := rfl
  simp only [Stem.cols, e, Pi.zero_apply, zero_smul, add_zero, Finset.sum_apply, Pi.smul_apply]
  cases h with
  | @car i hi =>
    rw [Finset.sum_eq_single i]
    · rw [show (T.car i).w = Stem.car i from rfl, T.pins_car]
      exact Finset.sum_congr rfl fun k _ => T.knob_column ht hi k
    · intro j _ hj
      have n : Stem.car j ≠ (T.car i).w := car_inj.ne hj
      simp [T.col_off t _ _ _ n]
    · simp
  | @harm w hw _ =>
    rw [show (T.harm w).w = w from rfl, T.pins_harm hw]
    simp [T.col_off t _ _ _ (hw _)]

omit [Through] [CoverTheory] ht [Loom] in
theorem dens_sub (f g : KS2 → K) (a : Rad) :
    mADens (fun n => ((f n - g n : K) : KC)) a =
      mADens (fun n => (f n : KC)) a - mADens (fun n => (g n : KC)) a := by
  funext
  simp [mADens, sub_smul, smul_sub]

omit [Through] [CoverTheory] ht [Loom] in
theorem dens_const (b : K) (a : Rad) :
    mADens (fun _ => (b : KC)) a = b • mADens 1 a := by
  funext
  simp [mADens, smul_comm b, ←KC.smul_def]

omit [CoverTheory] in
theorem G_eq (w : Word) :
    (T.bud t).G w =
      T.fieldOp t (T.X t w) + T.af t w -
      (T.x t).b • mADens 1 (T.X t w) - rang ((T.bud t).w) (T.X t w) -
      ((w ⬝ᵥ (T.x t).nu) / T.ℓ ^ 2) • T.X t w := by
  have e : w ⬝ᵥ (T.bud t).nu = (w ⬝ᵥ (T.x t).nu) / T.ℓ ^ 2 := by
    simp [bud, Seat.bud, dotProduct_smul, T.ell_eq ht, div_eq_inv_mul]
  unfold Bud.G Bud.pot
  rw [e, dens_sub, dens_sub, dens_const, ←add_sub_assoc, ←add_sub_assoc,
    add_comm (afG _ _ _), add_sub_assoc]
  rfl

omit ht

open Matrix in
theorem On.raw_eq [MomentTheory] [TubeTheory] [Echo.Rays.RowSeparation]
    {P} (h : T.On P) (ht : t ∈ T.S.samples) :
    T.raw t P.w = T.localOp P t (T.X t P.w) + T.af t P.w := by
  have d := T.S.samples_subset ht
  have g := h.ready ht
  obtain ⟨p, b⟩ := g.nice (h.tube ht (T.fits ht))
  have rot : (T.bud t).w = (P.L t).frm.rotate *ᵥ (T.s t).w := by rw [h.frame d]; rfl
  change (T.bud t).G P.w + (T.stem t).cols (T.knobs t) P.w = _
  rw [T.G_eq d, h.cols T d, rot, (P.L t).rot_bend b.band.softZ _ g.ℓne g.βne]
  simp only [localOp, key, leanBy, detune, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply,
    add_smul, Finset.sum_add_distrib]
  abel
end Tour

/-! ## Interaction current -/

theorem Recipe.rebase_beep (r : Recipe) (h : r.a.β ≠ 0) :
    rebase r.beep = r.a.β • r.beat := by
  rw [beat, ←map_smul]
  apply congrArg rebase
  funext; simp [beep, mul_div_cancel₀ _ h]

namespace Tour
variable [Through] [CoverTheory] [Echo.Rays.RowSeparation] [Kinematics]
  [RibbonTheory] [SingleTheory] [ThroughTheory] [FitTheory]

theorem On.emit_echo {T : Tour} {P} (h : T.On P) {t} (ht : t ∈ T.S.samples) :
    T.Emit t P (T.af t P.w) (fun j => T.echo P j) where
  tube := h.tube ht (T.af_fits ht)
  raw _ := rfl
  chirp j := by
    let r := T.recipe P j t
    let b := pulse T.ℓ (P.U j t) (T.afRaw P j t)
    have g := h.ready ht
    have p : rebase b = b := rebase_of_mean
      (pulse_mean ((g.amp j).kip2 (h.cloth_afRaw ht j)).im _)
    have k : rebase r.beat = r.beat := rebase_of_mean (rebase_mean _)
    change r.a.β • b = rebase (r.beep + r.a.β • (b - r.beat))
    rw [map_add, map_smul, map_sub, p, k, r.rebase_beep g.βne, smul_sub, add_sub_cancel]
end Tour

/-! ## Summary -/

namespace Tour
variable [Through]

/-- What we need at every sample. -/
structure Concerto (T : Tour) (t : K) : Prop where
  light {P} : T.On P → T.Emit t P (T.lamp t P.w) (T.light P)
  needle {i} : T.Active i → ∀ k,
    T.Emit t (T.car i) (T.point t i k) (fun j => T.needle (T.car i) j k)
  basket {P} : T.On P → T.Emit t P (T.offer t P.w) (fun j => T.basket P j)
  chant {P} : T.On P → T.Emit t P (T.raw t P.w) (fun j => T.chant P j)

variable [CoverTheory] [Echo.Rays.RowSeparation] [Kinematics]
  [RibbonTheory] [SingleTheory] [ThroughTheory] [FitTheory]
  [ArcTheory] [ElemTheory] [IntegrationTheory] [KIPTheory]
  [TubeTheory] [MomentTheory]

theorem concerto (T : Tour) {t} (ht : t ∈ T.S.samples) : T.Concerto t where
  light {P} h := h.emit ht (fun _ => P.flame T.ℓ) (h.ready ht).flame_rule
  needle {i} hi k := by
    have h := On.car hi
    exact h.emit ht (fun j => (T.car i).post T.ℓ j k) ((h.ready ht).pin_rule k)
  basket {P} h := .add h ht (h.emit ht (fun _ => T.pool P) (h.pool_rule ht)) (h.emit_echo ht)
  chant {P} h := by
    rw [h.raw_eq T ht]
    exact .add h ht (h.emit ht (T.current P) (h.local_rule ht)) (h.emit_echo ht)
end Tour

/-! ## Leading readings -/

open scoped ComplexConjugate

namespace Menu

variable [LeadingTheory] (s : Menu) (lam : K) (x : Vars) (a : Bowl) (ψ : K)

theorem gift_tint (c : KC) (u) :
    s.gift lam x a ψ (c • u) = c • s.gift lam x a ψ u := by
  simp only [gift, (netRateLaw s.ell).smul_u, Finset.smul_sum, smul_comm c (carWeight _ _)]

theorem giftD_tint (c : KC) (u) :
    s.giftD lam x a ψ (c • u) = c • s.giftD lam x a ψ u := by
  simp only [giftD, dNetRateLaw.smul_u, Finset.smul_sum, smul_comm c (carWeight _ _)]
end Menu

namespace Recipe
variable (r : Recipe) (ψ : K)

def slip := (r.out ψ, r.beep ψ)

theorem std_out [LeadingTheory] [BowlTheory] (hb : r.a.β ≠ 0) (hf : 0 < r.a.f ψ)
    {u} {c : KC} (h : r.N ψ = c • u) :
    qStd r.a.β (r.a.f ψ) (r.out ψ) =
      r.a.f ψ • c • r.s.gift r.lam r.x r.a ψ u := by
  change qStd _ _ (qPhys _ _ (r.a.f ψ • r.val ψ)) = _
  rw [qStd_qPhys hb hf, val, h, Menu.gift_tint]

variable (v : Face)
def Engraved := r.a.β = v.β ∧ r.a.f ψ = v.f ∧ r.A ψ = v.A

variable [LeadingTheory] [BowlTheory] [QuadTheory]

theorem tally (e : r.Engraved ψ v) (g : v.Good) :
    v.Tally (r.slip ψ)
      (r.s.gift r.lam r.x r.a ψ v.u)
      (v.m / v.f * v.mass (r.s.giftD r.lam r.x r.a ψ v.u)) := by
  let z := K.sqrt v.m
  have n : r.N ψ = (z • v.tint) • v.u := by
    change qStd r.a.β (r.a.f ψ) (r.A ψ) = _
    rw [e.1, e.2.1, e.2.2, g.std_A, smul_assoc]
  constructor
  · refine g.decode_of (u := r.out ψ) ?_
    have h := r.std_out ψ (e.1.symm ▸ g.β) (e.2.1.symm ▸ g.f) n
    rw [e.1, e.2.1, smul_assoc, smul_smul, mul_comm] at h
    exact h
  · change r.beep ψ + 2 * (kip2 v.pick (r.out ψ)).re = _ * (kip2 _ _).re
    rw [beep, crossTerm, kick, e.2.1, e.2.2, g.pick, sub_add_cancel, tick, valD, e.2.1, n,
      Menu.giftD_tint]
    rw [smul_assoc, smul_assoc, kip2_real_left, kip2_real_right, kip2_smul_left, kip2_smul_right,
      ←mul_assoc, g.tint, one_mul, KC.smul_re, KC.smul_re, ←mul_assoc, ←sq, K.sq_sqrt g.m.le]
    ring

end Recipe

omit [Loom] in
theorem Face.Half.sum {ι : Type} {I : Finset ι} {x : Face} {c : ι → Rune} {p : ι → Orbital}
    (h : ∀ k ∈ I, x.Half (c k) (p k)) : x.Half (∑ k ∈ I, c k) (∑ k ∈ I, p k) := by
  rw [Face.Half, map_sum, Finset.mul_sum, Finset.sum_div]
  exact .sum fun k hk => (h k hk).ok

namespace Tour

variable [MoldTheory] [PayloadTheory] [QuadTheory] [BowlTheory] [ArcTheory]
  (T : Tour) {t : K} (ht : t ∈ delta)
  {i : Clr} (hi : T.Active i) (j : Fin 2) (ψ : K)

include ht hi
local notation "P" => T.car i
local notation "v" => T.front i j t ψ
local notation "s" => T.s t
local notation "λ₀" => T.lam t
local notation "x" => T.x t
local notation "u" => Vars.u x i j ψ

omit [ArcTheory] in
theorem tally_echo [LeadingTheory] :
    (v).Tally (T.echo₀ P j t ψ)
      ((s).gift λ₀ x ((s).bowl x i j) ψ u)
      ((v).m / (v).f * (v).mass ((s).giftD λ₀ x ((s).bowl x i j) ψ u)) :=
  (T.recipe P j t).tally ψ v ⟨rfl, rfl, rfl⟩ (T.front_good ht hi j ψ)

theorem match_rim : (v).Match (T.rim t ψ) ((s).rimLight ψ • (v).u) 0 :=
  (T.front_good ht hi j ψ).match_note_const _

theorem match_light : (v).Match ((P).flame 0 t ψ) (v).u 0 := by
  rw [Rail.flame, Rune.flame_zero]
  simpa using! (T.front_good ht hi j ψ).match_note_const 1

theorem light₀_charge : (T.listen i j (light₀ P j) t ψ).1 = 1 := by
  have e : (v).Tally (light₀ P j t ψ) (v).u 0 := (T.match_light ht hi j ψ).tally
  change ((v).weigh _).1 = _
  rw [e.weigh, (T.front_good ht hi j ψ).mass_u]

theorem basket₀_charge [LeadingTheory] :
    (T.listen i j (T.basket₀ P j) t ψ).1 = (s).offer λ₀ x i j ψ := by
  have e : (v).Tally (T.basket₀ P j t ψ) _ _ :=
    (T.match_rim ht hi j ψ).tally.add (T.tally_echo ht hi j ψ)
  change ((v).weigh _).1 = _
  rw [e.weigh, map_add, map_smul, (T.front_good ht hi j ψ).mass_u, smul_eq_mul, mul_one]
  rfl

variable [IntegrationTheory] [GenericTheory]

theorem match_bar (k) :
    (v).Half ((P).bar k t ψ) ((s).pinMark x i j ψ k u) :=
  (T.front_good ht hi j ψ).bar ψ k

theorem needle₀_charge (k) :
    (T.listen i j (needle₀ P j k) t ψ).1 = (kip2 u ((s).pinMark x i j ψ k u)).re := by
  have e : (v).Tally (needle₀ P j k t ψ) _ _ := (T.match_bar ht hi j ψ k).ok.tally
  change ((v).weigh _).1 = _
  rw [e.weigh]; rfl

theorem match_current₀ :
    let c := (s).rimLight ψ - (x).b - (s).w 2 * (s).β i - (x).nu i / (v).f
    let p := (s).pinForce x i j ψ u
    (v).Match (T.current₀ P t ψ)
      (c • (v).u + p)
      ((v).m / (v).f * ((x).nu i / (v).f - (v).mass p / 2)) := by
  intro c p
  have g := T.front_good ht hi j ψ
  have a : (v).Match ((P).axis t ψ) ((s).β i • (v).u) 0 := g.match_note_const _
  have b : (v).Half (∑ k, (x).geo i k • (P).bar k t ψ) p :=
    .sum fun k _ => (T.match_bar ht hi j ψ k).smul _
  have d : T.detune P t = (x).nu i := by simp [detune, car, Stem.car]
  rw [current₀, d, show (P).w = Stem.car i from rfl, T.pins_car]
  convert ((((T.match_rim ht hi j ψ).sub ((T.match_light ht hi j ψ).smul _)).sub
    (a.smul _)).add b.ok).sub (g.match_one.smul _) using 1
  · simp only [c, sub_smul, div_eq_mul_inv, mul_smul]; abel
  · ring

variable [LeadingTheory]

theorem chant₀_eq :
    T.listen i j (T.chant₀ P j) t ψ =
      ((s).toll λ₀ x i j ψ - (x).nu i / (x).f i j ψ, (s).cadence λ₀ x i j ψ,
        across ((s).base.u i j ψ) ((s).transverseForce λ₀ x i j ψ)) := by
  let p := (s).pinForce x i j ψ u
  let b := (s).bowl x i j
  let m := (v).mass
  have e : (v).Tally (T.chant₀ P j t ψ) _ _ :=
    (T.match_current₀ ht hi j ψ).tally.add (T.tally_echo ht hi j ψ)
  refine e.weigh.trans ?_
  simp only [map_add, map_smul, (T.front_good ht hi j ψ).mass_u,
    (T.front_good ht hi j ψ).side_u, smul_zero, zero_add, smul_eq_mul, mul_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    change _ = (s).rimLight ψ + m ((s).gift λ₀ x b ψ u) - (x).b -
      (s).w 2 * (s).β i + m p - (x).nu i / (v).f
    dsimp only [m, p, b]
    abel
  · dsimp only
    change _ = (v).m / (v).f * ((x).nu i / (v).f +
      (m ((s).giftD λ₀ x b ψ u) - m p / 2))
    dsimp only [m, p, b]
    rw [← mul_add]
    congr 1
    abel
  · dsimp only
    rw [add_comm, ←map_add]; rfl

theorem chant₀_reading : Reading (T.listen i j (T.chant₀ P j) t) (T.jCore t) i j := by
  have h := (T.active_iff ht).mpr hi
  constructor
  · intro ψ; simp only [T.chant₀_eq ht hi, jCore, Seat.jCore, ite_eq_left h]
  · funext ψ
    simp only [T.chant₀_eq ht hi, jCore, Seat.jCore, ite_eq_left h]
    rfl
  · intro ψ; simp only [T.chant₀_eq ht hi, jCore, Seat.jCore, ite_eq_left h]
end Tour

/-! ## Harmonic readings -/

namespace Tour

variable (T : Tour)

def factor (P : Rail) (j : Fin 2) (t ψ) :=
  (T.s t).rimLight ψ - (T.x t).b - (T.s t).w 2 * (P.L t).β - T.detune P t / P.f j t ψ

theorem bare (P : Rail) (j : Fin 2) (hw : Harm P.w) {t ψ} (hf : P.f j t ψ ≠ 0) :
    (P.play j (T.current₀ P) t ψ).1 = T.factor P j t ψ • P.f j t ψ • P.U j t ψ := by
  simp only [Rail.play, current₀, T.pins_harm hw, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero, rim, Rail.flame, Rail.axis, Rune.flame_zero, Rune.axis, map_sub, map_smul,
    Rune.play_note,
    Rune.play_one, Prod.fst_sub, Prod.smul_fst]
  funext
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, one_smul, factor]
  match_scalars
  field_simp

variable [Through] [CoverTheory] [Echo.Rays.RowSeparation] [BowlTheory] [LeadingTheory]

theorem chant₀_harm {t} (ht : t ∈ delta) {w} (hw : Harm w) (hc : w ∈ T.cast) (j ψ) :
    let P := T.harm w
    T.unwrap P j t ψ (soundPart (T.chant₀ P j) t ψ) = (T.jCore t).harm w j ψ := by
  intro P
  let c := (T.s t).phase w
  let f := P.f j t ψ
  let β := (P.L t).β
  let r := T.recipe P j t
  let u := (T.x t).harm w j ψ

  have g : T.On P := .harm hw hc
  have hf : 0 < f := (g.freq ht j ψ).1
  have hb : β ≠ 0 := (g.valid ht).radius.ne_zero

  let L := stdL β f
  have a : L (P.U j t ψ) = c • u := by
    change L (c • qPhys β f u) = _
    rw [map_smul, show L (qPhys β f u) = u from qStd_qPhys hb hf _]

  let W := T.unwrap P j t ψ
  have k {v z} (e : L v = f • c • z) : W v = z := by
    have n : conj c * c = 1 := circle_unit (KC.abs_phase _)
    change f⁻¹ • conj c • L v = _
    rw [e, smul_comm (conj c) f, inv_smul_smul₀ hf.ne', smul_smul, n, one_smul]

  change W ((P.play j (T.current₀ P) t ψ).1 + r.out ψ) = _
  rw [T.bare P j hw hf.ne', map_add, map_smul]
  rw [k (by rw [L.map_smul_of_tower, a]), k (r.std_out ψ hb hf a)]
  rfl

end Tour

/-! ## Carrier and harmonic rows of the error -/

omit [Loom] in
private theorem lead_zero (R s d ψ k) : pinLead R s d ψ k 0 = 0 := by
  have y i : yOp i 0 = 0 := by funext; simp [yOp]
  have p i : pOp i 0 = 0 := by funext; simp [pOp]; exact (HasDifZ.const _).difZ
  fin_cases k <;> simp [pinLead, y, p]

theorem Seat.Sturdy.tilt_off {s : Seat} {M} (h : s.Sturdy M) {i} (hi : ¬ s.Active i) :
    s.tilt.u i = 0 := by
  funext j ψ
  simp [Seat.tilt, (h.shape.off hi).2.2.1, lead_zero]

namespace Tour

variable {T : Tour}

theorem Reading.off {y : Vars} {i} (hm : y.m i = 0) (hf : y.f i = 0) (hu : y.u i = 0) (j) :
    Reading 0 y i j where
  mass _ := by rw [hm]; rfl
  state _ := by rw [hu]; rfl
  freq := by rw [hf]; exact map_zero _

theorem killed_harm [Echo.Rays.RowSeparation] {t} (ht : t ∈ delta) {y}
    (f : (T.v t).Fit y) {w} (hw : ¬ (Harm w ∧ w ∈ T.cast)) :
    y.harm w = 0 := by
  by_contra n
  obtain ⟨h, -, g, k⟩ := f.shot n
  exact hw ⟨h, (T.positive_iff ht).mp g, (T.pure_iff ht).mp k⟩

variable [Through]

structure Concert (T : Tour) : Prop extends T.Vista where
  piece : ∀ ⦃t⦄, t ∈ T.S.samples → T.Concerto t

structure Triplet (T : Tour) (i : Clr) : Prop where
  m (j) : T.Carrier (fun t => (T.error t).m i j) 0
  f (j) : T.Carrier (fun t => (T.error t).f i j) 0
  u (j) : T.Carrier (fun t => (T.error t).u i j) (fun t => (T.s t).tilt.u i j)
  spin_m : T.S.Mark (-T.tab + (T.M.r + T.M.D - 6 * T.M.H)) (fun t => helDiff (T.error t).m i)
  spin_f : T.S.Mark (-T.tab + T.M.r) (fun t => helDiff (T.error t).f i)
  spin_u : T.S.Mark (-T.tab + T.M.r) (fun t => helDiff (T.error t).u i)

variable [IntegrationTheory] [GenericTheory] (f : T.Fit)

theorem Triplet.build (f : T.Fit) {i} (q : Fin 2 → Chord Pip)
    (e : ∀ j t, t ∈ T.S.samples → Reading (q j t) (T.error t) i j)
    (p : ∀ j, T.Carrier (q j) (fun t ψ => (0, 0, (T.s t).tilt.u i j ψ)))
    (s : T.S.Mark (-T.tab + T.M.r) (q 1 - q 0))
    (m : T.S.Mark (-T.tab + (T.M.r + T.M.D - 6 * T.M.H))
      (fun t ψ => ((q 1 - q 0) t ψ).1)) :
    T.Triplet i := by
  have k t (ht : t ∈ T.S.samples) j := ((f ht).f i).ribbon j |>.lifts
  constructor
  · exact fun j => (p j).fst.congr (fun _ ht => funext (e j _ ht).mass) (fun _ _ => rfl)
  · exact fun j => (p j).snd.fst.center (fun _ ht => (e j _ ht).freq) (fun _ ht => k _ ht j)
  · exact fun j => (p j).snd.snd.congr (fun _ ht => funext (e j _ ht).state) (fun _ _ => rfl)
  · exact m.congr fun _ ht => funext fun ψ =>
      congrArg₂ (· - ·) ((e 1 _ ht).mass ψ) ((e 0 _ ht).mass ψ)
  · refine mark_rebase (mark_fst (mark_snd s)) (fun t ht => ?_)
      (fun _ ht => (k _ ht 1).sub (k _ ht 0))
    rw [helDiff, ←(e 1 t ht).freq, ←(e 0 t ht).freq, ←map_sub]
    rfl
  · exact (mark_snd (mark_snd s)).congr fun _ ht => funext fun ψ =>
      congrArg₂ (· - ·) ((e 1 _ ht).state ψ) ((e 0 _ ht).state ψ)

include f

theorem Triplet.off {i} (hi : ¬ T.Active i) : T.Triplet i := by
  have a t (ht : t ∈ T.S.samples) := mt (T.active_iff (T.S.samples_subset ht)).mp hi
  refine build f (fun _ => 0) ?_ ?_ ?_ ?_
  · intro j t ht
    obtain ⟨m, k, u, _⟩ := (f ht).off (a t ht)
    exact .off m k u j
  · intro j
    refine Carrier.zero.congr (fun _ _ => rfl) (fun t ht => ?_)
    rw [(T.sturdy (T.S.samples_subset ht)).tilt_off (a t ht)]
    rfl
  · rw [sub_zero]; exact .zero
  · rw [sub_zero]; exact .zero

variable (c : T.Concert) [MoldTheory] [QuadTheory] [PayloadTheory] [BowlTheory]
  [ArcTheory] [LeadingTheory] [ElemTheory] [RibbonTheory] [CoverTheory]
include c

theorem Concert.triplet (i) : T.Triplet i := by
  by_cases hi : T.Active i
  swap; · exact .off f hi
  refine .build f _ ?_ (c.row hi) (c.spin hi) (c.spin_m hi)
  intro j t ht
  rw [changeOfTune, LinearMap.map_sub, Pi.sub_apply, error_eq]
  have d := T.S.samples_subset ht
  have r := ((c.piece ht).chant (.car hi)).reading d hi (T.raw t) j
  refine Reading.sub ⟨?_, ?_, ?_⟩ (T.chant₀_reading d hi j)
  · rw [Vars.add_m, show (T.control t).m = 0 from rfl, add_zero]; exact r.mass
  · rw [Vars.add_f, show (T.control t).f = 0 from rfl, add_zero]; exact r.freq
  · rw [Vars.add_u, show (T.control t).u = 0 from rfl, add_zero]; exact r.state

variable [Echo.Rays.RowSeparation]

omit [IntegrationTheory] [GenericTheory] [MoldTheory] [QuadTheory] in
theorem Concert.harm :
    T.S.Mark (-T.tab + 2 * T.M.r) (fun t => (T.error t).harm) := by
  refine Scene.mark_apply.mpr fun w => ?_
  by_cases hw : Harm w ∧ w ∈ T.cast
  swap
  · exact Scene.Mark.zero.congr fun t ht =>
      (killed_harm (T.S.samples_subset ht) (f ht) hw).symm

  have h := On.harm hw.1 hw.2
  refine Scene.mark_apply.mpr fun j => Scene.mark_apply.mpr fun ψ => ?_
  have k := (c.chant h j).unwrap h j ψ
  rw [show T.weight (T.harm w).w = _ from T.weight_harm hw.1] at k
  refine (k.mono (by rarith [T.budget])).congr fun t ht => ?_
  have d := T.S.samples_subset ht
  rw [error_eq, Vars.sub_harm, Vars.add_harm, show (T.control t).harm = 0 from rfl,
    add_zero, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    ←((c.piece ht).chant h).harm d _ hw.1 hw.2, ←T.chant₀_harm d hw.1 hw.2, ←map_sub]
  rfl

end Tour

/-! ## Assembling the report -/

theorem Scene.mark_vars {S : Scene} {q : ℝ} {y : K → Vars}
    (m : S.Mark q (fun t => (y t).m)) (f : S.Mark q (fun t => (y t).f))
    (u : S.Mark q (fun t => (y t).u)) (n : S.Mark q (fun t => (y t).nu))
    (b : S.Mark q (fun t => (y t).b)) (g : S.Mark q (fun t => (y t).geo))
    (h : S.Mark q (fun t => (y t).harm)) :
    S.Mark q y :=
  ⟨⟨m.arc, f.arc, u.arc, n.arc, b.arc, g.arc, h.arc⟩,
    fun _ ht => ⟨m.price _ ht, f.price _ ht, u.price _ ht, n.price _ ht, b.price _ ht,
      g.price _ ht, h.price _ ht⟩⟩

namespace Tour

variable [Through]

/-- Estimates on control rows. -/
structure TunedRows (T : Tour) : Prop where
  nu : T.S.Mark (T.M.R - T.tab + T.M.k) (fun t => (T.error t).nu)
  b : T.S.Mark (T.M.R - T.tab) (fun t => (T.error t).b)
  geo : T.S.Mark (T.M.R - T.tab) (fun t => (T.error t).geo)

theorem TunedRows.close {T : Tour} (a : T.TunedRows) (v : ∀ i, T.Triplet i)
    (h : T.S.Mark (-T.tab + 2 * T.M.r) (fun t => (T.error t).harm)) : T.Report where
  harm := h
  nu := a.nu.mono (by rarith [T.budget])
  m i j := ((v i).m j).fleet
  f i j := ((v i).f j).fleet
  u i j := ((v i).u j).fleet

  spin_m := Scene.mark_apply.mpr fun i => (v i).spin_m
  spin_f := Scene.mark_apply.mpr fun i => (v i).spin_f
  spin_u := Scene.mark_apply.mpr fun i => (v i).spin_u
  rows := Scene.mark_vars
    (Scene.mark_apply.mpr fun i => Scene.mark_apply.mpr fun j => ((v i).m j).mark)
    (Scene.mark_apply.mpr fun i => Scene.mark_apply.mpr fun j => ((v i).f j).mark)
    (Scene.mark_apply.mpr fun i => Scene.mark_apply.mpr fun j => ((v i).u j).mark)
    (a.nu.mono (by rarith [T.budget])) (a.b.mono (by rarith [T.budget]))
    (a.geo.mono (by rarith [T.budget])) (h.mono (by rarith [T.budget]))
  tilt {t} ht := by
    constructor
    swap
    · simpa only [Vars.sub_nu, Seat.tilt, Vars.zero_nu, sub_zero] using a.nu.sample ht
    refine ⟨fun i j => ((v i).m j).tilt.sample ht, fun i j => ((v i).f j).tilt.sample ht,
      fun i j => ((v i).u j).tilt.sample ht, ?_, ?_, ?_, ?_⟩
    · change Price _ ((T.error t).nu - 0)
      rw [sub_zero]
      exact (a.nu.sample ht).mono (by rarith [T.budget])
    · exact (a.b.sample ht).sub Price.zero
    · exact (a.geo.sample ht).sub Price.zero
    · exact ((h.sample ht).mono (by rarith [T.budget])).sub Price.zero

end Tour

/-! ## Charges per label -/

section
omit [Loom]
variable {p q s : ℝ} {u : Pattern KC}

theorem Web.coordinate (h : Web p q s u) (i) : Web p q s (fun ψ => yOp i (u ψ)) :=
  h.smul_coord i

variable [RibbonTheory]

theorem Web.momentum (h : Web p q s u) (i) : Web p q s (fun ψ => pOp i (u ψ)) :=
  (h.deriv_y _).const_smul (-KC.I)

theorem Web.leadingPin [ElemTheory] (h : Web p q s u) (hp : 0 ≤ p)
    {d : K → K} (hd : Ribbon p (fun ψ => (d ψ)⁻¹)) (R σ k) :
    Web p q s (fun ψ => pinLead R σ (d ψ) ψ k (u ψ)) := by
  have f := Duo.ribbon_sin hp
  have g := Duo.ribbon_cos hp
  unfold pinLead
  apply hd.smul_web
  fin_cases k
  · exact (h.coordinate 0).const_smul (-R)
  · exact (h.momentum 0).neg
  · exact (f.smul_web (h.coordinate 1)).add
      (((Ribbon.const σ).mul g).smul_web (h.momentum 1))
  · exact (g.neg.smul_web (h.coordinate 1)).add
      (((Ribbon.const σ).mul f).smul_web (h.momentum 1))
end

namespace Tour

variable (T : Tour)

def pinReading (i : Clr) (k : Fin 4) (j : Fin 2) : Chord K :=
  fun t ψ =>
    let u := (T.x t).u i j ψ
    (kip2 u ((T.s t).pinMark (T.x t) i j ψ k u)).re

def asking (i : Clr) (j : Fin 2) : Chord K :=
  fun t => (T.s t).offer (T.lam t) (T.x t) i j

/-- Integrated charge at principal level on a carrier. -/
def rate (i : Clr) (z : Fin 2 → Chord K) (t : K) :=
  ∑ j, ∫ᶻ ψ, (T.x t).m i j ψ * z j t ψ ∂circleZ

def feeQuote (t i) := T.rate i (T.asking i) t

theorem rate_one (i t) : T.rate i (fun _ _ _ => 1) t = (T.x t).energy i := by
  simp [rate, Vars.energy]

def fuel (t w) := waveMass (T.X t w)

variable [Through]

def haul (t w) := (kip2 (T.X t w) (T.offer t w)).re

section
variable [CoverTheory] [Echo.Rays.RowSeparation] [RibbonTheory]
  [ArcTheory] [ElemTheory] {i} (hi : T.Active i)
  {t} (ht : t ∈ delta)

include hi ht
local notation "P" => T.car i

theorem pin_ribbon (k j) : Ribbon (P).p (T.pinReading i k j t) := by
  have h := On.car hi
  have f := ((T.view ht).shape.u i).web j
  have g := (h.scale_ribbon ht j).inv_of_exact (fun ψ => (h.scale_price ht j ψ).2)
  exact (f.kip2 (f.leadingPin (show 0 ≤ (P).p by rarith [h.width, T.budget]) g _ _ k)).re

theorem asking_ribbon [LeadingWeb] (j) : Ribbon (P).p (T.asking i j t) := by
  have h := On.car hi
  have f := ((T.view ht).shape.u i).web j
  exact ((T.sturdy ht).rimRibbon.mono (h.width.1.trans h.width.2.1)).add
    (f.kip2 (h.net_gift ht j (weaves_netRate (T.s t).ell) f)).re

end

section
variable [IntegrationTheory] [GenericTheory] [CoverTheory] [Kinematics]
  [RibbonTheory] [Echo.Rays.RowSeparation] {P : Rail}

theorem mark_charge (h : T.On P) {b : K → Rad} {u}
    (e : ∀ t ∈ T.S.samples, T.Emit t P (b t) u)
    {q} (g : ∀ j ψ, T.S.Mark q (fun t => intensity P j (u j) t ψ)) :
    T.S.Mark q (fun t => (kip2 (T.X t P.w) (b t)).re) :=
  (Scene.Mark.sum (fun j _ => Scene.mark_circle (fun ψ _ => g j ψ) (fun t ht =>
    ((e t ht).ribbon h ht j).lifts.mono (Set.subset_univ _)))).congr
    fun t ht => ((e t ht).charge h ht).symm

variable [PayloadTheory] [ArcTheory] [ElemTheory]

omit [ElemTheory] in
theorem Concert.fuel {T : Tour} (c : T.Concert) (h : T.On P) :
    T.S.Mark (2 * T.weight P.w - 2 * T.fee) (fun t => T.fuel t P.w) :=
  T.mark_charge h (fun _ ht => (c.piece ht).light h)
    (fun j ψ => ((h.light j).mark_ip h j ψ).mono (by rarith [T.budget]))

theorem Concert.haul {T : Tour} (c : T.Concert) (h : T.On P) :
    T.S.Mark (2 * T.weight P.w - 2 * T.fee) (fun t => T.haul t P.w) :=
  T.mark_charge h (fun _ ht => (c.piece ht).basket h)
    (fun j ψ => ((c.basket h j).mark_ip h j ψ).mono (by rarith [T.budget]))
end

variable [IntegrationTheory] [GenericTheory] [CoverTheory] [Kinematics] [RibbonTheory]
  [Echo.Rays.RowSeparation] [PayloadTheory] [ArcTheory] [QuadTheory] [BowlTheory] [MoldTheory]
  {i : Clr}

theorem owe (hi : T.Active i) {b : K → Rad} {u u₀ : Fin 2 → Chord Slip} {q}
    (z : Fin 2 → Chord K)
    (e : ∀ t ∈ T.S.samples, T.Emit t (T.car i) (b t) u)
    (k : ∀ t ∈ delta, ∀ j ψ, (T.listen i j (u₀ j) t ψ).1 = z j t ψ)
    (r : ∀ t ∈ delta, ∀ j, Ribbon (T.car i).p (z j t))
    (g : ∀ j ψ, T.S.Mark q (fun t => (T.listen i j (u j - u₀ j) t ψ).1)) :
    T.S.Mark q (fun t => (kip2 (T.X t (Stem.car i)) (b t)).re - T.rate i z t) := by
  let f j t ψ := intensity (T.car i) j (u j) t ψ - (T.x t).m i j ψ * z j t ψ
  have h := On.car hi
  have a j ψ : T.S.Mark q (fun t => f j t ψ) := by
    have v := (Scene.Mark.of_boundArc (T.mass_bound hi j ψ)).mul (g j ψ)
    rw [zero_add] at v
    refine v.congr fun t ht => ?_
    rw [LinearMap.map_sub]
    simp only [f, Pi.sub_apply, Prod.fst_sub, mul_sub, k t (T.S.samples_subset ht),
      (e t ht).paid hi ht]
  have rib j t (ht : t ∈ T.S.samples) : Ribbon (T.car i).p (f j t) :=
    ((e t ht).ribbon h ht j).sub
      ((((T.view (T.S.samples_subset ht)).shape.m i).ribbon j).mul
        (r t (T.S.samples_subset ht) j))
  have m : T.S.Mark q (fun t => ∑ j, integralZ circleZ (f j t)) :=
    Scene.Mark.sum (fun j _ => Scene.mark_circle (fun ψ _ => a j ψ)
      (fun t ht => (rib j t ht).lifts.mono (Set.subset_univ _)))
  refine m.congr fun t ht => ?_
  change _ = (kip2 (T.X t (T.car i).w) _).re - _
  rw [(e t ht).charge h ht]
  simp only [f, integralZ_sub, Finset.sum_sub_distrib, rate]

namespace Concert
variable [ElemTheory] {T} (c : T.Concert) (hi : T.Active i)
include c hi

theorem owe_fuel :
    T.S.Mark (T.M.k + T.M.R)
      (fun t => T.fuel t (Stem.car i) - (T.x t).energy i) := by
  simp only [←T.rate_one]
  exact T.owe hi _
    (fun _ ht => (c.piece ht).light (.car hi))
    (fun _ ht => T.light₀_charge ht hi)
    (fun _ _ _ => .const _)
    (fun j ψ => (Scene.Mark.of_boundArc (T.debt_flame j hi)).apply ψ)

theorem owe_haul [LeadingTheory] [LeadingWeb] :
    T.S.Mark (T.M.r - 2 * T.fee)
      (fun t => T.haul t (Stem.car i) - T.feeQuote t i) :=
  T.owe hi _
    (fun _ ht => (c.piece ht).basket (.car hi))
    (fun _ ht j ψ => T.basket₀_charge ht hi j ψ)
    (fun _ ht => T.asking_ribbon hi ht)
    (fun j ψ => (Scene.mark_prod.mp ((c.basket_debt hi j).apply ψ)).1)

theorem owe_point (k) :
    T.S.Mark (T.M.r - T.fee)
      (fun t => (kip2 (T.X t (Stem.car i)) (T.point t i k)).re -
        (T.s t).pinnedMoment (T.x t) i k) :=
  T.owe hi (T.pinReading i k)
    (fun _ ht => (c.piece ht).needle hi k)
    (fun _ ht j ψ => T.needle₀_charge ht hi j ψ k)
    (fun _ ht j => T.pin_ribbon hi ht k j)
    (fun j ψ => (Scene.mark_prod.mp ((Scene.Mark.of_boundArc
      (T.debt_pin j hi k).toBoundArc).apply ψ)).1)

omit hi

theorem marks_geo (f : T.Fit) :
    T.S.Mark (T.M.R - T.tab) (fun t => (T.error t).geo) := by
  classical
  refine Scene.mark_apply.mpr fun i => ?_
  have p t (ht : t ∈ T.S.samples) : (T.s t).Pin i ↔ (T.s 0).Pin i := by
    unfold Menu.Pin Menu.Active; rw [T.flag_eq (T.S.samples_subset ht)]
  by_cases h : (T.s 0).Pin i
  swap
  · exact Scene.Mark.zero.congr fun _ ht => ((f ht).geo (mt (p _ ht).mp h)).symm
  refine Scene.mark_apply.mpr fun k => ((c.owe_point h.1 k).mono (by rarith [T.budget])).congr
    fun t ht => ?_
  have a := (p t ht).mpr h
  rw [←T.control_geo (T.S.samples_subset ht) a, T.error_eq]
  simp [rows, Seat.rows, jCore, Seat.jCore, a]

end Concert
end Tour

end

section

open ZoomCalc Pack

variable [Request] [Design] [Block] [Loom]

/-! ## Lattice sums -/

open Classical

namespace Tour

def spot (i : Clr) (b : K) (w : Word) := if w = Stem.car i then b else 0

theorem spot_lifts (i : Clr) (b : K) : LiftsOn (spot i b) gridZ.set := by
  let a := Stem.car i
  let d (w : Word) := ∑ j, |w j - a j|
  have l : LiftsOn d gridZ.set := LiftsOn.sum fun _ _ =>
    ((LiftsOn.id.apply _).sub (.const _)).abs
  refine (((LiftsOn.const 0).max ((LiftsOn.const 1).sub l)).mul (.const b)).congr ?_
  intro w hw
  dsimp only
  rw [spot]
  split
  · rename_i h; simp [d, h, a]
  · rename_i h
    obtain ⟨j, g⟩ := Function.ne_iff.mp (show w ≠ a from h)
    have x := (gridZ_word.mp hw) j
    have y : IntK (a j) := (car_short _).int _
    have p : 1 ≤ |w j - a j| := by
      rcases g.lt_or_gt with k | k
      · rw [abs_of_neg (sub_neg.mpr k)]
        linarith only [x.add_one_le y k]
      · rw [abs_of_pos (sub_pos.mpr k)]
        linarith only [y.add_one_le x k]
    have : 1 ≤ d w := p.trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (w k - a k)) (Finset.mem_univ _))
    rw [max_eq_left (sub_nonpos.mpr this), zero_mul]

theorem spot_sum [IntegrationTheory] (i b) : integralZ gridZ (spot i b) = b := by
  rw [gridZ_eq_single (f := spot i b) (gridZ_word.mpr (car_short i).int) (fun _ _ h => ite_eq_right h)]
  exact ite_eq_left rfl

variable (T : Tour)

def total (g : K → Word → K) (t) :=
  ∫ᶻ w, T.lam t ^ satDeg w * g t w ∂gridZ

def invoice (g : K → Clr → K) (t) :=
  ∑ i ∈ T.active, carWeight (T.lam t) i * g t i

/-- Conditions on the grid. -/
structure Display (g : K → Word → K) : Prop where
  lifts : ∀ t ∈ T.S.samples, LiftsOn (fun w => T.lam t ^ satDeg w * g t w) gridZ.set
  off : ∀ t ∈ T.S.samples, ∀ w, w ∉ T.cast → g t w = 0

variable [ArcTheory]

theorem mark_lam (n : ℕ) : T.S.Mark 0 (fun t => T.lam t ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const .one
  | succ n ih =>
    simp only [pow_succ]
    exact (ih.mul (.of_boundArc ⟨T.arc_lam, fun _ ht => (T.permit ht).1.price⟩)).mono (by simp)

theorem mark_carWeight (i : Clr) : T.S.Mark 0 (fun t => carWeight (T.lam t) i) := by
  simp only [←carWeight_eq]
  exact T.mark_lam _

theorem mark_invoice {g q} (h : ∀ i, T.Active i → T.S.Mark q (fun t => g t i)) :
    T.S.Mark q (T.invoice g) :=
  .sum (fun i hi => ((T.mark_carWeight i).mul (h i (T.mem_active.mp hi))).mono (by simp))

namespace Display
variable [IntegrationTheory] {T} {f} (d : T.Display f) {q : ℝ}
include d

theorem compare (g : K → Clr → K)
    (c : ∀ i, T.Active i → T.S.Mark q (fun t => f t (Stem.car i) - g t i))
    (h : ∀ w, Harm w → w ∈ T.cast → T.S.Mark q (fun t => f t w)) :
    T.S.Mark q (fun t => T.total f t - T.invoice g t) := by
  let a t i := carWeight (T.lam t) i * g t i
  let b t w := T.lam t ^ satDeg w * f t w - ∑ i ∈ T.active, spot i (a t i) w

  have off {w} (no : w ∉ T.cast) {t} (ht : t ∈ T.S.samples) : b t w = 0 := by
    dsimp only [b]
    rw [d.off t ht w no, mul_zero, Finset.sum_eq_zero, sub_self]
    intro i hi
    exact ite_eq_right (fun (e : w = Stem.car i) => no (e ▸ T.cast_car (T.mem_active.mp hi)))

  have k (w) : T.S.Mark q (fun t => b t w) := by
    by_cases no : w ∈ T.cast
    swap; · exact Scene.Mark.zero.congr fun _ ht => (off no ht).symm
    obtain ⟨P, r, rfl⟩ := T.cast_iff.mp no
    cases r with
    | @car i hi =>
      change T.S.Mark _ (fun t => b t (Stem.car i))
      refine (((T.mark_carWeight i).mul (c i hi)).mono (by simp)).congr fun t _ => ?_
      unfold b
      rw [Finset.sum_eq_single_of_mem i (T.mem_active.mpr hi), spot, ite_eq_left rfl,
        carWeight_eq, mul_sub]
      exact fun j _ hj => ite_eq_right (car_inj.ne hj.symm)
    | @harm w hw hc =>
      change T.S.Mark _ (fun t => b t w)
      refine (((T.mark_lam (satDeg w)).mul (h w hw hc)).mono (by simp)).congr fun t _ => ?_
      unfold b
      rw [Finset.sum_eq_zero, sub_zero]
      exact fun i _ => ite_eq_right (hw i).symm

  have k' : T.S.Mark q (fun t => integralZ gridZ (b t)) := by
    refine Scene.mark_grid (fun w _ => k w) (fun t ht => ?_) (fun t ht w _ hn => ?_)
    · exact (d.lifts t ht).sub (LiftsOn.sum fun _ _ => spot_lifts _ _)
    · have v : w ∈ T.cast := by_contra fun nw => hn (off nw ht)
      exact v.1.1.1.price
  simp only [b, a, integralZ_sub, integralZ_sum, spot_sum] at k'
  exact k'

theorem mark_total (h : ∀ w, w ∈ T.cast → T.S.Mark q (fun t => f t w)) :
    T.S.Mark q (T.total f) := by
  have e := d.compare (fun _ _ => 0)
    (fun i hi => by simp only [sub_zero]; exact h _ (T.cast_car hi)) (fun w _ => h w)
  simpa [invoice] using e
end Display
end Tour

/-! ## Displaying and accounting for the exact charges -/

namespace Tour

open SingleTheory

variable [Through] [CoverTheory] [SingleTheory]
  (T : Tour) {t} (ht : t ∈ T.S.samples)
include ht

theorem lamp_fits : T.Fits t (T.lamp t) := by
  have e : EvenZ T.p (fun _ => 1) := ⟨fun _ => rfl, .const _⟩
  have k := T.bend_fits (T.S.samples_subset ht) e (T.fits ht)
  simp only [KC.ofK_one] at k
  exact k

theorem offer_fits [FitTheory] [ThroughTheory] : T.Fits t (T.offer t) :=
  (T.bend_fits (T.S.samples_subset ht) (T.bud_fits ht).W (T.fits ht)).add (T.af_fits ht)

section
variable [Echo.Rays.RowSeparation] [Degree.PairTheory] [FitTheory]
omit ht

omit [SingleTheory] in
theorem display_charge {a : K → Sheaf} (h : ∀ t ∈ T.S.samples, T.Fits t (a t)) :
    T.Display (fun t w => (kip2 (T.X t w) (a t w)).re) where
  lifts := by
    intro t ht
    have c := (h t ht).cased (T.housed (T.S.samples_subset ht))
    have e := integrableZ_budPair (T.cased ht).plain c.plain (T.lam t)
    refine (e.lifts.mul (.const (2 : K)⁻¹)).congr fun w _ => ?_
    dsimp only
    ring
  off t ht _ hw := by simp [T.off ht hw]

theorem display_fuel : T.Display T.fuel :=
  T.display_charge (fun _ => T.lamp_fits)

theorem display_haul [ThroughTheory] : T.Display T.haul :=
  T.display_charge (fun _ ht => T.offer_fits ht)
end

variable [FitTheory] [ThroughTheory]

def value (t) := T.total T.haul t
def fund (t) := (T.bud t).σ

omit [SingleTheory] [FitTheory] [ThroughTheory] ht in
theorem exact_fund (d : t ∈ delta) : ExactPrice 0 (T.fund t) := (T.frame d).mass.2

theorem value_eq :
    T.value t =
      2 * afAction (T.lam t) (T.X t) +
      ∫ᶻ n, ((T.bud t).W n - T.shadow t n) * T.ρ t n ∂kProb2 := by
  let f := fun n => (T.bud t).W n - T.shadow t n
  let y := Trio.scalar f
  have g : EvenZ T.p f :=
    let a := (T.bud_fits ht).W
    let b := T.even_shadow ht
    ⟨fun _ => congrArg₂ (· - ·) (a.even _) (b.even _), a.reg.sub b.reg⟩

  have sum : T.offer t = afG (T.lam t) (T.X t) + y.bend (T.X t) := by
    rw [bends.scalar]
    funext w
    simp only [offer, fieldOp, af, Zone.flow, Pi.add_apply, Pi.sub_apply, f, dens_sub]
    rw [add_comm, sub_add_eq_add_sub, add_sub_assoc]
    rfl

  have pair : budPair (T.lam t) (y.bend (T.X t)) (T.X t) =
      2 * ∫ᶻ n, f n * T.ρ t n ∂kProb2 := by
    rw [bends.pair_self _ (Trio.good_scalar g) (T.cased ht).plain]
    simp [Trio.pair, Trio.scalar, Trio.first, Trio.second, Trio.third, budTrio, Trio.mk, ρ]
  have e : 2 * T.value t = budPair (T.lam t) (T.X t) (T.offer t) := by
    rw [value, total, ←integralZ_const_mul, budPair]
    exact integralZ_congr fun _ _ => mul_left_comm ..
  rw [budPair_comm, sum, budPair_bilinear.add_left, pair] at e
  unfold afAction
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  rw [e, mul_add]
  dsimp only [f]
  ring

theorem readB_eq :
    (T.bud t).readB = T.fund t / 2+ T.value t / T.fund t := by
  rw [T.value_eq ht, Bud.readB]
  have n := (T.exact_fund (T.S.samples_subset ht)).ne_zero
  change (2 * afAction (T.lam t) (T.X t) + T.fund t ^ 2 / 2 +
    ∫ᶻ v, ((T.bud t).W v - T.shadow t v) * T.ρ t v ∂kProb2) / T.fund t = _
  field_simp
  ring

end Tour

/-! ## Closing the invoices -/

namespace Tour

variable (T : Tour)

def saving (t) := (T.x t).brightMass (T.lam t)

def potential := T.invoice T.feeQuote

section
variable [Through] [CoverTheory] {t} (ht : t ∈ delta)
include ht

theorem energy_off {i} (hi : ¬ T.Active i) :
    (T.x t).energy i = 0 := by
  have h : ¬(T.s t).Active i := mt (T.active_iff ht).mp hi
  simp [Vars.energy, ((T.view ht).shape.off h).1]
  exact integralZ_zero _

theorem saving_eq :
    T.invoice (fun v => (T.x v).energy) t = T.saving t :=
  Finset.sum_subset (Finset.subset_univ T.active) fun _ _ n => by
    dsimp only
    rw [T.energy_off ht (mt T.mem_active.mpr n), mul_zero]

omit [Through] [CoverTheory] in
theorem readLevel_eq :
    (T.s t).readLevel (T.lam t) (T.x t) =
      T.saving t / 2 + T.potential t / T.saving t := by
  simp only [Menu.readLevel, T.active_iff ht]
  rfl

end

variable [Through]

/-- Comparisons for total energy and scalar potentials. -/
structure Audit : Prop where
  save : T.S.Mark 0 T.saving
  funding : T.S.Mark (T.M.k + T.M.R) (fun t => T.fund t - T.saving t)
  value : T.S.Mark (-2 * T.fee) T.value
  value_error : T.S.Mark (T.M.r - 2 * T.fee) (fun t => T.value t - T.potential t)
  fuel (i) : T.S.Mark (T.M.k + T.M.R) (fun t => T.fuel t (Stem.car i) - (T.x t).energy i)

section

variable [CoverTheory] [ArcTheory] [PayloadTheory] [GenericTheory] [IntegrationTheory]

theorem mark_saving : T.S.Mark 0 T.saving := by
  have e : T.S.Mark 0 (T.invoice (fun t => (T.x t).energy)) :=
    T.mark_invoice fun i hi => Scene.Mark.sum fun j _ =>
      Scene.mark_circle (fun ψ _ => Scene.Mark.of_boundArc (T.mass_bound hi j ψ))
        (fun _ ht => (((T.view (T.S.samples_subset ht)).shape.m i).ribbon j).lifts.mono
          (Set.subset_univ _))
  exact e.congr fun _ ht => T.saving_eq (T.S.samples_subset ht)

variable [Kinematics] [Echo.Rays.RowSeparation] [MoldTheory] [QuadTheory] [BowlTheory]
  [RibbonTheory] [SingleTheory] [Degree.PairTheory] [ThroughTheory] [FitTheory] [ElemTheory]
  [LeadingTheory] [LeadingWeb]

theorem Concert.audit {T : Tour} (c : T.Concert) : T.Audit where
  save := T.mark_saving
  funding := by
    refine (T.display_fuel.compare (fun t => (T.x t).energy)
      (fun _ hi => c.owe_fuel hi) ?_).congr (fun _ ht => ?_)
    swap
    · rw [T.saving_eq (T.S.samples_subset ht)]; rfl
    · intro w hw hc
      have k := c.fuel (.harm hw hc)
      rw [show T.weight (T.harm w).w = _ from T.weight_harm hw] at k
      exact k.mono (by rarith [T.budget])
  value := T.display_haul.mark_total (by
    intro w hw0
    obtain ⟨P, h, rfl⟩ := T.cast_iff.mp hw0
    refine (c.haul h).mono ?_
    cases h with
    | @car i hi => rw [show T.weight (T.car i).w = 0 from T.weight_car hi]; rarith []
    | @harm w hw _ =>
      rw [show T.weight (T.harm w).w = _ from T.weight_harm hw]
      rarith [T.budget])
  value_error := T.display_haul.compare _ (fun _ hi => c.owe_haul hi) (by
    intro w hw hc
    have k := c.haul (.harm hw hc)
    rw [show T.weight (T.harm w).w = _ from T.weight_harm hw] at k
    exact k.mono (by rarith [T.budget]))
  fuel i := by
    by_cases hi : T.Active i
    · exact c.owe_fuel hi
    · have n : Stem.car i ∉ T.cast := fun h =>
        hi (h.1.1.uses (car_self_ne i)).2.1
      exact Scene.Mark.zero.congr fun t ht => by
        rw [T.display_fuel.off t ht _ n, T.energy_off (T.S.samples_subset ht) hi, sub_self]

end

omit [Through] in
private theorem one_weight (b : K) : carWeight b 1 = 1 := by
  have := Loom.nclr_ge
  simp [carWeight]
  omega

theorem error_nu (t i) :
    (T.error t).nu i =
      if i = 1 then T.fund t - T.saving t -
        ∑ j ∈ Finset.univ.erase (1 : Clr),
          carWeight (T.lam t) j * (T.fuel t (Stem.car j) - (T.x t).energy j)
      else T.fuel t (Stem.car i) - (T.x t).energy i := by
  rw [T.error_eq]
  change 0 + ((T.stem t).ears i - (T.s t).base.energy i) -
    ((T.x t).energy i - (T.s t).base.energy i) = _
  rw [zero_add, sub_sub_sub_cancel_right, Stem.ears]
  split
  · rename_i h; subst i
    change (T.fund t - ∑ j ∈ Finset.univ.erase (1 : Clr),
      carWeight (T.lam t) j * T.fuel t (Stem.car j)) - _ = _
    simp only [mul_sub, Finset.sum_sub_distrib, saving, Vars.brightMass]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 1), one_weight, one_mul]
    abel
  · rfl

namespace Audit
variable [ArcTheory] {T} (a : T.Audit)
include a

theorem nu :
    T.S.Mark (T.M.k + T.M.R) (fun t => (T.error t).nu) := by
  refine Scene.mark_apply.mpr fun i => ?_
  simp only [T.error_nu]
  split
  · exact a.funding.sub (.sum (fun j _ => ((T.mark_carWeight j).mul (a.fuel j)).mono (by simp)))
  · exact a.fuel i

omit [ArcTheory] in
theorem mark_fund : T.S.Mark 0 T.fund :=
  ((a.funding.mono (by rarith [T.budget])).add a.save).congr fun _ _ => sub_add_cancel ..

variable [CoverTheory]

omit [ArcTheory] in
theorem exact_save {t} (ht : t ∈ T.S.samples) : ExactPrice 0 (T.saving t) := by
  have k := (a.funding.sample ht).high (show 0 < _ by rarith [T.budget])
  exact ⟨a.save.sample ht, fun h => (T.exact_fund (T.S.samples_subset ht)).low
    (by simpa using k.add h)⟩

def ratio (T : Tour) (t) := T.value t * (T.fund t)⁻¹

theorem ratio_mark : T.S.Mark (-2 * T.fee) (ratio T) :=
  (a.value.mul (a.mark_fund.inv (T.exact_fund zero_mem_delta).low)).mono (by simp)

theorem ratio_error :
    T.S.Mark (T.M.R - T.tab)
      (fun t => T.value t / T.fund t - T.potential t / T.saving t) := by
  let d := a.ratio_mark.mul a.funding
  have k := ((a.value_error.mono (show T.M.R - T.tab ≤ _ by rarith [T.budget])).sub
    (d.mono (by rarith [T.budget]))).mul (a.save.inv (a.exact_save T.S.zero_mem).low)
  refine (k.mono (by simp)).congr fun t ht => ?_
  unfold ratio
  field_simp [(a.exact_save ht).ne_zero, (T.exact_fund (T.S.samples_subset ht)).ne_zero]
  ring

theorem b [FitTheory] [SingleTheory] [ThroughTheory] :
    T.S.Mark (T.M.R - T.tab) (fun t => (T.error t).b) := by
  have e t : (T.error t).b =
      ((T.x t).b - if T.lock then (T.bud t).readB else (T.s t).base.b) -
      ((T.x t).b - if T.lock then (T.s t).readLevel (T.lam t) (T.x t) else (T.s t).base.b) := by
    rw [T.error_eq, Vars.sub_b, Vars.add_b, show (T.rows t _).b = 0 from rfl, zero_add]
    rfl
  simp only [e]
  split
  · have g := a.funding.mul (.const (show Price 0 (2 : K)⁻¹ by zprice []))
    refine ((g.mono (by rarith [T.budget])).add a.ratio_error).neg.congr fun t ht => ?_
    rw [T.readB_eq ht, T.readLevel_eq (T.S.samples_subset ht)]
    ring
  · simp only [sub_self]
    exact .zero

end Audit
end Tour

/-! ## Report -/

namespace Tour

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [KIPTheory]
  [Through] [ThroughTheory] [FitTheory] [SingleTheory]
  [Echo.Rays.RowSeparation] [TubeTheory] [MomentTheory] [Kinematics]
  [RibbonTheory] [LeadingTheory] [LeadingWeb] [BowlTheory]
  [CoverTheory] [MoldTheory] [PayloadTheory] [VolleyTheory]

theorem concert (T : Tour) : T.Concert where
  rally := T.rally
  exactOut h _ ht := h.cloth_afRaw ht
  leadOut h _ ht j := h.cloth_out (T.S.samples_subset ht) j
  piece _ ht := T.concerto ht

theorem report_complete [QuadTheory] [Degree.PairTheory] [GenericTheory]
    (T : Tour) (f : T.Fit) : T.Report := by
  have c := T.concert
  have a := c.audit
  exact TunedRows.close ⟨a.nu.mono (by rarith [T.budget]), a.b, c.marks_geo f⟩
    (c.triplet f) (c.harm f)

end Tour

/-! ## Regularity for pin terms and tilt -/

namespace Sheets.Reg

omit [Loom]
variable [ArcTheory] {p e : ℝ} {s : K} {u : Sheets} (h : Sheets.Reg p e s u)
  (j : Fin 2) (ψ : K) (y : Y)
include h

private theorem p_flip (i : Fin 2) :
    pOp i (u j.rev (ψ + K.pi)) (yflip y) =
      s • ((![(1 : K), -1]) i • pOp i (u j ψ) y) := by
  let z : Y := Pi.single i 1
  let k : K := ![1, -1] i
  have r (t : K) : yflip (y + t • k • z) = yflip y + t • z := by
    funext a; fin_cases a <;> fin_cases i <;> simp [z, k, yflip]
    exact add_comm ..

  have d := hasDifZ_line_iff.mpr ((((h.web j).band ψ).softZ.hasDifZ y z).dir_smul k)
  have g : (fun t : K => u j.rev (ψ + K.pi) (yflip y + t • z)) =
      fun t => s • u j ψ (y + t • k • z) := by
    funext t; rw [← r t, h.flip j ψ]
  have b := hasDifZ_line_iff.mp (g ▸ d.const_smul s)
  unfold pOp
  rw [b.difZ, mul_smul_comm, mul_smul_comm]

theorem p_flip_zero :
    pOp 0 (u j.rev (ψ + K.pi)) (yflip y) = s • pOp 0 (u j ψ) y := by
  rw [h.p_flip]; simp

theorem p_flip_one :
    pOp 1 (u j.rev (ψ + K.pi)) (yflip y) = s • -pOp 1 (u j ψ) y := by
  rw [h.p_flip]; simp

theorem leadingPin [RibbonTheory] [ElemTheory] (hp : 0 ≤ p)
    {d : Chirps} (hd : Chirps.Reg p (fun j ψ => (d j ψ)⁻¹)) (R σ k) :
    Sheets.Reg p e s (fun j ψ => pinLead R σ (d j ψ) ψ k (u j ψ)) where
  web j := (h.web j).leadingPin hp (hd.ribbon j) ..
  flip j ψ y := by
    have f := hd.flip j ψ
    fin_cases k <;> simp [pinLead, f, h.p_flip_zero, h.p_flip_one, K.cos_add_pi, K.sin_add_pi, yOp,
      h.flip,
      show yflip y 1 = -y 1 from rfl, show yflip y 0 = y 0 from rfl, smul_comm s]

end Sheets.Reg

namespace Seat.Sturdy
variable {s : Seat} {M : Meter} (h : s.Sturdy M)

def lounge : Tour :=
  fixedTour h ⟨le_rfl, h.sat_ge.trans h.sat_le⟩ (lock := false)
    (.const 0) (.const 0) (fun _ _ => .zero) (fun _ _ => .zero) (fun _ _ => .zero)
    zero_lt_one (fun _ _ _ => Price.zero)

local notation "v" => s.venue M.r M.sat M.r

include h

theorem pc_pos (i) : 0 ≤ (v).pc i := by
  have hr : 0 ≤ M.r := by rarith [h.good.ledger]
  unfold Venue.pc Venue.pw
  split
  · exact hr
  · exact hr.trans (le_max_left ..)

def size (s : Seat) (i : Clr) : Chirps :=
  fun j => (s.bowl s.base i j).D

variable [Through] [CoverTheory] [Echo.Rays.RowSeparation]
  {i} (hi : s.Active i)
include hi

omit [Through] [CoverTheory] [Echo.Rays.RowSeparation] hi in
private theorem pool_eq (i j) :
    (h.lounge.car i).bowl j 0 = s.bowl s.base i j :=
  Bowl.ext rfl rfl (show ((s.base.f + 0) i j) = s.base.f i j by rw [add_zero])

theorem round (j ψ) :
    0 < size s i j ψ ∧ ExactPrice (M.r - (v).ec i) (size s i j ψ) := by
  rw [size, ←h.pool_eq]
  have g : h.lounge.On (h.lounge.car i) := .car hi
  exact g.scale_price zero_mem_delta j ψ

variable [ArcTheory] [ElemTheory]

theorem size_reg : Chirps.Reg ((v).pc i) (size s i) where
  ribbon j := by
    rw [size, ←h.pool_eq]
    have g : h.lounge.On (h.lounge.car i) := .car hi
    exact g.scale_ribbon zero_mem_delta j
  flip j ψ := by
    simp only [size, Bowl.D, Menu.bowl, (h.shape.f i).flip]

theorem inv_size_reg : Chirps.Reg ((v).pc i) (fun j ψ => (size s i j ψ)⁻¹) where
  ribbon j := ((h.size_reg hi).ribbon j).inv_of_exact (fun ψ => (h.round hi j ψ).2)
  flip j ψ := congrArg Inv.inv ((h.size_reg hi).flip j ψ)

omit hi

variable [RibbonTheory]

theorem tilt_reg (i) : Sheets.Reg ((v).pc i) ((v).ec i) (s.sign i) (s.tilt.u i) := by
  by_cases hi : s.Active i
  swap; · rw [h.tilt_off hi]; exact .zero
  have k := (h.shape.u i).leadingPin (h.pc_pos i) (h.inv_size_reg hi) |s.β i| (s.β i / |s.β i|)
  exact (((k 2).smul (s.w 1)).sub ((k 3).smul (s.w 0))).smul (s.ell * s.β i)

theorem tilt_fit : (v).Fit s.tilt := by
  have z : (v).Fit 0 := .zero
  exact { z with
    u := h.tilt_reg
    off := fun hi => ⟨rfl, rfl, h.tilt_off hi, rfl⟩ }

theorem tilt_pool : s.Pool M M.r M.primary s.tilt := by
  refine ⟨h.tilt_fit, fun e => ?_⟩
  have z : s.tilt = 0 := by
    refine Vars.ext rfl rfl ?_ rfl rfl rfl rfl
    funext i j ψ
    simp [Seat.tilt, (h.rest e).w]
  rw [z]
  exact .zero

variable [IntegrationTheory] [GenericTheory] [QuadTheory] [BowlTheory]
  [MoldTheory] [PayloadTheory]

omit [Through] [CoverTheory] [Echo.Rays.RowSeparation] in
theorem tilt_line (i j) :
    Price (M.D - M.fee M.r) (s.tilt.u i j) ∧ Stroll (M.D - M.fee M.r) (s.tilt.u i j) := by
  by_cases hi : s.Active i
  swap; · rw [h.tilt_off hi]; exact ⟨Price.zero, Stroll.const _⟩
  have k := h.lounge.tilt_trot j hi
  have e : s.tilt.u i j = fun ψ => (h.lounge.noteTilt i j 0 ψ).2.2 := by
    funext ψ
    rw [h.lounge.tilt_eq j hi zero_mem_delta]
    rfl
  rw [e]
  exact ⟨k.snd.snd.price _ zero_mem_delta, k.snd.snd.stroll zero_mem_delta⟩

theorem tilt_clear : M.Clear (M.D - M.toll M.r) s.tilt :=
  have t : M.Clear (M.D - M.fee M.r) s.tilt := {
    price := Vars.price_iff.mpr ⟨.zero, .zero, fun i j => (h.tilt_line i j).1,
      .zero, .zero, .zero, .zero⟩
    nu := .zero
    dm _ _ := Speed.zero
    df _ _ := Speed.zero
    du i j := ((h.tilt_reg i).web j).speed_of_stroll (h.tilt_line i j).2 }
  t.mono (by rarith [M.totals M.r])

end Seat.Sturdy

theorem trip [ArcTheory] [ElemTheory] [IntegrationTheory] [KIPTheory]
  [Through] [ThroughTheory] [FitTheory] [SingleTheory]
  [Echo.Rays.RowSeparation] [TubeTheory] [MomentTheory] [Kinematics]
  [RibbonTheory] [LeadingTheory] [LeadingWeb] [BowlTheory]
  [CoverTheory] [MoldTheory] [PayloadTheory] [VolleyTheory]
  [QuadTheory] [Degree.PairTheory] [GenericTheory] :
    TripTheory where
  report := Tour.report_complete
  tilt h := ⟨h.tilt_pool, h.tilt_clear⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.trip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
