module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortSway
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Encoding packet coordinates

Reflecting proof (ADS hcell). Prices and synthesis, culminating in `Seat.View`
at chart visits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Packets at an even-winding tune

Reflecting proof. Kinematics with the flip symmetry and a coarse
mass formula keeping the derivative correction as an error term.
-/

section
open ZoomCalc

open Pack
variable [Zoom]

/-- Amplitudes with specified bandwidths and reversal law. -/
structure PairWeb (p q s : ℝ) (a : Sheets) : Prop where
  web (j) : Web p q s (a j)
  twin (j : Fin 2) (ψ) : Twin 1 (a j ψ) (a j.rev (ψ+K.pi))

abbrev PairCut (p r e : ℝ) := PairWeb p (p-r) (p+r-2*e)

theorem PairWeb.cut_mono {p r e a} (h : PairCut p r e a) {q} (l : p ≤ q) :
    PairCut q r e a :=
  ⟨fun j => (h.web j).mono l (by linarith) (by linarith), h.twin⟩

/-- Flip-compatible coordinates for packets. -/
structure Dock (s : RayRow) (p r e : ℝ) (ℓ : K) (L : Line) (g : Chirps) : Prop where
  tune : TunedPair s p r e ℓ L g
  twin (j : Fin 2) (ψ) : g j.rev (ψ+K.pi) = g j ψ
  even (j) : IntK (integralZ circleZ (g j) / ℓ^2 / 2)

variable {s : RayRow} {p r e : ℝ} {ℓ : K} {L : Line} {g : Chirps} {a : Sheets} {b : Rad}

theorem Line.render_nil : L.render ℓ g 0 = 0 :=
  (L.renderLinear ℓ g).map_zero

theorem Line.recover_nil : L.recover ℓ g 0 = 0 :=
  (L.recoverLinear ℓ g).map_zero

section
variable [Kinematics]

namespace Dock

variable (h : Dock s p r e ℓ L g)
include h

theorem recover_flip (hb : Tube p s b) (j : Fin 2) (ψ y) :
    L.recover ℓ g (rflip b) j ψ y =
      L.recover ℓ g b j.rev (ψ+K.pi) (yflip y) := by
  have ph (x : K) (hx : IntK (x/2)) : KC.phase (K.pi*x) = 1 := by
    rw [show K.pi*x = (2*K.pi)*(x/2) by ring]
    exact hx.wave_eq_one
  have f := (h.tune j.rev).flip j hb
  rw [funext (h.twin j), ph _ (h.even _)] at f
  rw [Line.recover, Line.recover, f]
  exact one_mul _

theorem recover_pair (hb : Tube p s b) (hf : rflip b = b) :
    PairCut p r e (L.recover ℓ g b) where
  web j := (h.tune j).unpackOne_web j hb
  twin j ψ y := by rw [one_smul, ← h.recover_flip hb, hf]

theorem render_flip [TubeTheory] (ha : PairCut p r e a) :
    rflip (L.render ℓ g a) = L.render ℓ g a := by
  have t := h.tune.render_tube ha.web
  refine (h.tune.render_recover (t.rflip (h.tune 0).row)).symm.trans
    (congrArg (L.render ℓ g) ?_)
  funext j ψ y
  rw [h.recover_flip t, h.tune.recover_render ha.web, ha.twin j ψ y, one_smul]

end Dock

namespace TunedPair

variable (h : TunedPair s p r e ℓ L g)
include h

theorem price_render (ha : ∀ j, CutWeb p r e (a j)) {t} (hp : Price t a) :
    Price (t-100*p) (L.render ℓ g a) :=
  Price.sum (fun j _ => (h j).price_packOne j (ha j) (hp j))

theorem price_recover (hb : Tube p s b) {t} (hp : Price t b) :
    Price (t-100*p) (L.recover ℓ g b) :=
  fun j => (h j).price_unpackOne j hb hp

/-- Exact energy pairing in envelope variables. -/
theorem pair_energy [MomentTheory] (ha : ∀ j, CutWeb p r e (a j)) :
    kip2 (L.render ℓ g a) (mADens 1 (L.render ℓ g a)) =
      ℓ^2 • ∑ j, ∫ᶻ ψ, kip2 (a j ψ) (L.energy ℓ (g j) (a j) ψ) ∂circleZ := by
  have t := h.render_tube ha
  let c := mADens 1 (L.render ℓ g a)
  have tc : Tube p s c := MomentTheory.dens_laws.act_tube (h 0).row (.const 1) t
  have w (j) : CutWeb p r e (L.recover ℓ g c j) := (h j).unpackOne_web j tc
  have en (j) : L.recover ℓ g c j = L.energy ℓ (g j) (a j) := by
    have e' : L.unpackOne ℓ j (g j) (L.render ℓ g a) = a j :=
      congrFun (h.recover_render ha) j
    simpa only [Pi.one_apply, one_mul, e'] using! (h j).dens j 1 t
  change kip2 _ c = _
  rw [← h.render_recover tc, h.render_kip2 ha w]
  simp only [en]

end TunedPair

end

namespace Line

/-- Energy after removing the phase frequency. -/
def correction (L : Line) (ℓ : K) (u : Pattern KC) : Pattern KC :=
  L.β⁻¹ • (-KC.I) • (fun ψ y => difZ (fun x => u x y) ψ 1) +
    (|L.β| * ℓ)⁻¹ • (-KC.I) • (fun ψ y => difZ (u ψ) y (arr2 1 0))

theorem split_energy (hℓ : ℓ ≠ 0) (hb : L.β ≠ 0) (g₀ : K → K)
    (u : Pattern KC) (ψ) (f : K) (hf : g₀ ψ = L.β * f) :
    ℓ^2 • L.energy ℓ g₀ u ψ = f • u ψ + ℓ^2 • L.correction ℓ u ψ := by
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, energy, axle, correction, smul_add,
    hf, smul_eq_mul, ← add_assoc]
  rw [smul_smul (L.β⁻¹) (L.β * f / _), smul_smul]
  rw [show ℓ^2 * (L.β⁻¹ * (L.β * f / ℓ^2)) = f by field_simp]

theorem correct_estimate [RibbonTheory] (hb : ExactPrice 0 L.β) (hℓ : ExactPrice r ℓ)
    {u : Pattern KC} (hu : CutWeb p r e u) {t} (ht : Price t u) :
    CutWeb p r e (L.correction ℓ u) ∧ Price (t-p) (L.correction ℓ u) := by
  have hv : Price 0 (arr2 1 0 : Y) := by
    intro i; fin_cases i
    · exact Price.one
    · exact Price.zero
  unfold correction
  constructor
  · exact ((hu.deriv_ψ.const_smul (-KC.I)).const_smul L.β⁻¹).add
      (((hu.deriv_y (arr2 1 0)).const_smul (-KC.I)).const_smul (|L.β| * ℓ)⁻¹)
  · exact ((hb.inv.price.smul (Price.I.neg.smul (hu.price_deriv_ψ ht))).mono (by linarith)).add
      (((hb.abs.mul hℓ).inv.price.smul
        (Price.I.neg.smul (hu.price_deriv_y ht hv))).mono (by linarith))

end Line

variable [RibbonTheory] [IntegrationTheory] [GenericTheory]
variable [Kinematics] [MomentTheory]

/-- Mass leading term. -/
def bill (a : Sheets) (f : Chirps) : KC :=
  ∑ j, ∫ᶻ ψ, f j ψ • kip2 (a j ψ) (a j ψ) ∂circleZ

/-- Allow a sharper web width than used for packet correspondence. -/
theorem TunedPair.mass_error (h : TunedPair s p r e ℓ L g)
    {q} (hq : q ≤ p) (ha : ∀ j, CutWeb q r e (a j)) {t} (ht : Price t a)
    (f : Chirps) (hf : ∀ j ψ, g j ψ = L.β * f j ψ) :
    Price (2*t+4*e-3*q)
      (kip2 (L.render ℓ g a) (mADens 1 (L.render ℓ g a)) - bill a f) := by
  have hb := (h 0).valid.radius
  have hℓ := (h 0).scale
  rw [h.pair_energy (fun j => (ha j).mono hq (by linarith) (by linarith)),
    Finset.smul_sum, bill, ← Finset.sum_sub_distrib]
  refine Price.sum fun j _ => ?_
  rw [← integralZ_smul, ← integralZ_sub]
  have gEq ψ :
      ℓ^2 • kip2 (a j ψ) (L.energy ℓ (g j) (a j) ψ) -
          f j ψ • kip2 (a j ψ) (a j ψ) =
        ℓ^2 • kip2 (a j ψ) (L.correction ℓ (a j) ψ) := by
    rw [← kip2_real_right, Line.split_energy hℓ.ne_zero hb.ne_zero _ _ ψ _ (hf j ψ),
      kip2_add_right, kip2_real_right, kip2_real_right, add_sub_cancel_left]
  rw [funext gEq]
  obtain ⟨w, e'⟩ := Line.correct_estimate hb hℓ (ha j) (ht j)
  refine price_circleZ (((LiftsOn.const (ℓ^2)).smul ((ha j).kip2 w).lifts).restrict _) fun ψ _ => ?_
  exact ((hℓ.pow 2).price.smul (price_kip ((ha j).band ψ) (w.band ψ) (ht j ψ) (e' ψ))).mono
    (by push_cast; linarith)

omit [Kinematics] [MomentTheory] in
theorem price_bill (ha : ∀ j, CutWeb p r e (a j)) {t} (ht : Price t a)
    {f : Chirps} (hf : ∀ j, Lifts (f j)) (hp : Price (2*r-2*e) f) :
    Price (2*t+2*e-2*p) (bill a f) :=
  Price.sum fun j _ => price_circleZ (((hf j).smul ((ha j).kip2 (ha j)).lifts).restrict _)
    fun ψ _ => ((hp j ψ).smul (price_kip ((ha j).band ψ) ((ha j).band ψ)
        (ht j ψ) (ht j ψ))).mono (by linarith)

end

/-!
## Windows for packets

Reflecting proof: packing the amplitudes at stops in the cell chart.
Fixed visits; see separately for paths and liftability.
-/

open ZoomCalc

theorem Bowl.as_phys [Zoom] (a : Bowl) (u ψ) :
    a.phys u ψ = qPhys a.β (a.f ψ) (u ψ) := rfl

section
variable [Zoom]

theorem pos_exact_circle [GenericTheory] [IntegrationTheory]
    {p} {f : K → K} (l : Lifts f) (g : ∀ ψ, 0 < f ψ ∧ ExactPrice p (f ψ)) :
    0 < integralZ circleZ f ∧ ExactPrice p (integralZ circleZ f) := by
  have lb (q : ℝ) (hq : p < q) : mon q ≤ integralZ circleZ f := by
    rw [← circleZ_const (mon q)]
    exact integralZ_mono (LiftsOn.const _).integrableZ (l.restrict _).integrableZ
      fun ψ _ => (le_abs_self _).trans <|
        (((Price.mon q).high hq).abs_lt (g ψ).2.low).le.trans_eq (abs_of_pos (g ψ).1)
  refine ⟨(mon_pos _).trans_le (lb _ (lt_add_one _)),
    price_circleZ (l.restrict _) (fun ψ _ => (g ψ).2.price), ?_⟩
  rintro ⟨q, hq, a⟩
  obtain ⟨t, ht, ht'⟩ := exists_between hq
  exact ((a.high ht').abs_lt (ExactPrice.mon t).low).not_ge
    ((abs_of_pos (mon_pos _)).trans_le ((lb t ht).trans (le_abs_self _)))

theorem pos_exact_of_le {p} {a b : K}
    (h : 0 < a ∧ ExactPrice p a) (l : a ≤ b) (pb : Price p b) :
    0 < b ∧ ExactPrice p b :=
  ⟨h.1.trans_le l, pb, h.2.low.of_abs_le
    ((abs_of_pos h.1).trans_le (l.trans (le_abs_self _)))⟩

end

variable [Request] [Design] [Block] [Loom]

open Pack

/-! ## Carrier labels -/

theorem port_words (w : Word) : Harm w ∨ ∃ i, Stem.car i = w :=
  or_iff_not_imp_right.mpr not_exists.mp

theorem car_here (i) : Stem.car i i = 1 := Pi.single_eq_same ..

theorem car_hit {i j} (h : Stem.car i j ≠ 0) : j = i :=
  not_not.mp fun l => h (Pi.single_eq_of_ne l _)

theorem car_inj : Function.Injective Stem.car :=
  fun i j e => car_hit (by rw [← e, car_here]; exact one_ne_zero)

theorem port_car_short (i) : Short (Stem.car i) where
  int j := by
    rw [Stem.car, Pi.single_apply]
    split
    · exact .one
    · exact .zero
  bound j n := by
    rw [Stem.car, Pi.single_apply]
    split
    · simpa using Loom.L_large n
    · simpa using Loom.L_pos

theorem port_car_pure (C : Canopy) (i) : C.Pure (Stem.car i) :=
  fun _ _ h g => by rw [car_hit h, car_hit g]

theorem port_car_odd (i) : UnevenWord (Stem.car i) := by
  have a : ¬IntK ((1:K)/2) := fun h =>
    (IntK.zero.add_one_le h (by norm_num)).not_gt (by norm_num)
  simpa [UnevenWord, Stem.car, Pi.single_apply] using a

theorem port_car_positive {C : Canopy} {primary}
    (b : C.Basic primary) (i) : C.Positive (Stem.car i) ↔ C.Active i := by
  have k : Stem.car i i ≠ 0 := by rw [car_here]; exact one_ne_zero
  refine ⟨fun h => (h.1.uses k).2.1, fun h => ⟨⟨port_car_short _, i, k, h,
    fun j g => by rw [car_hit g]⟩, ?_⟩⟩
  simpa [Canopy.F, Stem.car, Pi.single_apply, ite_mul] using b.f_pos h 0

omit [Loom] in
theorem quiet_mass : waveMass 0 = 0 := by
  rw [waveMass, kip2_zero_left, KC.zero_re]

namespace Seat

private theorem carry_shape {C D : Canopy}
    (ef : C.flag = D.flag) (hw : ∀ w, C.Pure w → C.Positive w → D.Positive w)
    {sign : Word} {r sat p} {x}
    (h : (Venue.mk C sign r sat p).Shape x) :
    (Venue.mk D sign r sat p).Shape x :=
  { h with
    off hi := h.off (by
      simpa only [Canopy.Active, ef])
    geo hi := h.geo (by
      simpa only [Canopy.Pin, Canopy.Active, ef])
    shot nz :=
      let ⟨a, b, c, d⟩ := h.shot nz
      ⟨a, b, hw _ d c, by simpa only [Canopy.Pure, ef] using d⟩ }

theorem port_carry [WallTheory] {s s' : Seat} {primary r sat}
    (h : s.Sound primary r sat) (g : s'.Sound primary r sat)
    (es : s.sign = s'.sign) (ef : s.flag = s'.flag)
    (ew : s.wind s.base = s'.wind s'.base) (p) :
    (s.venue r sat p).Fit = (s'.venue r sat p).Fit := by
  unfold venue
  rw [es]
  funext x
  exact propext
    ⟨fun a => ⟨carry_shape ef (fun _ hp => (WallTheory.positive h g ef ew hp).mp) a.toShape,
        a.mean⟩,
     fun a => ⟨carry_shape ef.symm
        (fun _ hp => (WallTheory.positive g h ef.symm ew.symm hp).mp) a.toShape, a.mean⟩⟩

variable {s : Seat} {primary : Bool} {r sat p : ℝ} {z : Vars}

omit [Loom] [Block] in
theorem port_top : auxTop ≤ 1.00000001 := by unfold auxTop; price []

theorem roof_flag (s : Seat) (primary x) : (s.roof primary x).flag = s.flag := by
  cases primary <;> rfl

open Classical in
theorem waves_other (s : Seat) (x) {w} (hw : Harm w) :
    s.waves x w = s.packH x w := by
  simp only [waves, Pi.add_apply, Finset.sum_apply]
  rw [Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (hw i).symm _, add_zero]

theorem packH_nil (s : Seat) {x : Vars} {w} (e : x.harm w = 0) : s.packH x w = 0 := by
  rw [Menu.packH, s.ampH_zero e, Line.render_nil]

namespace Stop

variable (h : s.Stop primary r sat p z)
include h

theorem floor : 0.99999999 ≤ r :=
  le_trans (by price []) h.left

theorem top_r : r ≤ auxTop := h.aperture.trans h.top

theorem port_near [RibbonTheory] [ArcTheory] {a : Vars}
    (ga : (s.venue r sat p).Fit a) (pa : Price 100 a) :
    s.Stop primary r sat p (z+a) ∧
    ((s.venue r sat p).Normal primary z → (s.venue r sat p).Normal primary (z+a)) := by
  have g : (s.venue r sat p).Visit (z+a) := {
    toFit := h.visit.toFit.add ga
    small := h.visit.small.add (pa.high (by
      change 10^8 * (auxTop-r) < 100
      linarith [h.floor, port_top]))
    fsmall := h.visit.fsmall.add (pa.2.1.mono (by norm_num))
    flip_small i := by
      simp only [Vars.add_f, Pi.add_apply]
      rw [add_sub_add_comm]
      exact (h.visit.flip_small i).add (((pa.2.1 i 0).sub (pa.2.1 i 1)).mono (by norm_num))
    fder i j ψ := by
      have a' := (ga.f i).ribbon j
      have z' := (h.visit.f i).ribbon j
      change Price 0 (difZ (fun b => z.f i j b + a.f i j b) ψ 1)
      rw [((z'.hol ψ).atZ (.disc ..)).difZ_add ((a'.hol ψ).atZ (.disc ..))]
      exact (h.visit.fder i j ψ).add ((a'.price_deriv (pa.2.1 i j) ψ).mono
        (by linarith [(h.payload.cwidths i).2.2, port_top]))
  }
  exact ⟨⟨h.toSound, h.aperture, h.top, g⟩, fun n => ⟨g, fun hp =>
    (n.static hp).add (pa.2.1.mono
      (h.top_r.trans (port_top.trans (by norm_num))))⟩⟩

local notation "v" => s.venue r sat p
local notation "x" => s.atZ z
local notation "C" => s.roof primary x

theorem panorama : s.Opening primary r sat p z 1.1 :=
  ⟨h.top.trans (port_top.trans (by norm_num)), le_rfl, .inl rfl⟩

variable [WallTheory]

theorem walls : s.Walls primary r sat p z := WallTheory.walls h

omit [WallTheory] in
theorem harmonic_small : High (10^8*(auxTop-r)) (s.atZ z).harm := by
  change High _ (s.base.harm + z.harm)
  obtain ⟨t, l, a⟩ := h.payload.small
  rw [h.harm, zero_add]
  exact ⟨t, l, a.2.2.2.2.2.2⟩

omit [WallTheory] in
theorem pack_off {i} (hi : ¬s.Active i) : s.pack x i = 0 := by
  rw [pack, h.payload.off_amp hi, Line.render_nil]

omit [WallTheory] in
theorem energy_off {i} (hi : ¬s.Active i) : (x).energy i = 0 := by
  simp only [Vars.energy, show (x).m i = _ from (h.payload.add_shape.off hi).1,
    Pi.zero_apply]
  exact Finset.sum_eq_zero fun _ _ => integralZ_zero _

variable [PayloadTheory]

omit [WallTheory] in
theorem skin : s.Skin r sat p z := PayloadTheory.skin h.payload

omit [WallTheory] in
open Classical in
theorem waves_car (i) : s.waves x (Stem.car i) = s.pack x i := by
  have e : (x).harm (Stem.car i) = 0 :=
    not_not.mp fun nz => (h.skin.shape.shot nz).1 i rfl
  simp [waves, Finset.sum_apply, s.packH_nil e, Pi.single_apply, car_inj.eq_iff]

omit [WallTheory] in
theorem bowlH_shift (w ψ) :
    (s.bowlH x w).f (ψ+K.pi) = (s.bowlH x w).f ψ := by
  unfold Menu.bowlH
  dsimp only [Canopy.F, Menu.can]
  apply congrArg (_ * ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  have a := (h.skin.shape.f i).flip 0 ψ
  have b := (h.skin.shape.f i).flip 1 ψ
  change (x).f i 1 _ = _ at a
  change (x).f i 0 _ = _ at b
  rw [a, b, add_comm]

variable {q : ℝ} {i : Clr} {w : Word}
local notation "vq" => Venue.reset v q

theorem dock (g : s.Opening primary r sat p z q) (hi : s.Active i) :
    Dock ((C).row false (Stem.car i)) ((vq).pc i) r ((v).ec i) s.ell
      (s.line i) (s.g x i) where
  tune := h.walls.tuned g hi
  twin j ψ := by unfold Menu.g; rw [(h.skin.shape.f i).flip]
  even j := by rw [h.walls.wind]; exact h.wind_even i

theorem dockH (g : s.Opening primary r sat p z q)
    (hp : s.board.Positive w) (hu : s.board.Pure w) :
    Dock ((C).row false w) ((vq).pw w) r ((v).ew w) s.ell
      (s.lineH w) (s.gH x w) where
  tune := h.walls.tunedH g hp hu
  twin j ψ := by unfold Menu.gH; rw [h.bowlH_shift]
  even j := by
    rw [h.walls.windH hp hu, dotProduct, Finset.sum_div]
    refine Finset.sum_induction _ _ (fun _ _ => IntK.add) IntK.zero fun i _ => ?_
    rw [mul_div_right_comm]
    exact (h.wind_even i).mul (hp.1.1.int i)

omit [WallTheory] in
theorem pair_ampH (w) : PairCut ((v).pw w) r ((v).ew w) (s.ampH x w) where
  web := h.skin.ampH w
  twin j ψ := by
    simp only [Menu.ampH, Pi.smul_apply, Bowl.as_phys, h.bowlH_shift]
    exact (Twin.phys ((h.skin.shape.harm w).flip j ψ) _ _).csmul _

omit [WallTheory] in
theorem twin_naked (i) (j : Fin 2) (ψ) :
    Twin (s.sign i) (s.naked x i j ψ) (s.naked x i j.rev (ψ+K.pi)) := by
  simp only [Menu.naked, Bowl.as_phys, Menu.bowl, (h.skin.shape.f i).flip]
  exact Twin.phys ((h.skin.shape.u i).flip j ψ) _ _

omit [WallTheory] in
theorem packH_shot (nz : s.packH x w ≠ 0) :
    Harm w ∧ UnevenWord w ∧ s.board.Positive w ∧ s.board.Pure w :=
  h.skin.shape.shot (fun e => nz (s.packH_nil e))

omit [WallTheory] in
theorem stamp (nz : s.waves x w ≠ 0) : UnevenWord w ∧ s.board.Positive w ∧ s.board.Pure w := by
  rcases port_words w with hw|⟨i, rfl⟩
  · rw [s.waves_other _ hw] at nz
    exact (h.packH_shot nz).2
  rw [h.waves_car] at nz
  have hi : s.Active i := not_not.mp fun e => nz (h.pack_off e)
  exact ⟨port_car_odd _, (port_car_positive h.valid.basic _).mpr hi, port_car_pure _ _⟩

omit [WallTheory] [PayloadTheory] in
theorem bounds (g : s.Opening primary r sat p z q) (w) :
    r ≤ (vq).ew w ∧ (vq).ew w ≤ (vq).pw w ∧ (vq).pw w ≤ 1.1 := by
  have satle := h.sat_le.trans (port_top.trans (show _ ≤ 1.1 by norm_num))
  unfold Venue.ew Venue.pw
  split
  · exact ⟨le_rfl, h.aperture.trans g.ge, g.le⟩
  · exact ⟨h.sat_ge, le_max_right .., max_le g.le satle⟩

variable [BowlTheory]

omit [WallTheory] in
theorem naked (hi : s.Active i) (j) :
    CutWeb ((v).pc i) r ((v).ec i) (s.naked x i j) :=
  BowlTheory.phys_web (h.skin.bowl hi j) ((h.skin.shape.u i).web j)

section
variable [LinChangeTheory] [RibbonTheory]

theorem twin_tint (hi : s.Active i) (j : Fin 2) (ψ) :
    s.tint x i j.rev (ψ+K.pi) = (s.sign i) • s.tint x i j ψ := by
  have g : Twin (s.sign i) (s.naked s.base i j ψ) (s.naked s.base i j.rev (ψ+K.pi)) := by
    simp only [Menu.naked, Bowl.as_phys, Menu.bowl, (h.shape.f i).flip]
    exact Twin.phys ((h.shape.u i).flip j ψ) _ _
  have w := BowlTheory.phys_web (h.payload.base_staves.carriers hi j.rev)
    ((h.payload.base_shape.u i).web j.rev)
  have e : (if j.rev = 0 then 1 else s.sign i) =
      s.sign i * (if j = 0 then 1 else s.sign i) := by
    fin_cases j
    · exact (mul_one _).symm
    · exact ((sq _).symm.trans (h.sign_sq i)).symm
  unfold tint
  rw [(h.twin_naked i j ψ).kip g (h.sign_sq i) ((h.naked hi _).band _) (w.band _),
    e]
  dsimp only
  rw [mul_div_assoc, mul_smul]

theorem pair_amp (hi : s.Active i) :
    PairCut ((v).pc i) r ((v).ec i) (s.amp x i) where
  web := h.skin.amp i
  twin j ψ y := by
    simp only [amp, Pi.smul_apply, h.twin_naked i j ψ y, (h.skin.shape.m i).flip,
      h.twin_tint hi j ψ, one_smul]
    rw [smul_assoc, smul_comm (s.tint x i j ψ), smul_smul (s.sign i), ← sq,
      h.sign_sq, one_smul]

end

section
variable [MoldTheory]

section
omit [WallTheory] [BowlTheory]

omit [MoldTheory] in
theorem slice_mass (hi : s.Active i) (j ψ) :
    0 < (x).m i j ψ ∧ ExactPrice 0 ((x).m i j ψ) :=
  (h.skin.good hi j ψ).mass

omit [MoldTheory] in
theorem freq (hi : s.Active i) (j ψ) :
    0 < (x).f i j ψ ∧ ExactPrice (2*r-2*(v).ec i) ((x).f i j ψ) :=
  (h.skin.bowl hi j).freq ψ

theorem aligned (hi : s.Active i) (j ψ) :
    kip2 ((x).u i j ψ) ((x).u i j ψ) = 1 ∧
      kip2 (s.base.u i j ψ) ((x).u i j ψ) ≠ 0 :=
  (MoldTheory.shape (h.skin.good hi j ψ)).unit (h.unit hi j ψ)

theorem hue (hi : s.Active i) (j ψ) : (s.tint x i j ψ).abs = 1 := by
  rw [tint_eq, KC.abs_mul, h.payload.dye_abs, one_mul]
  exact (MoldTheory.shape (h.skin.good hi j ψ)).tone

end

omit [WallTheory] in
theorem amplitude_mass (hi : s.Active i) (j ψ) :
    (x).f i j ψ • kip2 (s.amp x i j ψ) (s.amp x i j ψ) =
      (x).m i j ψ • (1 : KC) := by
  rw [Seat.amp, kip2_real_left, kip2_real_right, kip2_smul_right, kip2_smul_left,
    ← mul_assoc, KC.mul_conj, ← KC.sq_abs, h.hue hi, one_pow, KC.ofK_one, one_mul]
  have hz := (((h.skin.shape.u i).web j).band ψ).softZ
  have hf := (h.freq hi j ψ).1
  have hb : s.β i ≠ 0 := (h.skin.bowl hi j).beta.ne_zero
  change _ • _ • _ • kip2 (qPhys (s.β i) ((x).f i j ψ) _) (qPhys (s.β i) ((x).f i j ψ) _) = _
  rw [kip2_qPhys hb hf hz hz, (h.aligned hi j ψ).1,
    smul_smul (K.sqrt _), ← sq, K.sq_sqrt (h.slice_mass hi j ψ).1.le, smul_comm,
    smul_inv_smul₀ hf.ne']

omit [WallTheory] in
theorem bill_pack (hi : s.Active i) :
    bill (s.amp x i) ((x).f i) = (x).energy i • (1 : KC) := by
  simp only [bill, h.amplitude_mass hi, Vars.energy, Finset.sum_smul, integralZ_smul_const]

variable [GenericTheory] [IntegrationTheory]

omit [WallTheory] [BowlTheory] [MoldTheory] in
theorem energy (hi : s.Active i) :
    0 < (x).energy i ∧ ExactPrice 0 ((x).energy i) := by
  have a (j) := pos_exact_circle ((h.skin.shape.m i).ribbon j).lifts (h.slice_mass hi j)
  exact pos_exact_of_le (a 0) (Finset.single_le_sum (fun j _ => (a j).1.le) (Finset.mem_univ _))
    (Price.sum fun j _ => (a j).2.price)

variable [Kinematics] [MomentTheory] [RibbonTheory]

theorem mass_approx (i) :
    Price 0.95 (waveMass (s.pack x i) - (x).energy i) := by
  by_cases hi : s.Active i
  · have a := (h.dock h.panorama hi).tune.mass_error
      (Venue.pc_mono h.panorama.ge i) (h.skin.amp i) (h.skin.price_amp i)
      ((x).f i) (fun _ _ => rfl)
    rw [h.bill_pack hi] at a
    have b := a.re.mono (show 0.95 ≤ _ by
      obtain ⟨l, _, g⟩ := h.payload.cwidths i
      linarith [h.floor, port_top])
    rw [KC.sub_re, KC.smul_re, KC.one_re, mul_one] at b
    exact b
  rw [h.pack_off hi, h.energy_off hi, quiet_mass, sub_self]
  exact Price.zero

theorem pack_mass (hi : s.Active i) :
    0 < waveMass (s.pack x i) ∧ ExactPrice 0 (waveMass (s.pack x i)) := by
  simpa only [add_sub_cancel] using
    pos_exact_add (h.energy hi) ((h.mass_approx i).high (by norm_num))

theorem cost (i) : 0 ≤ waveMass (s.pack x i) ∧ Price 0 (waveMass (s.pack x i)) := by
  by_cases hi : s.Active i
  · exact ⟨(h.pack_mass hi).1.le, (h.pack_mass hi).2.price⟩
  rw [h.pack_off hi, quiet_mass]
  exact ⟨le_rfl, Price.zero⟩

theorem view : s.View primary r sat p x where
  shape := h.skin.shape
  mass hi := h.slice_mass hi
  freq hi := h.freq hi
  unit hi j ψ := (h.aligned hi j ψ).1
  u_price := h.skin.u_price
  tint hi := h.skin.tint hi
  hue hi := h.hue hi
  wind := h.walls.wind
  amp := h.skin.amp
  price_amp := h.skin.price_amp
  ampH := h.skin.ampH
  price_ampH := h.skin.price_ampH
  deck := h.walls.board.1
  fits := h.walls.board.2
  positive w := by rw [h.walls.positive]
  freqH hp := h.walls.freqH hp
  windH hp := h.walls.windH hp
  waves_car := h.waves_car
  waves_harm hw := s.waves_other _ hw
  pure nz := (h.stamp nz).2.2
  mass_pack hi := h.pack_mass hi
  mass_approx := h.mass_approx

end

section

variable [Kinematics] [TubeTheory] [RibbonTheory] [LinChangeTheory]

theorem wave_stamp (g : s.Opening primary r sat p z q) (w) :
    Tube ((vq).pw w) ((C).row false w) (s.waves x w) ∧
    rflip (s.waves x w) = s.waves x w ∧ Price (-120) (s.waves x w) := by
  by_cases nz : s.waves x w = 0
  · rw [nz]; exact ⟨.zero, rfl, Price.zero⟩
  obtain ⟨_, hp, hu⟩ := h.stamp nz
  have l : -120 ≤ 0 - 100 * (vq).pw w := by linarith [(h.bounds g w).2.2]
  have m := Venue.pw_mono («v» := v) g.ge w
  rcases port_words w with hw|⟨i, rfl⟩
  · have d := h.dockH g hp hu
    have a := (h.pair_ampH w).cut_mono m
    have b := h.harmonic_small.price.mono (show 0 ≤ _ by linarith [h.top_r])
    rw [s.waves_other _ hw]
    exact ⟨d.tune.render_tube a.web, d.render_flip a,
      (d.tune.price_render a.web (h.skin.price_ampH w (b w))).mono l⟩
  · have hi := (port_car_positive h.valid.basic _).mp hp
    have d := h.dock g hi
    have a := (h.pair_amp hi).cut_mono m
    rw [h.waves_car]
    exact ⟨d.tune.render_tube a.web, d.render_flip a,
      (d.tune.price_render a.web (h.skin.price_amp i)).mono l⟩

theorem waves_fits (g : s.Opening primary r sat p z q) (l : Sheaf.Lifts (s.waves x)) :
    Sheaf.Fits C false q (s.waves x) where
  shot nz := by rw [h.walls.positive]; exact (h.stamp nz).2.1
  odd nz := (h.stamp nz).1
  flip w := (h.wave_stamp g w).2.1
  tube w t b hs := by
    refine ⟨_, 0, ?_, .zero, (add_zero _).symm⟩
    by_cases nz : s.waves x w = 0
    · rw [nz]; exact .zero
    apply (h.wave_stamp g w).1.mono
    unfold Venue.pw
    split
    · exact b
    next e => exact max_le b (((h.walls.board.2 t).mp (hs.resolve_left e)).2
      ((h.stamp nz).2.1.1.uses e).2.1)
  lifts := l

end

section
variable [GenericTheory] [IntegrationTheory] [Kinematics] [MomentTheory] [RibbonTheory]
omit [BowlTheory]

theorem mass_harm : ∃ t > (0:ℝ), ∀ w, Harm w → Price t (waveMass (s.waves x w)) := by
  obtain ⟨t, ht, a⟩ := h.harmonic_small
  refine ⟨t, by linarith [h.top_r], fun w hw => ?_⟩
  rw [s.waves_other _ hw]
  by_cases nz : s.packH x w = 0
  · rw [nz, quiet_mass]
    exact Price.zero
  obtain ⟨_, _, hp, hu⟩ := h.packH_shot nz
  have b := h.skin.bowlH hp hu
  have d := h.dockH h.panorama hp hu
  have ap := h.skin.price_ampH w (a w)
  have web := h.skin.ampH w
  obtain ⟨l, _, u⟩ := h.payload.widths w
  let f : Chirps := fun _ => (s.bowlH x w).f
  have g := (d.tune.mass_error (Venue.pw_mono h.panorama.ge _) web ap f
    (fun _ _ => rfl)).mono (show t ≤ _ by linarith [h.floor, h.top_r])
  have y := (price_bill (f := f) web ap (fun _ => b.ribbon.lifts)
    (fun _ ψ => (b.freq ψ).2.price)).mono (show t ≤ _ by linarith [h.top_r])
  have j := g.add y
  rw [sub_add_cancel] at j
  exact j.re

end

end Stop
end Seat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
