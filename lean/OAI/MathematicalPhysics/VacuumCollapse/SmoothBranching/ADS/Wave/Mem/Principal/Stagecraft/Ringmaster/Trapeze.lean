module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Stagecraft.Ringmaster.Rope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Linear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude

/-!
# Ordinary seats and families

Continuing Rope, we now check the remaining seat conditions: geometry,
frequency span (including the mixed phases), detuning, and threshold bounds.
This matches ordinary seats with chambers and in particular brings
in `LinearTheory` for inversion and its estimates. We also handle
variation in families, for the HeadJoint and HeadArc statements.

Key results include `Rig.accord`, `Rig.spaced`, `showcase`, `Hoop.tour`,
`Net.head`, and `provide` (`OrdinaryTheory`).

Reflecting proof (ADS §hcell).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Stagecraft.Ringmaster

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Use a common theory context throughout the implementation.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open ZoomCalc Ultra Pack Hart Classical
open scoped ComplexConjugate FastAdd

variable
  [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory] [Tied]
  [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [ModeTheory] [LinChangeTheory] [FourierTheory] [RibbonTheory]
open Reel (col tentAs ensemble tent)
open scoped ZoomCalc.KGrow

namespace Rig

variable (d : Rig)
variable {i j : Species} {a : Clr}

abbrev C := d.s.board
abbrev v := d.s.venue d.p.r d.p.sat d.p.r
abbrev m := d.p.meter

theorem plays (h : d.s.Active a) : d.T.Play a := (d.play _).mp h

theorem β_abs (a) : |d.s.β a| = 1 := by
  change |d.p.wire 1 Species.σ a| = 1
  unfold Reel.wire; split; exact abs_σ _; exact abs_one

theorem b (a) : d.C.b a = 1 := d.β_abs a

theorem flag_int (a) : IntK (d.s.flag a) := by
  change IntK (d.p.wire 0 Species.σ a)
  unfold Reel.wire Species.σ
  split
  · split; exact .neg .one; exact .one
  · exact .zero

theorem sign_sq (a) : (d.s.sign a) ^ 2 = 1 := by
  change (d.p.wire 1 Species.parity a) ^ 2 = 1
  unfold Reel.wire Species.parity; split_ifs <;> simp

theorem impact (h : d.T.Play a) : d.C.impact a = d.s.β a := by
  unfold Canopy.impact
  rw [d.b, one_mul, show d.C.flag a = _ from d.flag h, d.β h, Species.σ]
  split <;> norm_num

theorem abs_impact (a) : |d.C.impact a| = 1 := by
  rw [Canopy.impact, d.b, one_mul]
  split <;> simp

/-! ## Carrier scales and prices -/

theorem ok_base : d.p.BaseOK d.V := base_ok d.r d.g

theorem good : d.m.Good := meter_good d.r

theorem priceRange : 1 ≤ d.p.r ∧ d.p.r ≤ d.p.sat ∧ d.p.sat ≤ auxTop :=
  d.good.ord rfl

theorem apertures (a) : d.p.r ≤ d.v.ec a ∧ d.v.ec a ≤ auxTop ∧ d.v.pc a = d.v.ec a := by
  simp only [Venue.pc, Venue.ec, Venue.pw, Venue.ew, v, Seat.venue, max_eq_right d.r.sat_lo]
  split <;> price [d.priceRange]

theorem off (h : ¬ d.T.Play a) :
    d.s.base.m a = 0 ∧ d.s.base.f a = 0 ∧ d.s.base.u a = 0 ∧ d.s.base.nu a = 0 :=
  have e := (d.p.play_active _).not.mp h
  ⟨base_moff e, base_foff e, base_uoff e, base_nuoff e⟩

theorem mean_off (h : ¬ d.T.Play a) : d.p.meanFreq a = 0 :=
  wire_off ((d.p.play_active _).not.mp h) _ _

theorem mean (h : d.T.Play a) : d.p.meanFreq a = d.q.F a := by
  obtain ⟨_, e, rfl⟩ := d.used h
  rw [d.ok.F e]
  exact Reel.wire_col e _ _

theorem scaleF (h : d.T.Play a) :
    ExactPrice (2 * (d.p.r - d.v.ec a)) (d.q.F a) := by
  by_cases e : a = 0
  · subst a
    have s : d.p.used .sat := (Reel.active_col _).mp ((d.p.play_active _).mp h)
    have ts := s.resolve_left (not_not.mpr rfl)
    have freq : d.q.F 0 = d.p.freq .sat := d.ok.F (i := .sat) s
    have ec : d.v.ec 0 = d.p.sat := by
      unfold Venue.ec Venue.ew; rw [ite_eq_right (by simp [Stem.car])]; rfl
    rw [ec, Reel.sat, freq, Reel.freq, ite_eq_left rfl, Reel.ghost, ite_eq_right ts]
    kgrow [exact_val ts, Reel.rounded_price Species.sat]
  · have ec : d.v.ec a = d.p.r := by
      unfold Venue.ec Venue.ew
      rw [ite_eq_left (show Stem.car a 0 = 0 from Pi.single_eq_of_ne (Ne.symm e) _)]; rfl
    rw [ec]
    kgrow [d.std.F_live ⟨h, e⟩]

theorem freq_price (a) : Price (-3 * a₁) (d.p.meanFreq a) := by
  by_cases h : d.T.Play a
  · rw [d.mean h]
    exact (d.scaleF h).price.mono (by price [d.priceRange, d.apertures a])
  · rw [d.mean_off h]; exact .zero

theorem f (h : d.T.Play a) (ψ) :
    d.C.f a ψ = d.q.f a ψ / d.p.ell ^ 2 := by
  change (_ + _) / 2 / d.p.ell ^ 2 = _
  rw [d.layout.f h, d.layout.f h]; ring

theorem f_pos (h : d.T.Play a) (ψ) : 0 < d.C.f a ψ := by
  rw [d.f h]; exact div_pos (d.std.f_pos h ψ) (pow_pos d.r.ell_pos _)

theorem scales (h : d.T.Play a) (ψ) :
    ExactPrice (-2 * d.v.ec a) (d.C.f a ψ) := by
  rw [d.f h]
  kgrow [d.std.freq h ψ, d.r.ell_price, d.scaleF h]

theorem twin (a j) :
    d.s.base.m a j = d.s.base.m a 0 ∧ d.s.base.f a j = d.s.base.f a 0 ∧
    d.s.base.u a j = d.s.base.u a 0 := by
  by_cases h : d.T.Play a
  · simp only [d.layout.m h, d.layout.f h, d.layout.u h, and_self]
  · simp [(d.off h).1, (d.off h).2.1, (d.off h).2.2.1]

/-! ## Frequency span

We apply Hartree non-cancellation also to shots *mixing* the two
rulings; for the momentum span we flip the coefficients according
to their ruling.
-/

section Span
variable {w z : Word} (h : d.C.Shot w)
include h

theorem plays_of_ne (n : w a ≠ 0) : d.T.Play a := d.plays (h.uses n).2.1

omit h in
theorem span_le (w' a) : w' a * d.C.f a 0 ≲ₖ[haze] d.C.span w' := by
  have g : |w' a * d.C.f a 0| ≤ d.C.span w' :=
    Finset.single_le_sum (fun i _ => abs_nonneg (w' i * d.C.f i 0)) (Finset.mem_univ _)
  kgrow [g]

theorem span_ne : d.C.span w ≠ 0 := by
  obtain ⟨a, n, _⟩ := h.2
  kgrow [n, d.span_le w a, d.f_pos (d.plays_of_ne h n) 0]

omit h in
theorem compare (g : d.T.Play a) (ψ) : d.C.f a ψ ≐ₖ[haze] d.C.f a 0 := by
  rw [d.f g, d.f g]
  kgrow [d.std.freq g ψ, d.std.freq g 0]

variable (ez : ∀ a, |z a| = |w a|)
include ez

theorem label_small :
    Hart.Small Selection.params false (fun i => z (col i)) where
  int i :=
    (abs_eq_abs.mp (ez _)).elim (fun e => e.symm ▸ h.1.int _) (fun e => e.symm ▸ (h.1.int _).neg)
  bound i := by rw [ez]; exact (h.1.lt _).le.trans Troupe.String.cap.le
  off i hi := (hi (Finset.mem_univ _)).elim

theorem support (n : z a ≠ 0) : d.T.Play a :=
  d.plays_of_ne h (abs_ne_zero.mp ((ez a) ▸ abs_ne_zero.mpr n))

omit h ez in
theorem cast (g : d.T.Play (col i)) (ψ) :
    d.C.f (col i) ψ = (d.q.pair ()).f i ψ / d.p.ell ^ 2 := by
  have u := (Reel.active_col _).mp ((d.p.play_active _).mp g)
  rw [d.f g, Reel.tent_f _ u]; rfl

theorem cross_freq (ψ) :
    (d.q.pair ()).freq (fun i => z (col i)) ψ / d.p.ell ^ 2 = d.C.F z ψ := by
  unfold Canopy.F Pairing.freq
  rw [Finset.sum_div]
  apply Fintype.sum_of_injective col Reel.col_injective
  · intro a u
    by_cases n : z a = 0
    · rw [n, zero_mul]
    · obtain ⟨_, _, e⟩ := d.used (d.support h ez n)
      exact (u ⟨_, e⟩).elim
  · intro i
    by_cases n : z (col i) = 0
    · simp [n]
    · rw [d.cast (d.support h ez n), mul_div_assoc]

theorem gap_bound (a ψ) : z a * d.C.f a ψ ≲ₖ[haze] d.C.F z ψ := by
  by_cases n : z a = 0
  · rw [n, zero_mul]; exact .zero
  obtain ⟨i, _, rfl⟩ := d.used (d.support h ez n)
  rw [← d.cross_freq h ez, d.cast (d.support h ez n)]
  let coef := fun j => z (col j) * (d.q.pair ()).f j ψ
  have g : slipRoot * |coef i| ≤ |(d.q.pair ()).freq (fun j => z (col j)) ψ| :=
    (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => abs_nonneg (coef j)) (Finset.mem_univ _))
      slipRoot_pos.le).trans (Hart.Theory.laws.freq (d.std.allowed ()) (d.label_small h ez) ψ)
  unfold coef at g
  kgrow [g, slipRoot_pos, slipRoot_mist, mist_le_haze]

theorem span_cost (ψ) : d.C.F z ψ ≐ₖ[haze] d.C.span w := by
  constructor
  · apply KBound.sum
    intro a _
    by_cases n : z a = 0
    · rw [n, zero_mul]; exact .zero
    kgrow [d.compare (d.support h ez n) ψ, d.span_le w a, ez a]
  · apply KBound.sum
    intro a _
    by_cases n : w a = 0
    · rw [n, zero_mul, abs_zero]; exact .zero
    kgrow [d.compare (d.plays_of_ne h n) ψ, d.gap_bound h ez a ψ, ez a]

theorem span_price (ψ) : ExactPrice 0 (d.C.F z ψ / d.C.span w) := by
  kgrow [d.span_cost h ez ψ, d.span_ne h]

omit ez

theorem G_span (ψ) : ExactPrice 0 (d.C.G w ψ / d.C.span w) :=
  d.span_price h (z := fun a => w a * d.C.impact a)
    (fun a => by rw [abs_mul, d.abs_impact, mul_one]) ψ

theorem variation (ψ) : d.C.F w ψ - d.C.F w 0 ≲ₖ[haze] d.q.eps * d.C.span w := by
  unfold Canopy.F
  rw [← Finset.sum_sub_distrib]
  apply KBound.sum
  intro a _
  rw [← mul_sub]
  by_cases n : w a = 0
  · rw [n, zero_mul]; exact .zero
  have g := d.plays_of_ne h n
  have v : d.q.f a ψ - d.q.f a 0 ≲ₖ[haze] d.q.eps * d.q.F a := by
    rw [← sub_sub_sub_cancel_right _ _ (d.q.F a)]
    exact (d.std.f_dev g ψ).sub (d.std.f_dev g 0)
  have m := d.span_le w a
  rw [d.f g] at m
  rw [d.f g, d.f g, ← sub_div]
  kgrow [m, d.std.freq g 0, v]

theorem F_ratio (ψ) : 0 < d.C.F w ψ / d.C.F w 0 := by
  have b := d.span_cost h (fun a => rfl) 0
  have s : d.C.F w ψ / d.C.F w 0 - 1 ≺ₖ[haze] 1 := by
    have n : d.C.F w 0 ≠ 0 := by kgrow [b, d.span_ne h]
    rw [div_sub_one n]
    kgrow [d.variation h ψ, b, d.std.eps, n]
  kgrow [s]

end Span

/-! ## Shape, regularity, and bounds -/

theorem pc_lo (a) : 1 - a₀ ≤ d.v.pc a := by price [d.priceRange, d.apertures a]

theorem shape : d.v.Shape d.s.base where
  m a :=
    ⟨fun j => ((d.ok_base.band a).m j).mono (d.pc_lo a), fun j ψ => by
      by_cases h : d.T.Play a
      · rw [d.layout.m h, d.layout.m h]
        exact (d.std.m_slow h).half ψ
      · rw [(d.off h).1]; rfl⟩
  f a :=
    ⟨fun j => ((d.ok_base.band a).f j).mono (d.pc_lo a), fun j ψ => by
      by_cases h : d.T.Play a
      · rw [d.layout.f h, d.layout.f h]
        exact (d.std.f_slow h).half ψ
      · rw [(d.off h).2.1]; rfl⟩
  u a :=
    have w : 0 ≤ d.v.pc a - d.v.ec a := by rw [(d.apertures a).2.2, sub_self]
    ⟨fun j => ((d.ok_base.band a).u j).mono (d.pc_lo a) w w, fun j ψ y => by
      by_cases h : d.T.Play a
      · change _ = d.s.sign a • _
        rw [d.layout.u h, d.layout.u h, d.std.u_half h, d.layout.sign h]
        exact (d.std.centered h ψ y).2
      · simp [(d.off h).2.2.1]⟩
  off h := d.off ((d.play _).not.mp h)
  geo _ := rfl
  shot h := (h rfl).elim
  harm _ := ⟨fun _ => .zero, fun _ _ _ => (smul_zero _).symm⟩
  lifts _ := .const _

theorem wind : d.s.wind d.s.base = d.p.wind := by
  funext a
  have eq : integralZ circleZ (d.s.base.f a 0) = d.p.meanFreq a := d.ok_base.freq a 0
  change integralZ circleZ (fun ψ => d.s.β a * d.s.base.f a 0 ψ) / d.p.ell ^ 2 = _
  rw [integralZ_const_mul, eq]
  by_cases h : d.p.Active a
  · obtain ⟨_, e, rfl⟩ := h
    rw [d.β_col e, Reel.wind, Reel.meanFreq, Reel.wire_col e, Reel.wire_col e]
  · rw [Reel.wind, Reel.meanFreq, wire_off h, wire_off h, mul_zero, zero_div]

theorem wind_even (a) : IntK (d.s.wind d.s.base a / 2) := by
  rw [d.wind, Reel.wind]
  by_cases h : d.p.Active a
  · obtain ⟨_, e, rfl⟩ := h
    rw [Reel.wire_col e, mul_div_assoc, mul_div_assoc]
    exact (by unfold Species.σ; split; exact IntK.one.neg; exact .one : IntK _).mul
      (d.r.wind_freq e)
  · rw [wire_off h, zero_div]; exact .zero

theorem period (h : d.T.Play a) (ψ n) (hn : IntK n) :
    d.C.f a (ψ + K.pi * n) = d.C.f a ψ := by
  rw [d.f h, d.f h]
  congr 1
  have g := d.std.f_slow h
  rcases half_int_or hn with i | i
  · rw [show K.pi * n = 2 * K.pi * (n / 2) by ring, g.periodic ψ i]
  · rw [show K.pi * n = 2 * K.pi * ((n - 1) / 2) + K.pi by ring, ← add_assoc,
      g.half, g.periodic ψ i]

theorem w_price : Price (-d.p.height) d.s.w := by
  have g := d.r
  intro i
  fin_cases i
  · change Price _ (d.p.σ * d.p.w * d.p.s)
    kgrow [mass_unit g, g.tube, k_price g, sine_one g]
  · change Price _ (_ * 0 : K)
    rw [mul_zero]; exact .zero
  · change Price _ (d.p.σ * d.p.w * d.p.c)
    kgrow [mass_unit g, g.tube, k_price g, cosine_one g]

theorem offset_bound : d.p.offset d.V d.x ≲ₖ[haze] 1 :=
  (Tilt.lamp d.r d.g (.zero _)).fieldRoll.offset.val false zero_mem_delta 0

theorem b_price : Price 0 d.s.base.b := by
  rw [d.level_eq]
  have hp : Price 0 d.p.Λ := (Price.log _).neg
  kgrow [d.offset_bound, mass_unit d.r, hp]

theorem nu_price (a) : Price (-10) (d.s.base.nu a) := by
  by_cases h : d.T.Play a
  · rw [d.nu h 0, d.speed h]
    have g := d.std.toll h 0
    rw [show d.q.gap a = d.p.k from gap ..] at g
    have e := d.freq_price a
    rw [d.mean h] at e
    have : Price (-3 * a₁ + (-1 + a₀/2)) (d.q.f a 0 * d.q.h a 0) := by
      kgrow [e, g, d.std.freq h 0, d.r.k_price]
    exact this.mono (by price [])
  · rw [(d.off h).2.2.2]; exact .zero

theorem parity (a j ψ y) :
    d.s.base.u a j ψ (-y) = d.s.sign a • d.s.base.u a j ψ y := by
  by_cases h : d.T.Play a
  · rw [d.layout.u h, d.layout.sign h]
    let z := arr2 (y 0) (-y 1)
    have e : -y = arr2 (-z 0) (z 1) := by funext i; fin_cases i <;> rfl
    rw [e, (d.std.centered h ψ z).1]
    exact (d.std.centered h ψ y).2
  · simp [(d.off h).2.2.1]

theorem cap_size {M} {u : Orbital} (g : SchwartzCap haze M u) (y) :
    Cart.size (u y) ≲ₖ[haze] M := by
  simpa using g.bound 0 0 y 0 (fun i => i.elim0)

section
variable (cvr : d.p.Cloth d.W)
include cvr

theorem calm (a) : Reel.Calm d.s.base a 1 (d.p.size / d.p.k) (d.p.meanFreq a) :=
  base_calm d.r d.g (cloth_slides cvr) a

theorem lip (h : d.T.Play a) (φ ψ) :
    Price 0 ((d.C.f a φ - d.C.f a ψ) / (φ - ψ) / d.C.f a 0) := by
  by_cases n : φ = ψ
  · subst φ; rw [sub_self, zero_div, zero_div]; exact .zero
  rw [d.f h, d.f h, d.f h, ← sub_div]
  have b := (d.calm cvr a).f_sub 0 φ ψ
  rw [d.layout.f h, d.mean h] at b
  kgrow [b, d.std.freq h 0, size_one d.r, d.r.k_large]

theorem board : d.C.Valid false auxTop where
  basic := {
    flag_int := d.flag_int
    b_pos := fun _ => (d.b _).symm ▸ one_pos
    b_price := fun _ => by rw [d.b]; exact .one
    τ_price := fun _ => .zero
    chamber := fun _ _ => ⟨rfl, by rw [d.b, d.b]⟩
    f_pos := fun h => d.f_pos (d.plays h)
    f_period := fun h => d.period (d.plays h)
    f_ratio := fun h ψ => by
      kgrow [d.compare (d.plays h) ψ, d.f_pos (d.plays h) 0]
    f_lip := fun h => d.lip cvr (d.plays h)
    F_ratio := d.F_ratio
    F_span := fun h => d.span_price h (fun _ => rfl)
    G_span := d.G_span
    one_chamber := fun _ _ _ h g => (d.abs_flag (d.plays h)).trans (d.abs_flag (d.plays g)).symm
    f_const := by simp
    same_scale := by simp
    single := by simp
    τ_exact := by simp
    τ_apart := by simp }
  fits := {
    upper := fun {a} h => (d.scales (d.plays h) _).price.mono (by price [d.apertures a])
    lower := fun {a} h => (d.scales (d.plays h) _).inv.price.mono
      (by price [d.priceRange, d.apertures a]) }
  generic := by simp

theorem u_price : Price 0 d.s.base.u := by
  intro a j ψ y
  exact Cart.price_size.mp (haze_price (cap_size ((d.calm cvr a).u j ψ) y))

omit cvr in
theorem marks_price : Price 0 (d.s.flag, d.s.τ, d.s.β) := by
  refine Price.pair (fun a => ?_) (.pair (.zero) (fun a => ?_))
  · by_cases h : d.s.Active a
    · kgrow [d.abs_flag (d.plays h)]
    · have e : d.s.flag a = 0 := not_ne_iff.mp h
      rw [e]; exact .zero
  · kgrow [d.β_abs a]

theorem rough : Price (-10) (d.s.base, d.s.W, d.s.w) := by
  refine Price.pair (Vars.price_iff.mpr ?_) (.pair (cvr.edge.price.mono (by norm_num))
    (d.w_price.mono (by price [height_hi d.r])))
  refine ⟨?_, ?_, (d.u_price cvr).mono (by norm_num), d.nu_price,
    d.b_price.mono (by norm_num), .zero, .zero⟩
  · exact fun a j ψ => (haze_price ((d.calm cvr a).m j ψ)).mono (by norm_num)
  · intro a j ψ
    apply Price.mono (q := -10) (p := -3 * a₁)
    · kgrow [(d.calm cvr a).f j ψ, d.freq_price a]
    · price []

theorem sound : d.s.Sound false d.p.r d.p.sat where
  left := by price [d.r.r_lo]
  sat_ge := d.priceRange.2.1
  sat_le := d.priceRange.2.2
  ell_pos := d.r.ell_pos
  ell := d.r.ell_price
  scales _ h := d.scales (d.plays h) 0
  valid := d.board cvr
  beta h := d.impact (d.plays h)
  sign_sq := d.sign_sq
  pin_one := (d.pin _).mpr (d.T.pinned ())
  nosat := by simp
  central _ := rfl
  price := d.marks_price
  field := cvr.even
  shape := d.shape
  twin a :=
    have z := d.twin a 1
    ⟨z.1.symm, z.2.1.symm, z.2.2.symm⟩
  mass {a} h j ψ := by
    have g := d.plays h
    rw [d.layout.m g]
    exact ⟨d.std.m_pos g ψ, by kgrow [d.std.mass_local g ψ, d.T.ord rfl a]⟩
  unit h j ψ := by rw [d.layout.u (d.plays h)]; exact d.std.unit (d.plays h) ψ
  u := d.u_price cvr
  rough := d.rough cvr
  wind_even := d.wind_even
  geo := rfl
  harm := rfl

end

theorem price_dif {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {p : ℝ} {f : K → A} {ψ v} (h : HasDifZ f ψ 1 v)
    (g : ∀ φ, Price p ((φ - ψ)⁻¹ • (f φ - f ψ))) : Price p v := by
  obtain ⟨r, b⟩ := h p
  have m := b _ (Price.mon r) (mon_pos r).ne'
  rw [smul_eq_mul, mul_one] at m
  have n := g (ψ + mon r)
  rw [add_sub_cancel_left] at n
  simpa using n.sub m

theorem sig : d.m.sig ≤ d.p.inclination := by
  change min _ (d.p.r - d.p.height + d.p.inclination) - (d.p.r - d.p.height) ≤ _
  price []

theorem light_price : Price d.m.sig (d.p.size / d.p.k) :=
  ((size_price d.p).price.div (k_price d.r).low).mono (by price [height_lo d.r, d.sig])

section
variable (cvr : d.p.Cloth d.W)
include cvr

theorem change_f (a j φ ψ) :
    Price (d.m.sig - 3 * a₁) ((φ - ψ)⁻¹ • (d.s.base.f a j φ - d.s.base.f a j ψ)) := by
  rw [smul_eq_mul]
  kgrow [(d.calm cvr a).f_sub j φ ψ, d.light_price, d.freq_price a]

theorem change_u (a j φ ψ y) :
    Price d.m.sig ((φ - ψ)⁻¹ • (d.s.base.u a j φ y - d.s.base.u a j ψ y)) := by
  have k := cap_size ((d.calm cvr a).u_sub j φ ψ) y
  rw [Pi.sub_apply] at k
  apply Cart.price_size.mp
  rw [Cart.size_smul]
  kgrow [k, d.light_price]

omit cvr in
theorem tilt_price : Price (d.m.D - d.m.r) (d.s.w 0, d.s.w 1) := by
  apply Price.pair
  · have t : Price (-d.p.height + d.p.inclination) (d.p.σ * d.p.w * d.p.s) := by
      kgrow [mass_unit d.r, d.r.tube, k_price d.r, size_price d.p, sine_bound d.p]
    apply t.mono
    change min _ (d.p.r - d.p.height + d.p.inclination) - d.p.r ≤ _
    price []
  · change Price _ (_ * 0 : K)
    rw [mul_zero]; exact .zero

theorem sturdy : d.s.Sturdy d.m where
  toSound := d.sound cvr
  good := d.good
  rest := by intro h; cases h
  b := d.b_price
  axial := d.w_price _
  tilt := d.tilt_price
  edge := cvr.edge
  parity a := ⟨_, d.sign_sq a, d.parity a⟩
  slow a j ψ := by
    have b := d.ok_base.band a
    suffices Price (d.m.sig - 3 * a₁)
        (difZ (d.s.base.m a j) ψ 1, difZ (d.s.base.f a j) ψ 1,
          fun y => difZ (fun t => d.s.base.u a j t y) ψ 1) from
      this.mono (by rw [d.m.m_ord rfl]; price [])
    refine Price.pair ?_ (.pair ?_ (fun y => ?_))
    · apply price_dif (HolAt.hasDifZ ⟨_, (b.m j).hol ψ⟩ 1)
      intro φ
      change Price _ ((φ - ψ)⁻¹ * (d.s.base.m a j φ - d.s.base.m a j ψ))
      have z : Price d.m.sig ((φ - ψ)⁻¹ * (d.s.base.m a j φ - d.s.base.m a j ψ)) := by
        kgrow [(d.calm cvr a).m_sub j φ ψ, d.light_price]
      exact z.mono (by price [])
    · exact price_dif (HolAt.hasDifZ ⟨_, (b.f j).hol ψ⟩ 1) fun _ => d.change_f cvr ..
    · exact price_dif (HolAt.hasDifZ ⟨_, ((b.u j).ribbon y).hol ψ⟩ 1) fun φ =>
        (d.change_u cvr a j φ ψ y).mono (by price [])

theorem accord : d.q.Accord d.s d.m where
  toLayout := d.layout
  sturdy := d.sturdy cvr
  primary := rfl
  noise := by intro h; cases h
  eps := by
    change ExactPrice d.p.height d.p.k⁻¹
    simpa only [neg_neg] using (k_price d.r).inv
  nu := d.nu
  beat := d.beat
  speed _ := d.speed
  level _ := d.level
  relative _ := d.relative
  pace := pace d.r cvr
  picture h g := Angular.picture ⟨h, g⟩ d.r cvr

end

/-! ## Detuning -/

theorem half : d.s.halfBallast = d.p.σ / 2 :=
  congrArg (· / 2) d.ok_base.mass

theorem miss (h : d.T.Play a) (ψ) :
    d.s.miss a ψ = (d.q.income d.s a 0 ψ - d.s.rimLight ψ) / d.p.Λ := by
  unfold Seat.miss
  rw [d.nu h ψ, d.layout.f h, mul_div_cancel_left₀ _ (d.std.f_pos h ψ).ne', Camp.gain]
  exact congrArg (· / d.p.Λ)
    (show _ - d.s.rimLight ψ + _ = _ by ring)

theorem skewOrd : d.s.SkewOrd where
  ballast := by rw [d.half]; kgrow [mass_unit d.r]
  gap h ψ := by
    have g := d.plays h
    obtain ⟨i, hi, rfl⟩ := d.used g
    rw [d.half, d.miss g, d.income hi, d.light, fine, other]
    have r : (d.p.σ * (d.V ψ + d.p.finite d.x i ψ + d.p.Λ * ((1 - i.σ * d.p.j) / 2)) -
        d.p.σ * d.V ψ) / d.p.Λ - d.p.σ / 2 =
        d.p.σ * (d.p.finite d.x i ψ / d.p.Λ - i.σ * d.p.j / 2) := by
      field_simp [d.r.Λ_pos.ne']; ring
    rw [r]
    kgrow [mass_unit d.r, d.r.Λ_same, d.r.j_small, abs_σ i,
      (rates d.r d.valid).finite_bound i ψ, haze_logSize]
  span h := d.gap_bound h (fun _ => rfl)

theorem skew (cvr : d.p.Cloth d.W) : d.s.Skew false d.p.r where
  ord _ := ⟨d.r.r_lo, d.skewOrd⟩
  prim := by simp
  mass a _ := (d.calm cvr a).m 0
  w := d.w_price.mono (by simp [weaveScale]; price [d.r.r_lo, height_hi d.r])
  b := d.b_price
  W := cvr.edge.price
  field := cvr.rim

end Rig

/-! ## Spacing of the species

Assign descending frequencies by increasing color rank (satellite
first). To get the leap between square roots D, compare D to the
reciprocal target width A. Place a bell frequency below D for each color
but still far above every subsequent D. In particular the satellite
bell itself need only be a large fixed factor times the first ordinary D;
the last bell can be zero.

We also attend here to the reed data at the uniform state.
-/

section

local notation "S" => Hart.Theory.size

theorem limited : S ≲ₖ 1 := by
  obtain ⟨M, h⟩ := Hart.Theory.laws.size_std
  rw [show S = _ from h]
  exact KBound.real M

theorem large : 10 ^ 50 ≤ S :=
  (pow_le_pow_right₀ (by norm_num : (1 : K) ≤ 10) (show 50 ≤ 1000 by decide)).trans
    Hart.Theory.laws.size

theorem fourS : 4 ≤ S := le_trans (by norm_num) large

theorem oneS : 1 ≤ S := le_trans (by norm_num) fourS

theorem Spos : 0 < S := lt_of_lt_of_le one_pos oneS

def rank : Species → ℕ
  | .sat => 0
  | .narrow => 1
  | .broad => 2
  | .outer o => 3 + o.rank

theorem rank_col (i) : (col i).val = rank i := by
  have h (n : ℕ) (e : n < 8) : (Fin.ofNat Loom.nclr n).val = n :=
    (Fin.val_ofNat _ _).trans (Nat.mod_eq_of_lt (e.trans_le Loom.nclr_ge))
  rcases i with (_ | _ | ⟨_ | _, _ | _⟩ | _)
  · exact h 1 (by decide)
  · exact h 2 (by decide)
  · exact h 3 (by decide)
  · exact h 4 (by decide)
  · exact h 5 (by decide)
  · exact h 6 (by decide)
  · exact h 0 (by decide)

theorem last (i) : col i ≤ 6 := by
  change (col i).val ≤ (col (.outer (true, true))).val
  rw [rank_col, rank_col]
  rcases i with (_ | _ | ⟨_ | _, _ | _⟩ | _) <;> decide

namespace Rig
variable (d : Rig)
variable {i j : Species}

abbrev D (i) := K.sqrt (d.p.freq i)
abbrev A := Selection.kit.aim d.p.ghost

theorem Dpos (i) : 0 < d.D i := K.sqrt_pos.mpr (d.r.freq_pos i)

theorem Apos (i) : 0 < d.A i := by
  cases i with
  | narrow => exact slip_pos
  | broad => exact one_pos
  | sat => exact d.r.ghost_pos
  | outer o => exact mul_pos halo_pos (Selection.plain.scale_pos o)

theorem width_compare (i) : 1 / 2 ≤ d.D i * d.A i ∧ d.D i * d.A i ≤ 2 := by
  have e : Price 1 ((d.D i * d.A i) ^ 2 - 1) := by
    rw [mul_pow, D, K.sq_sqrt (d.r.freq_pos i).le, ← div_inv_eq_mul]
    exact d.r.freq_approx i
  have s : ((d.D i * d.A i) ^ 2 - 1) ≺ₖ (1 / 2 : K) := by
    kgrow [e]
  have t := s.lt
  rw [abs_of_pos (by norm_num : (0 : K) < 1 / 2), abs_lt] at t
  have hp := (mul_pos (d.Dpos i) (d.Apos i)).le
  constructor
  · rw [← sq_le_sq₀ (by norm_num : (0 : K) ≤ 1 / 2) hp]
    exact le_trans (by norm_num) (lt_sub_iff_add_lt.mp t.1).le
  · rw [← sq_le_sq₀ hp (by norm_num : (0 : K) ≤ 2)]
    exact (sub_lt_iff_lt_add.mp t.2).le.trans (by norm_num)

theorem leap {x y : K} (p : 0 < y) (h : x ≺ₖ y) : S ^ 100 * x ≤ y := by
  have t : S ^ 100 * x ≺ₖ y := by kgrow [h, limited]
  exact (le_abs_self _).trans ((t.lt.trans_eq (abs_of_pos p)).le)

theorem A_separation (h : col i < col j) :
    S ^ 100 * d.A i ≤ d.A j := by
  have ghost : d.p.ghost ≺ₖ slip := by
    have e : 0 < satGap := by unfold satGap; price []
    kgrow [(ghost_price d.r).1, slip_price, e]
  have halo' (o) : 1 ≺ₖ halo * Selection.kit.α o := by
    kgrow [halo_mist, Selection.plain.scale o]
  rw [Fin.lt_def, rank_col, rank_col] at h
  cases i <;> cases j <;> simp only [rank] at h <;> try omega
  · exact leap one_pos slip_tiny
  · exact leap (d.Apos _) (slip_tiny.trans (halo' _))
  · exact leap (d.Apos _) (halo' _)
  · next o v =>
      change S ^ 100 * (halo * _) ≤ halo * _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (Hart.Theory.laws.margin (by omega)) halo_pos.le
  · exact leap slip_pos ghost
  · exact leap one_pos (ghost.trans slip_tiny)
  · exact leap (d.Apos _) (ghost.trans (slip_tiny.trans (halo' _)))

theorem D_separation (h : col i < col j) : S ^ 60 * d.D j ≤ d.D i := by
  have k : 4 * (S ^ 60 * d.D j * d.A i) ≤ 2 :=
    calc
      _ = d.D j * (4 * S ^ 60 * d.A i) := by ring
      _ ≤ d.D j * (S ^ 100 * d.A i) := by
        apply mul_le_mul_of_nonneg_left _ (d.Dpos j).le
        apply mul_le_mul_of_nonneg_right _ (d.Apos i).le
        calc
          _ ≤ S * S ^ 60 := mul_le_mul_of_nonneg_right fourS (pow_nonneg Spos.le _)
          _ = S ^ 61 := (pow_succ' _ _).symm
          _ ≤ _ := pow_le_pow_right₀ oneS (by decide)
      _ ≤ d.D j * d.A j := mul_le_mul_of_nonneg_left (d.A_separation h) (d.Dpos j).le
      _ ≤ _ := (d.width_compare j).2
  apply le_of_mul_le_mul_right _ (d.Apos i)
  apply le_trans _ (d.width_compare i).1
  exact ((le_div_iff₀' (by norm_num : (0 : K) < 4)).mpr k).trans (by norm_num)

theorem D_anti (h : col i ≤ col j) : d.D j ≤ d.D i := by
  rcases h.eq_or_lt with h | h
  · rw [Reel.col_injective h]
  · exact (le_mul_of_one_le_left (d.Dpos j).le (one_le_pow₀ oneS)).trans (d.D_separation h)

theorem D_round (h : activeOrd i) : K.sqrt (Reel.rounded i) = d.D i := by
  have : i ≠ .sat := fun e => (col_ne i).mpr h (by rw [e]; rfl)
  rw [D, Reel.freq, ite_eq_right this]

abbrev bell (i) := |Reel.table (col i)|

theorem bell0 : bell .sat = S ^ 40 * d.D .narrow := by
  have n : col Species.sat ≠ 6 := fun e =>
    Species.noConfusion (Reel.col_injective (show _ = col (.outer (true, true)) from e))
  rw [bell, Reel.table, ite_eq_right n, ite_eq_left (show col Species.sat = 0 from rfl),
    d.D_round (narrow_active _),
    abs_of_pos (mul_pos (pow_pos Spos _) (d.Dpos _))]

theorem bell_main (n : col i ≠ 0) (e : col i ≠ 6) :
    bell i = d.D i / S ^ 20 := by
  rw [bell, Reel.table, ite_eq_right e, ite_eq_right n, Reel.shade_col, d.D_round ((col_ne _).mp n),
      abs_of_pos (div_pos (d.Dpos _) (pow_pos Spos _))]

theorem bell_small (i) : bell i * S ^ 20 ≤ d.D i := by
  by_cases n : col i = 0
  · have e : i = .sat := Reel.col_injective n
    rw [e, d.bell0, mul_right_comm, ← pow_add]
    apply d.D_separation
    rw [Fin.lt_def, rank_col, rank_col]; decide
  by_cases e : col i = 6
  · rw [bell, Reel.table, ite_eq_left e, abs_zero, zero_mul]; exact (d.Dpos i).le
  rw [d.bell_main n e, div_mul_cancel₀ _ (pow_pos Spos _).ne']

theorem bell_fast (h : col i < col j) : S ^ 20 * d.D j ≤ bell i := by
  by_cases n : col i = 0
  · have e : i = .sat := Reel.col_injective n
    rw [e] at h ⊢
    rw [Fin.lt_def, rank_col] at h
    rw [d.bell0]
    exact mul_le_mul (pow_le_pow_right₀ oneS (by decide))
      (d.D_anti (by rw [Fin.le_def, rank_col]; exact h))
      (d.Dpos _).le (pow_nonneg Spos.le _)
  rw [d.bell_main n (h.trans_le (last j)).ne, le_div_iff₀ (pow_pos Spos _),
    mul_right_comm, ← pow_add]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ oneS (by decide))
    (d.Dpos _).le).trans (d.D_separation h)

theorem tameD (n : activeOrd i) : d.D i ≐ₖ[haze] 1 := by
  unfold D; kgrow [d.r.freq_pos i, freq_unit d.r n]

include d in
theorem bell_soft (i) : Reel.table (col i) ≲ₖ[haze] 1 := by
  by_cases n : col i = 0
  · rw [show i = .sat from Reel.col_injective n]
    have h := d.bell0
    unfold bell at h
    kgrow [h, limited, d.tameD (narrow_active _)]
  have h := d.bell_small i
  unfold bell at h
  kgrow [h, d.tameD ((col_ne _).mp n), oneS]

theorem reedD (h : d.p.used i) : d.p.reed.D (col i) = d.D i :=
  congrArg K.sqrt (Reel.wire_col h _ _)

theorem reedU (h : d.p.used i) : d.p.reed.u (col i) = d.p.U 0 i 0 :=
  Reel.wire_col h 0 (fun j => d.p.U 0 j 0)

theorem uniform :
    Allowed Selection.params false (d.p.pair 0) ∧ (∀ i y, (d.p.U 0 i 0 y).im = 0) := by
  unfold Reel.U; rw [pair_zero]
  obtain ⟨_, _, e⟩ := Hart.Theory.laws.uniform
  obtain ⟨a, b⟩ := e _ (tuned d.r) _ d.r.tune
  exact ⟨a, b.real⟩

theorem branch0 : BranchOK false (d.p.pair 0) (d.p.U 0) :=
  (Hart.Theory.laws.regular d.uniform.1).branch

theorem real_le_size (x : KC) (h : x.im = 0) : x.abs ≤ Cart.size x := by
  have e : x = KC.ofK x.re := by ext <;> simp [h]
  have g : x.abs = |x.re| := by nth_rw 1 [e]; exact KC.abs_ofK _
  rw [g]
  exact (Cart.size_le_iff.mp (le_refl (Cart.size x))).2 false

theorem factor (a k) : d.p.reed.factor a k ≐ₖ 1 := by
  have h := mass_unit d.r
  change d.p.σ * arr4 1 1 1.5 1.5 k ≐ₖ 1
  fin_cases k <;> simp <;> kgrow [h]

theorem spaced : d.p.reed.Spaced d.C Reel.table where
  large := large
  freq {a} h := by
    refine ⟨(d.freq_price a).mono (by price []), ?_⟩
    change Low 0 (d.p.meanFreq a)
    rw [d.mean (d.plays h)]
    kgrow [d.std.F_lo (d.plays h)]
  factor _ := d.factor _
  band h := by
    obtain ⟨i, hi, rfl⟩ := d.used (d.plays h)
    rw [d.reedU hi]
    exact (d.branch0.tame i (Finset.mem_univ _) 0).band
  unit h := by
    obtain ⟨i, hi, rfl⟩ := d.used (d.plays h)
    rw [d.reedU hi]
    exact (d.branch0.station i (Finset.mem_univ _) 0).1
  bound h y := by
    obtain ⟨i, hi, rfl⟩ := d.used (d.plays h)
    rw [d.reedU hi]
    exact (mul_le_mul_of_nonneg_left (real_le_size _ (d.uniform.2 i y)) (by positivity)).trans
      (Hart.Theory.laws.size_branch d.uniform.1 (Finset.mem_univ i) 0 y)
  soft h := by obtain ⟨i, _, rfl⟩ := d.used (d.plays h); exact d.bell_soft i
  slow h g _ le := by
    obtain ⟨i, hi, rfl⟩ := d.used (d.plays h)
    obtain ⟨j, _, rfl⟩ := d.used (d.plays g)
    change _ ≤ (S ^ 20)⁻¹
    rw [d.reedD hi, abs_div, abs_of_pos (d.Dpos i), div_le_iff₀ (d.Dpos i),
        ← div_eq_inv_mul, le_div_iff₀ (pow_pos Spos _)]
    exact (d.bell_small j).trans (d.D_anti le)
  fast h g _ lt := by
    obtain ⟨i, hi, rfl⟩ := d.used (d.plays h)
    obtain ⟨j, _, rfl⟩ := d.used (d.plays g)
    rw [d.reedD hi, abs_div, abs_of_pos (d.Dpos i), le_div_iff₀ (d.Dpos i)]
    exact d.bell_fast lt
  limited := limited
  few {a} h := by
    have len : (↑(Finset.Iic (6 : Clr)) : Set Clr).ncard = 7 := by
      rw [Set.ncard_coe_finset, Fin.card_Iic]
      exact congrArg (· + 1) (rank_col (.outer (true, true)))
    rw [← len]
    refine Set.ncard_le_ncard ?_
    intro j e
    have n : d.C.flag j ≠ 0 :=
      abs_ne_zero.mp (show |d.C.flag j| ≠ 0 from
        (show |d.C.flag a| = |d.C.flag j| from e) ▸ abs_ne_zero.mpr h)
    obtain ⟨i, _, rfl⟩ := d.used (d.plays n)
    exact Finset.mem_Iic.mpr (last i)

end Rig

end

/-! ## Ordinary seats and heads -/

variable [LinearTheory]

theorem seat_accord {p : Reel} {W} (r : p.Reach) (g : p.Cloth W) (frm χ b)
    (e : p.debut = b) : (p.tentAs (p.light W) b).Accord (p.seat W frm χ) p.meter := by
  subst b
  exact Rig.accord ⟨p, W, frm, χ, r, g.light⟩ g

theorem licensed {p : Reel} {W} (r : p.Reach) (g : p.Cloth W) (frm χ b)
    (e : p.debut = b) : (p.tentAs (p.light W) b).Licensed (p.seat W frm χ) p.meter :=
  ⟨seat_accord r g _ _ _ e, 0, LinearTheory.zero_static (Or.inl rfl)⟩

theorem showcase {p : Reel} {W} (r : p.Reach) (g : p.Cloth W) (frm χ) :
    p.Showcase W frm χ :=
  let d : Rig := ⟨p, W, frm, χ, r, g.light⟩
  ⟨d.accord g, LinearTheory.head (licensed r g frm χ _ rfl), d.skew g, d.wind, d.calm g, d.spaced⟩

/-! ## Analytic variation

Use the loop on its native scale for field and base arcs.
Then shrink by `mon M.H` to run the leading inverse along
arcs with small coefficient variation. For the step condition
on frequency *derivatives*, use finite difference bounds in
longitude before taking their analytic variation.
-/

structure Hoop where
  p : K → Reel
  W : K → KS2 → K
  frm : K → KS3
  χ : K → Word
  h : Reel.Loop p W

namespace Hoop
variable (d : Hoop)

abbrev V t := (d.p t).light (d.W t)
abbrev x t := (d.p t).base (d.V t)
abbrev b := (d.p 0).debut
abbrev M := (d.p 0).meter
def cut t := mon d.M.H * t
abbrev s t := (d.p (d.cut t)).seat (d.W (d.cut t)) (d.frm t) (d.χ t)
abbrev q t := (d.p (d.cut t)).tentAs (d.V (d.cut t)) d.b

variable {t : K}

theorem sweep : Reel.Sweep 0 d.p := d.h.toSweep

theorem mass_price (ht : t ∈ delta) : ExactPrice 0 (d.p t).σ := by
  kgrow [mass_unit (d.h.reach t ht)]

theorem walk : Walk 0 d.p d.V where
  toSweep := d.sweep
  canvas _ h := (d.h.cloth _ h).light
  field ψ := fog0
    ((d.h.band ψ .zero).div d.h.σ.arc
      (fun _ ht => (d.mass_price ht).price) (d.mass_price zero_mem_delta).low)
    (fun _ h => by rw [Cart.size_k]; exact ((d.h.cloth _ h).light.size _).abs)

theorem active (ht : t ∈ delta) : (d.p t).Active = (d.p 0).Active := by
  unfold Reel.Active Reel.used
  rw [d.h.ts t ht]

theorem wire (ht : t ∈ delta) {X : Type} (off : X) (f) :
    (d.p t).wire off f = (d.p 0).wire off f := by
  funext a
  simp only [Reel.wire, d.active ht]

theorem debut (ht : t ∈ delta) : (d.p t).debut = d.b := by
  simp only [b, Reel.debut, d.h.ts t ht]

theorem wire_arc {X : Type} [Arcs X] (off : X) (a : Arc fun _ => off)
    {f : K → Species → X} (g : ∀ i, Arc fun t => f t i) :
    Arc fun t => (d.p t).wire off (f t) := by
  suffices Arc (fun t => (d.p 0).wire off (f t)) from this.congr fun t ht => (d.wire ht _ _).symm
  intro k
  unfold Reel.wire
  by_cases e : (d.p 0).Active k
  · simpa only [ite_eq_left e] using g (Reel.shade k)
  · simpa only [ite_eq_right e] using a

theorem level : Arc fun t => (d.x t).b := by
  have n : Arc (fun t => (d.p t).σ * (d.p t).Λ / 2) := by
    simp only [div_eq_mul_inv]
    exact (d.h.σ.arc.mul (sweep_Λ d.sweep).arc).mul (.const _)
  exact (d.walk.base.level.arc.add n).congr fun _ _ => sub_add_cancel ..

theorem base : Arc d.x := by
  have l := d.walk.lamp .rfl
  refine Vars.arc_iff.mpr ⟨?_, ?_, ?_, ?_, d.level, fun _ _ => .const _, fun _ _ _ _ => .const _⟩
  · exact d.wire_arc 0 (fun _ _ => .const _) (f := fun t i _ => m0 (d.p t) (d.V t) i)
      (fun i _ ψ => (dial_fog (l.m i).toGem ψ).arc)
  · exact d.wire_arc 0 (fun _ _ => .const _) (f := fun t i _ => f0 (d.p t) (d.V t) i)
      (fun i _ ψ => (dial_fog (l.f i).toGem ψ).arc)
  · exact d.wire_arc 0 (fun _ _ _ => .const _) (f := fun t i _ => u0 (d.p t) (d.V t) i)
      (fun i _ ψ y => (dial_fog (f := fun t ψ => u0 (d.p t) (d.V t) i ψ y)
        ((l.u i).eval y) ψ).arc)
  · exact d.wire_arc 0 (.const _) (f := fun t i => nu0 (d.p t) (d.V t) i)
      (fun i => (dial_token_fog (l.nu i).toGem).arc)

theorem spin : Arc fun t => (d.p t).spin := by
  intro i
  have b := d.h.σ.arc.mul d.h.w.arc
  fin_cases i
  · exact b.mul d.h.s.arc
  · exact b.mul (.const _)
  · exact b.mul d.h.c.arc

theorem cut_arc : Arc d.cut := .mul (.const _) .id

theorem cut0 : d.cut 0 = 0 := mul_zero _

theorem cut_price (ht : t ∈ delta) : Price d.M.H (d.cut t) := by
  unfold cut
  kgrow [show High 0 t from ht]

theorem range : Set.MapsTo d.cut delta delta :=
  fun _ ht => (d.cut_price ht).high d.M.H_pos

/-- Temporary rig; the estimates here ignore frame and phases. -/
def model (t) (ht : t ∈ delta) : Rig :=
  ⟨d.p t, d.W t, d.frm t, d.χ t, d.h.reach t ht, (d.h.cloth t ht).light⟩

abbrev fee : ℝ := -3 * a₁

theorem m_price (ht : t ∈ delta) : Price fee (d.x t).m :=
  fun a j ψ => (haze_price (((d.model t ht).calm (d.h.cloth t ht) a).m j ψ)).mono (by price [])

theorem f_price (ht : t ∈ delta) : Price fee (d.x t).f := by
  let r := d.model t ht
  intro a j ψ
  change Price fee (r.s.base.f a j ψ)
  kgrow [(r.calm (d.h.cloth t ht) a).f j ψ, r.freq_price a]

theorem u_price (ht : t ∈ delta) : Price fee (d.x t).u :=
  ((d.model t ht).u_price (d.h.cloth t ht)).mono (by price [])

abbrev diff (a j φ ψ t) :=
  (φ - ψ)⁻¹ • ((d.x t).f a j φ - (d.x t).f a j ψ)

theorem diff_price (ht : t ∈ delta) (a j φ ψ) : Price fee (d.diff a j φ ψ t) :=
  let r := d.model t ht
  (r.change_f (d.h.cloth t ht) a j φ ψ).mono (by price [r.good.ledger])

abbrev step := d.M.a * c 16

theorem gain {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → A} (ht : t ∈ delta) (a : Arc f) (p : ∀ v ∈ delta, Price fee (f v)) :
    Price d.step (f (d.cut t) - f (d.cut 0)) :=
  have q : Price d.M.H (d.cut t - d.cut 0) := by rw [d.cut0, sub_zero]; exact d.cut_price ht
  (a.price_sub p (d.range ht) (d.range zero_mem_delta) q).mono (by price [d.M.a_cost])

theorem pace (ht : t ∈ delta) : Price d.step ((d.s t).pace (d.s 0)) := by
  obtain ⟨m, f, u, -⟩ := Vars.arc_iff.mp d.base
  refine Price.pair (Price.zero.sub Price.zero) (.pair ?_ (.pair ?_ (.pair ?_ ?_)))
  · exact fun a j ψ => d.gain ht (m a j ψ) (fun _ h => d.m_price h a j ψ)
  · exact fun a j ψ => d.gain ht (f a j ψ) (fun _ h => d.f_price h a j ψ)
  · exact fun a j ψ y => d.gain ht (u a j ψ y) (fun _ h => d.u_price h a j ψ y)
  · intro a j ψ
    have has v (h : v ∈ delta) :
        HasDifZ ((d.s v).base.f a j) ψ 1 (difZ ((d.s v).base.f a j) ψ 1) :=
      HolAt.hasDifZ ⟨_, (((d.model _ (d.range h)).ok_base.band a).f j).hol ψ⟩ _
    apply Rig.price_dif ((has t ht).sub (has 0 zero_mem_delta))
    intro φ
    rw [sub_sub_sub_comm, smul_sub]
    have arc : Arc (d.diff a j φ ψ) := .smul (.const _) ((f a j φ).sub (f a j ψ))
    exact d.gain ht arc (fun _ h => d.diff_price h ..)

theorem wind (ht : t ∈ delta) : (d.s t).wind (d.s t).base = (d.p 0).wind := by
  have u := d.range ht
  have z : (d.s t).wind (d.s t).base = (d.p (d.cut t)).wind :=
    Rig.wind ⟨_, _, _, _, d.h.reach _ u, (d.h.cloth _ u).light⟩
  have f (i) : (d.p (d.cut t)).freq i = (d.p 0).freq i := by
    simp only [Reel.freq, Reel.ghost, d.h.ts _ u]
  rw [z, Reel.wind, d.wire u, Reel.wind]
  simp only [f, d.h.ell _ u]

theorem tour : Camp.Tour d.q d.s d.M where
  license t ht := by
    have u := d.range ht
    unfold M
    rw [← sweep_meter d.sweep _ u]
    exact licensed (d.h.reach _ u) (d.h.cloth _ u) _ _ d.b (d.debut u)
  picture h := (scale d.M h).picture d.walk d.b
  fixed t ht := by
    rw [Seat.marks, d.wind ht, Seat.marks, d.wind zero_mem_delta]
    have u := d.range ht
    simp only [s, Reel.seat, Reel.flag, d.cut0, d.h.ell _ u, d.wire u]
  base := by
    obtain ⟨m, f, u, n, b, g, h⟩ := Vars.arc_iff.mp d.base
    exact Vars.arc_iff.mpr ⟨
      fun a j ψ => (m a j ψ).comp d.cut_arc d.range,
      fun a j ψ => (f a j ψ).comp d.cut_arc d.range,
      fun a j ψ y => (u a j ψ y).comp d.cut_arc d.range,
      fun a => (n a).comp d.cut_arc d.range,
      b.comp d.cut_arc d.range,
      fun _ _ => .const _,
      fun _ _ _ _ => .const _⟩
  times := fun _ => .const _
  w := fun i => (d.spin i).comp d.cut_arc d.range
  field ψ _ hz := by
    rw [d.M.m_ord rfl] at hz
    have one (x : KS2) : KS2.rotate 1 x = x :=
      (Reads.ks2_rotate .one (.rep x)).eq (.rep x) (.of_forall (S2.rotate_one _))
    simp only [lon, one]
    exact (d.h.band ψ hz).comp d.cut_arc d.range
  step _ := d.pace

theorem arc : Seat.HeadArc d.s d.M true := LinearTheory.arc d.tour

end Hoop

/-! ## Jointness and patching on satellite presence -/

structure Net (P R : Type) [Reps P R] where
  U : Set P
  p : P → Reel
  W : P → KS2 → K
  frm : P → KS3
  χ : P → Word
  t : Reel.Thread p W U
  frame : LiftsOn frm U
  phase : LiftsOn χ U

namespace Net
variable {P R : Type} [Reps P R] (d : Net P R)

abbrev V x := (d.p x).light (d.W x)
abbrev side b x := (d.p x).debut = b
abbrev part b := {x | x ∈ d.U ∧ d.side b x}
abbrev q b x := (d.p x).tentAs (d.V x) b
abbrev M x := (d.p x).meter
abbrev s x := (d.p x).seat (d.W x) (d.frm x) (d.χ x)

theorem side_detect (b) : DetectOn d.U (d.side b) := by
  have l := (Reel.lifts_iff.mp d.t.reel).fst.snd.fst
  cases b
  · refine (DetectOn.highK l a₁).congr (fun x hx => ?_)
    change High a₁ (d.p x).ts ↔ (d.p x).debut = false
    simp only [Reel.debut, decide_eq_false_iff_not, not_not, ne_eq]
    refine ⟨fun q => ?_, fun e => e.symm ▸ High.zero⟩
    by_contra e
    have g := (ghost_price (d.t.reach x hx)).2
    rw [Reel.ghost, ite_eq_right e] at g
    kgrow [q, g]
  · exact (DetectOn.neK l (.const 0)).congr (fun _ _ => (decide_eq_true_iff).symm)

section
variable {A B D E : Type} [Reps A B] [Reps D E]

theorem split {f : P → A} (h : ∀ b, LiftsOn f (d.part b)) : LiftsOn f d.U :=
  .glue₂ (d.side_detect false) (d.side_detect true)
    (fun _ _ => (Bool.eq_false_or_eq_true _).symm) (h false) (h true)

theorem split_twin {f : P × D → A} (h : ∀ b, LiftsOn f {x | x.1 ∈ d.part b}) :
    LiftsOn f {x | x.1 ∈ d.U} :=
  let r b := (d.side_detect b).comp (.fst .id)
    (show Set.MapsTo (fun x : P × D => x.1) {x | x.1 ∈ d.U} _ from fun _ ht => ht)
  .glue₂ (r false) (r true) (fun _ _ => (Bool.eq_false_or_eq_true _).symm) (h false) (h true)

theorem split_cond {f : P × D → A} {Q : D → Prop}
    (h : ∀ b, LiftsOn f {x | x.1 ∈ d.part b ∧ Q x.2}) :
    LiftsOn f {x | x.1 ∈ d.U ∧ Q x.2} :=
  let r b := (d.side_detect b).comp (.fst .id)
    (show Set.MapsTo (fun x : P × D => x.1) {x | x.1 ∈ d.U ∧ Q x.2} _
      from fun _ ht => ht.1)
  .glue₂ (r false) (r true) (fun _ _ => (Bool.eq_false_or_eq_true _).symm)
    ((h false).mono (fun _ hh => ⟨⟨hh.1.1, hh.2⟩, hh.1.2⟩))
    ((h true).mono (fun _ hh => ⟨⟨hh.1.1, hh.2⟩, hh.1.2⟩))

end

theorem longitude : Lifts (fun ψ => KS2.longitude ψ 0) :=
  ⟨(fun x => S2.longitude x 0), fun _ _ _ e => Reads.longitude e .zero⟩

section
variable (b : Bool)

theorem sub : d.part b ⊆ d.U := fun _ h => h.1

theorem canister (g : Test (d.part b)) :
    Canister (fun x => d.p (g.app x)) (fun x => d.V (g.app x)) where
  lifts := g.single (d.t.reel.mono (d.sub b))
  reach x := d.t.reach _ (g.maps x).1
  canvas x := (d.t.cloth _ (g.maps x).1).light
  field :=
    have p := g.single (d.t.reel.mono (d.sub b))
    have σ := (Reel.lifts_iff.mp p).snd.snd.snd.fst
    (lift_app d.t.field ((LiftsOn.id.fst.post g.lifts).pair (LiftsOn.id.snd.post longitude))
      (fun x => ⟨(g.maps x.1).1, trivial⟩)).div
        (LiftsOn.id.fst.post σ : Lifts (fun x : g.X × K => (Reel.tuple (d.p (g.app x.1))).2.2.2.1))
        (fun x _ => (mass_pos (d.t.reach _ (g.maps x.1).1)).ne')

theorem active {x} (h : x ∈ d.part b) (a) :
    (d.p x).Active a ↔ (ensemble b).Play a :=
  (d.p x).play_active a |>.symm.trans (by rw [← h.2])

theorem wire (off : K) (f : Species → K) :
    LiftsOn (fun x => (d.p x).wire off f) (d.part b) :=
  .pi fun a => (LiftsOn.const (if (ensemble b).Play a then f (Reel.shade a) else off)).congr
    (fun _ h => by simp [Reel.wire, d.active b h])

theorem spin : LiftsOn (fun x => (d.p x).spin) (d.part b) := by
  apply test_single
  intro g
  have h := (d.canister b g).toBundle
  have β := h.σ.mul h.w
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact β.mul h.sine
  · exact β.mul (.const _)
  · exact β.mul h.c

theorem menu : Menu.Joint (fun x => (d.s x).toMenu) (d.part b) where
  ell := (Reel.lifts_iff.mp (d.t.reel.mono (d.sub b))).fst.fst
  frm := d.frame.mono (d.sub b)
  flag := d.wire b ..
  τ := .const _
  β := d.wire b ..
  sign := d.wire b ..
  w := d.spin b
  W := d.t.field.mono (fun _ h => ⟨h.1, trivial⟩)
  χ := d.phase.mono (d.sub b)

theorem test_twin' {A Q D S : Type} [Reps A Q] [Reps D S] [Nonempty A]
    {f : P × D → A}
    (h : ∀ g : Test (d.part b), Lifts (fun x : g.X × D => f (g.app x.1, x.2))) :
    LiftsOn f {x | x.1 ∈ d.part b} :=
  (test_twin h).mono (fun _ h => ⟨h, trivial⟩)

theorem seat : Seat.Joint d.s (d.part b) where
  menu := d.menu b
  base := {
    m := fun a j => d.test_twin' b fun g => by
      simp only [s, Reel.seat, Reel.base, Reel.wire, d.active b (g.maps _)]
      by_cases h : (ensemble b).Play a
      · simp only [ite_eq_left h]; exact (((d.canister b g).lamp g.x).m _).lifts
      · simp only [ite_eq_right h]; exact .const _
    f := fun a j => d.test_twin' b fun g => by
      simp only [s, Reel.seat, Reel.base, Reel.wire, d.active b (g.maps _)]
      by_cases h : (ensemble b).Play a
      · simp only [ite_eq_left h]; exact (((d.canister b g).lamp g.x).f _).lifts
      · simp only [ite_eq_right h]; exact .const _
    u := fun a j => d.test_twin' b fun g => by
      simp only [s, Reel.seat, Reel.base, Reel.wire, d.active b (g.maps _)]
      by_cases h : (ensemble b).Play a
      · simp only [ite_eq_left h]
        exact lift_app (((d.canister b g).lamp g.x).u (Reel.shade a)).clear.lifts
          (x := fun x : g.X × K × Y => ((x.1, x.2.1), x.2.2))
          ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd)
          (fun _ => ⟨trivial, trivial⟩)
      · simp only [ite_eq_right h]; exact .const _
    nu := test_single fun g => LiftsOn.pi fun a => by
      simp only [s, Reel.seat, Reel.base, Reel.wire, d.active b (g.maps _)]
      by_cases h : (ensemble b).Play a
      · simp only [ite_eq_left h]; exact (((d.canister b g).lamp g.x).nu _).right 0
      · simp only [ite_eq_right h]; exact .const _
    b := test_single fun g =>
      have c := d.canister b g
      c.σ.mul (((c.Λ).div (.const _) (fun _ _ => two_ne_zero)).add
        ((c.lamp g.x).fieldRoll.offset.right 0))
    geo := .const _
    harm := fun _ => .const _ }

theorem joint_part : Seat.HeadJoint d.s d.M (d.part b) true :=
  LinearTheory.joint (p := d.q b)
    (fun _ h => seat_accord (d.t.reach _ h.1) (d.t.cloth _ h.1) _ _ b h.2)
    (fun _ _ => LinearTheory.zero_static (Or.inl rfl)) (d.seat b)
    (fun g => joint (d.canister b g) b)

end

theorem split_vars {f} (h : ∀ b, Vars.Joint f (d.part b)) : Vars.Joint f d.U where
  m i j := d.split_twin fun b => (h b).m i j
  f i j := d.split_twin fun b => (h b).f i j
  u i j := d.split_twin fun b => (h b).u i j
  nu := d.split fun b => (h b).nu
  b := d.split fun b => (h b).b
  geo := d.split fun b => (h b).geo
  harm j := d.split_cond (Q := fun x : Word × K × Y => IntWord x.1) fun b => (h b).harm j

theorem vars_part {f} (h : Vars.Joint f d.U) (b) : Vars.Joint f (d.part b) where
  m i j := (h.m i j).mono fun _ k => k.1
  f i j := (h.f i j).mono fun _ k => k.1
  u i j := (h.u i j).mono fun _ k => k.1
  nu := h.nu.mono (d.sub b)
  b := h.b.mono (d.sub b)
  geo := h.geo.mono (d.sub b)
  harm j := (h.harm j).mono fun _ k => ⟨k.1.1, k.2⟩

theorem head : Seat.HeadJoint d.s d.M d.U true where
  head x h := (d.joint_part (d.p x).debut).head x ⟨h, rfl⟩
  primary := ⟨false, fun _ _ => rfl⟩
  joint := {
    menu := {
      ell := d.split fun b => (d.menu b).ell
      frm := d.split fun b => (d.menu b).frm
      flag := d.split fun b => (d.menu b).flag
      τ := d.split fun b => (d.menu b).τ
      β := d.split fun b => (d.menu b).β
      sign := d.split fun b => (d.menu b).sign
      w := d.split fun b => (d.menu b).w
      W := d.split_twin fun b => (d.menu b).W
      χ := d.split fun b => (d.menu b).χ }
    base := d.split_vars fun b => (d.seat b).base }
  resolvent h g :=
    d.split_vars fun b => (d.joint_part b).resolvent (fun _ k => h _ k.1) (d.vars_part g b)

end Net

/-! ## Assembly -/

theorem provide : OrdinaryTheory where
  tent := tent_ok
  dual := dual
  showcase := showcase
  still h g frm χ := Rig.still ⟨_, _, frm, χ, h, g⟩
  joint h := fun l g => joint ⟨⟨fun _ => h, .const _⟩, g, l⟩ _
  assemble tap echo finale := {
    piece := piece
    piece_signed := piece_signed
    pair_zero := pair_zero
    tuned := tuned
    rates := rates
    rates_joint := rates_joint
    rates_fog := rates_fog
    roll := roll
    roll_joint := roll_joint
    roll_fog := fun h g v => Walk.sharp ⟨h, g, v⟩
    base := base_ok
    base_fog := fun h g v => Walk.base ⟨h, g, v⟩
    tap := tap
    echo := echo
    meter_good := meter_good
    sweep_k := sweep_k
    sweep_meter := sweep_meter
    stage := fun h g frm χ =>
      let a := showcase h g frm χ
      let b := finale h g a
      ⟨a.head, a.skew, a.wind, a.calm, b.tip, a.spaced, b.probe, b.sky, b.broad, b.spill⟩
    joint := fun t l g => Net.head ⟨_, _, _, _, _, t, l, g⟩
    arc := fun t frm χ => Hoop.arc ⟨_, _, frm, χ, t⟩ }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.Mem.Principal.Stagecraft.Ringmaster.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Stagecraft.Ringmaster
