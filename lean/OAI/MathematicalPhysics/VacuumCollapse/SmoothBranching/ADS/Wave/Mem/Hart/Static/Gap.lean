module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static.Chord

/-!
# Exclusion for the pinned system

Reflecting proof (ADS hmem). Parts:
- Posts: Moments and recovery of pin coefficients
- Inner: The pinned main-block estimate
- Split: Horizontal-vertical splitting of an outer doublet
- Coupled: Cartesian species in the coupled problem
- Exclude: Mode exclusion for the unmodulated transverse system
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped OTame OClear ZoomCalc.KGrow
open ZoomCalc Pack
open scoped ComplexConjugate

/-!
## Posts — Moments and recovery of pin coefficients

Reflecting proof, ADS hmem. For the single-mode coercivity proof there
are two algebraic facts about the pins.

* Using half-turn and Fourier coefficients of the moment, the pins
  precisely test the otherwise missing dipole moments (the matched
  ones).
* The pins themselves can be recovered, with cheap bounds, by testing
  at longitude zero, since position/momentum give the elementary
  commutation relations there.
-/

section Posts

open scoped Backing
variable [Zoom] {P : Bool} {p : Pairing} {u v : States} {k M : K} {i : Species}

local notation "N" => Species.narrow

theorem Song.mirror (s : Song P u v k) (hi : i ∈ active P) (ψ) :
    Hart.mirror 1 (v i ψ) = i.parity • v i (ψ + K.pi) :=
  funext fun y => by
    rw [mirror_apply, axis1, Pi.smul_apply, s.half hi, smul_smul, i.parity_mul, one_smul]

namespace Full

variable (h : Full P p u)
include h

theorem d_const (ψ) : p.D N ψ = p.D N 0 :=
  h.unif.D (present_of_active (narrow_active P)) ψ

theorem d_size (ψ) : p.D N ψ ≐ₖ[mist] 1 := by
  rw [h.d_const]
  have e : p.R / p.D N 0 ≐ₖ[mist] 1 := h.rad_main false
  kgrow [e, h.S.r]

theorem m_narrow : mass p N ≐ₖ 1 := h.mass_main false

variable [Backing]

/-! ### Matched moments from pins -/

variable {a : Duo} (s : Song P u v k) (n : Note (u N 0) k (v N) a)
include s n
local notation "U" => u N 0

omit h in
theorem missing (j : Fin 2) (miss : (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0))
    {z} (hz : SoftZ z) (odd : mirror 1 z = axisSign 1 j • z) :
    LinkedPair.moment z a.plus a.minus = 0 := by
  have act := narrow_active P
  have zero (ψ) : kip2 z (v N ψ) = 0 := by
    have half := s.mirror act ψ
    rw [show (N).parity = 1 from rfl, one_smul] at half
    have e := kip2_mirror 1 hz (s.gal act ψ).soft
    rw [half, odd, kip2_real_left] at e
    rcases miss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : v N (ψ + K.pi) = v N ψ := by simp [n.wave, Duo.wave]
      simpa [neg_eq_self, axisSign, this] using e
    · have : v N (ψ + K.pi) = -v N ψ := by
        have : KC.phase (-K.pi) = -1 := by rw [← KC.conj_phase]; simp
        simp [n.wave, Duo.wave, KC.phase_add, neg_add_rev, this, add_comm]
      simpa [neg_eq_self, axisSign, this, kip2_neg_right] using e
  have m := n.moment s.int z
  have nz : mult k ≠ 0 := by otame [mult_size k]
  simpa [zero, nz] using m.symm

theorem missing_pair (j) (miss : (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0)) :
    a.y U j = 0 ∧ a.p U j = 0 := by
  have g := h.good (narrow_active _)
  have m : mirror 1 U = U := g.centered.mirror1.trans (one_smul ..)
  exact ⟨missing s n j miss (soft_yOp j g.soft) (by rw [mirror_yOp, m]),
    missing s n j miss (soft_pOp j g.soft) (by rw [mirror_pOp _ _ g.soft, m])⟩

theorem zero_pins (e : k = 0) :
    let x := -(mass p N * (p.D N 0)⁻¹ * mult k)
    (p.moment u v 0 : KC) = (x * p.R) • a.y U 0 ∧ (p.moment u v 1 : KC) = x • a.p U 0 := by
  have hi := narrow_active P
  subst k
  have calc0 (j : Fin 4) (z : Orbital) (c : K)
      (defn : ∀ ψ, p.pin ψ j U = c • z) :
      (p.moment u v j : KC) = (mass p N * c * mult 0) • LinkedPair.moment z a.plus a.minus := by
    rw [mul_smul, ← n.moment s.int, Pairing.moment, coe_integralZ, ← integralZ_smul]
    refine integralZ_congr fun ψ _ => ?_
    rw [h.const hi, h.mass_eq hi, defn, kip2_real_left, KC.smul_re,
      neg_zero, zero_mul, KC.phase_zero, smul_smul, KC.smul_def, mul_one]
    congr 1; ring
  dsimp
  rw [calc0 0 (yOp 0 U) ((p.D N 0)⁻¹ * -p.R)
      (fun _ => by simp [Pairing.pin, pinLead, h.d_const, smul_smul]),
    calc0 1 (pOp 0 U) (-(p.D N 0)⁻¹)
      (fun _ => by simp [Pairing.pin, pinLead, h.d_const])]
  unfold Duo.y Duo.p
  constructor <;> congr 1 <;> ring

theorem one_pins (e : k = 1) :
    (mass p N * (p.D N 0)⁻¹ * mult k) • (a.y U 1 - KC.I * a.p U 1) =
      -(p.moment u v 3 : KC) - KC.I * p.moment u v 2 := by
  subst k
  have hi := narrow_active P
  rw [Duo.y, Duo.p, mul_smul, smul_sub, ← mul_smul_comm, ← n.moment s.int, ← n.moment s.int,
    Pairing.moment, Pairing.moment, coe_integralZ, coe_integralZ, ← integralZ_neg,
    ← integralZ_const_mul_c, ← integralZ_const_mul_c, ← integralZ_sub, ← integralZ_sub,
    ← integralZ_smul]
  refine integralZ_congr fun ψ _ => ?_
  simp only [h.const hi, h.mass_eq hi, Pairing.pin, h.d_const, pinLead]
  generalize (p.D N 0)⁻¹ = d
  ext <;> simp [kip2_real_left, kip2_add_left] <;> ring

theorem loose (t : ∀ j, p.moment u v j ≺ₖ₀[mist] M) : a.Loose U k M := by
  constructor
  · intro e j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · obtain ⟨y, q⟩ := h.zero_pins s n e
      constructor
      · otame [congrArg KC.abs y, h.m_narrow, h.d_size 0, mult_size k, h.S.r, t 0]
      · otame [congrArg KC.abs q, h.m_narrow, h.d_size 0, mult_size k, t 1]
    · obtain ⟨y, q⟩ := h.missing_pair s n 1 (.inl ⟨e, rfl⟩)
      rw [y, q, KC.abs_zero]
      exact ⟨.zero, .zero⟩
  · intro e j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · obtain ⟨y, q⟩ := h.missing_pair s n 0 (.inr ⟨e, rfl⟩)
      rw [y, q, mul_zero, sub_self, KC.abs_zero]
      exact .zero
    · otame [congrArg KC.abs (h.one_pins s n e), h.m_narrow, h.d_size 0, mult_size k, t 2, t 3]

end Full

/-! ### Recovering coefficients -/

def post (p : Pairing) (u : States) (ψ : K) (m : Fin 4) : Orbital := p.pin ψ m (u N 0)

/-- Skew pairing. -/
def area (w z : Orbital) : K := (kip2 w z).im

theorem area_swap (w z) : area w z = -area z w := by
  rw [area, ← kip2_conj_symm, KC.conj_im, area]

theorem area_self (w) : area w w = 0 := neg_eq_self.mp (area_swap w w).symm

theorem area_real (w z : Orbital) (x y : K) :
    area (x • w) (y • z) = x * (y * area w z) := by
  rw [area, kip2_real_left, kip2_real_right, KC.smul_im, KC.smul_im, area]

variable [Backing]

namespace Full
variable (h : Full P p u)
include h

theorem post_clear (m) : Clear 0 (fun ψ => post p u ψ m) := by
  unfold post Pairing.pin
  simp only [h.d_const]
  have ne : p.D N 0 ≠ 0 := by otame [h.d_size 0]
  oclear [h.band (narrow_active _)]

theorem post_gal (ψ m) : Ceil (post p u ψ m) :=
  gal_ceiling le_rfl (by norm_num) ((h.post_clear m).band ψ trivial)

theorem post_tangent (ψ m) : kip2 (u N 0) (post p u ψ m) = 0 :=
  let g := h.good (narrow_active _)
  g.centered.kip_pin g.centered g.soft g.soft p ψ m

theorem pin_bound {z} (hz : SoftZ z) (ψ m j) :
    sob j (p.pin ψ m z) ≲ₖ[mist] sob (j+1) z := by
  let d := p.D N ψ
  refine (sob_pinLead p.R 1 d ψ m hz j).up.trans ?_
  otame [pinY_bound p.R d ψ m, pinP_bound 1 d ψ m, h.d_size ψ, h.S.r]

theorem post_bound (ψ m j) : sob j (post p u ψ m) ≲ₖ[mist] 1 :=
  let g := h.good (narrow_active _)
  (h.pin_bound g.soft ψ m j).trans (g.sob_bound _).up

theorem post_mirror (ψ m r) :
    mirror r (post p u ψ m) = axisSign r (pinAxis m) • post p u ψ m := by
  have g := h.good (narrow_active _)
  have a : (N).axisParity r = 1 := by fin_cases r <;> rfl
  rw [post, Pairing.pin, mirror_pinLead _ _ _ _ _ _ g.soft, g.centered.mirror_eq, a, one_smul]

theorem post_orth (ψ) {j k} (ne : pinAxis j ≠ pinAxis k) :
    area (post p u ψ j) (post p u ψ k) = 0 := by
  have e := kip2_mirror (pinAxis j) (h.post_gal ψ j).soft (h.post_gal ψ k).soft
  rw [h.post_mirror, h.post_mirror, kip2_real_left, kip2_real_right] at e
  simp [axisSign, ne, neg_eq_self] at e
  rw [area, e, KC.zero_im]

local notation "w" => post p u 0

theorem post_area :
    area (w 0) (w 1) ≐ₖ[mist] 1 ∧ area (w 2) (w 3) ≐ₖ[mist] 1 := by
  have g := h.good (narrow_active _)

  have gram (j) : area (yOp j (u N 0)) (pOp j (u N 0)) = 1/2 :=
    kip2_yOp_pOp j g.soft g.unit
  let x := (p.D N 0)⁻¹
  have P0 : w 0 = (-(x*p.R)) • yOp 0 (u N 0) := by
    simp [post, Pairing.pin, pinLead, smul_smul, x]
  have P1 : w 1 = (-x) • pOp 0 (u N 0) := by simp [post, Pairing.pin, pinLead, x]
  have P2 : w 2 = x • pOp 1 (u N 0) := by simp [post, Pairing.pin, pinLead, x]
  have P3 : w 3 = (-x) • yOp 1 (u N 0) := by simp [post, Pairing.pin, pinLead, x]
  rw [area_swap (w 2), P0, P1, P2, P3, area_real, area_real, gram, gram]
  unfold x
  constructor <;> otame [h.d_size 0, h.S.r]

variable {g : Pin}

theorem recover
    (t : ∀ j, area (w j) (p.pinOp N 0 g (u N 0)) ≺ₖ₀[mist] M) (m) :
    g m ≺ₖ₀[mist] M := by
  have key j (ne : j ≠ m) (same : pinAxis j = pinAxis m)
      (nz : area (w j) (w m) ≐ₖ[mist] 1) : g m ≺ₖ₀[mist] M := by
    have l := t j
    simp only [area, Pairing.pinOp, ite_true, kip2_sum_right, kip2_real_right, KC.im_sum,
      KC.smul_im] at l
    change ∑ i, g i * area (w j) (w i) ≺ₖ₀[mist] M at l

    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _) (by
      intro i _ ni
      rcases eq_or_ne j i with rfl | e
      · rw [area_self, mul_zero]
      · rw [h.post_orth, mul_zero]
        exact (show ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
          pinAxis a = pinAxis b → pinAxis a ≠ pinAxis c by decide) j m i ne ni.symm e same)] at l
    otame [l, nz]
  obtain ⟨x, y⟩ := h.post_area
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl
  · refine key 1 (by decide) rfl ?_; rw [area_swap]; otame [x]
  · exact key 0 (by decide) rfl x
  · refine key 3 (by decide) rfl ?_; rw [area_swap]; otame [y]
  · exact key 2 (by decide) rfl y

end Full

/-! ### Pin term -/

namespace Full
variable (h : Full P p u)
include h

theorem pin_clear (i g) : Clear 10 (fun ψ => p.pinOp i ψ g (u i 0)) := by
  by_cases e : i = N
  · subst i
    simp only [Pairing.pinOp, ite_true]
    change Clear 10 (fun ψ => ∑ j, g j • post p u ψ j)
    have k := fun j => (h.post_clear j).widen (by norm_num : (0:ℝ) ≤ 10)
    oclear
    exact k _
  · simp only [Pairing.pinOp, ite_eq_right e]
    oclear

theorem pin_soft (i ψ g) : SoftZ (p.pinOp i ψ g (u i 0)) :=
  ((h.pin_clear i g).band ψ trivial).softZ

omit [Backing] in
theorem pin_work (v g) :
    ∫ᶻ ψ, mass p N * (kip2 (v N ψ) (p.pinOp N ψ g (u N 0))).re ∂circleZ =
      ∑ j, (g j / 2) * p.moment u v j := by
  unfold Pairing.moment
  simp_rw [← integralZ_const_mul]
  rw [← integralZ_sum]
  refine integralZ_congr fun ψ _ => ?_
  have hi := narrow_active P
  simp only [Pairing.pinOp, ite_true, kip2_sum_right, kip2_real_right, KC.re_sum, KC.smul_re,
    Finset.mul_sum, h.mass_eq hi, h.const hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ip_symm]
  ring

end Full

end Posts

/-!
## Inner — The pinned main-block estimate

Reflecting proof, ADS hmem. For single-mode perturbations we establish
a quantitative exclusion on the main pair and pins. We ask that the
rows there are small and that the input to them from outer species
is small too. The statement accommodates also forcing and different
scales (for the stress argument); it's within mist comparisons since
we must invert narrow gap and pin scales.
-/

section Inner

open scoped Backing
variable [Zoom]

local notation "N" => Species.narrow
local notation "B" => Species.broad

/-- Row on one species of the unmodulated block. -/
def row (P : Bool) (p : Pairing) (u v : States) (g : Pin) (i : Species) (ψ : K) : Orbital :=
  p.diagonal P u i 0 (v i ψ) + perp (u i 0) (p.exchange P u v i ψ + p.pinOp i ψ g (u i 0))

structure Inner (P : Bool) (p : Pairing) (u v : States) (k : K) (g : Pin) (M : K) : Prop
    extends Full P p u where
  song : Song P u v k
  size (t ψ) : knorm2 (v (.main t) ψ) ≲ₖ[mist] M
  capPin (j) : g j ≲ₖ[mist] M
  rows (t ψ) : knorm2 (cut (row P p u v g (.main t) ψ)) ≺ₖ₀[mist] M
  moment (j) : p.moment u v j ≺ₖ₀[mist] M
  other : P = false → ∀ t o ψ, knorm2 (share p u v (.main t) (.outer o) ψ) ≺ₖ₀[mist] M

variable [Backing] {P : Bool} {p : Pairing} {u v : States} {g : Pin} {i : Species}
  {k M : K}

namespace Full
variable (h : Full P p u)
include h

theorem exchange_soft (s : Air P u v) (hi : i ∈ active P) (ψ) :
    SoftZ (p.exchange P u v i ψ) := by
  rw [h.exchange_eq s hi]
  exact soft_orb_sum fun _ hj => h.share_soft s hi (opp_active hj) ψ

theorem row_soft (s : Air P u v) (hi : i ∈ active P) (g ψ) :
    SoftZ (row P p u v g i ψ) :=
  soft_add ((h.diag_form hi _).soft (s.gal hi ψ).soft)
    (soft_perp (h.soft hi 0) (soft_add (h.exchange_soft s hi ψ) (h.pin_soft i ψ g)))

theorem test (s : Air P u v) (hi : i ∈ active P) (g ψ) {w}
    (hw : Ceil w) (tan : kip2 (u i 0) w = 0) :
    kip2 w (cut (row P p u v g i ψ)) = kip2 w (p.diagonal P u i 0 (v i ψ)) +
      (kip2 w (p.exchange P u v i ψ) + kip2 w (p.pinOp i ψ g (u i 0))) := by
  rw [ip_cut hw (h.row_soft s hi g ψ), row, kip2_add_right, ip_perp_right (ip_zero_symm tan),
    kip2_add_right]

end Full

namespace Inner
variable (h : Inner P p u v k g M)
include h

theorem exchange (t ψ) :
    let i := Species.main t
    let j := Species.main (!t)
    knorm2 (p.exchange P u v i ψ - share p u v i j ψ) ≺ₖ₀[mist] M := by
  have i := main_active P t
  dsimp only
  rw [h.exchange_eq h.song.toAir i, show (Species.main t).side = t from by cases t <;> rfl]
  cases P
  · rw [sum_opp_false, add_sub_cancel_left]
    have o := h.other rfl t
    otame [o (!t, false) ψ, o (!t, true) ψ,
      h.share_soft h.song.toAir i (outer_active (!t, false)) ψ,
      h.share_soft h.song.toAir i (outer_active (!t, true)) ψ]
  · rw [opp_true, Finset.sum_singleton, sub_self]
    otame []

theorem test_pair (t ψ) {w}
    (hw : Ceil w) (tan : kip2 (u (.main t) 0) w = 0) :
    let i := Species.main t
    (kip2 w (p.diagonal P u i 0 (v i ψ)) +
      kip2 w (share p u v i (.main (!t)) ψ) + kip2 w (p.pinOp i ψ g (u i 0))).abs
        ≺ₖ₀[mist] M * knorm2 w := by
  intro i
  have hi := main_active P t
  have hj := main_active P (!t)
  have eq := h.test h.song.toAir hi g ψ hw tan
  let y := share p u v i (.main (!t)) ψ
  let z := p.exchange P u v i ψ - y
  have sy := h.share_soft h.song.toAir hi hj ψ
  have sz : SoftZ z := soft_sub (h.exchange_soft h.song.toAir hi ψ) sy
  have e : p.exchange P u v i ψ = y + z := (add_sub_cancel ..).symm
  rw [e, kip2_add_right, add_right_comm (kip2 _ y), ← add_assoc, ← add_assoc] at eq
  rw [eq_sub_iff_add_eq.mpr eq.symm]
  otame [h.row_soft h.song.toAir hi g ψ, h.rows t ψ, show knorm2 z ≺ₖ₀[mist] M from h.exchange t ψ]

/-! ### Testing against own mode -/

omit [Backing] in
theorem pin_energy (t) :
    let i := Species.main t
    (∫ᶻ ψ, mass p i * (kip2 (v i ψ) (p.pinOp i ψ g (u i 0))).re ∂circleZ) ≺ₖ₀[mist] M^2 := by
  cases t
  · dsimp [Species.main]
    rw [h.pin_work]
    exact KLittle.sum fun j _ => by kgrow [h.capPin j, h.moment j]
  · simpa [Pairing.pinOp, Species.main] using (KLittle.zero (b := mist) (y := M^2))

theorem energy (t) {a} (n : Note (u (.main t) 0) k (v (.main t)) a) :
    let i := Species.main t
    mass p i * (mult k * a.energy (p.diagonal P u i 0)) + bill p u v i (.main (!t)) ≺ₖ₀[mist]
      M^2 := by
  intro i
  have hi := main_active P t
  have hj := main_active P (!t)
  have f := h.diag_form hi 0
  have e := h.pin_energy t
  let z := ∫ᶻ ψ, mass p i * (kip2 (v i ψ) (p.pinOp i ψ g (u i 0))).re ∂circleZ
  suffices mass p i * (mult k * a.energy (p.diagonal P u i 0)) +
      bill p u v i (.main (!t)) + z ≺ₖ₀[mist] M^2 by
    otame [this, show z ≺ₖ₀[mist] M^2 from e]
  rw [← n.parseval_score h.song.int f, ← integralZ_const_mul, bill]
  unfold z
  rw [← integralZ_add, ← integralZ_add]
  apply circle_little
  · unfold score
    have c := h.song.clear hi
    oclear (width := 10) [f.clear le_rfl c, h.pin_clear i g, h.share_clear h.song.toAir hi hj]
  intro ψ
  rw [← mul_add, ← mul_add, score, ← KC.add_re, ← KC.add_re]
  have b := h.test_pair t ψ (h.song.gal hi ψ) (h.song.tangent hi ψ)
  dsimp only at b
  otame [b, h.size t ψ, h.mass_bound hi]

theorem chord_small {a b}
    (na : Note (u N 0) k (v N) a) (nb : Note (u B 0) k (v B) b) :
    chord P p u k a b ≺ₖ₀[mist] M^2 := by
  have e := (h.energy false na).add (h.energy true nb)
  have s := h.bill_symm h.song.toAir (narrow_active _) (broad_active _) (by decide)
  dsimp [Species.main] at e
  rw [s, Full.main_bill h.song.int na nb] at e
  have : mult k * chord P p u k a b ≺ₖ₀[mist] M^2 := by
    unfold chord
    convert e using 1
    ring
  otame [this, mult_size k]

theorem cost {a b}
    (na : Note (u N 0) k (v N) a) (nb : Note (u B 0) k (v B) b) :
    costSq p a b ≺ₖ₀[mist] M^2 := by
  by_cases m : M^2 ≲ₖ[mist] costSq p a b
  · have l : M ≲ₖ[mist] looseScale p a b := by otame [m, h.ratio_sq a b, h.S.ratio_mist]
    have g := h.chord_gap h.song.int h.song.nonneg na.toFree nb.toFree
      (h.loose h.song na (fun j => by otame [h.moment j, l]))
    otame [h.chord_small na nb, costSq_nn p a b, g]
  · kgrow [m]

theorem small (t ψ) : knorm2 (v (.main t) ψ) ≺ₖ₀[mist] M := by
  obtain ⟨a, na⟩ := h.song.amp (narrow_active _)
  obtain ⟨b, nb⟩ := h.song.amp (broad_active _)
  cases t <;> dsimp [Species.main] <;>
    otame [h.cost na nb, h.cost_mist a b, a.sq_nonneg, b.sq_nonneg, na.knorm ψ, nb.knorm ψ]

theorem out : knorm2 (share p u v N B 0) ≺ₖ₀[mist] M := by
  have i := narrow_active P
  have j := broad_active P
  obtain ⟨θ, e⟩ := h.cross_fee h.song.toAir i j 0
  unfold share
  have s : knorm2 (v B θ) ≺ₖ₀[mist] M := h.small true θ
  otame [e, s, h.cross_soft h.song.toAir i j 0, h.mass_bound j, h.fee j i]

theorem pin (m) : g m ≺ₖ₀[mist] M := by
  apply h.recover _ m
  intro j
  have i := narrow_active P
  let f := p.diagonal P u N 0
  let z := post p u 0 j
  have hz : Ceil z := h.post_gal 0 j
  have iz : knorm2 z ≲ₖ[mist] 1 := by
    rw [← sob_zero hz.soft]; exact h.post_bound ..
  have dz : knorm2 (f z) ≲ₖ[mist] 1 := by
    rw [show f z = _ from h.diagonal i z, scaled, ite_eq_left rfl, shift]
    have sd := (h.small_form h.narrow_pos h.narrow_regime 0).soft hz.soft
    have zz := h.small_bound h.narrow_pos h.narrow_regime 0 hz.soft (Nat.zero_le _)
    have iz2 : sob (0+2) z ≲ₖ[mist] 1 := h.post_bound ..
    otame [h.tau_bound N, Point.Apex.peak.gap_bound, h.eta_tiny i, zz, iz, iz2]
  let a := kip2 z (p.pinOp N 0 g (u N 0))
  let b := kip2 z (share p u v N B 0)
  let c := kip2 (f z) (v N 0)
  have d : Form f := h.diag_form i 0
  have w := h.song.gal i 0
  have st : (c+b+a).abs ≺ₖ₀[mist] M * knorm2 z := by
    unfold c; rw [← d.adj hz.soft w.soft]
    exact h.test_pair false 0 hz (h.post_tangent 0 j)
  have sc : c.abs ≺ₖ₀[mist] M := by
    have sm : knorm2 (v N 0) ≺ₖ₀[mist] M := h.small false 0
    unfold c; otame [d.soft hz.soft, dz, sm]
  have sb : b.abs ≺ₖ₀[mist] M := by
    unfold b; otame [h.out, h.share_soft h.song.toAir i (broad_active _) 0, iz]
  change a.im ≺ₖ₀[mist] M
  rw [← add_sub_cancel_left (c+b) a]
  otame [st, sc, sb, iz]

end Inner

end Inner

/-!
## Split — Horizontal-vertical splitting of an outer doublet

Reflecting proof, ADS hmem. In an ordinary (distant) chamber we have
outer Cartesian species on both sides. At zero outer mass their limiting
eigenspace is spanned by a vertical and a horizontal state. Once the
opposite vertical species has positive mass (order mu), it breaks this
degeneracy.

We exploit this on the individual diagonal here; the transverse row
will additionally see the exchange between the Cartesian species. We
only need splitting by the *outer* species, not a higher-order test
against the main pair.
-/

section Split

open Point hiding step
open scoped Backing
variable [Zoom]

abbrev globe (b : Bool) := Species.outer (b, false)
abbrev rod (b : Bool) := Species.outer (b, true)

omit [Zoom] in
theorem globe_active (b) : globe b ∈ active false := outer_active _
omit [Zoom] in
theorem rod_active (b) : rod b ∈ active false := outer_active _

def flipXY (y : Y) := arr2 (y 1) (y 0)

theorem flip_orth : KOrth flipXY := fun x y => by
  simp only [pairZ_y, flipXY, arr2_0, arr2_1]
  exact add_comm ..

variable [Backing]

theorem horiz_ceil : Ceil horiz :=
  gal_ceiling le_rfl (by norm_num) Apex.peak.horiz_tame.band

theorem horiz_sob (j) : sob j horiz ≲ₖ 1 :=
  (schwartzCap_iff_sob.mp Apex.peak.horiz_tame).2 j

theorem horiz_norm : knorm2 horiz = 1 :=
  (ip_unit horiz_ceil.soft).mp Apex.peak.horiz_unit

theorem cart_ceil : Ceil cart := template_ceil (rod true)

theorem cart_unit : kip2 cart cart = 1 := Apex.peak.unit true
theorem cart_norm : knorm2 cart = 1 := (ip_unit cart_ceil.soft).mp cart_unit

def contrast (s t : K) (w v : Orbital) : K :=
  (kip2 horiz (avgTrap s t w v horiz)).re - (kip2 cart (avgTrap s t w v cart)).re

section
variable {s t : K} {w v : Orbital}

theorem contrast_eq (s t) (w v) :
    contrast s t w v = (kip2 horiz (shade s t w v horiz)).re
      - (kip2 cart (shade s t w v cart)).re := by
  have c : H cart = energy cart • cart := Apex.peak.eigen true
  simp only [contrast, shade, Apex.peak.horiz_eigen, c,
    kip2_sub_right, kip2_smul_right, kip2_add_right, kip2_real_right, cart_unit,
    Apex.peak.horiz_unit, KC.sub_re]
  abel

theorem contrast_bound (hs : s ≠ 0) (ht : t ≠ 0) (hw : SoftZ w) (hv : SoftZ v) :
    contrast s t w v ≲ₖ qFee (t/s) * sob 4 w * sob 4 v := by
  have k {z : Orbital} (hz : SoftZ z) (nz : knorm2 z = 1) :
      (kip2 z (shade s t w v z)).re ≲ₖ qFee (t/s) * sob 4 w * sob 4 v := by
    have a := sob_shade hw hv hz hs ht Even.zero
    norm_num at a
    otame [a, nz, soft_shade hw hv hz hs ht]
  rw [contrast_eq]
  exact (k horiz_ceil.soft horiz_norm).sub (k cart_ceil.soft cart_norm)

theorem contrast_ground (hs : s ≠ 0) (ht : t ≠ 0) :
    contrast s t ground ground = 0 := by
  have gg := Spectral.soft
  have cc := cart_ceil.soft
  have f : oPull flipXY ground = ground := funext fun y => Spectral.radial (flip_orth _ _)
  have q := kip2_oPull cc (soft_avgTrap gg gg cc hs ht) flip_orth
  rw [← avgTrap_pull gg gg cc hs ht flip_orth, f] at q
  exact sub_eq_zero.mpr (congrArg KC.re q)

theorem contrast_seed (hs : s ≠ 0) (ht : t ≠ 0) (sim : t ≐ₖ s)
    {i : Species} (hw : GoodShape i w) :
    contrast s t w w - contrast s t i.template i.template ≺ₖ 1 := by
  have id : contrast s t w w - contrast s t i.template i.template =
      contrast s t (w-i.template) w + contrast s t i.template (w-i.template) := by
    simp only [contrast, avgTrap_sub_w, avgTrap_sub_v, kip2_sub_right, KC.sub_re]
    abel
  rw [id]
  have e := i.template_soft
  have d := soft_sub hw.soft e
  otame [qFee_sqrt (t/s), sim, contrast_bound hs ht d hw.soft, contrast_bound hs ht e d,
    hw.approx 4, hw.sob_bound 4, i.template_sob 4]

theorem contrast_cart (hs : s ≠ 0) (ht : t ≠ 0) :
    contrast s t cart cart =
      ∫ᶻ x, (1-K.cos x) * split s t (x/2) ∂circleZ := by
  have cc := cart_ceil.soft
  have hh := horiz_ceil.soft
  rw [contrast, kip2_avgTrap cc cc hh hs ht hh, kip2_avgTrap cc cc cc hs ht cc,
    ← KC.sub_re, ← integralZ_sub, re_integralZ]
  simp_rw [← smul_sub, KC.smul_re]
  rfl

end

/-! ### Coupling kernel -/

def coupling (p : Pairing) (b : Bool) (x : K) : K :=
  (1-K.cos x) * split (rad p (rod b)) (rad p (rod (!b))) (x/2)

def couplingAvg (p : Pairing) (b : Bool) := integralZ circleZ (coupling p b)

namespace Full
variable {p : Pairing} {u : States} (h : Full false p u)
include h

omit [Backing] in
theorem outer_same (o o') : rad p (.outer o) ≐ₖ rad p (.outer o') :=
  (h.rad_outer rfl o).trans (h.rad_outer rfl o').symm

theorem coupling_lifts (b) : Lifts (coupling p b) := by
  have ok := h.lane_ok (rod_active b) (rod_active (!b))
  have price := ok.price
  have s := ok.s
  have t := ok.t
  dsimp only [lane] at s t price
  unfold coupling split
  oclear (width := 10) [band_ceiling cart_ceil, band_ceiling horiz_ceil, two_ne_zero (α := K)]
  norm_num

theorem coupling_nn (b x) : 0 ≤ coupling p b x :=
  mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (K.abs_cos_le_one x)))
    (Apex.peak.split_pos (h.rad_pos (rod_active b)) (h.rad_pos (rod_active (!b)))
      (h.outer_same _ _) _).le

theorem coupling_same (b x) : coupling p b x ≐ₖ 1-K.cos x := by
  unfold coupling
  otame [Apex.peak.split_bound (h.rad_pos (rod_active b)) (h.rad_pos (rod_active (!b)))
    (h.outer_same _ _) (x/2)]

theorem coupling_avg (b) : couplingAvg p b ≐ₖ 1 := by
  have w : IntegrableZ (fun x => 1-K.cos x) circleZ := Lifts.integrableZ (by oclear) _
  have c := (h.coupling_lifts b).integrableZ circleZ
  rw [couplingAvg, ← integral_weight]
  exact ⟨integrate_bound c w
      (fun x => sub_nonneg.mpr ((le_abs_self _).trans (K.abs_cos_le_one x)))
      (fun x => (h.coupling_same b x).1),
    integrate_bound w c (h.coupling_nn b) (fun x => (h.coupling_same b x).2)⟩

/-! ### Leading contrast -/

local notation:max "D " i:arg => p.diagonal false u i 0

theorem contrast_score {i} (hi : i ∈ active false) :
    score (D i) horiz - score (D i) cart = ∑ j ∈ opp false i.side, mass p j *
      contrast (rad p i) (rad p j) (u j 0) (u j 0) := by
  simp only [score, Pairing.diagonal, kip2_sub_right, kip2_real_right, Apex.peak.horiz_unit,
    cart_unit, KC.sub_re, sub_sub_sub_cancel_right, Pairing.op]
  rw [← rad, h.potential (h.rad_pos hi) (h.rad_exact hi).price horiz_ceil.soft,
    h.potential (h.rad_pos hi) (h.rad_exact hi).price cart_ceil.soft]
  simp only [kip2_sum_right, kip2_real_right, KC.re_sum, KC.smul_re, contrast,
    mul_sub, Finset.sum_sub_distrib]

theorem contrast_rod (b) :
    score (D (rod b)) horiz - score (D (rod b)) cart -
      mass p (rod (!b)) * couplingAvg p b ≺ₖ mu := by
  let s := rad p (rod b)
  have hs := (h.rad_pos (rod_active b)).ne'
  have outer (o : Outer) := contrast_seed hs (h.rad_pos (outer_active o)).ne'
    (h.outer_same _ _) (h.good (outer_active o))
  have r := outer (!b, false)
  rw [show (globe (!b)).template = ground from rfl,
    contrast_ground hs (h.rad_pos (outer_active _)).ne', sub_zero] at r
  have c := outer (!b, true)
  have eq : contrast s (rad p (rod (!b))) cart cart = couplingAvg p b :=
    contrast_cart hs (h.rad_pos (rod_active _)).ne'
  rw [show (rod (!b)).template = cart from rfl, eq] at c
  have i := main_active false (!b)
  have ui := h.soft i 0
  have f := main_outer_fee (h.rad_main (!b)).1 (h.rad_outer rfl (b, true))
  rw [h.contrast_score (rod_active b), show (rod b).side = b from rfl,
    sum_opp_false, add_sub_assoc, add_sub_assoc, ← mul_sub]
  otame [r, c, h.mass_outer rfl (!b, false), h.mass_outer rfl (!b, true), mu_pos,
    contrast_bound hs (h.rad_pos i).ne' ui ui, h.sob_bound i 4, f, h.mass_bound i]

/-! ### Diagonal comparison -/

variable {v : Orbital} {j : ℕ}

theorem outer_diag (o) (hv : SoftZ v) (he : Even j) :
    sob j (D (.outer o) v - (H v - energy (seed o.2) • v)) ≲ₖ mu * sob j v := by
  have f := h.outer_regime rfl o
  have t := (h.far_form f 0).soft hv
  have upper := (h.up j).far_bound f 0 hv ((enough j).1) he
  rw [h.diagonal (outer_active o)]
  let V := p.farTarget false u o.1 (rad p (.outer o)) 0 v
  change sob j ((1:K) • ((V - energy (seed o.2) • v) - _ • _) - _) ≲ₖ _
  rw [one_smul, sub_right_comm, sub_sub_sub_cancel_right]
  otame [t, upper, h.eta_outer rfl o, Kernel.soft_H hv]

theorem rod_diag (b) (hv : SoftZ v) :
    knorm2 (D (rod b) v - (H v - energy cart • v)) ≲ₖ mu * knorm2 v := by
  have t := soft_sub ((h.diag_form (rod_active b) 0).soft hv)
    (soft_sub (Kernel.soft_H hv) (soft_real hv (energy cart)))
  rw [← sob_zero t, ← sob_zero hv]
  exact h.outer_diag (b, true) hv .zero

theorem on_horiz (b) : knorm2 (D (rod b) horiz) ≲ₖ mu := by
  simpa only [Apex.peak.horiz_eigen, sub_self, sub_zero, horiz_norm, mul_one]
    using h.rod_diag b horiz_ceil.soft

theorem horiz_score (b) :
    score (D (rod b)) horiz - mass p (rod (!b)) * couplingAvg p b ≺ₖ mu := by
  have eig : H cart = energy cart • cart := Apex.peak.eigen true
  have test := h.rod_diag b cart_ceil.soft
  rw [eig, sub_self, sub_zero, cart_norm, mul_one] at test
  have i := rod_active b
  have f := h.diag_form i 0
  have e := f.adj (h.soft i 0) cart_ceil.soft
  rw [h.null i, kip2_zero_left] at e
  have near : knorm2 (u (rod b) 0 - cart) ≺ₖ 1 := (h.good i).close
  have small : score (D (rod b)) cart ≺ₖ mu := by
    let w := u (rod b) 0
    have eq : kip2 cart (D (rod b) cart) = -kip2 (w - cart) (D (rod b) cart) := by
      rw [kip2_sub_left, e, zero_sub, neg_neg]
    rw [score, eq]
    otame [near, test, f.soft cart_ceil.soft, cart_ceil, h.soft i 0, mu_pos]
  have c := h.contrast_rod b
  rw [sub_right_comm] at c
  otame [c, small]

/-- Away from the horizontal amplitude the residual controls L². -/
theorem rod_off (b) (hv : Ceil v) (tan : kip2 (u (rod b) 0) v = 0) :
    knorm2 (v - kip2 horiz v • horiz) ≲ₖ knorm2 (cut (D (rod b) v)) + mu * knorm2 v := by
  have vert : (kip2 cart v).abs ≲ₖ mu * knorm2 v := by
    rw [show kip2 cart v = -kip2 (u (rod b) 0 - cart) v by
      rw [kip2_sub_left, tan, zero_sub, neg_neg]]
    have up : sob 0 (u (rod b) 0 - cart) ≲ₖ mu := (h.up 0).outer rfl (b, true) (enough _)
    otame [up, h.soft (rod_active b) 0, cart_ceil]
  let a := kip2 horiz v
  let d := kip2 cart v
  let z := v - a • horiz - d • cart
  have hz : Ceil z := (hv.sub (horiz_ceil.smul a)).sub (cart_ceil.smul d)
  have vc : kip2 cart z = 0 := by
    simp only [z, kip2_sub_right, kip2_smul_right, cart_unit, Apex.peak.horiz_orth, d,
      mul_zero, sub_zero, mul_one, sub_self]
  have vh : kip2 horiz z = 0 := by
    have : kip2 horiz cart = 0 := by rw [← kip2_conj_symm, Apex.peak.horiz_orth, map_zero]
    simp only [z, kip2_sub_right, kip2_smul_right, Apex.peak.horiz_unit, a, this,
      mul_one, mul_zero, sub_self]
  have sz := Apex.peak.cart_off (by unfold ceiling; kgrow []) hz vc vh
  let A := D (rod b) v
  let E := A - (H v - energy cart • v)
  have ea := (h.diag_form (rod_active b) 0).soft hv.soft
  have ee : SoftZ E := soft_sub ea (soft_sub (Kernel.soft_H hv.soft) (soft_real hv.soft _))
  have eq : H z - energy cart • z = A - E := by
    have he : H cart = energy cart • cart := Apex.peak.eigen true
    unfold z E
    rw [sub_sub_cancel, H_sub (soft_sub hv.soft (soft_c horiz_ceil.soft _))
        (soft_c cart_ceil.soft _), H_sub hv.soft (soft_c horiz_ceil.soft _),
      H_smul horiz_ceil.soft, H_smul cart_ceil.soft, Apex.peak.horiz_eigen, he,
      smul_comm a (energy cart), smul_comm d (energy cart), smul_sub, smul_sub]
    abel
  change knorm2 z ≲ₖ knorm2 (cut _) at sz
  rw [eq, cut_sub] at sz
  rw [show v - kip2 horiz v • horiz = z + d • cart by exact (sub_add_cancel _ _).symm]
  otame [sz, vert, ea, ee, cart_ceil, cart_norm, h.rod_diag b hv.soft, mu_pos]

/-- Horizontal test of a near-kernel state. -/
theorem horiz_test (b) (hv : Ceil v) (tan : kip2 (u (rod b) 0) v = 0) {M : K}
    (bv : knorm2 v ≲ₖ M) (q : knorm2 (cut (D (rod b) v)) ≺ₖ₀ M) :
    (kip2 horiz (D (rod b) v) -
      (mass p (rod (!b)) * couplingAvg p b) • kip2 horiz v).abs ≺ₖ₀ mu * M := by
  let w := v - kip2 horiz v • horiz
  have hw := horiz_ceil
  have nw : knorm2 w ≺ₖ₀ M := by
    otame [h.rod_off b hv tan, q, bv, mu_tiny]
  let T := D (rod b)
  have f := h.diag_form (rod_active b) 0
  have re : kip2 horiz (T horiz) = (score T horiz : KC) := by
    have ci := (kip2_conj_symm _ _).trans (f.adj hw.soft hw.soft).symm
    apply KC.ext
    · rw [KC.ofK_re, score]
    · have e := congrArg KC.im ci
      rw [KC.conj_im] at e
      change -(kip2 horiz (T horiz)).im = (kip2 horiz (T horiz)).im at e
      rw [KC.ofK_im]
      exact neg_eq_self.mp e
  have id : kip2 horiz (D (rod b) v) =
      kip2 (T horiz) w + score T horiz • kip2 horiz v := by
    unfold w
    rw [f.adj hw.soft hv.soft, kip2_sub_right, kip2_smul_right,
      ← f.adj hw.soft hw.soft, re, KC.smul_def, mul_comm, sub_add_cancel]
  rw [id, add_sub_assoc, ← sub_smul]
  otame [soft_sub hv.soft (soft_c hw.soft (kip2 horiz v)), f.soft hw.soft, horiz_norm,
    h.on_horiz b, h.horiz_score b, nw, bv]

theorem rod_norm (b) (hv : Ceil v) (tan : kip2 (u (rod b) 0) v = 0) :
    mu * knorm2 v ≲ₖ knorm2 (cut (D (rod b) v)) := by
  by_contra e
  have q : knorm2 (cut (D (rod b) v)) ≺ₖ knorm2 v := by otame [e, mu_tiny]
  let m := mass p (rod (!b)) * couplingAvg p b
  have sm : m ≐ₖ mu := by
    unfold m
    otame [h.mass_outer rfl (!b, true), h.coupling_avg b]
  have hw := horiz_ceil
  have s := (h.diag_form (rod_active b) 0).soft hv.soft
  have bad := h.horiz_test b hv tan .rfl q.little
  rw [← ip_cut hw s] at bad
  have a : (m • kip2 horiz v).abs ≺ₖ mu * knorm2 v := by
    rw [← sub_sub_cancel (kip2 horiz (cut (D (rod b) v))) (m • _)]
    otame [bad, e, horiz_norm]
  have id := congrArg knorm2 (sub_add_cancel v (kip2 horiz v • horiz))
  otame [id, e, a, sm, horiz_norm, h.rod_off b hv tan, mu_tiny]

theorem outer_ellipse (o) (hv : Ceil v) (j) :
    sob j v ≲ₖ knorm2 v + sob j (cut (D (.outer o) v)) := by
  have i := outer_active o
  rw [h.diagonal i, show tau p (.outer o) = 1 from rfl, one_smul]
  exact ((h.up j).model i (enough j)).ellipse (h.eta_tiny i).bound hv

theorem rod_elevated (b) (hv : Ceil v) (tan : kip2 (u (rod b) 0) v = 0) (j) :
    sob j v ≲ₖ[haze] sob j (cut (D (rod b) v)) := by
  have s := (h.diag_form (rod_active b) 0).soft hv.soft
  otame [h.rod_norm b hv tan, h.outer_ellipse (b, true) hv j, mu_haze,
    norm_weaker (cut_span s).soft j]

/-- Off the horizontal component we don't lose even mist. -/
theorem rod_strong (b) (hv : Ceil v) (tan : kip2 (u (rod b) 0) v = 0)
    (orth : kip2 horiz v = 0) (j) :
    sob j v ≲ₖ sob j (cut (D (rod b) v)) := by
  have s := (h.diag_form (rod_active b) 0).soft hv.soft
  have off := h.rod_off b hv tan
  rw [orth, zero_smul, sub_zero] at off
  otame [off, h.outer_ellipse (b, true) hv j, mu_tiny, norm_weaker (cut_span s).soft j]

end Full

theorem elevated {P p u} (s : Unmod P p u) (j) {i ψ v}
    (hi : i ∈ active P) (hv : Ceil v) (tan : kip2 (u i ψ) v = 0) :
    sob j v ≲ₖ[haze] sob j (cut (p.diagonal P u i ψ v)) := by
  have h := full s
  rw [h.diagonal_const hi]
  rw [h.const hi ψ] at tan
  by_cases nc : i.cart = false
  · exact (h.elevated hi hv (.all nc _) tan j).mono mist_le_haze
  rcases active_cases hi with rfl | rfl | ⟨rfl, ⟨b, t⟩, rfl⟩
  · exact (nc rfl).elim
  · exact (nc rfl).elim
  · cases t
    · exact (nc rfl).elim
    · exact h.rod_elevated b hv tan j

end Split

/-!
## Coupled — Cartesian species in the coupled problem

Reflecting proof, ADS hmem. In testing a possible kernel, after
normalization we can analyze the outer species before even knowing
smallness of the main amplitudes: the scale separation suffices.

The two Cartesian species, one on each ruling, must reduce to a single
horizontal component. These components would have to satisfy a coupled
positive averaging equation, up to infinitesimal error. Thanks to reversal,
this already forces them to be infinitesimal.
-/

section Coupled

open Point hiding step
open scoped Backing
variable [Zoom]

/-! ### Tap linearity -/

namespace Lane

private theorem tap_lin (l : Lane) (U V : Orbital) (x : K) (a : Duo) :
    l.tap U V x a =
      logTrapβLinear [] l.s l.t (x/2) a.plus V U +
        logTrapβLinear [] l.s l.t (x/2) V a.minus U := rfl

theorem tap_sub_u (l : Lane) (U U' V : Orbital) (x : K) (a : Duo) :
    l.tap (U-U') V x a = l.tap U V x a - l.tap U' V x a := by
  simp only [tap_lin, map_sub]
  abel

theorem tap_sub_v (l : Lane) (U V V' : Orbital) (x : K) (a : Duo) :
    l.tap U (V-V') x a = l.tap U V x a - l.tap U V' x a := by
  simp only [tap_lin, map_sub, LinearMap.sub_apply]
  abel

theorem tap_sub (l : Lane) (U V : Orbital) (x : K) (a b : Orbital) :
    l.tap U V x (.unison (a-b)) = l.tap U V x (.unison a) - l.tap U V x (.unison b) := by
  simp only [tap_lin, Duo.unison, map_sub, LinearMap.sub_apply]
  abel

end Lane

variable [Backing]

/-! ### Maximum principle -/

theorem angle_max {f : K → K} (l : Lifts f) (p : PeriodicAngle f) : ∃ ψ, ∀ θ, f θ ≤ f ψ := by
  have pos := mul_pos (by norm_num : (0:K)<2) K.pi_pos
  have ne : circleZ.set.Nonempty := circleZ_set ▸ Set.nonempty_Icc.mpr pos.le
  obtain ⟨ψ, _, m⟩ := circleZ.compact_set.exists_isMaxOn ne (l.mono (Set.subset_univ _))
  refine ⟨ψ, fun θ => ?_⟩
  obtain ⟨z, iz, lo, hi⟩ := IntK.exists_floor (θ / (2*K.pi))
  rw [← p.sub_period θ iz]
  apply m
  rw [circleZ_set]
  refine ⟨sub_nonneg.mpr ((le_div_iff₀' pos).mp lo), ?_⟩
  have e := (div_lt_iff₀' pos).mp hi
  rw [mul_add, mul_one] at e
  exact (sub_le_iff_le_add'.mpr e.le)

theorem sin_square :
    (∫ᶻ x, K.sin x ^ 2 ∂circleZ) = 1/2 := by
  let a := ∫ᶻ x, K.sin x ^ 2 ∂circleZ
  have e : a + a = 1 := calc
    _ = a + ∫ᶻ x, K.sin (x + K.pi/2) ^ 2 ∂circleZ :=
      congrArg (a + ·) (circleZ_translate _ (PeriodicAngle.sin.post (· ^ 2)) (by oclear)).symm
    _ = 1 := by
      unfold a
      rw [← integralZ_add]
      simp [K.sin_add, K.sin_sq_add_cos_sq, circleZ_const]
  change a = _
  linarith

theorem odd_int {f : K → K} (l : Lifts f) (p : PeriodicAngle f)
    (half : ∀ x, f (x + K.pi) = -f x) :
    (∫ᶻ x, K.sin x ^ 2 * f x ∂circleZ) = 0 := by
  have e := circleZ_translate K.pi ((PeriodicAngle.sin.post (· ^ 2)).mul p) (by oclear)
  simp only [half, K.sin_add, K.sin_pi, K.cos_pi, mul_neg, mul_one, mul_zero,
    add_zero, neg_sq, integralZ_neg] at e
  exact neg_eq_self.mp e

def sign (b : Bool) : K := (rod (!b)).σ

omit [Backing] in
theorem sign_cases (b) : sign b = 1 ∨ sign b = -1 := by
  cases b
  · exact .inr rfl
  · exact .inl rfl

namespace Full
variable {p : Pairing} {u : States} (h : Full false p u)
include h

theorem floor_kernel (b x) : K.sin x ^ 2 ≲ₖ coupling p b x := by
  rw [show K.sin x ^ 2 = (1-K.cos x)*(1+K.cos x) by linarith only [K.sin_sq_add_cos_sq x]]
  otame [h.coupling_same b x]

theorem max_gap (b) (d : K) {f : K → K} (l : Lifts f) (pf : PeriodicAngle f)
    (half : ∀ x, f (x + K.pi) = -f x) (upper : ∀ x, f x ≤ d) :
    d ≲ₖ couplingAvg p b * d - (∫ᶻ x, coupling p b x * f x ∂circleZ) := by
  have c := h.coupling_lifts b
  have t : (∫ᶻ x, K.sin x ^ 2 * (d-f x) ∂circleZ) ≲ₖ
      ∫ᶻ x, coupling p b x * (d-f x) ∂circleZ :=
    integrate_bound (Lifts.integrableZ (by oclear) _) (Lifts.integrableZ (by oclear) _)
      (fun _ => mul_nonneg (h.coupling_nn ..) (sub_nonneg.mpr (upper _)))
      (fun x => (h.floor_kernel b x).mul .rfl)
  simp only [mul_sub, integralZ_sub, integralZ_mul_const, sin_square, odd_int l pf half, sub_zero]
    at t
  unfold couplingAvg
  otame [t]

theorem averaging {f : Bool → K → K}
    (l : ∀ b, Lifts (f b)) (pf : ∀ b, PeriodicAngle (f b))
    (half : ∀ b x, f b (x + K.pi) = -f b x) {M : K}
    (eq : ∀ b ψ, couplingAvg p b * f b ψ -
      (∫ᶻ x, coupling p b x * f (!b) (ψ + sign b * x) ∂circleZ) ≺ₖ₀ M) (b ψ) :
    f b ψ ≺ₖ₀ M := by
  choose pos peak using fun b => angle_max (l b) (pf b)
  obtain ⟨a, _, high⟩ := Finset.exists_max_image _ (fun a => f a (pos a)) Finset.univ_nonempty
  let d := f a (pos a)
  have up b ψ : f b ψ ≤ d := (peak _ _).trans (high b (Finset.mem_univ _))
  have v : |f b ψ| ≤ d := abs_le.mpr
    ⟨neg_le.mp (half b ψ ▸ up b (ψ + K.pi)), up b ψ⟩
  have : d ≺ₖ₀ M := by
    refine (h.max_gap a d (f := fun x => f (!a) (pos a + sign a * x)) ?_ ?_ ?_
      (fun _ => up ..)).trans_little (eq a (pos a))
    · oclear
    · refine ((pf _).translate' _).comp_mul ?_
      rcases sign_cases a with k | k <;> rw [k]
      · exact .one
      · exact .neg .one
    · intro x
      rw [mul_add, ← add_assoc]
      rcases sign_cases a with k | k
      · rw [k, one_mul K.pi, half]
      · rw [k, neg_one_mul K.pi, ← sub_eq_add_neg]
        have t := half (!a) (pos a + -1*x - K.pi)
        rw [sub_add_cancel] at t
        rw [t, neg_neg]
  otame [this, v]

end Full

/-! ### Cartesian exchange test -/

/-- Horizontal amplitude. -/
def tip (v : States) (b : Bool) (ψ : K) : KC :=
  kip2 horiz (v (rod b) ψ)

theorem Air.tip_lifts {v u} (s : Air false u v) (b) :
    Lifts (tip v b) := by
  unfold tip
  oclear (width := 10) [s.clear (rod_active b), band_ceiling horiz_ceil]

theorem horiz_flip {z} (hz : SoftZ z) :
    kip2 horiz (fun y => z (arr2 (y 0) (-y 1))) = kip2 horiz z := by
  let e (y : Y) := arr2 (y 0) (-y 1)
  have oe : KOrth e := fun x y => by simp [e, pairZ_y]
  have same : oPull e horiz = horiz := by
    funext y
    have m : Mirror true cart := Apex.peak.mirror true
    simpa [oPull, e, horiz] using m.horiz (arr2 (y 1) (y 0))
  have := kip2_oPull horiz_ceil.soft hz oe
  rw [same] at this
  exact this

theorem Song.tip_half {v u k} (s : Song false u v k) (b ψ) :
    tip v b (ψ + K.pi) = -tip v b ψ := by
  rw [tip, tip, show v (rod b) (ψ + K.pi) =
      (-1:K) • (fun y => v (rod b) ψ (arr2 (y 0) (-y 1))) from
      funext (s.half (rod_active b) ψ), kip2_real_right, neg_one_smul,
    horiz_flip (s.gal (rod_active b) ψ).soft]

namespace Full
variable {p : Pairing} {u : States} (h : Full false p u)
include h

theorem horiz_orth (b) : kip2 horiz (u (rod b) 0) = 0 := by
  have i := rod_active b
  have f := horiz_flip (h.soft i 0)
  rw [show (fun y => u (rod b) 0 (arr2 (y 0) (-y 1))) = (-1:K) • u (rod b) 0 from
      funext fun y => (h.center i 0 y).2, kip2_real_right, neg_one_smul] at f
  exact neg_eq_self.mp f

theorem horiz_tangent (b) : kip2 (u (rod b) 0) horiz = 0 := by
  rw [← kip2_conj_symm, h.horiz_orth, map_zero]

local notation "path " b:arg => lane p (rod b) (rod (!b))

theorem mix_model (b x) (a : KC) :
    (1-K.cos x) • kip2 horiz ((path b).tap cart cart x (.unison (a • horiz))) =
      -((coupling p b x * a.re : K) : KC) := by
  have m := Apex.peak.mix (h.rad_pos (rod_active b)) (h.rad_pos (rod_active (!b))) (x/2)
  simp only [Lane.tap, Duo.unison, lane, ← logTrapβ_nil, logTrapβ_smul_w, logTrapβ_smul_v]
  rw [logTrapβ_nil, kip2_add_right, kip2_smul_right, kip2_smul_right, m.1, m.2]
  unfold coupling
  ext <;> simp
  ring

theorem outer_fee (o o') : qFee (rad p (.outer o') / rad p (.outer o)) ≲ₖ 1 := by
  apply (qFee_sqrt _).trans
  otame [h.outer_same o' o, h.rad_pos (outer_active o)]

theorem mix_est (b x) {a : KC} {z : Orbital} {M : K} (sz : SoftZ z)
    (tz : kip2 (u (rod (!b)) 0) z = 0)
    (ba : a.abs ≲ₖ M) (e : knorm2 (z - a • horiz) ≺ₖ₀ M) :
    ((1-K.cos x) • kip2 horiz
        ((path b).tap (u (rod b) 0) (u (rod (!b)) 0) x (.unison z)) +
      ((coupling p b x * a.re : K) : KC)).abs ≺ₖ₀ M := by
  let U := u (rod b) 0
  let V := u (rod (!b)) 0
  let w := a • horiz
  have i := rod_active b
  have j := rod_active (!b)
  have sv := h.soft j 0
  have su := h.soft i 0
  have sc := cart_ceil.soft
  have hh := horiz_ceil.soft
  have sw := soft_c hh a
  have tw : kip2 V w = 0 := by rw [kip2_smul_right, h.horiz_tangent, mul_zero]
  have t1 : kip2 V (z-w) = 0 := by rw [kip2_sub_right, tw, tz, sub_self]
  have t2 : kip2 (V-cart) w = 0 := by
    rw [kip2_sub_left, tw, kip2_smul_right, Apex.peak.horiz_orth, mul_zero, sub_self]
  have ok := h.lane_ok i j
  have test {r s y : Orbital} (hr : SoftZ r) (hs : SoftZ s) (hy : SoftZ y) (t : kip2 s y = 0) :
      (kip2 horiz ((path b).tap r s x (.unison y))).abs ≲ₖ sob 2 r * sob 2 s * knorm2 y := by
    have f : qFee ((path b).t / (path b).s) ≲ₖ 1 := h.outer_fee _ _
    otame [ok.tap_fee hr hs hy t x, ok.soft_tap hr hs hy x, f, horiz_norm]
  have dv : sob 2 (V-cart) ≺ₖ 1 := (h.good j).approx 2
  have du : sob 2 (U-cart) ≺ₖ 1 := (h.good i).approx 2
  have co : sob 2 cart ≲ₖ 1 := (rod b).template_sob _
  rw [← sub_neg_eq_add, ← h.mix_model, ← smul_sub, ← kip2_sub_right,
    ← sub_add_sub_cancel _ ((path b).tap U V x (.unison w)), ← Lane.tap_sub,
    ← sub_add_sub_cancel ((path b).tap U V x (.unison w)) ((path b).tap cart V x (.unison w)),
    ← Lane.tap_sub_u, ← Lane.tap_sub_v, kip2_add_right, kip2_add_right]
  otame [test su sv (soft_sub sz sw) t1, test (soft_sub su sc) sv sw tw,
    test sc (soft_sub sv sc) sw t2, ba, e, dv, du, co, h.sob_bound i 2, h.sob_bound j 2,
    horiz_norm]

end Full

/-! ### Coupled estimate

Apart from half-turn, we don't even use mode localization here.
The row needed is the outer part; the main amplitudes need only
be bounded. -/

/-- Test of the coupled outer block. The row already allows the
perpendicular projection and the Galerkin cutoff. -/
structure Coupled (p : Pairing) (u v : States) (M : K) : Prop extends Full false p u where
  air : Air false u v
  tip_half (b ψ) : tip v b (ψ + K.pi) = -tip v b ψ
  size {i} : i ∈ active false → ∀ ψ, knorm2 (v i ψ) ≲ₖ M
  row (o ψ) :
    let i := Species.outer o
    knorm2 (cut (p.diagonal false u i 0 (v i ψ) +
      perp (u i 0) (p.exchange false u v i ψ))) ≺ₖ₀ mu * M

theorem perp_bound {U z : Orbital} (hu : SoftZ U) (nu : knorm2 U = 1) (hz : SoftZ z) :
    knorm2 (perp U z) ≲ₖ knorm2 z := by
  unfold perp
  otame [nu]

namespace Coupled
variable {p : Pairing} {u v : States} {M : K} (h : Coupled p u v M)
include h

local notation:max "D " i:arg => p.diagonal false u i 0
local notation:max "X " i:arg => p.exchange false u v i

theorem tip_size (b ψ) : (tip v b ψ).abs ≲ₖ M := by
  have i := rod_active b
  unfold tip
  otame [h.air.gal i ψ, h.size i ψ, horiz_ceil, horiz_norm]

theorem incoming_main (o t ψ) :
    knorm2 (share p u v (.outer o) (.main t) ψ) ≺ₖ₀ mu * M := by
  have i := outer_active o
  have j := main_active false t
  obtain ⟨θ, e⟩ := h.cross_fee h.air i j ψ
  have f := main_outer_fee (h.rad_main t).1 (h.rad_outer rfl o)
  unfold share
  otame [e, f, h.cross_soft h.air i j ψ, h.mass_bound j, h.size j θ]

theorem incoming_outer (o o' ψ) :
    ∃ θ, knorm2 (share p u v (.outer o) (.outer o') ψ) ≲ₖ mu * knorm2 (v (.outer o') θ) := by
  have i := outer_active o
  have j := outer_active o'
  obtain ⟨θ, e⟩ := h.cross_fee h.air i j ψ
  refine ⟨θ, ?_⟩
  unfold share
  otame [e, h.outer_fee o o', h.cross_soft h.air i j ψ, h.mass_outer rfl o']

theorem incoming (o ψ) :
    SoftZ (X (.outer o) ψ) ∧ knorm2 (X (.outer o) ψ) ≲ₖ mu * M := by
  have i := outer_active o
  rw [h.exchange_eq h.air i, sum_opp_false]
  let b := ! (Species.outer o).side
  have g := globe_active b
  have r := rod_active b
  obtain ⟨x, e⟩ := h.incoming_outer o (b, false) ψ
  obtain ⟨y, f⟩ := h.incoming_outer o (b, true) ψ
  have sm := h.share_soft h.air i (main_active false b) ψ
  have sg := h.share_soft h.air i g ψ
  have sr := h.share_soft h.air i r ψ
  refine ⟨soft_add sm (soft_add sg sr), ?_⟩
  otame [e, f, h.size g x, h.size r y, h.incoming_main o b ψ]

theorem small_d (o ψ) : knorm2 (cut (D (.outer o) (v (.outer o) ψ))) ≺ₖ₀ M := by
  have i := outer_active o
  have sd := (h.diag_form i 0).soft (h.air.gal i ψ).soft
  have su := h.soft i 0
  obtain ⟨se, b⟩ := h.incoming o ψ
  have sp := soft_perp su se
  have t := h.row o ψ
  dsimp only at t
  rw [← add_sub_cancel_right (D (.outer o) _) (perp (u (.outer o) 0) (X (.outer o) ψ)), cut_sub]
  otame [t, b, mu_tiny, perp_bound su (h.norm i _) se]

theorem small_globe (b ψ) : knorm2 (v (globe b) ψ) ≺ₖ₀ M := by
  have i := globe_active b
  have e := h.tangent i (enough_even (Nat.zero_le 12) .zero)
    (h.air.gal i ψ) (.all rfl _) (h.air.tangent i ψ)
  rw [show tau p (globe b) = 1 from rfl, div_one] at e
  otame [e, h.air.gal i ψ, (h.diag_form i 0).soft (h.air.gal i ψ).soft, h.small_d (b, false) ψ]

theorem small_diff (b ψ) : knorm2 (v (rod b) ψ - tip v b ψ • horiz) ≺ₖ₀ M := by
  have i := rod_active b
  unfold tip
  otame [h.rod_off b (h.air.gal i ψ) (h.air.tangent i ψ), h.small_d (b, true) ψ,
    mu_tiny, h.size i ψ]

def other (p : Pairing) (v : States) (b : Bool) (ψ : K) : K :=
  ∫ᶻ x, coupling p b x * (tip v (!b) (ψ + sign b * x)).re ∂circleZ

theorem cross_test (b ψ) :
    (kip2 horiz (cross p u v (rod b) (rod (!b)) ψ) + (other p v b ψ : KC)).abs ≺ₖ₀ M := by
  have i := rod_active b
  have j := rod_active (!b)
  have ok := h.lane_ok i j
  have U := h.gal i 0
  have V := h.gal j 0
  have cv := h.air.clear j
  rw [cross, ok.kip_send U V cv horiz_ceil.soft, other, coe_integralZ, ← integralZ_add]
  have key {f : K → KC} (lf : Lifts f) (g : ∀ x, (f x).abs ≺ₖ₀ M) :
      (integralZ circleZ f).abs ≺ₖ₀ M := by
    have l := circle_little (f := fun x => (f x).abs) (by oclear) g
    otame [l, norm_integralZ_le_integralZ_norm (lf.integrableZ circleZ)]
  apply key
  · oclear (width := 10) [h.air.tip_lifts (!b), h.coupling_lifts b, band_ceiling horiz_ceil,
      ok.clear_tap_send U V cv ψ]
  · exact fun x => h.mix_est b x (h.air.gal j _).soft (h.air.tangent j _)
      (h.tip_size (!b) _) (h.small_diff (!b) _)

theorem test (b ψ) : ((couplingAvg p b) • tip v b ψ - (other p v b ψ : KC)).abs ≺ₖ₀ M := by
  have i := rod_active b
  have sd := (h.diag_form i 0).soft (h.air.gal i ψ).soft
  have sp := soft_perp (h.soft i 0) (h.incoming (b, true) ψ).1
  have w := horiz_ceil
  let d := kip2 horiz (D (rod b) (v (rod b) ψ))
  have row : (d + kip2 horiz (X (rod b) ψ)).abs ≺ₖ₀ mu * M := by
    unfold d
    rw [← ip_perp_right (h.horiz_orth b) (X (rod b) ψ), ← kip2_add_right,
      ← ip_cut w (soft_add sd sp)]
    have e := h.row (b, true) ψ
    dsimp only at e
    otame [e, horiz_norm]
  rw [h.exchange_eq h.air i, show (rod b).side = b from rfl, sum_opp_false, kip2_add_right,
    kip2_add_right] at row
  let a := kip2 horiz (share p u v (rod b) (.main (!b)) ψ)
  let g := kip2 horiz (share p u v (rod b) (globe (!b)) ψ)
  let c := kip2 horiz (cross p u v (rod b) (rod (!b)) ψ)
  let m := mass p (rod (!b))
  have k : (d + (a + (g + m • c))).abs ≺ₖ₀ mu * M := by
    unfold m c
    rw [← kip2_real_right]
    exact row
  have sa : a.abs ≺ₖ₀ mu * M := by
    unfold a
    otame [h.incoming_main (b, true) (!b) ψ, h.share_soft h.air i (main_active false (!b)) ψ,
      horiz_norm]
  have sg : g.abs ≺ₖ₀ mu * M := by
    unfold g
    obtain ⟨x, e⟩ := h.incoming_outer (b, true) (!b, false) ψ
    otame [e, h.small_globe (!b) x, h.share_soft h.air i (globe_active (!b)) ψ, horiz_norm]
  let t := couplingAvg p b • tip v b ψ
  let o := (other p v b ψ : KC)
  have pd : (d - m • t).abs ≺ₖ₀ mu * M := by
    unfold t; rw [smul_smul]
    exact h.horiz_test b (h.air.gal i ψ) (h.air.tangent i ψ) (h.size i ψ) (h.small_d (b, true) ψ)
  have pc : (c+o).abs ≺ₖ₀ M := h.cross_test b ψ
  have sm : m ≐ₖ mu := h.mass_outer rfl _
  have main : (m • (t-o)).abs ≺ₖ₀ mu * M := by
    rw [show m • (t-o) = d + (a + (g + m • c)) - (d - m • t) - a - g - m • (c+o) by module]
    otame [k, pd, sa, sg, sm, pc]
  otame [main, sm, mu_pos]

theorem small_tip (b ψ) : (tip v b ψ).abs ≺ₖ₀ M := by
  have r := h.averaging (f := fun b ψ => (tip v b ψ).re)
    (fun b => by oclear [h.air.tip_lifts b])
    (fun b => (h.air.periodic (rod_active b)).post (fun z => (kip2 horiz z).re))
    (by intro c x; simp only [h.tip_half, KC.neg_re])
    (M := M) (by
      intro c x
      change _ - other p v c x ≺ₖ₀ M
      rw [← KC.smul_re, ← KC.ofK_re (other p v c x), ← KC.sub_re]
      otame [h.test c x]) b ψ
  have i : (couplingAvg p b * (tip v b ψ).im) ≺ₖ₀ M := by
    rw [← KC.smul_im, ← sub_zero ((couplingAvg p b • tip v b ψ).im),
      ← KC.ofK_im (other p v b ψ), ← KC.sub_im]
    otame [h.test b ψ]
  have sq := KC.sq_abs (tip v b ψ)
  rw [KC.normSq_apply] at sq
  otame [r, i, sq, h.coupling_avg b]

theorem small (o ψ) : knorm2 (v (.outer o) ψ) ≺ₖ₀ M := by
  rcases o with ⟨b, t⟩
  cases t
  · exact h.small_globe b ψ
  rw [← sub_add_cancel (v _ _) (tip v b ψ • horiz)]
  otame [h.small_diff b ψ, h.small_tip b ψ, h.air.gal (rod_active b) ψ, horiz_ceil, horiz_norm]

end Coupled

end Coupled

/-!
## Exclude — Mode exclusion for the unmodulated transverse system

Reflecting proof, ADS hmem. We combine the pinned estimate on the
main pair and the outer-pair estimate, for Galerkin modes, excluding
a neighborhood of zero.
-/

section Exclude

open scoped Backing
variable [Zoom] [Backing] {P : Bool} {g : Pin}

/-- Closing a system of estimates on sizes of waves and pins. -/
theorem close_sizes {f : Species → K → K} {b : Ultra.Budget} {R : K}
    (l : ∀ i ∈ active P, Lifts (f i)) (p : ∀ i ∈ active P, PeriodicAngle (f i))
    (step : ∀ M : K, R ≺ₖ[b] M →
      (∀ i ∈ active P, ∀ ψ, f i ψ ≲ₖ[b] M) → (∀ j, g j ≲ₖ[b] M) →
      (∀ i ∈ active P, ∀ ψ, f i ψ ≺ₖ₀[b] M) ∧ (∀ j, g j ≺ₖ₀[b] M)) :
    (∀ i ∈ active P, ∀ ψ, f i ψ ≲ₖ[b] R) ∧ (∀ j, g j ≲ₖ[b] R) := by
  have each i (hi : i ∈ active P) : ∃ ψ, ∀ θ, |f i θ| ≤ |f i ψ| :=
    angle_max ((l i hi).abs) ((p i hi).post _)
  choose! ψ best using each
  obtain ⟨i, hi, top⟩ := Finset.exists_max_image (active P) (fun i => |f i (ψ i)|)
    ⟨_, narrow_active _⟩
  obtain ⟨j, _, jp⟩ := Finset.exists_max_image _ (fun j => |g j|) Finset.univ_nonempty
  let M := |f i (ψ i)| + |g j|
  have a k (hk : k ∈ active P) θ : f k θ ≲ₖ[b] M := by
    unfold M; otame [best k hk θ, top k hk]
  have c k : g k ≲ₖ[b] M := by
    unfold M; otame [jp k (Finset.mem_univ _)]
  have v : M ≲ₖ[b] R := not_kstrict.mp fun no => by
    obtain ⟨d, e⟩ := step M no a c
    have z : |f i (ψ i)| + |g j| ≺ₖ₀[b] M := by otame [d i hi (ψ i), e j]
    change M ≺ₖ₀[b] M at z
    otame [z, no]
  exact ⟨fun k hk θ => (a k hk θ).trans v, fun k => (c k).trans v⟩

variable {p : Pairing} {u v : States} {k e M : K}

namespace Full
variable (h : Full P p u) (eig : Eigen P p u k e v g)
include h eig

theorem song : Song P u v |k| :=
  song_of_trig eig.int (fun _ => eig.gal) (by
      intro i hi ψ
      simpa only [h.const hi] using eig.tangent hi ψ)
    eig.trig (fun _ => eig.half)

section
variable (tiny : e ≺ₖ[haze] 1)
  (size : ∀ i ∈ active P, ∀ ψ, knorm2 (v i ψ) ≲ₖ M)
  (pins : ∀ j, g j ≲ₖ M)
include tiny size

theorem row_small {i} (hi : i ∈ active P) (ψ) :
    knorm2 (cut (row P p u v g i ψ)) ≺ₖ₀[haze] M := by
  have t := eig.station hi ψ
  rw [h.const hi, h.diagonal_const hi] at t
  rw [row, cut, t]
  otame [eig.gal hi ψ, size i hi ψ, tiny]

include pins in
theorem inner : Inner P p u v |k| g M where
  toFull := h
  song := h.song eig
  size t ψ := (size _ (main_active _ t) ψ).up
  capPin j := (pins j).up
  rows t ψ := (h.row_small eig tiny size (main_active _ t) ψ).mono mist_le_haze
  moment j := by
    rw [eig.moment, Pi.smul_apply, smul_eq_mul]
    otame [tiny.mono mist_le_haze, pins j]
  other hp t o ψ := by
    subst P
    have i := main_active false t
    have j := outer_active o
    have s := (h.song eig).toAir
    obtain ⟨θ, fee⟩ := h.cross_fee s i j ψ
    unfold share
    otame [h.cross_soft s i j ψ, fee, h.mass_outer rfl o, h.fee j i, mu_mist, size _ j θ]

theorem coupled (hp : P = false) : Coupled p u v M := by
  subst P
  have s := h.song eig
  refine ⟨h, s.toAir, s.tip_half, size _, ?_⟩
  intro o ψ
  dsimp only
  have z := h.row_small eig tiny size (outer_active o) ψ
  rw [row, Pairing.pinOp, ite_eq_right (by simp), add_zero] at z
  otame [z, mu_haze]

include pins in
theorem all_small {i} (hi : i ∈ active P) (ψ) : knorm2 (v i ψ) ≺ₖ₀ M := by
  have m := h.inner eig tiny size pins
  rcases active_cases hi with rfl | rfl | ⟨hp, o, rfl⟩
  · exact (m.small false ψ).mono (Ultra.Budget.base_le _)
  · exact (m.small true ψ).mono (Ultra.Budget.base_le _)
  · exact (h.coupled eig tiny size hp).small o ψ

end

theorem exclude (tiny : e ≺ₖ[haze] 1) : (∀ i ∈ active P, v i = 0) ∧ g = 0 := by
  have s := h.song eig
  obtain ⟨a, b⟩ := close_sizes (g := g) (P := P) (b := Ultra.Budget.base) (R := 0)
    (f := fun i ψ => knorm2 (v i ψ))
    (fun i hi => by oclear (width := 10) [s.clear hi])
    (fun i hi => (s.periodic hi).post knorm2)
    (fun _ _ c d => ⟨fun _ => h.all_small eig tiny c d,
      fun j => ((h.inner eig tiny c d).pin j).mono (Ultra.Budget.base_le _)⟩)
  constructor
  · intro i hi
    funext ψ
    exact (sob_eq_zero (s.gal hi ψ).soft 0).mp (by kgrow [sob_zero (s.gal hi ψ).soft, a i hi ψ])
  · funext j
    change g j = 0
    kgrow [b j]

end Full

end Exclude

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static
