module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Walls
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory

/-!
# Preserving frequency geometry

Reflecting proof, cell chart (ADS hcell). Proof of `WallTheory`.
Though the angular frequencies are variable (including upon
movement in the chart), the labels and bandwidths of all the rows
are comfortably stable. This file studies them at the level of
ray data, together with tuning the profile phases.

* `Hall` bundles a seat with its parameters.
* `Hall.Nudge`: change of frequencies with a small absolute
  error; also allow rotation. All net energies and angular momenta
  remain comparable to the (largest) active frequency scale in
  each short, single-chamber row.
* With some additional conditions (periodicity and Lipschitz,
  actual constancy for the primary), the new canopy is valid.
* For the pure rows we are interested in, only the single ordinary
  ray tube is needed, even with extended rows enabled.
* `Hall.Voice`: view candidate frequencies as ones used for the
  actual phase profiles. For each color there is an integer
  winding, since only zero-mean changes to the profile frequencies
  are allowed. The winding determines the sign of the energy in a
  pure row (via a circle average). With tight Lipschitz control,
  phases are tuned to the rows (`Voice.tuned`, permitting switching
  frequencies again, for use as the canopy, up to a larger but
  bandwidth-tolerable discrepancy from those in the voice).

In the chart formulas we consider voices from either helicity, or
their average; at the primary we can go further back to the frozen
frequencies for the canopy. For precise tolerances here:
`solo_sync`, `choir_sync`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Barrier

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped Matrix

section
variable [Zoom] {a b : K} {p : ℝ}

/-- Global secant bound. -/
def Lip (p : ℝ) (f : K → K) : Prop :=
  ∀ x y, Price p ((f x - f y)/(x-y))

namespace Lip

variable {q : ℝ} {f g : K → K}

theorem mono (hf : Lip p f) (hp : q ≤ p) : Lip q f :=
  fun x y => (hf x y).mono hp

theorem mul (hf : Lip p f) (ha : Price q a) : Lip (q+p) (fun x => a * f x) := by
  intro x y
  rw [← mul_sub, mul_div_assoc]
  exact ha.mul (hf _ _)

theorem coeff (hf : Lip p f) (ha : Price 0 a) : Lip p (fun x => a * f x) :=
  zero_add p ▸ hf.mul ha

theorem add (hf : Lip p f) (hg : Lip p g) : Lip p (fun x => f x + g x) := by
  intro x y
  rw [add_sub_add_comm, add_div]
  exact (hf _ _).add (hg _ _)

theorem zero : Lip p (fun _ => 0) := by
  intro x y
  rw [sub_self, zero_div]
  exact .zero

theorem sum {ι} [Fintype ι] {f : ι → K → K} (hf : ∀ i, Lip p (f i)) :
    Lip p (fun x => ∑ i, f i x) := by
  intro x y
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Price.sum fun i _ => hf i x y

theorem shift (hf : Lip p f) (θ) : Lip p (fun x => f (x-θ)) := fun x y => by
  simpa only [sub_sub_sub_cancel_right] using hf (x-θ) (y-θ)

theorem deriv [ArcTheory] (hf : Lip p f) (r : Ribbon q f) (x) : Price p (difZ f x 1) := by
  obtain ⟨s, ds⟩ := (r.holAt x).hasDifZ 1 p
  have hx := ds _ (.mon s) (mon_pos s).ne'
  rw [smul_eq_mul, smul_eq_mul, mul_one, ← div_eq_inv_mul] at hx
  have hp := hf (x+mon s) x
  rw [add_sub_cancel_left] at hp
  simpa only [sub_sub_cancel] using hp.sub hx

theorem of_deriv [ArcTheory] [IntegrationTheory] (r : Ribbon q f)
    (h : ∀ x, Price p (difZ f x 1)) : Lip p f := by
  intro x y
  have d {x y} (l : x < y) : Price p ((f y - f x)/(y-x)) := by
    obtain ⟨t, _, eq⟩ := mean_valueZ l (r.lifts.restrict _) (fun x _ => (r.holAt x).hasDifZ 1)
    rw [eq, mul_div_cancel_right₀ _ (sub_ne_zero.mpr l.ne')]
    exact h t
  rcases lt_trichotomy y x with l | e | g
  · exact d l
  · rw [e, sub_self, zero_div]
    exact .zero
  · rw [← neg_div_neg_eq, neg_sub, neg_sub]
    exact d g

end Lip

theorem mean_coeff (x : K) (f : K → K) :
    integralZ circleZ (fun t => x * f t) = x * integralZ circleZ f :=
  integralZ_smul circleZ x f

theorem int_sum {ι} (s : Finset ι) (f : ι → K) (h : ∀ i, IntK (f i)) : IntK (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (h _).add ih

theorem near_exact (hb : ExactPrice p b) (h : High p (a-b)) : ExactPrice p a :=
  add_sub_cancel b a ▸ hb.add h

theorem near_pos (hb : ExactPrice p b) (h : High p (a-b)) : 0 < a ↔ 0 < b := by
  rcases lt_or_gt_of_ne hb.ne_zero with hlt | hgt
  · have hi := h.abs_lt hb.low
    rw [abs_of_neg hlt, abs_lt] at hi
    exact iff_of_false (not_lt.mpr (by linarith only [hi.2])) (not_lt.mpr hlt.le)
  have hi := h.abs_lt hb.low
  rw [abs_of_pos hgt, abs_lt] at hi
  exact iff_of_true (by linarith only [hi.1]) hgt

theorem quotient_exact (ha : ExactPrice p a) (hb : ExactPrice p b) :
    ExactPrice 0 (a/b) :=
  sub_self p ▸ ha.div hb

theorem from_quotient (h : ExactPrice 0 (a/b)) (hb : ExactPrice p b) :
    ExactPrice p a := by
  simpa only [zero_add, div_mul_cancel₀ _ hb.ne_zero] using h.mul hb

theorem int_low (ha : IntK a) (hn : a ≠ 0) : Low 0 a := by
  apply ExactPrice.one.low.of_abs_le
  rw [abs_one]
  have hu : IntK |a| := by
    rcases le_total 0 a with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact ha.neg
  simpa only [zero_add] using IntK.zero.add_one_le hu (abs_pos.mpr hn)

end

variable [Request] [Design] [Block] [Loom]

/-- Bundle the base of the chart and geometry parameters. -/
structure Hall where
  s : Seat
  primary : Bool
  r : ℝ
  sat : ℝ
  ok : s.Sound primary r sat

abbrev ListF := Clr → K → K

namespace Hall
variable (h : Hall)
local notation "B" => h.s.board

/-- Frequency price −2 times this. -/
def depth (w : Word) : ℝ := if w 0 = 0 then h.r else h.sat
/-- Effective tube bandwidth. -/
def width (q : ℝ) (w : Word) : ℝ := if w 0 = 0 then q else max q h.sat

/-- Price required of perturbations in the frequency. -/
def tolerance (q : ℝ) : ℝ :=
  -2*h.r + 2*(max q h.sat - h.r)

/-- Canopy with new frequencies (and arbitrary frame). -/
def can (M : KS3) (f : ListF) : Canopy :=
  { B with frm := M, f }

/-- Perturbative regime: all absolute frequency changes small. -/
structure Nudge (q : ℝ) (θ : K) (f : ListF) : Prop where
  left : h.r ≤ q
  right : q ≤ 1.1
  close {i} : h.s.Active i → ∀ φ,
    High (h.tolerance q) (f i φ - (B).f i (φ-θ))

/-! ## Bandwidths -/

set_option exponentiation.threshold 4096 in
omit [Block] [Loom] in
theorem hundred {q} (h : Slot.Coarse q) : 1 / (c q : ℝ) ≤ 1/100 := by
  have hi : 100 ≤ c q := le_trans (le_trans (show 100 ≤ 2^7 by decide)
      (Nat.pow_le_pow_right (by decide) (show 7 ≤ 4096 by decide)))
    ((Slot.base_step _).le.trans (c_start h))
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hi)

theorem r_min : 0.99 ≤ h.r := by
  apply le_trans _ h.ok.left
  have : a₀ ≤ 1/100 := hundred (by decide)
  linarith only [this]

omit [Block] [Loom] in
theorem aux_bound : auxTop ≤ 1.01 := by
  have : a₁ ≤ 1/100 := hundred (by decide)
  unfold auxTop
  linarith only [this]

omit [Block] [Loom] in
theorem aux_top : auxTop ≤ 1.1 :=
  aux_bound.trans (by norm_num)

theorem sat_top : h.sat ≤ 1.1 := h.ok.sat_le.trans aux_top

variable {w : Word} {i : Clr} {q a : ℝ}

theorem depth_min (w) : h.r ≤ h.depth w := by
  rw [depth]; split; exact le_rfl; exact h.ok.sat_ge

theorem depth_max (w) : h.depth w ≤ h.sat := by
  rw [depth]; split; exact h.ok.sat_ge; exact le_rfl

theorem depth_le (w) (hq : h.r ≤ q) : h.depth w ≤ h.width q w := by
  rw [depth, width]; split; exact hq; exact le_max_right ..

theorem width_min (q w) : q ≤ h.width q w := by
  rw [width]; split; exact le_rfl; exact le_max_left ..

theorem width_max (q w) : h.width q w ≤ max q h.sat := by
  rw [width]; split; exact le_max_left ..; exact le_rfl

theorem width_top (w) (hq : q ≤ 1.1) : h.width q w ≤ 1.1 :=
  (h.width_max q w).trans (max_le hq h.sat_top)

theorem width_mono {q'} (hqq : q ≤ q') (w) : h.width q w ≤ h.width q' w := by
  rw [width, width]; split; exact hqq; exact max_le_max hqq le_rfl

theorem depth_zero : h.depth (Stem.car 0) = h.sat := by simp [depth, Stem.car]

theorem depth_other (hi : i ≠ 0) : h.depth (Stem.car i) = h.r := by
  rw [depth, Stem.car, Pi.single_eq_of_ne hi.symm, ite_eq_left rfl]

theorem car_depth_le (hi : w i ≠ 0) : h.depth (Stem.car i) ≤ h.depth w := by
  by_cases e : i = 0
  · subst i; rw [depth_zero, depth, ite_eq_right hi]
  · rw [h.depth_other e]; exact h.depth_min _

theorem car_width_le (q) (hi : w i ≠ 0) : h.width q (Stem.car i) ≤ h.width q w := by
  by_cases e : w 0 = 0
  · have ne : 0 ≠ i := by rintro rfl; contradiction
    rw [width, Stem.car, Pi.single_eq_of_ne ne, ite_eq_left rfl]
    exact h.width_min ..
  · conv_rhs => rw [width, ite_eq_right e]
    exact h.width_max ..

theorem some_depth (hw : (B).Shot w) :
    ∃ i, w i ≠ 0 ∧ h.depth (Stem.car i) = h.depth w := by
  by_cases e : w 0 = 0
  · obtain ⟨i, hi⟩ := hw.2
    refine ⟨i, hi.1, (h.car_depth_le hi.1).antisymm ?_⟩
    rw [depth, ite_eq_left e]
    exact h.depth_min _
  · exact ⟨0, e, by rw [depth_zero, depth, ite_eq_right e]⟩

theorem tolerance_bound (q w) : -2*h.depth w ≤ h.tolerance q := by
  rw [tolerance]
  linarith only [h.depth_min w, h.ok.sat_ge, le_max_right q h.sat]

/-! ## Exact prices -/

variable {M : KS3} {f : ListF} {θ : K}

theorem basic : (B).Basic h.primary := h.ok.valid.basic

theorem base_f (hi : h.s.Active i) (φ) :
    ExactPrice (-2*h.depth (Stem.car i)) ((B).f i φ) :=
  from_quotient (h.basic.f_ratio hi φ) (h.ok.scales i hi)

theorem span_of (f : ListF)
    (hf : ∀ {i}, h.s.Active i → ExactPrice (-2*h.depth (Stem.car i)) (f i 0))
    (hw : (B).Shot w) :
    ExactPrice (-2*h.depth w) (h.can M f |>.span w) := by
  have term {i} (hi : w i ≠ 0) :
      ExactPrice (-2*h.depth (Stem.car i)) (w i * f i 0) := by
    have hp : ExactPrice 0 (w i) := ⟨hw.1.price i, int_low (hw.1.int i) hi⟩
    simpa only [zero_add] using hp.mul (hf (hw.uses hi).2.1)
  constructor
  · apply Price.sum
    intro i _
    by_cases hi : w i = 0
    · rw [hi, zero_mul, abs_zero]
      exact .zero
    · exact (term hi).price.abs.mono (by linarith only [h.car_depth_le hi])
  obtain ⟨i, hi, e⟩ := h.some_depth hw
  rw [← e]
  exact (term hi).low.of_abs_le
    ((Canopy.piece_le_span (h.can M f) w i).trans (le_abs_self _))

theorem base_span (hw : (B).Shot w) : ExactPrice (-2*h.depth w) ((B).span w) :=
  h.span_of (M := (B).frm) _ (fun hi => h.ok.scales _ hi) hw

theorem base_F (hw : (B).Shot w) (φ) : ExactPrice (-2*h.depth w) ((B).F w φ) :=
  h.basic.exact_F hw (h.base_span hw) φ

namespace Nudge

variable {h} (n : h.Nudge q θ f) (M)
include n

local notation "D" => h.can M f

theorem f_near (hi : h.s.Active i) (φ) :
    High (-2*h.depth (Stem.car i)) (f i φ - (B).f i (φ-θ)) :=
  (n.close hi φ).mono (h.tolerance_bound ..)

theorem f_exact (hi : h.s.Active i) (φ) :
    ExactPrice (-2*h.depth (Stem.car i)) (f i φ) :=
  near_exact (h.base_f hi _) (n.f_near hi φ)

theorem f_pos (hi : h.s.Active i) (φ) : 0 < f i φ :=
  (near_pos (h.base_f hi _) (n.f_near hi φ)).mpr (h.basic.f_pos hi _)

theorem span (hw : (B).Shot w) : ExactPrice (-2*h.depth w) ((D).span w) :=
  h.span_of f (fun hi => n.f_exact hi 0) hw

theorem close_F (hw : (B).Shot w) (φ) :
    High (h.tolerance q) ((D).F w φ - (B).F w (φ-θ)) := by
  rw [Canopy.F, Canopy.F, ← Finset.sum_sub_distrib]
  apply High.sum
  intro i _
  rw [← mul_sub]
  by_cases hi : w i = 0
  · rw [hi, zero_mul]; exact .zero
  · simpa only [zero_add] using!
      (hw.1.price i).mul_high (n.close (hw.uses hi).2.1 φ)

theorem F_near (hw : (B).Shot w) (φ) :
    High (-2*h.depth w) ((D).F w φ - (B).F w (φ-θ)) :=
  (n.close_F M hw φ).mono (h.tolerance_bound ..)

theorem F_exact (hw : (B).Shot w) (φ) : ExactPrice (-2*h.depth w) ((D).F w φ) :=
  near_exact (h.base_F hw _) (n.F_near M hw φ)

theorem F_sign (hw : (B).Shot w) (φ) :
    0 < (D).F w φ ↔ 0 < (B).F w 0 := by
  rw [near_pos (h.base_F hw _) (n.F_near M hw φ)]
  rcases div_pos_iff.mp (h.basic.F_ratio hw (φ-θ)) with ⟨a, b⟩ | ⟨a, b⟩
  · exact iff_of_true a b
  · exact iff_of_false (not_lt.mpr a.le) (not_lt.mpr b.le)

theorem F_pos (hw : (B).Positive w) (φ) : 0 < (D).F w φ :=
  (n.F_sign M hw.1 φ).mpr hw.2

theorem positive : (D).Positive = (B).Positive := by
  ext w
  exact ⟨fun hw => ⟨hw.1, (n.F_sign M hw.1 0).mp hw.2⟩,
    fun hw => ⟨hw.1, n.F_pos M hw 0⟩⟩

theorem F_ratio (hw : (B).Shot w) (φ) : 0 < (D).F w φ / (D).F w 0 := by
  by_cases hp : 0 < (B).F w 0
  · exact div_pos (n.F_pos M ⟨hw, hp⟩ _) (n.F_pos M ⟨hw, hp⟩ _)
  have neg (ψ) : (D).F w ψ < 0 := lt_of_le_of_ne
    (not_lt.mp ((n.F_sign M hw ψ).not.mpr hp)) (n.F_exact M hw ψ).ne_zero
  exact div_pos_of_neg_of_neg (neg _) (neg _)

theorem G_exact (hw : (B).Shot w) (φ) : ExactPrice (-2*h.depth w) ((D).G w φ) := by
  apply near_exact (h.basic.exact_G hw (h.base_span hw) (φ-θ))
  apply High.mono _ (h.tolerance_bound q w)
  rw [Canopy.G, Canopy.G, ← Finset.sum_sub_distrib]
  apply High.sum
  intro i _
  have ei : (D).impact i = (B).impact i := rfl
  rw [ei, ← mul_sub]
  by_cases hi : w i = 0
  · rw [hi, zero_mul, zero_mul]; exact .zero
  have ha := (hw.uses hi).2.1
  simpa only [zero_add] using!
    ((hw.1.price i).mul (h.basic.exact_impact ha).price).mul_high (n.close ha φ)

/-! ## Apertures -/

theorem lower (hi : h.s.Active i) : Price 1.5 (f i 0)⁻¹ :=
  (n.f_exact hi 0).inv.price.mono (by linarith only [h.depth_min (Stem.car i), h.r_min])

theorem upper_iff (hi : h.s.Active i) : Price (-2*a) (f i 0) ↔ h.depth (Stem.car i) ≤ a := by
  rw [(n.f_exact hi 0).price_iff]
  constructor <;> intro e <;> linarith only [e]

theorem fits (a) : (D).Fits a ↔ h.r ≤ a ∧ (h.s.Active 0 → h.sat ≤ a) := by
  constructor
  · intro e
    have ha {i} (hi : h.s.Active i) := (n.upper_iff hi).mp (e.upper hi)
    exact ⟨(h.depth_min _).trans (ha h.ok.pin_one.1), fun hz => h.depth_zero ▸ ha hz⟩
  · rintro ⟨hr, hs⟩
    refine ⟨fun {i} hi => (n.upper_iff hi).mpr ?_, n.lower⟩
    by_cases e : i = 0
    · subst i; rw [depth_zero]; exact hs hi
    · rwa [h.depth_other e]

theorem drop_fits : (D).drop.Fits h.r where
  upper {i} hi := by
    have hz : i ≠ 0 := by rintro rfl; exact hi (D).drop_flag_zero
    exact (n.upper_iff (Canopy.active_drop hi)).mpr (h.depth_other hz).le
  lower hi := n.lower (Canopy.active_drop hi)

theorem width_fits (hw : w 0 ≠ 0) (ha : h.r ≤ a) : (D).Fits (h.width a w) := by
  rw [width, ite_eq_right hw]
  exact (n.fits M _).mpr ⟨ha.trans (le_max_left ..), fun _ => le_max_right ..⟩

end Nudge

/-! ## Canopy roofs -/

def Tight (f : ListF) : Prop :=
  ∀ ⦃i⦄, h.s.Active i → Lip (-2*h.depth (Stem.car i)) (f i)

/-- Perturbation suited for a canopy. -/
structure Roof (q : ℝ) (θ : K) (f : ListF) : Prop extends h.Nudge q θ f where
  lip : h.Tight f
  period {i : Clr} : h.s.Active i → ∀ φ m, IntK m → f i (φ + K.pi * m) = f i φ
  frozen : h.primary = true → ∀ {i}, h.s.Active i → ∀ φ, f i φ = (B).f i 0

namespace Roof

variable {h} (e : h.Roof q θ f) (M)
include e
local notation "D" => h.can M f

theorem basic : (D).Basic h.primary where
  flag_int := h.basic.flag_int
  b_pos := h.basic.b_pos
  b_price := h.basic.b_price
  τ_price := h.basic.τ_price
  chamber := h.basic.chamber
  f_pos := e.f_pos
  f_period := e.period
  f_ratio hi φ := quotient_exact (e.f_exact hi φ) (e.f_exact hi 0)
  f_lip hi φ ψ := by
    simpa only [sub_self] using! (e.lip hi φ ψ).div (e.f_exact hi 0).low
  F_ratio := e.F_ratio M
  F_span hw φ := quotient_exact (e.F_exact M hw φ) (e.span M hw)
  G_span hw φ := quotient_exact (e.G_exact M hw φ) (e.span M hw)
  one_chamber := h.basic.one_chamber
  single := h.basic.single
  τ_exact := h.basic.τ_exact
  τ_apart := h.basic.τ_apart
  f_const hp i hi φ := (e.frozen hp hi φ).trans (e.frozen hp hi 0).symm
  same_scale hp i j hi hj := by
    change Price _ (f i _ / f j _)
    rw [e.frozen hp hi, e.frozen hp hj]
    exact h.basic.same_scale hp i j hi hj

theorem valid : (D).Valid h.primary auxTop where
  basic := e.basic M
  fits := (e.fits M _).mpr ⟨h.ok.sat_ge.trans h.ok.sat_le, fun _ => h.ok.sat_le⟩
  generic hp := by
    obtain ⟨x, hx⟩ := h.ok.valid.generic hp
    refine ⟨x, hx.restrict (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun i hi => ?_)⟩
    change res (f i 0 / x) = _
    rw [e.frozen hp hi]

theorem deck : DeckOK (D) h.primary h.r where
  tier := ⟨(by norm_num : (0.9:ℝ) ≤ 0.99).trans h.r_min, h.ok.sat_ge.trans h.sat_top⟩
  valid := (e.valid M).mono aux_top
  drop := e.drop_fits M
  nosat := h.ok.nosat

theorem row (hw : (B).Positive w) :
    RowGood (h.width q w) ((D).row false w) := by
  have hp := e.left.trans (h.width_min q w)
  have tier : Tier (h.width q w) :=
    ⟨(e.deck M).tier.1.trans hp, h.width_top w e.right⟩
  have pos : (D).Positive w := e.positive M ▸ hw
  by_cases off : w 0 = 0
  · rw [← Canopy.drop_row off]
    exact (e.basic M).drop.rowGood tier ((e.drop_fits M).mono hp)
      (Canopy.positive_drop.mpr ⟨pos, off⟩) _
  · exact (e.basic M).rowGood tier (e.width_fits M off e.left) pos _

end Roof

theorem base_tight : h.Tight (B).f := by
  intro i hi φ ψ
  have ef := h.base_f hi 0
  simpa only [zero_add, div_mul_cancel₀ _ ef.ne_zero] using
    (h.basic.f_lip hi φ ψ).mul ef.price

theorem shift (θ) (l : h.r ≤ q) (r : q ≤ 1.1) :
    h.Roof q θ (fun i φ => (B).f i (φ-θ)) where
  left := l
  right := r
  close _ φ := by rw [sub_self]; exact .zero
  lip := fun _ hi => (h.base_tight hi).shift θ
  period hi φ m hm := by
    rw [add_sub_right_comm]
    exact h.basic.f_period hi _ m hm
  frozen hp _ hi _ := h.basic.f_const hp _ hi _

theorem base (l : h.r ≤ q) (r : q ≤ 1.1) : h.Roof q 0 (B).f := by
  simpa only [sub_zero] using h.shift 0 l r

/-- The axially rotated seat keeps its canopy quality. -/
theorem next (θ M χ) :
    let s' := h.s.next θ M χ
    s'.board.Valid h.primary auxTop ∧
    ∀ i, s'.Active i → ExactPrice (-2*(s'.venue h.r h.sat h.r).ec i) (s'.board.f i 0) := by
  have e := h.shift θ le_rfl (h.ok.sat_ge.trans h.sat_top)
  exact ⟨e.valid M, fun i hi => e.f_exact hi 0⟩

/-! ## Pure rows -/

structure Pure (w : Word) : Prop where
  shot : (B).Shot w
  pure : (B).Pure w

namespace Pure
variable {h} (p : h.Pure w)
include p

theorem beta (hi : w i ≠ 0) : (h.s.lineH w).β = h.s.β i := by
  apply Canopy.avg_eq _ _ p.shot.ne_zero
  intro j hj
  rw [← h.ok.beta (p.shot.uses hi).2.1, ← h.ok.beta (p.shot.uses hj).2.1]
  unfold Canopy.impact
  rw [p.pure _ _ hj hi, ← h.basic.rad (p.shot.uses hi), ← h.basic.rad (p.shot.uses hj)]

theorem abs_beta : |(h.s.lineH w).β| = (B).rad w := by
  obtain ⟨i, hi⟩ := p.shot.2
  rw [p.beta hi.1, h.basic.rad hi]; rfl

theorem valid : (h.s.lineH w).Valid where
  time := h.basic.price_time p.shot
  radius := by
    obtain ⟨i, hi⟩ := p.shot.2
    rw [p.beta hi.1, ← h.ok.beta hi.2.1]
    exact h.basic.exact_impact hi.2.1

theorem G (M f φ) :
    (h.can M f).G w φ = (h.s.lineH w).β * (h.can M f).F w φ := by
  rw [Canopy.G, Canopy.F, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : w i = 0
  · simp only [hi, zero_mul, mul_zero]
  rw [p.beta hi, ← h.ok.beta (p.shot.uses hi).2.1, mul_comm (w i), mul_assoc]
  rfl

end Pure

namespace Nudge

variable {h} (n : h.Nudge q θ f)
include n
local notation "D" => h.can M f

theorem row_eq (ext) (p : h.Pure w) : (D).row ext w = (D).row false w := by
  have rad : (D).rad w = |(h.s.lineH w).β| := p.abs_beta.symm
  have e : (D).extRatio w = 1 := by
    rw [Canopy.extRatio, p.G, mul_div_cancel_right₀ _ (n.F_exact M p.shot 0).ne_zero, rad,
      sq_abs]
    exact div_self (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero p.valid.radius.ne_zero)))
  cases ext
  · rfl
  · simp [Canopy.row, e]

theorem tube [FitTheory] {P ext} (hp : Sheaf.Fits (D) ext q P) (hw : (B).Pure w) :
    Tube (h.width q w) ((D).row false w) (P w) := by
  rw [← Canopy.tube_single]
  by_cases z : P w = 0
  · rw [z]; exact .zero
  have pu : h.Pure w := ⟨(hp.shot z).1, hw⟩
  have ht := hp.tube w _ (h.width_min q w)
    (or_iff_not_imp_left.mpr (fun e => n.width_fits M e n.left))
  rwa [Canopy.Tube, n.row_eq ext pu] at ht

end Nudge

/-! ## Angle regularity and phases -/

local notation "L" => h.s.ell

abbrev sheet (f) := h.can h.s.frm f

/-- Frequencies to use for actual phase profiles. -/
structure Voice (q : ℝ) (f : ListF) : Prop extends h.Nudge q 0 f where
  ribbon (i : Clr) : Ribbon (h.width q (Stem.car i)) (f i)
  wind (i : Clr) : h.s.β i * integralZ circleZ (f i) = h.s.wind h.s.base i

/-- In-profile frequency at this word. -/
def note (f : ListF) (w : Word) (φ : K) : K :=
  L^2 * (h.sheet f).F w φ

/-- Velocity in longitude of the phase, times ℓ². Intended for a pure word. -/
def beat (f : ListF) (w : Word) (φ : K) : K :=
  (h.s.lineH w).β * h.note f w φ

theorem scale : ExactPrice (2*h.r) (L^2) := by
  simpa using h.ok.ell.pow 2

theorem wind_int (i) : IntK (h.s.wind h.s.base i) := by
  simpa only [add_halves] using (h.ok.wind_even i).add (h.ok.wind_even i)

theorem wind_dot_int (hw : Short w) : IntK (h.s.wind h.s.base ⬝ᵥ w) :=
  int_sum _ _ (fun i => (h.wind_int i).mul (hw.int i))

theorem beat_div (f w φ) :
    h.beat f w φ / L^2 = (h.s.lineH w).β * (h.sheet f).F w φ := by
  rw [beat, note, mul_div_assoc, mul_div_cancel_left₀ _ h.scale.ne_zero]

namespace Voice
variable {h} (v : h.Voice q f)
include v

theorem wind_F (p : h.Pure w) :
    (h.s.lineH w).β * integralZ circleZ ((h.sheet f).F w) = h.s.wind h.s.base ⬝ᵥ w := by
  change _ * integralZ circleZ (fun φ => ∑ i, w i * f i φ) = _
  rw [integralZ_sum, Finset.mul_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mean_coeff]
  by_cases hi : w i = 0
  · rw [hi, zero_mul, mul_zero, mul_zero]
  rw [p.beta hi, ← v.wind]
  ring

theorem wind_beat (p : h.Pure w) :
    integralZ circleZ (h.beat f w) / L^2 = h.s.wind h.s.base ⬝ᵥ w := by
  unfold beat note
  rw [mean_coeff, mean_coeff, mul_div_assoc, mul_div_cancel_left₀ _ h.scale.ne_zero]
  exact v.wind_F p

theorem beat_wind (p : h.Pure w) : Wind L (h.beat f w) := by
  rw [Wind, v.wind_beat p]
  exact h.wind_dot_int p.shot.1

theorem ribbon_F (w) : Ribbon (h.width q w) ((h.sheet f).F w) := by
  apply Ribbon.sum
  intro i _
  change Ribbon _ (fun φ => w i * f i φ)
  by_cases hi : w i = 0
  · simp_rw [hi, zero_mul]; exact .const _
  exact (Ribbon.const _).mul ((v.ribbon i).mono (h.car_width_le q hi))

theorem ribbon_note (w) : Ribbon (h.width q w) (h.note f w) :=
  (Ribbon.const _).mul (v.ribbon_F _)

theorem ribbon_beat (w) : Ribbon (h.width q w) (h.beat f w) :=
  (Ribbon.const _).mul (v.ribbon_note _)

theorem size (pw : (B).Positive w) (φ) :
    0 < h.note f w φ ∧ ExactPrice (2*h.r - 2*h.depth w) (h.note f w φ) := by
  constructor
  · exact mul_pos (sq_pos_of_pos h.ok.ell_pos) (v.F_pos _ pw φ)
  · rw [sub_eq_add_neg, ← neg_mul]
    exact h.scale.mul (v.F_exact _ pw.1 φ)

theorem osc_F (hw : (B).Shot w) {ψ t} (ht : High (h.width q w) (ψ-t)) :
    High (-2*h.depth w + 2*(h.width q w - h.depth w))
      ((h.sheet f).F w ψ - (h.sheet f).F w t) := by
  have close φ := v.close_F h.s.frm hw φ
  simp only [sub_zero] at close
  have both := (close ψ).sub (close t)
  rw [sub_sub_sub_comm] at both
  have base := h.basic.lip_F hw (h.base_span hw).price ht.price
  rw [← sub_add_cancel ((h.sheet f).F w ψ - _) ((B).F w ψ - (B).F w t)]
  have d := h.depth_min w
  exact (both.mono (by unfold tolerance; linarith only [d, h.width_max q w])).add
    (base.high (by linarith only [d, h.r_min, h.width_top w v.right]))

theorem fit (pw : (B).Positive w) (pu : (B).Pure w) :
    Bowl.Fit (h.width q w) h.r (h.depth w)
      ⟨(h.s.lineH w).τ, (h.s.lineH w).β, h.note f w⟩ where
  width := h.depth_le w v.left
  beta := (Pure.valid ⟨pw.1, pu⟩).radius
  freq := v.size pw
  ribbon := v.ribbon_note w
  osc {ψ t} ht := by
    change High _ (L^2 * _ - L^2 * _)
    rw [← mul_sub (L^2), sub_eq_add_neg (2*h.r), add_assoc, ← neg_mul]
    exact h.scale.price.mul_high (v.osc_F pw.1 ht)

end Voice

theorem lip_F (hw : (B).Shot w) (tight : h.Tight f) :
    Lip (-2*h.depth w) ((h.sheet f).F w) := by
  apply Lip.sum
  intro i
  by_cases hi : w i = 0
  · simp only [hi, zero_mul]; exact Lip.zero
  exact ((tight (hw.uses hi).2.1).coeff (hw.1.price i)).mono
    (by linarith only [h.car_depth_le hi])

def Sync (q : ℝ) (f g : ListF) : Prop :=
  ∀ ⦃i⦄, h.s.Active i → ∀ φ, Price (-q) (f i φ - g i φ)

variable {g : ListF}

theorem sync_row (t : h.Sync q f g) (p : h.Pure w) (φ) :
    Price (-h.width q w) (h.beat f w φ / L^2 - (h.s.lineH w).β * (h.sheet g).F w φ) := by
  have e : Price (-q) ((h.sheet f).F w φ - (h.sheet g).F w φ) := by
    rw [Canopy.F, Canopy.F, ← Finset.sum_sub_distrib]
    apply Price.sum
    intro i _
    rw [← mul_sub]
    by_cases hi : w i = 0
    · rw [hi, zero_mul]; exact .zero
    · simpa only [zero_add] using!
        (p.shot.1.price i).mul (t (p.shot.uses hi).2.1 φ)
  rw [beat_div, ← mul_sub]
  exact (p.valid.radius.price.mul e).mono (by rw [zero_add]; exact neg_le_neg (h.width_min ..))

variable {h}

theorem Voice.deriv [ArcTheory] (v : h.Voice q f)
    (tight : h.Tight f) (p : h.Pure w) (φ) :
    Price (-2*h.depth w) (difZ (h.beat f w) φ 1 / L^2) := by
  have lip : Lip (2*h.r + -2*h.depth w) (h.beat f w) :=
    ((h.lip_F p.shot tight).mul h.scale.price).coeff p.valid.radius.price
  exact ((lip.deriv (v.ribbon_beat w) φ).div h.scale.low).mono (by linarith only)

theorem Voice.tuned [ArcTheory] (v : h.Voice q f) (tight : h.Tight f)
    (roof : h.Roof q 0 g) (t : h.Sync q f g)
    (pw : (B).Positive w) (pu : (B).Pure w) :
    Tuned ((h.sheet g).row false w) (h.width q w) h.r (h.depth w) L (h.s.lineH w)
      (h.beat f w) :=
  let p : h.Pure w := ⟨pw.1, pu⟩
  { row := roof.row _ pw
    valid := p.valid
    frame := rfl
    time := rfl
    scale := h.ok.ell
    freq := roof.F_exact _ pw.1 0
    ribbon := v.ribbon_beat _
    wind := v.beat_wind p
    lip := v.deriv tight p
    closeF := h.sync_row t p
    closeG := fun φ => by
      change Price _ (_ - (h.can h.s.frm g).G w φ)
      rw [p.G]
      exact h.sync_row t p φ }

theorem Voice.mean_pos_iff [IntegrationTheory] [GenericTheory] (v : h.Voice q f)
    (hw : (B).Shot w) :
    0 < integralZ circleZ ((h.sheet f).F w) ↔ 0 < (B).F w 0 := by
  have lift := (v.ribbon_F w).lifts.restrict circleZ.set
  have mass : 0 ≤ circleZ.mass := by rw [circleZ_mass]; exact zero_le_one
  by_cases pos : 0 < (B).F w 0
  · apply iff_of_true _ pos
    let a := -2*h.depth w
    have lb : mon (a+1) ≤ integralZ circleZ ((h.sheet f).F w) := by
      rw [← circleZ_const (mon (a+1))]
      refine integralZ_mono_finite mass (LiftsOn.const _) lift fun φ _ => ?_
      apply le_trans (le_abs_self _)
      have lt := ((Price.mon (a+1)).high (lt_add_one a)).abs_lt (v.F_exact h.s.frm hw φ).low
      rw [abs_of_pos ((v.F_sign h.s.frm hw φ).mpr pos)] at lt
      exact lt.le
    exact (mon_pos _).trans_le lb
  · have ub : integralZ circleZ ((h.sheet f).F w) ≤ 0 := by
      rw [← circleZ_const (0:K)]
      exact integralZ_mono_finite mass lift (LiftsOn.const _)
        (fun φ _ => not_lt.mp ((v.F_sign h.s.frm hw φ).not.mpr pos))
    exact iff_of_false (not_lt.mpr ub) pos

theorem Voice.pos_iff [IntegrationTheory] [GenericTheory] (v : h.Voice q f)
    (p : h.Pure w) (hi : w i ≠ 0) :
    0 < (B).F w 0 ↔ 0 < h.s.flag i * (h.s.wind h.s.base ⬝ᵥ w) := by
  have ha := (p.shot.uses hi).2.1
  have pos : 0 < (B).flag i * (h.s.lineH w).β := by
    rw [p.beta hi, ← h.ok.beta ha, Canopy.impact]
    rcases lt_or_gt_of_ne ha with hj|hj
    · rw [ite_eq_left hj, mul_neg_one]
      exact mul_pos_of_neg_of_neg hj (neg_lt_zero.mpr (h.basic.b_pos ha))
    · rw [ite_eq_right (not_lt.mpr hj.le), mul_one]
      exact mul_pos hj (h.basic.b_pos ha)
  rw [← v.wind_F p, ← mul_assoc, ← v.mean_pos_iff p.shot]
  exact (mul_pos_iff_of_pos_left pos).symm

variable (h)

/-! ## Using the actual chart data -/

variable {p : ℝ} {z : Vars}

local notation "x" => h.s.atZ z

def solo (z : Vars) (j : Fin 2) : ListF :=
  fun i φ => (L^2)⁻¹ * (h.s.atZ z).f i j φ

def choir (z : Vars) : ListF := (h.s.can (h.s.atZ z)).f

def sheetRoof (z : Vars) : ListF :=
  if h.primary then (B).f else h.choir z

theorem roof_eq : h.s.roof h.primary x = h.sheet (h.sheetRoof z) := by
  unfold Seat.roof Seat.form sheetRoof
  cases h.primary <;> rfl

theorem board_formula (i j) :
    (B).f i = (fun φ => (L^2)⁻¹ * h.s.base.f i j φ) := by
  funext φ
  have ej : h.s.base.f i j = h.s.base.f i 1 := by
    fin_cases j
    · exact (h.ok.twin i).2.1
    · rfl
  change (h.s.base.f i 0 φ + h.s.base.f i 1 φ) / 2 / L^2 = _
  rw [(h.ok.twin i).2.1, ej]
  ring

theorem baseVoice (l : h.r ≤ q) (r : q ≤ 1.1) : h.Voice q (B).f where
  toNudge := (h.base l r).toNudge
  ribbon i := by
    rw [h.board_formula i 0]
    exact (Ribbon.const _).mul (((h.ok.shape.f i).ribbon 0).mono (h.width_mono l _))
  wind i := by
    rw [h.board_formula i 0]
    unfold Menu.wind Menu.g
    rw [mean_coeff, mean_coeff]
    ring

theorem pos_iff [IntegrationTheory] [GenericTheory] :
    (B).Pure w → ((B).Positive w ↔
      (B).Shot w ∧ (∀ i, w i ≠ 0 → 0 < h.s.flag i * (h.s.wind h.s.base ⬝ᵥ w))) := by
  intro pu
  have v := h.baseVoice le_rfl (h.ok.sat_ge.trans h.sat_top)
  refine and_congr_right (fun hw => ⟨fun hp _ hi => (v.pos_iff ⟨hw, pu⟩ hi).mp hp, ?_⟩)
  obtain ⟨i, hi⟩ := hw.2
  exact fun a => (v.pos_iff ⟨hw, pu⟩ hi.1).mpr (a i hi.1)

theorem pos_match [IntegrationTheory] [GenericTheory] (k : Hall)
    (ef : h.s.flag = k.s.flag) (ew : h.s.wind h.s.base = k.s.wind k.s.base)
    (pu : (B).Pure w) :
    (B).Positive w ↔ k.s.board.Positive w := by
  have e : (B).flag = k.s.board.flag := ef
  unfold Canopy.Pure at pu
  rw [h.pos_iff pu, k.pos_iff (by unfold Canopy.Pure; rwa [← e]), ef, ew]
  unfold Canopy.Shot Canopy.Uses
  rw [e]

theorem solo_eq (j i) : h.solo z j i = fun φ => (B).f i φ + (L^2)⁻¹ * z.f i j φ := by
  rw [h.board_formula i j]
  exact funext fun φ => mul_add _ _ _

theorem choir_eq (i) :
    h.choir z i = fun φ => 2⁻¹ * (h.solo z 0 i φ + h.solo z 1 i φ) := by
  funext φ
  change ((x).f i 0 φ + (x).f i 1 φ) / 2 / L^2 = _
  unfold solo
  ring

/-- Broad displacement small enough to allow amplitude geometry of width q.
Shape bounds may also be known at a sharper width p. -/
structure Band (p q : ℝ) (z : Vars) : Prop where
  left : h.r ≤ q
  right : q ≤ 1.1
  wide : p ≤ q
  fit : (h.s.venue h.r h.sat p).Fit z
  small (i j φ) : High (2*(max q h.sat - h.r)) (z.f i j φ)

abbrev payload (p) := h.s.Payload h.primary h.r h.sat p

abbrev stop (p) := h.s.Stop h.primary h.r h.sat p

abbrev opening := h.s.Opening h.primary h.r h.sat

theorem band (d : h.payload p z) : h.Band p p z where
  left := d.aperture
  right := d.top.trans aux_top
  wide := le_rfl
  fit := d.fit
  small i j φ := by
    obtain ⟨a, ha, dz⟩ := d.small
    refine ⟨a, ?_, dz.2.1 i j φ⟩
    linarith only [ha, d.aperture, le_max_left p h.sat, max_le d.top h.ok.sat_le]

theorem broad (d : h.stop p z) (wide : p ≤ q) (right : q ≤ 1.1) : h.Band p q z where
  left := d.aperture.trans wide
  right := right
  wide := wide
  fit := d.visit.toFit
  small i j φ :=
    (d.visit.fsmall i j φ).high (by linarith only [h.r_min, max_le right h.sat_top])

omit [Loom] in
theorem half : Price 0 (2⁻¹ : K) := by
  exact (Price.one (A := K)).of_abs_le (by norm_num)

namespace Band

variable {h} (d : h.Band p q z)
include d

theorem voice (j) : h.Voice q (h.solo z j) where
  left := d.left
  right := d.right
  close {_} _ φ := by
    rw [h.solo_eq, sub_zero, add_sub_cancel_left]
    exact (h.scale.inv.price.mul_high (d.small _ _ _)).mono (by unfold tolerance; linarith only)
  ribbon i := by
    rw [h.solo_eq]
    exact ((h.baseVoice d.left d.right).ribbon i).add <|
      (Ribbon.const _).mul (((d.fit.f i).ribbon _).mono (h.width_mono d.wide _))
  wind i := by
    rw [h.solo_eq, integralZ_add, mean_coeff, d.fit.mean, mul_zero, add_zero]
    exact (h.baseVoice d.left d.right).wind i

theorem both : h.Voice q (h.choir z) where
  left := d.left
  right := d.right
  close {i} hi φ := by
    rw [h.choir_eq]
    have half_sub (a b c : K) : 2⁻¹ * (a+b) - c = 2⁻¹ * ((a-c)+(b-c)) := by ring
    rw [half_sub]
    simpa only [zero_add] using half.mul_high
      (((d.voice 0).close hi φ).add ((d.voice 1).close hi φ))
  ribbon i := by
    rw [h.choir_eq]
    exact (Ribbon.const _).mul (((d.voice 0).ribbon i).add ((d.voice 1).ribbon i))
  wind i := by
    rw [h.choir_eq, mean_coeff, integralZ_add, mul_left_comm, mul_add, (d.voice 0).wind,
      (d.voice 1).wind]
    ring

theorem solo_flip (i j φ) : h.solo z (Fin.rev j) i (φ+K.pi) = h.solo z j i φ := by
  unfold solo
  change _ * (h.s.base.f i _ _ + z.f i _ _) = _
  rw [(h.ok.shape.f i).flip, (d.fit.f i).flip]
  rfl

theorem period (i φ m) (hm : IntK m) : h.choir z i (φ + K.pi*m) = h.choir z i φ := by
  have per := (d.both.ribbon i).periodic
  rcases half_int_or hm with hi | hi
  · rw [show K.pi*m = 2*K.pi*(m/2) by ring]
    exact per _ hi
  rw [show φ + K.pi*m = φ + K.pi + 2*K.pi*((m-1)/2) by ring, per _ hi, h.choir_eq]
  have e : h.solo z 0 i (φ + K.pi) = h.solo z 1 i φ := d.solo_flip i 1 φ
  have e' : h.solo z 1 i (φ + K.pi) = h.solo z 0 i φ := d.solo_flip i 0 φ
  dsimp only
  rw [e, e', add_comm]

end Band

section

variable [ArcTheory] [IntegrationTheory] (d : h.stop p z)
include d

theorem solo_tight (j) : h.Tight (h.solo z j) := by
  intro i hi
  rw [h.solo_eq]
  refine (h.base_tight hi).add ?_
  exact ((Lip.of_deriv ((d.visit.f i).ribbon j) (d.visit.fder i j)).mul
    h.scale.inv.price).mono (by linarith only [h.depth_min (Stem.car i)])

theorem choir_tight : h.Tight (h.choir z) := by
  intro i hi
  rw [h.choir_eq]
  exact ((h.solo_tight d 0 hi).add (h.solo_tight d 1 hi)).coeff half

theorem roof_ok (l : p ≤ q) (r : q ≤ 1.1) : h.Roof q 0 (h.sheetRoof z) := by
  unfold sheetRoof
  split
  · exact h.base (d.aperture.trans l) r
  · rename_i hp
    have bd := h.broad d l r
    exact ⟨bd.both.toNudge, h.choir_tight d, fun {_} _ => bd.period _,
      fun e => (hp e).elim⟩

end

section

variable (d : h.stop p z) (o : h.opening p z q)
include d o

theorem split_sync (i φ) : Price (-q) (h.solo z 0 i φ - h.solo z 1 i φ) := by
  have sr := d.aperture.trans o.ge
  rw [h.solo_eq, h.solo_eq, add_sub_add_left_eq_sub, ← mul_sub]
  have r : h.r ≤ 1.1 := sr.trans o.le
  exact (h.scale.inv.price.mul (d.visit.flip_small i φ)).mono (by linarith only [sr, r])

theorem base_sync (hp : h.primary = true) (i j φ) :
    Price (-q) (h.solo z j i φ - (B).f i φ) := by
  rw [h.solo_eq, add_sub_cancel_left]
  rcases o.wide with l | normal
  · have rt := h.ok.sat_ge.trans (h.ok.sat_le.trans aux_bound)
    exact (h.scale.inv.price.mul (d.visit.fsmall i j φ)).mono (by linarith only [rt, l])
  · exact (h.scale.inv.price.mul (normal.static hp i j φ)).mono
      (by change -q ≤ -(2*h.r) + h.r; linarith only [d.aperture.trans o.ge])

theorem solo_sync (j) : h.Sync q (h.solo z j) (h.sheetRoof z) := by
  intro i hi φ
  unfold sheetRoof
  split
  · exact h.base_sync d o ‹_› i j φ
  rw [h.choir_eq]
  have half_split : Price (-q) (2⁻¹ * (h.solo z 0 i φ - h.solo z 1 i φ)) := by
    simpa only [zero_add] using half.mul (h.split_sync d o i φ)
  dsimp only
  rcases show j = 0 ∨ j = 1 by fin_cases j <;> simp with rfl | rfl
  · convert half_split using 1; ring
  · convert half_split.neg using 1; ring

theorem choir_sync : h.Sync q (h.choir z) (h.sheetRoof z) := by
  intro i hi φ
  rw [h.choir_eq]
  have p := half.mul ((h.solo_sync d o 0 hi φ).add (h.solo_sync d o 1 hi φ))
  rw [zero_add] at p
  dsimp only
  convert p using 1
  ring

end

/-! ## Specialization and assembly

We have reasoned about all the frequencies in one helicity (or
their average), hence all the harmonic combinations. This is a
convenient uniform way to cover the carriers too.
-/

theorem hit_car {i j} (hj : Stem.car i j ≠ 0) : j = i :=
  by_contra fun hn => hj (Pi.single_eq_of_ne hn _)

theorem F_car (C : Canopy) (i) : C.F (Stem.car i) = C.f i := by
  funext φ
  simp [Canopy.F, Stem.car, Pi.single_apply, ite_mul]

theorem positive_car (hi : h.s.Active i) : (B).Positive (Stem.car i) := by
  refine ⟨⟨⟨?_, ?_⟩, i, by simp [Stem.car], hi,
    fun _ hj => by rw [hit_car hj]⟩, ?_⟩
  · intro j
    rw [Stem.car, Pi.single_apply]; split
    · exact .one
    · exact .zero
  · intro j n
    rw [Stem.car, Pi.single_apply]; split
    · simpa using Loom.L_large n
    · simpa using Loom.L_pos
  · rw [F_car]
    exact h.basic.f_pos hi 0

theorem pure_car (i) : (B).Pure (Stem.car i) :=
  fun _ _ ha hb => by rw [hit_car ha, hit_car hb]

theorem line_car (i) : h.s.lineH (Stem.car i) = h.s.line i := by
  have ne : Stem.car i ≠ 0 := fun e => by
    have := congrFun e i
    simp [Stem.car] at this
  have one (a : Word) := Canopy.avg_eq a (a i) ne (fun j hj => congrArg a (hit_car hj))
  rw [Menu.lineH, one, one]
  rfl

theorem note_car (i j) : h.note (h.solo z j) (Stem.car i) = (x).f i j := by
  funext φ
  rw [note, F_car]
  exact mul_inv_cancel_left₀ h.scale.ne_zero _

theorem beat_car (i j) : h.beat (h.solo z j) (Stem.car i) = h.s.g x i j := by
  funext φ
  rw [beat, note_car, line_car]
  rfl

variable {h}

theorem Band.wind (b : h.Band p q z) (i j) :
    integralZ circleZ (h.s.g x i j) / L^2 = h.s.wind h.s.base i := by
  rw [← (b.voice j).wind i]
  unfold solo Menu.g
  rw [mean_coeff, mean_coeff]
  ring

theorem Band.staves (b : h.Band p q z) :
    h.s.Staves h.r h.sat q x where
  carriers {i} hi j := by
    have e := (b.voice j).fit (h.positive_car hi) (h.pure_car i)
    rw [note_car, line_car] at e
    exact e
  harmonics pw pu := b.both.fit pw pu

variable (h)

theorem walls [ArcTheory] [IntegrationTheory] [FitTheory] (d : h.stop p z) :
    h.s.Walls h.primary h.r h.sat p z :=
  have right := d.top.trans aux_top
  have b := h.broad d le_rfl right
  have roof := h.roof_ok d le_rfl right
  { board := by rw [roof_eq]; exact ⟨roof.deck _, roof.fits _⟩
    positive := by rw [roof_eq]; exact roof.positive _
    freqH := fun pw => b.both.size pw
    wind := b.wind
    windH := fun pw pu _ => b.both.wind_beat ⟨pw.1, pu⟩
    staves := fun l r => (h.broad d l r).staves
    tuned := fun o hi j => by
      have e := ((h.broad d o.ge o.le).voice j).tuned (h.solo_tight d j)
        (h.roof_ok d o.ge o.le) (h.solo_sync d o j) (h.positive_car hi) (h.pure_car _)
      rw [line_car, beat_car] at e
      rw [roof_eq]
      exact e
    tunedH := fun o pw pu _ => by
      rw [roof_eq]
      exact (h.broad d o.ge o.le).both.tuned (h.choir_tight d)
        (h.roof_ok d o.ge o.le) (h.choir_sync d o) pw pu
    tube := fun l r _ hp _ pu => by
      rw [roof_eq] at hp ⊢
      exact (h.roof_ok d l r).tube hp pu }

end Hall

theorem makeWallTheory [ArcTheory] [IntegrationTheory] [GenericTheory] [FitTheory] :
    WallTheory where
  staves d := (Hall.band ⟨_, _, _, _, d.toSound⟩ d).staves
  walls d := Hall.walls ⟨_, _, _, _, d.toSound⟩ d
  positive h k ef ew _ pu :=
    Hall.pos_match ⟨_, _, _, _, h⟩ ⟨_, _, _, _, k⟩ ef ew pu
  next h := Hall.next ⟨_, _, _, _, h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Barrier.makeWallTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Barrier
