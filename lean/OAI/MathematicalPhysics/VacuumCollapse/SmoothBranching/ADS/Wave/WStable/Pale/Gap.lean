module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Columns

/-!
# The negative slice

We prove negativity on transverse vectors, with the extra constraints
appropriate for the pose argument in the low longitude harmonics. This
concludes the shared `Pale.Theory`.

For context and comparison with ADS (stability of the primary).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow ZoomCalc.KRing

/-!
## The few extra rows in the negative slice

The binding pair gap estimate asks for a centering condition
on oscillator excitations. We express that condition by tests in
the actual slot spaces. Because each sideband has a latitude parity,
we only need one of the two oscillator coordinates. The tests use
projection away from the **ideal** oscillator ground.
-/

section
open scoped ZoomCalc.ZRead
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

open scoped House
open Mem.LinkedPair

variable [Request] [Design] [Block]

/-- Parity-selected oscillator index. -/
def which (b : Bool) : Fin 2 := if b then 0 else 1

lemma flip_which (b : Bool) (y : Y) :
    yflip y (which b) = shade b * y (which b) := by
  cases b <;> simp [which, yflip, shade]

lemma flip_basis (b : Bool) :
    yflip (Pi.single (which b) 1) = shade b • Pi.single (which b) 1 := by
  ext j; fin_cases j <;> cases b <;> simp [which, yflip, shade]

variable [Book] [UniformPair]

lemma y_parity (i b) :
    reflect (yOp (which b) (ideal i)) = shade b • yOp (which b) (ideal i) := by
  funext y
  have h : ideal i (yflip y) = ideal i y := congrFun (reflect_ideal i) y
  simp [reflect, yOp, flip_which, h, mul_smul]

lemma p_parity [ArcTheory] (i b) :
    reflect (pOp (which b) (ideal i)) = shade b • pOp (which b) (ideal i) := by
  funext y
  have f (z) : ideal i (yflip z) = ideal i z := congrFun (reflect_ideal i) z
  let e : Y := Pi.single (which b) 1
  have l (t : K) : ideal i (yflip y + t • e) = ideal i (y + t • shade b • e) := by
    rw [← f (yflip y + _), flip_orth.linear.map_add, flip_orth.linear.map_smul]
    change ideal i (yflip (yflip y) + t • yflip (Pi.single _ 1)) = _
    rw [flip_basis, show yflip (yflip y) = y by ext j; fin_cases j <;> simp [yflip]]
  change _ * difZ (ideal i) (yflip y) e = shade b • (_ * difZ (ideal i) y e)
  rw [← difZ_line, funext l, difZ_line, ((ideal_band i).holAt y).difZ_dir_smul]
  kring +merge

lemma y_band (i j) : Band 0 (yOp j (ideal i)) :=
  (ideal_band i).smul_of_right (f := fun y : Y => y j)
    (by zread) (fun _ => Hol.id.apply j)

lemma p_band [ArcTheory] [IntegrationTheory] [GenericTheory] (i j) : Band 0 (pOp j (ideal i)) :=
  ((ideal_band i).difZ (Pi.single j 1)).const_mul (-KC.I)

/-! ### Projected tests -/

/-- Orthogonal projection away from the ideal ground profile. -/
def off (i : Side) (u : Profile) : Profile :=
  u - kip2 (ideal i) u • ideal i

lemma off_band (i) {u} (hu : Band 0 u) : Band 0 (off i u) :=
  hu.sub ((ideal_band i).const_smul (kip2 (ideal i) u))

lemma off_null (i u) : kip2 (ideal i) (off i u) = 0 := by
  simp only [off, kip2_sub_right, kip2_smul_right, (link i).norm]
  kring +merge

lemma off_ip (i u v) : kip2 (off i u) v = kip2 u (off i v) := by
  simp [off, kip2_sub_left, kip2_sub_right, kip2_smul_left, kip2_smul_right, kip2_conj_symm,
    mul_comm]

variable [Loom] [Prime] [Rotor] [Through] [House]
variable {k : K} {b : Bool} {v : pins.V} {x : Staff}

lemma off_copy (i) {u} (hu : Sideband.Fit u) (e : kip2 (seed i) u = 0) :
    Copy u (off i u) := by
  have p : Price 0.9 (kip2 (ideal i) u) := by
    simpa [Blur, e] using (copy_seed i).ip (.same hu)
  have q : Price 0.9 (kip2 (ideal i) u • ideal i) := by simpa using p.smul (ideal_fit i).price
  exact ⟨hu, ⟨off_band i hu.band, hu.price.sub (q.mono (by norm_num))⟩, by simpa [off]⟩

lemma off_target (i) {u} (hu : Band 0 u) (b) :
    Tgt (ideal i) (parting b (off i u)) := by
  refine ⟨parting_band (off_band i hu) b, ?_⟩
  rw [← parting_ip (ideal_band i) (off_band i hu), parting_ideal]
  split
  · exact off_null ..
  · simp

/-- Row for testing a moment of oscillator perturbations in the narrow slot. -/
def bar (k : K) (b : Bool) (i : Side) (u : Profile) : pins.V :=
  let f := Pi.single i (off i (parting b u))
  liftPair k b f f

lemma cast_bar (hk : GoodK k) (b i) {u} (hu : Band 0 u) :
    let f := Pi.single i (off i (parting b u))
    Cast k b (bar k b i u) f f := by
  have h j : Band 0 ((Pi.single i (off i (parting b u)) : Side → Profile) j) := by
    rw [Pi.single_apply]
    split
    · exact off_band i (parting_band hu b)
    · exact .zero
  exact cast_lift hk b h h

lemma sharp_bar (b i) {u} (hu : Band 0 u) :
    sharp (bar 0 b i u) = bar 0 b i u := by
  have c := cast_bar GoodK.zero b i hu
  have f := c.flip
  rw [neg_zero] at f
  exact f.uniq .zero c

/-- Pair of oscillator profiles occurring in the leading exchange. -/
def page (b : Bool) (x : Staff) (i : Side) (t : Bool) :=
  parting b (off i (x i t))

lemma Choir.bar_moment (h : Choir k b v x) (hk : GoodK k) (i) {u} (hu : Band 0 u) :
    (bar k b i u).ip v = LinkedPair.moment u (page b x i true) (page b x i false) := by
  rw [h.cast.single hk (cast_bar hk b i hu), off_ip, ← off_ip i (x i false),
    parting_ip hu (off_band i (h.fits i true).band),
    ← parting_ip (off_band i (h.fits i false).band) hu]
  rfl

def yBar (k b i) := bar k b i (yOp (which b) (ideal i))
def pBar (k b i) := bar k b i (pOp (which b) (ideal i))

/-- At zero we use both rows. At the first harmonics, just a
combination. Together with parity, these give full centering. -/
def bars (k b) (p : Chamber × Fin (holes k)) :=
  if p.2.val = 0 then
    yBar k b (major p.1) + (k • KC.I) • pBar k b (major p.1)
  else pBar k b (major p.1)

lemma thin_bars (hk : GoodK k) (b p) : Thin (bars k b p) := by
  have y : Thin (yBar k b (major p.1)) := (cast_bar hk b _ (y_band ..)).thin hk
  have z : Thin (pBar k b (major p.1)) := (cast_bar hk b _ (p_band ..)).thin hk
  unfold bars; split
  · exact y.add (z.smul _)
  · exact z

lemma sharp_bars (b p) : sharp (bars 0 b p) = bars 0 b p := by
  unfold bars; split
  · rw [zero_smul, zero_smul, add_zero]
    exact sharp_bar b _ (y_band ..)
  exact sharp_bar b _ (p_band ..)

lemma Choir.missing (h : Choir k b v x) (i) {u} (hu : Band 0 u)
    (m : reflect u = shade (!b) • u) :
    LinkedPair.moment u (page b x i true) (page b x i false) = 0 := by
  have z : parting b u = 0 := by simpa using (parting_pure m).2
  unfold LinkedPair.moment page
  have a t := off_band i (h.fits i t).band
  rw [← parting_ip hu (a _), parting_ip (a _) hu, z]; simp

lemma Choir.centered (h : Choir k b v x) (hk : GoodK k)
    (rows : ∀ p, (bars k b p).ip v = 0) (c) :
    Centered (ideal (major c)) k (page b x (major c) true) (page b x (major c) false) := by
  intro j
  dsimp only
  have e : j = which b ∨ j = which (!b) := by fin_cases j <;> cases b <;> simp [which]
  rcases e with rfl|rfl
  · rw [← h.bar_moment hk _ (y_band ..), ← h.bar_moment hk _ (p_band ..),
      ← yBar, ← pBar]
    constructor
    · rintro rfl
      have y := rows (c, ⟨0, by simp [holes]⟩)
      have p := rows (c, ⟨1, by simp [holes]⟩)
      exact ⟨by simpa [bars] using y, p⟩
    · intro one
      have r := rows (c, ⟨0, by rw [holes, ite_eq_left one]; split <;> decide⟩)
      rw [bars, ite_eq_left rfl, Pins.V.add_ip, Pins.V.smul_ip] at r
      kring +merge [r]
  · rw [h.missing _ (y_band ..) (y_parity ..), h.missing _ (p_band ..) (p_parity ..)]
    simp

end

/-!
## The binding pair quadratic form on two slots

A gap is available after the narrow profile satisfies centering
conditions. For the uncoupled form a gap is available always (by using
the same result at the second harmonic, with one side turned off).
-/

section
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

open Mem.LinkedPair
open scoped House

variable [Request] [Design] [Block] [Book] [UniformPair]

/-- Contribution from the direct cost. -/
def strike (i : Side) (a : Profile) :=
  cost (nominal i) (nominal (other i)) a (ideal (other i)) -
  cost (nominal i) (nominal (other i)) (ideal i) (ideal (other i)) * knorm2 a ^ 2

/-- Contribution from the exchange cost. -/
def chime (k : K) (i : Side) (t s : Bool) (a b : Profile) : K :=
  let p := modelDyad i (plain t) a
  let q := (modelDyad (other i) (plain s) b).turn
  (tide [] (nominal i) (nominal (other i)) (whirl i k) p.u q.u p.v q.v).re

omit [Book] [UniformPair] in
lemma cost_tide (s t a b) : cost s t a b = (tide [] s t 0 a b a b).re := rfl

lemma strike_zero (i) : strike i 0 = 0 := by simp [strike, cost_tide]

lemma strike_scale (i a) (r : K) :
    strike i (r • a) = r ^ 2 * strike i a := by
  simp only [strike, cost_tide, tide_smul_a, tide_smul_c, knorm2_smulK, mul_pow, sq_abs]
  kring

lemma chime_scale (k i t s a b) (r l : K) :
    chime k i t s (r • a) (l • b) = (r * l) * chime k i t s a b := by
  unfold chime modelDyad
  split <;> split <;> simp only [Dyad.turn, tide_smul_a, tide_smul_b, tide_smul_c, tide_smul_e]
    <;> kring

lemma chime_zero_left (k i t s b) : chime k i t s 0 b = 0 := by
  simpa using chime_scale k i t s 0 b 0 1

lemma chime_zero_right (k i t s a) : chime k i t s a 0 = 0 := by
  simpa using chime_scale k i t s a 0 1 0

lemma modelDyad_band (i m) {a} (ha : Band 0 a) :
    Band 0 (modelDyad i m a).u ∧ Band 0 (modelDyad i m a).v := by
  unfold modelDyad
  split
  · exact ⟨ideal_band i, ha⟩
  · exact ⟨ha, ideal_band i⟩

/-- Direct on the pair in chamber c. -/
def soloist (c : Chamber) (a b : Bool → Profile) :=
  (∑ t, strike (major c) (a t)) + ∑ t, strike (minor c) (b t)

def duet (k : K) (c : Chamber) (a b : Bool → Profile) :=
  2 * ∑ t, ∑ s, chime k (major c) t s (a t) (b s)

def both (a b : Bool → Profile) :=
  (∑ t, knorm2 (a t) ^ 2) + ∑ t, knorm2 (b t) ^ 2

/-- Gap estimate: nonnegative quadratic value controlling a norm-square. -/
def HoldsGap (n g : K) : Prop := 0 ≤ g ∧ n ≲ₖ[haze] g

omit [Book] [UniformPair] in
lemma HoldsGap.add {n n' g g'} (h : HoldsGap n g) (h' : HoldsGap n' g') :
    HoldsGap (n + n') (g + g') := by
  unfold HoldsGap at *; kgrow [h, h']

omit [Book] [UniformPair] in
lemma HoldsGap.sum {ι : Type} [Fintype ι] {f g : ι → K}
    (h : ∀ i, HoldsGap (f i) (g i)) :
    HoldsGap (∑ i, f i) (∑ i, g i) :=
  ⟨Finset.sum_nonneg fun i _ => (h i).1, soft_sum_le (fun i => (h i).2) fun i => (h i).1⟩

section
variable [Loom] [Prime] [Blue] [QuadTheory]

lemma chime_flip (k c t s) {a b} (ha : Band 0 a) (hb : Band 0 b) :
    chime k (minor c) s t b a = chime k (major c) t s a b := by
  let p := modelDyad (major c) (plain t) a
  let q := modelDyad (minor c) (plain s) b
  obtain ⟨pa, pb⟩ := modelDyad_band (major c) (plain t) ha
  obtain ⟨qa, qb⟩ := modelDyad_band (minor c) (plain s) hb
  have r := nominal_size (major c)
  have l := nominal_size (minor c)
  have u : Quartet p.u q.v p.v q.u := ⟨pa, qb, pb, qa⟩
  have v : Quartet q.u p.v q.v p.u := ⟨qa, pb, qb, pa⟩
  change (tide [] _ _ (-k) q.u p.v q.v p.u).re = _
  rw [other_minor, v.swap_tide l r, List.map_nil, ← u.flip_tide r l, KC.conj_re]
  rfl

omit [UniformPair] in
lemma cost_flip (i j) {a b} (ha : Band 0 a) (hb : Band 0 b) :
    cost (nominal i) (nominal j) a b = cost (nominal j) (nominal i) b a :=
  congrArg KC.re ((show Quartet a b a b from ⟨ha, hb, ha, hb⟩).swap_tide
    (nominal_size i) (nominal_size j) [] 0)

variable {k : K} {c : Chamber} {a b : Bool → Profile}

lemma chamber_eq (k c) (a b : Bool → Profile) (hb : ∀ t, Band 0 (b t)) :
    soloist c a b + duet k c a b =
      excitation (nominal (major c)) (ideal (major c)) (ideal (minor c)) k
        (a true) (a false) (b true) (b false) := by
  unfold soloist strike
  simp only [other_major, other_minor,
    cost_flip (minor c) (major c) (ideal_band _) (ideal_band _),
    cost_flip (minor c) (major c) (hb _) (ideal_band _), Fintype.sum_bool,
    duet, excitation, KC.add_re]
  simp only [nominal_minor]
  congr 1
  · kring +merge
  · simp only [add_assoc]; rfl

lemma chamber_gap (hk : IntK k)
    (ha : ∀ t, Tgt (ideal (major c)) (a t))
    (hb : ∀ t, Tgt (ideal (minor c)) (b t))
    (he : Centered (ideal (major c)) k (a true) (a false)) :
    HoldsGap (both a b) (soloist c a b + duet k c a b) := by
  rw [chamber_eq k c a b (fun t => (hb t).1)]
  rw [both, Fintype.sum_bool, Fintype.sum_bool, ← add_assoc]
  exact (UniformPair.linked c).gap hk (ha true) (ha false) (hb true) (hb false) he

lemma slotCost_gap
    (ha : ∀ t, Tgt (ideal (major c)) (a t))
    (hb : ∀ t, Tgt (ideal (minor c)) (b t)) :
    HoldsGap (both a b) (soloist c a b) := by
  have e u a b : Centered u 2 a b := by intro; norm_num
  have z i (_ : Bool) : Tgt (ideal i) 0 := ⟨.zero, by simp⟩
  have two : IntK (2 : K) := by rw [show (2 : K) = 1 + 1 by norm_num]; exact IntK.one.add IntK.one
  have g := (chamber_gap two ha (z _) (e _ _ _)).add (chamber_gap two (z _) hb (e _ _ _))
  simpa [both, soloist, duet, strike_zero, chime_zero_left, chime_zero_right] using g

end

/-! ### Gap on a staff -/

def strikes (z : Staff) := ∑ i, ∑ t, strike i (z i t)
def chimes (k : K) (z : Staff) := ∑ i, ∑ t, ∑ s, chime k i t s (z i t) (z (other i) s)
def square (z : Staff) := ∑ i, ∑ t, knorm2 (z i t) ^ 2

lemma strikes_eq (z) : strikes z = ∑ c, soloist c (z (major c)) (z (minor c)) := by
  rw [strikes, sum_sides, ← Finset.sum_add_distrib]; rfl

omit [UniformPair] in
lemma square_eq (z) : square z = ∑ c, both (z (major c)) (z (minor c)) := by
  rw [square, sum_sides, ← Finset.sum_add_distrib]; rfl

section
variable [Loom] [Prime] [Blue] [QuadTheory] {z : Staff}

lemma chimes_eq (k) (hz : ∀ i t, Band 0 (z i t)) :
    chimes k z = ∑ c, duet k c (z (major c)) (z (minor c)) := by
  rw [chimes, sum_sides, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [other_major, other_minor, duet, two_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ =>
    chime_flip _ _ _ _ (hz _ _) (hz _ _)

lemma strikes_gap (hz : ∀ i t, Tgt (ideal i) (z i t)) :
    HoldsGap (square z) (strikes z) := by
  rw [square_eq, strikes_eq]
  exact HoldsGap.sum fun c => slotCost_gap (hz _) (hz _)

lemma chimes_gap {k} (hk : IntK k) (hz : ∀ i t, Tgt (ideal i) (z i t))
    (he : ∀ c, Centered (ideal (major c)) k (z (major c) true) (z (major c) false)) :
    HoldsGap (square z) (strikes z + chimes k z) := by
  rw [square_eq, strikes_eq, chimes_eq k (fun i t => (hz i t).1), ← Finset.sum_add_distrib]
  exact HoldsGap.sum fun c => chamber_gap hk (hz _) (hz _) (he c)

end

omit [Book] [UniformPair] in
lemma centered_scale {u a b k} (h : Centered u k a b) (r : K) :
    Centered u k (r • a) (r • b) := by
  intro j
  obtain ⟨y, p⟩ := h j
  have e z : LinkedPair.moment z (r • a) (r • b) = r • LinkedPair.moment z a b := by
    simp only [LinkedPair.moment, kip2_real_left, kip2_real_right, smul_add]
  dsimp only
  rw [e, e]
  constructor
  · intro n; simp [(y n).1, (y n).2]
  · intro n; kring +merge [p n]

/-! ### Two sets of pages -/

variable [Loom] [Prime] [Rotor] [Through] [House]

/-- Rescaling for `LinkedPair` excitation coordinates. -/
def cord (i : Side) := K.sqrt (toll i)

/-- One parity's profiles projected and rescaled; our inputs to the binding-pair quadratic
form. -/
def deck (z : Bool) (x : Staff) : Staff := fun i t => cord i • page z x i t

lemma toll_pos (i) : 0 < toll i := mul_pos (Blue.f_pos i) (Blue.mass_pos _)

lemma cord_pos (i) : 0 < cord i := K.sqrt_pos.mpr (toll_pos i)

lemma cord_sq (i) : cord i ^ 2 = toll i := K.sq_sqrt (toll_pos i).le

lemma cord_pair (i) : cord i * cord (other i) = amp i * amp (other i) := by
  apply (sq_eq_sq₀ (mul_pos (cord_pos _) (cord_pos _)).le (mul_pos (amp_pos _) (amp_pos _)).le).mp
  simp only [mul_pow, cord_sq, amp_sq, toll, other_other]
  kring

/-- Either with or without coupling of the active parity. -/
def charge (k : K) (b : Bool) (x : Staff) (active : Bool) :=
  (strikes (deck b x) + if active then chimes k (deck b x) else 0) +
    strikes (deck (!b) x)

namespace Choir
variable {k : K} {b : Bool} {x : Staff} {v : pins.V}
variable (h : Choir k b v x)
include h

lemma target (z i t) : Tgt (ideal i) (deck z x i t) := by
  have a := off_target i (h.fits i t).band z
  exact ⟨a.1.const_smul (cord i), by rw [deck, kip2_real_right, page, a.2, smul_zero]⟩

lemma charge_gap (hk : GoodK k) (rows : ∀ p, (bars k b p).ip v = 0) (active) :
    HoldsGap (square (deck b x) + square (deck (!b) x)) (charge k b x active) := by
  refine HoldsGap.add ?_ (strikes_gap (h.target (!b)))
  split
  · exact chimes_gap hk.1 (h.target b) fun c => centered_scale (h.centered hk rows c) _
  · rw [add_zero]; exact strikes_gap (h.target b)

lemma copy (hk : GoodK k) (tx : Trans k b v) (i t) : Copy (x i t) (off i (x i t)) :=
  off_copy i (h.fits i t) (h.null hk tx i t)

lemma deck_size (hk : GoodK k) (tx : Trans k b v) (w : heat k b v = 1) :
    square (deck b x) + square (deck (!b) x) ≐ₖ[haze] 1 := by
  let f i t := toll i * knorm2 (x i t) ^ 2
  let T := ∑ i, ∑ t, f i t
  have pos i t : 0 ≤ f i t := mul_nonneg (toll_pos i).le (sq_nonneg _)
  have pos' i t : 0 ≤ mass (other i) * knorm2 (x i t) ^ 2 :=
    mul_nonneg (Blue.mass_pos _).le (sq_nonneg _)
  have a : T ≐ₖ[haze] 1 := by
    rw [← w, h.heat_eq hk]
    refine soft_sum ?_ (fun i => Finset.sum_nonneg fun _ _ => pos ..)
      (fun i => Finset.sum_nonneg fun _ _ => pos' ..)
    intro i
    refine soft_sum (fun t => ?_) (pos i) (pos' i)
    unfold f toll; kgrow [Blue.f_size i]
  have d : Price 0.9 (T - (square (deck b x) + square (deck (!b) x))) := by
    simp only [T, square, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Price.sum fun i _ => Price.sum fun t _ => ?_
    have c := h.copy hk tx i t
    simp only [deck, page, knorm2_smulK, mul_pow, sq_abs, cord_sq, ← mul_add,
      parting_squares c.next.band b, f, ← mul_sub]
    rw [sq_sub_sq]
    unfold toll
    kgrow [Blue.f_size i, Blue.mass_price (other i), length_diff c.fit.band c.next.band c.err,
      size_of_fit c.fit, size_of_fit c.next]
  kgrow [d, a]

end Choir

end

/-!
## Negativity in the transverse space

We compare the Hessian with the binding pair quadratic forms,
keeping their strict negativity (on the constrained space).
-/

section
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

open scoped House
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through] [UniformPair] [House]

variable {k : K} {b : Bool} {x : Staff} {v : pins.V}

lemma dirModel_strike (i) {u} (hu : Band 0 u) (z) :
    (dirModel i u u 0).re =
      -(strike i (cord i • parting z u) + strike i (cord i • parting (!z) u)) := by
  rw [dirModel, mirror_parts _ _ _ z, strike_scale, strike_scale, cord_sq,
    hu.softZ.integrableZ.kip2_self, ← parting_squares hu z]
  simp only [groundCost, slotCost, surge_zero, strike, cost_tide]
  kring +merge

namespace Choir
variable (h : Choir k b v x) (hk : GoodK k) (tx : Trans k b v)
include h hk tx

lemma direct_shadow (i t) {l} (hl : GoodK l) :
    High 0 ((direct i l (x i t) (x i t)).re +
      (strike i (deck b x i t) + strike i (deck (!b) x i t))) := by
  have p := h.copy hk tx i t
  have r : High 0 ((direct i l (x i t) (x i t)) -
      dirModel i (off i (x i t)) (off i (x i t)) 0).re :=
    by kgrow [(direct_dirModel hl i p p).price]
  rw [KC.sub_re, dirModel_strike i p.next.band b, sub_neg_eq_add] at r
  exact r

lemma kickDir_shadow (i t) :
    High 0 ((∑ j, ∑ s, (kickDir k i j (plain t) (plain s) (x i t) (x j s)).re) +
      (strike i (deck b x i t) + strike i (deck (!b) x i t))) := by
  rw [Finset.sum_eq_single i]
  · cases t
    · simpa [Fintype.sum_bool, kickDir_same, note_plain] using h.direct_shadow hk tx i false hk.neg
    · simpa [Fintype.sum_bool, kickDir_same, note_plain] using h.direct_shadow hk tx i true hk
  · intro j _ e; simp [kickDir_other e.symm]
  · simp

lemma page_modelDyad (z i t m) : (modelDyad i m (page z x i t)).OK := by
  have a : Sideband.Fit (page z x i t) := parting_fit (h.copy hk tx i t).next z
  unfold modelDyad
  split
  · exact ⟨ideal_fit i, a⟩
  · exact ⟨a, ideal_fit i⟩

/-- The binding exchange operates only on the active pages. -/
lemma kickEx_chime (low : Price 0 k) (i t s) :
    High 0 ((kickEx k b i (other i) (plain t) (plain s) (x i t) (x (other i) s)).re +
      chime k i t s (deck b x i t) (deck b x (other i) s)) := by
  let p := modelDyad i (plain t) (page b x i t)
  let q := (modelDyad (other i) (plain s) (page b x (other i) s)).turn
  have a : p.OK := h.page_modelDyad hk tx ..
  have c : q.OK := (h.page_modelDyad hk tx ..).turn
  have keys : FitQuartet p.u q.u p.v q.v := ⟨a.1, c.1, a.2, c.2⟩
  let T := tide [] (nominal i) (nominal (other i)) (whirl i k) p.u q.u p.v q.v
  have e := kickEx_classKick hk low b (h.ready i t) (h.ready (other i) s)
    (h.copy hk tx ..) (h.copy hk tx ..)
  rw [ite_eq_left rfl, classKick_trans _ _ _ _ _ _ _ _ (h.null hk tx i t)] at e
  have blur := (keys.sheet [] i (other i) (whirl i k)).beat_plain hk (low_step low) t s
  rw [surge_zero] at blur
  have d : kickEx k b i (other i) (plain t) (plain s) (x i t) (x (other i) s) =[∼0.9]
      (amp i * amp (other i)) • (0 - T) :=
    e.trans ((Blur.rfl.sub (blur.mono (by kgrow []))).scale0
      (by kgrow [amp_price i, amp_price (other i)]))
  rw [deck, deck, chime_scale, cord_pair]
  change High 0 (_ + (amp i * amp (other i)) * T.re)
  have z := d.price
  rw [zero_sub, smul_neg, sub_neg_eq_add] at z
  rw [← KC.smul_re, ← KC.add_re]
  kgrow [z]

variable {active : Bool} (low : active = true ↔ Price 0 k)
include low

lemma kickEx_shadow (i t s) :
    High 0 ((∑ j, (kickEx k b i j (plain t) (plain s) (x i t) (x j s)).re) +
      if active then chime k i t s (deck b x i t) (deck b x (other i) s) else 0) := by
  split
  · rename_i a
    have p := low.mp a
    let z := chime k i t s (deck b x i t) (deck b x (other i) s)
    change High _ (_ + z)
    rw [show z = ∑ j, if j = other i then z else 0 by simp, ← Finset.sum_add_distrib]
    apply High.sum
    intro j _
    split
    · subst j; exact h.kickEx_chime hk tx p i t s
    rename_i e
    kgrow [kickEx_far hk p b (h.ready i t) (h.ready j s) (h.null hk tx i t) e]
  · rename_i a
    rw [add_zero]
    apply High.sum
    intro j _
    kgrow [kickEx_hi hk (low.not.mp a) b (h.ready i t) (h.ready j s)]

lemma entry_shadow : High 0 ((entry k b v v).re + charge k b x active) := by
  have d : High 0 ((∑ i, ∑ t, ∑ j, ∑ s,
      (kickDir k i j (plain t) (plain s) (x i t) (x j s)).re) +
      (strikes (deck b x) + strikes (deck (!b) x))) := by
    simp only [strikes, ← Finset.sum_add_distrib]
    exact High.sum fun i _ => High.sum fun t _ => h.kickDir_shadow hk tx i t
  have z : High 0 ((∑ i, ∑ t, ∑ j, ∑ s,
      (kickEx k b i j (plain t) (plain s) (x i t) (x j s)).re) +
      if active then chimes k (deck b x) else 0) := by
    have e : (if active then chimes k (deck b x) else 0) =
        ∑ i, ∑ t, ∑ s, if active then chime k i t s (deck b x i t) (deck b x (other i) s)
          else 0 := by cases active <;> simp [chimes]
    rw [e, ← Finset.sum_add_distrib]
    apply High.sum
    intro i _
    rw [← Finset.sum_add_distrib]
    apply High.sum
    intro t _
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact High.sum fun s _ => h.kickEx_shadow hk tx low i t s
  rw [h.parts hk]
  simp only [entry_sum hk, test_sum, kick_split, KC.re_sum, KC.add_re, Finset.sum_add_distrib]
  rw [charge, add_right_comm (strikes _), add_add_add_comm]
  exact d.add z

omit low in
lemma negative_unit (rows : ∀ p, (bars k b p).ip v = 0) (w : heat k b v = 1)
    {L} (hL : Price 0 L) :
    (v.ip (H L k b v)).re ≤ 0 ∧ (1 : K) ≲ₖ[haze] (v.ip (H L k b v)).re := by
  classical
  let a := decide (Price 0 k)
  let c := charge k b x a
  have z := h.entry_shadow hk tx (show a = true ↔ Price 0 k from decide_eq_true_iff)
  have g := trans_detune hL hk b (h.cast.thin hk) tx (heat_unit_price hk w)
  have d : High 0 ((v.ip (H L k b v)).re + c) := by
    rw [← sub_add_cancel (v.ip (H L k b v)).re (entry k b v v).re, add_assoc, ← KC.sub_re]
    refine High.add ?_ z
    unfold entry; kgrow [g]
  obtain ⟨n, r⟩ := h.charge_gap hk rows a
  have scale : (1 : K) ≲ₖ[haze] c := (h.deck_size hk tx w).symm.1.trans r
  change 0 ≤ c at n
  kgrow [n, scale, d]

end Choir

lemma negative (hk : GoodK k) (hv : Thin v) (tx : Trans k b v)
    (rows : ∀ p, (bars k b p).ip v = 0) {L} (hL : Price 0 L) :
    (v.ip (H L k b v)).re ≤ 0 ∧ heat k b v ≲ₖ[haze] (v.ip (H L k b v)).re := by
  by_cases e : v = 0
  · rw [e, Pins.V.zero_ip, heat_zero hk]; kgrow []
  obtain ⟨a, u, n, rfl, w, hu, t⟩ := normalize hk hv tx e
  obtain ⟨x, h⟩ := choir hk b hu (heat_unit_price hk w)
  have r p : (bars k b p).ip u = 0 := by
    have g := rows p
    rw [Pins.V.ip_ksmul, ← KC.smul_def, smul_eq_zero_iff_right n] at g
    exact g
  have f : H L k b (a • u) = a • H L k b u :=
    (FanTheory.good hL .zero hk b).herm.map_ksmul _ _
  rw [f, Pins.V.ip_ksmul, Pins.V.ksmul_ip, ← KC.smul_def, ← KC.smul_def, KC.smul_re, KC.smul_re,
    ← mul_assoc, heat_scale hk, w]
  kgrow [h.negative_unit hk t r w hL]

lemma negative_far (hk : GoodK k) (hl : 1 < |k|) (hv : Thin v) (tx : Trans k b v) :
    (entry k b v v).re ≤ 0 ∧ heat k b v ≲ₖ[haze] (entry k b v v).re := by
  refine negative hk hv tx (fun p => False.elim ?_) .zero
  have h := p.2.isLt
  have z : k ≠ 0 := by kgrow [hl]
  have g : holes k = 0 := by rw [holes, ite_eq_right z, ite_eq_right hl.ne']
  exact (Nat.not_lt_zero _) (h.trans_le g.le)

/-! ### Pale contract -/

theorem makeTheory : Theory where
  tame := seed_tame
  norm_seed := seed_norm
  even i := (even_seed i).mono (by kgrow [])
  ray_seed i := (seed_spec i).2
  fit_ray i _ hk b _ hu := fit_ray i hk b hu
  kip2_ray i _ hk b _ _ hu hv := kip2_ray i hk b hu hv
  rays hk b v hv :=
    let ⟨_, _, c⟩ := cast hk b hv
    ⟨_, _, c.plus, c.minus, c.lift hk⟩
  lift_law hk b _ _ hx hy := by
    have c := cast_lift hk b hx hy
    exact ⟨c.thin hk, funext c.emit, funext c.echo, ((c.twist hk).lift hk).symm,
      (c.flip.lift hk.neg).symm, fun _ _ h g => c.ip hk (cast_lift hk b h g)⟩
  thin_R hk b i := (cast_R hk b i).thin hk
  thin_P hk b i := (cast_P hk b i).thin hk
  ip_R := ip_R
  ip_P := ip_P
  ip_R_P := ip_R_P
  J_P := J_P
  sharp_R := sharp_R
  sharp_P := sharp_P
  heat_law hk b v := ⟨heat_nonneg, thermal hk b v⟩
  spin hL hk hs := spin hL hk (by kgrow [hs])
  aim_icon := aim_icon
  aim_bend := aim_bend
  aim_trans := aim_trans
  aim_price := aim_price
  straddle := straddle
  straddle_trans := straddle_trans
  sample i _ _ hu hv :=
    ⟨(sample_pot i hu hv).1, (sample_pot i hu hv).2, fun _ h => sample_pair h hu hv⟩
  confine {k} hk b := by
    refine ⟨bars k b, thin_bars hk b, ?_, fun _ hL _ hx tx r => negative hk hx tx r hL⟩
    rintro rfl v h p
    have d := FanTheory.ip_sharp (bars 0 b p) v
    simpa only [sharp_bars, h, map_zero] using d

omit [House] in
theorem makeHouse
    [Blue] [FanTheory] [QuadTheory] [Kinematics] [MomentTheory] [IntegrationTheory]
    [ArcTheory] [TubeTheory] [KIPTheory] [AFTheory] [PrimeLaws] [PoseTheory]
    [SidebandTheory] [SobTheory] [Image] [GenericTheory] [LinChangeTheory]
    [CLogTheory] [KmanTheory] [ElemTheory] :
    House := by
  constructor <;> infer_instance

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Pale.makeHouse
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Pale.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale
