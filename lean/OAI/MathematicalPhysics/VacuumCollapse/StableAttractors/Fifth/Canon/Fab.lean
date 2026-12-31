module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.FabDiagonal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

/-!
# Mean-pair phase corrections

Rephase by solving eikonal at the *other* neutral pair. Algebraically
this is a differential-ring isomorphism with the derivative on the
new side using the corrected carrier axes in place of the originals.
The corresponding triple amplitudes are now bounded: the source
(after trimming the triples) is regular thanks to the improved null
cancellation, and inversion of the triple diagonal gains the fast
scale as before.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Fab

set_option autoImplicit false

open ER Finset
open Ring (inverse)

variable {R : Type} [CommRing R] [Algebra ℚ R] {D : Diff (Fin 4) R}
variable {W : Worth R} {ι : Type}

open scoped ER.Tensor Price Reckon

/-! ## High-degree shears -/

section

omit [Algebra ℚ R]

variable {m n : ℕ} {x y : Band R}

def Depth (n : ℕ) (x : Band R) : Prop :=
  ∀ s : Chord, s.card < n → x.coeff s = 0

namespace Depth

theorem any : Depth 0 x := fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem zero (h : Depth n x) (hn : 4 < n) : x = 0 := by
  ext s
  apply h s
  have a := card_le_card (subset_univ s)
  rw [card_slot_univ] at a
  exact lt_of_le_of_lt a hn

theorem mul (h : Depth m x) (k : Depth n y) : Depth (m+n) (x*y) := by
  intro s hs
  rw [Nil.coeff_mul]
  refine sum_eq_zero fun t ht => ?_
  have := card_sdiff_add_card_eq_card (mem_powerset.mp ht)
  by_cases a : t.card < m
  · rw [h t a, zero_mul]
  rw [k _ (by omega), mul_zero]

theorem spin (h : Depth n x) (j) : Depth n (spin j x) := by
  intro s hs
  rw [coeff_spin, h s hs, mul_zero]

theorem one_spin (j) : Depth 1 (Canon.spin j x) := by
  intro s hs
  have : s = ∅ := card_eq_zero.mp (by omega)
  simp [this, coeff_spin]

theorem diff (h : Depth n x) (t : D.Twist Slot) (i) : Depth n (t.diff i x) := by
  intro s hs
  simp [t.coeff_diff, h s hs]

end Depth

def shear (t : Bool → Band R) (x : Band R) : Band R :=
  ∑ j, t j * spin j x

variable {t : Bool → Band R}

theorem deep_shear (h : ∀ j, Depth m (t j)) (k : ∀ j, Depth n (spin j x)) :
    Depth (m+n) (shear t x) := by
  intro s hs
  rw [shear, Nil.coeff_sum]
  exact sum_eq_zero fun j _ => (h j).mul (k j) s hs

theorem shear_neutral (h : ∀ j, Only 0 (t j)) (x : Band R) :
    select 0 (shear t x) = 0 := by
  simp [shear, select_add, (h _).select_mul]

theorem shear_diag (h : ∀ j, Depth 2 (t j)) {s a} (f : Nil.Face s x a) :
    (shear t x).coeff s = 0 := by
  rw [shear, Nil.coeff_sum]
  refine sum_eq_zero fun j _ => ?_
  have g : Nil.Face s (spin j x) ((charge j s : R) * a) :=
    ⟨by rw [coeff_spin, f.coeff], fun t ht => by rw [coeff_spin, f.lower _ ht, mul_zero]⟩
  rw [(g.mul_left _).coeff, show Nil.base (t j) = 0 from h j ∅ (by simp), zero_mul]

variable (t) (x y : Band R)

theorem shear_add : shear t (x+y) = shear t x + shear t y := by
  simp only [shear, spin_add, mul_add, sum_add_distrib]

theorem shear_sub : shear t (x-y) = shear t x - shear t y := by
  simp only [shear, spin_sub, mul_sub, sum_sub_distrib]

theorem shear_mul : shear t (x*y) = shear t x * y + x * shear t y := by
  simp only [shear, spin_mul, sum_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem shear_zero : shear t 0 = 0 := by simp [shear]

theorem shear_C (x : R) : shear t (Nil.C x) = 0 := by
  simp [shear, Only.C.spin_zero]

theorem spin_diff (l : D.Twist Slot) (j k) :
    spin j (l.diff k x) = l.diff k (spin j x) := by
  ext
  have int (z : ℤ) : D k (z : R) = 0 := by cases z <;> simp [D.add, D.neg]
  simp [coeff_spin, l.coeff_diff, D.mul, int]
  ring

theorem diff_shear (l : D.Twist Slot) (k) :
    l.diff k (shear t x) = shear (fun j => l.diff k (t j)) x + shear t (l.diff k x) := by
  simp only [shear, l.diff.sum, l.diff.mul, sum_add_distrib, spin_diff]

end

variable (r : Rig D) (ζ : Bool → R)

def liftP (j : Bool) : Four (Band R) := vecMap Nil.C (r.P j)

def fast (j : Bool) : Band R := Nil.C (inverse r.h * r.I j)

private theorem freq_exp (s : Chord) (k) :
    r.high.freqAt s k = r.low.freqAt s k +
      ∑ j, inverse r.h * r.I j * r.P j k * (charge j s : R) := by
  simp only [Diff.Twist.freqAt, charge, Int.cast_sum, mul_sum]
  rw [sum_comm (t := s), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp [Rig.high, Rig.imag, slotSign]
  split <;> rfl

theorem high_exp (k) (x : Band R) :
    r.high.diff k x = r.low.diff k x +
      shear (fun j => fast r j * liftP r j k) x := by
  ext s
  simp only [Nil.coeff_add, Diff.Twist.coeff_diff, freq_exp, add_mul, sum_mul,
    ← add_assoc, shear, fast, liftP, vecMap, ← map_mul, Nil.coeff_sum]
  simp only [Nil.coeff_C_mul, coeff_spin, mul_assoc]

def slip (j : Bool) : Band R := Nil.single (both (!j)) (ζ j)

omit [Algebra ℚ R] in
theorem slip_only (j) : Only 0 (slip ζ j) := by
  intro s h
  have : s ≠ both (!j) := by rintro rfl; simp at h
  simp [slip, this]

def shift (j : Bool) : Four (Band R) := fun k => r.low.diff k (slip ζ j)

def axis (j : Bool) : Four (Band R) := liftP r j + shift r ζ j

def tie (j : Bool) : Band R := fast r j * slip ζ j

theorem deep_tie (j) : Depth 2 (tie r ζ j) := by
  refine Depth.any.mul (n := 2) ?_
  intro s h
  have : s ≠ both (!j) := by rintro rfl; simp at h
  simp [slip, this]

theorem tied (j) : Only 0 (tie r ζ j) := by
  have hf : Only 0 (fast r j) := .C
  simpa only [add_zero, tie] using hf.mul (slip_only ζ j)

theorem dtie (k j) :
    r.high.diff k (tie r ζ j) = fast r j * shift r ζ j k := by
  rw [high_exp]
  simp only [shear, (tied r ζ j).spin_zero, mul_zero, sum_const_zero, add_zero]
  have : r.low.diff k (fast r j) = 0 := by
    rw [fast, r.low.diff_C, D.mul, r.const_inverse, r.const_I]; simp
  rw [tie, r.low.diff.mul, this, zero_mul, zero_add]
  rfl

theorem deep3 (x : Band R) : Depth 3 (shear (tie r ζ) x) :=
  deep_shear (deep_tie r ζ) Depth.one_spin

theorem shear_shear {t : Bool → Band R} (h : ∀ j, Depth 2 (t j)) (x : Band R) :
    shear t (shear (tie r ζ) x) = 0 :=
  (deep_shear h (deep3 r ζ x).spin).zero (by decide)

/-- Slot-amplitude change under the corrected carrier phase: first-order
in `tie` is enough by degree. -/
def rephase : Band R →+* Band R where
  toFun x := x - shear (tie r ζ) x
  map_zero' := by rw [shear_zero, sub_zero]
  map_one' := by rw [← map_one (Nil.C (ι := Slot) (R := R)), shear_C, sub_zero]
  map_add' x y := by rw [shear_add]; abel
  map_mul' x y := by
    rw [shear_mul, sub_mul, mul_sub, mul_sub,
      ((deep3 r ζ x).mul (deep3 r ζ y)).zero (by decide)]
    abel

theorem rephase_apply (x : Band R) :
    rephase r ζ x = x - shear (tie r ζ) x := rfl

theorem rephase_C (x : R) : rephase r ζ (Nil.C x) = Nil.C x := by
  rw [rephase_apply, shear_C, sub_zero]

theorem rephase_onto : Function.Surjective (rephase r ζ) := by
  intro x
  refine ⟨x + shear (tie r ζ) x, ?_⟩
  rw [rephase_apply, shear_add, shear_shear _ _ (deep_tie r ζ)]
  abel

theorem rephase_center (x : Band R) :
    select 0 (rephase r ζ x) = select 0 x := by
  rw [rephase_apply, select_sub, shear_neutral (tied r ζ), sub_zero]

theorem shallow {s : Chord} (h : s.card < 3) (x : ι → Band R) :
    coeffV (vecMap (rephase r ζ) x) s = coeffV x s := by
  funext i
  rw [coeffV, coeffV, vecMap, rephase_apply, Nil.coeff_sub, deep3 r ζ _ _ h, sub_zero]

theorem rephase_line {x : Sheet (Band R)} (h : Lineup r.base x) :
    Lineup r.base (vecMap (rephase r ζ) x) :=
  h.map_center (rephase_center r ζ) (rephase_C r ζ)

def track (k : Fin 4) (x : Band R) : Band R :=
  r.high.diff k x + shear (fun j => r.high.diff k (tie r ζ j)) x

private theorem deep_dt (k j) : Depth 2 (r.high.diff k (tie r ζ j)) :=
  (deep_tie r ζ j).diff _ _

theorem track_rephase (k) (x : Band R) :
    track r ζ k (rephase r ζ x) = rephase r ζ (r.high.diff k x) := by
  rw [rephase_apply, rephase_apply, track, shear_sub, shear_shear _ _ (deep_dt r ζ k),
    r.high.diff.sub, diff_shear]
  abel

/-- Differential using corrected carrier axes. Still triangular in
slots with unchanged diagonal. -/
def turn : Diff (Fin 4) (Band R) where
  D := track r ζ
  add i x y := by
    simp only [track, r.high.diff.add, shear_add]; abel
  mul i x y := by
    simp only [track, r.high.diff.mul, shear_mul, add_mul, mul_add]; abel
  swap i j x := by
    obtain ⟨y, rfl⟩ := rephase_onto r ζ x
    simp only [track_rephase]
    rw [r.high.diff.swap]

theorem turn_tri : (turn r ζ).Tri D r.high.freqAt where
  empty := r.high.freqAt_empty
  coeff i _ x _ h := by
    change (track r ζ i x).coeff _ = _
    rw [track, Nil.coeff_add, shear_diag (deep_dt r ζ i) h, add_zero]
    exact r.high.tri.coeff i h

def carry (k : Fin 4) (j : Bool) : Band R :=
  fast r j * axis r ζ j k

theorem turn_eq (k) (x : Band R) :
    turn r ζ k x = r.low.diff k x + shear (carry r ζ k) x := by
  change track _ _ _ _ = _
  rw [track, high_exp]
  simp only [shear, dtie, carry, axis, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
  abel

theorem axis_only (j) : OnlyV 0 (axis r ζ j) :=
  fun k => Only.C.add (r.low.stable (slip_only ζ j) k)

theorem axis_curl (j) : r.low.diff.CurlFree (axis r ζ j) := by
  refine Diff.CurlFree.add ?_ (fun i k => r.low.diff.swap i k _)
  intro i k
  unfold liftP vecMap
  rw [r.low.diff_C, r.low.diff_C, r.P_closed j i]

theorem axis_cut (j) :
    vecMap (Nil.cut (both j)) (axis r ζ j) = liftP r j := by
  have a : Nil.cut (both j) (slip ζ j) = 0 := by
    have h : ¬ both (!j) ⊆ both j :=
      fun h => by simpa using h (show (!j, true) ∈ both (!j) by simp)
    ext
    simp only [slip, Nil.coeff_cut, Nil.coeff_single, Nil.coeff_zero, ite_eq_right_iff]
    rintro k rfl; exact (h k).elim
  funext k
  rw [vecMap, axis, Pi.add_apply, RingHom.map_add, shift, ← r.low.diff_cut, a,
    r.low.diff.zero, add_zero, liftP, vecMap]
  ext s
  rw [Nil.coeff_cut, Nil.coeff_C]
  split
  · rfl
  rw [ite_eq_right]
  rintro rfl; exact ‹¬ _› (empty_subset _)

def fresh (x : Sheet (Band R)) : Sheet (Band R) := vecMap (rephase r ζ) x

def rephrase : RateLink 0 r.high.diff (turn r ζ) :=
  .graph (rephase r ζ) (fun k x => (track_rephase r ζ k x).symm)

theorem rephrase_fields {x} (h : Lineup r.base x) :
    (rephrase r ζ).Fields x (fresh r ζ x) :=
  (h.good r.good).graph _ _

theorem rephrase_eq {v w : ι → Band R} {a} (h : (rephrase r ζ).vec a v w) :
    vecMap (rephase r ζ) v = w := funext h

theorem force_invariant {x} (h : Lineup r.base x) :
    coeffV ((fresh r ζ x).F (turn r ζ)) univ =
      coeffV (x.F r.high.diff) univ := by
  have eq : vecMap (rephase r ζ) (x.F r.high.diff) = (fresh r ζ x).F (turn r ζ) :=
    rephrase_eq r ζ (rephrase_fields r ζ h).F
  rw [← eq, coeffV_of_center (rephase_center r ζ) grade_univ]

def center (x : Sheet (Band R)) : Sheet (Band R) := vecMap (select 0) x

theorem fresh_center (x) : center (fresh r ζ x) = center x :=
  funext fun i => rephase_center r ζ (x i)

omit [Algebra ℚ R] in
theorem center_line {b : Sheet R} {x} (h : Lineup b x) : Lineup b (center x) := h.center_only

/-! ## Pair eikonal -/

variable {x : Sheet (Band R)}

theorem center_quad (h : Lineup r.base x) {A} (m : OnlyV 0 A) :
    Only 0 (Raw.quad (center x).u A) := by
  have c : OnlyV 0 (center x) := fun _ => select_only _ _
  let q := Raw.quad (center x).u A
  suffices r.low.stable.link.rel 0 q q from this
  unfold q
  reckon [m.links r.low.stable, r.low.stable.fields c ((center_line h).good r.good)]

def target (x : Sheet (Band R)) (j : Bool) : R :=
  (Raw.quad (center x).u (liftP r j)).coeff (both (!j))

def covector (j : Bool) (z : R) : Four R :=
  fun k => D k z + r.i * r.a (!j) k * z

def response (j : Bool) (z : R) : R :=
  Raw.bil r.base.u (covector r j z) (r.P j + r.P j)

/-- Carrier phase corrections satisfying the pair eikonal equations. -/
def Plumb (x : Sheet (Band R)) : Prop :=
  ∀ j, response r j (ζ j) = -target r x j

private theorem face_shift (j) :
    Nil.FaceV (both (!j)) (shift r ζ j) (covector r j (ζ j)) := by
  have e : r.low.freqAt (both (!j)) = r.i • r.a (!j) := by
    funext k
    simp [Diff.Twist.freqAt, both, Rig.low]
  intro k
  have a := r.low.tri.diff k (Nil.Face.single (both (!j)) (ζ j))
  rw [e] at a
  exact a

private theorem split_quad (u : Ten R) (p q : Four R) :
    Raw.quad u (p+q) = Raw.quad u p + Raw.bil u q (p+q+p) := by
  ein_tensor [Raw.quad, Raw.bil]

-- Cancel a neutral error x with a pair correction y.

omit [Algebra ℚ R] in
private theorem pair_cancel {i : Bool} {x y : Band R} {z : R} (m : Only 0 x) (zero : Nil.base x = 0)
    (f : Nil.Face (both i) y z) (resp : z = -x.coeff (both i)) :
    Nil.cut (both i) (x+y) = 0 := by
  have error : Nil.Face (both i) x (x.coeff (both i)) := by
    refine ⟨rfl, ?_⟩
    intro t ht
    by_cases e : grade t = 0
    · have l := card_lt_card ht
      rcases (grade_zero t).mp e with rfl | ⟨_, rfl⟩ | rfl
      · exact zero
      · simp at l
      · simp at l
    · exact m t e
  rw [← Nil.Face.cut_zero]
  simpa [resp] using error.add f

open RateLink in
theorem axis_null (h : Lineup r.base x) (p : Plumb r ζ x)
    (j) (n : Raw.quad r.base.u (r.P j) = 0) :
    Nil.cut (both (!j)) (Raw.quad (center x).u (axis r ζ j)) = 0 := by
  let P := face D (both (!j))
  have hu : P.vec 0 (center x).u r.base.u :=
    (face_fields _ _ ((center_line h).good r.good) (center_line h).base).u
  have hv : P.vec 0 (liftP r j) (r.P j) := fun _ => face_zero.mpr (Nil.base_C _)
  have hs : P.vec 1 (shift r ζ j) (covector r j (ζ j)) := face_vec.mpr (face_shift r ζ j)
  have ha : P.vec 0 (liftP r j + shift r ζ j) (r.P j) := by
    intro k
    apply face_zero.mpr
    rw [Pi.add_apply, RingHom.map_add, face_zero.mp (hv k),
      (face_shift r ζ j k).base (card_pos.mp (by simp)), add_zero]
  have initial : P.rel 0
      (Raw.quad (center x).u (liftP r j)) (Raw.quad r.base.u (r.P j)) := by reckon
  have correction : P.rel 1
      (Raw.bil (center x).u (shift r ζ j) (liftP r j + shift r ζ j + liftP r j))
      (response r j (ζ j)) := by unfold response; reckon
  rw [axis, split_quad]
  exact pair_cancel (center_quad r h (A := liftP r j) (fun _ => .C))
    ((face_zero.mp initial).trans n) (face_one.mp correction) (p j)

variable {e d : ℝ}

private def tone (j : Bool) : R :=
  2 * r.i * Raw.bil r.base.u (r.a (!j)) (r.P j)

private theorem response_diff (j) (z : R) :
    response r j z - tone r j * z =
    Raw.bil r.base.u (fun k => D k z) (r.P j + r.P j) := by
  ein_tensor [response, tone, covector, Raw.bil]

private theorem response_sub (j) (z w : R) :
    response r j (z-w) = response r j z - response r j w := by
  ein_tensor [response, covector, Raw.bil, D.sub]

private theorem sounding (t : r.Stage W e d r.base) (j) :
    Elliptic W 0 (fun x : Unit → R => fun i => response r j (x i)) := by
  refine ⟨fun z w => funext fun i => response_sub r j (z i) (w i),
    d-e, sub_neg.mpr t.lt, tone r j, ?_, ?_⟩
  · simpa [tone] using (Stamp.two.mul t.i_stamp).mul (t.across_stamp j)
  intro a z c i
  change W.pay _ (response _ _ _ - _ * _)
  rw [response_diff]
  reckon [t.slope, t.funded, t.sized.P]

theorem plumb_exists (t : r.Stage W e d r.base) (h : All W) (b : W.Complete)
    (x : Sheet (Band R)) : ∃ ζ, Plumb r ζ x := by
  choose z hz using fun j => (sounding r t j).solve b h (fun _ => -target r x j)
  exact ⟨fun j => z j (), fun j => congrFun (hz j) ()⟩

theorem slip_cost (t : r.Stage W e d r.base) (h : All W) (g : Plumb r ζ x)
    {p} (m : (center x).Funded (W.nil p) (d-e)) (j) :
    (W.nil p).pay 0 (slip ζ j) := by
  have a : (W.nil p).pay 0 (Raw.quad (center x).u (liftP r j)) := by
    have P : (W.nil p).vec 0 (liftP r j) := fun _ => (t.sized.P j _).embed _
    reckon
  intro s
  rw [slip, Nil.coeff_single]
  split
  case isFalse => exact .zero
  subst s
  let z (_ : Unit) := ζ j
  have hf : W.vec (0+fare p (both (!j))) (fun i => response r j (z i)) := by
    intro i
    change W.pay _ (response r j (ζ j))
    rw [g j]
    exact (a _).neg
  exact ((sounding r t j).bound (h.vector z) hf ()).mono (by unfold fare; price)

/-! ## Trimmed wave source algebra -/

theorem deflect {y z : Sheet R} (hy : y.Funded W d) (hz : z.Funded W d)
    {A} (ha : W.vec 0 A) (h : W.vec e (y.g - z.g)) :
    W.pay e (Raw.quad y.u A - Raw.quad z.u A) := by
  have eq : Raw.quad y.u A - Raw.quad z.u A =
      -Raw.bil (y.g - z.g) (Raw.mv y.u A) (Raw.mv z.u A) := by
    ein_tensor [Raw.quad, Raw.bil, Raw.mv] with [hy.toGood.inv, hz.toGood.inv]
  rw [eq]
  reckon

theorem F_integral {y : Sheet R} (hy : y.Funded W 0)
    (first : ∀ i, W.vec 0 (vecMap (D i) y.g))
    (aux : ∀ i, W.vec 0 (vecMap (D i) y.a))
    (second : ∀ a, W.pay 0 (∑ k, ∑ l, unpack y.u k l * D k (D l (y.g a)))) :
    W.vec 0 (y.F D) := by
  have : W.vec 0 (Raw.wave y.u (y.inp D).q) := second
  change W.vec 0 (y.r • (Raw.wave y.u (y.inp D).q +
    Raw.low y.g y.u (fun i => vecMap (D i) y.g) y.a
      (fun i => vecMap (D i) y.a) y.lam y.f))
  reckon

-- Neutral quad vanishing on the opposite pair cannot multiply a
-- charged wave on this beam.

omit [Algebra ℚ R] in
theorem cancel_spin (j : Bool) {q : Band R} (m : Only 0 q)
    (n : Nil.cut (both (!j)) q = 0) (x : Band R) :
    q * spin j x = 0 := by
  rw [mul_comm, ← m.spin_cut, n, mul_zero]

theorem spin_carry (i k j) : spin i (carry r ζ k j) = 0 := by
  have m : Only 0 (fast r j) := .C
  rw [carry, spin_mul, m.spin_zero, (axis_only r ζ j k).spin_zero]
  simp

theorem spin_burst (i k) (x : Band R) :
    spin i (shear (carry r ζ k) x) =
      ∑ j, carry r ζ k j * spin i (spin j x) := by
  simp [shear, spin_add, spin_mul, spin_carry]

/-- Fast-fast part of the wave. -/
def clash (u : Ten (Band R)) (x : Band R) : Band R :=
  ∑ i, ∑ j, fast r i * fast r j *
    (Raw.bil u (axis r ζ i) (axis r ζ j) * spin i (spin j x))

theorem clash_eq (u : Ten (Band R)) (x : Band R) :
    ∑ k, ∑ l, unpack u k l * shear (carry r ζ k) (shear (carry r ζ l) x) =
      clash r ζ u x := by
  have h (t s : Bool → Band R) : shear t (shear s x) =
      ∑ i, t i * spin i (shear s x) := rfl
  simp_rw [h, spin_burst]
  ein_tensor [clash, carry, Raw.bil]

theorem wave_split (u : Ten (Band R)) (x : Band R) :
    (∑ k, ∑ l, unpack u k l * turn r ζ k (turn r ζ l x)) =
      (∑ k, ∑ l, unpack u k l * (r.low.diff k (turn r ζ l x) +
        shear (carry r ζ k) (r.low.diff l x))) +
      clash r ζ u x := by
  simp only [← clash_eq, ← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [turn_eq, turn_eq, shear_add, ← add_assoc]

/-! ## Triple estimate -/

/-- Trim the original sheet's metric beyond pairs. -/
def trim (x : Sheet (Band R)) : Sheet (Band R) :=
  mix r.base (fun i => ⟨fun s => if s.card < 3 then (x.g i).coeff s else 0⟩)

theorem coeff_trim (s) : coeffV (trim r x).g s =
    if s.card < 3 then coeffV x.g s else 0 := by
  funext i
  change (if s.card < 3 then _ else 0) = _
  split <;> rfl

theorem fresh_shallow {s : Chord} (h : s.card < 3) :
    coeffV (fresh r ζ x).g s = coeffV x.g s := shallow r ζ h x.g

omit [Algebra ℚ R] in
theorem center_metric (s) : coeffV (center x).g s =
    if grade s = 0 then coeffV x.g s else 0 := coeffV_select x.g s 0

theorem rephase_chop (y : Band R) :
    Nil.chop (rephase r ζ y) = rephase r ζ (Nil.chop y) := by
  have a (j) : spin j (Nil.chop y) = spin j y := by
    ext s
    rcases eq_or_ne s univ with rfl|n <;> simp [*, coeff_spin]
  ext s
  rcases eq_or_ne s univ with rfl|n
  · have k := rephase_center r ζ (Nil.chop y)
    have l := congrArg (fun z => z.coeff univ) k
    simp [coeff_select] at l
    simp [l]
  · simp [rephase_apply, shear, a, n]

structure Storm (r : Rig D) (ζ : Bool → R) (x : Sheet (Band R))
    (W : Worth R) (p : Slot → ℝ) (e d : ℝ) : Prop
    extends r.Stage W e d r.base, Lineup r.base x where
  null (j) : Raw.quad r.base.u (r.P j) = 0
  plumb : Plumb r ζ x
  prices : All W
  single (j) : W.vec (p j + (e-1)) (coeffV x.g {j})
  residual : Covered W p (-200) (x.F r.high.diff)

namespace Storm

variable {r ζ} {p : Slot → ℝ} (h : Storm r ζ x W p e d)
include h

theorem rough : Dirty r W e d r.base x p :=
  ⟨h.toStage, h.toLineup, fun _ => h.prices.vector _, h.single,
    fun s off => (h.residual s off.proper).mono (by price)⟩

theorem heart : (center x).Funded (W.nil p) (d-e) :=
  (center_line h.toLineup).funded h.toStage.funded
    (fun _ => select_pay _ (h.rough.paid _))

theorem bass : (W.nil p).Slope 0 r.low.diff :=
  (h.slope.mono (sub_nonpos.mpr h.lt.le)).twist h.toStage.low _

theorem slip_paid (j) : (W.nil p).pay 0 (slip ζ j) :=
  slip_cost r ζ h.toStage h.prices h.plumb h.heart j

theorem axis_paid (j) : (W.nil p).vec 0 (axis r ζ j) :=
  fun _ => ((h.sized.P j _).embed _).add
    ((h.bass (h.slip_paid j) _).mono (by price))

theorem fast_paid (j) : (W.nil p).pay (1-e) (fast r j) :=
  (((h.sized.inv_h.mul (h.sized.I j)).mono (by price)).embed _)

theorem refresh {a} {v w : ι → Band R} (hv : Covered W p (-200) v)
    (m : (rephrase r ζ).vec a v w) : Covered W p (-100) w := by
  rw [← rephrase_eq r ζ m, Covered.chop]
  intro i
  rw [vecMap, vecMap, rephase_chop, rephase_apply, shear]
  have nn := h.nonneg
  have lt := h.lt
  unfold tie
  have : (W.nil p).pay (-200) (Nil.chop (v i)) := Covered.chop.mp hv i
  reckon [h.slip_paid, h.fast_paid]

theorem root : coeffV (trim r x).g ∅ = r.base.g := by
  rw [coeff_trim, ite_eq_left (by simp), h.anchor]

theorem trim_paid : (trim r x).Funded (W.nil p) (d-e) := by
  refine mix_funded h.toStage.funded h.root ?_
  change (W.nil p).vec 0 (trim r x).g
  apply pieces.mpr
  intro s
  rw [coeff_trim]
  split
  · exact pieces.mp h.rough.paid s
  · exact .zero

theorem drift : (W.nil p).vec (e-1) ((trim r x).g - (center x).g) := by
  apply pieces.mpr
  intro s
  rw [← coeffV_sub, coeff_trim, center_metric]
  cases s using Chord.cases with
  | single j =>
    simpa [add_comm] using h.single j
  | full => simp [h.top, Worth.vec.zero]
  | pair' i j =>
    rw [ite_eq_left (by simp)]
    split
    · rw [sub_self]; exact .zero
    rw [sub_zero]
    exact (h.rough.mixed_pay i j).mono (by price [h.hi])
  | _ => simp [Worth.vec.zero]

theorem whorl (a j) : (W.nil p).pay (e-1) (spin j ((trim r x).g a)) := by
  have c : Only 0 ((center x).g a) := select_only _ _
  have k := spin_pay j (h.drift a)
  rw [Pi.sub_apply, spin_sub, c.spin_zero, sub_zero] at k
  exact k

theorem dual_whorl (a) {i j} (ne : i ≠ j) :
    (W.nil p).pay (2*(e-1)) (spin i (spin j ((trim r x).g a))) := by
  intro s
  rw [coeff_spin, coeff_spin]
  change W.pay (_ + fare p s) (_ * (_ * coeffV (trim r x).g s a))
  rw [coeff_trim]
  cases s using Chord.cases with
  | single b =>
    rcases eq_or_ne b.1 i with rfl|n
    · simp [ne, Worth.pay.zero]
    · simp [n, Worth.pay.zero]
  | pair' u v =>
    rw [ite_eq_left (by simp)]
    reckon [h.rough.mixed_pay u v]
  | _ => simp [Worth.pay.zero]

theorem first (k a) : (W.nil p).pay 0 (turn r ζ k ((trim r x).g a)) := by
  rw [turn_eq, shear]
  unfold carry
  reckon [h.bass, h.trim_paid, h.fast_paid, h.axis_paid, h.whorl]

theorem clash_paid (a) :
    (W.nil p).pay 0 (clash r ζ (trim r x).u ((trim r x).g a)) := by
  apply Worth.pay.sum
  intro i _
  apply Worth.pay.sum
  intro j _
  rcases ne_or_eq i j with ne|rfl
  · reckon [h.trim_paid, h.fast_paid, h.axis_paid, h.dual_whorl a ne]
  let q := Raw.quad (center x).u (axis r ζ i)
  have m : Only 0 q := center_quad r h.toLineup (axis_only r ζ i)
  have n := axis_null r ζ h.toLineup h.plumb i (h.null i)
  change (W.nil p).pay 0 (_ * (Raw.quad (trim r x).u (axis r ζ i) * _))
  rw [← sub_add_cancel (Raw.quad _ _) q, add_mul, cancel_spin i m n, add_zero]
  have gap := deflect h.trim_paid h.heart (h.axis_paid i) h.drift
  unfold q
  reckon [h.fast_paid, h.whorl]

theorem second (a) :
    (W.nil p).pay 0 (∑ k, ∑ l, unpack (trim r x).u k l *
      turn r ζ k (turn r ζ l ((trim r x).g a))) := by
  rw [wave_split]
  simp only [shear, carry, spin_diff]
  reckon [h.trim_paid, h.bass, h.first, h.clash_paid a, h.whorl, h.fast_paid, h.axis_paid]

theorem trim_F : (W.nil p).vec 0 ((trim r x).F (turn r ζ)) := by
  have k := h.trim_paid.mono (sub_nonpos.mpr h.lt.le)
  refine F_integral (D := turn r ζ) k h.first ?_ h.second
  intro i j
  have a : Only 0 ((trim r x).a j) := Only.C
  rw [vecMap, turn_eq, shear]
  simp only [a.spin_zero, mul_zero, sum_const_zero, add_zero]
  reckon [h.bass]

theorem triple_sharp (j : Slot) :
    W.vec (fare p (triple j) - (1-e)) (coeffV (fresh r ζ x).g (triple j)) := by
  apply (h.toStage.triple_beat .e j).bound (h.prices.vector _)
  have f := rephase_line r ζ h.toLineup
  change Lineup _ (fresh r ζ x) at f
  have g := (steps_mix r.good (turn_tri r ζ)).diag f.anchor h.root
    _ (off_triple j) (fun t ht => by
      have q : t.card < 3 := (card_lt_card ht).trans_eq (card_triple j)
      rw [fresh_shallow r ζ q, coeff_trim, ite_eq_left q])
  rw [f.mix_form, coeff_trim, ite_eq_right (by simp), sub_zero] at g
  rw [← g]
  have c := h.refresh h.residual (rephrase_fields r ζ h.toLineup).F _ (off_triple j).proper
  exact (c.mono (by price)).sub ((pieces.mp h.trim_F _).mono (by price))

end Storm

/-! ## Rephased package -/

variable {r ζ} {p : Slot → ℝ}

theorem mixed_cost (w : Rephased r) {a}
    (m : ∀ i j, W.vec (a + fare p (mixed i j)) (coeffV w.full.g (mixed i j))) :
    (W.nil p).vec a (w.full.g - w.mean.g - (Nil.C r.h : Band R) • ∑ j, w.wave j) := by
  apply pieces.mpr
  intro s
  have b : coeffV ((Nil.C r.h : Band R) • ∑ j, w.wave j) s =
      r.h • ∑ j, coeffV (w.wave j) s := by
    funext i
    simp only [coeffV, Pi.smul_apply, smul_eq_mul, Nil.coeff_C_mul, Finset.sum_apply, Nil.coeff_sum]
  have c : coeffV w.mean.g s = _ := center_metric (x := w.full) s
  rw [← coeffV_sub, ← coeffV_sub, b, c]
  simp_rw [w.wave_coeff]
  by_cases k : ∃ j, grade s = mode j
  · obtain ⟨j, jj⟩ := k
    simp [jj, smul_smul, Ring.mul_inverse_cancel _ r.unit_h, Worth.vec.zero]
  push Not at k
  simp only [ite_eq_right (k _), sum_const_zero, smul_zero, sub_zero]
  split
  · rw [sub_self]; exact .zero
  rename_i n
  rw [sub_zero]
  cases s using Chord.cases with
  | pair' i j => exact m i j
  | single j | last j => exact (k j (by simp)).elim
  | _ => simp at n

def weave (r : Rig D) (ζ : Bool → R) (x : Sheet (Band R)) (f g : R) : Rephased r :=
  ⟨fresh r ζ x, axis r ζ, turn r ζ, f, g⟩

variable {f g : R}

theorem weave_mean : (weave r ζ x f g).mean = center x :=
  fresh_center r ζ x

theorem weave_amp (j) : (weave r ζ x f g).amp j = r.amp x j := by
  rw [Rephased.amp_eq, Rig.amp]
  congr 1
  exact fresh_shallow r ζ (by simp)

theorem weave_force (h : Lineup r.base x) :
    (weave r ζ x f g).force = r.force x :=
  congrArg Neg.neg (force_invariant r ζ h)

theorem weave_ok (h : Lineup r.base x) (n : ∀ j, Raw.quad r.base.u (r.P j) = 0)
    (hz : Plumb r ζ x) (s : r.base.Scaled D f g) :
    (weave r ζ x f g).Ok where
  lineup := rephase_line r ζ h
  scaled := s
  twist := turn_eq r ζ
  curl := axis_curl r ζ
  only := axis_only r ζ
  axis := axis_cut r ζ
  null j := by
    rw [weave_mean]
    dsimp only [weave]
    exact axis_null r ζ h hz j (n j)

theorem Storm.woven (h : Storm r ζ x W p e d)
    (cf : W.pay 0 f) (cg : W.pay 0 g)
    (cl : W.pay (-100) r.base.lam) (cb : W.vec (-100) r.base.f)
    (cc : Covered W p (-200) (x.C r.high.diff))
    (cr : Covered W p (-200) (x.ric r.high.diff)) :
    (weave r ζ x f g).Sized e W p := by
  have k := rephrase_fields r ζ h.toLineup
  refine ⟨h.axis_paid, ?_, ?_, ?_, cf, cg, cl, cb,
    Covered.chop.mp (h.refresh h.residual k.F), Covered.chop.mp (h.refresh cc k.C),
    Covered.chop.mp (h.refresh cr k.ric)⟩
  · rw [weave_mean]; exact h.heart.metric
  · intro j
    apply pieces.mpr
    intro s
    rw [Rephased.wave_coeff]
    split
    case isFalse => exact .zero
    rename_i m
    change W.vec _ (_ • coeffV (fresh r ζ x).g s)
    rcases (grade_mode j s).mp m with rfl|rfl
    · rw [fresh_shallow r ζ (by simp), fare_slot]
      reckon [h.sized.inv_h, h.single j]
    · reckon [h.sized.inv_h, h.triple_sharp j]
  · apply mixed_cost
    intro i j
    change W.vec _ (coeffV (fresh r ζ x).g (mixed i j))
    rw [fresh_shallow r ζ (by simp)]
    exact (h.rough.mixed_pay i j).mono (by price)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Fab
