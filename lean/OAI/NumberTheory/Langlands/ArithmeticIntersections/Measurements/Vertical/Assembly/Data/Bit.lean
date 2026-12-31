module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Name.Ring

/-!
# Bit names and grades modulo p
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}


namespace Data

variable {d : Data p N L} [Law d] {u v w : d.W} {t : ℝ} {x y : d.Z}

open BaseLaw
open Law

lemma bit_idempotent (d : Data p N L) [Law d] (e) : IsIdempotentElem (d.bit e) := by
  unfold IsIdempotentElem
  rw [← bit_inter, Set.inter_self]

lemma Holds.extend {e y} (he : d.Holds u y e) (h : u ≤ v) : d.Holds v y e :=
  holds_ext h he

lemma Holds.generic_live {e} (he : d.Holds w (0,t) e) :
    ∀ᶠ u in generic w, d.Live u t (d.bit e) := by
  intro u le
  obtain ⟨_, c, h⟩ := bit_realize (he.extend le)
  exact ⟨_, c, fun _ => h.extend⟩

namespace Name

variable {e f : Set L}

lemma bitProto (he : d.Holds w (0,t) e) :
    Proto w t (fun u x => w ≤ u ∧ d.Live u t x ∧ x = d.bit e) where
  valid h := ⟨h.1, h.2.1⟩
  extend h k := ⟨h.1.trans k, h.2.1.extend k, h.2.2⟩
  rename h f := ⟨f.le h.1, h.2.1.rename _, by rw [h.2.2, rename_bit]⟩
  realize := by
    obtain ⟨_, c, h⟩ := bit_realize he
    exact ⟨_, c, _, c.le, h, rfl⟩
  unique h k := by rw [h.2.2, k.2.2]; exact null_sub_self

/-- The bit element (significant if held). -/
def flag (w : d.W) (t : ℝ) (e : Set L) : d.Name w t :=
  open Classical in
  if he : d.Holds w (0,t) e then (bitProto he).name else 0

lemma rep_flag (he : d.Holds w (0,t) e) (k : w ≤ u) (h : d.Live u t (d.bit e)) :
    (flag w t e).Rep u (d.bit e) := by
  rw [flag, dite_eq_left he]
  exact (bitProto he).rep ⟨k, h, rfl⟩

lemma val_bit (he : d.Holds w (0,t) e) (h : d.Live w t (d.bit e)) :
    val w t (d.bit e) = flag w t e :=
  eq_of_rep cost_refl (rep_val h) (rep_flag he le_rfl h)

lemma map_flag (k : w ≤ u) (he : d.Holds w (0,t) e) :
    map k (flag w t e) = flag u t e := by
  obtain ⟨_, c, h⟩ := bit_realize (he.extend k)
  exact eq_of_rep c ((rep_flag he (k.trans c.le) h).map k c.le)
    (rep_flag (he.extend k) c.le h)

lemma flag_empty (w : d.W) (t : ℝ) : flag w t ∅ = 0 := by
  rw [← val_bit holds_empty (by rw [bit_empty]; exact live_zero), bit_empty, val_zero]

lemma flag_univ (w : d.W) (t : ℝ) : flag w t Set.univ = 1 := by
  rw [← val_bit holds_univ (by rw [bit_univ]; exact live_one), bit_univ, val_one]

lemma flag_compl (he : d.Holds w (0,t) e) : flag w t (eᶜ) = 1 - flag w t e := by
  obtain ⟨_, c, h⟩ := bit_realize he
  exact eq_of_rep_eq c
    (rep_flag (holds_compl he) c.le (by rw [bit_compl]; exact live_one.sub h))
    ((rep_one c.le).sub (rep_flag he c.le h)) (bit_compl _)

lemma flag_inter (he : d.Holds w (0,t) e) (hf : d.Holds w (0,t) f) :
    flag w t (e ∩ f) = flag w t e * flag w t f := by
  obtain ⟨_, c, h, k⟩ := free_get (he.generic_live.and hf.generic_live)
  exact eq_of_rep_eq c
    (rep_flag (holds_inter he hf) c.le (by rw [bit_inter]; exact h.mul k))
    ((rep_flag he c.le h).mul (rep_flag hf c.le k)) (bit_inter _ _)

lemma flag_idempotent (he : d.Holds w (0,t) e) : IsIdempotentElem (flag w t e) := by
  unfold IsIdempotentElem
  rw [← flag_inter he he, Set.inter_self]

lemma flag_grade (he : d.Holds w (0,t) e) : Grade (flag w t e) 0 := by
  obtain ⟨_, c, h⟩ := bit_realize he
  exact (rep_flag he c.le h).grade c ⟨h, read_bit (he.extend c.le)⟩

/-! ## Computations modulo p -/

lemma log_prime_pos (p : ℕ) [Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

lemma grade_prime_cp : Grade (p : Cp p) (Real.log p) := by
  rw [Grade, Real.exp_neg, Real.exp_log (by exact_mod_cast (Fact.out : p.Prime).pos)]
  rw [← map_natCast (algebraMap ℚ_[p] (Cp p)) p, norm_algebraMap', Padic.norm_p]

lemma grade_prime : Grade (p : d.Name w t) (Real.log p) := by
  rw [← map_natCast (algebraMap (Cp p) (d.Name w t)) p]
  exact grade_prime_cp.of_norm_le (norm_sc_le _ _ _)

/-- Binomial formula with error in a subring. -/
lemma add_pow_prime_subring {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    (S : Subring R) {x y} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ z ∈ S, (x+y)^p = x^p + y^p + p*z := by
  rw [add_pow_prime_eq' Fact.out]
  exact ⟨_, S.sum_mem (fun _ _ =>
    S.mul_mem (S.mul_mem (S.pow_mem hx _) (S.pow_mem hy _)) (natCast_mem S _)), rfl⟩

variable [Nontrivial N] {X Y : d.Name w t}

lemma grade_mul_right {b} (hx : Grade X b) (hy : Grade Y 0) : Grade (X*Y) b :=
  by simpa using hx.mul hy

def integral : Subring (d.Name w t) where
  carrier := {X | Grade X 0}
  zero_mem' := grade_zero
  one_mem' := one_grade
  add_mem' := Grade.add
  neg_mem' := Grade.neg
  mul_mem' := grade_mul_right

lemma grade_pow_zero (hx : Grade X 0) (n : ℕ) : Grade (X^n) 0 :=
  integral.pow_mem hx n

lemma grade_add_pow (hx : Grade X 0) (hy : Grade Y 0) :
    Grade ((X+Y)^p - (X^p + Y^p)) (Real.log p) := by
  obtain ⟨_, hz, h⟩ := add_pow_prime_subring p integral hx hy
  rw [h, add_sub_cancel_left]
  exact grade_mul_right grade_prime hz

lemma grade_sub_pow {b} (hx : Grade X 0) (hy : Grade Y 0)
    (h : Grade (X-Y) b) (n : ℕ) : Grade (X^n - Y^n) b := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact grade_zero
  | succ n ih =>
    rw [pow_succ, pow_succ, show X^n*X - Y^n*Y = (X^n-Y^n)*X + (X-Y)*Y^n by ring]
    exact (grade_mul_right ih hx).add (grade_mul_right h (grade_pow_zero hy n))

end Name

/-! ## Conditional readings and an Artin--Schreier bootstrap -/

variable [Nontrivial N] {e : Set L}

/-- Ring of signals compact conditional on the bit. -/
def mixed (w : d.W) (e : Set L) : Subring d.Z where
  carrier := {x | ∃ r s, d.Compact w r ∧ d.Compact w s ∧ x = r + s * d.bit e}
  zero_mem' := ⟨_, _, compact_zero, compact_zero, by ring⟩
  one_mem' := ⟨_, _, compact_one, compact_zero, by ring⟩
  neg_mem' := by
    rintro _ ⟨_, _, hr, hs, rfl⟩
    exact ⟨_, _, hr.neg, hs.neg, by ring⟩
  add_mem' := by
    rintro _ _ ⟨_, _, hr, hs, rfl⟩ ⟨_, _, hr', hs', rfl⟩
    exact ⟨_, _, hr.add hr', hs.add hs', by ring⟩
  mul_mem' := by
    rintro _ _ ⟨r, s, hr, hs, rfl⟩ ⟨r', s', hr', hs', rfl⟩
    refine ⟨_, _, hr.mul hr', ((hr.mul hs').add (hs.mul hr')).add (hs.mul hs'), ?_⟩
    have h : d.bit e * d.bit e = d.bit e := d.bit_idempotent e
    linear_combination s*s'*h

lemma Compact.mem_mixed (hx : d.Compact w x) : x ∈ mixed w e :=
  ⟨_, _, hx, compact_zero, by simp⟩

lemma mixed_bit : d.bit e ∈ mixed w e :=
  ⟨_, _, compact_zero, compact_one, by simp⟩

/-- An admissible conditional reading. -/
structure MixedRead (d : Data p N L) [Law d] [Nontrivial N]
    (w : d.W) (t : ℝ) (e : Set L) (z : Book N) (x : d.Z) (b : ℝ) : Prop where
  holds : d.Holds w z e
  mixed' : x ∈ mixed w e
  live : d.Live w t x
  read : d.Read w z x b

variable {z : Book N} {b c : ℝ}

lemma Compact.mixedRead (hx : d.Compact w x) (he : d.Holds w z e)
    (hr : d.Read w z x b) (t : ℝ) :
    d.MixedRead w t e z x b :=
  ⟨he, hx.mem_mixed, hx.live _, hr⟩

lemma Holds.mixedBit (he : d.Holds w z e) (h : d.Live w t (d.bit e)) :
    d.MixedRead w t e z (d.bit e) 0 :=
  ⟨he, mixed_bit, h, read_bit he⟩

namespace MixedRead

lemma mono (hx : d.MixedRead w t e z x b) (h : c ≤ b) : d.MixedRead w t e z x c :=
  { hx with read := read_mono hx.live hx.read h }

lemma neg (hx : d.MixedRead w t e z x b) : d.MixedRead w t e z (-x) b :=
  ⟨hx.holds, neg_mem hx.mixed', hx.live.neg, read_neg hx.live hx.read⟩

lemma add (hx : d.MixedRead w t e z x b) (hy : d.MixedRead w t e z y b) :
    d.MixedRead w t e z (x+y) b :=
  ⟨hx.holds, add_mem hx.mixed' hy.mixed', hx.live.add hy.live,
   conditional hx.holds hx.mixed' hy.mixed' hx.read hy.read⟩

lemma sub (hx : d.MixedRead w t e z x b) (hy : d.MixedRead w t e z y b) :
    d.MixedRead w t e z (x-y) b := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma mul (hx : d.MixedRead w t e z x b) (hy : d.MixedRead w t e z y c) :
    d.MixedRead w t e z (x*y) (b+c) :=
  ⟨hx.holds, mul_mem hx.mixed' hy.mixed', hx.live.mul hy.live,
   read_mul hx.live hy.live hx.read hy.read⟩

lemma pow (hx : d.MixedRead w t e z x b) (n : ℕ) :
    d.MixedRead w t e z (x^n) (n*b) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact compact_one.mixedRead hx.holds read_one t
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

def integers (he : d.Holds w z e) (t : ℝ) : Subring d.Z where
  carrier := {x | d.MixedRead w t e z x 0}
  zero_mem' := compact_zero.mixedRead he read_zero t
  one_mem' := compact_one.mixedRead he read_one t
  neg_mem' := neg
  add_mem' := add
  mul_mem' hx hy := by simpa only [Set.mem_ofPred_eq, add_zero] using mul hx hy

/-- If `x - bit` reads positively, then it reads at least as well as
`x^p - x`, up to any threshold available on the signal `p`. -/
lemma bootstrap (h : d.MixedRead w t e z (x - d.bit e) b) (hb : 0 < b)
    (hl : d.Live w t (d.bit e))
    (hk : d.MixedRead w t e z (x^p - x) c)
    (hp : d.Read w z (p : d.Z) c) :
    d.MixedRead w t e z (x - d.bit e) c := by
  obtain ⟨y, hy, eq⟩ := Name.add_pow_prime_subring p (integers h.holds t)
    (h.mono hb.le) (h.holds.mixedBit hl)
  rw [sub_add_cancel, (d.bit_idempotent e).pow_eq (Fact.out : p.Prime).ne_zero] at eq
  have herr : d.MixedRead w t e z (p*y - (x^p - x)) c := by
    have hm : d.MixedRead w t e z (p : d.Z) 0 :=
      natCast_mem (integers h.holds t) _
    have hm' : d.MixedRead w t e z (p : d.Z) c := { hm with read := hp }
    exact (show d.MixedRead w t e z (p*y) c from by simpa using hm'.mul hy).sub hk
  have eq' : (x-d.bit e)^p + (p*y - (x^p - x)) = x-d.bit e := by
    rw [eq]; abel
  by_contra bad
  have all (n : ℕ) : d.MixedRead w t e z (x - d.bit e) ((p:ℝ)^n*b) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      rcases le_total ((p:ℝ)*(p^n*b)) c with hi | hi
      · exact eq' ▸ (ih.pow p).add (herr.mono hi)
      · exact (bad (eq' ▸ ((ih.pow p).mono hi).add herr)).elim
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c/b)
    (show 1 < (p : ℝ) by exact_mod_cast (Fact.out : p.Prime).one_lt)
  exact bad ((all n).mono ((div_lt_iff₀ hb).mp hn).le)

end MixedRead

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
