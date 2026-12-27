module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Height
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.PNat.Interval
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol


@[expose] public noncomputable section

/-!
## Elementary arithmetic with positive integers
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

/-- Squarefree positive integers. -/
abbrev Core := {d : ℕ+ // Squarefree d.val}

variable {d x y n m : ℕ+}

lemma cp_mul₁ : (x * y).Coprime d ↔ x.Coprime d ∧ y.Coprime d := by
  simp only [← PNat.coprime_coe, PNat.mul_coe, Nat.coprime_mul_iff_left]

lemma cp_mul₂ : d.Coprime (x * y) ↔ d.Coprime x ∧ d.Coprime y := by
  simp only [← PNat.coprime_coe, PNat.mul_coe, Nat.coprime_mul_iff_right]

lemma cp_sq₁ : (x ^ 2).Coprime d ↔ x.Coprime d := by rw [sq, cp_mul₁, and_self]

lemma cp_sq₂ : d.Coprime (x ^ 2) ↔ d.Coprime x := by rw [sq, cp_mul₂, and_self]

lemma dvd_via_mult : d ∣ n ↔ ∀ p, d.val.factorization p ≤ n.val.factorization p :=
  PNat.dvd_iff.trans (Nat.factorization_le_iff_dvd d.pos.ne' n.pos.ne').symm

lemma drop_sq {D : Core} (h : x^2 ∣ y^2 * D.1) : x ∣ y := by
  refine dvd_via_mult.mpr fun p => ?_
  have hd := (Nat.squarefree_iff_factorization_le_one D.1.pos.ne').mp D.2 p
  have hpow := dvd_via_mult.mp h p
  rw [PNat.mul_coe, Nat.factorization_mul (by positivity) (by positivity)] at hpow
  simp only [PNat.pow_coe, Nat.factorization_pow, two_smul, Finsupp.add_apply] at hpow
  omega

lemma core_exists (n : ℕ+) : ∃ (x : ℕ+) (D : Core), n = x^2 * D.1 := by
  obtain ⟨d, x, hd, hx, he, h⟩ := Nat.sq_mul_squarefree_of_pos n.pos
  exact ⟨⟨_, hx⟩, ⟨⟨_, hd⟩, h⟩, PNat.coe_inj.mp he.symm⟩

lemma core_unique {D E : Core} (h : x^2 * D.1 = y^2 * E.1) : x = y ∧ D = E := by
  have : x = y := PNat.dvd_antisymm
    (drop_sq (D := E) (by rw [← h]; exact dvd_mul_right _ _))
    (drop_sq (D := D) (by rw [h]; exact dvd_mul_right _ _))
  subst y
  exact ⟨rfl, Subtype.ext (mul_left_cancel h)⟩

/-! ## Shapes for divisor sums -/

/-- Divisor with complementary factor. -/
structure Factor (n : ℕ+) where
  d : ℕ+
  x : ℕ+
  eq : d * x = n

/-- Common divisor with complementary factors. -/
structure Fork (m n : ℕ+) where
  d : ℕ+
  x : ℕ+
  y : ℕ+
  fst : d * x = m
  snd : d * y = n

/-- Square divisor. -/
structure SqFactor (n : ℕ+) where
  d : ℕ+
  x : ℕ+
  eq : d^2 * x = n

/-- Common square divisor. -/
structure SqFork (m n : ℕ+) where
  d : ℕ+
  x : ℕ+
  y : ℕ+
  fst : d^2 * x = m
  snd : d^2 * y = n

lemma dv {d x n : ℕ+} (h : d * x = n) : d ∣ n := ⟨x, h.symm⟩

lemma dv' {d x n : ℕ+} (h : d * x = n) : x ∣ n := ⟨d, h.symm.trans (mul_comm ..)⟩

lemma dv₂ {d x n : ℕ+} (h : d^2 * x = n) : d ∣ n :=
  dvd_trans (by rw [sq]; exact dvd_mul_right _ _) (dv h)

lemma finite_by {α : Type*} (f : α → ℕ+) (n : ℕ+) (h : ∀ a, f a ∣ n) (hi : Function.Injective f) :
    Finite α :=
  Finite.of_injective (fun a => (⟨f a, PNat.le_of_dvd (h a)⟩ : Set.Iic n))
    fun _ _ e => hi (congrArg Subtype.val e)

@[ext]
lemma Factor.ext : ∀ {c e : Factor n}, c.d = e.d → c = e := by
  rintro ⟨d, x, h⟩ ⟨d', x', h'⟩ hd
  change d = d' at hd
  subst d'
  have hx := mul_left_cancel (h.trans h'.symm)
  subst_vars; rfl

instance : Finite (Factor n) :=
  finite_by _ _ (fun i => dv i.eq) (fun _ _ => Factor.ext)

@[ext]
lemma Fork.ext : ∀ {c e : Fork m n}, c.d = e.d → c = e := by
  rintro ⟨d, x, y, h, k⟩ ⟨d', x', y', h', k'⟩ hd
  change d = d' at hd
  subst d'
  have hx := mul_left_cancel (h.trans h'.symm)
  have hy := mul_left_cancel (k.trans k'.symm)
  subst_vars; rfl

instance : Finite (Fork m n) :=
  finite_by _ _ (fun i => dv i.fst) (fun _ _ => Fork.ext)

@[ext]
lemma SqFactor.ext : ∀ {c e : SqFactor n}, c.d = e.d → c = e := by
  rintro ⟨d, x, h⟩ ⟨d', x', h'⟩ hd
  change d = d' at hd
  subst d'
  have hx := mul_left_cancel (h.trans h'.symm)
  subst_vars; rfl

instance : Finite (SqFactor n) :=
  finite_by _ _ (fun i => dv₂ i.eq) (fun _ _ => SqFactor.ext)

@[ext]
lemma SqFork.ext : ∀ {c e : SqFork m n}, c.d = e.d → c = e := by
  rintro ⟨d, x, y, h, k⟩ ⟨d', x', y', h', k'⟩ hd
  change d = d' at hd
  subst d'
  have hx := mul_left_cancel (h.trans h'.symm)
  have hy := mul_left_cancel (k.trans k'.symm)
  subst_vars; rfl

instance : Finite (SqFork m n) :=
  finite_by _ _ (fun i => dv₂ i.fst) (fun _ _ => SqFork.ext)

lemma hasSum_div {α : Type*} (n : ℕ+) (f : ℕ → ℂ) (d : α → ℕ+)
    (hinj : Function.Injective d) (hin : ∀ i, d i ∣ n)
    (hall : ∀ b : ℕ+, b ∣ n → ∃ i, d i = b) :
    HasSum (fun i => f (d i)) (∑ b ∈ n.val.divisors, f b) := by
  refine listFrom (n.val.divisors.hasSum f) (fun i =>
    ⟨d i, Nat.mem_divisors.mpr ⟨PNat.dvd_iff.mp (hin i), n.pos.ne'⟩⟩) ?_ ?_ (fun _ => rfl)
  · intro i j h; have := congrArg Subtype.val h
    exact hinj (PNat.coe_inj.mp this)
  rintro ⟨b, hb⟩ -
  have h := (Nat.mem_divisors.mp hb).1
  obtain ⟨i, hi⟩ := hall ⟨b, Nat.pos_of_dvd_of_pos h n.pos⟩ (PNat.dvd_iff.mpr h)
  exact ⟨i, Subtype.ext (PNat.coe_inj.mpr hi)⟩

lemma Fork.hasSum_div (m n : ℕ+) (f : ℕ → ℂ) :
    HasSum (fun i : Fork m n => f i.d) (∑ b ∈ (m.val.gcd n.val).divisors, f b) := by
  refine TwistMoment.hasSum_div (m.gcd n) f _ (fun _ _ => Fork.ext)
    (fun i => PNat.dvd_gcd (dv i.fst) (dv i.snd)) ?_
  intro b h
  obtain ⟨x, hx⟩ := h.trans (m.gcd_dvd_left n)
  obtain ⟨y, hy⟩ := h.trans (m.gcd_dvd_right n)
  exact ⟨⟨_, _, _, hx.symm, hy.symm⟩, rfl⟩

open scoped Classical

/-- Möbius weight as a complex number. -/
def mob (d : ℕ+) : ℂ := ArithmeticFunction.moebius d

open ArithmeticFunction in
lemma mob_sum (n : ℕ) :
    ∑ b ∈ n.divisors, (moebius b : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun g : ArithmeticFunction ℂ => g n)
    (coe_zeta_mul_coe_moebius (R := ℂ))
  simpa only [coe_zeta_mul_apply, intCoe_apply, one_apply] using h

lemma mob_factor (n : ℕ+) :
    HasSum (fun i : Factor n => mob i.d) (if n = 1 then 1 else 0) := by
  have h := hasSum_div n (fun b => ArithmeticFunction.moebius b) (Factor.d (n := n))
    (fun _ _ => Factor.ext) (fun i => dv i.eq)
    (fun b ⟨x, hx⟩ => ⟨⟨_, _, hx.symm⟩, rfl⟩)
  rw [mob_sum] at h
  simpa only [PNat.coe_eq_one_iff, mob] using h

lemma mob_fork (m n : ℕ+) :
    HasSum (fun i : Fork m n => mob i.d) (if m.Coprime n then 1 else 0) := by
  have h := Fork.hasSum_div m n (fun b => ArithmeticFunction.moebius b)
  rw [mob_sum] at h
  simpa only [← Nat.coprime_iff_gcd_eq_one, PNat.coprime_coe, mob] using h

lemma mob_squarefree (h : mob d ≠ 0) : Squarefree d.val := by
  simpa [mob, ArithmeticFunction.moebius_ne_zero_iff_squarefree] using h

@[simp]
lemma mob_one : mob 1 = 1 := by simp [mob]

lemma tab_mob (d : ℕ+) : Tab (mob d) 0 := by
  apply tab_unit
  rcases ArithmeticFunction.moebius_eq_or d with e|e|e <;> simp [mob, e]

/-- Reassociate common-divisor removal. -/
def Fork.join (m n : ℕ+) :
    (Σ i : Fork m n, Fork i.x i.y) ≃ (Σ k : Fork m n, Factor k.d) where
  toFun
    | ⟨i, j⟩ =>
      ⟨⟨i.d * j.d, j.x, j.y, by rw [mul_assoc, j.fst, i.fst], by rw [mul_assoc, j.snd, i.snd]⟩,
        ⟨i.d, j.d, rfl⟩⟩
  invFun
    | ⟨k, l⟩ =>
      ⟨⟨l.d, l.x * k.x, l.x * k.y, by rw [← mul_assoc, l.eq, k.fst],
          by rw [← mul_assoc, l.eq, k.snd]⟩,
        ⟨l.x, k.x, k.y, rfl, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨d, x, y, _, _⟩, ⟨d', x', y', ex, ey⟩⟩
    change _ = x at ex; change _ = y at ey
    subst x y
    rfl
  right_inv := by
    rintro ⟨⟨d, x, y, _, _⟩, ⟨d', x', ex⟩⟩
    change _ = d at ex
    subst d
    rfl

/-- Invert a Hecke relation by Möbius on common divisors. -/
lemma fork_invert (f : ℕ+ → ℕ+ → ℕ+ → ℂ) (g : Fork m n → ℂ)
    (h : ∀ i, HasSum (fun j : Fork i.x i.y => f (i.d * j.d) j.x j.y) (g i)) :
    HasSum (fun i => mob i.d * g i) (f 1 m n) := by
  have hbase : HasSum (fun k : Fork m n => (if k.d = 1 then 1 else 0) * f k.d k.x k.y) (f 1 m n) := by
    let k : Fork m n := ⟨1, m, n, one_mul _, one_mul _⟩
    refine (hasSum_ite_eq k (f 1 m n)).congr_fun fun k' => ?_
    split
    · rename_i e
      rw [show k' = k from Fork.ext e]
      simp [k]
    · rename_i e
      rw [_root_.ite_eq_right (fun h => e (congrArg Fork.d h)), zero_mul]
  have hs : HasSum
      (fun p : Σ k : Fork m n, Factor k.d => mob p.2.d * f p.1.d p.1.x p.1.y)
      (f 1 m n) :=
    rows hbase fun k => (mob_factor k.d).mul_right _
  exact ((Fork.join m n).hasSum_iff.mpr hs).sigma fun i => (h i).mul_left _

lemma cp_drop (hc : d.Coprime y) (h : d ∣ x * y) : d ∣ x :=
  PNat.dvd_iff.mpr <|
    (PNat.coprime_coe.mpr hc).dvd_of_dvd_mul_right (PNat.dvd_iff.mp h)

lemma cp_pow (hc : d.Coprime y) (n : ℕ) : (d^n).Coprime y :=
  PNat.coprime_coe.mp ((PNat.coprime_coe.mpr hc).pow_left n)

/-- Supported on the primes dividing M. -/
def Soft (M n : ℕ+) : Prop := ∃ k : ℕ, n ∣ M ^ k

variable {M : ℕ+}

lemma soft_dvd (h : n ∣ M) : Soft M n := ⟨1, by simpa⟩

lemma Soft.of_dvd (h : Soft M n) (d : m ∣ n) : Soft M m :=
  let ⟨k, hk⟩ := h
  ⟨k, d.trans hk⟩

lemma Soft.mul (h : Soft M x) (g : Soft M y) : Soft M (x*y) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  exact ⟨i+j, by rw [pow_add]; exact mul_dvd_mul hi hj⟩

lemma Soft.cp (h : Soft M x) (g : y.Coprime M) : x.Coprime y := by
  obtain ⟨i, hi⟩ := h
  exact (cp_pow g.symm i).coprime_dvd_left hi

lemma Soft.eq_one (h : Soft M n) (g : n.Coprime M) : n = 1 := by
  have h' := h.cp g
  rwa [PNat.Coprime, PNat.gcd_eq_left_iff_dvd.mpr dvd_rfl] at h'

lemma Soft.squarefree (h : Soft M n) (g : Squarefree n.val) : n ∣ M := by
  obtain ⟨i, hi⟩ := h
  have hi' : n ∣ M ^ (i+1) := by rw [pow_succ]; exact dvd_mul_of_dvd_left hi _
  exact PNat.dvd_iff.mpr ((g.dvd_pow_iff_dvd (Nat.succ_ne_zero _)).mp (PNat.dvd_iff.mp hi'))

abbrev SoftPart (M : ℕ+) := {c : ℕ+ // Soft M c}

abbrev Hard (M : ℕ+) := {n : ℕ+ // n.Coprime M}

lemma soft_split (M : ℕ+) :
    Function.Bijective (fun i : SoftPart M × Hard M => i.1.1 * i.2.1) := by
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ h
    change x*y = x'*y' at h
    have : x = x' := PNat.dvd_antisymm
      (cp_drop (hx.cp hy') (by rw [← h]; exact dvd_mul_right _ _))
      (cp_drop (hx'.cp hy) (by rw [h]; exact dvd_mul_right _ _))
    subst x'
    obtain rfl := mul_left_cancel h
    rfl
  intro n
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    by_cases h : n.Coprime M
    · exact ⟨⟨⟨1, soft_dvd (one_dvd _)⟩, ⟨n, h⟩⟩, one_mul _⟩
    let d := n.gcd M
    have hd : Soft M d := soft_dvd (n.gcd_dvd_right M)
    obtain ⟨x, hx⟩ : d ∣ n := n.gcd_dvd_left M
    have lt : x < n := lt_of_le_of_ne
      (PNat.le_of_dvd (dv' hx.symm))
      (fun e => h (mul_right_cancel ((hx.symm.trans e.symm).trans (one_mul x).symm)))
    obtain ⟨⟨c, u⟩, he⟩ := ih x lt
    exact ⟨⟨⟨_, hd.mul c.2⟩, u⟩,
      (mul_assoc d c.1 u.1).trans ((congrArg (d*·) he).trans hx.symm)⟩

/-- Soft-part series converge. Repeated squaring would give all p<0;
see `pays_soft_all` in Factors. Here just two steps. -/
lemma pays_soft (M : ℕ+) (p : ℝ) (hp : p < -1/4) :
    Pays (fun c : SoftPart M => p * ht c.1) := by
  have hex (c : SoftPart M) :
      ∃ i : SoftPart M × Set.Iic M, c.1 = i.1.1^2 * i.2.1 := by
    obtain ⟨x, D, e⟩ := core_exists c.1
    have hm := (c.2.of_dvd (dv' e.symm)).squarefree D.2
    exact ⟨⟨⟨x, c.2.of_dvd (dv₂ e.symm)⟩, ⟨D.1, PNat.le_of_dvd hm⟩⟩, e⟩
  choose i hi using hex
  have inj : Function.Injective i := by
    intro c c' h
    exact Subtype.ext (by rw [hi c, hi c', h])
  have step (r : ℝ) (h : Pays (fun x : SoftPart M => (2*r) * ht x.1)) :
      Pays (fun x : SoftPart M => r * ht x.1) := by
    have hD : Pays (fun x : Set.Iic M => r * ht x.1) := little
    refine ((h.prod hD).comp i inj).mono fun x => ?_
    rw [hi x, ht_mul, ht_pow]
    norm_num
    linarith
  exact step p (step (2*p) ((pays_ht (2*(2*p)) (by linarith)).sub _))

end BSD.P6.TwistMoment

/-!
## Jacobi symbols, signs and periodicity
-/

namespace BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

/-- Jacobi symbol with modulus written first. -/
def chi (d : ℕ+) (x : ℤ) : ℂ := jacobiSym x d

/-- χ₄ on an integer, giving the sign choice on odd positive arguments. -/
def shade (d : ℕ+) : ℤ := ZMod.χ₄ d

variable {d e c M : ℕ+} {x y : ℤ}

lemma tab_chi (d : ℕ+) (x : ℤ) : Tab (chi d x) 0 := by
  apply tab_unit
  rcases jacobiSym.trichotomy x d with h|h|h <;> simp [chi, h]

@[simp] lemma chi_one (d : ℕ+) : chi d 1 = 1 := by simp [chi, jacobiSym.one_left]
@[simp] lemma one_chi (x : ℤ) : chi 1 x = 1 := by simp [chi, jacobiSym.one_right]

lemma chi_mul (d : ℕ+) (x y : ℤ) : chi d (x * y) = chi d x * chi d y := by
  simp [chi, jacobiSym.mul_left]

lemma mul_chi (d e : ℕ+) (x : ℤ) : chi (d * e) x = chi d x * chi e x := by
  simp [chi, jacobiSym.mul_right' x d.pos.ne' e.pos.ne']

lemma chi_ne : chi d c ≠ 0 ↔ c.Coprime d := by
  simp [chi, jacobiSym.eq_zero_iff, d.pos.ne', ← Nat.coprime_iff_gcd_eq_one]

lemma chi_rec (hd : Odd d.val) (hc : Odd c.val) : chi d c = chi c (shade d) * chi c d := by
  unfold chi
  rw [jacobiSym.quadratic_reciprocity' hc hd, Int.cast_mul]
  rfl

lemma chi_mod (h : (x : ZMod d) = y) : chi d x = chi d y :=
  congrArg (Int.cast : ℤ → ℂ) (jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' ..).mp h))

lemma mod_chi (x : ℤ) (hd : Odd d.val) (he : Odd e.val)
    (h : (d : ZMod (4*x.natAbs)) = e) : chi d x = chi e x := by
  unfold chi
  rw [jacobiSym.mod_right x hd, jacobiSym.mod_right x he,
    (ZMod.natCast_eq_natCast_iff' ..).mp h]

lemma chi_sq_one (h : c.Coprime d) : chi d c * chi d c = 1 := by
  rw [chi, ← sq, ← Int.cast_pow, jacobiSym.sq_one, Int.cast_one]
  exact_mod_cast PNat.coprime_coe.mpr h

lemma chi_neg_one (h : Odd d.val) : chi d (-1) = shade d :=
  congrArg (Int.cast : ℤ → ℂ) (jacobiSym.at_neg_one h)

lemma shade_mul (d e : ℕ+) : shade (d*e) = shade d * shade e := by
  simp only [shade, PNat.mul_coe, Nat.cast_mul, map_mul]

lemma shade_pm (h : Odd d.val) : shade d = 1 ∨ shade d = -1 := by
  rw [shade, ZMod.χ₄_nat_eq_if_mod_four, Nat.odd_iff.mp h, _root_.ite_eq_right (by decide)]
  split <;> simp

@[simp] lemma shade_one : shade 1 = 1 := by simp [shade]

lemma shade_sq (h : Odd d.val) : shade (d^2) = 1 := by
  rw [sq, shade_mul]
  rcases shade_pm h with e|e <;> rw [e] <;> norm_num

lemma cp_unit : d.Coprime M ↔ IsUnit (d : ZMod M) := by
  rw [ZMod.isUnit_iff_coprime, PNat.coprime_coe]

lemma cp_odd (hm : 8 ∣ M.val) (hd : d.Coprime M) : Odd d.val :=
  Nat.coprime_two_right.mp <| Nat.Coprime.of_dvd_right
    (show 2 ∣ M.val from dvd_trans (by decide) hm) (PNat.coprime_coe.mpr hd)

lemma odd_down (h : c ∣ d) (e : Odd d.val) : Odd c.val :=
  Nat.coprime_two_right.mp <| Nat.Coprime.of_dvd_left
    (PNat.dvd_iff.mp h) (Nat.coprime_two_right.mpr e)

def liftPos (x : ZMod M) : ℕ+ := ⟨x.val + M, by positivity⟩

lemma liftPos_cast (x : ZMod M) : (liftPos x : ZMod M) = x := by
  change ((↑(x.val + M.val) : ZMod M)) = _
  simp

lemma liftPos_cp {x : ZMod M} (h : IsUnit x) : (liftPos x).Coprime M := by
  rwa [cp_unit, liftPos_cast]

lemma chi_two (hd : Odd d.val) :
    chi d 2 = ZMod.χ₈ (shade d * (d : ZMod 8)) := by
  rw [chi, jacobiSym.at_two hd, map_mul]
  have : ZMod.χ₈ (shade d) = 1 := by
    rcases shade_pm hd with e|e <;> rw [e] <;> decide
  rw [this, one_mul]

lemma Soft.chi_key (hc : Soft M c) (hm : 8 ∣ M.val) (hd : Odd d.val) (he : Odd e.val)
    (h : shade d * (d : ZMod M) = shade e * (e : ZMod M)) :
    chi d c = chi e c := by
  have hh (n : ℕ) (hn : n ∣ M.val) :
      shade d * (d : ZMod n) = shade e * (e : ZMod n) := by
    simpa only [map_mul, map_intCast, map_natCast] using congrArg (ZMod.castHom hn (ZMod n)) h
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    by_cases h1 : c = 1
    · simp [h1]
    obtain ⟨p, hp, b, rfl⟩ := PNat.exists_prime_and_dvd h1
    change Nat.Prime p.val at hp
    obtain ⟨k, hk⟩ := hc.of_dvd (dvd_mul_right p b)
    have hpM : p.val ∣ M.val := hp.dvd_of_dvd_pow (PNat.dvd_iff.mp hk)
    have hb : b < p * b :=
      show b.val < p.val * b.val from lt_mul_of_one_lt_left b.pos hp.one_lt
    rw [PNat.mul_coe, Nat.cast_mul, chi_mul, chi_mul, ih b hb (hc.of_dvd (dvd_mul_left _ _))]
    congr 1
    rcases hp.eq_two_or_odd' with hp'|hp'
    · rw [hp', Nat.cast_ofNat, chi_two hd, chi_two he, hh 8 hm]
    · rw [chi_rec hd hp', chi_rec he hp', ← chi_mul, ← chi_mul]
      apply chi_mod
      push_cast
      exact hh p hpM

lemma shade_congr (hm : 8 ∣ M.val) (h : (d : ZMod M) = e) : shade d = shade e := by
  have h4 : (d : ZMod 4) = e := by
    simpa only [map_natCast] using congrArg (ZMod.castHom
      (dvd_trans (show 4 ∣ 8 by decide) hm) (ZMod 4)) h
  rw [shade, shade, h4]

lemma Soft.chi_congr (hc : Soft M c) (hm : 8 ∣ M.val) (hd : Odd d.val) (he : Odd e.val)
    (h : (d : ZMod M) = e) : chi d c = chi e c :=
  hc.chi_key hm hd he (by rw [shade_congr hm h, h])

lemma shade_split {κ : ℤ} (hk : κ = 1 ∨ κ = -1) (hm : 8 ∣ M.val)
    (h : (d : ZMod M) = κ) : shade d = κ := by
  have h4 : (d : ZMod 4) = κ := by
    simpa only [map_natCast, map_intCast] using congrArg (ZMod.castHom
      (dvd_trans (show 4 ∣ 8 by decide) hm) (ZMod 4)) h
  rw [shade, h4]
  rcases hk with rfl|rfl <;> decide

/-- Admissibility: twisted to κ by multiplying by a square. -/
def Split (M : ℕ+) (κ : ℤ) (d : ℕ+) : Prop :=
  ∃ a : ℕ+, ((a^2*d : ℕ+) : ZMod M) = κ

variable {κ : ℤ}

lemma split_eq (h : (d : ZMod M) = κ) : Split M κ d := ⟨1, by simpa⟩

lemma split_down {a : ℕ+} (h : Split M κ (a^2*d)) : Split M κ d :=
  let ⟨b, e⟩ := h
  ⟨b*a, by rw [mul_pow, mul_assoc]; exact e⟩

lemma cp_split (hk : κ = 1 ∨ κ = -1) (h : (d : ZMod M) = κ) : d.Coprime M := by
  rw [cp_unit, h]
  rcases hk with rfl|rfl <;> simp

lemma Split.cp (hk : κ = 1 ∨ κ = -1) (h : Split M κ d) : d.Coprime M :=
  let ⟨_, e⟩ := h
  (cp_mul₁.mp (cp_split hk e)).2

lemma Split.shade_eq (hk : κ = 1 ∨ κ = -1) (hm : 8 ∣ M.val)
    (h : Split M κ d) : shade d = κ := by
  obtain ⟨a, e⟩ := h
  have h0 := cp_odd hm (cp_sq₁.mp (cp_mul₁.mp (cp_split hk e)).1)
  simpa only [shade_mul, shade_sq h0, one_mul] using shade_split hk hm e

lemma sq_mul_chi {a : ℕ+} (h : c.Coprime a) (d : ℕ+) :
    chi (a^2*d) c = chi d c := by
  rw [mul_chi, sq, mul_chi, chi_sq_one h, one_mul]

lemma Split.chi_eq (hk : κ = 1 ∨ κ = -1) (hm : 8 ∣ M.val)
    (h : Split M κ d) (hc : Soft M c) : chi d c = 1 := by
  obtain ⟨a, e⟩ := h
  have cp := cp_split hk e
  rw [← sq_mul_chi (hc.cp (cp_sq₁.mp (cp_mul₁.mp cp).1))]
  rw [hc.chi_key hm (cp_odd hm cp) (e := 1) (by decide) ?_, one_chi]
  rw [shade_split hk hm e, e, shade_one]
  rcases hk with rfl|rfl <;> simp

/-- On units and for c supported on M, the local symbol x ↦ χ_x(c). -/
def localSym (M c : ℕ+) (x : ZMod M) : ℂ := chi (liftPos x) c

lemma tab_localSym (M c : ℕ+) (x : ZMod M) : Tab (localSym M c x) 0 := tab_chi _ _

lemma odd_congr (hm : 8 ∣ M.val) (hd : Odd d.val) (h : (e : ZMod M) = d) : Odd e.val := by
  have h2 : e.val % 2 = d.val % 2 :=
    Nat.ModEq.of_dvd (dvd_trans (by decide) hm) ((ZMod.natCast_eq_natCast_iff ..).mp h)
  exact Nat.odd_iff.mpr (h2.trans (Nat.odd_iff.mp hd))

lemma Soft.local_cast (hc : Soft M c) (hm : 8 ∣ M.val) (hd : Odd d.val) :
    localSym M c d = chi d c :=
  hc.chi_congr hm (odd_congr hm hd (liftPos_cast _)) hd (liftPos_cast _)

lemma Soft.local_sq (hc : Soft M c) (hm : 8 ∣ M.val)
    {x u : ZMod M} (hx : IsUnit x) (hu : IsUnit u) :
    localSym M c (u^2 * x) = localSym M c x := by
  let a := liftPos u
  let b := liftPos x
  have cp : (a^2*b).Coprime M := cp_mul₁.mpr ⟨cp_sq₁.mpr (liftPos_cp hu), liftPos_cp hx⟩
  have cast : ((a^2*b : ℕ+) : ZMod M) = u^2 * x := by
    simp only [a, b, PNat.mul_coe, PNat.pow_coe, Nat.cast_mul, Nat.cast_pow, liftPos_cast]
  rw [← cast, hc.local_cast hm (cp_odd hm cp)]
  exact sq_mul_chi (hc.cp (liftPos_cp hu)) _

lemma Soft.local_sign (hc : Soft M c) (hm : 8 ∣ M.val) (hk : κ = 1 ∨ κ = -1) :
    localSym M c κ = 1 :=
  Split.chi_eq hk hm (split_eq (liftPos_cast _)) hc

/-- As an integer-valued multiplicative character. -/
def nchi (d : ℕ+) : MulChar (ZMod d) ℤ where
  toFun x := jacobiSym (liftPos x) d
  map_one' := by
    apply_fun (Int.cast : ℤ → ℂ)
    · rw [Int.cast_one, ← chi, ← chi_one d]
      apply chi_mod
      push_cast
      exact liftPos_cast _
    · exact Int.cast_injective
  map_mul' x y := by
    apply_fun (Int.cast : ℤ → ℂ)
    · rw [Int.cast_mul, ← chi, ← chi, ← chi, ← chi_mul]
      apply chi_mod
      push_cast
      simp only [liftPos_cast]
    · exact Int.cast_injective
  map_nonunit' x h := by
    apply_fun (Int.cast : ℤ → ℂ)
    · change chi d (liftPos x) = (↑(0 : ℤ) : ℂ)
      rw [Int.cast_zero]
      by_contra hn
      have := cp_unit.mp (chi_ne.mp hn)
      rw [liftPos_cast] at this
      exact h this
    · exact Int.cast_injective

lemma nchi_cast (d : ℕ+) (x : ℤ) : nchi d x = jacobiSym x d := by
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' ..).mp
  push_cast
  exact liftPos_cast _

/-- The same character with complex values. -/
def zchi (d : ℕ+) : MulChar (ZMod d) ℂ := (nchi d).ringHomComp (Int.castRingHom ℂ)

lemma zchi_apply (d : ℕ+) (x : ZMod d) : zchi d x = (nchi d x : ℂ) := rfl

lemma zchi_cast (d : ℕ+) (x : ℤ) : zchi d x = chi d x := by
  rw [zchi_apply, nchi_cast]; rfl

lemma zchi_nat (d : ℕ+) (x : ℕ) : zchi d x = chi d x := by
  simpa using zchi_cast d x

lemma tab_zchi (d : ℕ+) (x : ZMod d) : Tab (zchi d x) 0 :=
  tab_chi d (liftPos x)

lemma zchi_sq_one {x : ZMod d} (h : IsUnit x) : zchi d x * zchi d x = 1 :=
  chi_sq_one (liftPos_cp h)

/-- Gauss phase, +1 or +i. -/
def phase (d : ℕ+) : ℂ := if shade d = 1 then 1 else Complex.I

@[simp] lemma norm_phase (d : ℕ+) : ‖phase d‖ = 1 := by unfold phase; split <;> simp

@[simp] lemma phase_ne (d : ℕ+) : phase d ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

@[simp] lemma phase_one : phase 1 = 1 := by simp [phase]

lemma phase_mul (hd : Odd d.val) (he : Odd e.val) :
    phase (d*e) = phase d * phase e * chi e (shade d) := by
  unfold phase
  rw [shade_mul]
  rcases shade_pm hd with h|h <;> rcases shade_pm he with k|k <;>
    norm_num [h, k, chi_neg_one he]

lemma chi_shade_mul (hd : Odd d.val) (he : Odd e.val) (hcp : d.Coprime e) :
    chi e (shade d) = chi e d * chi d e := by
  rw [chi_rec hd he, mul_left_comm, chi_sq_one hcp, mul_one]

lemma phase_sq_mul (hd : Odd d.val) (e : ℕ+) : phase (d^2 * e) = phase e := by
  simp [phase, shade_mul, shade_sq hd]

end BSD.P6.TwistMoment

/-! ## Input eigenform -/

namespace BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open scoped Classical

/-- Input: a normalized weight-two eigenform with
Fricke sign and Ramanujan; also the progression and the order. -/
structure Setup where
  N : ℕ+
  root : ℤ
  root_pm : root = 1 ∨ root = -1
  L : ℕ+ → ℂ
  one : L 1 = 1
  real (n) : (L n).im = 0
  growth (p : ℝ) (hp : 0 < p) : ∃ C, ∀ n, Tab (L n) (C + p * ht n)
  mult {m n : ℕ+} (h : m.Coprime n) : L (m*n) = L m * L n
  hecke (m n : ℕ+) :
    HasSum (fun i : Fork m n => if i.d.Coprime N then L (i.x * i.y) else 0) (L m * L n)
  f : ℂ → ℂ
  qexp {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n => L n * cexp (ht n/2) * cexp (2 * π * Complex.I * n * z)) (f z)
  sup : ∃ C, ∀ z : ℂ, 0 < z.im → z.im * ‖f z‖ ≤ C
  slash {a b c d : ℤ} (h : a*d-b*c = 1) (hc : (N : ℤ) ∣ c) {z w : ℂ} (hz : 0 < z.im)
    (hw : w = (a*z+b)/(c*z+d)) :
    w.im = z.im / ‖c*z+d‖^2 ∧ f w = (c*z+d)^2 * f z
  fricke {z w : ℂ} (hz : 0 < z.im) (hw : w = -1 / (N*z)) :
    f w = -(root : ℂ) * N * z^2 * f z
  M0 : ℕ+
  level : N ∣ M0
  eight : 8 ∣ M0.val
  j : ℕ
  cases_j : j = 0 ∨ j = 1

namespace Setup

variable (s : Setup)

def κ : ℤ := s.root * (-1)^s.j

lemma pm : s.κ = 1 ∨ s.κ = -1 := by
  rcases s.root_pm with e|e <;> rcases s.cases_j with h|h <;> simp [κ, e, h]

def rho : ℝ := (√(s.N : ℝ))⁻¹
lemma rho_pos : 0 < s.rho := by unfold rho; positivity

lemma rho_sq : s.rho ^ 2 = (s.N : ℝ)⁻¹ := by
  rw [rho, inv_pow, Real.sq_sqrt (by positivity)]

def B : ℝ := Real.log (2 * π * s.rho)

lemma exp_B : rexp s.B = 2 * π * s.rho :=
  Real.exp_log (mul_pos (by positivity) s.rho_pos)

/-- Admissible absolute parameters (not necessarily squarefree). -/
abbrev Good : ℕ+ → Prop := Split s.M0 s.κ

variable {s}
lemma good_odd {d : ℕ+} (h : s.Good d) : Odd d.val :=
  cp_odd s.eight (h.cp s.pm)

lemma good_cp {d : ℕ+} (h : s.Good d) : d.Coprime s.N :=
  ((h.cp s.pm).symm.coprime_dvd_left s.level).symm

lemma good_sign {d : ℕ+} (h : s.Good d) :
    s.root * chi d (-s.N) = (-1 : ℂ)^s.j := by
  rw [show -(s.N : ℤ) = -1 * s.N by ring, chi_mul,
    chi_neg_one (good_odd h), h.shade_eq s.pm s.eight,
    h.chi_eq s.pm s.eight (soft_dvd s.level)]
  rcases s.root_pm with e|e <;> simp [κ, e]

variable (s)

/-- Invert the Hecke relation on common divisors. -/
lemma inverted (m n : ℕ+) :
    HasSum (fun i : Fork m n =>
      mob i.d * (if i.d.Coprime s.N then s.L i.x * s.L i.y else 0)) (s.L (m*n)) := by
  let f (d x y : ℕ+) := if d.Coprime s.N then s.L (x*y) else 0
  rw [show s.L (m*n) = f 1 m n by simp [f]]
  apply fork_invert f
  intro i
  split
  · rename_i h
    simpa only [f, cp_mul₁, h, true_and] using s.hecke i.x i.y
  · rename_i h
    simp [f, cp_mul₁, h]

lemma inverted_good {m : ℕ+} (h : m.Coprime s.N) (n : ℕ+) :
    HasSum (fun i : Fork m n => mob i.d * s.L i.x * s.L i.y) (s.L (m*n)) :=
  (s.inverted m n).congr_fun fun i => by
    rw [_root_.ite_eq_left (h.coprime_dvd_left (dv i.fst)), mul_assoc]

/-! ## Nonvanishing of the soft-prime factor

Given a vanishing soft Dirichlet series, every sum restricted
to multiples of m vanishes too, by the inverted relation. Then
sieve out all primes in the support. -/

variable {M : ℕ+}

private lemma fork_soft {m : ℕ+} (h : Soft M m)
    (f : ℕ+ → ℕ+ → ℕ+ → ℂ) (g : ℕ+ → ℂ)
    (row : ∀ d x, d*x = m → HasSum (fun k : SoftPart M => f d x k) 0)
    (col : ∀ n, HasSum (fun i : Fork m n => f i.d i.x i.y) (g n)) :
    HasSum (fun n : SoftPart M => g n) 0 := by
  let Index := Σ n : SoftPart M, Fork m n.1
  let p (a : Index) : Factor m := ⟨a.2.d, a.2.x, a.2.fst⟩
  suffices hs : HasSum (fun a : Index => f a.2.d a.2.x a.2.y) 0 from
    hs.sigma (fun n => col n.1)
  refine splitRows hasSum_zero p ?_
  rintro ⟨d, x, e⟩
  have hd := h.of_dvd (dv e)
  refine listVia (row d x e) (fun k =>
    ⟨⟨⟨_, hd.mul k.2⟩, ⟨d, x, k.1, e, rfl⟩⟩, rfl⟩) ?_ ?_ (fun _ => rfl)
  · intro u v hv
    have he := congrArg (fun a => a.1.2.y) hv
    exact Subtype.ext he
  · rintro ⟨⟨⟨n, hn⟩, ⟨d', x', k, e', ek⟩⟩, eq⟩ -
    change d' * k = n at ek
    subst n
    change (⟨d', x', e'⟩ : Factor m) = ⟨d, x, e⟩ at eq
    cases eq
    exact ⟨⟨k, hn.of_dvd (dvd_mul_left _ _)⟩, rfl⟩

lemma soft_nonzero (z : ℂ) :
    ¬ HasSum (fun k : SoftPart M => s.L k * cexp (z * ht k)) 0 := by
  intro hz
  let f n := s.L n * cexp (z * ht n)
  have mults (m : ℕ+) (h : Soft M m) :
      HasSum (fun k : SoftPart M => f (m*k)) 0 := by
    apply fork_soft h (fun d x y =>
      (mob d * (if d.Coprime s.N then s.L x else 0) * cexp (z * ht (m*d))) * f y)
      (fun k => f (m*k))
    · intro d x _
      simpa only [mul_zero, f] using hz.mul_left
        (mob d * (if d.Coprime s.N then s.L x else 0) * cexp (z * ht (m*d)))
    intro k
    refine ((s.inverted m k).mul_right _).congr_fun fun i => ?_
    simp only [f, fuse]
    congr 1
    · split <;> ring
    · have hk := congrArg ht i.snd
      rw [ht_mul] at hk
      simp only [ht_mul, ← hk, Complex.ofReal_add]
      ring
  let g (n : ℕ+) := (if M.Coprime n then 1 else 0) * f n
  have zero : HasSum (fun n : SoftPart M => g n) 0 := by
    apply fork_soft (soft_dvd (dvd_refl M)) (fun d _ y => mob d * f (d*y))
    · intro d x e
      rw [← mul_zero (mob d)]
      exact (mults d (soft_dvd (dv e))).mul_left _
    intro n
    exact ((mob_fork M n).mul_right (f n)).congr_fun fun i => by rw [i.snd]
  have unit : HasSum (fun n : SoftPart M => g n) 1 := by
    let t : SoftPart M := ⟨1, soft_dvd (one_dvd _)⟩
    refine (hasSum_ite_eq t 1).congr_fun fun n => ?_
    split
    · subst n
      simp [g, f, t, s.one]
    · rename_i h
      have : ¬ M.Coprime n := fun e => h (Subtype.ext (n.2.eq_one e.symm))
      simp [g, this]
  exact zero_ne_one (zero.unique unit)

end Setup

end BSD.P6.TwistMoment

end OAI.NumberTheory.BirchSwinnertonDyer
