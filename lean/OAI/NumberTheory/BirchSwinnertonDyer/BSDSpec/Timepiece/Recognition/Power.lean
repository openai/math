module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Chart

/-!
# Substitutions and coefficient change

A parameter substitution of given positive degree is determined by the image of
the parameter and exists for any valid image. Also functoriality in the coefficient
ring; finally the special case of a pure power substitution, and Frobenius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Function

namespace BSDSpec.Timepiece.Recognition

open HahnSeries
open scoped LaurentSeries

variable {R S : Type*} [CommRing R] [CommRing S]
  {i j : ℤ} {x y : LaurentSeries R}
  {m n : ℕ} {f g : LaurentSeries R →+* LaurentSeries R}

namespace Substitution

theorem scales (h : Substitution m f) : laur.Scales laur m f := fun _ _ => h.shift

theorem exact (h : Substitution m f) (hx : Exact i x) : Exact (m * i) (f x) :=
  (h.scales.strong hx.strong).exact

theorem of_scales (hc : ∀ r, f (single 0 r) = single 0 r) (hs : laur.Scales laur m f) :
    Substitution m f :=
  ⟨hc, fun hx => hs hx, by simpa using (hs.strong exact_T.strong).exact⟩

private theorem residue (h : Substitution m f) (a : R⸨X⸩) (ha : Lv 0 a) :
    ∃ r, Lv 1 (a - f (single 0 r)) := ⟨_, by rw [h.coeff]; exact ha.split⟩

private theorem ker (h : Substitution m f) (r) (hr : Lv 1 (f (single 0 r))) : r = 0 := by
  simpa [h.coeff] using hr 0 zero_lt_one

theorem reflect (h : Substitution m f) (hm : 0 < m) (k : Lv (m * i) (f x)) : Lv i x :=
  h.scales.reflect hm h.ker k

theorem injective (h : Substitution m f) (hm : 0 < m) : Injective f :=
  h.scales.injective hm h.ker

theorem bijective (h : Substitution 1 f) : Bijective f :=
  ⟨h.injective Nat.zero_lt_one, h.scales.surjective h.residue⟩

theorem span (h : Substitution m f) (hm : 0 < m) (y : R⸨X⸩) :
    ∃ x : Fin m → R⸨X⸩, ∑ i, f (x i) * T R ^ i.val = y :=
  h.scales.span hm h.residue _ (fun i => by simpa using exact_T.strong.pow i.val) y

theorem comp (hg : Substitution n g) (hf : Substitution m f) :
    Substitution (n * m) (g.comp f) := by
  apply of_scales
  · simp [hg.coeff, hf.coeff]
  · intro i a ha
    simpa [mul_assoc, laur_ge] using hg.shift (hf.shift ha)

theorem symm {e : R⸨X⸩ ≃+* R⸨X⸩} (h : Substitution 1 e.toRingHom) :
    Substitution 1 e.symm.toRingHom := by
  apply of_scales
  · intro r
    apply e.injective
    simpa using (h.coeff r).symm
  · intro i a ha
    apply h.reflect Nat.zero_lt_one
    simpa [laur_ge] using ha

end Substitution

theorem Exact.substitution (hx : Exact m x) (hm : 0 < m) :
    ∃ f, Substitution m f ∧ f (T R) = x := by
  obtain ⟨f, hc, ht, hs⟩ :=
    Mesh.evaluate laur_complete hm C (lv_single 0) hx.strong (fun _ => Commute.all ..)
  exact ⟨f, .of_scales hc hs, ht⟩

theorem Exact.parameter (hx : Exact 1 x) :
    ∃ e : R⸨X⸩ ≃+* R⸨X⸩, Substitution 1 e.toRingHom ∧ e (T R) = x := by
  obtain ⟨f, hf, ht⟩ := Exact.substitution hx Nat.zero_lt_one
  exact ⟨.ofBijective f hf.bijective, by exact hf, ht⟩

theorem T_pow (n : ℕ) : T R ^ n = single (n : ℤ) 1 := by simp [T, single_pow]

theorem single_nat (n : ℕ) (r : R) :
    single (n : ℤ) r = single 0 r * T R ^ n := by rw [T_pow, single_mul_single, zero_add, mul_one]

theorem Substitution.single_nat (h : Substitution m f) (n : ℕ) (r : R) :
    f (single (n : ℤ) r) = single 0 r * f (T R) ^ n := by
  rw [Recognition.single_nat, map_mul, h.coeff, map_pow]

theorem hom_ext {f g : R⸨X⸩ →+* S⸨X⸩}
    (hf : laur.Scales laur m f) (hg : laur.Scales laur m g) (hm : 0 < m)
    (hc : ∀ r, f (single 0 r) = g (single 0 r)) (ht : f (T R) = g (T R)) (x) :
    f x = g x := by
  induction x using series_induction with
  | single i r =>
    cases i with
    | ofNat n =>
      change f (single (n : ℤ) r) = g (single (n : ℤ) r)
      rw [single_nat, map_mul, map_mul, hc, map_pow, map_pow, ht]
    | negSucc n =>
      have e : single (Int.negSucc n) r * T R ^ (n + 1) = single 0 r := by
        rw [T_pow, single_mul_single, mul_one]
        rw [Int.negSucc_eq, Nat.cast_succ, neg_add_cancel]
      apply ((exact_T.unit.map f).pow (n + 1)).mul_right_cancel
      rw [← map_pow, ← map_mul, e, hc, map_pow, ht, ← map_pow, ← map_mul, e]
  | add _ _ h k => rw [map_add, h, k, map_add]
  | lim _ _ h ih => exact (hf.lim hm h).eq (hg.lim hm h) ih

theorem Substitution.ext (hf : Substitution m f) (hg : Substitution m g) (hm : 0 < m)
    (ht : f (T R) = g (T R)) (x) : f x = g x :=
  hom_ext hf.scales hg.scales hm (fun _ => by rw [hf.coeff, hg.coeff]) ht x

/-- Coefficient change. -/
def send (u : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map u
  map_zero' := HahnSeries.map_zero u.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add u.toAddMonoidHom
  map_one' := HahnSeries.map_one u.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul u.toNonUnitalRingHom

@[simp] theorem send_coeff (u : R →+* S) (x : R⸨X⸩) (i : ℤ) :
    (send u x).coeff i = u (x.coeff i) := rfl

@[simp] theorem send_single (u : R →+* S) (i : ℤ) (r : R) :
    send u (single i r) = single i (u r) := HahnSeries.map_single u.toAddMonoidHom.toZeroHom

@[simp] theorem send_T (u : R →+* S) : send u (T R) = T S := by simp [T]

theorem Lv.send (hx : Lv i x) (u : R →+* S) : Lv i (send u x) := by
  intro j hj
  rw [send_coeff, hx j hj, map_zero]

theorem Exact.send (hx : Exact i x) (u : R →+* S) : Exact i (send u x) :=
  ⟨hx.lv.send u, hx.2.map u⟩

theorem send_comp {A : Type*} [CommRing A] (v : S →+* A) (u : R →+* S) (x : R⸨X⸩) :
    send (v.comp u) x = send v (send u x) := HahnSeries.ext (funext fun _ => rfl)

theorem send_injective {u : R →+* S} (hu : Injective u) : Injective (send u) :=
  fun _ _ e => HahnSeries.ext (funext fun i => hu (congrArg (fun z => z.coeff i) e))

theorem exists_send (u : R →+* S) (z : S⸨X⸩) (h : ∀ i, ∃ r, u r = z.coeff i) :
    ∃ x, send u x = z := by
  choose r hr using h
  obtain ⟨x, hx⟩ := exists_series (fun i => if i < z.order then 0 else r i) z.order
    (fun _ hi => _root_.ite_eq_left hi)
  refine ⟨x, HahnSeries.ext (funext fun i => ?_)⟩
  rw [send_coeff, hx]
  split
  · rw [map_zero, coeff_eq_zero_of_lt_order ‹_›]
  · exact hr i

theorem Substitution.send {g : S⸨X⸩ →+* S⸨X⸩}
    (hf : Substitution m f) (hg : Substitution m g) (hm : 0 < m) (u : R →+* S)
    (ht : send u (f (T R)) = g (T S)) (x) :
    send u (f x) = g (send u x) := by
  change ((Recognition.send u).comp f) x = (g.comp (Recognition.send u)) x
  refine hom_ext ?_ ?_ hm ?_ ?_ x
  · exact fun _ _ h => (hf.shift h).send u
  · exact fun _ _ h => hg.shift (Lv.send h u)
  · simp [hf.coeff, hg.coeff]
  · simpa

/-!
## Power substitutions

Coefficients under X ↦ X^m and under Frobenius.
A sparsity (`Thin`) lemma controls iteration.
-/

theorem single_nat_pow (i : ℤ) (m : ℕ) (r : R) :
    single i r ^ m = single (m * i) (r ^ m) := by
  rw [single_pow, nsmul_eq_mul]

theorem Exact.pow (hx : Exact i x) (m : ℕ) : Exact (i * m) (x ^ m) :=
  (hx.strong.pow m).exact

theorem exact_T_pow (m : ℕ) : Exact m (T R ^ m) := by simpa using exact_T.pow (R := R) m

namespace Substitution

theorem pure_single (h : Substitution m f) (ht : f (T R) = T R ^ m) (i : ℤ) (r : R) :
    f (single i r) = single (m * i) r := by
  cases i with
  | ofNat n =>
    change f (single (n : ℤ) r) = single (m * (n : ℤ)) r
    rw [h.single_nat, ht, ← pow_mul, T_pow, single_mul_single, zero_add, mul_one, Nat.cast_mul]
  | negSucc n =>
    apply ((exact_T.unit.map f).pow (n + 1)).mul_right_cancel
    rw [← map_pow, ← map_mul, T_pow, single_mul_single]
    have e : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 := by
      rw [Int.negSucc_eq, Nat.cast_succ, neg_add_cancel]
    rw [e, h.coeff, ← T_pow, map_pow, ht, ← pow_mul, T_pow, single_mul_single, Nat.cast_mul,
      ← mul_add, e, mul_zero]

theorem pure_coeff (h : Substitution m f) (hm : 0 < m)
    (ht : f (T R) = T R ^ m) (x) (i : ℤ) :
    (f x).coeff i = if (m : ℤ) ∣ i then x.coeff (i / m) else 0 := by
  have pos : (m : ℤ) ≠ 0 := by omega
  induction x using series_induction with
  | single j r =>
    rw [h.pure_single ht]
    split
    · rename_i hd
      rw [coeff_single, coeff_single]
      simp only [← mul_right_inj' pos (b := i / m), Int.mul_ediv_cancel' hd]
      split <;> simp [*]
    · rename_i hd
      exact coeff_single_of_ne (fun e => hd ⟨_, e⟩)
  | add _ _ h k =>
    rw [map_add, coeff_add, h, k, coeff_add]
    split <;> simp
  | lim _ _ hx ih =>
    obtain ⟨n, e, e'⟩ := (((h.scales.lim hm hx).coeff i).and (hx.coeff (i / m))).exists
    rw [← e, ih, e']

theorem pure_coeff_mul (h : Substitution m f) (hm : 0 < m)
    (ht : f (T R) = T R ^ m) (x) (i : ℤ) : (f x).coeff (m * i) = x.coeff i := by
  rw [h.pure_coeff hm ht, _root_.ite_eq_left (dvd_mul_right ..), Int.mul_ediv_cancel_left]
  omega

end Substitution

theorem laur_char (p : ℕ) [CharP R p] : CharP R⸨X⸩ p :=
  charP_of_injective_ringHom (f := C (R := R) (Γ := ℤ)) C_injective p

attribute [local instance] laur_char

variable (p : Nat.Primes) [CharP R p]

theorem Substitution.pure_frob (h : Substitution ((p : ℕ) ^ n) f)
    (ht : f (T R) = T R ^ ((p : ℕ) ^ n)) (x) :
    f (Recognition.send (iterateFrobenius R p n) x) = x ^ ((p : ℕ) ^ n) := by
  change (f.comp (Recognition.send _)) x = _
  rw [← iterateFrobenius_def]
  refine hom_ext ?_ ?_ (pow_pos p.2.pos n) ?_ ?_ x
  · exact fun _ _ hx => h.shift (Lv.send hx _)
  · intro i a ha
    rw [iterateFrobenius_def, mul_comm]
    exact Lv.pow ha _
  · intro r
    rw [RingHom.comp_apply, send_single, h.coeff, iterateFrobenius_def, iterateFrobenius_def,
      single_nat_pow, mul_zero]
  · rw [RingHom.comp_apply, send_T, ht, iterateFrobenius_def]

theorem frob_coeff (n : ℕ) (x : R⸨X⸩) (i : ℤ) :
    (x ^ ((p : ℕ) ^ n)).coeff i =
      if (((p : ℕ) ^ n : ℕ) : ℤ) ∣ i then x.coeff (i / (((p : ℕ) ^ n : ℕ) : ℤ)) ^ ((p : ℕ) ^ n)
      else 0 := by
  have hn := pow_pos p.2.pos n
  obtain ⟨f, hf, ht⟩ := (exact_T_pow (R := R) _).substitution hn
  rw [← hf.pure_frob p ht, hf.pure_coeff hn ht, send_coeff, iterateFrobenius_def]

theorem frob_coeff_mul (n : ℕ) (x : R⸨X⸩) (i : ℤ) :
    (x ^ ((p : ℕ) ^ n)).coeff ((((p : ℕ) ^ n : ℕ) : ℤ) * i) =
      x.coeff i ^ ((p : ℕ) ^ n) := by
  rw [frob_coeff, _root_.ite_eq_left (dvd_mul_right ..), Int.mul_ediv_cancel_left]
  exact_mod_cast (pow_pos p.2.pos n).ne'

theorem constant_of_pow (hn : 0 < n) (hx : x ^ ((p : ℕ) ^ n) = x) :
    x = single 0 (x.coeff 0) := by
  refine HahnSeries.ext (funext fun i => ?_)
  by_cases hi : i = 0
  · simp [hi]
  rw [coeff_single_of_ne hi]
  let q := (p : ℕ) ^ n
  have hq : 1 < q := one_lt_pow₀ p.2.one_lt hn.ne'
  induction h : i.natAbs using Nat.strong_induction_on generalizing i with
  | h a ih =>
    rw [← hx]
    by_cases d : (q : ℤ) ∣ i
    · obtain ⟨j, rfl⟩ := d
      have hj := right_ne_zero_of_mul hi
      have lt : j.natAbs < a := by
        rw [← h, Int.natAbs_mul, Int.natAbs_natCast]
        simpa using mul_lt_mul_of_pos_right hq (Int.natAbs_pos.mpr hj)
      rw [frob_coeff_mul p n x j, ih _ lt j hj rfl, zero_pow (pow_pos p.2.pos n).ne']
    · rw [frob_coeff, _root_.ite_eq_right d]

/-- Sparsity at a given step. -/
def Thin (m : ℕ) (x : R⸨X⸩) : Prop := ∀ i, ¬ (m : ℤ) ∣ i → x.coeff i = 0

theorem Thin.frob (h : Thin m x) (n : ℕ) :
    Thin ((p : ℕ) ^ n * m) (x ^ ((p : ℕ) ^ n)) := by
  intro i hi
  rw [frob_coeff]
  split
  · rename_i d
    rw [h, zero_pow (pow_pos p.2.pos n).ne']
    intro e
    apply hi
    rw [Nat.cast_mul]
    exact (mul_dvd_mul_left _ e).trans (dvd_of_eq (Int.mul_ediv_cancel' d))
  · rfl

theorem Substitution.thin (h : Substitution m f) (hm : 0 < m) (step : ∀ y, Thin m (f y))
    (hx : Thin ((p : ℕ) ^ n) x) : Thin ((p : ℕ) ^ n * m) (f x) := by
  intro i hi
  obtain ⟨k, hk⟩ := ((h.scales.lim hm (box_lim x)).coeff i).exists
  rw [← hk, box, map_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : (((p : ℕ) ^ n : ℕ) : ℤ) ∣ j
  · obtain ⟨l, rfl⟩ := hj
    have e (r : R) :
        single ((((p : ℕ) ^ n : ℕ) : ℤ) * l) r =
          single 0 r * (single l (1 : R)) ^ ((p : ℕ) ^ n) := by
      rw [single_nat_pow, one_pow, single_mul_single, zero_add, mul_one]
    rw [e, map_mul, h.coeff, coeff_single_zero_mul, map_pow, (step _).frob p n i hi, mul_zero]
  · rw [hx j hj, map_zero, map_zero, coeff_zero]

/-- Over perfect coefficients, sparseness really gives a root. -/
theorem Thin.root (surj : Surjective fun r : R => r ^ ((p : ℕ) ^ n))
    (hx : Thin ((p : ℕ) ^ n) x) : ∃ y, y ^ ((p : ℕ) ^ n) = x := by
  let q := (p : ℕ) ^ n
  have hq : 0 < q := pow_pos p.2.pos _
  have cut (i : ℤ) : ∃ r, r ^ q = x.coeff (q * i) ∧ ((q : ℤ) * i < x.order → r = 0) := by
    by_cases h : (q : ℤ) * i < x.order
    · exact ⟨0, by rw [zero_pow hq.ne', coeff_eq_zero_of_lt_order h], fun _ => rfl⟩
    · obtain ⟨r, e⟩ := surj (x.coeff (q * i))
      exact ⟨r, e, fun k => (h k).elim⟩
  choose r hr hz using cut
  obtain ⟨y, hy⟩ := exists_series r (min 0 x.order) (by
    intro i hi
    apply hz
    calc
      (q : ℤ) * i ≤ 1 * i := mul_le_mul_of_nonpos_right (by omega) (by omega)
      _ < _ := by omega)
  refine ⟨y, HahnSeries.ext (funext fun i => ?_)⟩
  by_cases d : (q : ℤ) ∣ i
  · obtain ⟨j, rfl⟩ := d
    rw [frob_coeff_mul p n y j, hy]
    exact hr j
  · rw [frob_coeff, _root_.ite_eq_right d, hx i d]

end BSDSpec.Timepiece.Recognition

end OAI.NumberTheory.BirchSwinnertonDyer
