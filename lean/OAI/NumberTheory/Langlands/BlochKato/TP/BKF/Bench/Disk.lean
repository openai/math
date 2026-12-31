module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Bench.Growth

/-!
## Bounded disk rings as subrings of formal expansions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF


namespace Bench

variable {p : ℕ} {R : Type*} [CommRing R] (b : Bench p R)

lemma bound_p_mul {n} {x : b.E} (h : b.Bound n x) (k : ℕ) :
    b.Bound n ((p : b.E) ^ k * x) := by
  change _ ∈ b.D n
  exact mul_mem (pow_mem (natCast_mem _ _) _) h

def disk (n : ℕ) : Subring b.E where
  carrier := {x | ∃ k : ℕ, b.Bound n ((p : b.E) ^ k * x)}
  zero_mem' := ⟨0, by simpa using (show b.Bound n _ from b.bound_base n 0)⟩
  one_mem' := ⟨0, by simpa using (show b.Bound n _ from b.bound_base n 1)⟩
  add_mem' := by
    rintro x y ⟨i, h⟩ ⟨j, g⟩
    refine ⟨i + j, ?_⟩
    rw [pow_add, mul_add, mul_assoc, mul_assoc, mul_left_comm _ _ x]
    exact (b.bound_p_mul h _).add (b.bound_p_mul g _)
  mul_mem' := by
    rintro x y ⟨i, h⟩ ⟨j, g⟩
    exact ⟨i + j, by rw [pow_add, mul_mul_mul_comm]; exact h.mul g⟩
  neg_mem' := by
    rintro x ⟨i, h⟩
    exact ⟨i, by rw [mul_neg]; exact h.neg⟩

abbrev B (n : ℕ) := ↥(b.disk n)

/-- Bounded subring in B. -/
def ball (n : ℕ) : Subring (b.B n) := (b.D n).comap (b.disk n).subtype

lemma D_le (n) : b.D n ≤ b.disk n := fun _ h => ⟨0, by rwa [pow_zero, one_mul]⟩

/-- Inclusion of bounded elements. -/
def j (n) : b.D n →+* b.B n := Subring.inclusion (b.D_le n)

def i (n) : R →+* b.B n := (b.j n).comp (b.inD n)

abbrev expn (n) := (b.disk n).subtype

lemma expn_i (n r) : b.expn n (b.i n r) = b.base r := rfl

lemma expn_inj (n) : Function.Injective (b.expn n) := Subtype.val_injective

lemma i_inj (n) : Function.Injective (b.i n) := fun _ _ h =>
  b.base_inj (congrArg (b.expn n) h)

lemma j_inj (n) : Function.Injective (b.j n) := fun _ _ h =>
  Subtype.ext (congrArg (b.expn n) h)

lemma j_ball (n a) : b.j n a ∈ b.ball n := a.property

lemma ball_lift {n} {x : b.B n} (hx : x ∈ b.ball n) :
    ∃ a, b.j n a = x := ⟨⟨x, hx⟩, rfl⟩

lemma i_ball (n r) : b.i n r ∈ b.ball n := b.j_ball _ _

lemma clear {n} (x : b.B n) : ∃ k : ℕ, (p : b.B n) ^ k * x ∈ b.ball n := by
  obtain ⟨k, hk⟩ := x.property
  refine ⟨k, ?_⟩
  change b.expn _ _ ∈ b.D n
  rw [map_mul, map_pow, map_natCast]
  exact hk


lemma unit_p (n) : IsUnit (p : b.B n) := by
  obtain ⟨x, hx⟩ := b.punit.exists_right_inv
  have h : x ∈ b.disk n := ⟨1, by
    rw [pow_one, hx]; simpa using b.bound_base n 1⟩
  refine isUnit_iff_exists_inv.mpr ⟨⟨x, h⟩, b.expn_inj _ ?_⟩
  rw [map_mul, map_natCast, map_one]
  exact hx

def iQ (n) : b.Coeff →+* b.B n :=
  IsLocalization.Away.lift (p : R) (g := b.i n) (by rw [map_natCast]; exact b.unit_p n)

lemma iQ_loc (n r) : b.iQ n (b.loc r) = b.i n r := IsLocalization.Away.lift_eq ..

lemma expn_iQ (n x) : b.expn n (b.iQ n x) = b.rational x := by
  have : (b.expn n).comp (b.iQ n) = b.rational := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : R))
    refine RingHom.ext fun r => ?_
    change b.expn _ (b.iQ _ (b.loc r)) = _
    rw [b.iQ_loc]
    rfl
  exact DFunLike.congr_fun this x

lemma iQ_inj (n) : Function.Injective (b.iQ n) := fun _ _ h =>
  b.rational_inj (by rw [← b.expn_iQ n, ← b.expn_iQ n, h])


variable {S : Type*} [CommRing S]

/-- For a map of formal rings, the induced map of disks exists if
orders shift up to some bounded defect d. The denominator cost
is just d. -/
lemma map_bound {n m d : ℕ} (c : Bench p S)
    (f : b.E →+* c.E) (i : R →+* S)
    (ei : ∀ r, f (b.base r)=c.base (i r))
    (hf : ∀ k : ℕ, c.z ^ (m * k) ∣ i b.z ^ (n * (k + d))) {x : b.E} (hx : b.Bound n x) :
    c.Bound m ((p : c.E) ^ d * f x) := by
  intro k
  obtain ⟨r, h⟩ := hx (k + d)
  have := map_dvd f h
  rw [map_pow, ei, map_sub, map_mul, map_pow, map_natCast, ei, pow_add, mul_assoc,
    show k + d + 1=k + 1 + d by omega] at this
  refine ⟨i r, dvd_trans ?_ this⟩
  simpa only [map_pow] using map_dvd c.base (hf (k + 1))

lemma disk_map {n m d : ℕ} (c : Bench p S)
    (f : b.E →+* c.E) (i : R →+* S)
    (ei : ∀ r, f (b.base r)=c.base (i r))
    (hf : ∀ k : ℕ, c.z ^ (m * k) ∣ i b.z ^ (n * (k + d))) :
    ∃ j : b.B n →+* c.B m,
      (∀ x, c.expn m (j x) = f (b.expn n x)) ∧
      (∀ r, j (b.i n r) = c.i m (i r)) ∧
      ∀ x ∈ b.ball n, (p : c.B m) ^ d * j x ∈ c.ball m := by
  have hm (x : b.B n) : f x ∈ c.disk m := by
    obtain ⟨k, hk⟩ := x.property
    have := b.map_bound c f i ei hf hk
    rw [map_mul, map_pow, map_natCast, ← mul_assoc, ← pow_add] at this
    exact ⟨_, this⟩
  let j := (f.comp (b.expn n)).codRestrict (c.disk m) hm
  refine ⟨j, fun _ => rfl, fun r => c.expn_inj _ (ei r), fun x hx => ?_⟩
  change c.expn m _ ∈ c.D m
  rw [map_mul, map_pow, map_natCast]
  exact b.map_bound c f i ei hf hx

def restrict {n m} (le : m ≤ n) : b.B n →+* b.B m :=
  Subring.inclusion (fun _ h => h.elim fun k hk => ⟨k, b.bound_mono hk le⟩)

/-- A tail truncation with no extra denominator cost. -/
lemma truncate {n} {x : b.B n} (hx : x ∈ b.ball n) (k : ℕ) :
    ∃ r y, y ∈ b.ball n ∧
      (p : b.B n) ^ k * x = b.i n r + b.i n b.z ^ (n * k) * y := by
  induction k generalizing x with
  | zero => exact ⟨0, x, hx, by simp⟩
  | succ k ih =>
    obtain ⟨a, rfl⟩ := b.ball_lift hx
    obtain ⟨s, u, rfl⟩ := b.headD a
    obtain ⟨r, y, hy, e⟩ := ih (b.j_ball n u)
    have hpt := congrArg (b.j n) (b.ptD n)
    rw [map_mul, map_natCast] at hpt
    change _ = b.i n _ at hpt
    rw [map_pow] at hpt
    rw [map_add, map_mul]
    refine ⟨(p : R) ^ (k + 1) * s + b.z ^ n * r, y, hy, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, Nat.mul_add, mul_one, pow_add _ _ n]
    rw [mul_add]
    rw [pow_succ, mul_assoc, mul_assoc _ _ (_ * _),
      ← mul_assoc (↑p : b.B n) (b.j n (b.T n)), hpt]
    rw [mul_left_comm _ (b.i n b.z ^ n), e]
    change _ * (_ * (b.i n s)) + _ = _
    ring

end Bench
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
