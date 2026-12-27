module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.CoeffAPI

/-! Elementary terminology for primary torsion. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Function Modular.Auto

/-- All nonzero natural numbers act surjectively. -/
def Divisible (A : Type*) [AddCommGroup A] : Prop :=
  ∀ n : ℕ, n ≠ 0 → Surjective fun x : A => n • x

def Killed (p : Nat.Primes) (n : ℕ) {A : Type*} [AddCommGroup A] (x : A) : Prop :=
  p.val ^ n • x = 0

def Tors (p : Nat.Primes) {A : Type*} [AddCommGroup A] (x : A) : Prop :=
  ∃ n, Killed p n x

/-- Every element is killed by a power of `p`. -/
def primary (p : Nat.Primes) (A : Type*) [AddCommGroup A] : Prop :=
  ∀ x : A, Tors p x

variable {A B C F : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {p : Nat.Primes} {n m : ℕ} {x y : A}

@[simp] theorem killed_zero : Killed p n (0 : A) := smul_zero _

theorem Killed.eq (hx : Killed p n x) : p.val ^ n • x = 0 := hx

@[simp] theorem killed_zero_iff : Killed p 0 x ↔ x = 0 := by simp [Killed]

theorem killed_iff : Killed p n x ↔ p.val ^ n • x = 0 := Iff.rfl

theorem killed_iff_dvd : Killed p n x ↔ addOrderOf x ∣ p.val ^ n :=
  addOrderOf_dvd_iff_nsmul_eq_zero.symm

theorem Killed.tors (hx : Killed p n x) : Tors p x := ⟨_, hx⟩

theorem Killed.mono (hx : Killed p n x) (h : n ≤ m) : Killed p m x :=
  killed_iff_dvd.mpr (dvd_trans (killed_iff_dvd.mp hx) (pow_dvd_pow _ h))

theorem Killed.map (hx : Killed p n x) [FunLike F A B] [AddMonoidHomClass F A B] (f : F) :
    Killed p n (f x) := by rw [killed_iff, ← map_nsmul, hx.eq, map_zero]

theorem killed_map_iff [FunLike F A B] [AddMonoidHomClass F A B] {f : F} (hf : Injective f) :
    Killed p n (f x) ↔ Killed p n x :=
  ⟨fun hx => hf <| by rw [map_nsmul, hx.eq, map_zero], fun hx => hx.map f⟩

theorem Killed.nsmul (hx : Killed p n x) (k : ℕ) : Killed p n (k • x) := by
  rw [killed_iff, smul_comm, hx.eq, smul_zero]

@[simp] theorem killed_neg : Killed p n (-x) ↔ Killed p n x := by simp [Killed]

theorem Killed.neg (hx : Killed p n x) : Killed p n (-x) := killed_neg.mpr hx

theorem Killed.add (hx : Killed p n x) (hy : Killed p n y) : Killed p n (x+y) := by
  rw [killed_iff, smul_add, hx.eq, hy.eq, zero_add]

theorem Killed.sub (hx : Killed p n x) (hy : Killed p n y) : Killed p n (x-y) := by
  rw [killed_iff, smul_sub, hx.eq, hy.eq, sub_zero]

theorem killed_shift : Killed p n (p.val ^ m • x) ↔ Killed p (n + m) x := by
  simp [Killed, pow_add, mul_smul]

@[simp] theorem tors_zero : Tors p (0 : A) := ⟨0, killed_zero⟩

theorem Tors.map (hx : Tors p x) [FunLike F A B] [AddMonoidHomClass F A B] (f : F) :
    Tors p (f x) := by obtain ⟨_, h⟩ := hx; exact ⟨_, h.map f⟩

theorem tors_map_iff [FunLike F A B] [AddMonoidHomClass F A B] {f : F} (hf : Injective f) :
    Tors p (f x) ↔ Tors p x := by simp [Tors, killed_map_iff hf]

@[simp] theorem tors_neg : Tors p (-x) ↔ Tors p x := by simp [Tors]

theorem Tors.neg (hx : Tors p x) : Tors p (-x) := tors_neg.mpr hx

theorem Tors.add (hx : Tors p x) (hy : Tors p y) : Tors p (x+y) := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  exact ⟨_, (hx.mono (le_max_left ..)).add (hy.mono (le_max_right ..))⟩

theorem Tors.sub (hx : Tors p x) (hy : Tors p y) : Tors p (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem Tors.nsmul (hx : Tors p x) (k : ℕ) : Tors p (k • x) := by
  obtain ⟨_, h⟩ := hx; exact ⟨_, h.nsmul k⟩

@[simp] theorem tors_shift : Tors p (p.val ^ m • x) ↔ Tors p x :=
  ⟨fun ⟨_, h⟩ => (killed_shift.mp h).tors, fun hx => hx.nsmul _⟩

theorem Tors.order (hx : Tors p x) : ∃ n : ℕ, addOrderOf x = p.val ^ n := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, _, h⟩ := (Nat.dvd_prime_pow p.prop).mp (killed_iff_dvd.mp hx)
  exact ⟨_, h⟩

theorem Killed.transfer (hx : Killed p n x) {k k' : ℕ}
    (h : k • (PMod.gen n : PMod p) = k' • PMod.gen n) :
    k • x = k' • x := by
  rw [nsmul_eq_nsmul_iff_modEq] at *
  rw [PMod.addOrderOf_gen] at h
  exact h.of_dvd (killed_iff_dvd.mp hx)

@[simp] theorem killed_gen : Killed p n (PMod.gen n : PMod p) := PMod.pow_gen _

theorem Killed.multiple {t : PMod p} (ht : Killed p n t) :
    ∃ k : ℕ, t = k • PMod.gen n :=
  (PMod.nsmul_gen_of_killed ht).imp (fun _ => Eq.symm)

theorem gen_nsmul (p : Nat.Primes) (n m : ℕ) :
    p.val ^ m • (PMod.gen (n + m) : PMod p) = PMod.gen n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_smul, ← add_assoc, PMod.gen_succ, ih]

theorem Tors.sep (hx : Tors p x) (hy : Tors p y)
    (h : ∀ f : A →+ PMod p, f x = f y) : x = y := by
  rw [← sub_eq_zero]
  by_contra hxy
  obtain ⟨f, hf⟩ := PMod.detect (hx.sub hy) hxy
  exact hf <| by rw [map_sub, h, sub_self]

/-- A maximal-order element of a nonempty finite family,
with a character detecting its order. -/
theorem max_order (s : Finset A) (hs : s.Nonempty) (h : ∀ x ∈ s, Tors p x) :
    ∃ (x : A) (n : ℕ) (f : A →+ PMod p),
      x ∈ s ∧ f x = PMod.gen n ∧ ∀ y ∈ s, Killed p n y := by
  obtain ⟨x, hx, hmax⟩ := s.exists_max_image addOrderOf hs
  obtain ⟨n, hn⟩ := (h x hx).order
  obtain ⟨f, hf⟩ := PMod.read_exact hn
  refine ⟨_, _, _, hx, hf, fun y hy => ?_⟩
  obtain ⟨m, hm⟩ := (h y hy).order
  rw [killed_iff_dvd, hm]
  have hb := hmax y hy
  rw [hn, hm] at hb
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ p.prop.one_lt).mp hb)

theorem primary.of_injective [FunLike F A B] [AddMonoidHomClass F A B]
    (h : primary p B) {f : F} (hf : Injective f) :
    primary p A := fun _ => (tors_map_iff hf).mp (h _)

theorem primary.of_surjective [FunLike F A B] [AddMonoidHomClass F A B]
    (h : primary p A) {f : F} (hf : Surjective f) : primary p B := by
  rintro y; obtain ⟨x, rfl⟩ := hf y; exact (h x).map f

theorem primary.of_exact [FunLike F A B] [AddMonoidHomClass F A B]
    {G : Type*} [FunLike G B C] [AddMonoidHomClass G B C] {f : F} {g : G}
    (h : Exact f g) (hA : primary p A) (hC : primary p C) : primary p B := by
  intro b
  obtain ⟨n, hn⟩ := hC (g b)
  obtain ⟨a, ha⟩ := (h (p.val ^ n • b)).mp (by rw [map_nsmul, hn.eq])
  exact (tors_shift (m := n)).mp (ha ▸ (hA a).map f)

theorem primary.divisible (h : primary p A) (hs : Surjective (fun x : A => p.val • x)) :
    Divisible A := divisible_of_p h hs

@[simp] theorem primary_pmod : primary p (PMod p) := PMod.exists_killed

@[simp] theorem divisible_pmod : Divisible (PMod p) := PMod.nsmul_surjective

theorem Divisible.of_surjective [FunLike F A B] [AddMonoidHomClass F A B]
    (h : Divisible A) {f : F} (hf : Surjective f) : Divisible B := by
  intro n hn y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨a, rfl⟩ := h n hn x
  exact ⟨_, (map_nsmul f n a).symm⟩

theorem Divisible.div (h : Divisible A) (p : Nat.Primes) (n : ℕ) (x : A) :
    ∃ y, p.val ^ n • y = x := h _ (pow_ne_zero _ p.prop.ne_zero) x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
