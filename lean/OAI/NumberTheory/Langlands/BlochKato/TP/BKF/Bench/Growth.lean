module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Bench

/-!
## Boundedness on the open disc

Instead of using circles directly, work on open discs with an
adic denominator-growth condition. For threshold n > 0 the variable
T=Z ^ n / p behaves like a formal power series variable. Roughly,
our bounded subring has presentation
`R⟦T⟧/(pT - Z ^ n)`. At n=0 we simply allow all of E (the completeness
results will need n>0).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

variable {p : ℕ} {R : Type*} [CommRing R]

namespace Bench
variable (b : Bench p R)

/-- Growth control at a single degree. -/
def At (n k : ℕ) (x : b.E) := ∃ r, b.Z ^ (n * (k + 1)) ∣ (p : b.E) ^ k * x - b.base r

def Bound (n : ℕ) (x : b.E) := ∀ k, b.At n k x

variable {n k : ℕ}

def t (n : ℕ) : b.E := (b.punit.unit⁻¹: b.Eˣ).val * b.Z ^ n

lemma pt (n : ℕ) : (p : b.E) * b.t n = b.Z ^ n := by
  rw [t, ← mul_assoc, b.punit.mul_val_inv, one_mul]

lemma treg (n : ℕ) : IsRegular (b.t n) :=
  reg_of_dvd (b.reg.pow n) ⟨p, by rw [mul_comm, b.pt]⟩

lemma bound_base (n : ℕ) (r) : b.Bound n (b.base r) := fun k =>
  ⟨(p : R) ^ k * r, by rw [map_mul, map_pow, map_natCast, sub_self]; exact dvd_zero _⟩

lemma at_t (x : b.E) : b.At n 0 (b.t n * x) := by
  refine ⟨0, ?_⟩
  rw [Nat.zero_add, mul_one, pow_zero, one_mul, map_zero, sub_zero, t]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

variable {b} {x y : b.E}

lemma At.add (h : b.At n k x) (g : b.At n k y) : b.At n k (x + y) := by
  obtain ⟨r, d⟩ := h
  obtain ⟨s, e⟩ := g
  exact ⟨r + s, by rw [map_add, mul_add _ x y, add_sub_add_comm]; exact dvd_add d e⟩

lemma At.base_mul (h : b.At n k x) (r) : b.At n k (b.base r * x) := by
  obtain ⟨s, d⟩ := h
  exact ⟨r * s, by rw [mul_left_comm, map_mul, ← mul_sub]; exact dvd_mul_of_dvd_right d _⟩

lemma at_shift : b.At n (k + 1) (b.t n * x) ↔ b.At n k x := by
  unfold At
  have ee : (p : b.E) ^ (k + 1) * (b.t n * x)=b.Z ^ n * ((p : b.E) ^ k * x) := by
    rw [pow_succ, mul_assoc, ← mul_assoc (↑p : b.E), b.pt, mul_left_comm]
  have zz : b.Z ^ (n * (k + 1 + 1))= b.Z ^ n * b.Z ^ (n * (k + 1)) := by rw [← pow_add, mul_add, mul_one, add_comm]
  simp only [ee, zz]
  constructor
  · rintro ⟨r, d⟩
    obtain ⟨s, rfl⟩ := b.dvd_base.mp ((dvd_sub_right
      (dvd_mul_right _ _)).mp ((dvd_mul_right _ _).trans d))
    rw [map_mul, map_pow] at d
    change _ ∣ b.Z ^ n*_ - b.Z ^ n*_ at d
    rw [← mul_sub] at d
    exact ⟨_, dvd_cancel (b.reg.pow _) d⟩
  · rintro ⟨r, d⟩
    exact ⟨b.z ^ n * r, by
      rw [map_mul, map_pow]
      change _ ∣ b.Z ^ n*_ - b.Z ^ n*_
      rw [← mul_sub]; exact mul_dvd_mul_left _ d⟩

lemma bound_t_mul : b.Bound n (b.t n * x) ↔ b.Bound n x := by
  constructor
  · exact fun h _ => at_shift.mp (h _)
  · rintro h (_|k)
    · exact b.at_t x
    · exact at_shift.mpr (h k)

lemma Bound.add (h : b.Bound n x) (g : b.Bound n y) : b.Bound n (x + y) :=
  fun k => (h k).add (g k)

lemma Bound.neg (h : b.Bound n x) : b.Bound n (-x) :=
  fun k => by simpa using (h k).base_mul (-1)

lemma Bound.head (h : b.Bound n x) :
    ∃ r y, b.Bound n y ∧ x = b.base r + b.t n * y := by
  obtain ⟨r, d⟩ := h 0
  rw [Nat.zero_add, mul_one, pow_zero, one_mul, ← b.pt] at d
  obtain ⟨y, e⟩ := (dvd_mul_left _ _).trans d
  refine ⟨r, y, bound_t_mul.mp ?_, sub_eq_iff_eq_add'.mp e⟩
  rw [← e, sub_eq_add_neg]
  exact h.add (b.bound_base _ _).neg

lemma Bound.mul (h : b.Bound n x) (g : b.Bound n y) : b.Bound n (x * y) := by
  intro k
  induction k generalizing x with
  | zero =>
    obtain ⟨r, z, -, rfl⟩ := h.head
    rw [add_mul, mul_assoc]
    exact ((g 0).base_mul r).add (b.at_t _)
  | succ k ih =>
    obtain ⟨r, z, hz, rfl⟩ := h.head
    rw [add_mul, mul_assoc]
    exact ((g _).base_mul r).add (at_shift.mpr (ih hz))

variable (b)

def D (n : ℕ) : Subring b.E where
  carrier := {x | b.Bound n x}
  one_mem' := by simpa using (show b.Bound n _ from b.bound_base n 1)
  zero_mem' := by simpa using (show b.Bound n _ from b.bound_base n 0)
  add_mem' := Bound.add
  neg_mem' := Bound.neg
  mul_mem' := Bound.mul

def inD (n : ℕ) : R →+* b.D n := b.base.codRestrict _ (b.bound_base n)

def T (n : ℕ) : b.D n := ⟨b.t n, show b.Bound n _ by
  simpa using bound_t_mul.mpr (b.bound_base n 1)⟩

lemma ptD (n : ℕ) : (p : b.D n) * b.T n = b.inD n (b.z ^ n) := by
  apply Subtype.ext
  rw [map_pow, Subring.coe_mul, Subring.coe_natCast, Subring.coe_pow]
  exact b.pt n

lemma headD (x : b.D n) : ∃ r y, x = b.inD n r + b.T n * y :=
  (Bound.head x.property).elim fun r ⟨y, hy, e⟩ => ⟨r, ⟨y, hy⟩, Subtype.ext e⟩

lemma t_dvd {r} : b.T n ∣ b.inD n r ↔ b.z ^ n ∣ r := by
  constructor
  · rintro ⟨w, h⟩
    have e : b.base r = b.t n * (w : b.E) := congrArg Subtype.val h
    apply b.dvd_base.mp
    rw [e, t]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  · intro d
    exact dvd_trans (by rw [← b.ptD]; exact dvd_mul_left ..) (map_dvd _ d)

lemma tClosed (hn : 0 < n) : Closed (b.T n) := by
  have d : b.Z ∣ b.t n := dvd_mul_of_dvd_right (dvd_pow_self _ hn.ne') _
  have ht := b.closed.dvd d
  constructor
  · intro x hx
    apply Subtype.ext
    refine ht.sep x (fun k => ?_)
    have := map_dvd (b.D n).subtype (hx k)
    rw [map_pow] at this
    exact this
  · intro x
    obtain ⟨y, e⟩ := ht.solve (fun i => x i)
    have h (i) : b.Bound n (y i) := by
      intro k
      induction k generalizing i with
      | zero =>
          rw [e]
          exact ((show b.Bound n _ from (x i).property) 0).add (b.at_t _)
      | succ k ih =>
        rw [e]
        exact ((show b.Bound n _ from (x i).property) _).add (at_shift.mpr (ih _))
    exact ⟨fun i => ⟨_, h i⟩, fun i => Subtype.ext (e i)⟩

lemma pairD : Pair (p : b.D n) (b.T n) := by
  apply Pair.symm
  refine ⟨reg_of_zero (fun x e => Subtype.ext ((b.treg n).left ?_)),
    reg_of_zero (fun x e => Subtype.ext (b.punit.mul_left_cancel ?_)), ?_⟩
  all_goals try
    have := congrArg Subtype.val e
    rw [Subring.coe_mul] at this
    simpa [T] using this
  intro x h
  obtain ⟨r, y, rfl⟩ := b.headD x
  rw [mul_add, dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right ..) _),
    ← map_natCast (b.inD n) p, ← map_mul, b.t_dvd] at h
  exact dvd_add (b.t_dvd.mpr ((b.ok.symm.pow_left n).cancel h)) (dvd_mul_right ..)

lemma pClosedD (hn : 0 < n) : Closed (p : b.D n) := by
  apply Closed.lift (b.tClosed hn) (fun _ => b.pairD.symm.cancel) b.pairD.snd
  · intro x hx
    obtain ⟨r, w, rfl⟩ := b.headD x
    rw [dvd_add_left (dvd_mul_right ..), b.t_dvd]
    apply (b.ok.pow_right n).dvd_of_approx b.pClosed
    intro k
    obtain ⟨y, h⟩ := hx k
    obtain ⟨s, v, rfl⟩ := b.headD y
    rw [mul_add, add_sub_add_comm,
      dvd_add_left (dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_right (dvd_mul_right ..) _)),
      ← map_natCast (b.inD n) p, ← map_pow, ← map_mul, ← map_sub, b.t_dvd] at h
    obtain ⟨c, e⟩ := h
    exact ⟨c, s, sub_eq_iff_comm.mp e⟩
  · intro x
    choose r w e using fun i => b.headD (x i)
    obtain ⟨y, hy⟩ := b.pClosed.solve r
    refine ⟨fun i => b.inD n (y i), fun i => ⟨w i, ?_⟩⟩
    dsimp only
    rw [e, hy i, map_add, map_mul, map_natCast]
    abel

lemma zClosedD (hn : 0 < n) : Closed (b.inD n b.z) := by
  refine Closed.of_pow ((b.tClosed hn).dvd ?_) hn
  rw [← map_pow, ← b.ptD]
  exact dvd_mul_left ..

lemma bound_mono {m n : ℕ} {x : b.E} (h : b.Bound n x) (le : m ≤ n) :
    b.Bound m x := fun k => (h k).elim fun r hr =>
      ⟨r, (pow_dvd_pow _ (Nat.mul_le_mul_right _ le)).trans hr⟩

lemma base_of_all {x : b.E} (h : ∀ n, b.Bound n x) : ∃ r, x = b.base r := by
  choose r d using fun n => h n 0
  simp only [pow_zero, Nat.zero_add, mul_one, one_mul] at d
  obtain ⟨y, hy⟩ := b.zClosed.lim r (fun k => by
    rw [← b.dvd_base, map_sub, ← sub_sub_sub_cancel_left _ _ x]
    exact dvd_sub (d k) ((pow_dvd_pow _ (Nat.le_succ _)).trans (d _)))
  refine ⟨y, sub_eq_zero.mp (b.closed.sep _ fun k => ?_)⟩
  rw [← sub_add_sub_cancel _ (b.base (r k)), ← map_sub]
  exact dvd_add (d k) (b.dvd_base.mpr (dvd_sub_comm.mp (hy k)))

end Bench
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF

