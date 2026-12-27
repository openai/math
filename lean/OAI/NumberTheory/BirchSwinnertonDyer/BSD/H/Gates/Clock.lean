module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Bin

@[expose] public section
noncomputable section

/-!
# Polynomial time-accounting

`Clock` is a generic resource sequence M : ℕ → ℝ with fast growth.
At stage i, #objects ≤ M i, each wire bounded by its nominal width
times M i. A run from i to j allows budget 1/M i − 1/M j.
Basic operations are one tick. A family of ≤M i parallel procedures
each run from i+1 to j can jointly be run from i to j.

So bounded ticks give polynomial overhead (sizes, not computational effort).

This accounting is internal to the gate engine, not part of H.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates


structure Clock (W : Type) [CommRing W] [Shop W] where
  read : ℕ → ℝ
  big (i) : base W ≤ read i
  tick (i) : read i ^ 100 = read (i+1)

namespace Clock
variable {W : Type} [CommRing W] [Shop W] (M : Clock W)

instance : CoeFun (Clock W) (fun _ => ℕ → ℝ) := ⟨Clock.read⟩

def start (N : ℝ) (h : base W ≤ N) : Clock W where
  read i := N^(100^i : ℕ)
  big i := by
    have hN : 1 ≤ N := (by norm_num : (1:ℝ) ≤ 1000).trans (Shop.base_ge.trans h)
    exact h.trans (le_self_pow₀ hN (by positivity))
  tick i := by rw [pow_succ 100 i, pow_mul]

lemma start_zero (N : ℝ) (h : base W ≤ N) : start N h 0 = N := by simp [start]

variable {i j k : ℕ}

lemma huge (i) : 1000 ≤ M i := Shop.base_ge.trans (M.big i)
lemma two (i) : 2 ≤ M i := le_trans (by norm_num) (M.huge i)
lemma one (i) : 1 ≤ M i := one_le_two.trans (M.two i)
lemma pos (i) : 0 < M i := zero_lt_one.trans_le (M.one i)
lemma nn (i) : 0 ≤ M i := (M.pos i).le

lemma mono : Monotone M :=
  monotone_nat_of_le_succ fun i => by rw [← M.tick]; exact le_self_pow₀ (M.one i) (by decide)

lemma step (h : i < j) (d : k ≤ 100) : M i ^ k ≤ M j :=
  (pow_le_pow_right₀ (M.one i) d).trans ((M.tick i).le.trans (M.mono h))

lemma step_mul (h : i < j) : M i * M i ≤ M j := by
  rw [← sq]; exact M.step h (by decide)

lemma step_two (h : i < j) : 2 * M i ≤ M j :=
  (mul_le_mul_of_nonneg_right (M.two i) (M.nn i)).trans (M.step_mul h)

lemma step_add (h : i < j) : M i + M i ≤ M j := by rw [← two_mul]; exact M.step_two h

def fee (i j : ℕ) := 1/M i - 1/M j

lemma fee_nn (h : i ≤ j) : 0 ≤ M.fee i j :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (M.pos i) (M.mono h))

lemma fee_le (i j) : M.fee i j ≤ 1/M i := sub_le_self _ (one_div_nonneg.mpr (M.nn j))

lemma fee_ge (h : i < j) : 1/(M i)^2 ≤ M.fee i j := by
  have sq : 0 < (M i)^2 := pow_pos (M.pos i) _
  have a := one_div_le_one_div_of_le sq (M.step h (by decide))
  have b : 2/(M i)^2 ≤ 1/M i := by
    rw [div_le_div_iff₀ sq (M.pos i), one_mul, pow_two]
    exact mul_le_mul_of_nonneg_right (M.two i) (M.nn i)
  rw [show (2:ℝ) = 1+1 by norm_num, add_div] at b
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl a).trans b)

lemma fee_parallel {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ M i) (h : i < j) (k) (hik : i < k) :
    r * (M.fee j k) ≤ M.fee i k :=
  calc
    _ ≤ r * (1/M j) := mul_le_mul_of_nonneg_left (M.fee_le _ _) hr
    _ ≤ M i * (1 / M i ^ 3) := mul_le_mul hr'
          (one_div_le_one_div_of_le (pow_pos (M.pos _) _) (M.step h (by decide)))
          (one_div_nonneg.mpr (M.nn _)) (M.nn _)
    _ = 1/(M i)^2 := by have := M.pos i; field_simp
    _ ≤ _ := M.fee_ge hik

def Run (i j : ℕ) : (Set (Test W) → Prop) → Prop := tickets.Buys (M.fee i j)

namespace Run
variable {M} {p q : Set (Test W) → Prop}

lemma buys (h : M.Run i j p) : tickets.Buys (1/M i) p :=
  Ticket.Buys.le h (M.fee_le _ _)

protected lemma pure (h : i ≤ j) (hp : p Set.univ) : M.Run i j p :=
  Ticket.Buys.pure (M.fee_nn h) hp

protected lemma map (h : M.Run i j p) (f : ∀ u, p u → q u) : M.Run i j q :=
  Ticket.Buys.map h f

lemma before (h : M.Run j k p) (hij : i ≤ j) : M.Run i k p :=
  Ticket.Buys.le h (sub_le_sub (one_div_le_one_div_of_le (M.pos i) (M.mono hij)) le_rfl)

lemma after (h : M.Run i j p) (hjk : j ≤ k) : M.Run i k p :=
  Ticket.Buys.le h (sub_le_sub le_rfl (one_div_le_one_div_of_le (M.pos j) (M.mono hjk)))

protected lemma bind (h : M.Run i j p)
    (f : ∀ u, p u → M.Run j k (fun v => q (u ∩ v))) :
    M.Run i k q := by
  refine Ticket.Buys.bind h ?_
  rw [show M.fee i k - M.fee i j = M.fee j k by simp [fee]]
  exact f

variable {ι : Type*} {Q : ι → Set (Test W) → Prop}

lemma many [Fintype ι] (h : ∀ t, M.Run j k (Q t))
    (hij : i < j) (hik : i < k) (hc : Fintype.card ι ≤ M i) :
    M.Run i k (fun u => ∀ t, ∃ v, u ⊆ v ∧ Q t v) :=
  (Ticket.Buys.several h).le (M.fee_parallel (Nat.cast_nonneg _) hc hij k hik)

lemma finset (s : Finset ι) (h : ∀ t ∈ s, M.Run j k (Q t))
    (hij : i < j) (hik : i < k) (hc : s.card ≤ M i) :
    M.Run i k (fun u => ∀ t ∈ s, ∃ v, u ⊆ v ∧ Q t v) :=
  (Ticket.Buys.finset s h).le (by simpa using M.fee_parallel (Nat.cast_nonneg _) hc hij k hik)
end Run

structure Nom (i : ℕ) (B : ℝ) : Prop where
  ge : 1 ≤ B
  log : Real.log B ≤ M i

structure Fits (i : ℕ) (x : W) (B : ℝ) : Prop where
  nom : M.Nom i B
  small : Small x (B*M i)

variable {M} {x y : W} {B C : ℝ}

namespace Nom

lemma mono (h : M.Nom i B) (e : i ≤ j) : M.Nom j B :=
  ⟨h.ge,h.log.trans (M.mono e)⟩

lemma pos (h : M.Nom i B) : 0 < B := zero_lt_one.trans_le h.ge
lemma nn (h : M.Nom i B) : 0 ≤ B := h.pos.le

protected lemma mul (h : M.Nom i B) (g : M.Nom i C) (e : i < j) : M.Nom j (B*C) := by
  refine ⟨one_le_mul_of_one_le_of_one_le h.ge g.ge, ?_⟩
  rw [Real.log_mul h.pos.ne' g.pos.ne']
  exact (add_le_add h.log g.log).trans (M.step_add e)

lemma fits (h : M.Nom i B) (hx : Small x B) : M.Fits i x B :=
  ⟨h,hx.mono (le_mul_of_one_le_right h.nn (M.one _))⟩

protected lemma zero (h : M.Nom i B) : M.Fits i 0 B :=
  h.fits (Shop.zero.mono h.nn)

end Nom

lemma nom_self (M : Clock W) (i) : M.Nom i (M i) :=
  ⟨M.one _, Real.log_le_self (M.nn _)⟩

namespace Fits

lemma mono (h : M.Fits i x B) (e : i ≤ j) : M.Fits j x B :=
  ⟨h.nom.mono e,h.small.mono (mul_le_mul_of_nonneg_left (M.mono e) h.nom.nn)⟩

protected lemma le (h : M.Fits i x B) (g : M.Nom i C) (e : B ≤ C) :
    M.Fits i x C :=
  ⟨g,h.small.mono (mul_le_mul_of_nonneg_right e (M.nn _))⟩

protected lemma neg (h : M.Fits i x B) : M.Fits i (-x) B :=
  ⟨h.nom, h.small.neg⟩

protected lemma add (h : M.Fits i x B) (g : M.Fits i y B) (e : i < j) :
    M.Fits j (x+y) B :=
  ⟨h.nom.mono e.le, (h.small.add g.small).mono (by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (M.step_add e) h.nom.nn)⟩

protected lemma sub (h : M.Fits i x B) (g : M.Fits i y B) (e : i < j) :
    M.Fits j (x-y) B := by
  rw [sub_eq_add_neg]
  exact h.add g.neg e

protected lemma mul (h : M.Fits i x B) (g : M.Fits i y C) (e : i < j) :
    M.Fits j (x*y) (B*C) :=
  ⟨h.nom.mul g.nom e, (h.small.mul g.small).mono (by
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (M.step_mul e) (mul_nonneg h.nom.nn g.nom.nn))⟩

variable {ι : Type*} {f : ι → W} {s : Finset ι}

protected lemma sum (h : ∀ t ∈ s, M.Fits i (f t) B) (e : i < j)
    (hc : s.card ≤ M i) (hB : M.Nom j B) :
    M.Fits j (∑ t ∈ s, f t) B := by
  refine ⟨hB, (Shop.Small.sum (fun t ht => (h t ht).small)).mono ?_⟩
  rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hc (M.nn _)).trans (M.step_mul e)) hB.nn

lemma sum' (h : ∀ t ∈ s, M.Fits i (f t) B) (e : i < j)
    (hc : s.card ≤ M i) (hs : s.Nonempty) :
    M.Fits j (∑ t ∈ s, f t) B := by
  obtain ⟨t,ht⟩ := hs
  exact .sum h e hc ((h t ht).nom.mono e.le)

lemma total [Fintype ι] [Nonempty ι] (h : ∀ t, M.Fits i (f t) B) (e : i < j)
    (hc : Fintype.card ι ≤ M i) :
    M.Fits j (∑ t, f t) B :=
  sum' (fun t _ => h t) e hc Finset.univ_nonempty

/-! Primitive runs -/

private lemma log (h : M.Fits i x B) : Real.log (B*M i) ≤ M i ^ 4 := by
  rw [Real.log_mul h.nom.pos.ne' (M.pos _).ne']
  calc
    _ ≤ M i + M i := add_le_add h.nom.log (M.nom_self _).log
    _ ≤ M i ^ 2 := by rw [sq,← two_mul]; gcongr; exact M.nn _; exact M.two _
    _ ≤ _ := pow_le_pow_right₀ (M.one _) (by decide)

private lemma scale (h : M.Fits i x B) (e : i < j) :
    1 ≤ B*M i ∧ base W ≤ M i ^ 4 ∧ 1 / M i ^ 4 ≤ M.fee i j ∧
    (M i ^ 4)^8 ≤ M j ∧
    B*M i*(M i ^ 4)^8 ≤ B*M j ∧
    2 * (B*M i*(M i ^ 4)^8) ≤ B*M j := by
  have hmid : B*M i*(M i ^ 4)^8 ≤ B*M j := by
    rw [mul_assoc, ← pow_mul, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (M.step e (by decide)) h.nom.nn
  refine ⟨one_le_mul_of_one_le_of_one_le h.nom.ge (M.one _),
    (M.big i).trans (le_self_pow₀ (M.one _) (by decide)),
    (one_div_le_one_div_of_le (pow_pos (M.pos _) _)
      (pow_le_pow_right₀ (M.one _) (show 2 ≤ 4 by decide))).trans (M.fee_ge e),
    by rw [← pow_mul]; exact M.step e (by decide), hmid, ?_⟩
  rw [mul_assoc B, mul_left_comm, ← pow_mul, ← pow_succ']
  apply mul_le_mul_of_nonneg_left _ h.nom.nn
  refine (mul_le_mul_of_nonneg_right (M.two i) (pow_nonneg (M.nn _) _)).trans ?_
  rw [← pow_succ']
  exact M.step e (by decide)

lemma split (h : M.Fits i x B) (l a) (e : i < j) :
    M.Run i j (fun u => ∃ y z : W, x = y+z ∧ M.Fits j y B ∧ M.Fits j z B ∧
      ∀ t ∈ u, CutPair l a (M j) (t x) (t y) (t z)) := by
  obtain ⟨hB,hN,p,r,w,-⟩ := h.scale e
  refine ((Shop.split l a h.small hB hN h.log).le p).map ?_
  rintro u ⟨y,z,q,my,mz,c⟩
  exact ⟨_,_,q,⟨h.nom.mono e.le,my.mono w⟩,⟨h.nom.mono e.le,mz.mono w⟩,
    fun t ht => (c t ht).mono r⟩

lemma high (h : M.Fits i x B) (l a) (e : i < j) :
    M.Run i j (fun u => ∃ y : W, M.Fits j y B ∧
      ∀ t ∈ u, CutPair l a (M j) (t x) (t y) (t x - t y)) :=
  (h.split l a e).map (by
    rintro u ⟨y,z,-,hy,-,c⟩
    refine ⟨y,hy,fun t ht => ?_⟩
    have cp := c t ht
    rw [show t x - t y = t z by rw [cp.eq_add]; abel]
    exact cp)

lemma short (h : M.Fits i x B) (e : i < j) :
    M.Run i j (fun u => ∀ t ∈ u, Short (t x) (M j)) :=
  (h.high ⟨0,default⟩ 0 e).map (by rintro _ ⟨_,_,c⟩ t ht; exact (c t ht).short)

lemma slice (h : M.Fits i x B) (l g) {n : ℕ} (hn : 0 < n)
    (hc : n ≤ M i) (e : i < j) :
    M.Run i j (fun u => ∃ F : ℤ → W, (∀ k, M.Fits j (F k) B) ∧
      ∀ t ∈ u, Sliced l g n (M j) (t x) (fun k => t (F k))) := by
  obtain ⟨hB,hN,-,r,-,w⟩ := h.scale e
  have p : 2*n*(1/M i ^ 4) ≤ M.fee i j :=
    calc
      _ ≤ (M i * M i)*(1/M i ^ 4) := mul_le_mul_of_nonneg_right
        (mul_le_mul (M.two i) hc (Nat.cast_nonneg _) (M.nn _))
        (one_div_nonneg.mpr (pow_nonneg (M.nn _) _))
      _ = 1 / M i ^ 2 := by have := M.pos i; field_simp
      _ ≤ _ := M.fee_ge e
  refine ((buySlice l g n hn h.small hB hN h.log).le p).map ?_
  rintro _ ⟨F,d,c⟩
  refine ⟨F, fun k => ⟨h.nom.mono e.le,(d k).mono w⟩,fun t ht => ?_⟩
  obtain ⟨y,c,hf⟩ := c t ht
  exact ⟨y,⟨c.van_left,c.van_right,fun k a b => (c.cut k a b).mono r⟩,hf⟩

end Fits
end Clock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
