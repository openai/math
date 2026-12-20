module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Word
public import OAI.RingTheory.LogValuation.Subalgebra
import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.FractionField
import OAI.RingTheory.LogValuation.Localization

/-!
# Orbit valuations

`IsOrbitMaximum s m c x b` says a value `b` is the **attained** max of all word terms on `x` at
costs `c`. We also work with upper bounds `OrbitBound`, `StrictOrbitBound` in the absence of
attainment.

`IsOrbit s m c μ` says a logarithmic valuation `μ` on `K` agrees with this maximum
on `A`. If `K` is the fraction field, this makes `μ` the least contracting upper bound
of `m` on `A`. The valuation `orbit s m c` does the job if the maxima exist: see
`isOrbit_orbit`. For existence, the key point is multiplicativity, via finite windows
hitting the terms of interest.
-/

open OAI.RingTheory

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

variable {k K ι Γ : Type*} [Field k] [Field K] [Algebra k K]
variable {A : Subalgebra k K}
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section

variable (s : ι → FormalMotion A) (m : LogValuation K Γ) (c : ι → Γ)

/-- Every word term is at most b. -/
def OrbitBound (x : K) (b : WithBot Γ) : Prop :=
  ∀ w : Word ι, w.weightedValue s m c x ≤ b

/-- Every word term is strictly less than b. -/
def StrictOrbitBound (x : K) (b : WithBot Γ) : Prop :=
  ∀ w : Word ι, w.weightedValue s m c x < b

/-- The maximum word term is b (attained). -/
structure IsOrbitMaximum (x : K) (b : WithBot Γ) : Prop where
  le : OrbitBound s m c x b
  exists_eq : ∃ w : Word ι, w.weightedValue s m c x = b

/-- μ agrees with the attained maximum on A. -/
def IsOrbit (μ : LogValuation K Γ) : Prop :=
  ∀ ⦃x⦄, x ∈ A → IsOrbitMaximum s m c x (μ x)

/-- Choice of orbit valuation if it exists; `m` otherwise. -/
noncomputable def orbit : LogValuation K Γ := by
  classical
  exact if h : ∃ μ, IsOrbit s m c μ then h.choose else m

end

variable {s : ι → FormalMotion A} {m g μ ν : LogValuation K Γ} {c : ι → Γ}
variable {x y : K} {a b : WithBot Γ}

/-! ## Pointwise bounds and attainment -/

theorem OrbitBound.mono (h : OrbitBound s m c x a) (hab : a ≤ b) : OrbitBound s m c x b :=
  fun w => (h w).trans hab

theorem OrbitBound.lt (h : OrbitBound s m c x a) (hab : a < b) : StrictOrbitBound s m c x b :=
  fun w => (h w).trans_lt hab

theorem StrictOrbitBound.le (h : StrictOrbitBound s m c x a) : OrbitBound s m c x a :=
  fun w => (h w).le

theorem IsOrbitMaximum.le_iff (h : IsOrbitMaximum s m c x a) :
    a ≤ b ↔ OrbitBound s m c x b := by
  obtain ⟨w, hw⟩ := h.exists_eq
  exact ⟨h.le.mono, fun hu => hw.ge.trans (hu w)⟩

theorem IsOrbitMaximum.lt_iff (h : IsOrbitMaximum s m c x a) :
    a < b ↔ StrictOrbitBound s m c x b := by
  obtain ⟨w, hw⟩ := h.exists_eq
  exact ⟨h.le.lt, fun hu => hw.ge.trans_lt (hu w)⟩

theorem IsOrbitMaximum.unique (h : IsOrbitMaximum s m c x a) (h' : IsOrbitMaximum s m c x b) :
    a = b :=
  (h.le_iff.mpr h'.le).antisymm (h'.le_iff.mpr h.le)

theorem OrbitBound.lt_or_eq (h : OrbitBound s m c x a) :
    StrictOrbitBound s m c x a ∨ IsOrbitMaximum s m c x a := by
  refine or_iff_not_imp_left.mpr fun hlt => ⟨h, ?_⟩
  obtain ⟨w, hw⟩ := not_forall.mp hlt
  exact ⟨w, (h w).antisymm (not_lt.mp hw)⟩

theorem IsOrbitMaximum.not_lt (h : IsOrbitMaximum s m c x a) : ¬ StrictOrbitBound s m c x a :=
  fun hl => lt_irrefl _ (h.lt_iff.mpr hl)

theorem OrbitBound.val_le (h : OrbitBound s m c x a) : m x ≤ a := by
  simpa only [Word.weightedValue_nil] using h Word.nil

theorem OrbitBound.eq_self (h : OrbitBound s m c x (m x)) :
    IsOrbitMaximum s m c x (m x) :=
  ⟨h, .intro Word.nil (Word.weightedValue_nil ..)⟩

theorem OrbitBound.zero : OrbitBound s m c 0 a :=
  fun w => by simp

theorem IsOrbitMaximum.zero : IsOrbitMaximum s m c 0 ⊥ := by
  simpa only [LogValuation.map_zero] using
    (OrbitBound.zero.eq_self : IsOrbitMaximum s m c 0 (m 0))

theorem OrbitBound.ne_bot (h : OrbitBound s m c x a) (hx : x ≠ 0) : a ≠ ⊥ :=
  ne_bot_of_le_ne_bot (m.ne_bot hx) h.val_le

theorem StrictOrbitBound.ne_bot (h : StrictOrbitBound s m c x a) : a ≠ ⊥ :=
  ((bot_le (a := Word.nil.weightedValue s m c x)).trans_lt (h Word.nil)).ne'

theorem IsOrbitMaximum.eq_bot_iff (h : IsOrbitMaximum s m c x a) : a = ⊥ ↔ x = 0 :=
  ⟨not_imp_not.mp h.le.ne_bot, by rintro rfl; exact h.unique .zero⟩

protected theorem IsOrbitMaximum.algebraMap (r : k) :
    IsOrbitMaximum s m c (algebraMap k K r) (m (algebraMap k K r)) := by
  apply OrbitBound.eq_self
  intro w
  by_cases hw : w = Word.nil
  · simp [hw]
  simp [Word.weightedValue, w.taylor_algebraMap s hw r]

theorem IsOrbitMaximum.one : IsOrbitMaximum s m c 1 0 := by
  simpa only [map_one, LogValuation.map_one] using IsOrbitMaximum.algebraMap (s := s) (m := m) (c := c) 1

theorem OrbitBound.add (hx : OrbitBound s m c x a) (hy : OrbitBound s m c y a) :
    OrbitBound s m c (x + y) a :=
  fun w => (w.weightedValue_add ..).trans (max_le (hx w) (hy w))

theorem OrbitBound.add_max (hx : OrbitBound s m c x a) (hy : OrbitBound s m c y b) :
    OrbitBound s m c (x + y) (max a b) :=
  (hx.mono (le_max_left a b)).add (hy.mono (le_max_right a b))

theorem OrbitBound.taylor (h : OrbitBound s m c x a) (v : Word ι) :
    OrbitBound s m c (v.taylor s x) (a + ↑(-v.cost c)) :=
  fun w => by
    calc
      _ = (w ++ v).weightedValue s m c x + ↑(-v.cost c) := by
        simp [Word.weightedValue_append, add_assoc, ← WithBot.coe_add]
      _ ≤ _ := add_le_add (h (w ++ v)) le_rfl

theorem StrictOrbitBound.taylor (h : StrictOrbitBound s m c x a) (v : Word ι) :
    StrictOrbitBound s m c (v.taylor s x) (a + ↑(-v.cost c)) :=
  fun w => by
    calc
      _ = (w ++ v).weightedValue s m c x + ↑(-v.cost c) := by
        simp [Word.weightedValue_append, add_assoc, ← WithBot.coe_add]
      _ < _ := WithBot.add_lt_add_right WithBot.coe_ne_bot (h (w ++ v))

/-! ## Multiplicativity

The key is a strict test at finite caps a and b. Assume x, y bounded above at
their caps. Then x*y passes (has all terms strictly low at a+b) iff x or y
passes. We check this in finite windows (prescribed list of letters; allow
all orders), inductively: when adding a letter, take least orders witnessing
failures, and test the product at their sum as in Gauss's lemma.

This gives both halves of multiplicativity at once. To bound product terms
we allow the first cap to be replaced by anything strictly larger, getting
a strict test that passes. For attainment at a+b we use failures at the caps
themselves.
-/

section

/-- StrictlyContracts test inside a window L. We write the window backwards, the first
letter of L being applied first. -/
private noncomputable def low (s : ι → FormalMotion A) (m : LogValuation K Γ) (c : ι → Γ) :
    List ι → Γ → AddSubgroup K
  | [], r => {
    carrier := {x | m x < ↑r}
    add_mem' := fun {x y} hx hy => (m.map_add x y).trans_lt (max_lt hx hy)
    neg_mem' := fun {x} hx => show m (-x) < ↑r by rw [m.map_neg]; exact hx
    zero_mem' := show m 0 < ↑r by simp
  }
  | i :: L, r => ⨅ j : ℕ, (low s m c L (r - j • c i)).comap ((s i).taylor j)

variable {r t : Γ} {L : List ι} {i : ι}

private theorem low_cons :
    x ∈ low s m c (i :: L) r ↔ ∀ j, (s i).taylor j x ∈ low s m c L (r - j • c i) := by
  rw [low]
  exact AddSubgroup.mem_iInf

private theorem low_tail : low s m c (i :: L) ≤ low s m c L := by
  intro r x h
  simpa using low_cons.mp h 0

private theorem low_base (h : x ∈ low s m c L r) : m x < ↑r := by
  induction L with
  | nil => rw [low] at h; exact h
  | cons i L ih => exact ih (low_tail r h)

private theorem StrictOrbitBound.mem_low (h : StrictOrbitBound s m c x ↑r) : x ∈ low s m c L r := by
  induction L generalizing x r with
  | nil =>
    rw [low]
    show m x < ↑r
    simpa using h Word.nil
  | cons i L ih =>
    refine low_cons.mpr fun j => ih ?_
    simpa [sub_eq_add_neg] using h.taylor (Word.single i j)

-- Conversely a failure can be seen in some window. Moreover the test
-- there can be made stronger than any prescribed one.
private theorem not_low (h : ¬ StrictOrbitBound s m c x ↑r) (L : List ι) :
    ∃ M, low s m c M ≤ low s m c L ∧ x ∉ low s m c M r := by
  obtain ⟨w, hw⟩ := not_forall.mp h
  clear h
  induction w using Word.recPost generalizing x r with
  | nil =>
    rw [Word.weightedValue_nil] at hw
    exact ⟨L, le_rfl, fun hl => hw (low_base hl)⟩
  | post w i j _ ih =>
    have hf : ¬ w.weightedValue s m c ((s i).taylor j x) < ↑(r - j • c i) := by
      rwa [← WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (a := j • c i)),
        ← WithBot.coe_add, sub_add_cancel, ← Word.weightedValue_post]
    obtain ⟨M, hm, hx⟩ := ih hf
    exact ⟨i :: M, low_tail.trans hm, fun hl => hx (low_cons.mp hl j)⟩

private theorem low_mul_iff (hx : OrbitBound s m c x ↑r) (hy : OrbitBound s m c y ↑t) :
    x * y ∈ low s m c L (r + t) ↔ x ∈ low s m c L r ∨ y ∈ low s m c L t := by
  induction L generalizing x y r t with
  | nil =>
    simp only [low]
    change m (x * y) < ↑(r + t) ↔ m x < ↑r ∨ m y < ↑t
    rw [m.map_mul, WithBot.coe_add]
    constructor
    · contrapose!
      exact fun h => add_le_add h.1 h.2
    · rintro (h | h)
      · exact (add_le_add le_rfl hy.val_le).trans_lt
          (WithBot.add_lt_add_right WithBot.coe_ne_bot h)
      · exact (add_le_add hx.val_le le_rfl).trans_lt
          (WithBot.add_lt_add_left WithBot.coe_ne_bot h)
  | cons i L ih =>
    let P j := (s i).taylor j x ∈ low s m c L (r - j • c i)
    let Q k := (s i).taylor k y ∈ low s m c L (t - k • c i)
    let f (p : ℕ × ℕ) := (s i).taylor p.1 x * (s i).taylor p.2 y
    let S (n : ℕ) := low s m c L (r + t - n • c i)
    have pair {j k n : ℕ} (h : j + k = n) : f (j, k) ∈ S n ↔ P j ∨ Q k := by
      unfold S
      rw [← h, add_smul, add_sub_add_comm]
      apply ih
      · simpa [sub_eq_add_neg] using hx.taylor (Word.single i j)
      · simpa [sub_eq_add_neg] using hy.taylor (Word.single i k)
    simp only [low_cons, FormalMotion.taylor_mul]
    change (∀ n, ∑ p ∈ Finset.antidiagonal n, f p ∈ S n) ↔ (∀ j, P j) ∨ (∀ k, Q k)
    constructor
    · intro h
      -- If both tests fail, look at least witnesses.
      by_contra! hfail
      obtain ⟨j, hj, hjmin⟩ := wellFounded_lt.has_min {j | ¬ P j} hfail.1
      obtain ⟨k, hk, hkmin⟩ := wellFounded_lt.has_min {k | ¬ Q k} hfail.2
      -- Only (j, k) can give a non-low summand.
      classical
      specialize h (j + k)
      rw [← Finset.add_sum_erase _ _ (show (j, k) ∈ Finset.antidiagonal (j + k) by simp)]
        at h
      apply (show f (j, k) ∉ S (j + k) from
        (pair rfl).not.mpr (not_or.mpr ⟨hj, hk⟩))
      refine ((S _).add_mem_cancel_right ?_).mp h
      apply sum_mem
      rintro ⟨a, b⟩ hab
      simp only [Finset.mem_erase, Finset.mem_antidiagonal, Ne, Prod.mk.injEq] at hab
      apply (pair hab.2).mpr
      rcases show a < j ∨ b < k by omega with ha | hb
      · exact .inl (by_contradiction fun hn => hjmin a hn ha)
      · exact .inr (by_contradiction fun hn => hkmin b hn hb)
    · intro h n
      apply sum_mem
      rintro ⟨a, b⟩ hab
      exact (pair (Finset.mem_antidiagonal.mp hab)).mpr (h.imp (· a) (· b))

end

theorem StrictOrbitBound.mul_iff (hx : OrbitBound s m c x a) (hy : OrbitBound s m c y b)
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    StrictOrbitBound s m c (x * y) (a + b) ↔ StrictOrbitBound s m c x a ∨ StrictOrbitBound s m c y b := by
  obtain ⟨r, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
  obtain ⟨t, rfl⟩ := WithBot.ne_bot_iff_exists.mp hb
  rw [← WithBot.coe_add]
  constructor
  · intro h
    by_contra! hf
    obtain ⟨L, -, hl⟩ := not_low hf.1 []
    obtain ⟨M, hml, hm⟩ := not_low hf.2 L
    exact ((low_mul_iff hx hy).mp h.mem_low).elim (fun hx' => hl (hml r hx')) hm
  · intro h
    by_contra hf
    obtain ⟨L, -, hl⟩ := not_low hf []
    exact hl ((low_mul_iff hx hy).mpr (h.imp (·.mem_low) (·.mem_low)))

theorem StrictOrbitBound.mul_le (hx : StrictOrbitBound s m c x a) (hy : OrbitBound s m c y b)
    (hb : b ≠ ⊥) :
    StrictOrbitBound s m c (x * y) (a + b) :=
  (mul_iff hx.le hy hx.ne_bot hb).mpr (.inl hx)

theorem OrbitBound.mul (hx : OrbitBound s m c x a) (hy : OrbitBound s m c y b) :
    OrbitBound s m c (x * y) (a + b) := by
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact .zero
  obtain ⟨t, rfl⟩ := WithBot.ne_bot_iff_exists.mp (hy.ne_bot hy0)
  intro w
  by_contra! hw
  let a' := w.weightedValue s m c (x * y) + ↑(-t)
  have he : a' + ↑t = w.weightedValue s m c (x * y) := by
    simp [a', add_assoc, ← WithBot.coe_add]
  have ha : a < a' :=
    (WithBot.add_lt_add_iff_right WithBot.coe_ne_bot).mp (hw.trans_eq he.symm)
  exact ((hx.lt ha).mul_le hy WithBot.coe_ne_bot w).ne' he

theorem IsOrbitMaximum.mul (hx : IsOrbitMaximum s m c x a) (hy : IsOrbitMaximum s m c y b) :
    IsOrbitMaximum s m c (x * y) (a + b) :=
  (hx.le.mul hy.le).lt_or_eq.resolve_left fun hl =>
    ((StrictOrbitBound.mul_iff hx.le hy.le
      (WithBot.add_ne_bot.mp hl.ne_bot).1 (WithBot.add_ne_bot.mp hl.ne_bot).2).mp hl).elim
      hx.not_lt hy.not_lt

/-! ## Orbit as a valuation -/

theorem isOrbit_orbit_of_exists (h : ∃ μ, IsOrbit s m c μ) :
    IsOrbit s m c (orbit s m c) := by
  unfold orbit
  rw [dite_eq_left h]
  exact h.choose_spec

theorem isOrbit_orbit [IsFractionRing A K]
    (h : ∀ x ∈ A, ∃ b, IsOrbitMaximum s m c x b) :
    IsOrbit s m c (orbit s m c) := by
  choose v hv using show ∀ x : A, ∃ b, IsOrbitMaximum s m c x b from fun x => h x x.property
  let w : LogValuation A Γ :=
    { toFun := v
      map_zero' := (hv 0).unique .zero
      map_one' := (hv 1).unique .one
      map_mul' := fun x y => (hv _).unique ((hv x).mul (hv y))
      map_add' := fun x y => (hv _).le_iff.mpr ((hv x).le.add_max (hv y).le) }
  have : w.Faithful := ⟨fun {x} => (hv x).eq_bot_iff.trans (by simp)⟩
  apply isOrbit_orbit_of_exists
  refine ⟨w.extendFraction K, fun x hx => ?_⟩
  have he : w.extendFraction K x = v ⟨x, hx⟩ :=
    w.extendFraction_algebraMap K ⟨x, hx⟩
  rw [he]
  exact hv ⟨x, hx⟩

namespace IsOrbit

theorem unique [IsFractionRing A K] (h : IsOrbit s m c μ) (h' : IsOrbit s m c ν) : μ = ν :=
  LogValuation.ext_of_frac A fun _ hx => (h hx).unique (h' hx)

theorem orbit_eq [IsFractionRing A K] (h : IsOrbit s m c μ) :
    orbit s m c = μ :=
  (isOrbit_orbit_of_exists ⟨μ, h⟩).unique h

theorem leOn (h : IsOrbit s m c μ) : m.LeOn A μ :=
  fun _ hx => (h hx).le.val_le

theorem trivial (h : IsOrbit s m c μ) (hm : m.Trivial k) : μ.Trivial k :=
  h.leOn.trivial hm

theorem contracts_on (h : IsOrbit s m c μ) (w : Word ι) (hx : x ∈ A) :
    w.weightedValue s μ c x ≤ μ x := by
  obtain ⟨u, hu⟩ := (h (w.taylor_mem s hx)).exists_eq
  have hle := (h hx).le (u ++ w)
  rw [Word.weightedValue_append, hu] at hle
  exact hle

theorem contracts [IsFractionRing A K] (h : IsOrbit s m c μ) (i : ι) :
    (s i).Contracts μ (c i) := by
  apply FormalMotion.contracts_of_frac
  intro j x hx
  simpa only [Word.weightedValue_single] using h.contracts_on (Word.single i j) hx

end IsOrbit

theorem isOrbitMaximum_self (hg : ∀ i, (s i).Contracts g (c i)) (x : K) :
    IsOrbitMaximum s g c x (g x) :=
  OrbitBound.eq_self (fun w => w.weightedValue_le_of_contracts hg x)

theorem isOrbit_self (hg : ∀ i, (s i).Contracts g (c i)) : IsOrbit s g c g :=
  fun x _ => isOrbitMaximum_self hg x

theorem Word.weightedValue_mono_valuation (w : Word ι) (s : ι → FormalMotion A) (c : ι → Γ)
    (hle : m.LeOn A g) (hx : x ∈ A) :
    w.weightedValue s m c x ≤ w.weightedValue s g c x :=
  add_le_add (hle (w.taylor_mem s hx)) le_rfl

theorem OrbitBound.of_leOn (h : OrbitBound s g c x a) (hle : m.LeOn A g) (hx : x ∈ A) :
    OrbitBound s m c x a :=
  fun w => (w.weightedValue_mono_valuation s c hle hx).trans (h w)

theorem orbitBound_of_contracts (hle : m.LeOn A g) (hg : ∀ i, (s i).Contracts g (c i))
    (hx : x ∈ A) : OrbitBound s m c x (g x) :=
  (isOrbitMaximum_self hg x).le.of_leOn hle hx

theorem IsOrbit.least (h : IsOrbit s m c μ) (hle : m.LeOn A g)
    (hg : ∀ i, (s i).Contracts g (c i)) : μ.LeOn A g :=
  fun _ hx => (h hx).le_iff.mpr (orbitBound_of_contracts hle hg hx)

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
