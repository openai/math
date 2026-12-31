module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Lag filters for separated specialization

In the setting of Paper 5 Construction price:measurement, a lag filter is
an ultrafilter on powers for the high *packets* (not high legs!), such that

* each high power tends to +∞ (separation from the low components);
* distinct high powers separate from each other, **in absolute value**.

Regular specializations will carry additional conditions (balanced species
etc), but for independence via the direct length reading at a single donor
the two conditions alone are the appropriate ones.
-/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

variable {α I J : Type*}

/-- Powers separate from the low axis and from each other. -/
structure Lags.Escapes (U : UFrame I) (k : I → α → ℤ) : Prop where
  high (x : α) : Tendsto (fun i => k i x) U.f atTop
  sep ⦃x y : α⦄ : x ≠ y → Tendsto (fun i => |k i x - k i y|) U.f atTop

/-- Distribution of separated powers. -/
@[ext]
structure Lags (α : Type*) where
  u : UFrame (α → ℤ)
  escapes : Lags.Escapes u id

namespace Lags

variable {U : UFrame I} {k : I → α → ℤ}

/-- A lag filter constructed by specifying separated powers on an index type. -/
def ofMap (U : UFrame I) (k : I → α → ℤ) (h : Escapes U k) : Lags α where
  u := ⟨U.ultra.map k⟩
  escapes := {
    high := fun x => tendsto_map'_iff.mpr (h.high x)
    sep := fun _ _ hxy => tendsto_map'_iff.mpr (h.sep hxy)
  }

/-- The powers are nonnegative on a tail; useful when using definitions
that assume powers are natural numbers. -/
theorem Escapes.eventually_nonneg [Finite α] (h : Escapes U k) :
    ∀ᶠ i in U.f, ∀ x, 0 ≤ k i x :=
  eventually_all.mpr fun x => tendsto_atTop.mp (h.high x) _

/-- Countable incompleteness, for diagonal choices. -/
instance [Nonempty α] (ℓ : Lags α) : ℓ.u.CI where
  exists_tendsto := by
    obtain ⟨x⟩ := ‹Nonempty α›
    refine ⟨fun j => (j x).toNat, tendsto_atTop.mpr ?_⟩
    intro n
    filter_upwards [tendsto_atTop.mp (ℓ.escapes.high x) (n : ℤ)] with j (hj : (n : ℤ) ≤ j x)
    omega

/-- Identify a pushed lag filter by the reindexing property. -/
theorem ofMap_eq (h : Escapes U k) (ℓ : Lags α) (hk : Tendsto k U.f ℓ.u.f) :
    ofMap U k h = ℓ := by
  apply Lags.ext
  have hf : (ofMap U k h).u.f = ℓ.u.f := ℓ.u.ultra.unique hk
  have := Ultrafilter.coe_inj.mp hf
  exact congrArg UFrame.mk this

/-- Passing to a finer index set still gives escaping lags. -/
lemma Escapes.reindex {V : UFrame J} (h : Escapes U k) (r : V.Reindex U) :
    Escapes V (fun j => k (r j)) where
  high x := (h.high x).comp r.tendsto
  sep _ _ hxy := (h.sep hxy).comp r.tendsto

/-- Strict separation in a given order implies separation. -/
lemma escapes_of_lt [LinearOrder α] (high : ∀ x, Tendsto (fun i => k i x) U.f atTop)
    (ord : ∀ x y, x < y → Tendsto (fun i => k i y - k i x) U.f atTop) :
    Escapes U k := by
  refine ⟨high, ?_⟩
  intro x y hxy
  rcases hxy.lt_or_gt with h | h
  · exact tendsto_atTop_mono
      (fun i => (le_abs_self _).trans (abs_sub_comm _ _).le) (ord _ _ h)
  · exact tendsto_atTop_mono (fun _ => le_abs_self _) (ord _ _ h)

/-- Standard ray of lag choices separates. -/
lemma ray (f : α → ℕ) (hf : Function.Injective f) :
    Escapes UFrame.omega (fun n x => (↑((f x + 1) * n) : ℤ)) := by
  have top (b : ℤ) : ∀ᶠ n in UFrame.omega.f, b.toNat ≤ n :=
    UFrame.omega_le_atTop (eventually_ge_atTop _)
  constructor
  · intro x
    apply tendsto_atTop.mpr; intro b
    filter_upwards [top b] with n hn
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro x y hxy
    apply tendsto_atTop.mpr; intro b
    filter_upwards [top b] with n hn
    have aux {i j : α} (h : f i < f j) :
        b ≤ (↑((f j + 1) * n) : ℤ) - (↑((f i + 1) * n) : ℤ) := by
      have key := Nat.mul_le_mul_right n (Nat.succ_le_succ h)
      rw [Nat.succ_mul] at key
      change (f i + 1) * n + n ≤ (f j + 1) * n at key
      omega
    rcases (hf.ne hxy).lt_or_gt with h | h
    · exact ((aux h).trans (le_abs_self _)).trans (abs_sub_comm _ _).le
    · exact (aux h).trans (le_abs_self _)

instance [Finite α] : Nonempty (Lags α) := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  exact ⟨ofMap _ _ (ray _ (Fin.val_injective.comp e.injective))⟩

end Lags

end OAI.NumberTheory.Langlands.ArithmeticShtukas
