module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass

/-!
# Auxiliary pin coordinates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

namespace Cast

open P2

variable (p : Nat.Primes)

/-- Next strictly larger prime. -/
def after : Nat.Primes :=
  ⟨Nat.find (Nat.exists_infinite_primes (p.val + 1)),
    (Nat.find_spec (Nat.exists_infinite_primes (p.val + 1))).2⟩

theorem lt_after : p.val < (after p).val :=
  (Nat.find_spec (Nat.exists_infinite_primes (p.val + 1))).1

private theorem away {q r : Nat.Primes} (h : q.val < r.val)
    {x : Label} (hx : x ∈ Label.baseSet (.finite q)) :
    Pole.atBase (.finite r) x = 0 := by
  rw [Pole.atBase_apply, _root_.ite_eq_right]
  cases x with
  | inr => simp
  | inl =>
    rw [Label.inl_mem_baseSet, (Label.inl_mem_baseSet ..).mp hx]
    exact fun eq => h.ne (congrArg (fun z : Nat.Primes => z.val) (Place.finite.inj eq))

/-- Two spare coordinates supported away from p. -/
def auxiliaries (a b : ℝ) : RefinedPole p where
  away := a • Pole.atBase (.finite (after p)) +
    b • Pole.atBase (.finite (after (after p)))
  here := 0
  away_vanishes x hx := by
    simp [away (lt_after p) hx, away ((lt_after p).trans (lt_after _)) hx]

theorem auxiliaries_here (a b : ℝ) : (auxiliaries p a b).here = 0 := rfl

theorem auxiliaries_zero : auxiliaries p 0 0 = 0 := RefinedPole.ext (by simp [auxiliaries]) rfl

theorem mass_auxiliaries (a b : ℝ) : mass (auxiliaries p a b) = a + b := by
  simp [auxiliaries, RefinedPole.mass_eq, Pole.width_add, Pole.width_smul]

theorem auxiliaries_mono {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    auxiliaries p a b ≤ auxiliaries p c d :=
  ⟨add_le_add (smul_le_smul_of_nonneg_right ha (Pole.atBase_nonneg _))
     (smul_le_smul_of_nonneg_right hb (Pole.atBase_nonneg _)), le_rfl⟩

theorem auxiliaries_apart {a b c d e f : ℝ} (ha : a = e ∨ c = e) (hb : b = f ∨ d = f) :
    apart ((auxiliaries p e f).away - (auxiliaries p a b).away)
      ((auxiliaries p e f).away - (auxiliaries p c d).away) := by
  rw [Pole.apart_def]
  intro x
  by_cases hx : x ∈ Label.baseSet (.finite (after p))
  · rcases ha with rfl | rfl <;> simp [auxiliaries, away (lt_after _) hx]
  have eq : Pole.atBase (.finite (after p)) x = 0 := by simp [Pole.atBase_apply, hx]
  rcases hb with rfl | rfl <;> simp [auxiliaries, eq]

end Cast

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
