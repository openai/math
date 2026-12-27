module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

/-!
# Additive group for arithmetic degrees

We have a family of real shifts indexed by places,
well defined modulo families that are summable with sum zero.
This simple quotient allows us to:

* Work *before* finiteness results that will yield summability.
* Make cancellations at class level.
* Talk about positivity in the tail via a suitable representative.

Once an ordinary real number, we're still in this framework via
the canonical injection `inc`. We use a convenient totalization
of its inverse on the image, chosen linear. This lets us consider
real-valued functions like the discrepancy before discussing
specific arguments for summability.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda

open Filter

/-- Families summable to zero. -/
def kills : Submodule ℝ (Place ℚ → ℝ) where
  carrier := {f | HasSum f 0}
  zero_mem' := hasSum_zero
  add_mem' {f g} (hf : HasSum f 0) hg := by simpa using! hf.add hg
  smul_mem' t f (hf : HasSum f 0) := by simpa using! hf.const_smul t

/-- Local charge families modulo global sum-zero families. -/
abbrev Class := (Place ℚ → ℝ) ⧸ kills

/-- Take class of a family. -/
def cl : (Place ℚ → ℝ) →ₗ[ℝ] Class := kills.mkQ

/-- Assemble finite and infinite components. -/
def both (ρ : Nat.Primes → ℝ) (t : ℝ) : Place ℚ → ℝ
  | .finite p => ρ p
  | .infinite _ => t

variable {f g : Place ℚ → ℝ} {ρ : Nat.Primes → ℝ} {x t : ℝ}

lemma cl_zero_iff : cl f = 0 ↔ HasSum f 0 :=
  Submodule.Quotient.mk_eq_zero kills

lemma cl_eq_iff : cl f = cl g ↔ HasSum (f - g) 0 := by
  rw [← sub_eq_zero, ← map_sub, cl_zero_iff]

/-- Inclusion of ℝ by supporting at infinity. -/
def inc : ℝ →ₗ[ℝ] Class where
  toFun y := cl (both 0 y)
  map_add' x y := by
    rw [← map_add]
    congr 1
    funext v
    cases v <;> simp [both]
  map_smul' r x := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    funext v
    cases v <;> simp [both]

lemma hasSum_both (h : HasSum ρ x) (t : ℝ) : HasSum (both ρ t) (x + t) := by
  let b : FPlace ℚ ⊕ IPlace ℚ ≃ Place ℚ :=
    ⟨Sum.elim Place.finite Place.infinite, Place.toSum,
      by rintro (_|_) <;> rfl, by rintro (_|_) <;> rfl⟩
  exact b.hasSum_iff.mp (HasSum.sum h (hasSum_unique _))

lemma hasSum_both_iff : HasSum (both ρ t) x ↔ HasSum ρ (x - t) := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ : Summable ρ :=
      h.summable.comp_injective (i := Place.finite) fun _ _ => Place.finite.inj
    rwa [← (hasSum_both hy t).unique h, add_sub_cancel_right]
  · intro h
    simpa using hasSum_both h t

private lemma infiniteOnly (x : ℝ) : HasSum (both 0 x) x := by
  rw [hasSum_both_iff, sub_self]
  exact hasSum_zero

lemma cl_inc_iff : cl f = inc x ↔ HasSum f x := by
  change cl f = cl _ ↔ _
  rw [cl_eq_iff]
  constructor
  · intro h
    have e := h.add (infiniteOnly x)
    rw [zero_add] at e
    exact e.congr_fun fun v => by simp
  · intro h
    simpa using! h.sub (infiniteOnly x)

lemma inc_injective : Function.Injective inc :=
  fun _ _ h => (infiniteOnly _).unique (cl_inc_iff.mp h)

/-- Linear retraction of inc. -/
def real : Class →ₗ[ℝ] ℝ := inc.leftInverse

lemma real_inc (x) : real (inc x) = x :=
  inc.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inc_injective) x

/-- There's a representative nonnegative at almost all finite places. -/
def Plus (c : Class) : Prop :=
  ∃ f, cl f = c ∧ ∀ᶠ p : Nat.Primes in cofinite, 0 ≤ f (.finite p)

lemma Plus.add {a b} (ha : Plus a) (hb : Plus b) : Plus (a + b) := by
  obtain ⟨f,rfl,hf⟩ := ha
  obtain ⟨g,rfl,hg⟩ := hb
  exact ⟨_, map_add cl f g, (hf.and hg).mono fun _ h => add_nonneg h.1 h.2⟩

lemma Plus.nsmul {a} (ha : Plus a) (n : ℕ) : Plus (n • a) := by
  obtain ⟨f,rfl,hf⟩ := ha
  exact ⟨_, map_nsmul cl n f, hf.mono fun _ h => nsmul_nonneg h n⟩

lemma Plus.tail (h : Plus (cl f)) (hx : x < 0) :
    ∀ᶠ p : Nat.Primes in cofinite, x < f (.finite p) := by
  obtain ⟨g,hg,hplus⟩ := h
  have hsum := (cl_eq_iff.mp hg.symm).summable
  have ht : Summable (fun p : Nat.Primes => f (.finite p) - g (.finite p)) :=
    hsum.comp_injective (i := Place.finite) fun _ _ => Place.finite.inj
  filter_upwards [hplus,ht.tendsto_cofinite_zero.eventually (lt_mem_nhds hx)] with p hp he
  exact he.trans_le (sub_le_self _ hp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda
