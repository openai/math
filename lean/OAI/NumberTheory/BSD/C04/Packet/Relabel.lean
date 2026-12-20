module
public import OAI.NumberTheory.BSD.C04.Packet.Fixed
public import OAI.NumberTheory.BSD.Central.Arith.Env
public import OAI.NumberTheory.BSD.AG.Metric.ArithFrob
public import OAI.NumberTheory.BSD.Good
import OAI.NumberTheory.BSD.C03.Lit.Budget

/-!
# Sector Frobenius relabeling

Packet environment in an arithmetic system, for all good primes of `E`.
The relabeling test applies when throughout a sector the indicated power
of Frobenius carries the given label to the new label.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

namespace OAI.NumberTheory.BSD

instance (E : Geo) : Fact (goodPrimes E ∈ cofinite) := ⟨goodPrimes_cofinite E⟩

section Frob
variable {p : Nat.Primes} {F K : Amb}

/-- Relabeling uniform at a spot; `i` powers of Frobenius carry `g` to `g'`. -/
def Spot.Frob (v : Spot F (some p)) (E : Geo) (i : ℤ) (g g' : Dyad) : Prop :=
  ∀ e : Pad p, (∀ x : F, ‖e x‖ = v.abs x) →
    (((dyadFrob E e).toEquiv : Equiv.Perm Dyad) ^ i) g = g'

def dyadFrobPow (E : Geo) (e : Pad p) (i : ℤ) : Dyad ≃+ Dyad :=
  i • (show AddAut Dyad from dyadFrob E e)

variable {E : Geo} {v : Spot F (some p)} {i j : ℤ} {g g' f f' : Dyad}

theorem dyadFrobPow_apply (E : Geo) (e : Pad p) (i : ℤ) (g : Dyad) :
    dyadFrobPow E e i g =
      (((dyadFrob E e).toEquiv : Equiv.Perm Dyad) ^ i) g := by
  exact congrArg (fun x : Additive (Equiv.Perm Dyad) => Additive.toMul x g)
    (map_zsmul (AddAut.toPerm Dyad) i (show AddAut Dyad from dyadFrob E e))

theorem Spot.frob_iff :
    v.Frob E i g g' ↔ ∀ e : Pad p, (∀ x : F, ‖e x‖ = v.abs x) →
      dyadFrobPow E e i g = g' := by
  simp only [Frob, dyadFrobPow_apply]

namespace Spot.Frob

theorem zero : v.Frob E i 0 0 := frob_iff.mpr fun _ _ => map_zero _

theorem refl : v.Frob E 0 g g := fun _ _ => by simp

theorem add (h : v.Frob E i g g') (k : v.Frob E i f f') :
    v.Frob E i (g+f) (g'+f') := by
  apply frob_iff.mpr
  intro e he
  rw [map_add, frob_iff.mp h e he, frob_iff.mp k e he]

theorem neg (h : v.Frob E i g g') : v.Frob E i (-g) (-g') := by
  apply frob_iff.mpr
  intro e he
  rw [map_neg, frob_iff.mp h e he]

theorem trans (h : v.Frob E i g f) (k : v.Frob E j f g') : v.Frob E (i+j) g g' := by
  intro e he
  rw [add_comm, zpow_add, Equiv.Perm.mul_apply, h e he, k e he]

theorem symm (h : v.Frob E i g g') : v.Frob E (-i) g' g := by
  intro e he
  rw [zpow_neg, ← h e he]
  simp

theorem of_restrict (l : K ≤ F) (h : (v.restrict l).Frob E i g g') :
    v.Frob E i g g' :=
  fun e he => h e fun x => by rw [restrict_abs]; exact he (IntermediateField.inclusion l x)

end Spot.Frob
end Frob

namespace ArithSys

variable (S : ArithSys)

/-- Packet environment. -/
abbrev goodEnv (E : Geo) := S.env (goodPrimes E)

/-- Sector relabeling test. -/
def FrobTest (E : Geo) (p : Nat.Primes) (i : ℤ) (x : S.A.BarePlace) (g g' : Dyad) : Prop :=
  ∃ (F : Amb) (_ : NumberField F) (_ : IsGalois ℚ F) (v : Spot F (some p)),
    x = (S.spot v).toBarePlace ∧ v.Frob E i g g'

/-- Relabeling with respect to any choice of primes; to be used when
restricted to good primes for E. -/
abbrev relabelOn (pr : Set Nat.Primes) [Fact (pr ∈ cofinite)] (E : Geo) :
    Relabel (S.env pr) := fun p => S.FrobTest E p.val

/-- Relabeling on good primes. -/
abbrev relabel (E : Geo) : Relabel (S.goodEnv E) := S.relabelOn _ E

variable {p : Nat.Primes} {E : Geo} {i : ℤ} {g g' : Dyad} {F : Amb}

theorem frobTest_spot [NumberField F] [IsGalois ℚ F] {v : Spot F (some p)}
    (h : v.Frob E i g g') :
    S.FrobTest E p i (S.spot v).toBarePlace g g' :=
  ⟨_, ‹_›, ‹_›, v, rfl, h⟩

theorem spot_bot_bare {p} (v : Spot ⊥ p) :
    (S.spot v).toBarePlace = (S.rat p).toBarePlace :=
  congrArg S.coord.here (Lit.Region.budget_injective (v.budget_bot le_top))

theorem frobTest_place (h : ∀ e : Pad p, dyadFrobPow E e i g = g') :
    S.FrobTest E p i (S.place p).toBarePlace g g' := by
  have : Normal ℚ (⊥ : Amb) := Normal.of_algEquiv (IntermediateField.botEquiv ℚ ℂ).symm
  have : IsGalois ℚ (⊥ : Amb) := {}
  let v : Spot ⊥ (some p) := default
  exact S.spot_bot_bare v ▸ S.frobTest_spot (v := v) (Spot.frob_iff.mpr fun e _ => h e)

theorem frobTest_zero :
    S.FrobTest E p i (S.place p).toBarePlace 0 0 :=
  S.frobTest_place fun _ => map_zero _

end ArithSys

end OAI.NumberTheory.BSD
