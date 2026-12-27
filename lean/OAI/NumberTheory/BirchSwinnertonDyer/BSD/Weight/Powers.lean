module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Test.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Local

/-!
# Powers of Frobenius tests

* `Test.power`, compatible with genericity;
* `χ_power` on Betti cohomology.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Function
open BSD.Plate BSD.Common
open scoped Analytic

namespace BSD.Weight.Spread.Test

variable {A : Type} [CommRing A] (t : Test A)

variable (n : ℕ) (hn : 0 < n)

def power : Test A where
  f := t.f.power n hn
  a := (Fr.exists_power_R t.f n hn).choose.comp t.a
  fix := by
    suffices (t.f.power n hn).σ.comp t.gen = t.gen by
      apply (RingHom.cancel_left (t.f.power n hn).gen_injective).mp
      rw [← RingHom.comp_assoc, (t.f.power n hn).gen_σR, RingHom.comp_assoc,
        ← RingHom.comp_assoc _ _ (t.f.power n hn).gen, (Fr.exists_power_R ..).choose_spec]
      exact this
    change (t.f.power n hn).g ∈ fixer t.gen
    rw [t.f.power_g]
    exact (fixer t.gen).pow_mem t.gen_fix _

lemma power_gen : (t.power n hn).gen = t.gen := by
  change (t.f.power n hn).gen.comp ((Fr.exists_power_R ..).choose.comp t.a) = _
  rw [← RingHom.comp_assoc, (Fr.exists_power_R ..).choose_spec]

lemma power_q : (t.power n hn).f.q = t.f.q ^ n := t.f.power_q n hn

lemma eventually_power {P : Test A → Prop} (h : ∀ᶠ t in generic A, P t) :
    ∀ᶠ t in generic A, ∀ n hn, P (t.power n hn) := by
  rw [(generic_basis A).eventually_iff] at *
  obtain ⟨x,hx,H⟩ := h
  exact ⟨x,hx,fun t ht n hn => H (show IsUnit ((t.power n hn).a x) from
    (show IsUnit (t.a x) from ht).map (Fr.exists_power_R t.f n hn).choose)⟩

end BSD.Weight.Spread.Test

namespace BSD.Weight.Hex

section
variable {V : DG} (u : V.Hom V)

def iter : ℕ → V.Hom V
  | 0 => V.id
  | n+1 => u.comp (iter n)

lemma iter_coe (n) : ⇑(iter u n) = u^[n] := by
  induction n with
  | zero => rw [iter]; rfl
  | succ n ih => rw [iterate_succ', ← ih, iter]; rfl

variable {u} {k : Type} [CommRing k] [Module k V]

lemma iter_linear (h : u.Linear k) (n) : (iter u n).Linear k := by
  induction n with
  | zero => rw [iter]; exact V.id_linear k
  | succ n ih => rw [iter]; exact h.comp ih

lemma iter_map (h : u.Linear k) (n) : (iter_linear h n).map = h.map ^ n := by
  ext x
  change iter u n x = _
  rw [iter_coe, Module.End.pow_apply]
  rfl

end
end BSD.Weight.Hex

namespace BSD.Weight.Spread.Test

open Hex

variable {A : Type} [CommRing A] (t : Test A)

lemma χ_power (X : QP A) (ℓ : ℕ) [Fact ℓ.Prime] (n) (hn : 0 < n) :
    χ ℓ _ ((t.power n hn).symm X) = str ℚ_[ℓ] (iter (act ℚ_[ℓ] _ (t.symm X)) n) := by
  have eq (s : Test A) : act ℚ_[ℓ] _ (s.symm X) =
      X.gact s.gen ℚ_[ℓ] s.f.g := (gact_fixed _ _ _ _ s.gen_fix).symm
  unfold χ
  rw [eq, eq, power_gen, show (t.power n hn).f.g = _ from t.f.power_g n hn]
  apply congrArg
  have hg : t.f.g ∈ fixer t.gen := t.gen_fix
  have close {h} (hh : h ∈ fixer t.gen) : X.Close t.gen (drift h t.gen) := by
    rw [show drift h t.gen = t.gen from hh]
    exact QP.Close.refl X _
  clear hn
  induction n with
  | zero => rw [pow_zero, iter]; ext x; exact X.gact_one _ _ x
  | succ n ih =>
    rw [pow_succ', iter, ← ih]
    ext x
    exact X.gact_mul _ _ (close hg) (close ((fixer _).pow_mem hg n)) x

end BSD.Weight.Spread.Test

end OAI.NumberTheory.BirchSwinnertonDyer
