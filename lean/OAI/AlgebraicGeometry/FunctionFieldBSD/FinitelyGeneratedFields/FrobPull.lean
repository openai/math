module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Gysin

/-! # Semilinear q-power pullback -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fld

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport

variable {k : Type} [Field k] {n q : ℕ}

lemma twist_frob (z : KummerRoot n k)
    (σ : k →+* k) (hs : ∀ x, σ x = x^q)
    (a : (ZMod n)ˣ) (ha : a.val = q) :
    z.map σ = z.twist a := by
  ext
  rw [KummerRoot.ζ_twist, ha, KummerRoot.exp_natCast,
    Units.val_pow_eq_pow_val, KummerRoot.ζ_map, hs]
  rfl

namespace Gysin

variable [IsAlgClosed k] {X X' Y Y' : Scheme.{0}} {c : ℕ} {i j : ℤ}
  {π : X ⟶ Sp k} [LocallyOfFiniteType π]
  {π' : X' ⟶ Sp k} [LocallyOfFiniteType π']
  {t : Y ⟶ X} {t' : Y' ⟶ X'} [IsClosedImmersion t] [IsClosedImmersion t']
  [CycleClass.EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{0}]

/-- Positive powers: q^c times the residue of a pullback is the pullback
of the residue. (Here pullback covers the q-power automorphism.) -/
lemma natural_q
    (h : EtaleSupport.Regular c π t.ker) (h' : EtaleSupport.Regular c π' t'.ker) (z : KummerRoot n k)
    {f : X' ⟶ X} {g : Y' ⟶ Y} (sq : IsPullback t' g f t) [Smooth f]
    (hf : f ⁻¹' Set.range t ⊆ Set.range t') (hq : Nat.Coprime q n)
    (σ : k →+* k) (hs : ∀ x, σ x = x^q) (w : f ≫ π = π' ≫ Sp.map σ)
    (e : i+2*c=j) (x) :
    q^c • residue h' z e (pull f hf x) = Et.pullH _ g i (residue h z e x) := by
  let a := ZMod.unitOfCoprime q hq
  have ha : a.val = q := rfl
  have tw : z.sp.pull (f ≫ π) = (z.sp.pull π').twist a := by
    rw [w, KummerRoot.pull_comp, KummerRoot.pull_sp, twist_frob z σ hs a ha,
      KummerRoot.twist_pull, KummerRoot.twist_sp]
  rw [natural_pull h h' z sq z hf a tw,
    ← Nat.cast_smul_eq_nsmul (ZMod n), Nat.cast_pow, ← ha, smul_smul, ← mul_pow,
    a.mul_inv, one_pow, one_smul]

end Gysin
end OAI.AlgebraicGeometry.FunctionFieldBSD.Fld
