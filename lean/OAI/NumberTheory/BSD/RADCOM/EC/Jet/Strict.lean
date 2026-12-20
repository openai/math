module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Natural

/-!
# Lines normalized on local morphisms

Theta and all its additive pullback constructions have this property.
Also record translation covariance of jets.
-/

@[expose] public noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.BSD.RADCOM
open AG Space

variable {A : Type} [CommRing A]

namespace AG.Line
variable {X Y : Space A} {L M : Line X}

/-- Transition is strictly trivial on local maps. -/
def Strict (L : Line X) : Prop :=
  ∀ ⦃R S : LR A⦄ (f : R →ₐ[A] S), IsLocalHom f.toRingHom → ∀ x : X R,
    L.act ⟨Grid.one f, fun _ => x⟩ = 1

namespace Strict

theorem zero : (0 : Line X).Strict := fun _ _ _ _ _ => rfl

theorem add (h : L.Strict) (k : M.Strict) : (L+M).Strict := by
  intro R S f hf x
  rw [add_act, h f hf, k f hf, one_mul]

theorem neg (h : L.Strict) : (-L).Strict := by
  intro R S f hf x
  rw [neg_act, h f hf, inv_one]

theorem sub (h : L.Strict) (k : M.Strict) : (L-M).Strict := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem nsmul (h : L.Strict) (n : ℕ) : (n • L).Strict := by
  intro R S f hf x
  rw [nsmul_act, h f hf, one_pow]

theorem zsmul (h : L.Strict) (n : ℤ) : (n • L).Strict := by
  intro R S f hf x
  rw [zsmul_act, h f hf, one_zpow]

theorem pull (h : L.Strict) (g : Y ⟶ X) : (L.pull g).Strict :=
  fun _ _ f hf x => h f hf (g x)

theorem eval (h : L.Strict) {s : X.Fn} (hs : s ∈ L.sects) {R S : LR A}
    (f : R →ₐ[A] S) (hf : IsLocalHom f.toRingHom) (x : X R) :
    f (s x) = s (X.mapOne f x) := by
  have := mem_sects.mp hs ⟨Grid.one f, fun _ => x⟩
  rw [h f hf, Units.val_one, one_mul] at this
  exact this.symm

theorem jet_zero {E : Curve} [IsLocalRing A] [E.Smooth A]
    {L : Line (E.X A)} (h : L.Strict) {s : (E.X A).Fn} (hs : s ∈ L.sects) (P : E.Proj A) :
    E.jet P 0 s = s (R := LR.self A) P := by
  let cc : LR.of A (PowerSeries A) →ₐ[A] LR.self A :=
    { PowerSeries.constantCoeff with commutes' := PowerSeries.constantCoeff_C }
  have hc : IsLocalHom cc.toRingHom := inferInstanceAs
    (IsLocalHom (PowerSeries.constantCoeff (R := A)))
  have e := h.eval hs cc hc (E.arcAt P)
  change PowerSeries.constantCoeff (E.taylor P s) =
    s (R := LR.self A) ((E.arcAt P).map PowerSeries.constantCoeff) at e
  simpa using e

end Strict
end AG.Line

namespace Curve

theorem strict_theta (E : Curve) (A : Type) [CommRing A] : (E.theta A).Strict := by
  intro R S f hf x
  rw [theta_act_one, Proj.factor_eq_one_of_local, inv_one]

variable {E : Curve} [IsLocalRing A] [E.Smooth A] (P : E.Proj A) (s : (E.X A).Fn)

theorem taylor_translate (Q : E.Proj A) :
    E.taylor P ((translate (X := E.X A) (ofValue Q)).comap s) =
      E.taylor (P+Q) s := by
  rw [taylor_apply, Hom.comap_apply, translate_apply, taylor_apply, arcAt, arcAt,
    Proj.map_add, ← add_assoc]
  rfl

theorem jet_translate (Q : E.Proj A) (i : ℕ) :
    E.jet P i ((translate (X := E.X A) (ofValue Q)).comap s) = E.jet (P+Q) i s := by
  rw [jet_def, taylor_translate, coeff_taylor]

theorem van_translate (Q : E.Proj A) (r : ℕ) :
    E.Van P r ((translate (X := E.X A) (ofValue Q)).comap s) ↔ E.Van (P+Q) r s := by
  rw [Van, taylor_translate, Van]

end Curve
end OAI.NumberTheory.BSD.RADCOM
