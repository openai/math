module

public import OAI.NumberTheory.Langlands.ED.Value
public import OAI.NumberTheory.Langlands.ED.Row
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs

/-!
# Geometric inputs for pencil extension

Interface for the exact category of bundles on TE.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG LineData Division

variable [Curve] [OriginData] [LineData] [Division] [Realize]

class GeometryLaw [Laws] [FiberLaw] : Prop where
  qcSep (d : Type) [Fintype d] : QcSepScheme (TE d)
  universallyClosed (d : Type) [Fintype d] : UniversallyClosed (Space.toPt (TE d))
  ample {d : Type} [Fintype d] {W : Width d} (h : W.Positive) : Ample (L W)
  basefree {d : Type} [Fintype d] {A : CommAlgCat.{0} K0} [IsLocalRing A]
      (x : TE d A) (W : Width d) (u : d → GaussRat) :
    IsUnit (value x (symbol (sqS W u))) ∨ IsUnit (value x (symbol (sqT W u)))
  efface {d : Type} [Fintype d] (s : Sec d) (hs : s.width.Positive)
      {M N : QC (TE d)} (hM : M.IsBundle) (hN : N.IsBundle)
      (i : M.tensor (L (0 : Width d)).sheaf ⟶ N)
      (hi : ∀ {A} (x : TE d A),
        ∃ r : N.obj x →ₗ[A] _, ∀ m, r (i.app x m) = m) :
    ∃ n : ℕ, ∃ g, i ≫ g = QC.tensorHom (𝟙 M) (realize (s ^ n).arr)

variable [FiberLaw]
variable {d : Type} [Fintype d] {A : CommAlgCat.{0} K0} {W V : Width d}

lemma bijective_app {x : TE d A} {f : Arrow W V}
    (h : IsUnit (value x (symbol f))) :
    Function.Bijective ((realize f).app x) := by
  constructor
  · intro m n he
    apply Fiber.mk_injective
    apply h.mul_left_cancel
    rw [value_symbol_mul, value_symbol_mul, he]
  · intro v
    obtain ⟨a, ha⟩ : ∃ a, value x (symbol f) * a = Fiber.mk V v := by
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
      exact ⟨b * Fiber.mk V v, by rw [← mul_assoc, hb, one_mul]⟩
    have hw : V + -W + a.width = V := congrArg Fiber.width ha
    obtain ⟨m, rfl⟩ := a.exists_mk (show a.width = W from
      add_left_cancel (hw.trans (neg_add_cancel_right ..).symm))
    rw [value_symbol_mul] at ha
    exact ⟨m, Fiber.mk_injective _ ha⟩

end OAI.NumberTheory.Langlands.ED
