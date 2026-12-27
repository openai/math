module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelLink

/-!
# Linear algebra of biextensions

Over a field, for abelian varieties A and B, a biextension on A × B is
equivalently a homomorphism B → Aᵛ (second variable curries to the dual of
the first), uniquely up to isomorphism as a biextension.

Here we develop the correspondence as a convenient calculus for checking
conditions like duality or adjointness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {K L : Type} [Field K] [Field L]
variable {A B C D : AV K}

namespace AV

/-- Transpose (via biduality). -/
def tHom (f : A.Hom B.dual) : B.Hom A.dual :=
  B.bidual.hom ≫ dualHom f

@[simp] theorem tHom_zero (A B : AV K) : tHom (0 : A.Hom B.dual) = 0 := by
  simp [tHom]

@[simp] theorem tHom_add (f g : A.Hom B.dual) :
    tHom (f+g) = tHom f + tHom g := by simp [tHom]

@[simp] theorem tHom_neg (f : A.Hom B.dual) :
    tHom (-f) = -tHom f := by simp [tHom]

@[simp] theorem tHom_sub (f g : A.Hom B.dual) :
    tHom (f-g) = tHom f - tHom g := by simp [tHom]

@[simp] theorem tHom_nsmul (f : A.Hom B.dual) (n : ℕ) :
    tHom (n • f) = n • tHom f := by simp [tHom]

@[simp] theorem tHom_zsmul (f : A.Hom B.dual) (n : ℤ) :
    tHom (n • f) = n • tHom f := by simp [tHom]

theorem tHom_comp (f : A.Hom B) (g : B.Hom C.dual) :
    tHom (f ≫ g) = tHom g ≫ dualHom f := by simp [tHom]

theorem tHom_comp_dualHom (f : A.Hom B.dual) (g : C.Hom B) :
    tHom (f ≫ dualHom g) = g ≫ tHom f := by
  rw [tHom, dualHom_comp, bidual_naturality_assoc, tHom]

theorem tHom_isAdjoint (f : A.Hom B.dual) :
    A.poincare.IsAdjoint B.poincare.flip f (tHom f) :=
  (dualHom_isAdjoint f).trans B.bidual_isAdjoint

theorem tHom_eq_iff (f : A.Hom B.dual) (g : B.Hom A.dual) :
    tHom f = g ↔ A.poincare.IsAdjoint B.poincare.flip f g := by
  refine ⟨?_, Biext.Universal.unique A.poincare_isDuality.1 (tHom_isAdjoint f)⟩
  rintro rfl
  exact tHom_isAdjoint f

@[simp] theorem tHom_tHom (f : A.Hom B.dual) : tHom (tHom f) = f :=
  (tHom_eq_iff ..).mpr (tHom_isAdjoint f).flip

@[simp] theorem tHom_bidual (A : AV K) : tHom A.bidual.hom = 𝟙 _ :=
  (tHom_eq_iff ..).mpr A.bidual_isAdjoint.flip

@[simp] theorem tHom_id (A : AV K) : tHom (𝟙 A.dual.toGS) = A.bidual.hom := by
  simp [tHom]

instance tHom_isIso (f : A.Hom B.dual) [IsIso f] : IsIso (tHom f) := by
  unfold tHom
  infer_instance

/-- Currying for homomorphisms to a dual as an additive equivalence. -/
def tEquiv (A B : AV K) : A.Hom B.dual ≃+ B.Hom A.dual where
  toFun := tHom
  invFun := tHom
  left_inv := tHom_tHom
  right_inv := tHom_tHom
  map_add' := tHom_add

@[simp] theorem tEquiv_apply (f : A.Hom B.dual) : A.tEquiv B f = tHom f := rfl

@[simp] theorem tHom_sum {ι : Type*} (s : Finset ι) (f : ι → A.Hom B.dual) :
    tHom (∑ i ∈ s, f i) = ∑ i ∈ s, tHom (f i) := map_sum (tEquiv A B) f s

theorem tHom_bc (f : A.Hom B.dual) (i : K →+* L) :
    tHom (A := A.bc i) (f.bc i ≫ (B.dualBC i).hom) =
      (tHom f).bc i ≫ (A.dualBC i).hom :=
  (tHom_eq_iff ..).mpr
    ((A.dualBC_isAdjoint i).trans (((tHom_isAdjoint f).bc i).trans (B.dualBC_isAdjoint i).flip))

end AV

namespace Biext

open AV

variable (P : Biext A.toGS B.toGS) (Q : Biext C.toGS D.toGS)

/-- Classifying homomorphism into the dual. -/
def linear : B.Hom A.dual :=
  Universal.adj A.poincare_isDuality.1 P (𝟙 _)

theorem linear_isAdjoint :
    A.poincare.IsAdjoint P (𝟙 _) P.linear :=
  Universal.isAdjoint A.poincare_isDuality.1 _ _

theorem linear_eq_iff (f : B.Hom A.dual) :
    P.linear = f ↔ A.poincare.IsAdjoint P (𝟙 _) f := by
  refine ⟨?_, Universal.unique A.poincare_isDuality.1 P.linear_isAdjoint⟩
  rintro rfl
  exact P.linear_isAdjoint

@[simp] theorem linear_poincare (A : AV K) : A.poincare.linear = 𝟙 _ :=
  (linear_eq_iff ..).mpr (.refl _)

open GS.Var in
theorem isAdjoint_iff_linear (u : A.Hom C) (v : D.Hom B) :
    P.IsAdjoint Q u v ↔ v ≫ P.linear = Q.linear ≫ dualHom u := by
  have h : A.poincare.IsAdjoint Q u (Q.linear ≫ dualHom u) :=
    (dualHom_isAdjoint u).trans Q.linear_isAdjoint
  refine ⟨fun e => Universal.unique A.poincare_isDuality.1
    (P.linear_isAdjoint.trans e) h, fun e => ?_⟩
  rw [← e] at h
  exact isAdjoint_iff.mpr ((P.linear_isAdjoint.pair_eq (fst _ _)
    (push v (snd _ _))).symm.trans (h.pair_eq _ _))

@[simp] theorem linear_flip : P.flip.linear = tHom P.linear := by
  have hf := P.linear_isAdjoint.flip.trans A.bidual_inv_isAdjoint
  -- P.flip ≼ Aᵛ.poincare via (P.linear, A.bidual.inv)
  have eq : A.bidual.inv ≫ P.flip.linear = dualHom P.linear := by
    simpa using (isAdjoint_iff_linear P.flip A.dual.poincare _ _).mp hf
  rw [tHom, ← eq, Iso.hom_inv_id_assoc]

theorem linear_bc (i : K →+* L) :
    linear (A := A.bc i) (B := B.bc i) (P.bc i) =
      P.linear.bc i ≫ (A.dualBC i).hom :=
  (linear_eq_iff ..).mpr ((A.dualBC_isAdjoint i).trans (P.linear_isAdjoint.bc i))

theorem linear_surjective (A B : AV K) : Function.Surjective (linear (A := A) (B := B)) := by
  intro f
  obtain ⟨P, h⟩ := (exists_iff _).mpr (A.poincare.biPrimitive.prodPull (𝟙 _) f)
  refine ⟨P, (linear_eq_iff ..).mpr (isAdjoint_iff.mpr ?_)⟩
  rw [h, GS.pairCls_prodPull]
  rfl

theorem isAdjoint_id_iff (Q : Biext A.toGS B.toGS) :
    P.IsAdjoint Q (𝟙 _) (𝟙 _) ↔ P.linear = Q.linear := by
  simp [isAdjoint_iff_linear]

theorem linear_inj (Q : Biext A.toGS B.toGS) :
    P.linear = Q.linear ↔ P.line.cl = Q.line.cl := by
  rw [← isAdjoint_id_iff, isAdjoint_iff]
  rfl

theorem universal_iff : P.Universal ↔ IsIso P.linear := by
  constructor
  · intro h
    exact (h.compare A.poincare_isDuality.1).isIso_hom
  · intro h L _ i C D Q f
    have h' : IsIso (linear (A := A.bc i) (B := B.bc i) (P.bc i)) := by
      rw [P.linear_bc]
      have : IsIso (P.linear.bc i) := inferInstanceAs (IsIso ((GS.baseChange i).map P.linear))
      infer_instance
    simp only [isAdjoint_iff_linear (A := A.bc i) (B := B.bc i)]
    exact ⟨_ ≫ inv (linear (A := A.bc i) (B := B.bc i) (P.bc i)),
      (IsIso.eq_comp_inv _).mp rfl, fun _ e => (IsIso.eq_comp_inv _).mpr e⟩

theorem isDuality_iff : P.IsDuality ↔ IsIso P.linear := by
  rw [IsDuality, universal_iff, universal_iff, linear_flip]
  exact ⟨And.left, fun h => ⟨h,inferInstance⟩⟩

theorem isAdjoint_bc_iff (u : A.Hom C) (v : D.Hom B) (i : K →+* L) :
    (P.bc i).IsAdjoint (Q.bc i) (u.bc i) (v.bc i) ↔ P.IsAdjoint Q u v := by
  refine ⟨fun h => ?_, fun h => h.bc i⟩
  have e := (isAdjoint_iff_linear (A := A.bc i) (B := B.bc i) (C := C.bc i)
    (D := D.bc i) _ _ _ _).mp h
  rw [linear_bc, linear_bc, Category.assoc, dualBC_naturality] at e
  rw [isAdjoint_iff_linear]
  apply GS.bc_injective_ff (ff_field i)
  rw [← cancel_mono (A.dualBC i).hom]
  change ((v.bc i ≫ P.linear.bc i) ≫ _) =
    ((Q.linear.bc i ≫ (dualHom u).bc i) ≫ _)
  rwa [Category.assoc, Category.assoc]

theorem isDuality_bc_iff (i : K →+* L) :
    IsDuality (A := A.bc i) (B := B.bc i) (P.bc i) ↔ P.IsDuality := by
  refine ⟨fun h => ?_, fun h => h.bc i⟩
  rw [isDuality_iff, linear_bc] at h
  have : IsIso (P.linear.bc i) := by
    exact IsIso.of_isIso_comp_right _ (A.dualBC i).hom
  rw [isDuality_iff]
  exact GS.isIso_of_bc_ff (ff_field i) _

namespace IsAdjoint

theorem zero : P.IsAdjoint Q 0 0 := by simp [isAdjoint_iff_linear]

variable {P Q} {f f' : A.Hom C} {g g' : D.Hom B}

theorem add (h : P.IsAdjoint Q f g) (h' : P.IsAdjoint Q f' g') :
    P.IsAdjoint Q (f+f') (g+g') := by
  rw [isAdjoint_iff_linear] at *
  simp [h,h']

theorem neg (h : P.IsAdjoint Q f g) : P.IsAdjoint Q (-f) (-g) := by
  rw [isAdjoint_iff_linear] at *
  simp [h]

theorem sub (h : P.IsAdjoint Q f g) (h' : P.IsAdjoint Q f' g') :
    P.IsAdjoint Q (f-f') (g-g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem nsmul (h : P.IsAdjoint Q f g) (n : ℕ) : P.IsAdjoint Q (n • f) (n • g) := by
  rw [isAdjoint_iff_linear] at *
  simp [h]

theorem zsmul (h : P.IsAdjoint Q f g) (n : ℤ) : P.IsAdjoint Q (n • f) (n • g) := by
  rw [isAdjoint_iff_linear] at *
  simp [h]

theorem inv [IsIso f] [IsIso g] (h : P.IsAdjoint Q f g) :
    Q.IsAdjoint P (inv f) (inv g) := by
  rw [isAdjoint_iff_linear, dualHom_inv, IsIso.inv_comp_eq, ← Category.assoc,
    IsIso.eq_comp_inv]
  exact ((isAdjoint_iff_linear ..).mp h).symm

end IsAdjoint
end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
