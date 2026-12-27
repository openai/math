module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Kunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Launch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geometric

/-!
# Cup and suspension

The external cup product realizes tensor products in absolute cohomology.
For a smooth quasi-projective pair (X,Y) over Qbar with Y closed in X,
one-step diagram suspension gives a variety Z and an injection of
realizations Hⁱ(X,Y) → Hⁱ⁺¹(Z)(1).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Absorption

open Plate CategoryTheory AlgebraicGeometry Function
open scoped Common.Analytic

open Sing QP TensorProduct

abbrev base : Qbar →+* Qbar := .id _
abbrev s := arch base

private theorem outer (X Y : QP Qbar) :
    Injective (lift (bOuter (X.pt s) (Y.pt s) ℚ).overQ) := by
  exact (((Y.finiteType_pt s).kunneth (X.pt s) ℚ).bijective_tensor.injective :)

section

variable {A : Type} [AddCommGroup A] [Module ℚ A]
variable {B : Type} [AddCommGroup B] [Module ℚ B]
variable {C : Type} [AddCommGroup C] [Module ℚ C]
variable {A' : Type} [AddCommGroup A'] [Module ℚ A']
variable {B' : Type} [AddCommGroup B'] [Module ℚ B']
variable {C' : Type} [AddCommGroup C'] [Module ℚ C']

private theorem lift_inj
    {p : A →ₗ[ℚ] B →ₗ[ℚ] C} {q : A' →ₗ[ℚ] B' →ₗ[ℚ] C'}
    {f : A →ₗ[ℚ] A'} {g : B →ₗ[ℚ] B'}
    (hp : Injective (lift q)) (hf : Injective f) (hg : Injective g)
    (r : C →ₗ[ℚ] C') (eq : ∀ a b, r (p a b) = q (f a) (g b)) :
    Injective (lift p) := by
  have h : r ∘ₗ lift p = lift q ∘ₗ TensorProduct.map f g := by
    ext a b
    simp [eq]
  exact Injective.of_comp (show Injective (r ∘ₗ lift p) from
    h ▸ hp.comp (map_injective_of_flat_flat f g hf hg))

end

/-! ## Absolute -/

private abbrev join (X Y : QP Qbar) :
    (X.prod Y).pt s ≃ₜ X.pt s × Y.pt s :=
  X.space.prodHomeo Y.space s

private theorem pull_outer (X Y : QP Qbar)
    (x : X.B s ℚ) (y : Y.B s ℚ) :
    bPull (join X Y).symm.continuous ℚ
      (bCup _ ℚ ((X.prodFst Y).B s ℚ x) ((X.prodSnd Y).B s ℚ y)) =
      bOuter _ _ ℚ x y := by
  rw [bPull_bCup,bOuter_eq]
  rw [Hom.B,Hom.B,bPull_bPull,bPull_bPull]

theorem tensor_piece (X Y : QP Qbar) (n m : ℤ) :
    ((X.realizeN base n).tensor (Y.realizeN base m)).Piece
      ((X.prod Y).realizeN base (n+m)) := by
  refine (((X.prod Y).pair_seat_cup_slice base n m _ rfl).compl₁₂
    ((X.prodFst Y).hom_seat_slice _ _) ((X.prodSnd Y).hom_seat_slice _ _)
    ).lift.of_seat.piece_inj ?_
  exact lift_inj (outer X Y)
    ((X.B s ℚ).sliceIn_injective ℚ n)
    ((Y.B s ℚ).sliceIn_injective ℚ m)
    ((bPull (join X Y).symm.continuous ℚ).overQ ∘ₗ
      ((X.prod Y).B s ℚ).sliceIn ℚ (n+m))
    (fun a b => pull_outer X Y a b)

/-! ## Suspension -/

theorem suspend {X Y : QP Qbar} (u : Y ⟶ X) [IsClosedImmersion u.hom.scheme.left] :
    ∃ D : QP Qbar, ∀ i : ℤ, ∃ f,
      (u.realizeRelN base i).Hom ((D.realizeN base (i+1)).twist 1) f ∧ Injective f := by
  obtain ⟨I,h⟩ := Resolve.exists_defines u.hom
  obtain ⟨D,p,t,g⟩ := Resolve.Deformation.exists_family h
  refine ⟨D,fun i => ?_⟩
  let C := Functor.const (QP Qbar) (C := QP Qbar)
  obtain ⟨f,t,r⟩ := Dia.launch (C.map u) (C.map p) (C.map t)
    (fun _ => ⟨I,h,g⟩) (.of X) base i
  exact ⟨f,t.of_seat,r⟩

theorem pair_eligibleN {R : Type} [CommRing R] {X Y : QP R}
    (j : Y ⟶ X) [IsClosedImmersion j.hom.scheme.left]
    (b : R →+* Qbar) (i : ℤ) :
    (j.realizeRelN b i).Eligible := by
  have := j.prop_bc @IsClosedImmersion inferInstance b
  obtain ⟨D,h⟩ := suspend (j.bc b)
  obtain ⟨_,hom,inj⟩ := h i
  exact (((D.realizeN_eligible _ _).twist _).of_inj hom inj).of_inj
    (j.hom_rel_bc_seatN b base i).of_seat injective_id

theorem pair_eligible {R : Type} [CommRing R] {X Y : QP R}
    (j : Y ⟶ X) [IsClosedImmersion j.hom.scheme.left]
    (b : R →+* Qbar) :
    (j.realizeRel b).Eligible :=
  (j.graded_realizeRel b).eligible_iff.mpr (pair_eligibleN j b)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Absorption
