module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Jac
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Primitive
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Global
import OAI.NumberTheory.Transcendence.Deep.PBC.Integral
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-! # Primitive functions and connectedness under reduction. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open CategoryTheory.Limits

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open Scheme Hom

variable {R S : Type} [CommRing R] [CommRing S] {p : R →+* S}

private lemma connected_sp {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Sp k)
    (h : Bijective π.spSections) : ConnectedSpace X := by
  classical
  have : Nonempty X := by
    by_contra! he
    exact zero_ne_one (h.1 (a₁ := 0) (a₂ := 1) (by ext x; exact isEmptyElim x))
  have : PreconnectedSpace X := (SchemeIdempotent.preconnected_iff X).mpr fun x hx => by
    let e : Γ(X, ⊤) ≃+* k := X.sectionsEquiv.trans (.symm (.ofBijective _ h))
    simpa using IsIdempotentElem.iff_eq_zero_or_one.mp (hx.map e)
  exact ⟨inferInstance⟩

namespace Jac

variable [AGp.RigidTheory] [IsNoetherianRing R]
  {X : SchFT R} [Flat X.π] [IsProper X.π] {A : AGp (Sp S)}

private lemma prim (h : Jac p) (a : A.AbVar) (c : SFT.Cart (Sp.map p) A.alg X)
    {T : Type} [CommRing T] {Y : Scheme.{0}} {i : Y ⟶ X.X} {π : Y ⟶ Sp T}
    {j : Sp T ⟶ Sp R} (sq : IsPullback i π X.π j) : Bijective π.spSections := by
  obtain ⟨σ,rfl⟩ := Spec.map_surjective j
  refine bijective_spSections_bc (σ := σ.hom) ?_ sq
  intro k _ τ ht
  obtain ⟨g,rfl⟩ := h.factor _ ht
  rw [Sp.map_comp, spSections_bijective_iff]
  let Y := X.baseChange (Sp.map g ≫ Sp.map p)
  let d : SFT.Cart (Sp.map g) Y A.alg :=
    ⟨_, (X.cart _).pb.of_right' c.pb⟩
  exact AGp.RigidTheory.appTop (a.of_cart (A.cartAlong d))

lemma primitive (h : Jac p) (a : A.AbVar) (c : SFT.Cart (Sp.map p) A.alg X) :
    Bijective X.π.appTop := (spSections_bijective_iff _).mp
      (h.prim a c (IsPullback.id_horiz X.π))

lemma geo (h : Jac p) (a : A.AbVar) (c : SFT.Cart (Sp.map p) A.alg X) :
    GeometricallyConnected X.π :=
  ⟨fun {_} _ _ {_} _ _ sq => connected_sp _ (h.prim a c sq)⟩

end Jac
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
