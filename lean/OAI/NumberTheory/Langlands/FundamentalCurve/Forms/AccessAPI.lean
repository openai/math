module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.EllPointBasic

/-!
# Accessibility of elliptic points — interface

Finite support along injective algebra maps suffices for passage to directed unions.
A point over A comes from any subalgebra containing a certain finite set, and likewise
coordinate data descends.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory

/-- Accessibility for Φ and Coord. -/
class Points.AccessAPI (k : Type) [Field k] [Points k] : Prop where
  phi_finite_supp {R : CommAlgCat.{0} k} (p : Phi R) :
    ∃ s : Set R, s.Finite ∧
      ∀ {S} (f : S ⟶ R), Function.Injective f → s ⊆ Set.range f → ∃ q, Phi.map f q = p
  coord_finite_supp {R S : CommAlgCat.{0} k} {n} {a : BillAtom k n} {f : R ⟶ S} {p u} :
    a.Coord f p u →
    ∃ s : Set R, s.Finite ∧ ∃ t : Set S, t.Finite ∧
      ∀ {R' S' : CommAlgCat.{0} k} (f' : R' ⟶ S') (r : R' ⟶ R) (h : S' ⟶ S),
        f' ≫ h = r ≫ f → Function.Injective r → Function.Injective h →
        s ⊆ Set.range r → t ⊆ Set.range h →
        ∃ q v, a.Coord f' q v ∧ Phi.map r q = p ∧ (fun i => h (v i)) = u

variable {k : Type} [Field k] [Points k] [Points.AccessAPI k] {R S : CommAlgCat.{0} k}

theorem Phi.finite_supp (p : Phi R) :
    ∃ s : Set R, s.Finite ∧
      ∀ {S} (f : S ⟶ R), Function.Injective f → s ⊆ Set.range f → ∃ q, Phi.map f q = p :=
  Points.AccessAPI.phi_finite_supp p

theorem BillAtom.Coord.finite_supp {n} {a : BillAtom k n} {f : R ⟶ S} {p u}
    (hc : a.Coord f p u) :
    ∃ s : Set R, s.Finite ∧ ∃ t : Set S, t.Finite ∧
      ∀ {R' S' : CommAlgCat.{0} k} (f' : R' ⟶ S') (r : R' ⟶ R) (h : S' ⟶ S),
        f' ≫ h = r ≫ f → Function.Injective r → Function.Injective h →
        s ⊆ Set.range r → t ⊆ Set.range h →
        ∃ q v, a.Coord f' q v ∧ Phi.map r q = p ∧ (fun i => h (v i)) = u :=
  Points.AccessAPI.coord_finite_supp hc

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
