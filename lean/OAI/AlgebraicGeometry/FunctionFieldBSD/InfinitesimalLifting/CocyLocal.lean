module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Cocy
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Function
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

/-! # Extending trivializations from local points -/

public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence Spread

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{0}} {K R S : Type} [CommRing K] [CommRing R] [CommRing S]

/-- Variant of OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.exists_fg_lift. -/
lemma noeth_pt [IsNoetherianRing K] (f : X ⟶ Sp K) [LocallyOfFiniteType f] (x : X.pt R) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A) (y : X.pt A) (φ : A →+* R),
      y.map φ = x := by
  classical
  let := (Sp.pre (x.hom ≫ f)).toAlgebra
  let A (i : Finset R) := Algebra.adjoin K (i : Set R)
  have h := (RingTower.fg K R).spec.descends_map (WithTop.coe_ne_top (a := (∅ : Finset R))) f
    (Sp.map (algebraMap K (A ∅))) x.hom (by
      change _ = Sp.map (A ∅).val.toRingHom ≫ _
      rw [← Sp.map_comp]
      exact (Sp.map_pre (x.hom ≫ f)).symm)
  obtain ⟨i,_,g,e,_⟩ := (tendsto_coe_stages.eventually h).exists
  have : Algebra.FiniteType K (A i) := .adjoin_of_finite i.finite_toSet
  exact ⟨A i,_,Algebra.FiniteType.isNoetherianRing K _,⟨g⟩,(A i).val.toRingHom,pt.ext e⟩

namespace Cocy

lemma local_ext {r s : R}
    (h : ∀ {A : Type} [CommRing A] [IsLocalRing A] (φ : R →+* A), φ r = φ s) :
    r = s :=
  Sp.raw_injective (funext fun y => h ((Sp R).ptOs y).toRingHom)

variable (c : X.Cocy)
  (u : ∀ {A : Type} [CommRing A] [IsLocalRing A], X.pt A → A)
  (nat : ∀ {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (x : X.pt A) (φ : A →+* B), u (x.map φ) = φ (u x) + c.val x φ)
include nat

private def OK (x : X.pt R) (r : R) : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] (φ : R →+* A),
    u (x.map φ) = φ r + c.val x φ

omit nat in
private lemma map {x : X.pt R} {r : R} (h : OK c u x r) (φ : R →+* S) :
    OK c u (x.map φ) (φ r + c.val x φ) := by
  intro A _ _ ψ
  rw [pt.map_map,h,comp,RingHom.comp_apply,map_add,add_assoc]

private lemma noeth [IsNoetherianRing R] (x : X.pt R) : ∃ r, OK c u x r := by
  obtain ⟨a,h⟩ := exists_section_of_local (X := Sp R)
    (fun p => u (x.map p.toRingHom) - c.val x p.toRingHom) (by
      intros
      rw [Sp.toRingHom_map,comp, ← pt.map_map,nat,map_sub]
      abel)
  let p := Sp.pt (RingHom.id R)
  refine ⟨p.readO a,?_⟩
  intro A _ _ φ
  have e := h (p.map φ)
  rw [Sp.toRingHom_map,Sp.toRingHom_pt,RingHom.comp_id,pt.readO_map] at e
  exact sub_eq_iff_eq_add.mp e

lemma extend_local [IsNoetherianRing K] (f : X ⟶ Sp K) [LocallyOfFiniteType f] :
    ∃ t : c.Triv, ∀ {A : Type} [CommRing A] [IsLocalRing A] (x : X.pt A), t.val x = u x := by
  have h {R : Type} [CommRing R] (x : X.pt R) : ∃ r, OK c u x r := by
    obtain ⟨A,_,_,y,φ,rfl⟩ := noeth_pt f x
    obtain ⟨a,ha⟩ := noeth c u nat y
    exact ⟨_,map c u ha φ⟩
  choose t ht using @h
  exact ⟨⟨t,fun x φ => local_ext (fun ψ => add_right_cancel
    ((ht _ ψ).symm.trans (map c u (ht x) φ ψ)))⟩, fun x => by
      simpa using (ht x (.id _)).symm⟩

end Cocy
end AlgebraicGeometry.Scheme
