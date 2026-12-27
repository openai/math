module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.CodimLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Divisor

/-!
# Codimension one to a regular cut
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}


namespace QP

open Resolve Sch

variable {i : X ⟶ Y}


lemma Hom.Equations.ideal {J : Type} {A : Y.space.AffChart} {t : J → A.S}
    (h : i.Equations A t) {I : Idl Y.space} (d : Defines I i.hom) :
    I.val A.pt = Ideal.span (Set.range t) := by
  apply d.equations
  intro _ _ j
  rw [h _ (A.contains_map_pt j rfl), Ideal.span_le, Set.range_subset_iff]
  simp [A.coord_map A.contains_pt]

namespace ClosedCodim

lemma cart (h : ClosedCodim i 1) {I : Idl Y.space} (d : Defines I i.hom)
    (p : Y.space.scheme.left) :
    ∃ A : Y.space.AffChart, p ∈ A.opens ∧ Cart (I.val A.pt) := by
  have := h.closed
  by_cases hp : p ∈ Set.range i.hom.scheme.left
  · obtain ⟨q,rfl⟩ := hp
    obtain ⟨_,_,_,x,rfl⟩ := exists_support_field q
    obtain ⟨A,t,n,u,hx,-,he,het⟩ := i.exists_equations x (V := ⊤) True.intro (h.rank x)
    refine ⟨A,by rwa [A.contains_iff,support_app] at hx,t 0,?_,?_⟩
    · rw [he.ideal d, Set.range_unique]; rfl
    · let P := MvPolynomial (Fin 1 ⊕ Fin n) R
      let j : P →+* A.S := MvPolynomial.eval₂Hom A.a (Sum.elim t u)
      let := j.toAlgebra
      have : Algebra.Etale P A.S := (A.etale_toAffine_iff _).mp het
      have e : algebraMap P A.S (MvPolynomial.X (.inl 0)) = t 0 := MvPolynomial.eval₂Hom_X' ..
      rw [← e, ← isLeftRegular_iff_isRegular]
      exact IsSMulRegular.of_flat MvPolynomial.isRegular_X.left

  · obtain ⟨A,hp,le⟩ := exists_affChart_le
      (V := ⟨_,i.hom.scheme.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩)
      (show p ∈ _ from hp)
    refine ⟨A,hp,?_⟩
    suffices I.val A.pt = ⊤ by rw [this]; exact Cart.top
    by_contra ne
    obtain ⟨m,_,hm⟩ := Ideal.exists_le_maximal _ ne
    let := Ideal.Quotient.field m
    let y := Y.space.map (Ideal.Quotient.mk m) rfl A.pt
    have hy : A.contains y := A.contains_map_pt _ _
    have e : I.val y = ⊥ := by
      rw [← I.nat]
      exact bot_unique ((Ideal.map_mono hm).trans (Ideal.map_quotient_self m).le)
    refine le ((A.contains_iff y).mp hy) ?_
    obtain ⟨z,hz⟩ := (d.range y).mpr e
    exact ⟨_,(support_app i.hom z).symm.trans (congrArg _ hz)⟩

lemma cartier (h : ClosedCodim i 1) {I : Idl Y.space} (d : Defines I i.hom) : I.Cartier :=
  Idl.cartier_of_chart (h.cart d)

theorem exists_cut (h : ClosedCodim i 1) :
    ∃ c : Cut Y.space, c.Regular ∧ Cut.CutBy c.single i.hom := by
  have := h.closed
  obtain ⟨I,d⟩ := exists_defines i.hom
  obtain ⟨c,hc⟩ := d.cut (h.cart d)
  exact ⟨c,(codim_one_iff hc).mp h,hc⟩

end ClosedCodim


lemma ClosedCodim.cut_iso (h : ClosedCodim i 1) {c d : Cut Y.space}
    (hc : Cut.CutBy c.single i.hom) (hd : Cut.CutBy d.single i.hom) :
    Nonempty (c.Iso d) :=
  Resolve.cut_iso (h.cartier (defines_one.mpr hc))
    ((defines_one.mpr hc).unique (defines_one.mpr hd))

lemma cartier_of_regular {c : Cut X.space} (h : c.Regular) :
    (sign c.s).Cartier :=
  (zero_codim X c h).cartier (defines_zero c)

open MvPolynomial

theorem ClosedCodim.affine_equation {Z : QP k} {J : Type} [Finite J]
    {j : Z ⟶ affine k J} (h : ClosedCodim j 1) :
    ∃ P : MvPolynomial J k, ∀ {S} [CommRing S] {a : k →+* S} (y : (affine k J).space.pt a),
      y ∈ Set.range (j.hom.app a) ↔ eval₂Hom a y P = 0 := by
  obtain ⟨c,-,hc⟩ := h.exists_cut
  let x : (affine k J).space.pt (C (σ := J)) := MvPolynomial.X
  let M := c.L.fiber x
  obtain ⟨l⟩ := Module.Invertible.free_iff_linearEquiv.mp
    (inferInstance : Module.Free (MvPolynomial J k) M)
  let d := LineMod.Frame.ofEquiv l.symm
  refine ⟨d.coord (c.s.app x),?_⟩
  intro S _ a y
  have w := eval₂Hom_comp_C a y
  have e : (affine k J).space.map (eval₂Hom a y) w x = y :=
    funext fun _ => eval₂Hom_X' ..
  rw [hc.range, (c.L.map _ w e).coord d, c.s.naturality _ w e,
    map_eq_zero_iff _ (LinearEquiv.injective _)]
  exact ⟨fun h => h (),fun h _ => h⟩

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
