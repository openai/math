module
public import OAI.NumberTheory.EllipticRank.Apex.Hop.Step

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Hop.Cert

variable (C : Cert A)

variable (h : ℝ)

def prism : Prism A where
  G := grouping A
  T := C.tint h
  K := A.Y
  F := C.facet h

lemma fuel (y : A.Y) :
    (C.facet h y).fuel = ∑ᶠ i : C.fiber y, C.a h i.1 := by
  change (∑ _ : Fin 1, ∑ j : (C.chunk y).Lane, C.a h (C.idAt j)) = _
  rw [Fin.sum_univ_one,Works.row]

lemma fuel_sum :
    (∑ᶠ y, (C.facet h y).fuel) =
      (1-4*C.q)*h * ∑ᶠ i, (C.K i).mass := by
  simp_rw [fuel]
  rw [mul_finsum,← finsum_comp_equiv (Equiv.sigmaFiberEquiv C.y)]
  let := Fintype.ofFinite A.Y
  let := Fintype.ofFinite C.I
  simp only [fiber,finsum_eq_sum_of_fintype,Fintype.sum_sigma]
  rfl

lemma single (y : A.Y) : Subsingleton (C.chunk y).Col :=
  inferInstanceAs (Subsingleton (Fin 1))

variable {C h}

lemma Works.light {r : ℝ} (g : C.Works h) (hr : r ≤ C.claim) : Light A r := by
  refine ⟨C.prism h,g.hue,g.cert.range,fun _ _ _ => Iff.rfl,g.facet_good,?_,?_,?_⟩
  · intros; exact ⟨rfl,rfl⟩
  · intro a b c i j r i' r' j' X Y Z he _ _ _ _ _ _
    refine ⟨zero_add _,fun _ => ?_⟩
    obtain ⟨e,f⟩ := g.cert.diagonal (C.idAt (y := a) j) (C.idAt (y := c) j') b he
    have t : a = c := ((location (y := a) j).symm.trans
      (congrArg _ e)).trans (location j')
    have hb : a = b := (location (y := a) j).symm.trans f
    clear f
    subst b
    subst a
    exact ⟨rfl,rfl,heq_of_eq ((C.single c).allEq i i'),
      heq_of_eq ((C.single c).allEq r r'),
      heq_of_eq ((C.lane c).injective (Subtype.ext e))⟩
  · dsimp [prism,tint]
    rw [fuel_sum]
    have nn : 0 ≤ ∑ᶠ i, (C.K i).mass := finsum_nonneg fun _ => (Sector.mass_pos _).le
    refine (mul_le_mul_of_nonneg_right hr g.pos.le).trans ?_
    rw [claim]
    calc
      _ ≤ (1-1000*C.q)*(1-4*C.q)*Real.log 2 * (∑ᶠ i, (C.K i).mass)*h := by
        have := g.pos
        gcongr
        cash [g.tiny]
      _ = _ := by ring

end Hop.Cert

/-- Scalar facets from Hop. Zero scores work thanks to the diagonal condition. -/
theorem Hop.Activates.light {r : ℝ} (h : Hop.Activates A 1 r) : Light A r := by
  obtain ⟨C,g,h⟩ := h
  obtain ⟨_,w⟩ := g.works
  exact w.light h

end OAI.NumberTheory.EllipticRank.Apex
