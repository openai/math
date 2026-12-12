module

public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-!
# Codimension at generic points of fibers
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set

open IsLocalRing

private lemma dim_aux {R S : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f]
    (h : ∀ p : PrimeSpectrum S,
      p.asIdeal.comap f = maximalIdeal R → p = closedPoint S) :
    ringKrullDim S ≤ ringKrullDim R := by
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim,
    WithBot.coe_le_coe, Ideal.height_le_iff_exists_minimalPrimes]
  obtain ⟨I,min,size⟩ :=
    ((maximalIdeal R).height_le_iff_exists_minimalPrimes _).mp le_rfl
  refine ⟨I.map f, ⟨⟨inferInstance, Ideal.map_le_iff_le_comap.mpr
    (by rw [maximalIdeal_comap]; exact min.1.2)⟩,?_⟩,
    (Ideal.spanRank_map_le f I).trans size⟩
  rintro p ⟨hp,k⟩ l
  have l' : p.comap f ≤ maximalIdeal R := by
    rw [← maximalIdeal_comap f]
    exact Ideal.comap_mono l
  have e := h ⟨p,hp⟩ (l'.antisymm (min.2
    ⟨inferInstance,Ideal.map_le_iff_le_comap.mp k⟩ l'))
  exact (congrArg PrimeSpectrum.asIdeal e).ge

lemma coheight_le_of_fiber {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) (x : X)
    (h : ∀ x', x ≤ x' → f x' = f x → x' = x) :
    Order.coheight x ≤ Order.coheight (f x) := by
  rw [← WithBot.coe_le_coe, ← ringKrullDim_stalk_eq_coheight,
    ← ringKrullDim_stalk_eq_coheight]
  apply dim_aux (f.stalkMap x).hom
  intro p hp
  apply (X.fromSpecStalk x).isEmbedding.injective
  rw [Scheme.fromSpecStalk_closedPoint]
  apply h _ (Scheme.range_fromSpecStalk.le (mem_range_self p))
  change (X.fromSpecStalk x ≫ f) p = f x
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
  change Y.fromSpecStalk (f x) (Spec.map (f.stalkMap x) p) = f x
  have e : Spec.map (f.stalkMap x) p = closedPoint _ := PrimeSpectrum.ext hp
  rw [e, Scheme.fromSpecStalk_closedPoint]

end OAI.AlgebraicGeometry.ZilberPink.AG
