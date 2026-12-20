module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Base
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square

/-!
# Smoothness of vertical points

At a DVR point of ramification index one on a smooth total space over k,
its map to the curve is smooth: the base parameter is still a coordinate.
-/

open _root_.AlgebraicGeometry CategoryTheory IsLocalRing

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


@[expose] public def MaximalExact {X : Scheme.{0}} {R : Type} [CommRing R] [IsLocalRing R]
    (s : X.pt R) : Prop :=
  (maximalIdeal _).map s.evalOs = maximalIdeal R

variable {X : Scheme.{0}} {R : Type} [CommRing R]

section localRing
variable [IsLocalRing R]

public lemma maximalExact_of_ptOs (x : X) (φ : X.Os x →+* R)
    (h : (maximalIdeal _).map φ = maximalIdeal R) :
    MaximalExact ((X.ptOs x).map φ) := by
  have : IsLocalHom φ := by
    refine ⟨fun a ha => by_contradiction fun h' => ?_⟩
    exact Ideal.map_le_iff_le_comap.mp h.le (show a ∈ maximalIdeal _ from h') ha
  suffices ∀ (s : X.pt R) (z : X) (e : s.support = z),
      (maximalIdeal _).map (s.evalOs' z e) = maximalIdeal R → MaximalExact s by
    apply this _ x (by rw [Scheme.pt.support_map, Scheme.pt.support_ptOs])
    rwa [Scheme.pt.evalOs'_ptOs_map]
  rintro s _ rfl
  exact id

end localRing

private lemma coord {k : Type} [Field k] [PerfectField k]
    (p : X ⟶ Sp k) (x : X) (hp : p.SmoothAt x) (t : X.Os x) (ht : t ∈ maximalIdeal _)
    [IsLocalRing R] (φ : X.Os x →+* R) [IsLocalHom φ]
    (h : φ t ∉ maximalIdeal R ^ 2) :
    p.Coord x (fun _ : Unit => t) := by
  apply (hp.coord_iff_jet (fun _ : Unit => ⟨t, ht⟩)).mpr
  rw [linearIndependent_unique_iff]
  intro e
  apply h
  have z : t ∈ maximalIdeal _ ^ 2 := (Ideal.toCotangent_eq_zero _ (⟨t, ht⟩)).mp e
  have hz := Ideal.mem_map_of_mem φ z
  rw [Ideal.map_pow] at hz
  exact Ideal.pow_right_mono (map_maximalIdeal_le φ) 2 hz

public lemma smoothVertical (B : Base) (p : X ⟶ B.X)
    [IsDomain R] [IsDiscreteValuationRing R]
    (x : X.pt R) (he : MaximalExact (p.pt x))
    (hp : (p ≫ B.π).SmoothAt x.support) :
    p.SmoothAt x.support := by
  let φ := x.evalOs.comp (p.mapOs x.support)
  have hφ : (maximalIdeal _).map φ = maximalIdeal R := by
    rwa [MaximalExact, Scheme.pt.evalOs_pt] at he
  obtain ⟨t,ht,h⟩ : ∃ t ∈ maximalIdeal _, φ t ∉ maximalIdeal R ^ 2 := by
    by_contra! h
    apply ((maximalIdeal_sq_lt_maximalIdeal R).mpr
      (IsDiscreteValuationRing.not_isField _)).not_ge
    exact hφ.ge.trans (Ideal.map_le_iff_le_comap.mpr h)
  have c := (coord B.π _ (B.π.smoothAt _) t ht φ h).chart (by simp [B.rdim])
  refine Scheme.Hom.Coord.smoothAt_of_comp ?_ c
  exact coord _ x.support hp _
    (Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le (p.mapOs x.support)) ht)
    x.evalOs h

end OAI.AlgebraicGeometry.FunctionFieldBSD
