module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.MixedTate.AV.Translate
import OAI.NumberTheory.Transcendence.MixedTate.AV.LieMap
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# A smooth closed subgroup scheme accounting for the tangent space

Lifting local coordinates and testing their unramifiedness.
-/

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

variable {k K : Type} [Field k] [Field K]

open Scheme.Hom

lemma etale_closed {X Y S : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
    [LocallyOfFinitePresentation i]
    (f : X ⟶ S) (g : Y ⟶ S) [LocallyOfFinitePresentation g] (e : i ≫ g = f)
    (x : X.pt K) (hx : f.SmoothAt x.support)
    (d : Module.finrank K (g.Tangent (i.pt x)) ≤ Module.finrank K (f.Tangent x)) :
    i.EtaleAt x.support := by
  obtain ⟨z,hz⟩ := hx.exists_chart
  choose w hw using fun j => (show Function.Surjective (i.mapOs x.support)
    from i.stalkMap_surjective _) (z j)
  rw [← show i.mapOs x.support ∘ w = z from funext hw] at hz
  have s : Function.Surjective (g.tangentEval (i.pt x) w) := by
    intro t
    obtain ⟨v,rfl⟩ := hz.coord.surjective_tangentEval t
    exact ⟨i.relD e rfl v,rfl⟩
  have un : (g.mapOs (i.pt x).support).UnramCoord w := by
    apply (RingHom.unramCoord_iff_injective_evalPi (g.fpAt _).essFiniteType (i.pt x).evalOs).mpr
    change Function.Injective (g.tangentEval (i.pt x) w)
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr s
    refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_surjective s)
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact d.trans_eq hx.finrank_tangent
  subst f
  have h := hz.formal
  rw [comp_mapOs] at h
  exact ⟨i.fpAt _,h.formallyEtale_of_comp un⟩

lemma dim_tangent (A : AGp (Sp k)) (x : A.alg.X.pt K) :
    Module.finrank K (A.alg.π.Tangent x) = A.dim :=
  (translate (⟨x,rfl⟩ : A.pt (A.alg.π.pt x))).symm.finrank_eq.trans (A.finrank_lie_eq _)

public lemma isIso_closed {A B : AGp (Sp k)} (i : A ⟶ B)
    (h : IsClosedImmersion i.alg.hom)
    (a : Smooth A.alg.π) (b : GeometricallyConnected B.alg.π) (d : B.dim ≤ A.dim) :
    IsIso i.alg.hom := by
  have := LocallyOfFiniteType.isLocallyNoetherian B.alg.π
  have : Etale i.alg.hom := etale_iff_forall_etaleAt.mpr fun x => by
    rw [← show (A.alg.X.ptRes x).support = x by simp]
    exact etale_closed _ _ _ i.alg.over _ (A.alg.π.smoothAt _) (by rw [dim_tangent,dim_tangent]; exact d)
  have := GeometricallyConnected.connectedSpace_of_subsingleton B.alg.π
  have cl : IsClopen (Set.range i.alg.hom) :=
    ⟨i.alg.hom.isClosedEmbedding.isClosed_range,i.alg.hom.isOpenMap.isOpen_range⟩
  have : Nonempty A.alg.X := ⟨A.zeroHom.hom default⟩
  have : Surjective i.alg.hom := ⟨Set.range_eq_univ.mp (cl.eq_univ (Set.range_nonempty _))⟩
  exact Flat.isIso_of_surjective_of_mono _

end OAI.NumberTheory.Transcendence.AGp
