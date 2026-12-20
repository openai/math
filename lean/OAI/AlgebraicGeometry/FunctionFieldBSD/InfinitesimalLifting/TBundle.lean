module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Bundle
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-! # Tangent bundle -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function Filter Topology
open _root_.AlgebraicGeometry.Scheme Hom

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {X Y S T : Scheme.{0}}

def Tan (f : X ⟶ S) : Bundle X where
  fiber := f.Tangent
  map := f.tangentMap
  map_id := tangentMap_id
  map_map := tangentMap_tangentMap

def diff (a : X ⟶ Y) (b : S ⟶ T) {f : X ⟶ S} {g : Y ⟶ T}
    (h : a ≫ g = f ≫ b) : (Tan f).Hom ((Tan g).pull a) where
  app _ := dPt a b h rfl
  natural _ _ _ := dPt_tangentMap a b h rfl rfl _ _ _

lemma diffIso {a : X ⟶ Y} {b : S ⟶ T} {f : X ⟶ S} {g : Y ⟶ T}
    (h : IsPullback a f g b) : (diff a b h.w).IsIso :=
  fun _ => bijective_dPt_of_isPullback h rfl

instance (f : X ⟶ S) [Smooth f] : Bundle.Framed (Tan f) where
  frames x := by
    obtain ⟨z, r, c⟩ := (f.smoothAt x).exists_chart_raw
    obtain ⟨U, hu, op, hx⟩ := mem_nhds_iff.mp ((c.eventually z r).and
      (eventually_all.mpr fun i => (r i).eventually))
    exact ⟨⟨U, op⟩, hx, Fin _, inferInstance, ⟨{
      coord y _ := f.tangentEval y (fun i => z i y.support)
      bij y hy := (hu hy).1.bijective_tangentEval
      natural hy _ φ e m i := tangentMap_raw_of_reg φ e m (z i) ((hu hy).2 i)
    }⟩⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
