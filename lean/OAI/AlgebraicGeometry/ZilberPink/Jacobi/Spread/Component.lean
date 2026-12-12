module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Spread.Cover
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.LocalFamily
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize

/-!

Given a finite étale cover over a model and a complex point,
refine by a model whose complex points see just the component.
Use the open-closed component argument as in
`OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Chen.EtCompare`.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Model
open OAI.NumberTheory.Transcendence Spread Filter _root_.AlgebraicGeometry CategoryTheory Fieldlet

variable {k : Fieldlet} {X : SchFT qbar}

lemma connected_component [Smooth X.π] (z : X.pt pinTop) :
    ∃ (Y : SchFT qbar) (f : Y ⟶ X) (y : Y.pt pinTop),
      PathConnectedSpace (Y.pt pinTop) ∧ IsFinite f.hom ∧ Etale f.hom ∧ f.pt y = z := by
  have hc := X.π.isClopen_component_of_smooth
    (irreducibleComponent_mem_irreducibleComponents z.val.support)
  let U : X.X.Opens := ⟨_, hc.isOpen⟩
  let i := X.openImm U
  have : IsClosedImmersion i.hom :=
    .of_isPreimmersion _ (by change IsClosed (Set.range U.ι); rw [U.range_ι]; exact hc.isClosed)
  have : ConnectedSpace (X.openSub U).X :=
    isConnected_iff_connectedSpace.mp isIrreducible_irreducibleComponent.isConnected
  have := ((X.openSub U).connected_complex_pt_iff pinTop).mpr inferInstance
  have : Smooth (X.openSub U).π := by rw [← i.over]; infer_instance
  have := Analytic.CManifold.slc ((X.openSub U).pt pinTop)
  obtain ⟨u,hu⟩ := (SFT.mem_range_openImm U z).mpr mem_irreducibleComponent
  exact ⟨_,i,u,.of_locallyPathConnectedSpace,inferInstance,inferInstance,hu⟩

variable (M : Model X k) [Smooth X.π]

/-- A geometrically connected refinement of a finite étale cover,
lifting a given point. The refinement lives over some number field,
with map to the original cover as schemes and a compatible map over
qbar into X. -/
public lemma refine_component
    {Z : Scheme.{0}} (g : Z ⟶ M.V.X) [IsFinite g] [Etale g]
    {x : X.pt pinTop} {z : Z.pt ℂ} (e : g.pt z = M.ar x) :
    ∃ (l : Fieldlet) (Y : SchFT qbar) (N : Model Y l)
      (h : N.V.X ⟶ Z) (f : Y ⟶ X) (y : Y.pt pinTop),
      IsFinite h ∧ Etale h ∧ PathConnectedSpace (Y.pt pinTop) ∧
      h.pt (N.ar y) = z ∧
      ∀ u : Y.pt pinTop, g.pt (h.pt (N.ar u)) = M.ar (f.pt u) := by
  have : IsSFT g := .mk
  let W : SchFT k.E := ⟨Z,g ≫ M.V.π⟩
  let V := W.baseChange k.top
  let P : Model V k := ⟨W,W.cart k.top⟩
  let g' : W ⟶ M.V := ⟨g,rfl⟩
  let a := P.cart.liftMap M.cart g'
  have ha : P.cart.Comm M.cart a g' := P.cart.comm_liftMap _ _
  have : Etale a.hom := MorphismProperty.of_isPullback
    (P := @Etale) ha.pb (show Etale g from inferInstance)
  have : Smooth V.π := by rw [← a.over]; infer_instance
  have over : W.π.pt z = k.pin := by
    change (g ≫ _).pt z = _
    rw [Scheme.pt.pt_comp, e, ar_over]
  obtain ⟨w,hw⟩ := P.mem_range_ar.mpr over
  obtain ⟨Y,b,y,conn,_,_,hy⟩ := connected_component w
  obtain ⟨l,N,h,fin,et,eq⟩ := P.cover b
  refine ⟨l,Y,N,h,b ≫ a,y,fin,et,conn, ?_,fun u => ?_⟩
  · rw [eq y,hy,hw]
  · change g'.hom.pt _ = _
    rw [eq u, P.ar_comm ha, SFT.pt_comp]

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Model
