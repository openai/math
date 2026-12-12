module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.Data
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Paths

/-!
# Lift markings
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)

open _root_.AlgebraicGeometry

section
omit [DomainLaws] [PureDomainLaws]

variable {D X : Type} [TopologicalSpace D] [Var X]
    {π : D → X} {H : Hall} {j : H.Pt → X}

lemma moor (hc : IsCoveringMap π) (hs : Function.Surjective π)
    (hj : OpenImm j) : ∃ f : C(H.Mark,D), ∀ a, π (f a) = j (H.loc a) := by
  obtain ⟨d,e⟩ := hs (j (H.loc H.zero))
  obtain ⟨f,⟨-,hf⟩,-⟩ := hc.existsUnique_continuousMap_lifts
    ⟨_,hj.morph.continuous.comp H.loc.continuous⟩ _ _ e
  exact ⟨_,congrFun hf⟩

lemma reach [Smooth (model X).π] [PathConnectedSpace D] (hc : IsCoveringMap π)
    (hj : OpenImm j)
    (f : C(H.Mark,D)) (hf : ∀ a, π (f a) = j (H.loc a))
    (d x) (hx : π d = j x) :
    ∃ a, H.loc a = x ∧ f a = d := by
  have m : f H.zero ∈ π ⁻¹' range j := ⟨_,(hf _).symm⟩
  obtain ⟨p,hp⟩ := (hj.zo_range.path_cover hc ⟨_,m⟩).joinedIn _ m _
    (show d ∈ π ⁻¹' range j from ⟨x,hx.symm⟩)
  choose q h using hp
  have c : Continuous q :=
    hj.isOpenEmbedding.isEmbedding.continuous_iff.mpr
      ((hc.continuous.comp p.continuous).congr (fun t => (h t).symm))
  have z : q 0 = H.loc H.zero := hj.isOpenEmbedding.injective (by rw [h,p.source,hf])
  let l := H.covering.liftPath ⟨q,c⟩ H.zero z

  have hl (i) : H.loc (l i) = q i :=
    congrFun (H.covering.liftPath_lifts ..) i
  have e := hc.eq_of_comp_eq (f.continuous.comp l.continuous) p.continuous
    (funext fun i => show π (f (l i)) = _ by rw [hf,hl,h]; rfl)
    0 ((congrArg f (H.covering.liftPath_zero ..)).trans p.source.symm)
  exact ⟨_,hj.isOpenEmbedding.injective (by rw [hl,h,p.target,hx]),(congrFun e 1).trans p.target⟩

end

variable {E sng k}

namespace Scene
variable (r : Scene E sng k)

def mast := (moor (DomainLaws.cover sng.crisp s) (DomainLaws.proj_surj _ _ _) r.op).choose

lemma mast_loc (a) : sng.π (r.mast a) = r.j (r.X.H.loc a) :=
  (moor (DomainLaws.cover sng.crisp s) (DomainLaws.proj_surj _ _ _) r.op).choose_spec a

lemma mast_deck (x : r.X.H.Mark) {g} (m : g ∈ sng.Γ) :
    ∃ y, r.X.H.loc x = r.X.H.loc y ∧ J.act g (r.mast x) = r.mast y := by
  have := DomainLaws.smooth sng.crisp s
  have e : sng.π (r.mast x) = sng.π (J.act g (r.mast x)) :=
    (DomainLaws.proj_fiber ..).mpr ⟨_,m,rfl⟩
  have := DomainLaws.manifold J
  have := CManifold.slc J.dom
  -- As WarmSeat PointedDomain.connected
  have : ConnectedSpace J.dom := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have : PathConnectedSpace J.dom := .of_locallyPathConnectedSpace
  obtain ⟨y,a,b⟩ := reach (DomainLaws.cover sng.crisp s) r.op r.mast r.mast_loc _ _
    (e.symm.trans (r.mast_loc x))
  exact ⟨_,a.symm,b.symm⟩

abbrev post (x) := r.spot (r.mast_loc x)

end Scene

variable (L : Leaf E k)

def Leaf.mast := (moor (DomainLaws.cover B.dress.crisp s) (DomainLaws.proj_surj _ _ _) L.ob).choose

lemma Leaf.mast_loc (x) : B.π (L.mast x) = L.big (L.V.H.loc x) :=
  (moor (DomainLaws.cover B.dress.crisp s) (DomainLaws.proj_surj _ _ _) L.ob).choose_spec x

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
