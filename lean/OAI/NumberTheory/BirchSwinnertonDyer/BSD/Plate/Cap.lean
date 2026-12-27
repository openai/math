module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryBoundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ResolveAPI
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Baire.LocallyCompactRegular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageWindow

/-!
# Compactification for push to a curve
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.QP
open CategoryTheory AlgebraicGeometry Common
open scoped Common.Analytic

variable {k : Type} [Field k] (X : QP k) (r : k →+* ℂ)

public theorem dim_iff_cdim (n : ℕ) :
    X.Dim n ↔ ∀ x, (X.scene r).cdim x = n := by
  refine ⟨fun h => h.cdim, fun h => (X.dim_iff _).mpr ?_⟩
  intro K _ f x
  rw [← X.dimAt_support]
  have : Surjective (X.space.bcProj r) :=
    MorphismProperty.of_isPullback (X.space.isPullback_bc r).flip
      ⟨fun x ↦ ⟨IsLocalRing.closedPoint ℂ,Subsingleton.elim _ x⟩⟩
  obtain ⟨p, hp⟩ := (X.space.bcProj r).surjective (X.space.support x)
  rw [← hp,dimAt_bc]
  let B := X.bc r
  have dense : DenseRange (B.space.support (f := .id ℂ)) := Sch.dense_support
  exact dense.induction_on (p := fun p => B.dimAt p = n) p
    (isClosed_eq B.dimAt_lc.continuous continuous_const)
    (fun y => (B.dimAt_support y).trans ((X.space.scene_cdim r y).symm.trans (h y)))

end BSD.Plate.QP

public section
noncomputable section
namespace BSD.Plate
open Sing CategoryTheory AlgebraicGeometry
open scoped Common.Analytic

variable {k : Type} [Field k] {r : k →+* ℂ}
variable {X Y E L : QP k} {f : X ⟶ E} {e : E.space.pt r} {t : ℕ}

open _root_.Topology Topology Filter

private lemma collapses {X T E : Type} [TopologicalSpace X] [TopologicalSpace T]
    [TopologicalSpace E] [T2Space E] [T2Space T]
    {j : X → T} {g : T → E} {e : E}
    (hj : Continuous j) (d : DenseRange j)
    (hg : Continuous g) (h : Tendsto (g ∘ j) (cocompact X) (𝓝 e))
    (y : T) (hy : y ∉ Set.range j) : g y = e := by
  have : (comap j (𝓝 y)).NeBot := comap_neBot (by
    intro t ht
    obtain ⟨_,h,⟨x,rfl⟩⟩ := mem_closure_iff_nhds.mp (d y) t ht
    exact ⟨x,h⟩)
  refine tendsto_nhds_unique ((hg.tendsto y).comp tendsto_comap) (h.mono_left ?_)
  refine hasBasis_cocompact.ge_iff.mpr fun K hk => ?_
  have hy' : y ∉ j '' K := fun h => hy (Set.image_subset_range _ _ h)
  exact ⟨_,(hk.image hj).isClosed.isOpen_compl.mem_nhds hy',
    fun x hx h => hx ⟨x,h,rfl⟩⟩

/-- The complement of an SNC boundary is analytically dense. -/
theorem Boundary.Complement.dense_pt {D : Boundary X} {j : Y ⟶ X} (h : D.Complement j)
    (r : k →+* ℂ) :
    DenseRange (j.pt r) := by
  have : LocallyCompactSpace (X.space.pt r) := (X.scene r).locallyCompactSpace
  have tX := (X.scene r).t2
  let V (i : D.I) : Set (X.space.pt r) := {x | (D.cut i).Good x}
  refine Dense.mono (s₁ := ⋂ i, V i) (fun x hx => (h.range _).mpr
    (Set.mem_iInter.mp hx)) (dense_iInter_of_isOpen ?_ ?_)
  · intro i
    let a := X.basic_complement (D.cut i) (D.cross.regular i)
    have eq : V i = Set.range ((X.basicι (D.cut i)).hom.app r) := by
      ext x
      exact ((a.range x).trans (single_good ..)).symm
    rw [eq]
    exact ((X.basicι (D.cut i)).hom.isOpenEmbedding_app r).isOpen_range
  · intro i x
    by_contra hx
    let c := D.cut i
    have z : ∀ᶠ y in 𝓝 x, c.Zero y := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      by_contra nz
      exact hy (subset_closure ((c.field y).mpr nz))
    obtain ⟨g,hg⟩ := (D.cross.atPt x).exists_etale_chart
    let fr := c.evalFrame (g.frame i) hg
    have zx := z.self_of_nhds
    obtain ⟨v,hv⟩ := (D.cross.regular i).diff_surjective zx (fr.coord.symm 1)
    let u := c.equation (g.frame i)
    have e : g.A.coord u =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [z,g.A.eventually_contains hg] with y zy hy
      exact (c.zero_coord _ hy).mp zy
    have dx := (X.space.scene r).dv_congr e
    rw [Stage.dv_const,g.A.dv_coord hg] at dx
    exact one_ne_zero <| calc
      (1 : ℂ) = fr.coord (zx.diff v) := by rw [hv,LinearEquiv.apply_symm_apply]
      _ = g.A.dcoord hg u v := zx.diff_dcoord ..
      _ = 0 := LinearMap.congr_fun dx v

/-- A map feeding to a projective curve extends to a smooth projective
compactification carrying boundary to the marked point. -/
theorem Scene.Feeds.exists_compactification
    (h : (X.scene r).Feeds (E.scene r) t e (f.pt r)) (he : E.Proj) :
    ∃ (B : QP k) (D : Boundary B) (j : X ⟶ B) (g : B ⟶ E),
      B.Proj ∧ B.Dim (t+1) ∧ D.Complement j ∧ j ≫ g = f ∧
      ∀ x : B.space.pt r, x ∉ Set.range (j.pt r) → g.pt r x = e := by
  have : CharZero k := ⟨fun _ _ eq => Nat.cast_injective (R := ℂ)
    (by rw [← map_natCast r, ← map_natCast r,eq])⟩
  obtain ⟨B,hb,D,j,c,G⟩ := X.exists_snc (fun _ : Unit => f) (fun _ => he)
  obtain ⟨g,hg⟩ := G ()
  subst f
  have := c.isOpen
  have tB := (B.scene r).t2
  have tE := (E.scene r).t2
  have d : DenseRange (j.pt r) := c.dense_pt r
  refine ⟨B,D,j,g,hb,(B.dim_iff_cdim r _).mpr (fun y => ?_),c,rfl,
    collapses (j.hom.continuous_app r) d (g.hom.continuous_app r) h.tends⟩
  exact d.induction_on (p := fun y => (B.scene r).cdim y = t+1) y
    (isClosed_eq (continuous_iff_continuousAt.mpr fun z =>
      tendsto_const_nhds.congr' (EventuallyEq.symm ((B.scene r).eventually_cdim z))) continuous_const)
    (fun x => (B.space.scene_cdim ..).trans ((j.rank_etale x).trans
      ((X.space.scene_cdim ..).symm.trans (h.source x))))

end BSD.Plate

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
