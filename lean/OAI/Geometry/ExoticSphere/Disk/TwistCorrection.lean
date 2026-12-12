import OAI.Geometry.ExoticSphere.Disk.StrandExchange
import OAI.Geometry.Skein.FramedCurve.Reframing

/-!
In a tubular chart, a framed coil supplies the correction for reversing a closed strand.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Barrel
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve

open Manifold.Surface

namespace StrandExchange

open Classical in
private def verticalFrame (v : Skein.Euclidean 2) : Frame SolidTorusChart :=
  fun x => if x.2 = v then .snd ℝ _ _ else 0

private lemma support (v : Skein.Euclidean 2) :
    TangleCategory.support (verticalFrame v) = range (fun t => (t, v)) := by
  have e : ContinuousLinearMap.snd ℝ (ModelSpace smoothCircle) (Skein.Euclidean 2) ≠ 0 :=
    fun h => firstAxis_ne (DFunLike.congr_fun h (0, firstUnit))
  ext ⟨x, y⟩
  simp [TangleCategory.support, verticalFrame]
  exact ⟨fun h => ⟨x, Prod.ext rfl h.1.symm⟩, fun ⟨_, p⟩ => ⟨congrArg Prod.snd p.symm, e⟩⟩

private lemma tidy (v : Skein.Euclidean 2) : CompactFraming SolidTorusChart (verticalFrame v) := by
  refine ⟨fun x => ?_, by
    rw [StrandExchange.support]
    exact isCompact_range ((continuous_id (X := Circle)).prodMk continuous_const)⟩
  have s := smoothAt_snd (A := smoothCircle) (B := TangleCategory.Euclidean 2) (z := x)
  refine ⟨_, s.sub (smoothAt_const v), Eventually.of_forall fun y => ?_⟩
  rw [StrandExchange.support]
  constructor
  · rw [sub_eq_zero]
    exact ⟨fun h => ⟨_, Prod.ext rfl h.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩
  · rintro ⟨_, rfl⟩
    rw [verticalFrame, ite_eq_left rfl]
    refine ⟨fun z => ⟨(0, z), rfl⟩, (smoothAt_snd.d_sub (smoothAt_const v)).trans ?_⟩
    erw [d_snd, d_const, sub_zero]
    rfl

variable {X : Manifold.Collars.OrientedManifold 3}

lemma exists_positive_coil (P : Manifold.Collars.OrientedEmbedding orientedSolidTorus X)
    (v : Skein.Euclidean 2) :
    ∃ w, CompactFraming X.toOpenManifold w ∧ ParallelFraming P.f v true w := by
  have k := PushesFrame.canonical P (verticalFrame v)
  have e t : pullFrame SolidTorusChart P.f (pushFrame P (verticalFrame v)) (t, v) = .snd ℝ _ _ := by
    erw [k.back', verticalFrame, ite_eq_left rfl]
  refine ⟨_, k.compactFraming (tidy v), ?_, ?_, ?_⟩
  · rw [k.supp_eq]
    erw [StrandExchange.support, ← range_comp]
    rfl
  · intro t u; rw [e]; rfl
  · intro t u; rw [e]; rfl

private lemma neg {P : SolidTorusChart.X → X.X} {v} {w}
    (h : ParallelFraming P v true w) : ParallelFraming P v false (reverse w) := by
  refine ⟨(supp_reverse _).trans h.support, ?_, ?_⟩
  · intro t u; rw [← reverse_back,reverse_apply,flip_fst,h.first]
  · intro t u; rw [← reverse_back, reverse_apply, flip_snd, h.second]; rfl

lemma correction (z : ColoredLink X.toOpenManifold) {f}
    (c : OrientedLoop X.orientation z.blue f) :
    ∃ D, ∃ (m n s : ColoredLink X.toOpenManifold), ∃ d e,
      StrandExchange X.orientation D 0 (1/2) m n s ∧
      z = n.union s d ∧ (m.union s e).blue = revertAlong z.blue f := by
  have a := c.wedge z.compactFramingBlue
  let s : ColoredLink X.toOpenManifold :=
    ⟨_, _, z.compactFramingBlue.restrictFrame a.compl, z.compactFramingRed,
      by rw [restrictFrame_supp]; exact z.disjointSupports.mono_left inter_subset_left⟩
  let w := restrictFrame z.blue (range f)
  have tw := z.compactFramingBlue.restrictFrame a
  have sw : TangleCategory.support w = range f := c.restrictFrame_supp
  let n := ColoredLink.blueLink w tw
  have h : Disjoint n.s s.s := by
    rw [ColoredLink.blueLink_s]
    exact (restrictFrame_disjoint ..).union_right
      (z.disjointSupports.mono_left (by rw [restrictFrame_supp]; exact inter_subset_left))
  have cl := (s.compactFramingBlue.compact.union s.compactFramingRed.compact).isClosed
  have cw : OrientedLoop X.orientation w f := c.frame (piecewiseFrame_in _ _ _).symm
  obtain ⟨P, k, t, u⟩ := cw.place_solidTorus tw (cl.isOpen_compl.mem_nhdsSet.mpr (by
    rw [← sw]
    rw [ColoredLink.blueLink_s] at h
    exact fun _ x => Set.disjoint_left.mp h x))
  have q : ParallelFraming P.f (coilPlane 0) true w := by
    rw [show coilPlane 0 = 0 from map_zero zip2]
    exact ⟨by rw [sw,funext t],
      fun _ _ => by rw [u]; rfl, fun _ _ => by rw [u]; rfl⟩

  obtain ⟨v, tv, r⟩ := exists_positive_coil P (coilPlane (1/2))
  let m : ColoredLink X.toOpenManifold :=
    ⟨reverse w, v, tw.reverse, tv, by
      rw [supp_reverse, q.support, r.support]
      apply Set.disjoint_left.mpr
      rintro _ ⟨_, rfl⟩ ⟨_, b⟩
      have := congrArg Prod.snd (P.inj b)
      have := congrArg Prod.snd (zip2.injective this)
      norm_num at this⟩
  have l : Disjoint m.s s.s := by
    show Disjoint (TangleCategory.support (reverse w) ∪ TangleCategory.support v) _
    rw [supp_reverse, q.support, r.support]
    exact Set.disjoint_left.mpr (by
      rintro _ (⟨_,rfl⟩|⟨_,rfl⟩) <;> exact k (mem_range_self _))
  refine ⟨P.f, m, n, s, h, l,
    ⟨fun _ _ => P.preservesOrientation.pointwise _,P.inj.injOn,by norm_num,by norm_num,by norm_num,
      Set.disjoint_right.mpr (by rintro _ ⟨_, _, rfl⟩; exact k (mem_range_self _)),
      neg q, r, q, rfl⟩,
    ColoredLink.ext (restrictFrame_sum ..).symm (zero_add _).symm, ?_⟩
  change reverse (restrictFrame _ _) + restrictFrame _ _ = piecewiseFrame _ _ _
  rw [restrictFrame_reverse, restrictFrame_piecewiseFrame]

end StrandExchange

lemma bare_strandExchange {M : OpenManifold 3} {o : Orientation.Field M} {m n : ColoredLink M}
    (h : ColoredLink.Cancel o m n) :
    ∃ D, StrandExchange o D (-(1/2)) (1/2) m n (ColoredLink.empty M) := by
  have plus : coilPlane (1/2) = EuclideanSpace.single 1 (1/2) := by
    ext i; fin_cases i <;> simp [coilPlane, zip2_fst, zip2_snd]
  have minus : coilPlane (-(1/2)) = -coilPlane (1/2) := by
    rw [coilPlane, coilPlane, ← map_neg]
    simp
  obtain ⟨D, p, i, x, y, z, k⟩ := h
  exact ⟨D,p,i,by norm_num,by norm_num,by norm_num,
    by simp [ColoredLink.empty,ColoredLink.blueLink_s, TangleCategory.support],
    by rw [minus,plus]; exact x,
    by rw [plus]; exact y,
    by rw [minus,plus]; exact z,k⟩

end Disk.Barrel

end

end OAI.Geometry.ExoticSphere
