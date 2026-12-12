import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.Geometry.Manifold.Gluing.TripleGluing

/-!
Smoothing the normal coordinate change gives a diffeomorphism that agrees with cyclic permutation of
the three pieces outside an arbitrarily small tube around the junction.
-/

namespace OAI.Geometry.Manifold.Gluing.TripleGluing

open Function _root_.Topology Filter TopologicalSpace Set Metric _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology NNReal
noncomputable section

open RadialSmoothing RadialSmoothing.RadialMap Rounding CollarGluing

variable {A B C X Y Z U' : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace U']
  {n : ℕ} {J : OpenManifold n} {a : CollaredManifold A J} {b : CollaredManifold B J}
    {c : CollaredManifold C J}
variable [T2Space A] [T2Space B] [T2Space C] [CompactSpace J.X]
namespace Prism
variable {K W Ξ : Type} [TopologicalSpace W] [TopologicalSpace K] [TopologicalSpace Ξ]
  {L : Corner X a b} {R : Corner Y a c} {N : Corner Z b c} (D : Prism L R N W K Ξ)
variable {K' W' Ξ' : Type} [TopologicalSpace K'] [TopologicalSpace W'] [TopologicalSpace Ξ']
   (E : Prism R.swap N.swap L W' K' Ξ')

def bandDiffeo : bandAtlas.Diffeo realLine where
 toEquiv := bandEquiv
 contMDiff_toFun x := (widen_smooth x.val x.2).contMDiffAt.comp x (IsLocalDiffeomorphAt.contMDiffAt (localDiffeo_val (-1) 1 x))
 contMDiff_invFun _x := SmoothStructure.contMDiffAt_cancel_left (localDiffeo_val (-1) 1 _) Subtype.val_injective (compress_smooth.contDiffAt.contMDiffAt)

set_option backward.isDefEq.respectTransparency false in
lemma plane_id_local : planeAtlas.LocalDiffeo (realLine.prod realLine) id := by
 unfold SmoothStructure.LocalDiffeo

 change IsLocalDiffeomorph 𝓘(ℝ, Plane) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ id
 convert! (show IsLocalDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (@id Plane) from planeAtlas.id_local) using 1
 · exact modelWithCornersSelf_prod.symm
 · exact chartedSpaceSelf_prod

def normalChart (w : J.X × Plane) : Ξ :=
  D.capGluing.tube (D.seam.tube (w.1, bandEquiv.symm w.2.1), bandEquiv.symm w.2.2)

def normalAtlas := (J.atlas.prod planeAtlas)

theorem normalChart_local : (normalAtlas (J := J)).LocalDiffeo D.atlas D.normalChart :=
 SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod J.atlas.id_local
     (SmoothStructure.LocalDiffeo.comp plane_id_local (SmoothStructure.LocalDiffeo.prod
         bandDiffeo.symm.isLocalDiffeomorph bandDiffeo.symm.isLocalDiffeomorph)))
  (SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodAssoc J.atlas bandAtlas
        bandAtlas).symm.isLocalDiffeomorph (SmoothStructure.LocalDiffeo.comp
        (SmoothStructure.LocalDiffeo.prod D.smooth_boundary.tube_local bandAtlas.id_local)
        D.smooth_capGluing.tube_local))

lemma isOpenEmbedding_normalChart : IsOpenEmbedding D.normalChart :=
  D.capGluing.isOpenEmbedding_tube.comp ((D.seam.isOpenEmbedding_tube.prodMap
        IsOpenEmbedding.id).comp (((Homeomorph.prodAssoc ..).symm).isOpenEmbedding.comp
        (IsOpenEmbedding.id.prodMap (bandEquiv.symm.isOpenEmbedding.prodMap
          bandEquiv.symm.isOpenEmbedding))))

def negDiffeo : planeAtlas.Diffeo planeAtlas where
 toFun p := -p
 invFun p := -p
 left_inv := neg_neg
 right_inv := neg_neg
 contMDiff_toFun := contDiff_neg.contMDiff
 contMDiff_invFun := contDiff_neg.contMDiff

def oppositeChart (w : J.X × Plane) := D.normalChart (w.1, -w.2)

theorem oppositeChart_local : (normalAtlas (J := J)).LocalDiffeo D.atlas D.oppositeChart :=
 SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod J.atlas.id_local
     negDiffeo.isLocalDiffeomorph) D.normalChart_local

lemma isOpenEmbedding_oppositeChart : IsOpenEmbedding D.oppositeChart :=
  D.isOpenEmbedding_normalChart.comp (IsOpenEmbedding.id.prodMap
      negDiffeo.toHomeomorph.isOpenEmbedding)

def leftSector (q : Quadrant) : Plane := (- (q.2 : ℝ), - (q.1 : ℝ))

def rightSector (q : Quadrant) : Plane := ((q.2 : ℝ), - (q.1 : ℝ))

def tipSector (q : Quadrant) : Plane := halfPlaneVal (Rounding.roundQuadrant q)

private lemma compress_pos (x : ℝ≥0) : bandEquiv.symm (x : ℝ) = Band.pos (halfEquiv.symm x) :=
  bandEquiv.injective
    (by rw [bandEquiv.apply_symm_apply, bandEquiv_pos, halfEquiv.apply_symm_apply])

private lemma compress_neg (x : ℝ≥0) : bandEquiv.symm (-(x : ℝ)) = Band.neg (halfEquiv.symm x) :=
  bandEquiv.injective
    (by rw [bandEquiv.apply_symm_apply, bandEquiv_neg, halfEquiv.apply_symm_apply])

variable (u : J.X) (q : Quadrant)

lemma normalChart_left :
    D.normalChart (u, leftSector q) = D.left (L.red.map (a.collar.map (u, halfEquiv.symm q.1),
          halfEquiv.symm q.2)) := by
 dsimp only [normalChart, leftSector]
 rw [compress_neg, compress_neg, D.seam.tube_neg, D.capGluing.tube_neg, L.toCornerCollars.commutes u (halfEquiv.symm q.1) (halfEquiv.symm q.2)]; exact congrArg D.capGluing.i (D.firstGluing.collarMap_left ..)

lemma normalChart_right :
    D.normalChart (u, rightSector q) = D.right (R.red.map (a.collar.map (u, halfEquiv.symm q.1),
          halfEquiv.symm q.2)) := by
 dsimp only [normalChart, rightSector]
 rw [compress_pos, compress_neg, D.seam.tube_pos, D.capGluing.tube_neg, R.toCornerCollars.commutes u (halfEquiv.symm q.1) (halfEquiv.symm q.2)]; exact congrArg D.capGluing.i (D.firstGluing.collarMap_right ..)

lemma normalChart_tip :
    D.normalChart (u, tipSector q) = D.tip (N.red.map (b.collar.map (u, halfEquiv.symm q.1),
          halfEquiv.symm q.2)) := by
 rw [D.cap_red, D.seam.tile_collar]
 dsimp only [normalChart, tipSector, halfPlaneVal]
 rw [compress_pos, D.capGluing.tube_pos]
 apply congrArg D.capGluing.j
 have k :
     standard.map (halfEquiv.symm q.1, halfEquiv.symm q.2) =
       ((bandEquiv.symm (Rounding.roundQuadrant q).1), halfEquiv.symm
         (Rounding.roundQuadrant q).2) := by
   apply rectEquiv.injective
   change rectEquiv (roundSquare (_, _)) = _
   rw [show rectEquiv (roundSquare (halfEquiv.symm q.1, halfEquiv.symm q.2)) =
       roundQuadrant (halfEquiv (halfEquiv.symm q.1), halfEquiv
         (halfEquiv.symm q.2)) from rectEquiv.apply_symm_apply _, halfEquiv.apply_symm_apply,
       halfEquiv.apply_symm_apply]
   exact Prod.ext (bandEquiv.apply_symm_apply _).symm (halfEquiv.apply_symm_apply _).symm
 rw [k]

lemma normalChart_zero (v : J.X) : D.normalChart (v, 0) = D.junction v := by
 have e : (0:Plane) = leftSector 0 := by simp [leftSector]; rfl
 have x : halfEquiv.symm 0 = 0 :=
   halfEquiv.injective (by rw [halfEquiv.apply_symm_apply, halfEquiv_zero])
 rw [e, D.normalChart_left]
 simp [x]; rfl

inductive SectorChange : Plane → Plane → Prop
| left (q : Quadrant) : SectorChange (leftSector q) (-tipSector q)
| right (q : Quadrant) : SectorChange (rightSector q) (-Prism.leftSector q.swap)
| tip (q : Quadrant) : SectorChange (tipSector q) (-Prism.rightSector q.swap)

lemma rotate_of_sectorChange {x y : Plane} (h : SectorChange x y) :
    D.rotate E (D.normalChart (u, x)) = E.oppositeChart (u, y) := by
 rcases h with h|h|h
 · unfold oppositeChart; rw [neg_neg]; rw [D.normalChart_left, E.normalChart_tip, D.rotate_left]
 · unfold oppositeChart; rw [neg_neg]; rw [D.normalChart_right, E.normalChart_left, D.rotate_right]
   exact congrArg E.left (R.toCornerCollars.commutes ..)
 unfold oppositeChart; rw [neg_neg]; rw [D.normalChart_tip, E.normalChart_right, D.rotate_tip]; exact congrArg E.right (N.toCornerCollars.commutes ..)

lemma sectors_cover (x : Plane) :
    x ∈ range leftSector ∨ x ∈ range rightSector ∨ x ∈ range tipSector := by
 rcases x with ⟨x, y⟩
 rcases le_total 0 y with h|h
 · obtain ⟨q,k⟩ := quadrantEquiv.surjective (x,⟨y,h⟩); exact Or.inr <| Or.inr ⟨q,congrArg halfPlaneVal k⟩
 let a : ℝ≥0 := ⟨-y, neg_nonneg.mpr h⟩
 rcases le_total 0 x with f|f
 · exact Or.inr <| Or.inl ⟨(a,⟨x,f⟩),Prod.ext rfl (neg_neg _)⟩
 exact Or.inl ⟨(a, ⟨-x, neg_nonneg.mpr f⟩), Prod.ext (neg_neg _) (neg_neg _)⟩

lemma sectorChange_total (x : Plane) : ∃ y, SectorChange x y := by
 rcases sectors_cover x with ⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩; exacts [⟨_,.left q⟩,⟨_,.right q⟩,⟨_,.tip q⟩]

lemma sectorChange_surjective (y : Plane) : ∃ x, SectorChange x y := by
 rcases sectors_cover (-y) with ⟨q,e⟩|⟨q,e⟩|⟨q,e⟩
 · exact ⟨_, by simpa only [Prod.swap_swap, e, neg_neg] using SectorChange.right q.swap⟩
 · exact ⟨_, by simpa only [Prod.swap_swap, e, neg_neg] using SectorChange.tip q.swap⟩
 exact ⟨_, by rw [← neg_neg y, ← e]; exact SectorChange.left q⟩
include D E u
lemma SectorChange.right_unique {x y z : Plane} (p : SectorChange x y) (q : SectorChange x z) :
    y = z :=
  congrArg Prod.snd
  (E.isOpenEmbedding_oppositeChart.injective ((D.rotate_of_sectorChange E u p).symm.trans
        (D.rotate_of_sectorChange E u q)))

lemma SectorChange.left_unique {x y z : Plane} (p : SectorChange y x) (q : SectorChange z x) :
    y = z :=
  congrArg Prod.snd
  (D.isOpenEmbedding_normalChart.injective ((D.rotate E).injective
        ((D.rotate_of_sectorChange E u p).trans (D.rotate_of_sectorChange E u q).symm)))

variable (μ : J.X)
omit u
include μ

def normalEquiv : Plane ≃ Plane where
 toFun x := (sectorChange_total x).choose
 invFun x := (sectorChange_surjective x).choose
 left_inv x := SectorChange.left_unique D E μ (sectorChange_surjective (sectorChange_total x).choose).choose_spec (sectorChange_total x).choose_spec
 right_inv x := SectorChange.right_unique D E μ (sectorChange_total (sectorChange_surjective x).choose).choose_spec (sectorChange_surjective x).choose_spec

lemma sectorChange_normalEquiv (x : Plane) : SectorChange x (normalEquiv D E μ x) :=
  (sectorChange_total x).choose_spec

lemma rotate_chart (x : J.X × Plane) :
    D.rotate E (D.normalChart x) = E.oppositeChart (x.1, normalEquiv D E μ x.2) :=
  D.rotate_of_sectorChange E x.1 (D.sectorChange_normalEquiv E μ x.2)

lemma rotate_symm_chart (x : J.X × Plane) :
    (D.rotate E).symm (E.oppositeChart x) = D.normalChart (x.1, (normalEquiv D E μ).symm x.2) := by
 apply (D.rotate E).injective
 rw [Homeomorph.apply_symm_apply, D.rotate_chart E μ]; simp

def normalHomeomorph : Plane ≃ₜ Plane where
 toEquiv := D.normalEquiv E μ
 continuous_toFun := by
    let f := fun x : Plane => (μ, D.normalEquiv E μ x)
    refine continuous_snd.comp (show Continuous f from ?_)
    apply E.isOpenEmbedding_oppositeChart.isInducing.continuous_iff.mpr
    rw [show E.oppositeChart ∘ f = D.rotate E ∘ D.normalChart ∘ Prod.mk μ from funext fun x => (D.rotate_chart E μ (μ, x)).symm]; exact
      (D.rotate E).continuous.comp (D.isOpenEmbedding_normalChart.continuous.comp (Continuous.prodMk continuous_const continuous_id))
 continuous_invFun := by
    let f := fun x : Plane => (μ, (D.normalEquiv E μ).symm x)
    refine continuous_snd.comp (show Continuous f from ?_)
    apply D.isOpenEmbedding_normalChart.isInducing.continuous_iff.mpr
    rw [show D.normalChart ∘ f = (D.rotate E).symm ∘ E.oppositeChart ∘ Prod.mk μ from funext fun x => (D.rotate_symm_chart E μ (μ, x)).symm]; exact
      (D.rotate E).symm.continuous.comp (E.isOpenEmbedding_oppositeChart.continuous.comp (Continuous.prodMk continuous_const continuous_id))

include u in
omit μ E in
lemma normalChart_not_junction {x : Plane} (hx : x ≠ 0) :
    D.normalChart (u, x) ∉ range D.junction := by
 rintro ⟨j,k⟩; rw [← D.normalChart_zero j] at k; exact hx (congr(($((D.isOpenEmbedding_normalChart.injective k))).2).symm)

lemma normalEquiv_zero : normalEquiv D E μ 0 = 0 := by
 have e := D.rotate_chart E μ (μ, 0)
 dsimp only at e
 rw [D.normalChart_zero, rotate_junction] at e
 apply neg_injective
 dsimp only [oppositeChart] at e
 rw [← E.normalChart_zero μ] at e
 rw [neg_zero]; exact congrArg Prod.snd (E.isOpenEmbedding_normalChart.injective e.symm)

lemma normalProduct_local (x : J.X × Plane) (p : x.2 ≠ 0) :
    (normalAtlas (J := J)).LocalDiffeoAt normalAtlas (Prod.map id (normalEquiv D E μ)) x := by
 apply SmoothStructure.cancel_left (E.oppositeChart_local ((Prod.map id (D.normalEquiv E μ)) x))
   E.isOpenEmbedding_oppositeChart.injective
 rw [show E.oppositeChart ∘ Prod.map id (D.normalEquiv E μ) = D.rotate E ∘ D.normalChart from funext fun x => (D.rotate_chart E μ x).symm];
 exact SmoothStructure.LocalDiffeoAt.comp (D.normalChart_local x) (D.rotate_local_off_junction E _
     (D.normalChart_not_junction x.1 p))

lemma normalProduct_symm_local (x : J.X × Plane) (p : x.2 ≠ 0) :
    (normalAtlas (J := J)).LocalDiffeoAt normalAtlas (Prod.map id (normalEquiv D E μ).symm) x := by
 let e := normalEquiv D E μ; obtain ⟨y, f⟩ := e.surjective x.2
 rcases x with ⟨u, z⟩; change e y = z at f; subst z
 have h :=
   D.normalProduct_local E μ (u, y) (show y ≠ 0 from fun hz => p (hz ▸ D.normalEquiv_zero E μ))
 let w := Prod.map (@id J.X) e; let v := Prod.map (@id J.X) e.symm
 suffices H : (normalAtlas (J := J)).LocalDiffeoAt normalAtlas v (w (u, y)) from H
 apply SmoothStructure.LocalDiffeoAt.cancel_right h
 rw [show v ∘ Prod.map (@id J.X) (D.normalEquiv E μ) = id from funext fun s => Prod.ext rfl
     (e.symm_apply_apply _)]
 exact SmoothStructure.id_local normalAtlas _

lemma normalEquiv_smooth {x : Plane} (h : x ≠ 0) : ContDiffAt ℝ ∞ (normalEquiv D E μ) x := by
 have e := IsLocalDiffeomorphAt.contMDiffAt (D.normalProduct_local E μ (μ, x) h)
 exact contMDiffAt_iff_contDiffAt.mp (contMDiffAt_snd.comp x
     (e.comp x (contMDiffAt_const.prodMk contMDiffAt_id)))

lemma normalEquiv_symm_smooth {x : Plane} (h : x ≠ 0) :
    ContDiffAt ℝ ∞ (normalEquiv D E μ).symm x := by
 have e := IsLocalDiffeomorphAt.contMDiffAt (D.normalProduct_symm_local E μ (μ, x) h)
 exact contMDiffAt_iff_contDiffAt.mp (contMDiffAt_snd.comp x
     (e.comp x (contMDiffAt_const.prodMk contMDiffAt_id)))

omit D E μ in
lemma radius_eq {x y} (j : SectorChange x y) : radius x = radius y := by
 have t (q : Quadrant) :
     radius (leftSector q)^2 = quadrantRadiusSq q ∧ radius (rightSector q)^2 = quadrantRadiusSq q ∧
       radius (tipSector q)^2 = quadrantRadiusSq q := by
   rw [radius_sq, radius_sq, radius_sq]
   refine ⟨?_, ?_, Rounding.radiusSq_roundQuadrant q⟩ <;> simp [leftSector, rightSector, Rounding.radiusSq, RadialSmoothing.radiusSq, quadrantRadiusSq] <;> ring
 have k (x : Plane) : radius (-x)^2=radius x^2 := by rw [radius_sq,radius_sq]; simp [RadialSmoothing.radiusSq,Rounding.radiusSq]
 have h := radius_nonneg x
 have v := radius_nonneg y
 suffices H : radius x ^ 2 = radius y ^ 2 by nlinarith only [H,h,v]
 rcases j with q|q|q
 · rw [k, (t q).1, (t q).2.2]
 · rw [k, (t q).2.1, (t q.swap).1]; exact add_comm ..
 rw [k, (t q).2.2, (t q.swap).2.1]; exact add_comm ..

omit D E μ in
lemma sectorChange_left_cone (p : Plane) (h : p.1 ≤ -(Real.exp 1) * |p.2|) : SectorChange p p := by
 rcases p with ⟨x, y⟩
 have ex := Real.exp_pos 1
 have j : x ≤ 0 := le_trans h (mul_nonpos_of_nonpos_of_nonneg (neg_neg_of_pos ex).le (abs_nonneg _))
 change x ≤ -(Real.exp 1) * |y| at h
 let b : ℝ≥0 := ⟨-x, neg_nonneg.mpr j⟩
 rcases le_total 0 y with g|g
 · let c : ℝ≥0 := ⟨y, g⟩
   have v := roundQuadrant_left (Y := c) (X := b) (show Real.exp 1 * y ≤ -x from by rw [abs_of_nonneg g] at h; linarith)
   have m : tipSector (b,c)=(x,y) := by rw [tipSector,v]; exact Prod.ext (neg_neg _) rfl
   have e : -rightSector (b, c).swap = (x, y) := Prod.ext (neg_neg _) (neg_neg _)
   simpa only [m, e] using SectorChange.tip (b, c)
 let a : ℝ≥0 := ⟨-y, neg_nonneg.mpr g⟩
 have e := roundQuadrant_right (X := a) (Y := b) (show Real.exp 1 * (-y) ≤ -x from by rw [abs_of_nonpos g] at h; linarith)
 have l : leftSector (a, b) = (x, y) := Prod.ext (neg_neg _) (neg_neg _)
 have p : -tipSector (a,b)=(x,y) := by rw [tipSector,e]; exact Prod.ext (neg_neg _) (neg_neg _)
 simpa only [p, l] using SectorChange.left (a, b)

omit D E μ in
lemma in_left_cone (x : Plane) (hx : x ≠ 0) (p : ¬InChart x) : x.1 < -(Real.exp 1) * |x.2| := by
 unfold InChart at p
 push Not at p
 have h := radius_pos hx
 have d := radius_sq x; unfold RadialSmoothing.radiusSq Rounding.radiusSq at d
 have z : x.2=0 := by nlinarith only [h,d,p]
 rw [z, abs_zero, mul_zero]; linarith only [h, p]

omit D E μ in
lemma sectorChange_large_slope (r t : ℝ) (h : 0 < r) (u : 20 ≤ |t|) : SectorChange (ofPolar r t) (ofPolar r t) := by
 apply sectorChange_left_cone
 rcases le_total 0 t with p|p
 · rw [abs_of_nonneg p] at u
   dsimp [ofPolar]; rw [abs_of_nonneg (by positivity)]
   field_simp [show 0 < 1 + t^2 by positivity]
   nlinarith only [u, h, mul_pos (Real.exp_pos 1) h, Real.exp_one_lt_three]
 rw [abs_of_nonpos p] at u
 dsimp [ofPolar]; rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h.le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))]
 field_simp [show 0 < 1 + t^2 by positivity]
 nlinarith only [u, h, Real.exp_one_lt_three]

def radialMap : RadialMap where
 e := D.normalHomeomorph E μ
 smooth_off_origin x h := D.normalEquiv_smooth E μ h
 symm_smooth_off_origin x h := D.normalEquiv_symm_smooth E μ h
 radius_eq x := (radius_eq (D.sectorChange_normalEquiv E μ x)).symm
 germ_off_chart x hx k := by
   filter_upwards [(isOpen_lt (f:= fun x : Plane => x.1) (g:= fun x => -(Real.exp 1) * |x.2|) (by fun_prop) (by fun_prop)).mem_nhds (in_left_cone x hx k)] with v hv
   exact SectorChange.right_unique D E μ (D.sectorChange_normalEquiv E μ v) (sectorChange_left_cone v (show _ from (show v.1 < -(Real.exp 1) * |v.2| from hv).le))
 slopeBound := 20
 positive := by norm_num
 fixes_large_slope r t h u := SectorChange.right_unique D E μ (D.sectorChange_normalEquiv E μ _) (sectorChange_large_slope r t h u)

variable (ε : ℝ) (e : 0 < ε)

/- Diffeomorphism agrees exactly along belt-radius ≥ ε, and fixes u. -/
omit μ D E in
lemma isCompact_disk : IsCompact {p | radius p ≤ ε} := by
 let s := {p | radius p ≤ ε}
 let t := |ε|
 refine ((isCompact_Icc (a := -t) (b := t)).prod (isCompact_Icc (a := -t)
       (b := t))).of_isClosed_subset (isClosed_le continuous_radius continuous_const) ?_
 intro p h
 have a := radius_sq p; have b := radius_nonneg p; unfold RadialSmoothing.radiusSq Rounding.radiusSq at a
 have v : radius p ≤ ε := h
 have w : 0 ≤ ε := b.trans v
 constructor <;> constructor <;> show _ ≤ _ <;> unfold t <;> rw [abs_of_nonneg w] <;> nlinarith only [v, a, b, w, sq_nonneg p.1, sq_nonneg p.2]

omit μ E in
def normalTube := D.normalChart '' ({x | radius x.2 ≤ ε} : Set (J.X × Plane))

omit μ E in
theorem isCompact_normalTube : IsCompact (D.normalTube ε) := by
 rw [normalTube, show ({x : J.X × Plane|radius x.2 ≤ ε} : Set (J.X × Plane)) = univ ×ˢ {p : Plane | radius p ≤ ε} from by ext; simp]
 exact ((isCompact_univ (X := J.X)).prod (isCompact_disk ε)).image
   D.isOpenEmbedding_normalChart.continuous

abbrev smoothedNormal := (D.radialMap E μ).smoothed ε e

open Classical in
def smoothedRotation (x : Ξ) : Ξ' :=
 if h : x ∈ range D.normalChart then E.oppositeChart (Prod.map id (D.smoothedNormal E μ ε e)
     h.choose) else D.rotate E x

lemma smoothedRotation_chart (w) :
    D.smoothedRotation E μ ε e (D.normalChart w) = E.oppositeChart (w.1,
        D.smoothedNormal E μ ε e w.2) := by
 rw [smoothedRotation, dite_eq_left (mem_range_self _), D.isOpenEmbedding_normalChart.injective (mem_range_self _).choose_spec]; rfl

lemma smoothedRotation_off_tube {x} (h : x ∉ D.normalTube ε) :
    D.smoothedRotation E μ ε e x = D.rotate E x := by
 by_cases k : x ∈ range D.normalChart
 · obtain ⟨⟨u, w⟩, rfl⟩ := k
   rw [D.smoothedRotation_chart, D.rotate_chart E μ]; exact congrArg E.oppositeChart (Prod.ext rfl
     ((D.radialMap E μ).smoothed_large ε e w (le_of_lt (lt_of_not_ge (fun t => h ⟨(u, w), t, rfl⟩)))))
 rw [smoothedRotation, dite_eq_right k]

lemma smoothedRotation_local [T2Space Ξ] (x : Ξ) :
    D.atlas.LocalDiffeoAt E.atlas (D.smoothedRotation E μ ε e) x := by
 by_cases h : x ∈ range D.normalChart
 · obtain ⟨v, rfl⟩ := h
   apply SmoothStructure.LocalDiffeoAt.cancel_right (D.normalChart_local v)
   rw [show D.smoothedRotation E μ ε e ∘ D.normalChart = E.oppositeChart ∘
       Prod.map id (D.smoothedNormal E μ ε e) from funext fun x => D.smoothedRotation_chart ..]
   exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod J.atlas.id_local
       (D.smoothedNormal E μ ε e).isLocalDiffeomorph) E.oppositeChart_local _
 refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (D.rotate_local_off_junction E x
     (fun ⟨j, p⟩ => h ⟨(j, 0), (D.normalChart_zero j).trans p⟩)) ?_
 filter_upwards [(D.isCompact_normalTube ε).isClosed.isOpen_compl.mem_nhds
     (show x ∉ D.normalTube ε from fun ⟨w, _hh, k⟩ => h ⟨w, k⟩)] with x hx
 exact (D.smoothedRotation_off_tube E μ ε e hx).symm

lemma smoothedRotation_bijective : Bijective (D.smoothedRotation E μ ε e) := by
 let p (x : J.X × Plane) := (x.1, D.smoothedNormal E μ ε e x.2)
 have κ := (D.smoothedNormal E μ ε e)
 have q (x : Ξ) : x ∉ range D.normalChart → D.smoothedRotation E μ ε e x = D.rotate E x := fun h => by rw [smoothedRotation,dite_eq_right h]
 have m (x : Ξ) (v : D.smoothedRotation E μ ε e x ∈ range E.oppositeChart) :
     x ∈ range D.normalChart := by
   by_contra k
   rw [q x k] at v
   obtain ⟨w, s⟩ := v
   refine k ⟨(w.1, (D.normalEquiv E μ).symm w.2), (D.rotate E).injective ?_⟩
   rw [D.rotate_chart E μ]; simpa using s
 constructor
 · intro x y h
   by_cases r : x ∈ range D.normalChart
   · obtain ⟨w, rfl⟩ := r
     rw [D.smoothedRotation_chart] at h
     obtain ⟨v, rfl⟩ := m y ⟨_, h⟩; rw [D.smoothedRotation_chart] at h
     apply congrArg; have d := Prod.mk.inj (E.isOpenEmbedding_oppositeChart.injective h); exact Prod.ext d.1 ((D.smoothedNormal E μ ε e).injective d.2)
   by_cases s : y ∈ range D.normalChart
   · obtain ⟨v, rfl⟩ := s; rw [D.smoothedRotation_chart] at h; exact (r (m x ⟨_, h.symm⟩)).elim
   rw [q x r, q y s] at h; exact (D.rotate E).injective h
 intro y
 by_cases r : y ∈ range E.oppositeChart
 · obtain ⟨w, rfl⟩ := r
   exact ⟨D.normalChart (w.1, (D.smoothedNormal E μ ε e).symm w.2), by
     rw [D.smoothedRotation_chart]; simp ⟩
 refine ⟨(D.rotate E).symm y, (q _ ?_).trans (Homeomorph.apply_symm_apply ..)⟩
 rintro ⟨w, i⟩; apply r; exact ⟨_, (D.rotate_chart E μ w).symm.trans ((congrArg (D.rotate E) i).trans (Homeomorph.apply_symm_apply ..))⟩

variable [T2Space Ξ] in
def rotationDiffeo : D.atlas.Diffeo E.atlas :=
  IsLocalDiffeomorph.diffeomorphOfBijective (D.smoothedRotation_local E μ ε e)
    (D.smoothedRotation_bijective E μ ε e)

variable [T2Space Ξ] in
theorem rotationDiffeo_off_tube {x} (h : x ∉ D.normalTube ε) :
    D.rotationDiffeo E μ ε e x = D.rotate E x :=
  D.smoothedRotation_off_tube E μ ε e h

omit μ E in
lemma exists_tube_subset (U : Set Ξ) (h : IsOpen U) (i : ∀ u, D.junction u ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ D.normalTube ε ⊆ U := by
 let V := D.normalChart ⁻¹' U
 obtain ⟨u, v, Uv, P, g, q, H⟩ :=
   generalized_tube_lemma (isCompact_univ (X := J.X)) (isCompact_singleton (x := (0 : Plane)))
   (h.preimage D.isOpenEmbedding_normalChart.continuous) (show (univ : Set J.X) ×ˢ {(0 : Plane)} ⊆ V from fun ⟨x, t⟩ ⟨_, j⟩ => by
      rw [show t = 0 from j]; change D.normalChart (x, 0) ∈ U; rw [D.normalChart_zero]; exact i x)
 obtain ⟨r, i, R⟩ := Metric.mem_nhds_iff.mp (P.mem_nhds (q (mem_singleton (0 : Plane))))
 refine ⟨r/2, by positivity, ?_⟩
 rintro x ⟨⟨a, b⟩, d, rfl⟩
 change (a, b) ∈ V; apply H
 refine ⟨g (mem_univ a), R (?_)⟩
 have k := radius_sq b; have j := radius_nonneg b; change radius b ≤ r/2 at d; unfold RadialSmoothing.radiusSq Rounding.radiusSq at k; change max (dist b.1 0) (dist b.2 0) < r; simp only [Real.dist_eq, sub_zero, max_lt_iff, abs_lt]; constructor <;> constructor <;> nlinarith only [k, j, d, i, sq_nonneg b.1, sq_nonneg b.2]

end Prism

end

end OAI.Geometry.Manifold.Gluing.TripleGluing
