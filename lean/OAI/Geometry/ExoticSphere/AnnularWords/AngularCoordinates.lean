import OAI.Geometry.ExoticSphere.AnnularWords.AnnulusModel
import OAI.Geometry.Manifold.ProductCoordinates
import OAI.Geometry.Manifold.RadialOrientation

/-!
Angular coordinates realize the annulus, the torus and the embedding between them.
-/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Skein

open Manifold.SupportedIsotopy (axes axes_apply)

namespace Manifold

variable {n : ℕ}

/-- Inclusion of an open. -/
def Collars.OrientedManifold.partPlace (M : Collars.OrientedManifold n)
    (U : TopologicalSpace.Opens M.X) :
    Collars.OrientedEmbedding (M.part U) M where
  f := Subtype.val
  inj := Subtype.val_injective
  preservesOrientation := Orientation.positive_pullOrientation (A := (M.part U).toOpenManifold) (SmoothStructure.localDiffeoAt_inclusion (A := M.atlas) U) M.orientation

lemma Collars.openDisk_pos (n : ℕ) :
    Orientation.PreservesOrientation (Collars.openDisk n).orientation
      (Collars.euclidean n).orientation Subtype.val :=
  (Collars.OrientedManifold.partPlace _ _).preservesOrientation

lemma Collars.cylinder_orientation (M : Collars.OrientedManifold n) :
    M.cylinder.inside.orientation = Orientation.rightFirst M.orientation Orientation.bandOrientation :=
  Orientation.withBand_eq _

/-- Product with identity on the band. -/
def Collars.OrientedEmbedding.onCylinder {M N : Collars.OrientedManifold n}
    (p : Collars.OrientedEmbedding M N) :
    Collars.OrientedEmbedding M.cylinder.inside N.cylinder.inside where
  f := Prod.map p.f id
  inj := p.inj.prodMap injective_id
  preservesOrientation := by
    rw [Collars.cylinder_orientation, Collars.cylinder_orientation]
    exact p.preservesOrientation.prod (Orientation.PreservesOrientation.identity
        Orientation.bandOrientation)

/-- Compare target orientations even if certified by maps from a non-spanning test region. -/
lemma Orientation.PreservesOrientationAt.target_uniq {A B : OpenManifold n}
    {u : Orientation.Field A} {v w : Orientation.Field B} {f : A.X → B.X} {x : A.X}
    (h : Orientation.PreservesOrientationAt u v f x) (k : Orientation.PreservesOrientationAt u w f
        x)
    (conn : PreconnectedSpace B.X) :
    v = w := by
  have e : Orientation.PreservesOrientationAt v w id (f x) := h.of_comp_right k
  have l := Orientation.PreservesOrientation.identity w
  exact Orientation.PreservesOrientation.uniq
    (Orientation.positive_of fun y => e.extend isPreconnected_univ (fun z _ => l.regular z) trivial trivial)
    l

lemma Orientation.positive_axes :
    Orientation.PreservesOrientation (Collars.euclidean 2).orientation
      (Orientation.leftFirst Orientation.realOrientation Orientation.realOrientation) axes := by
  have h : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map axes.toLinearEquiv = pairBasis := by
    ext i
    all_goals
      fin_cases i <;> simp [axes_apply, Orientation.pairBasis_fst, Orientation.pairBasis_snd]
  exact (Orientation.positive_axis_prod Orientation.realBasis Orientation.realBasis).of_comp_left
    injective_id
    (Orientation.positive_axis_linear _ (congrArg Module.Basis.orientation h))

lemma Orientation.injectiveOn_circleExp : InjOn Circle.exp Band := by
  apply LeftInvOn.injOn (f₁' := fun (z : Circle) => Complex.arg z)
  intro x hx
  obtain ⟨h, k⟩ := hx
  exact Circle.arg_exp (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])

lemma Collars.openDisk_apply (p : (Collars.openDisk n).X) (i : Fin n) :
    (show Skein.Euclidean n from p.val) i ∈ Band := by
  have h : ‖(show Skein.Euclidean n from p.val)‖ < 1 :=
    mem_ball_zero_iff.mp p.prop
  exact abs_lt.mp ((PiLp.norm_apply_le p.val i).trans_lt h)

end Manifold

namespace ExoticSphere.AnnularWords
namespace SurfaceCharts

lemma pos_square :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeDisk.orientation
      (Manifold.Orientation.rightFirst Manifold.Orientation.bandOrientation
        Manifold.Orientation.bandOrientation)
      (fun p => (toBand (coord p 1), toBand (coord p 0))) := by
  apply (Manifold.Orientation.positive_band_val.prod
      Manifold.Orientation.positive_band_val).of_comp_left
    (Subtype.val_injective.prodMap Subtype.val_injective)
  let f : Manifold.Collars.planeDisk.X → ℝ × ℝ := Prod.swap ∘ axes ∘ coord
  have e : Prod.map Subtype.val Subtype.val ∘
      (fun p => (toBand (coord p 1), toBand (coord p 0))) = f := by
    funext p
    rw [comp_apply, toBand, dite_eq_left (Manifold.Collars.openDisk_apply p 1),
      toBand, dite_eq_left (Manifold.Collars.openDisk_apply p 0)]
    rfl
  rw [e]
  exact ((Manifold.Collars.openDisk_pos 2).comp Manifold.Orientation.positive_axes).comp
    (Manifold.Orientation.positive_swap_head_tail _ _)

lemma annulus_positive :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeDisk.orientation
      (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
        Manifold.Orientation.bandOrientation)
      (fun p => (Circle.exp (coord p 1), toBand (coord p 0))) := by
  have e : (fun p => (Circle.exp (coord p 1), toBand (coord p 0))) =
      Prod.map (Circle.exp ∘ Subtype.val) id ∘
        (fun p => (toBand (coord p 1), toBand (coord p 0))) := by
    funext p
    rw [comp_apply, toBand, toBand, dite_eq_left (Manifold.Collars.openDisk_apply p 1)]
    rfl
  rw [e]
  exact pos_square.comp ((Manifold.Orientation.positive_band_val.comp
        Manifold.Orientation.positive_circ).prod (.identity Manifold.Orientation.bandOrientation))

lemma torus_positive :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeDisk.orientation
      (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
        Manifold.Orientation.circleOrientation)
      (fun p => (Circle.exp (coord p 1), Circle.exp (coord p 0))) :=
  (((Manifold.Collars.openDisk_pos 2).comp Manifold.Orientation.positive_axes).comp
      (Manifold.Orientation.positive_swap_head_tail Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation)).comp
    (Manifold.Orientation.positive_circ.prod Manifold.Orientation.positive_circ)

lemma annulus_injective : Injective (fun p => (Circle.exp (coord p 1), toBand (coord p 0))) := by
  intro p q h
  apply Subtype.ext
  refine axes.injective (Prod.ext ?_
    (Manifold.Orientation.injectiveOn_circleExp (Manifold.Collars.openDisk_apply p 1) (Manifold.Collars.openDisk_apply q 1)
      (congrArg Prod.fst h)))
  change coord p 0 = coord q 0
  dsimp only at h
  rw [toBand, dite_eq_left (Manifold.Collars.openDisk_apply p 0), toBand,
      dite_eq_left (Manifold.Collars.openDisk_apply q 0)] at h
  exact congrArg (Subtype.val ∘ Prod.snd) h

lemma torus_injective : Injective (fun p => (Circle.exp (coord p 1), Circle.exp (coord p 0))) := by
  intro p q h
  apply Subtype.ext
  refine axes.injective (Prod.ext
    (Manifold.Orientation.injectiveOn_circleExp (Manifold.Collars.openDisk_apply p 0) (Manifold.Collars.openDisk_apply q 0)
      (congrArg Prod.snd h))
    (Manifold.Orientation.injectiveOn_circleExp (Manifold.Collars.openDisk_apply p 1) (Manifold.Collars.openDisk_apply q 1)
      (congrArg Prod.fst h)))

def center : Manifold.Collars.planeDisk.X :=
  ⟨(0 : Skein.Euclidean 2), (show (0 : Skein.Euclidean 2) ∈ Metric.ball
        (0 : Skein.Euclidean 2) 1 from
    Metric.mem_ball_self (by norm_num))⟩

end SurfaceCharts

def models : Models where
  annulusOrientation := Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation
  torusOrientation := Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation Manifold.Orientation.circleOrientation
  torusChart := ⟨⟨_, SurfaceCharts.torus_positive, SurfaceCharts.torus_injective⟩, fun _ => rfl⟩
  annulusChart := ⟨⟨_, SurfaceCharts.annulus_positive, SurfaceCharts.annulus_injective⟩, fun _ => rfl⟩

namespace Models
variable (M : Models)

lemma annulusOrientation_eq :
    M.annulusOrientation = Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
      Manifold.Orientation.bandOrientation := by
  obtain ⟨p, h⟩ := M.annulusChart
  have hp :
      Manifold.Orientation.PreservesOrientation Manifold.Collars.planeDisk.orientation
        M.annulusOrientation p.f :=
    p.preservesOrientation
  rw [funext h] at hp
  let : PreconnectedSpace Band :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  exact (hp.pointwise SurfaceCharts.center).target_uniq (SurfaceCharts.annulus_positive.pointwise _)
    (inferInstanceAs (PreconnectedSpace (Circle × Band)))

lemma torusOrientation_eq :
    M.torusOrientation = Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
      Manifold.Orientation.circleOrientation := by
  obtain ⟨p, h⟩ := M.torusChart
  have hp :
      Manifold.Orientation.PreservesOrientation Manifold.Collars.planeDisk.orientation
        M.torusOrientation p.f :=
    p.preservesOrientation
  rw [funext h] at hp
  exact (hp.pointwise SurfaceCharts.center).target_uniq (SurfaceCharts.torus_positive.pointwise _)
    (inferInstanceAs (PreconnectedSpace (Circle × Circle)))

lemma annulus_dir :
    M.annulus.orientation = Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
      Manifold.Orientation.bandOrientation :=
  M.annulusOrientation_eq

lemma torus_dir :
    M.torus.orientation = Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
      Manifold.Orientation.circleOrientation :=
  M.torusOrientation_eq

lemma torus_dir' : M.torus.orientation = Manifold.Orientation.torusOrientation.neg := by
  rw [torus_dir]
  change _ = (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
      Manifold.Orientation.circleOrientation).neg.neg
  rw [Manifold.TangentOrientation.AtlasOrientation.neg_neg]

def strip : Manifold.Collars.OrientedEmbedding M.annulus M.torus where
  f := Prod.map id (Circle.exp ∘ Subtype.val)
  preservesOrientation := by
    rw [annulus_dir, torus_dir]
    exact (Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.circleOrientation).prod (Manifold.Orientation.positive_band_val.comp
        Manifold.Orientation.positive_circ)
  inj := injective_id.prodMap (fun _ _ h =>
    Subtype.ext (Manifold.Orientation.injectiveOn_circleExp (Subtype.property _) (Subtype.property _) h))

def annulusInTorus : AnnulusInTorus M where
  strip := M.strip.onCylinder
  fixed := fun _ _ _ => rfl

end Models

end ExoticSphere.AnnularWords

end

end OAI.Geometry
