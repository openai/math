import OAI.Geometry.ExoticSphere.BarPairing

/-!
The circle actions on the pants and cable pieces preserve their collars. After doubling the angle,
the derivative in the ambient frame is homotopic to the identity through linear isomorphisms of
positive determinant.
-/

namespace OAI.Geometry.ExoticSphere.CircleAction

open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CuspB.CableAction Lattice.CuspB.CableAction.Framing Lattice.HorizontalFace
  Manifold.Surface Manifold.TorusGluing
open Set Function _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
variable {Z X Y : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
variable {A R S : Manifold.Gluing.OpenManifold 2}

structure CollaredEmbedding (B : Manifold.Gluing.CollaredManifold X R) where
  into : X → CirclePlane
  emb : IsClosedEmbedding into
  inner_local : B.inner.domain.atlas.LocalDiffeo Lattice.HorizontalFace.circlePlaneAtlas (into ∘ B.inner.f)
  tube : R.X × Manifold.Gluing.Band → CirclePlane
  tube_local : (R.atlas.prod Manifold.Gluing.bandAtlas).LocalDiffeo Lattice.HorizontalFace.circlePlaneAtlas tube
  map_collar : ∀ x d, into (B.collar.map (x, d)) = tube (x, Manifold.Gluing.Band.pos d)

/-- Actions on the `CirclePlane` model. -/
structure FramedFamily where
  action : Circle → CirclePlane → CirclePlane
  action_local : ∀ c, Lattice.HorizontalFace.circlePlaneAtlas.LocalDiffeo Lattice.HorizontalFace.circlePlaneAtlas (action c)
  frameHomotopy : ℝ → Circle → Model ≃L[ℝ] Model
  smooth_homotopy : (ContMDiff (Manifold.Gluing.realLine.prod circleStructure).I (modelWithCornersSelf ℝ (Model →L[ℝ] Model)) ∞ (fun p : ℝ × Circle => (frameHomotopy p.1 p.2).toContinuousLinearMap))
  det_pos t c : 0 < ((frameHomotopy t c).toContinuousLinearMap).det
  homotopy_one t x : frameHomotopy t 1 x = x
  homotopy_end c x : frameHomotopy 1 c x = x
  homotopy_start x c w : letI := Lattice.HorizontalFace.circlePlaneAtlas.charts; mfderiv Lattice.HorizontalFace.circlePlaneAtlas.I Lattice.HorizontalFace.circlePlaneAtlas.I (action (Squaring.circleSquare c)) x (standardFrame.basis x w) = standardFrame.basis (action (Squaring.circleSquare c) x) (frameHomotopy 0 c w)

structure EquivariantPiece (P : FramedFamily) (B : Manifold.Gluing.CollaredManifold X
      R) extends CollaredEmbedding B where
  action : Circle → X ≃ₜ X
  continuous_action : Continuous (fun p : Circle × X => action p.1 p.2)
  inner_invariant : ∀ c x, action c (B.inner.f x) ∈ range B.inner.f
  equivariant : ∀ c x, into (action c x) = P.action c (into x)
  boundaryAction : Circle → R.atlas.Diffeo R.atlas
  action_collar : ∀ c x t, action c (B.collar.map (x, t)) = B.collar.map (boundaryAction c x, t)
  tube_equivariant : ∀ c x d, tube (boundaryAction c x, d) = P.action c (tube (x, d))
  one x : action 1 x = x
  comp a b x : action (a*b) x = action a (action b x)
  ambient_smooth : (circleStructure.prod Lattice.HorizontalFace.circlePlaneAtlas).SmoothMap Lattice.HorizontalFace.circlePlaneAtlas (uncurry P.action)
  boundary_smooth : (circleStructure.prod R.atlas).SmoothMap R.atlas (fun p => boundaryAction p.1 p.2)

namespace CollaredEmbedding
variable {K : Manifold.Gluing.CollaredManifold Z S} {B : Manifold.Gluing.CollaredManifold X R}
variable (L : CollaredEmbedding B)

def innerMap := L.into ∘ B.inner.f

variable {u : S.atlas.Diffeo R.atlas} {f : Z ≃ₜ X} (s : K.PreservesCollar B u f)

def transport : CollaredEmbedding K where
 into := L.into ∘ f
 emb := L.emb.comp f.isClosedEmbedding
 inner_local := by
   rw [show (L.into ∘ f) ∘ K.inner.f = L.innerMap ∘ s.innerDiffeo from funext
       (fun x => congrArg L.into (s.map_innerDiffeo x).symm)]
   exact Manifold.Gluing.SmoothStructure.LocalDiffeo.comp s.innerDiffeo.isLocalDiffeomorph
     L.inner_local
 tube := L.tube ∘ Prod.map u id
 tube_local := Manifold.Gluing.SmoothStructure.LocalDiffeo.comp (Manifold.Gluing.SmoothStructure.LocalDiffeo.prod u.isLocalDiffeomorph Manifold.Gluing.bandAtlas.id_local) L.tube_local
 map_collar x d := (congrArg L.into (s.map_collar x d)).trans (L.map_collar ..)

end CollaredEmbedding
namespace EquivariantPiece
variable {P : FramedFamily} {K : Manifold.Gluing.CollaredManifold Z S}
  {B : Manifold.Gluing.CollaredManifold X R} {W : Manifold.Gluing.CollaredManifold Y A}
variable (L : EquivariantPiece P B)

variable {u : S.atlas.Diffeo R.atlas} {f : Z ≃ₜ X} (s : K.PreservesCollar B u f)

def transport : EquivariantPiece P K where
 toCollaredEmbedding := L.toCollaredEmbedding.transport s
 action c := f.trans ((L.action c).trans f.symm)
 continuous_action := f.symm.continuous.comp (L.continuous_action.comp (continuous_id.prodMap f.continuous))
 inner_invariant c x := by
   obtain ⟨y, Y⟩ := L.inner_invariant c (s.innerDiffeo x)
   exact ⟨s.symm.innerDiffeo y, (s.symm.map_innerDiffeo _).trans
       (congrArg f.symm (Y.trans (congrArg (L.action c) (s.map_innerDiffeo x))))⟩
 equivariant c x := by
   change L.into (f (f.symm (L.action c (f x)))) = _
   rw [Homeomorph.apply_symm_apply]; exact L.equivariant ..
 boundaryAction c := u.trans ((L.boundaryAction c).trans u.symm)
 action_collar c x t := by
   change f.symm (L.action c (f _)) = _
   rw [s.map_collar, L.action_collar]
   exact s.symm.map_collar ..
 tube_equivariant c x d := (congrArg (fun v => L.tube (v, d)) (u.apply_symm_apply _)).trans (L.tube_equivariant ..)
 one x := by change f.symm (L.action 1 (f x))=x; rw [L.one,f.symm_apply_apply]
 comp a b x := by change f.symm (L.action _ _) = f.symm (L.action _ (f (f.symm _))); rw [L.comp,f.apply_symm_apply]; rfl
 ambient_smooth := L.ambient_smooth
 boundary_smooth := u.symm.contMDiff.comp (L.boundary_smooth.comp (contMDiff_fst.prodMk (u.contMDiff.comp contMDiff_snd)))

end EquivariantPiece
end

end OAI.Geometry.ExoticSphere.CircleAction

namespace OAI.Geometry.ExoticSphere.CircleAction

open Manifold.Surface Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.HorizontalFace Lattice.CuspB.CableAction
  Lattice.CuspB.CableAction.Framing Lattice.CuspB.CableAction.DoubleRotation Lattice.CableFilling
open Manifold.Surface.Squaring
open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Bundle
open scoped ContDiff
noncomputable section

def cableFamily : FramedFamily where
 action := ambientAction
 action_local := ambientAction_local
 frameHomotopy := contraction
 smooth_homotopy := smooth_contraction 2 (Manifold.Gluing.realLine.prod circleStructure) (t := Prod.fst) (c := Prod.snd) contMDiff_fst contMDiff_snd
 det_pos := det_contraction_pos
 homotopy_one := contraction_based
 homotopy_end := contraction_end
 homotopy_start := fun x c w => by rw [contraction_start]; exact productFrame_equivariant (Squaring.circleSquare c) x w

local instance : ChartedSpace torusAtlas.H (Circle × Circle) := torusAtlas.charts
local instance : ChartedSpace (ModelProd circleStructure.H torusAtlas.H) (Circle × Manifold.TorusModel.Torus) := (circleStructure.prod torusAtlas).charts

def firstCableAction : EquivariantPiece cableFamily body6 := by
 let t : ((Fin 2) × Manifold.TorusModel.Torus) × Manifold.Gluing.Band → CirclePlane :=
   fun p => CuspB.CableAction.portChart p.1.1 (p.1.2, p.2)
 refine { toCollaredEmbedding := ⟨embedding, isClosedEmbedding, embedding_local, t, ?_ , fun x d => embedding_collar x.1 x.2 d⟩
          action := actionHomeomorph, continuous_action := continuous_act, inner_invariant := fun c x => (interior_invariant ..).1 (mem_range_self _)
          equivariant := embedding_act
          boundaryAction := boundaryRotation
          action_collar := fun c x d => act_collar c x.1 x.2 d
          tube_equivariant := fun c x d => portChart_equivariant c x.1 x.2 d
          one := act_one
          comp := act_mul
          ambient_smooth := ambientAction_smooth
          boundary_smooth := ?_ }
 · apply Manifold.Gluing.DiscreteProduct.prod_local_of_fibers; exact portChart_local
 rintro ⟨c, i, x⟩
 let D := circleStructure.prod (Manifold.Gluing.DiscreteProduct.atlas (Fin 2) torusAtlas)
 let f (p : Circle × (Fin 2 × Manifold.TorusModel.Torus)) := boundaryRotation p.1 p.2
 apply Manifold.Gluing.SmoothStructure.LocalDiffeoAt.contMDiffAt_cancel_right
   (f := Prod.map (id : Circle→Circle) (Manifold.Gluing.DiscreteProduct.includeFiber
       Manifold.TorusModel.Torus i)) (g := f)
       (Manifold.Gluing.SmoothStructure.LocalDiffeo.prod circleStructure.id_local (Manifold.Gluing.DiscreteProduct.includeFiber_local torusAtlas i) (c, x))
 let R := circleStructure.prod torusAtlas
 let g (p : Circle × Manifold.TorusModel.Torus) := torusRotation p.1 p.2
 have H : R.SmoothMap torusAtlas g := by
   have l : R.SmoothMap circleStructure fun p => p.1*p.2.1 :=
     (show R.SmoothMap circleStructure Prod.fst from contMDiff_fst).mul (ContMDiff.comp (show torusAtlas.SmoothMap circleStructure Prod.fst from contMDiff_fst) contMDiff_snd)
   exact l.prodMk (show R.SmoothMap circleStructure (fun p => p.2.2) from ContMDiff.comp
       (show torusAtlas.SmoothMap circleStructure Prod.snd from contMDiff_snd) contMDiff_snd)
 exact (IsLocalDiffeomorph.contMDiff (Manifold.Gluing.DiscreteProduct.includeFiber_local torusAtlas
       i) |>.comp H) _

def FramedFamily.reverse (P : FramedFamily) : FramedFamily where
 action c := P.action c⁻¹
 frameHomotopy t c := P.frameHomotopy t c⁻¹
 smooth_homotopy := P.smooth_homotopy.comp (IsLocalDiffeomorph.contMDiff (Manifold.Gluing.SmoothStructure.LocalDiffeo.prod Manifold.Gluing.realLine.id_local reflection.isLocalDiffeomorph))
 action_local c := P.action_local c⁻¹
 det_pos t c := P.det_pos t c⁻¹
 homotopy_one t x := by rw [inv_one]; exact P.homotopy_one t x
 homotopy_end c x := P.homotopy_end c⁻¹ x
 homotopy_start x c w := by rw [← show circleSquare c⁻¹ =(circleSquare c)⁻¹ from by simp [circleSquare]]; exact P.homotopy_start x c⁻¹ w

def EquivariantPiece.reverse {P : FramedFamily} {K : Type} [TopologicalSpace K]
    {T : Manifold.Gluing.OpenManifold 2} {B : Manifold.Gluing.CollaredManifold K T}
    (L : EquivariantPiece P B) :
    EquivariantPiece P.reverse B := {
 toCollaredEmbedding := L.toCollaredEmbedding
 action c := L.action c⁻¹
 continuous_action := L.continuous_action.comp (continuous_inv.prodMap continuous_id)
 inner_invariant c := L.inner_invariant c⁻¹
 equivariant c := L.equivariant c⁻¹
 boundaryAction c := L.boundaryAction c⁻¹
 action_collar c := L.action_collar c⁻¹
 tube_equivariant c := L.tube_equivariant c⁻¹
 one x := by simp only [inv_one]; exact L.one x
 comp a b x := by simp only [mul_inv_rev]; rw [mul_comm b⁻¹ a⁻¹,L.comp]
 ambient_smooth := L.ambient_smooth.comp (IsLocalDiffeomorph.contMDiff (Manifold.Gluing.SmoothStructure.LocalDiffeo.prod reflection.isLocalDiffeomorph HorizontalFace.circlePlaneAtlas.id_local))
 boundary_smooth := L.boundary_smooth.comp (IsLocalDiffeomorph.contMDiff (Manifold.Gluing.SmoothStructure.LocalDiffeo.prod reflection.isLocalDiffeomorph T.atlas.id_local)) }

open Bars.Pairing

def secondCableAction : EquivariantPiece cableFamily.reverse body7 :=
  EquivariantPiece.transport firstCableAction.reverse cableEquiv.preservesCollar.symm

lemma cableActions_conjugate (c : Circle) (x : Cable6) :
    secondCableAction.action c (cableEquiv.homeomorph x) = cableEquiv.homeomorph
      (firstCableAction.action c⁻¹ x) := by
 change cableEquiv.homeomorph (firstCableAction.action _ (cableEquiv.homeomorph.symm
       (cableEquiv.homeomorph _))) = _
 rw [Homeomorph.symm_apply_apply]

open Lattice.CircleProduct Lattice.Pants Manifold.Surface Manifold.Surface.RiemannSphere
  Manifold.PuncturedBundle

lemma firstCable_inl (c : Circle) (x : Space Lattice.CuspB.cableProfile.pants) :
    firstCableAction.action c (project6 (.inl x)) = project6 (.inl (c*x.1, x.2)) :=
 act_mk c x

open Bars.PantsEquiv Manifold.Surface.PolarCoordinates

lemma rotation_commutes (P Q : Manifold.Surface.DiskFamily smoothStructure (Fin 3)) (s b : Bool)
    (r : Equiv.Perm (Fin 3))
    (L : Pants.HolomorphicCharts P) (R : Pants.HolomorphicCharts Q) (a : Fin 3 → ℤ)
      (H : ∑ i, a i = 0) (c : Circle) (x : Space P) :
    let f := (twistedEquiv P Q s b r L R a H).homeomorph
    f (c*x.1, x.2) = (orientedEquiv s c*(f x).1, (f x).2) := by
 intro F
 let p := (productEquiv P Q s b r L R).homeomorph
 let k := (phase_spec P L a H).rotation
 have d : k (c*x.1, x.2) = (c*(k x).1, x.2) := by
   change ((c*x.1)*_, x.2) = _
   exact Prod.ext (mul_assoc ..) rfl
 change p (k _) = _
 rw [d]
 exact Prod.ext (orientedEquiv_mul c (k x).1 s) rfl

lemma secondCable_inl (c : Circle) (x : Space Lattice.CuspC.innerPants) :
    secondCableAction.action c (project7 (.inl x)) =
    project7 (.inl (c*x.1, x.2)) := by
 obtain ⟨x, rfl⟩ := productEquiv67.homeomorph.surjective x
 have W (x : Space Lattice.CuspB.cableProfile.pants) := cableEquiv_mk (.inl x)
 change secondCableAction.action c (project7 (.inl (productEquiv67.homeomorph x))) = _
 have p :=
   rotation_commutes _ _ false true perm67 CuspB.cableProfile.regular CuspC.regular ![0, -1, 1]
     (by decide) c⁻¹ x
 rw (transparency := .default) [← W, cableActions_conjugate, firstCable_inl, W]
 refine congrArg (fun w => project7 (.inl w)) ?_
 exact p.trans (by rw [orientedEquiv_false, inv_inv]; rfl)

end

end OAI.Geometry.ExoticSphere.CircleAction

namespace OAI.Geometry.ExoticSphere.CircleAction

open Manifold.Surface Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.HorizontalFace Lattice.CuspB.CableAction
  Lattice.CuspB.CableAction.Framing Lattice.CuspB.CableAction.DoubleRotation Lattice.CableFilling
open Manifold.Surface.Squaring Manifold.Surface.PolarCoordinates Bars Bars.Pairing Bars.PantsEquiv
  Lattice.CuspB Lattice.CircleProduct Lattice.Pants Manifold.PuncturedBundle
  Manifold.Surface.RiemannSphere Lattice.CollarWidth
open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Bundle
open scoped ContDiff
noncomputable section

def rotateCircle (c : Circle) :
    HorizontalFace.circlePlaneAtlas.Diffeo HorizontalFace.circlePlaneAtlas :=
 Manifold.Gluing.SmoothStructure.prodCongr (P := circleStructure) (Q := circleStructure)
   (rotation c) (S := planeStructure) (T := planeStructure) (Diffeomorph.refl planeStructure.I ℂ ∞)
local instance : ChartedSpace HorizontalFace.circlePlaneAtlas.H CirclePlane := HorizontalFace.circlePlaneAtlas.charts
lemma mfderiv_rotateCircle (c : Circle) (x : CirclePlane) (w : Model) :
 mfderiv HorizontalFace.circlePlaneAtlas.I HorizontalFace.circlePlaneAtlas.I (rotateCircle c) x
   (standardFrame.basis x w) = standardFrame.basis (rotateCircle c x) w := by
  have h :=
    mfderiv_prodMap (p := x) ((rotation c).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (mdifferentiableAt_id (I := planeStructure.I))
  change mfderiv (circleStructure.prod planeStructure).I (circleStructure.prod planeStructure).I
    (Prod.map (rotation c) id) x ((circleFrame x.1) w.1, w.2) = _
  rw (transparency := .default) [h, mfderiv_id]; exact Prod.ext (circleFrame_equivariant x.1 c w.1) rfl

lemma id_det : 0 < (ContinuousLinearEquiv.refl ℝ Model).toContinuousLinearMap.det := by
 change 0 < LinearMap.det (LinearMap.id : Module.End ℝ Model); simp

def circleFamily : FramedFamily where
 action c := rotateCircle c
 action_local c := (rotateCircle c).isLocalDiffeomorph
 frameHomotopy _ _ := ContinuousLinearEquiv.refl _ _
 smooth_homotopy := contMDiff_const
 det_pos _ _ := id_det
 homotopy_one _ _ := rfl
 homotopy_end _ _ := rfl
 homotopy_start x c w := mfderiv_rotateCircle (circleSquare c) x w
-- Explicitly all three native extension sets.

def cuspTube : Fin 3 → (Manifold.TorusModel.Torus × Manifold.Gluing.Band) → CirclePlane := ![
 (fun p => portsB.collarChart ((1, TorusMatrix.swap.act p.1), p.2)),
 (fun p => portsB.collarChart ((2, TorusMatrix.swap.act p.1), p.2)),
 nodePants.nodeBicollar]

lemma transpose_apply (x : Manifold.TorusModel.Torus) : TorusMatrix.swap.act x = (x.2, x.1) := by
  simp [TorusMatrix.act, TorusMatrix.swap]

lemma cuspTube_eq (i : Fin 3) (x : Manifold.TorusModel.Torus) (t : Manifold.Gluing.Half) :
 planeInclusion nodePants.pants (collar nodePants.pants i x t) = cuspTube i
   (x, Manifold.Gluing.Band.pos t) := by
 fin_cases i
 · change _ = portsB.collarChart ((1, _), _)
   exact (nodePants.fixed_collar ..).trans (by rw [transpose_apply, collarB_one]; rfl)
 · change _ = portsB.collarChart ((2, _), _)
   exact (nodePants.infinity_collar ..).trans (by rw [transpose_apply, collarB_infinity])
 exact nodePants.node_collar ..

lemma cuspTube_local (i : Fin 3) :
    (torusAtlas.prod Manifold.Gluing.bandAtlas).LocalDiffeo HorizontalFace.circlePlaneAtlas
      (cuspTube i) := by
 have h (i : Fin 3) :=
   Manifold.Gluing.SmoothStructure.LocalDiffeo.comp
     (Manifold.Gluing.SmoothStructure.LocalDiffeo.prod
       (Manifold.Gluing.SmoothStructure.LocalDiffeo.comp TorusMatrix.swap.isLocalDiffeomorph
         (Manifold.Gluing.DiscreteProduct.includeFiber_local torusAtlas i))
       Manifold.Gluing.bandAtlas.id_local) (portsB.pullbackCollar.tube_local
       (planeChart_local B) portsB.boundaryMap_local bicollar_local)
 fin_cases i; exact h 1; exact h 2; exact nodePants.nodeBicollar_local

lemma cuspTube_equivariant (i : Fin 3) (x : Manifold.TorusModel.Torus) (c : Circle)
    (d : Manifold.Gluing.Band) :
 cuspTube i ((c*x.1, x.2), d) = rotateCircle c (cuspTube i (x, d)) := by
 fin_cases i
 · change portsB.collarChart _ = rotateCircle c (portsB.collarChart _)
   rw [transpose_apply, transpose_apply, collarB_one, collarB_one]; rfl
 · change portsB.collarChart _ = rotateCircle c (portsB.collarChart _)
   rw [transpose_apply, transpose_apply, collarB_infinity, collarB_infinity]; rfl
 exact Prod.ext rfl rfl

lemma pole_not_mem_region : infty ∉ nodePants.pants.complement := nodePants.infinity_notMem

def totalTube (x : (boundary 3).X × Manifold.Gluing.Band) : CirclePlane :=
  cuspTube x.1.2.1 ((x.1.1, x.1.2.2), x.2)

lemma rotation_smooth {n : ℕ} (T : Manifold.Gluing.OpenManifold n) :
 let Q := circleStructure.prod (circleStructure.prod T.atlas)
 Q.SmoothMap (circleStructure.prod T.atlas) (fun p : Circle ×
     (Circle × T.X) => ((p.1*p.2.1, p.2.2))) := by
 intros Q
 have l : Q.SmoothMap circleStructure fun x => x.1*x.2.1 :=
   (show Q.SmoothMap circleStructure Prod.fst from contMDiff_fst).mul
     (ContMDiff.comp (show (circleStructure.prod T.atlas).SmoothMap circleStructure
         Prod.fst from contMDiff_fst) contMDiff_snd)
 exact l.prodMk (show Q.SmoothMap T.atlas (fun x => x.2.2) from ContMDiff.comp
     (show (circleStructure.prod T.atlas).SmoothMap T.atlas Prod.snd from contMDiff_snd)
     contMDiff_snd)

def modelAction : EquivariantPiece circleFamily (CircleProduct.body nodePants.pants) := by
 let T := DiskFamily.boundaryCircles (Fin 3)
 let h (c : Circle) :
     (CircleProduct.body nodePants.pants).PreservesCollar (CircleProduct.body nodePants.pants)
       (Manifold.Gluing.SmoothStructure.prodCongr (rotation c) (Diffeomorph.refl T.atlas.I T.X ∞))
    (Homeomorph.prodCongr (rotation c).toHomeomorph (Homeomorph.refl nodePants.pants.complement)) := (Manifold.Gluing.CollaredManifold.PreservesCollar.refl nodePants.pants.collaredSurface).prodLeft (C := smoothCircle) (C' := smoothCircle) (show smoothCircle.atlas.Diffeo smoothCircle.atlas from rotation c)
 refine { into := planeInclusion nodePants.pants
          emb := CircleProduct.planeInclusion_closedEmbedding _ pole_not_mem_region
          inner_local := CircleProduct.planeInclusion_local _ pole_not_mem_region
          tube := totalTube
          tube_local := by
            rintro ⟨x, d⟩
            obtain ⟨i, x, rfl⟩ := (CircleProduct.parametrization 3).chart_cover x
            exact Manifold.Gluing.SmoothStructure.LocalDiffeoAt.cancel_right
              (Manifold.Gluing.SmoothStructure.LocalDiffeo.prod
                ((CircleProduct.parametrization 3).chart_local i) Manifold.Gluing.bandAtlas.id_local
                (x, d)) (show (torusAtlas.prod Manifold.Gluing.bandAtlas).LocalDiffeoAt
                HorizontalFace.circlePlaneAtlas (cuspTube i) (x, d) from cuspTube_local i (x, d))
          map_collar := fun ⟨a, i, u⟩ d => cuspTube_eq i (a, u) d
          action c := Homeomorph.prodCongr (rotation c).toHomeomorph (Homeomorph.refl nodePants.pants.complement)
          continuous_action := by
            change Continuous fun p : Circle × Space nodePants.pants => (p.1*p.2.1, p.2.2)
            fun_prop
          inner_invariant := fun c x => ⟨_, (h c|>.map_innerDiffeo x)⟩
          equivariant := fun _ _ => rfl
          boundaryAction c := Manifold.Gluing.SmoothStructure.prodCongr (P := smoothCircle.atlas) (Q := smoothCircle.atlas) (rotation c) (Diffeomorph.refl T.atlas.I T.X ∞)
          action_collar := fun c x t => rfl
          tube_equivariant := fun c x t => cuspTube_equivariant x.2.1 (x.1, x.2.2) c t
          one := fun x => Prod.ext (one_mul x.1) rfl
          comp := fun c b x => Prod.ext (mul_assoc c b x.1) rfl
          ambient_smooth := ?_
          boundary_smooth := ?_ }
 ·
   exact rotation_smooth smoothPlane
 · exact rotation_smooth T

section AnyProd
variable {P : Manifold.Surface.DiskFamily smoothStructure (Fin 3)} (L : Pants.HolomorphicCharts P)

def toModel :
    MarkedEquiv (CircleProduct.body P) (CircleProduct.parametrization 3)
      (CircleProduct.body nodePants.pants) (CircleProduct.parametrization 3) :=
  productEquiv P _ true true (Equiv.refl _) L nodePants.regular

def pantsAction : EquivariantPiece circleFamily (CircleProduct.body P) :=
  EquivariantPiece.transport modelAction (toModel L).preservesCollar

lemma pantsAction_apply (x : Space P) (c : Circle) : (pantsAction L).action c x = (c*x.1, x.2) := by
 apply (toModel L).homeomorph.injective
 change (toModel L).homeomorph ((toModel L).homeomorph.symm (modelAction.action c
       ((toModel L).homeomorph x))) = _
 rw [Homeomorph.apply_symm_apply]
 exact Prod.ext rfl rfl

end AnyProd

open Lattice.AttachingRegions Lattice.FaceDecomposition

def fourthHoleAction : EquivariantPiece circleFamily FourthHoleFilling.filledBody :=
  pantsAction FourthHoleFilling.regular

def cuspAAction : EquivariantPiece circleFamily region3 := pantsAction CuspA.profile.regular

def firstPantsAction : EquivariantPiece circleFamily baseProduct := pantsAction Pants.regular

def secondPantsAction : EquivariantPiece circleFamily baseProduct := firstPantsAction

def cuspBAction : EquivariantPiece circleFamily region4 := pantsAction nodePants.regular

def cuspCAction : EquivariantPiece circleFamily region5 := pantsAction CuspC.nodePants.regular

end

end OAI.Geometry.ExoticSphere.CircleAction
