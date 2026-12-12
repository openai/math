import OAI.Geometry.ExoticSphere.Annulus.EvaluationAlongPaths
import OAI.Geometry.ExoticSphere.Holonomy.DiskReflection
import OAI.Geometry.Skein.EnhancedSewing.SupportedOperations

/-!
Compute a common action of circle inversion on the matrix evaluations of all framed configurations.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.ParallelCores.FramedConfigurations.Reflection
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Skein hiding disk
open Skein.TangleCategory Decomposition Skein.SignedDisk MeridianTrace Skein.FramedFamily
  Skein.EnhancedSewing AnnularWords Holonomy
open Skein.PhasedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG unitInterval Skein.CylinderMovie

/-! ## Connectivity -/

section Connect

private lemma tween_lt {a b c d t : ℝ} (h : t ∈ unitIntervalSet)
    (l : a < c) (r : b < d) :
    (1-t)*a+t*b < (1-t)*c+t*d := by
  rcases h.1.eq_or_lt with e|p
  · simpa [← e] using l
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left l.le (sub_nonneg.mpr h.2))
    (mul_lt_mul_of_pos_left r p)

private def e₀ : V := EuclideanSpace.single 0 (1 : ℝ)

private lemma ok_iff (f : Mat) (b : Bool)
    (p : 0 < y (f vertical)) (q : z (f vertical) = 0) :
    signOK f b ↔ if b then z (f e₀) < 0 else 0 < z (f e₀) := by
  have det : f.det = -(y (f vertical) * z (f e₀)) := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, vertical, y, z, e₀]
    exact Or.inr q
  cases b
  · have : signOK f false ↔ f.det < 0 := by
      simp [signOK]
      exact ⟨fun h => lt_of_le_of_ne h.2 h.1, fun h => ⟨h.ne, h.le⟩⟩
    rw [this, det, neg_neg_iff_pos, mul_pos_iff_of_pos_left p]
    rfl
  · have : signOK f true ↔ 0 < f.det := by unfold signOK; simp; order
    rw [this, det, neg_pos, ← mul_zero (y (f vertical)), mul_lt_mul_iff_right₀ p, mul_zero]
    rfl

private lemma ok_mix {b : Bool} {f g : Mat} {t : ℝ} (ht : t ∈ unitIntervalSet)
    (f₁ : signOK f b) (f₂ : 0 < y (f vertical) ∧ z (f vertical) = 0)
    (g₁ : signOK g b) (g₂ : 0 < y (g vertical) ∧ z (g vertical) = 0) :
    signOK ((1-t) • f + t • g) b := by
  rw [ok_iff _ _ f₂.1 f₂.2] at f₁
  rw [ok_iff _ _ g₂.1 g₂.2] at g₁
  rw [ok_iff]
  · cases b
    · simpa only [mul_zero, add_zero] using! tween_lt ht
        (show 0 < z (f e₀) from f₁) (show 0 < z (g e₀) from g₁)
    · simpa only [mul_zero, add_zero] using! tween_lt ht
        (show z (f e₀) < 0 from f₁) (show z (g e₀) < 0 from g₁)
  · simpa only [mul_zero, add_zero] using! tween_lt ht f₂.1 g₂.1
  · change (1-t) * z (f vertical) + t * z (g vertical) = 0
    rw [f₂.2, g₂.2, mul_zero, mul_zero, add_zero]

variable {w : SignedWords} {a b : FramedConfigurations.FramedPoints w}

private lemma mix_validPositions
    (ia : StrictMono (y ∘ a.pos)) (ib : StrictMono (y ∘ b.pos))
    {t : ℝ} (ht : t ∈ unitIntervalSet) : ValidPositions (mix a.pos b.pos t) := by
  have inc : StrictMono (y ∘ mix a.pos b.pos t) :=
    fun _ _ h => tween_lt ht (ia h) (ib h)
  exact ⟨fun i => mem_ball_zero_iff.mp (convex_ball (0 : V) 1
    (mem_ball_zero_iff.mpr (a.small i))
    (mem_ball_zero_iff.mpr (b.small i))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)),
    inc.injective.of_comp⟩

private lemma sorted
    (ia : StrictMono (y ∘ a.pos)) (ib : StrictMono (y ∘ b.pos))
    (ba : a.VerticallyFramed) (bb : b.VerticallyFramed) : Nonempty (FramedPath a b) := by
  let p (t : ℝ) : FramedConfigurations.FramedPoints w :=
    let h := FramedPath.ease_mem t
    let fits := mix_validPositions ia ib h
    ⟨mix a.pos b.pos (CylinderMovie.transition t), (1-CylinderMovie.transition t) • a.f + CylinderMovie.transition t • b.f,
      fun i => ok_mix h (a.ok i) (ba i) (b.ok i) (bb i),
      fits.1, fits.2⟩
  refine ⟨p, ?_, ?_, ⟨fun i t _ => smoothAt_mix (FramedPath.ease_smoothAt t).smoothGermWithin
    (smoothAt_const _).smoothGermWithin (smoothAt_const _).smoothGermWithin, ?_⟩⟩
  · exact FramedPoints.ext (by simp [p, transition_zero])
      (by simp [p, transition_zero]; exact funext fun i => zero_smul ℝ (b.f i))
  · exact FramedPoints.ext (by simp [p, transition_one])
      (by simp [p, transition_one]; exact funext fun i => zero_smul ℝ (a.f i))
  intro i t _
  have e := (FramedPath.ease_smoothAt t).smoothGermWithin (s := unitIntervalSet)
  exact ((((smoothAt_const (B := R) (1 : ℝ)).smoothGermWithin.sub e).smul
    (smoothAt_const (B := vec Mat) (a.f i)).smoothGermWithin).add
    (e.smul (smoothAt_const (B := vec Mat) (b.f i)).smoothGermWithin))

lemma exists_configPath (a b : FramedConfigurations.FramedPoints w) :
    Nonempty (FramedPath a b) := by
  obtain ⟨x, s, se, ⟨p⟩⟩ := normalize a
  obtain ⟨z, t, te, ⟨q⟩⟩ := normalize b
  have ix := s.inc; rw [se] at ix
  have iz := t.inc; rw [te] at iz
  obtain ⟨r⟩ := sorted ix iz s.vertical t.vertical
  exact ⟨p.cat (r.cat q.reverse)⟩

end Connect

/-! ## Bare disk connectivity and transport -/

variable {S : PhasedCategories} {h : PhaseMode}

section Paths

variable {w : SignedWords} {A : CylinderAlgebra .bare}
  {p q : Fin w.n → Holonomy.disk.surface.X} {x y : EnhancedSewing.PhasedTangle
      (nil .bare Holonomy.disk.cylinder)}

private lemma drag {F G : ProductChart} {x : I → EnhancedSewing.PhasedTangle (nil h F.cylinder)}
    (u : UnaryOp (nil h F.cylinder) (nil h G.cylinder)) (hx : SmoothMotion x) :
    SmoothMotion (u.obj ∘ x) :=
  (InsertionFamily.const (phasedUnary u)).plot.insert_plot (fun t _ => decoratedTangle (x t))
    (fun _ => hx)

lemma path (H : PhasedComparison S A)
    (P : RealizesWord Holonomy.disk w p x) (Q : RealizesWord Holonomy.disk w q y) :
    ∃ pt : I → Fin w.n → Holonomy.disk.surface.X, ∃ z : I → EnhancedSewing.PhasedTangle
      (nil .bare Holonomy.disk.cylinder),
      (∀ t, RealizesWord Holonomy.disk w (pt t) (z t)) ∧ Continuous pt ∧ SmoothMotion z ∧
      pt 0 = p ∧ pt 1 = q ∧ z 0 = x ∧ z 1 = y := by
  let go := toPlate.unaryOperation S .bare
  let back := fromPlate.unaryOperation S .bare
  have round (x) : back.obj (go.obj x) = x :=
    (Exchange.cancel H Holonomy.disk unitDisk toPlate.toCylinderPlacement fromPlate.toCylinderPlacement fromPlate_toPlate x x 0).1
  have pt_round (p : Fin w.n → Holonomy.disk.surface.X) :
      fromPlate.base ∘ (toPlate.base ∘ p) = p :=
    funext fun _ => ofRoundDisk_toRoundDisk _
  obtain ⟨a, ap, ax⟩ := FramedPoints.exists_framedPoints (P.shift toPlate S)
  obtain ⟨b, bq, by_⟩ := FramedPoints.exists_framedPoints (Q.shift toPlate S)
  obtain ⟨r⟩ := exists_configPath a b
  refine ⟨fun t => fromPlate.base ∘ (r.curve t).pt, fun t => back.obj (r.curve t).wire,
    fun _ => (r.curve _).pearls.shift fromPlate S,
    continuous_pi fun i => fromPlate.cont.comp (r.smoothFrames.pt_ct i).domRestrict,
    drag (F := unitDisk) (G := Holonomy.disk) back r.wire_smoothMotion, ?_, ?_, ?_, ?_⟩ <;>
      simp only [show (0 : I).val = 0 from rfl, show (1 : I).val = 1 from rfl, r.left, r.right]
  · rw [ap]; exact pt_round p
  · rw [bq]; exact pt_round q
  · rw [ax]; exact round x
  · rw [by_]; exact round y

end Paths

section Pairs

variable {u v w : Word h}
  {p : Fin u.n → Holonomy.disk.surface.X} {q : Fin v.n → Holonomy.disk.surface.X}
    {r : Fin w.n → Holonomy.disk.surface.X}
  {x y z : EnhancedSewing.PhasedTangle (nil h Holonomy.disk.cylinder)}
    (l : StrandRepresentation Holonomy.disk S h)

/-- Charge after reflection, typed as the same shape (dual words have the same length). -/
def matrixOfHom (P : RealizesWord Holonomy.disk u p x) (Q : RealizesWord Holonomy.disk v q y) :
    (Holonomy.disk.SurfaceCategory S h).cohomology x y →ₗ[ℂ] RepHom u v :=
  (l.matrix (P.reflect S) (Q.reflect S)).comp (S.one (reflectOnDisk S h)).mapCohomology.toLinearMap

lemma matrixOfHom_mk (P : RealizesWord Holonomy.disk u p x) (Q : RealizesWord Holonomy.disk v q y)
    (f) :
    matrixOfHom l P Q f =
      l.matrix (P.reflect S) (Q.reflect S) ((S.one (reflectOnDisk S h)).mapCohomology f) := rfl

lemma matrixOfHom_one (P : RealizesWord Holonomy.disk u p x) :
    matrixOfHom l P P ((Holonomy.disk.SurfaceCategory S h).one x) = 1 := by
  rw [matrixOfHom_mk, Morita.QuasiFunctor.mapCohomology_one, l.zoom_one]

lemma matrixOfHom_mul (P : RealizesWord Holonomy.disk u p x) (Q : RealizesWord Holonomy.disk v q y)
    (Pz : RealizesWord Holonomy.disk w r z) (f : (Holonomy.disk.SurfaceCategory S h).cohomology y z)
    (g : (Holonomy.disk.SurfaceCategory S h).cohomology x y) :
    matrixOfHom l P Pz (f ⋄ g) = matrixOfHom l Q Pz f * matrixOfHom l P Q g := by
  rw [matrixOfHom_mk, Morita.QuasiFunctor.mapCohomology_mul, l.zoom_mul _ (Q.reflect S)]
  rfl

lemma matrixOfHom_graded (P : RealizesWord Holonomy.disk u p x)
    (Q : RealizesWord Holonomy.disk v q y)
    {f : (Holonomy.disk.SurfaceCategory S h).cohomology x y} {d} (nd : d ≠ 0)
      (hf : Morita.Homogeneous d f) :
    matrixOfHom l P Q f = 0 :=
  l.map_eq_zero_of_degree_ne (i := (P.reflect S).framedWord) (j := (Q.reflect S).framedWord) _ nd
    ((S.one (reflectOnDisk S h)).mapCohomology.map_degree hf)

/-- Connection by an arrow both readings take to 1. -/
def ConnectedByTransport (l : StrandRepresentation Holonomy.disk S h) : Prop :=
  ∀ ⦃u : Word h⦄ ⦃p q x y⦄ (P : RealizesWord Holonomy.disk u p x)
    (Q : RealizesWord Holonomy.disk u q y),
    ∃ f, l.matrix P Q f = 1 ∧ matrixOfHom l P Q f = 1

lemma linked_bare {m : WireTransport S .bare} {A : CylinderAlgebra .bare} (H : PhasedComparison S A)
    (fl : FunctorialTransport m) (z : RespectsMotion Holonomy.disk m) :
      ConnectedByTransport z.toStrandRepresentation := by
  intro u p q x y P Q
  obtain ⟨pt, c, buds, ct, hc, rfl, rfl, rfl, rfl⟩ := path H P Q
  refine ⟨_, z.motion buds ct hc, ?_⟩
  have d := drag (F := Holonomy.disk) (G := Holonomy.disk) (reflectOnDisk S .bare) hc
  rw [matrixOfHom_mk, fl.one _ _ _ d]
  exact z.motion (fun t => (buds t).reflect S)
    (continuous_pi fun i => diskReflection.reflection.cont.comp (continuous_pi_iff.mp ct i)) d

end Pairs

section Lit

private lemma forget_reflection (S : PhasedCategories) :
    (reflectOnDisk S .lifted).forget = reflectOnDisk S .bare := by
  obtain ⟨l, ld⟩ :=
    S.emptyBoundaryOps.unary_supported .lifted _ _ (into Holonomy.disk Holonomy.disk
        diskReflection.reflection)
  obtain ⟨b, bd⟩ :=
    S.emptyBoundaryOps.unary_supported .bare _ _ (into Holonomy.disk Holonomy.disk
        diskReflection.reflection)
  exact UnaryOp.forget_eq ld bd (congrArg Manifold.Collars.OrientedEmbedding.f (l.trans b.symm))

private lemma matrixOfHom_eq {l : StrandRepresentation Holonomy.disk S h} {u v : Word h}
    {p q x y} (P : RealizesWord Holonomy.disk u p x) (Q : RealizesWord Holonomy.disk v q y)
    {a} (e : a = reflectOnDisk S h)
    (P' : RealizesWord Holonomy.disk (RepresentationTheory.Algebraic.dual u)
        (diskReflection.reflection.base ∘ p) (a.obj x))
    (Q' : RealizesWord Holonomy.disk (RepresentationTheory.Algebraic.dual v)
        (diskReflection.reflection.base ∘ q) (a.obj y)) (f) :
    l.matrix P' Q' ((S.one a).mapCohomology f) = matrixOfHom l P Q f := by
  subst a; rfl

variable {T : TangleCategories} {L : PhaseLift T} {d : PhaseErasure L.phased}
  {b : CylinderOps} {m : ∀ h, WireTransport L.phased h} {D : ∀ h,
      AnnularModelAt L.phased b models h}
  {B : ∀ h, DiskModelReader (m h) (D h)}

lemma linked_lit (tr : d.Traces L) (t : DiskModelReader.CompatibleErasure d B)
    (h : ConnectedByTransport (B .bare).toStrandRepresentation) :
    ConnectedByTransport (B .lifted).toStrandRepresentation := by
  intro u p q x y P Q
  obtain ⟨g, one, two⟩ :=
    h (DiskModelReader.realizesWord_forget P) (DiskModelReader.realizesWord_forget Q)
  obtain ⟨f, rfl⟩ := (t.ff x y).surjective g
  refine ⟨f, (t.forget_matrix _ _ _).trans one, ?_⟩
  rw [matrixOfHom_mk, t.forget_matrix, tr.erase_one]
  exact (matrixOfHom_eq (DiskModelReader.realizesWord_forget P)
      (DiskModelReader.realizesWord_forget Q) (forget_reflection _)
    (DiskModelReader.realizesWord_forget (P.reflect L.phased)) (DiskModelReader.realizesWord_forget (Q.reflect L.phased)) _).trans two

end Lit

section Under

variable {u v : Word h}
  {p : Fin u.n → Holonomy.disk.surface.X} {q : Fin v.n → Holonomy.disk.surface.X}
  {x y : EnhancedSewing.PhasedTangle (nil h Holonomy.disk.cylinder)}
    (l : StrandRepresentation Holonomy.disk S h)

private lemma grade_zero (P : RealizesWord Holonomy.disk u p x)
    (Q : RealizesWord Holonomy.disk v q y)
    (f : (Holonomy.disk.SurfaceCategory S h).cohomology x y) :
    ∃ g, Morita.Homogeneous 0 g ∧ l.matrix P Q g = l.matrix P Q f ∧ matrixOfHom l P Q g =
      matrixOfHom l P Q f := by
  induction f using ((Holonomy.disk.SurfaceCategory S h).homComplex ..).coh.cx.toGrading.induction with
  | H d f hf =>
    by_cases nd : d = 0
    · subst d; exact ⟨f, hf, rfl, rfl⟩
    exact ⟨0, .zero, (map_zero _).trans (l.map_eq_zero_of_degree_ne (i := P.framedWord)
          (j := Q.framedWord) _ nd hf).symm,
      (map_zero _).trans (matrixOfHom_graded l P Q nd hf).symm⟩
  | A _ _ h k =>
    obtain ⟨f, hf, fe, fs⟩ := h
    obtain ⟨g, hg, ge, gs⟩ := k
    exact ⟨f+g, hf.add hg, by rw [map_add, fe, ge, map_add], by rw [map_add, fs, gs, map_add]⟩

private lemma same (P : RealizesWord Holonomy.disk u p x) (Q : RealizesWord Holonomy.disk v q y)
    {f g : (Holonomy.disk.SurfaceCategory S h).cohomology x y} (e : l.matrix P Q f =
        l.matrix P Q g) :
    matrixOfHom l P Q f = matrixOfHom l P Q g := by
  obtain ⟨f', hf, fe, fs⟩ := grade_zero l P Q f
  obtain ⟨g', hg, ge, gs⟩ := grade_zero l P Q g
  obtain rfl := l.ext_elem (i := P.framedWord) (j := Q.framedWord) hf hg
    (fe.trans (e.trans ge.symm))
  exact fs.symm.trans gs

lemma common (h : ConnectedByTransport l) (P : RealizesWord Holonomy.disk u p x)
    (Q : RealizesWord Holonomy.disk v q y)
    {p' q' x' y'}
    (P' : RealizesWord Holonomy.disk u p' x') (Q' : RealizesWord Holonomy.disk v q' y')
    {f g} (e : l.matrix P Q f = l.matrix P' Q' g) :
    matrixOfHom l P Q f = matrixOfHom l P' Q' g := by
  obtain ⟨a, ao, as'⟩ := h P' P
  obtain ⟨b, bo, bs⟩ := h Q Q'
  have tmp : l.matrix P' Q' (b ⋄ f ⋄ a) = l.matrix P' Q' g := by
    rw [l.zoom_mul _ Q, l.zoom_mul _ P, bo, ao, Matrix.one_mul, Matrix.mul_one, e]
  have t := same l P' Q' tmp
  rwa [matrixOfHom_mul _ _ Q, matrixOfHom_mul _ _ P, bs, as', Matrix.one_mul, Matrix.mul_one] at t

end Under

open OAI.RepresentationTheory.Algebraic

private lemma dual_cat (u v : Word h) :
    dual (u.append v) = (dual u).append (dual v) := by
  apply Word.signs_injective
  apply congrArg (Signs.mk _)
  funext i
  change (!Fin.append u.sign v.sign i) =
    Fin.append (fun k => !u.sign k) (fun k => !v.sign k) i
  change Fin (u.n + v.n) at i
  induction i using Fin.addCases
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]

private lemma dual_dual (u : Word h) :
    dual (dual u) = u :=
  Word.signs_injective
    (congrArg (Signs.mk _) (funext fun i => Bool.not_not (u.sign i)))

private lemma matrix_congr (l : StrandRepresentation Holonomy.disk S h)
    {u v u' v' : Word h} {p q p' q' x y x' y'}
    (P : RealizesWord Holonomy.disk u p x) (Q : RealizesWord Holonomy.disk v q y)
    (P' : RealizesWord Holonomy.disk u' p' x') (Q' : RealizesWord Holonomy.disk v' q' y') {f g}
    (hu : u = u') (hv : v = v') (hp : HEq p p') (hq : HEq q q')
    (hx : x = x') (hy : y = y') (he : HEq f g) :
    HEq (l.matrix P Q f) (l.matrix P' Q' g) := by
  subst u' v' x' y'
  cases hp; cases hq; cases he; rfl

private abbrev place := into Holonomy.disk Holonomy.disk diskReflection.reflection

private lemma invol : Involutive place.f := by
  intro y
  obtain ⟨x, rfl⟩ := Holonomy.disk.surjective y
  rw [show place = into Holonomy.disk Holonomy.disk diskReflection.reflection from rfl, into_frame,
      into_frame]
  exact congrArg Holonomy.disk.chart.f
    (congrArg (fun a => a.place.f x) diskReflection.involutive)

private lemma base_invol {n : ℕ} (p : Fin n → Holonomy.disk.surface.X) :
    diskReflection.reflection.base ∘ (diskReflection.reflection.base ∘ p) = p :=
  congrArg (fun a => a.base ∘ p) diskReflection.involutive

private lemma side_l :
    place.f ∘ diskPair.l.toCylinderPlacement.f = diskPair.l.toCylinderPlacement.f ∘ place.f := by
  funext y
  obtain ⟨x, rfl⟩ := Holonomy.disk.surjective y
  rw [Function.comp_apply, Function.comp_apply, DirectEmbedding.toCylinderPlacement, place,
    into_frame, into_frame, into_frame, into_frame]
  rfl

private lemma side_r :
    place.f ∘ diskPair.r.toCylinderPlacement.f = diskPair.r.toCylinderPlacement.f ∘ place.f := by
  funext y
  obtain ⟨x, rfl⟩ := Holonomy.disk.surjective y
  rw [Function.comp_apply, Function.comp_apply, DirectEmbedding.toCylinderPlacement, place,
    into_frame, into_frame, into_frame, into_frame]
  rfl

private lemma base_pair {n k : ℕ} (p : Fin n → Holonomy.disk.surface.X)
    (q : Fin k → Holonomy.disk.surface.X) :
    diskReflection.reflection.base ∘ Fin.append (diskPair.l.base ∘ p) (diskPair.r.base ∘ q) =
    Fin.append (diskPair.l.base ∘ (diskReflection.reflection.base ∘ p))
      (diskPair.r.base ∘ (diskReflection.reflection.base ∘ q)) := by
  funext i
  induction i using Fin.addCases <;>
    simp only [Function.comp_apply, Fin.append_left, Fin.append_right] <;> rfl

section Box

variable (l : StrandRepresentation Holonomy.disk S h) (ir : l.TensorCompatible)
    {u v u' v' : Word h}
    {p : Fin u.n → Holonomy.disk.surface.X} {q : Fin v.n → Holonomy.disk.surface.X}
    {p' : Fin u'.n → Holonomy.disk.surface.X} {q' : Fin v'.n → Holonomy.disk.surface.X}
    {x y x' y' : EnhancedSewing.PhasedTangle (nil h Holonomy.disk.cylinder)}
    (P : RealizesWord Holonomy.disk u p x) (Q : RealizesWord Holonomy.disk v q y)
    (P' : RealizesWord Holonomy.disk u' p' x') (Q' : RealizesWord Holonomy.disk v' q' y')
    (f : (Holonomy.disk.SurfaceCategory S h).cohomology x y)
      (g : (Holonomy.disk.SurfaceCategory S h).cohomology x' y')

include ir

lemma matrix_box :
    l.matrix (P.join P' diskPair S) (Q.join Q' diskPair S)
      ((S.binaryOp (diskPair.two S h)).mapCohomology₂ f g) =
    wordReindexedKron (l.matrix P Q f) (l.matrix P' Q' g) := by
  ext i j
  obtain ⟨⟨i, k⟩, rfl⟩ := (appendEquiv v v').surjective i
  obtain ⟨⟨j, d⟩, rfl⟩ := (appendEquiv u u').surjective j
  exact (ir.binary diskPair P.framedWord Q.framedWord P'.framedWord Q'.framedWord f g
    (P.join P' diskPair S) (Q.join Q' diskPair S) i j k d).trans
      (wordReindexedKron_apply (l.matrix P Q f) (l.matrix P' Q' g) _ _ _ _).symm

variable {A : CylinderAlgebra h} (H : PhasedComparison S A)
include H

lemma matrixOfHom_box :
    matrixOfHom l (P.join P' diskPair S) (Q.join Q' diskPair S)
      ((S.binaryOp (diskPair.two S h)).mapCohomology₂ f g) =
    wordReindexedKron (matrixOfHom l P Q f) (matrixOfHom l P' Q' g) := by
  obtain ⟨o, bin⟩ := Exchange.binary H diskPair diskPair place side_l side_r
  simp only [matrixOfHom_mk]
  have z := matrix_congr l ((P.join P' diskPair S).reflect S)
    ((Q.join Q' diskPair S).reflect S)
    ((P.reflect S).join (P'.reflect S) diskPair S)
    ((Q.reflect S).join (Q'.reflect S) diskPair S)
    (dual_cat ..) (dual_cat ..)
    (heq_of_eq (base_pair p p')) (heq_of_eq (base_pair q q'))
    (o ..) (o ..) (bin _ _ _ _ f g)
  refine (eq_of_heq z).trans ?_
  exact matrix_box l ir (P.reflect S) (Q.reflect S) (P'.reflect S) (Q'.reflect S)
    ((S.one (reflectOnDisk S h)).mapCohomology f) ((S.one (reflectOnDisk S h)).mapCohomology g)

omit ir in
lemma matrixOfHom_reflect :
    matrixOfHom l (P.reflect S) (Q.reflect S)
      ((S.one (reflectOnDisk S h)).mapCohomology f) =
    l.matrix P Q f := by
  obtain ⟨i, j, e⟩ := Exchange.cancel H Holonomy.disk Holonomy.disk place place invol x y f
  rw [matrixOfHom_mk]
  exact eq_of_heq (matrix_congr l _ _ P Q
    (dual_dual u) (dual_dual v)
    (heq_of_eq (base_invol p)) (heq_of_eq (base_invol q))
    i j e)

end Box

variable {u v : Word .lifted}

private lemma cut (r : RepresentationTheory.MixedTensor.Contractions.SignedPermutation u v)
    {p : Fin v.n → Holonomy.disk.surface.X} {x}
    (P : RealizesWord Holonomy.disk v p x) :
    RealizesWord Holonomy.disk u (p ∘ r.loc) x := by
  obtain ⟨c, pe, h⟩ := P
  exact ⟨c, ⟨pe.inj.comp r.loc.injective,
    fun _ => by rw [pe.hit,r.loc.surjective.range_comp],
    fun _ => (pe.sign _).trans (r.sign _)⟩, h⟩

section MatrixReflection
variable {b : CylinderOps} {m : WireTransport S .lifted} {D : AnnularModelAt S b models .lifted}
    (B : DiskModelReader m D) (link : ConnectedByTransport B.toStrandRepresentation)

lemma matrix_readout_surjective (M : RepHom u v) (hM : Intertwines u v M) :
    ∃ f, B.matrix (B.realizesWord u) (B.realizesWord v) f = M := by
  obtain ⟨f, _, e⟩ := (B.range (B.realizesWord u).framedWord (B.realizesWord v).framedWord _).mp hM
  exact ⟨f, e⟩

def reflectedMatrix (M : RepHom u v) (hM : Intertwines u v M) : RepHom u v :=
  matrixOfHom B.toStrandRepresentation (B.realizesWord u) (B.realizesWord v)
    (matrix_readout_surjective B M hM).choose

include link

lemma read {p q x y} (P : RealizesWord Holonomy.disk u p x) (Q : RealizesWord Holonomy.disk v q y)
    (f : (Holonomy.disk.SurfaceCategory S .lifted).cohomology x y)
    {M} (hM : Intertwines u v M) (e : B.matrix P Q f = M) :
    reflectedMatrix B M hM = matrixOfHom B.toStrandRepresentation P Q f :=
  common _ link (B.realizesWord u) (B.realizesWord v) P Q
    ((matrix_readout_surjective B M hM).choose_spec.trans e.symm)

variable {A : CylinderAlgebra .lifted} (H : PhasedComparison S A)

private lemma perm (r : RepresentationTheory.MixedTensor.Contractions.SignedPermutation u v) :
    reflectedMatrix B _ r.intertwines_perm = r.perm := by
  let P := B.realizesWord v
  let f := (Holonomy.disk.SurfaceCategory S .lifted).one (D.words.obj v)
  have e : B.matrix (cut r P) P f = r.perm := by
    ext i j
    rw [RepresentationTheory.MixedTensor.Contractions.SignedPermutation.perm_apply]
    simp only [eq_comm (a := i ∘ r.loc)]
    exact B.permutation (cut r P) P r.loc rfl i j
  rw [read B link _ _ _ r.intertwines_perm e, matrixOfHom_mk]
  unfold f
  rw [Morita.QuasiFunctor.mapCohomology_one]
  ext i j
  rw [RepresentationTheory.MixedTensor.Contractions.SignedPermutation.perm_apply]
  simp only [eq_comm (a := i ∘ r.loc)]
  exact B.permutation ((cut r P).reflect S) (P.reflect S) r.loc rfl i j

include H

def reflectedAction : RepresentationTheory.MixedTensor.Contractions.TensorAutomorphism where
  transform := reflectedMatrix B
  intertwines_transform M hM := (RepresentationTheory.MixedTensor.Contractions.intertwines_dual_iff _ _ _).mp
    (B.toStrandRepresentation.intertwines_zoom ((B.realizesWord _).reflect S) ((B.realizesWord _).reflect S) _)
  smul {u v} M hM c := by
    obtain ⟨f, e⟩ := matrix_readout_surjective B M hM
    rw [read B link _ _ _ hM e, read B link _ _ _
        (RepresentationTheory.MixedTensor.Contractions.intertwines_smul c hM) (show
      B.matrix (B.realizesWord u) (B.realizesWord v) (c • f) = c • M by rw [map_smul, e]), map_smul]
  one u :=
    (read B link _ _ _ (RepresentationTheory.MixedTensor.Contractions.intertwines_one u) (B.zoom_one (B.realizesWord u))).trans (matrixOfHom_one _ (B.realizesWord u))
  mul {u v w} M N hM hN := by
    obtain ⟨f, e⟩ := matrix_readout_surjective B M hM
    obtain ⟨g, d⟩ := matrix_readout_surjective B N hN
    have z := B.zoom_mul (B.realizesWord u) (B.realizesWord v) (B.realizesWord w) f g
    rw [e, d] at z
    rw [read B link _ _ _ hM e, read B link _ _ _ hN d, read B link _ _ _
        (RepresentationTheory.MixedTensor.Contractions.intertwines_mul hM hN) z,
      matrixOfHom_mul _ _ (B.realizesWord v)]
  box {u v w z} M N hM hN := by
    obtain ⟨f, e⟩ := matrix_readout_surjective B M hM
    obtain ⟨g, d⟩ := matrix_readout_surjective B N hN
    have k :=
      matrix_box _ B.tensorCompatible (B.realizesWord u) (B.realizesWord v) (B.realizesWord w)
        (B.realizesWord z) f g
    rw [e, d] at k
    rw [read B link _ _ _ hM e, read B link _ _ _ hN d, read B link _ _ _
        (RepresentationTheory.MixedTensor.Contractions.intertwines_box hM hN) k]
    exact matrixOfHom_box _ B.tensorCompatible _ _ _ _ _ _ H
  perm := perm B link

def reversal : ReflectionRule B.toStrandRepresentation where
  reflection := reflectedAction B link H
  involutive := by
    intro u v M hM
    obtain ⟨f, e⟩ := matrix_readout_surjective B M hM
    exact (read B link ((B.realizesWord u).reflect S) ((B.realizesWord v).reflect S)
      ((S.one (reflectOnDisk S .lifted)).mapCohomology f)
      ((reflectedAction B link H).intertwines_transform_dual M hM)
      (read B link _ _ _ hM e).symm).trans
      ((matrixOfHom_reflect _ _ _ _ H).trans e)
  matrix_reflect P Q f := (read B link P Q f (B.toStrandRepresentation.intertwines_zoom P Q f) rfl).symm

end MatrixReflection

variable {T : TangleCategories} {L : PhaseLift T} {d : PhaseErasure L.phased}
  {b : CylinderOps} {m : ∀ h, WireTransport L.phased h} {D : ∀ h,
      AnnularModelAt L.phased b models h}

def inversionComparison
    (B : ∀ h, DiskModelReader (m h) (D h))
    (tr : d.Traces L) (t : DiskModelReader.CompatibleErasure d B)
    (fl : FunctorialTransport (m .bare))
    {A : CylinderAlgebra .bare} {A' : CylinderAlgebra .lifted} (H : PhasedComparison L.phased A)
      (H' : PhasedComparison L.phased A') :
    ReflectionRule (B .lifted).toStrandRepresentation :=
  reversal _ (linked_lit tr t (linked_bare H fl (B .bare).toRespectsMotion)) H'

end Annulus.ParallelCores.FramedConfigurations.Reflection

end

end OAI.Geometry.ExoticSphere
