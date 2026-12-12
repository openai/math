import OAI.Geometry.Skein.BallGerm.BallRealization
import OAI.Geometry.Skein.CylinderMovie.MovieWeights
import OAI.Geometry.Skein.SignedDisk.BallEvaluation

/-!
Splicing descends to the graded movie module and gives a cylinder algebra for both choices of phase
data.
-/

namespace OAI.Geometry.Skein.CylinderMovie

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
variable {x y z w : DecoratedTangle b}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

def zeroDifferentialEquiv {V : Type} [AddCommGroup V] [Module ℂ V] (d : Grading ℂ V) :
    V ≃ₗ[ℂ] Morita.Cohomology (Cochain.zeroDifferential d) :=
  let X := Cochain.zeroDifferential d
  let f : V →ₗ[ℂ] Morita.Cohomology X := {
    toFun v := X.cl v rfl
    map_add' _ _ := X.cl_add rfl rfl
    map_smul' _ _ := X.cl_smul rfl _
  }
  LinearEquiv.ofBijective f ⟨fun _ _ e =>
    let ⟨_, h⟩ := (X.cl_eq ..).mp e
    sub_eq_zero.mp h.symm, fun y =>
    let ⟨v, _, h⟩ := X.surj y
    ⟨v, h⟩⟩

variable [HasMovieOperations]

abbrev leftSplice (a : Movie K y z) (x : DecoratedTangle b) :
    CylinderMovie.SkeinModule K x y →ₗ[ℂ] CylinderMovie.SkeinModule K x z :=
  (splice_laysR a x).linear

abbrev rightSplice (z : DecoratedTangle b) (g : Movie K x y) :
    CylinderMovie.SkeinModule K y z →ₗ[ℂ] CylinderMovie.SkeinModule K x z :=
  (splice_laysL z g).linear

lemma leftSplice_right (a : Movie K y z) (g : Movie K x y) :
    leftSplice a x (classOf g) = rightSplice z g (classOf a) := by
  rw [leftSplice, rightSplice, InducedByPlacement.linear_classOf, InducedByPlacement.linear_classOf]

lemma leftSplice_respectsRelations :
    BallGerm.RespectsRelations (fun a : Movie K y z => leftSplice a x) where
  motion m := skeinModule_ext fun g => by
    rw [leftSplice_right, leftSplice_right, classOf_respectsRelations.motion m]
  swap s := skeinModule_ext fun g => by
    rw [LinearMap.smul_apply, leftSplice_right, leftSplice_right,
      classOf_respectsRelations.swap s, map_smul]
  edit e := skeinModule_ext fun g => by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      leftSplice_right, leftSplice_right, leftSplice_right,
      classOf_respectsRelations.edit e, map_add, map_smul, map_smul]

def moduleSplice :
    CylinderMovie.SkeinModule K y z →ₗ[ℂ] CylinderMovie.SkeinModule K x y →ₗ[ℂ]
      CylinderMovie.SkeinModule K x z :=
  leftSplice_respectsRelations.lift

lemma moduleSplice_classOf (a : Movie K y z) (g : Movie K x y) :
    moduleSplice (classOf a) (classOf g) = classOf (splice a g) := by
  rw [moduleSplice, RespectsRelations.lift_classOf, leftSplice, InducedByPlacement.linear_classOf]

lemma moduleSplice_left (f : CylinderMovie.SkeinModule K x y) :
    moduleSplice (classOf (idle K y)) f = f := by
  induction f using skeinModule_induction with
  | onGenerator => rw [moduleSplice_classOf,(idle_splice ..).class_eq]
  | zero => rw [map_zero]
  | add => simp only [map_add, *]
  | smul => simp only [map_smul, *]

lemma moduleSplice_right (f : CylinderMovie.SkeinModule K x y) :
    moduleSplice f (classOf (idle K x)) = f := by
  induction f using skeinModule_induction with
  | onGenerator => rw [moduleSplice_classOf,(splice_idle ..).class_eq]
  | zero => simp
  | add => simp only [map_add,LinearMap.add_apply, *]
  | smul => simp only [map_smul,LinearMap.smul_apply, *]

lemma moduleSplice_assoc
    (f : CylinderMovie.SkeinModule K z w) (g : CylinderMovie.SkeinModule K y z)
      (k : CylinderMovie.SkeinModule K x y) :
    moduleSplice (moduleSplice f g) k = moduleSplice f (moduleSplice g k) := by
  induction f using skeinModule_induction
  case onGenerator =>
    induction g using skeinModule_induction
    case onGenerator =>
      induction k using skeinModule_induction
      case onGenerator =>
        simp only [moduleSplice_classOf]
        exact (splice_assoc ..).class_eq
      all_goals simp [*]
    all_goals simp [*]
  all_goals simp [*]

structure AdmitsGrading (K : BallOperations) : Prop where
  shift : ExoticSphere.SurfaceDegree.CompatibleShift K
  refl : ReparamRefl K

variable [IsotopyAndCompression]

namespace AdmitsGrading

variable (cnd : AdmitsGrading K)

omit [HasMovieOperations] in
include cnd in
lemma weighed (x y : DecoratedTangle b) : HomogeneousRelations K (strip x y) :=
  homogeneousRelations_of_ready cnd.shift cnd.refl movie_ready

abbrev grading (x y : DecoratedTangle b) : Grading ℂ (CylinderMovie.SkeinModule K x y) :=
  (cnd.weighed x y).levels (boundaryShift b)

omit [HasMovieOperations] in
lemma classOf_mem_grading (a : Movie K x y) :
    classOf a ∈ (cnd.grading x y).component (CylinderMovie.degree a) :=
  (cnd.weighed x y).levels_classOf _ a

omit [HasMovieOperations] in
lemma grading_induction {g : Bidegree} {motive : CylinderMovie.SkeinModule K x y → Prop}
    (a : CylinderMovie.SkeinModule K x y) (ha : a ∈ (cnd.grading x y).component g)
    (onGenerator : ∀ b, CylinderMovie.degree b = g → motive (classOf b))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (t : ℂ) x, motive x → motive (t • x)) : motive a := by
  rw [grading, HomogeneousRelations.levels_H] at ha
  refine Submodule.span_induction (p := fun a _ => motive a) ?_ zero
    (fun x y _ _ => add x y) (fun t x _ => smul t x) ha
  rintro _ ⟨b, h, rfl⟩
  exact onGenerator b (eq_sub_iff_add_eq.mp h)

lemma grading_splice {f : CylinderMovie.SkeinModule K y z} {g : CylinderMovie.SkeinModule K x y}
    {i j}
    (hf : f ∈ (cnd.grading y z).component i) (hg : g ∈ (cnd.grading x y).component j) :
    moduleSplice f g ∈ (cnd.grading x z).component (i+j) := by
  refine cnd.grading_induction (motive := fun f => moduleSplice f g ∈ (cnd.grading x z).component
      (i+j))
    f hf ?_ ?_ ?_ ?_
  · rintro f rfl
    refine cnd.grading_induction
      (motive := fun g => moduleSplice (classOf f) g ∈ (cnd.grading x z).component (CylinderMovie.degree f+j)) g hg ?_ ?_ ?_ ?_
    · rintro g rfl
      rw [moduleSplice_classOf, ← degree_splice]
      exact cnd.classOf_mem_grading _
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro _ _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
  · rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · intro _ _ hx hy; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
  · intro _ _ hx; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ hx

abbrev complex (x y : DecoratedTangle b) := Cochain.zeroDifferential (cnd.grading x y)

def pair (x y z : DecoratedTangle b) :
    Pairing (cnd.complex y z) (cnd.complex x y) (cnd.complex x z) where
  e := moduleSplice
  deg _ _ _ _ hf hg := cnd.grading_splice hf hg
  diff {i f} _ g := by
    change CylinderMovie.SkeinModule K y z at f
    change CylinderMovie.SkeinModule K x y at g
    change (0 : CylinderMovie.SkeinModule K x z) = moduleSplice
      (0 : CylinderMovie.SkeinModule K y z) g + sign ℂ i • moduleSplice f
      (0 : CylinderMovie.SkeinModule K x y)
    simp

def dg (b : Background h M) : Morita.IndexedCategory (DecoratedTangle b) where
  homComplex := cnd.complex
  compPair := cnd.pair
  assoc _ _ _ := (moduleSplice_assoc ..).symm
  id x := classOf (idle K x)
  id_degree x := by
    rw [← degree_idle K x]
    exact cnd.classOf_mem_grading _
  id_closed _ := rfl
  id_comp _ _ := moduleSplice_left
  comp_id _ _ := moduleSplice_right

abbrev homologyEquiv (x y : DecoratedTangle b) :
    CylinderMovie.SkeinModule K x y ≃ₗ[ℂ] (cnd.dg b).cohomHom x y :=
  zeroDifferentialEquiv (cnd.grading x y)

def movieClass (a : Movie K x y) := cnd.homologyEquiv x y (classOf a)

lemma movieClass_gr (a : Movie K x y) :
    Morita.Homogeneous (CylinderMovie.degree a) (cnd.movieClass a) :=
  (cnd.complex x y).cl_G rfl (cnd.classOf_mem_grading a)

lemma movieClass_idle (x : DecoratedTangle b) : cnd.movieClass (idle K x) = (cnd.dg b).one x := rfl

lemma movieClass_play {a g : Movie K x y} (h : Isotopic a g) :
    cnd.movieClass a = cnd.movieClass g := by rw [movieClass,movieClass,h.class_eq]

lemma movieClass_reorderPins {a g : Movie K x y} {r} (h : SignedPermutation a.val r g.val) :
    cnd.movieClass a = r • cnd.movieClass g := by rw [movieClass,movieClass,classOf_respectsRelations.signedPermutation h,map_smul]

lemma movieClass_splice (a : Movie K y z) (g : Movie K x y) :
    cnd.movieClass (splice a g) = cnd.movieClass a ⋄ cnd.movieClass g := by
  change cnd.homologyEquiv _ _ _ = (cnd.pair x y z).H.e ((cnd.complex ..).cl _ rfl)
    ((cnd.complex ..).cl _ rfl)
  rw [Pairing.H_cl, ← moduleSplice_classOf]; rfl

lemma induction_on_movies (f : (cnd.dg b).cohomHom x y) {motive : (cnd.dg b).cohomHom x y → Prop}
    (cue : ∀ a, motive (cnd.movieClass a)) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (t : ℂ) x, motive x → motive (t • x)) : motive f := by
  obtain ⟨f, rfl⟩ := (cnd.homologyEquiv _ _).surjective f
  induction f using skeinModule_induction with
  | onGenerator => exact cue _
  | zero => rwa [map_zero]
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy
  | smul _ _ hx => rw [map_smul]; exact smul _ _ hx

lemma graded_inductionOnMovies {i : Bidegree} {f : (cnd.dg b).cohomHom x y}
    (hf : Morita.Homogeneous i f)
    {motive : (cnd.dg b).cohomHom x y → Prop}
    (cue : ∀ a, CylinderMovie.degree a = i → motive (cnd.movieClass a))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (t : ℂ) x, motive x → motive (t • x)) : motive f := by
  obtain ⟨a, ha, _, rfl⟩ := (cnd.complex _ _).surj_G hf
  exact cnd.grading_induction (motive := fun a => motive (cnd.homologyEquiv _ _ a)) a ha cue
    (by rwa [map_zero])
    (fun _ _ hx hy => by rw [map_add]; exact add _ _ hx hy)
    (fun _ _ hx => by rw [map_smul]; exact smul _ _ hx)

section
variable {h' : PhaseMode} {d : Background h' N} {u v : DecoratedTangle d}

abbrev transport (L : CylinderMovie.SkeinModule K x y →ₗ[ℂ] CylinderMovie.SkeinModule K u v) :
    (cnd.dg b).cohomHom x y →ₗ[ℂ] (cnd.dg d).cohomHom u v :=
  ((cnd.homologyEquiv _ _).toLinearMap.comp L).comp (cnd.homologyEquiv _ _).symm.toLinearMap

lemma transport_movieClass (L : CylinderMovie.SkeinModule K x y →ₗ[ℂ] CylinderMovie.SkeinModule K u
      v)
    {a : Movie K x y} {g : Movie K u v} (e : L (classOf a) = classOf g) :
    cnd.transport L (cnd.movieClass a) = cnd.movieClass g := by
  change cnd.homologyEquiv _ _ (L ((cnd.homologyEquiv _ _).symm (cnd.homologyEquiv _ _
          (classOf a)))) = _
  rw [LinearEquiv.symm_apply_apply, e, movieClass]

def transportMap (L : CylinderMovie.SkeinModule K x y →ₗ[ℂ] CylinderMovie.SkeinModule K u v)
    (ok : ∀ a : Movie K x y, ∃ g : Movie K u v, L (classOf a) = classOf g ∧ CylinderMovie.degree g =
        CylinderMovie.degree a) :
    Morita.CohomologyMap ((cnd.dg b).homComplex x y) ((cnd.dg d).homComplex u v) where
  toLinearMap := cnd.transport L
  graded {i _} he := cnd.graded_inductionOnMovies he (motive := fun x => Morita.Homogeneous i (cnd.transport L x))
    (by
      rintro a rfl
      obtain ⟨g, hg, eg⟩ := ok a
      rw [cnd.transport_movieClass L hg, ← eg]
      exact cnd.movieClass_gr _)
    (by rw [map_zero]; exact .zero)
    (fun _ _ hx hy => by rw [map_add]; exact hx.add hy)
    (fun _ _ hx => by rw [map_smul]; exact hx.smul _)

end

def send (F : Unary b c) :
    Morita.CohomologyMap ((cnd.dg b).homComplex x y) ((cnd.dg c).homComplex (applyUnary F x)
        (applyUnary F y)) :=
  cnd.transportMap (placeUnary_lays F K x y).linear
    (fun a => ⟨_, InducedByPlacement.linear_classOf _ a, degree_placeUnary ..⟩)

lemma send_movieClass (F : Unary b c) (a : Movie K x y) :
    cnd.send F (cnd.movieClass a) = cnd.movieClass (placeUnary F a) :=
  cnd.transport_movieClass _ ((placeUnary_lays ..).linear_classOf _)

def trace (j : ObjectPath x y) : (cnd.dg b).cohomHom x y := cnd.movieClass (j.trace K)

/-- Two-variable graded extension. -/
lemma compare₂ {p q : DecoratedTangle c} {V : Type} [AddCommGroup V] [Module ℂ V]
    (L R : (cnd.dg b).cohomHom x y →ₗ[ℂ] (cnd.dg c).cohomHom p q →ₗ[ℂ] V)
    {i j} {a : (cnd.dg b).cohomHom x y} {g : (cnd.dg c).cohomHom p q}
    (ha : Morita.Homogeneous i a) (hg : Morita.Homogeneous j g)
    (base : ∀ a g, CylinderMovie.degree a = i → CylinderMovie.degree g = j →
      L (cnd.movieClass a) (cnd.movieClass g) =
        koszulSign i j • R (cnd.movieClass a) (cnd.movieClass g)) :
    L a g = koszulSign i j • R a g := by
  refine cnd.graded_inductionOnMovies (motive := fun a => L a g = koszulSign i j • R a g) ha ?_ ?_
    ?_ ?_
  · intro f ef
    refine cnd.graded_inductionOnMovies (motive := fun g =>
      L (cnd.movieClass f) g = koszulSign i j • R (cnd.movieClass f) g) hg (fun _ h => base _ _ ef h) ?_ ?_ ?_
    · simp
    · intro _ _ hx hy; simp [hx, hy]
    · intro _ _ hx; rw [map_smul, map_smul, hx, smul_comm]
  · simp
  · intro _ _ hx hy; simp [hx, hy]
  · intro _ _ hx; rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx, smul_comm]

lemma chord (F : Insertion e c) {p q : DecoratedTangle (e false)} {u v : DecoratedTangle (e true)}
    {a : (cnd.dg _).cohomHom p q} {g : (cnd.dg _).cohomHom u v} {i j}
    (ha : Morita.Homogeneous i a) (hg : Morita.Homogeneous j g) :
    cnd.send (slotL F v) a ⋄ cnd.send (slotR F p) g =
      koszulSign i j • (cnd.send (slotR F q) g ⋄ cnd.send (slotL F u) a) := by
  refine cnd.compare₂
    ((cnd.dg c).mul.compl₁₂ (cnd.send (slotL F v)).toLinearMap
      (cnd.send (slotR F p)).toLinearMap)
    ((cnd.dg c).mul.flip.compl₁₂ (cnd.send (slotL F u)).toLinearMap
      (cnd.send (slotR F q)).toLinearMap)
    ha hg ?_
  rintro a g rfl rfl
  change cnd.send (slotL F v) (cnd.movieClass a) ⋄ cnd.send (slotR F p) (cnd.movieClass g) =
    _ • (cnd.send (slotR F q) (cnd.movieClass g) ⋄ cnd.send (slotL F u) (cnd.movieClass a))
  obtain ⟨_, m, r⟩ := placeBinary_right F a g
  rw [send_movieClass, send_movieClass, send_movieClass, send_movieClass,
    ← movieClass_splice, ← movieClass_splice,
    ← cnd.movieClass_play (placeBinary_left F a g), cnd.movieClass_play m]
  exact cnd.movieClass_reorderPins r

def obj (h : PhaseMode) : CylinderAlgebra h where
  cat := cnd.dg
  send F _ _ := cnd.send F
  trace := cnd.trace
  trace_gr j := by rw [trace,← degree_trace K j]; exact cnd.movieClass_gr _
  constant x := by rw [trace,pathTrace_const,movieClass_idle]
  square sq := by
    unfold trace
    rw [← movieClass_splice, ← movieClass_splice]
    exact cnd.movieClass_play (sq.isotopic_degreeAux K)
  self a := by
    induction a using cnd.induction_on_movies
    case cue => rw [send_movieClass,placeUnary_self]
    all_goals simp [*]
  nested F G a := by
    induction a using cnd.induction_on_movies
    case cue => rw [send_movieClass,send_movieClass,send_movieClass,placeUnary_nest]
    all_goals simp [*]
  mul F a g := by
    induction a using cnd.induction_on_movies
    case cue =>
      induction g using cnd.induction_on_movies
      case cue => rw [← movieClass_splice,send_movieClass,send_movieClass,send_movieClass,placeUnary_splice,movieClass_splice]
      all_goals simp [*]
    all_goals simp [*]
  apply_trace F j := by rw [trace,send_movieClass,placeUnary_trace,trace]
  natural r a := by
    induction a using cnd.induction_on_movies
    case cue =>
      rw [send_movieClass, send_movieClass, trace, trace, ← movieClass_splice, ← movieClass_splice]
      exact cnd.movieClass_play (placeUnary_natural ..)
    all_goals simp [*]
  exchange F _ _ _ _ _ _ _ _ ha hg := cnd.chord F ha hg

def skeinPresentation (h : PhaseMode) : SkeinPresentation K (cnd.obj h) where
  homologyEquiv := cnd.homologyEquiv _ _
  movieClass := cnd.movieClass
  class_eq _ := rfl
  gr := cnd.movieClass_gr
  trace_flattened j hj := cnd.movieClass_play (run_trace K j hj)
  idle := cnd.movieClass_idle
  splice := cnd.movieClass_splice
  placeUnary F a := (cnd.send_movieClass F a).symm
  pair F _ _ _ _ a g := by
    rw [cnd.movieClass_play (placeBinary_left ..), movieClass_splice,
      ← send_movieClass, ← send_movieClass]
    rfl

def forgetPhase :
    Morita.CohomologyMap ((cnd.dg b).homComplex x y) ((cnd.dg _).homComplex x.forget y.forget) :=
  cnd.transportMap (forgetMap K x y) (fun a => ⟨_, forgetMap_classOf a, degree_forgetPhaseMovie ..⟩)

def reflection :
    Morita.CohomologyMap ((cnd.dg b).homComplex x y) ((cnd.dg _).homComplex y.opposite
        x.opposite) :=
  cnd.transportMap (reflectionEquiv K x y).toLinearMap
    (fun a => ⟨_, reflectionEquiv_classOf a, degree_mirror ..⟩)

lemma forgetPhase_movieClass (a : Movie K x y) :
    cnd.forgetPhase (cnd.movieClass a) = cnd.movieClass (forgetPhaseMovie a) :=
  cnd.transport_movieClass _ (forgetMap_classOf a)

lemma reflection_movieClass (a : Movie K x y) :
    cnd.reflection (cnd.movieClass a) = cnd.movieClass (mirror a) :=
  cnd.transport_movieClass (reflectionEquiv K x y).toLinearMap (reflectionEquiv_classOf a)

lemma movieClass_cast {x' y' : DecoratedTangle b} (a : Movie K x y) (p : x = x') (q : y = y') :
    cnd.movieClass (Movie.cast a p q) = castHom p q (cnd.movieClass a) := by cases p; cases q; rfl

lemma forgetPhase_mul (a : (cnd.dg b).cohomHom y z) (g : (cnd.dg b).cohomHom x y) :
    cnd.forgetPhase (a ⋄ g) = cnd.forgetPhase a ⋄ cnd.forgetPhase g := by
  induction a using cnd.induction_on_movies
  case cue =>
    induction g using cnd.induction_on_movies
    case cue => rw [← movieClass_splice,forgetPhase_movieClass,forgetPhaseMovie_splice,movieClass_splice,forgetPhase_movieClass,forgetPhase_movieClass]
    all_goals simp [*]
  all_goals simp [*]

lemma forgetPhase_send (F : Unary b c) (a : (cnd.dg b).cohomHom x y) :
    cnd.forgetPhase (cnd.send F a) = castHom (applyUnary_forget F x) (applyUnary_forget F y)
      (cnd.send F.forget (cnd.forgetPhase a)) := by
  induction a using cnd.induction_on_movies
  case cue => rw [send_movieClass,forgetPhase_movieClass,forgetPhaseMovie_placeUnary,movieClass_cast,forgetPhase_movieClass,send_movieClass]
  all_goals simp [*]

lemma reflection_send (F : Unary b c) (a : (cnd.dg b).cohomHom x y) :
    cnd.reflection (cnd.send F a) = cnd.send F.opposite (cnd.reflection a) := by
  induction a using cnd.induction_on_movies
  case cue => rw [send_movieClass,reflection_movieClass,mirror_placeUnary,reflection_movieClass,send_movieClass]
  all_goals simp [*]

lemma reflection_mul {a : (cnd.dg b).cohomHom y z} {g : (cnd.dg b).cohomHom x y} {i j}
    (ha : Morita.Homogeneous i a) (hg : Morita.Homogeneous j g) :
    cnd.reflection (a ⋄ g) = koszulSign i j • (cnd.reflection g ⋄ cnd.reflection a) := by
  refine cnd.compare₂
    ((cnd.dg b).mul.compr₂ cnd.reflection.toLinearMap)
    ((cnd.dg b.opposite).mul.flip.compl₁₂ (cnd.reflection.toLinearMap) (cnd.reflection.toLinearMap)) ha hg ?_
  rintro a g rfl rfl
  change cnd.reflection (cnd.movieClass a ⋄ cnd.movieClass g) =
    _ • (cnd.reflection (cnd.movieClass g) ⋄ cnd.reflection (cnd.movieClass a))
  rw [← movieClass_splice, reflection_movieClass, reflection_movieClass, reflection_movieClass,
      ← movieClass_splice]
  exact cnd.movieClass_reorderPins (mirror_splice ..)

def cylinderModels : CylinderModels K where
  obj := cnd.obj
  skeinPresentation := cnd.skeinPresentation
  phaseForgetful _ := {
    map := cnd.forgetPhase
    mul := cnd.forgetPhase_mul
    send := cnd.forgetPhase_send
    trace j := (cnd.forgetPhase_movieClass (j.trace K)).trans (congrArg cnd.movieClass (forgetPhaseMovie_trace K j)) }
  reflection _ := {
    map := cnd.reflection
    mul := cnd.reflection_mul
    send := cnd.reflection_send
    trace j := (cnd.reflection_movieClass (j.trace K)).trans (congrArg cnd.movieClass (mirror_trace K j)) }
  forgetPhaseMovie a := (cnd.forgetPhase_movieClass a).symm
  mirror a := (cnd.reflection_movieClass a).symm

end AdmitsGrading

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open BallGerm CylinderMovie
open Khovanov.SignedOperations (ballOperations)

attribute [local instance] isotopyAndCompression ballRealization hasMovieOperations

namespace Cylinder

lemma labels_compatible : AdmitsGrading ballOperations :=
  ⟨fun _ => rfl, fun _ => BallEvaluation.reparam_refl TangleCategory.evalInput⟩

def movieRealization : CylinderModels ballOperations := labels_compatible.cylinderModels

end Cylinder

def cylinderCategory : TangleCategory.FilmComposition ballOperations :=
  Cylinder.movieRealization.films Cylinder.labels_compatible.refl

end

end OAI.Geometry.Skein.SignedDisk
