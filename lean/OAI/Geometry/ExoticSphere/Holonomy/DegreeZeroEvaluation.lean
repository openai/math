import OAI.Geometry.ExoticSphere.Holonomy.StrandComparison

/-!
Project a morphism class to degree zero and evaluate the resulting strand class in a surface local
system.
-/

/-! The groupoid for a sphere is strictly isomorphic to the desired path groupoid. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Holonomy.PlacementComparison

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords
open Function Set

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] tensor Cochain.coh

open OAI.CategoryTheory.GroupoidCoefficients
  OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation
variable {h : PhaseMode} {A : Atlas} {R : PhasedCategories} {b : CylinderOps} {F G : ProductChart}
  {D : AnnularModelAt R b models h}

open MarkedDiagram

open OAI.RepresentationTheory.Algebraic

variable {X : Type} [TopologicalSpace X]

def localSystem (l : CategoryTheory.GroupoidCoefficients.Holonomy (FundamentalGroupoid X)) :
    LocalSystem X where
  transport {x y} f := l.transport (x := ⟨x⟩) (y := ⟨y⟩) f
  transport_id _ := l.id _
  transport_comp {x y z} p q := l.comp (x := ⟨x⟩) (y := ⟨y⟩) (z := ⟨z⟩) p q

lemma representation_localSystem (l : CategoryTheory.GroupoidCoefficients.Holonomy
      (FundamentalGroupoid X)) :
    representation (localSystem l) = l := rfl

lemma localSystem_reg :
    IsRegular (CategoryTheory.GroupoidCoefficients.Holonomy.regular (FundamentalGroupoid X))
      (regular X) localSystem := by
  apply IsRegular.adjoin
  rintro _ ⟨x, y, p, i, j, rfl⟩
  exact Algebra.subset_adjoin ⟨⟨x⟩, ⟨y⟩, p, i, j, rfl⟩

lemma representation_reg :
    IsRegular (regular X) (CategoryTheory.GroupoidCoefficients.Holonomy.regular
        (FundamentalGroupoid X)) representation := by
  apply IsRegular.adjoin
  rintro _ ⟨x, y, p, i, j, rfl⟩
  exact Algebra.subset_adjoin ⟨x.1, y.1, p, i, j, rfl⟩

lemma move_eq_walk {V : Type} (x : LabelledWord h V) (g : V → GL2.G) :
    x.gaugeMatrix g = tensorMatrix x.w (g ∘ x.label) := by
  ext i j
  rw [LabelledWord.gaugeMatrix_apply, tensorMatrix, Matrix.of_apply]
  refine Finset.prod_congr rfl fun a _ => ?_
  cases x.w.sign a <;> rfl

lemma strandLabel_move (x : Configuration D F) (g : F.Paths → GL2.G) :
    (strandLabel x).gaugeMatrix g = x.gauge (fun i => g ⟨i⟩) :=
  move_eq_walk ..

lemma admissible_to_strandLabel {x y : Configuration D F} {f : LocalSystem F.surface.X →
      RepHom x.word y.word}
    (p : Admissible x y f) :
    Holonomy.RegularEquivariant (strandLabel x) (strandLabel y) (f ∘ localSystem) where
  reg i j := localSystem_reg (p.regular i j)
  natural l g := by rw [strandLabel_move,strandLabel_move]; exact p.gauge_equivariant (localSystem l) (fun i => g ⟨i⟩)
  projectiveInvariance hh _ _ e := p.projectively_invariant hh _ _ (fun {x y} p => e (x := ⟨x⟩) (y := ⟨y⟩) p)

lemma admissible_of_strandLabel {x y : Configuration D F}
    {f : CategoryTheory.GroupoidCoefficients.Holonomy F.Paths → RepHom x.word y.word}
    (p : Holonomy.RegularEquivariant (strandLabel x) (strandLabel y) f) :
    Admissible x y (f ∘ representation) where
  regular i j := representation_reg (p.reg i j)
  gauge_equivariant l g := by
    have a := p.natural (representation l) (fun i => g i.1)
    rw [strandLabel_move, strandLabel_move] at a
    exact a
  projectively_invariant hh _ _ e := p.projectiveInvariance hh _ _ (fun f => e f)

lemma wireTransport_pathRepresentation (s : F.Decomposable) (ρ : LocalSystem F.surface.X) :
    (pathRepresentation s ρ).pull (SurfaceContexts.constantPaths s) = representation ρ := by
  rw [pathRepresentation, ← Holonomy.pull_comp, SurfaceContexts.constantPaths_path]; rfl

lemma pathRepresentation_surjective (s : F.Decomposable) : Surjective (pathRepresentation s) := by
  intro l
  refine ⟨localSystem (l.pull (SurfaceContexts.constantPaths s)), ?_⟩
  rw [pathRepresentation, representation_localSystem, ← Holonomy.pull_comp, SurfaceContexts.path_constantPaths]; rfl

abbrev evaluateRepresentation (s : F.Decomposable) (ρ : LocalSystem F.surface.X)
    (x y : Configuration D F) :
    StrandClasses s x y →ₗ[ℂ] RepHom x.word y.word :=
  evalClass h (pathRepresentation s ρ)

lemma evaluateRepresentation_admissible (s : F.Decomposable) (x y : Configuration D F)
    (u : StrandClasses s x y) :
    Admissible x y (fun ρ => evaluateRepresentation s ρ x y u) := by
  apply admissible_of_strandLabel (f := fun l => evalClass h (l.pull (SurfaceContexts.path s)) u)
  exact (evalClass_regularEquivariant h u).pull (SurfaceContexts.path s)

lemma evaluateRepresentation_full (s : F.Decomposable) (x y : Configuration D F)
    (f : LocalSystem F.surface.X → RepHom x.word y.word) (hf : Admissible x y f) :
    ∃ u, ∀ ρ, evaluateRepresentation s ρ x y u = f ρ := by
  obtain ⟨u, e⟩ :=
    evalClass_full h ((admissible_to_strandLabel hf).pull (SurfaceContexts.constantPaths s))
  refine ⟨u, fun ρ => (e (pathRepresentation s ρ)).trans ?_⟩
  rw [wireTransport_pathRepresentation]; rfl

lemma evaluateRepresentation_ext (s : F.Decomposable) (x y : Configuration D F)
    {u v : StrandClasses s x y}
    (e : ∀ ρ, evaluateRepresentation s ρ x y u = evaluateRepresentation s ρ x y v) :
    u = v := by
  apply evalClass_ext
  rintro l
  obtain ⟨ρ, rfl⟩ := pathRepresentation_surjective s l
  exact e _

private lemma based_disk (z : disk.Paths) (l : CategoryTheory.GroupoidCoefficients.Holonomy
      disk.Paths) :
    ∃ g : disk.Paths → GL2.G, g z = 1 ∧ (Holonomy.null disk.Paths).gauge g = l := by
  let := simplyConnected_disk
  have a (x : disk.Paths) : Nonempty (z ⟶ x) :=
    ⟨(⟦PathConnectedSpace.somePath (X := Disk.X) z.1 x.1⟧ : Path.Homotopic.Quotient _ _)⟩
  let r := fun x => (a x).some
  have all {x y : disk.Paths} : Subsingleton (x ⟶ y) :=
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient (X := Disk.X) x.1 y.1))
  refine ⟨fun x => l.transport (r x), ?_, Holonomy.ext _ _ fun {x y} f => ?_⟩
  · exact (congrArg _ (all.elim (r z) (𝟙 z))).trans (l.id z)
  · change l.transport (r y) * 1 * _ = _
    rw [all.elim (r y) (r x ≫ f), l.comp, mul_one, mul_inv_cancel_right]

lemma evaluateRepresentation_seed (ρ : LocalSystem disk.surface.X) (w z : Word h)
    (u : StrandClasses disk_decomposable (.ofWord D w) (.ofWord D z)) :
    evaluateRepresentation disk_decomposable ρ (.ofWord D w) (.ofWord D z) u =
      evalClass h (Holonomy.null _) u := by
  obtain ⟨g, hg, e⟩ := based_disk ⟨(0, 0)⟩ (representation ρ)
  have q : Holonomy.RegularEquivariant (strandLabel (.ofWord D w)) (strandLabel (.ofWord D z))
      (fun l => evalClass h (l.pull (SurfaceContexts.path disk_decomposable)) u) :=
    (evalClass_regularEquivariant h u).pull (SurfaceContexts.path disk_decomposable)
  have n := q.natural (Holonomy.null _) g
  rw [e] at n
  have one (w : Word h) : (strandLabel (.ofWord D w)).gaugeMatrix g = 1 :=
    (LabelledWord.gaugeMatrix_point w (⟨(0, 0)⟩ : disk.Paths) g).trans (by rw [hg]; exact act_one _)
  rw [one, one, Matrix.mul_one, Matrix.one_mul] at n
  exact n

section motion
variable {x y : SurfaceContexts} {f : x ⟶ y} (hf : Active f)
  {p q : LabelledWord h (PathGroupoid x)} {r s : LabelledWord h (PathGroupoid y)}

lemma send_tracks
    (hp : p.push (motion hf).obj = r) (hq : q.push (motion hf).obj = s)
    (u : Homology h p q) :
    ∃ v : Homology h r s, MapsToClass (send h hf) u v := by
  rw [← send_obj hf] at hp hq
  cases hp; cases hq
  exact ⟨_, (MarkedDG.strict (send h hf)).monoidMap_tag u⟩

lemma send_evaluation (l : CategoryTheory.GroupoidCoefficients.Holonomy (PathGroupoid y))
    (hp : p.push (motion hf).obj = r) (hq : q.push (motion hf).obj = s)
    {u : Homology h p q} {v : Homology h r s}
    (e : MapsToClass (send h hf) u v) :
    evalClass h l v =
      castMatrix (congrArg LabelledWord.w hp) (congrArg LabelledWord.w hq)
        (evalClass h (l.pull (motion hf)) u) := by
  cases hp; cases hq
  exact evalClass_shift h _ (NowhereZero.none _) hf l _ _ e

end motion

lemma push_keel (s : F.Decomposable) (t : G.Decomposable) (p : DirectEmbedding F G)
    (x : Configuration D F) :
    (liftedLabel s x).push (SurfaceContexts.placementPaths s t p.toFiberEmbedding).obj =
      liftedLabel t (x.pushforward p) := by
  refine LabelledWord.ext rfl (fun _ => rfl) ?_
  exact fun i => congrArg (fun k => k.obj (⟨x.centers i⟩ : F.Paths))
    (SurfaceContexts.constantPaths_placementPaths s t p.toFiberEmbedding)

lemma pathRepresentation_keel (s : F.Decomposable) (t : G.Decomposable) (p : DirectEmbedding F G)
    (ρ) :
    (pathRepresentation t ρ).pull (SurfaceContexts.placementPaths s t p.toFiberEmbedding) =
      pathRepresentation s (p.pull ρ) := by
  rw [pathRepresentation, ← Holonomy.pull_comp, SurfaceContexts.placementPaths_path]
  rfl

lemma evaluateRepresentation_shift (s : F.Decomposable) (t : G.Decomposable)
    (p : DirectEmbedding F G)
    (x y : Configuration D F) (v : StrandClasses s x y) :
    ∃ w : StrandClasses t (x.pushforward p) (y.pushforward p),
      MapsToClass (send h (SurfaceContexts.active_placement s t p.toFiberEmbedding)) v w ∧
      ∀ ρ, evaluateRepresentation t ρ (x.pushforward p) (y.pushforward p) w =
        evaluateRepresentation s (p.pull ρ) x y v := by
  obtain ⟨w, e⟩ := send_tracks (SurfaceContexts.active_placement s t p.toFiberEmbedding)
    (push_keel s t p x) (push_keel s t p y) v
  refine ⟨w, e, fun ρ => ?_⟩
  have l :=
    send_evaluation (SurfaceContexts.active_placement s t p.toFiberEmbedding)
      (pathRepresentation t ρ)
    (push_keel s t p x) (push_keel s t p y) e
  erw [pathRepresentation_keel] at l
  exact l

end Holonomy.PlacementComparison

end

end OAI.Geometry.ExoticSphere

/-! ## Reading by zero-grade projection -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Holonomy.PlacementComparison

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords
open Function Set

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] tensor Cochain.coh

open OAI.CategoryTheory.GroupoidCoefficients
  OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation
variable {h : PhaseMode} {A : Atlas} {R : PhasedCategories} {b : CylinderOps} {F G : ProductChart}
  {D : AnnularModelAt R b models h}

open MarkedDiagram

variable {c : StandardLabels h} {M : Marked h} {l : WireTransport R h}
  (m : MarkedComparison c.band M) (d : SurfaceRealization M D l)

section

variable {X Y Z : Cochain}

def level (X : Cochain) : Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology X := X.coh.cx.proj 0

lemma level_gr (u : Morita.Cohomology X) : Morita.Homogeneous 0 (level X u) :=
  X.coh.cx.mem_component.mpr (X.coh.cx.proj_idempotent ..)

lemma level_zero {u : Morita.Cohomology X} (g : Morita.Homogeneous 0 u) : level X u = u :=
  X.coh.cx.mem_component.mp g

lemma level_map (f : Morita.CohomologyMap X Y) (u : Morita.Cohomology X) :
    level Y (f u) = f (level X u) :=
  (X.coh.cx.map_proj Y.coh.cx.toGrading f.toLinearMap (fun _ _ => f.map_degree) 0 u).symm

lemma level_off {u : Morita.Cohomology X} {i} (ne : i ≠ 0) (g : Morita.Homogeneous i u) :
    level X u = 0 := by
  rw [← X.coh.cx.mem_component.mp g]
  exact X.coh.cx.proj_orthogonal _ _ _ ne.symm

lemma level_pair (x : DegreeBound X) (y : DegreeBound Y)
    (f : Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y →ₗ[ℂ] Morita.Cohomology Z)
    (g : ∀ {i j : Degree} {u v}, Morita.Homogeneous i u → Morita.Homogeneous j v →
        Morita.Homogeneous (i+j) (f u v)) (u : Morita.Cohomology X) (v : Morita.Cohomology Y) :
    level Z (f u v) = f (level X u) (level Y v) := by
  induction u using X.coh.cx.induction
  case A => simp only [map_add,LinearMap.add_apply, *]
  rename_i i u a
  induction v using Y.coh.cx.induction
  case A => simp only [map_add, *]
  rename_i j v b
  change Morita.Homogeneous i u at a; change Morita.Homogeneous j v at b
  obtain rfl | n := eq_or_ne u 0
  · simp
  obtain rfl | m := eq_or_ne v 0
  · simp
  obtain h | h := eq_or_ne (i+j) 0
  · have i0 : i = 0 := by
      obtain ⟨_, p, q⟩ := x u a n
      obtain ⟨_, r, _⟩ := y v b m
      have : i.2+j.2 = 0 := congrArg Prod.snd h
      have z : i.2 = 0 := by omega
      exact Prod.ext (q z) z
    subst i
    rw [zero_add] at h
    subst j
    rw [level_zero (show Morita.Homogeneous 0 (f u v) from g a b), level_zero a, level_zero b]
  · rw [level_off h (g a b)]
    by_cases z : i = 0
    · rw [z, zero_add] at h
      rw [level_off h b, map_zero]
    rw [level_off z a, map_zero, LinearMap.zero_apply]

end

lemma comparisonWitness_inj (s : F.Decomposable) (x y : Configuration D F) :
    Injective (comparisonWitness m d s x y) :=
  fun _ _ => (comparisonWitness_degreeZeroComparison m d s x y).bij.injOn
    (MatrixEvaluation.pure _ _) (MatrixEvaluation.pure _ _)

section
variable (s : F.Decomposable) (x y : Configuration D F)

private lemma exists_homology_preimage (u : x.span y) :
    ∃ v, comparisonWitness m d s x y v = level _ u := by
  obtain ⟨v, h⟩ := evaluatesClass_onto m d s x y _ (level_gr u)
  exact ⟨v, (evaluatesClass_iff ..).mp h⟩

def strandMap : x.span y →ₗ[ℂ] StrandClasses s x y where
  toFun u := (exists_homology_preimage m d s x y u).choose
  map_add' u v := by
    apply comparisonWitness_inj m d s x y
    rw [map_add (comparisonWitness ..), (exists_homology_preimage ..).choose_spec,
        (exists_homology_preimage ..).choose_spec,
      (exists_homology_preimage ..).choose_spec, map_add]
  map_smul' z u := by
    simp only [RingHom.id_apply]
    apply comparisonWitness_inj m d s x y
    rw [map_smul (comparisonWitness ..), (exists_homology_preimage ..).choose_spec,
        (exists_homology_preimage ..).choose_spec, map_smul]

lemma strandMap_iff (u : x.span y) (v) :
    strandMap m d s x y u = v ↔ EvaluatesClass m d s x y v (level _ u) := by
  have e : comparisonWitness m d s x y (strandMap m d s x y u) = level _ u :=
    (exists_homology_preimage m d s x y u).choose_spec
  rw [evaluatesClass_iff, ← e, (comparisonWitness_inj ..).eq_iff, eq_comm]

lemma evaluates_strandMap (u : x.span y) :
    EvaluatesClass m d s x y (strandMap m d s x y u) (level _ u) :=
  (strandMap_iff ..).mp rfl

end

open scoped Classical in
def evaluateClass (ρ : LocalSystem F.surface.X) (x y : Configuration D F) :
    x.span y →ₗ[ℂ] RepHom x.word y.word :=
  if s : F.Decomposable then (evaluateRepresentation s ρ x y).comp (strandMap m d s x y) else 0

lemma evaluateClass_eq (s : F.Decomposable) (ρ) (x y : Configuration D F) (u) :
    evaluateClass m d ρ x y u = evaluateRepresentation s ρ x y (strandMap m d s x y u) := by
  rw [evaluateClass, dite_eq_left s]; rfl

lemma evaluateClass_of_evaluatesClass (s : F.Decomposable) (ρ) (x y : Configuration D F) (u v)
    (p : EvaluatesClass m d s x y v (level _ u)) :
    evaluateClass m d ρ x y u = evaluateRepresentation s ρ x y v := by
  rw [evaluateClass_eq m d s, (strandMap_iff ..).mpr p]

lemma evaluateClass_evaluatesClass (s : F.Decomposable) (ρ) (x y : Configuration D F) (u v)
    (p : EvaluatesClass m d s x y v u) :
    evaluateClass m d ρ x y u = evaluateRepresentation s ρ x y v := by
  apply evaluateClass_of_evaluatesClass
  have g : Morita.Homogeneous 0 u :=
    ((evaluatesClass_iff ..).mp p) ▸ (comparisonWitness m d s x y).map_degree
      (MatrixEvaluation.pure _ v)
  rw [level_zero g]
  exact p

lemma evaluateClass_one (s : F.Decomposable) (ρ) (x : Configuration D F) :
    evaluateClass m d ρ x x ((R.emptyBoundaryCategory h _).one x.boundaryLabel) = 1 :=
  (evaluateClass_evaluatesClass m d s _ _ _ _ _ ((evaluatesClass_iff ..).mpr
        (comparisonWitness_one ..))).trans (evalClass_one ..)

lemma evaluateClass_comp (s : F.Decomposable) (ρ) (x y z : Configuration D F) (u : y.span z)
    (v : x.span y) :
    evaluateClass m d ρ x z (u ⋄ v) = evaluateClass m d ρ y z u * evaluateClass m d ρ x y v := by
  rw [evaluateClass_eq m d s _ y z, evaluateClass_eq m d s _ x y]
  refine Eq.trans ?_ (evalClass_comp h (pathRepresentation s ρ)
    (strandMap m d s y z u) (strandMap m d s x y v))
  apply evaluateClass_of_evaluatesClass m d s ρ x z _ (strandMap m d s y z u ⋄ strandMap m d s x y v)
  rw [evaluatesClass_iff]
  erw [comparisonWitness_mul m d s x y z,
    (evaluatesClass_iff ..).mp (evaluates_strandMap m d s y z u), (evaluatesClass_iff ..).mp (evaluates_strandMap m d s x y v)]
  exact (level_pair (comparisonWitness_degreeZeroComparison m d s y z).degreeBound
      (comparisonWitness_degreeZeroComparison m d s x y).degreeBound
    (R.emptyBoundaryCategory h _).mul (fun a b => a.mul b) u v).symm

lemma evaluateClass_graded (s : F.Decomposable) (ρ) (x y : Configuration D F) (u : x.span y)
    {i} (ne : i ≠ 0) (g : Morita.Homogeneous i u) : evaluateClass m d ρ x y u = 0 := by
  refine (evaluateClass_of_evaluatesClass m d s _ _ _ u 0 ?_).trans (map_zero _)
  rw [evaluatesClass_iff, level_off ne g, map_zero]

lemma evaluateClass_faithful (s : F.Decomposable) (x y : Configuration D F) (u : x.span y)
    (g : Morita.Homogeneous 0 u) (e : ∀ ρ, evaluateClass m d ρ x y u = 0) : u = 0 := by
  obtain ⟨v, p⟩ := evaluatesClass_onto m d s x y u g
  have hv : v = 0 := evaluateRepresentation_ext s x y fun ρ => by rw [← evaluateClass_evaluatesClass m d s ρ x y u v p,e,map_zero]
  rw [← (evaluatesClass_iff ..).mp p, hv, map_zero]

lemma evaluateClass_admissible (s : F.Decomposable) (x y : Configuration D F) (u) :
    Admissible x y (fun ρ => evaluateClass m d ρ x y u) := by
  simp only [evaluateClass_eq m d s]
  exact evaluateRepresentation_admissible ..

lemma evaluateClass_full (s : F.Decomposable) (x y : Configuration D F) (f)
    (e : Admissible x y f) :
    ∃ u, Morita.Homogeneous 0 u ∧ ∀ ρ, evaluateClass m d ρ x y u = f ρ := by
  obtain ⟨v, h⟩ := evaluateRepresentation_full s x y f e
  exact ⟨_, (comparisonWitness m d s x y).map_degree (MatrixEvaluation.pure _ v),
    fun ρ => (evaluateClass_evaluatesClass m d s ρ x y _ v (evaluatesClass ..)).trans (h ρ)⟩

lemma evaluateClass_seed (e : WordFormula m d) (ρ) (w z : Word h) (u : D.words.hom R w z) :
    evaluateClass m d ρ (.ofWord D w) (.ofWord D z) u = D.matrices.map u := by
  induction u using ((R.emptyBoundaryCategory h _).homComplex (D.words.obj w) (D.words.obj z)).coh.cx.induction
  case A => simp only [map_add, *]
  rename_i i u g
  by_cases h : i = 0
  · subst i
    let x := Configuration.ofWord D w
    let y := Configuration.ofWord D z
    obtain ⟨v, p⟩ := evaluatesClass_onto m d disk_decomposable x y u g
    refine (evaluateClass_evaluatesClass m d disk_decomposable ρ x y _ _ p).trans
      ((evaluateRepresentation_seed ρ w z v).trans ?_)
    exact (e w z _ _ (placedDisks_nodes x) (placedDisks_nodes y) _ _
      ((evaluatesClass_diskAgreement m d (placedDisks_nodes x) (placedDisks_nodes y) ..).mp p)).symm
  exact (evaluateClass_graded m d disk_decomposable ρ (.ofWord D w) (.ofWord D z) u h g).trans
    (D.matrices.map_eq_zero_of_degree_ne u h g).symm

lemma evaluateClass_shift (s : F.Decomposable) (t : G.Decomposable) (p : DirectEmbedding F G)
    (ρ) (x y : Configuration D F) (u : x.span y) :
    evaluateClass m d ρ (x.pushforward p) (y.pushforward p)
      ((R.one (p.unaryOperation R h)).mapCohomology u)
      = evaluateClass m d (p.pull ρ) x y u := by
  obtain ⟨w, e, i⟩ := evaluateRepresentation_shift s t p x y (strandMap m d s x y u)
  rw [evaluateClass_eq m d s]
  refine (evaluateClass_of_evaluatesClass m d t _ _ _ _ w ?_).trans (i ρ)
  erw [level_map]
  exact (evaluates_strandMap m d s x y u).leg t p e

include m d in
lemma level_join (s : F.Decomposable) (t : G.Decomposable)
    (x y : Configuration D F) (x' y' : Configuration D G)
    {J : ProductChart} (p : SplitDirectEmbedding F G J) (u : x.span y) (v : x'.span y') :
    level _ ((R.binaryOp (p.two R h)).mapCohomology₂ u v) =
    (R.binaryOp (p.two R h)).mapCohomology₂ (level _ u) (level _ v) := by
  unfold Morita.QuasiFunctor.mapCohomology₂
  erw [level_map,
    level_pair (comparisonWitness_degreeZeroComparison m d s x y).degreeBound (comparisonWitness_degreeZeroComparison m d t x' y').degreeBound
      Morita.crossProduct (fun a b => a.crossProduct b) u v]

end Holonomy.PlacementComparison

end

end OAI.Geometry.ExoticSphere
