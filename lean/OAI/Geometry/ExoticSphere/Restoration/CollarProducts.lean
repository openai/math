import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.ExoticSphere.AnnularWords.SheetFactorization
import OAI.Geometry.Skein.EnhancedSewing.SupportedOperations
import OAI.Geometry.Skein.VacuumPlacement.Algebras

/-!
Disjoint placements act multiplicatively on vacuum endomorphisms, allowing the factors to be
computed by erasing individual collars.
-/

/-! ## Tracks in vacuum End -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Restoration.Trace

open OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords
open Set Function Manifold.Gluing Manifold.Cutting

open Skein.VacuumPlacement hiding VacuumData
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {K : BallOperations} {R : PhasedCategories} {h : PhaseMode}
variable {M N L : Manifold.Collars.CollaredPiece 2}

abbrev VacuumEnd (R : PhasedCategories) (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) :=
  Morita.AlgebraCohomology (R.vacuumEnd h M)

abbrev VacuumCobordism (K : BallOperations) (h : PhaseMode)
    (M : Manifold.Collars.CollaredPiece 2) :=
  PhasedFilm K (s := nil h M) emptyTangle emptyTangle

def evaluation (Q : FilmEvaluation K R) (p : VacuumCobordism K h M) : VacuumEnd R h M :=
  Q.eval p

def pushforward (R : PhasedCategories) (h) (M N : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    VacuumEnd R h M →ₐ[ℂ] VacuumEnd R h N :=
  (R.post h M N e).ring

lemma pushforward_gr (e : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    {x : VacuumEnd R h M} {g} (hx : Morita.Homogeneous g x.val) :
    Morita.Homogeneous g (pushforward R h M N e x).val :=
  (R.post h M N e).mapCohomology.map_degree hx

lemma capture_evaluation (Q : FilmEvaluation K R)
    {e : Manifold.Collars.OrientedEmbedding M.inside N.inside}
    {p : VacuumCobordism K h N} (c : p.SupportedIn e) :
    pushforward R h M N e (evaluation Q c.pull) = evaluation Q p :=
  (c.eval Q)

section Chorus
variable (C : AlgebraAction R h)
include C

lemma pushforward_refl (x : VacuumEnd R h M) :
    pushforward R h M M (.refl _) x = x :=
  let e := (C.one M M (.refl _)).symm.trans (C.ident _)
  (congrArg (fun t => t.algebraMap x) e).trans (OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.id_algebraMap x)

open Morita.AlgebraMorphismClass (comp_algebraMap)

lemma pushforward_seq (M N L : Manifold.Collars.CollaredPiece 2)
    (p : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (q : Manifold.Collars.OrientedEmbedding N.inside L.inside) (x : VacuumEnd R h M) :
    pushforward R h M L (p.comp q) x = pushforward R h N L q (pushforward R h M N p x) := by

  have eq : (R.post h M L (p.comp q)).algebraClass =
      (R.post h M N p).algebraClass ≫ₜ (R.post h N L q).algebraClass := by
    rw [← C.one, ← C.one, ← C.one, ← C.seq]
    rfl
  exact (congrArg (fun t => t.algebraMap x) eq).trans (comp_algebraMap ..)

variable (σ : TangleCategory.SplitPlace M.inside N.inside L.inside)

omit C in
private lemma via_ring {A B D : Morita.DGAlgebra}
    {a : Morita.AlgebraMorphism A B} {b : Morita.AlgebraMorphism B D}
      {d : Morita.AlgebraMorphism A D}
    (e : a.algebraClass ≫ₜ b.algebraClass = d.algebraClass) (x : Morita.AlgebraCohomology A) :
    b.ring (a.ring x) = d.ring x :=
  (comp_algebraMap a.algebraClass b.algebraClass x).symm.trans
    (congrArg (fun t => t.algebraMap x) e)

private lemma paired_left (x : VacuumEnd R h M) :
    (binaryAction R h M N L σ).ring ((Morita.includeLeft _ _).ring x) =
      pushforward R h M L σ.l x := by
  have eq :
      (Morita.includeLeft _ _).algebraClass ≫ₜ (binaryAction R h M N L σ).algebraClass =
        (R.post h M L σ.l).algebraClass := by
    erw [← C.two, ← C.one, ← C.inl (.one _ _ M) (.one _ _ N), ← C.seq]
    rfl
  exact via_ring eq x

private lemma paired_right (y : VacuumEnd R h N) :
    (binaryAction R h M N L σ).ring ((Morita.includeRight _ _).ring y) =
      pushforward R h N L σ.r y := by
  have eq :
      (Morita.includeRight _ _).algebraClass ≫ₜ (binaryAction R h M N L σ).algebraClass =
        (R.post h N L σ.r).algebraClass := by
    erw [← C.two, ← C.one, ← C.inr (.one _ _ M) (.one _ _ N), ← C.seq]
    rfl
  exact via_ring eq y

lemma paired_prod (x : VacuumEnd R h M) (y : VacuumEnd R h N) :
    (binaryAction R h M N L σ).ring (Morita.tensorClass x y) =
      pushforward R h M L σ.l x * pushforward R h N L σ.r y := by
  rw [Morita.Kunneth.tensorClass_eq, map_mul, paired_left C, paired_right C]

omit C in
private lemma tensor_right (x : VacuumEnd R h M) (y : VacuumEnd R h N)
    (hy : Morita.Homogeneous 0 y.val) :
    Morita.tensorClass x y = (Morita.includeRight _ _).ring y *
      (Morita.includeLeft _ _).ring x := by
  rw [Morita.includeLeft_apply, Morita.includeRight_apply]
  exact ((Morita.CohomologyIso.tensor_mul ((R.vacuumEnd h M).one ()) y.val x.val
        ((R.vacuumEnd h N).one ()) (.inl hy)).trans
      (show _ = Morita.crossProduct x.val y.val from by simp)).symm

lemma paired_prod_rev (x : VacuumEnd R h M) (y : VacuumEnd R h N)
    (hy : Morita.Homogeneous 0 y.val) :
    (binaryAction R h M N L σ).ring (Morita.tensorClass x y) =
      pushforward R h N L σ.r y * pushforward R h M L σ.l x := by
  rw [tensor_right x y hy, map_mul, paired_left C, paired_right C]

lemma commute_pushforward (x : VacuumEnd R h M) (y : VacuumEnd R h N)
    (hy : Morita.Homogeneous 0 y.val) :
    Commute (pushforward R h M L σ.l x) (pushforward R h N L σ.r y) :=
  (paired_prod C σ x y).symm.trans (paired_prod_rev C σ x y hy)

end Chorus

def Fork {s t u : PhasedSite h} (e : Manifold.Collars.OrientedEmbedding s.piece.inside
      u.piece.inside)
    (i : Manifold.Collars.OrientedEmbedding t.piece.inside u.piece.inside)
    {x : EnhancedSewing.PhasedTangle s} {y : EnhancedSewing.PhasedTangle t}
      {z : EnhancedSewing.PhasedTangle u}
    (p : PhasedFilm K x x) (q : PhasedFilm K y y) (r : PhasedFilm K z z) :=

  (∃ l m, r.diagram.list = l ++ m ∧ p.IsPart e r l ∧ q.IsPart i r m) ∧
    r.FixedOn (range e.f ∪ range i.f)ᶜ

private lemma binary_evaluation {s t u : PhasedSite h} (d : BinaryOp s t u)
    (Q : FilmEvaluation K R) {x : EnhancedSewing.PhasedTangle s} {y : EnhancedSewing.PhasedTangle t}
      {z : EnhancedSewing.PhasedTangle u}
    (hz : d.obj x y = z)
    (p : PhasedFilm K x x) (q : PhasedFilm K y y) (r : PhasedFilm K z z)
    (g : Fork d.leftEmbedding d.rightEmbedding p q r) :
    Q.eval r =
      ((R.binaryOp d).toEnd (x, y) z hz).mapCohomology
        (i := ()) (i' := ()) (Morita.crossProduct (Q.eval p) (Q.eval q)) := by
  subst z
  exact (Q.eval_binary d p q r g).trans ((R.binaryOp d).endAt_h ..).symm

lemma paired_evaluation (Q : FilmEvaluation K R)
    (σ : TangleCategory.SplitPlace M.inside N.inside L.inside)
    (p : VacuumCobordism K h M) (q : VacuumCobordism K h N) (r : VacuumCobordism K h L)
    (g : Fork σ.l σ.r p q r) :
    evaluation Q r =
      (binaryAction R h M N L σ).ring (Morita.tensorClass (evaluation Q p) (evaluation Q q)) :=
  (binary_evaluation _ Q (R.emptyBoundaryOps.binary_empty ..) p q r (by
    rw [(R.emptyBoundaryOps.binary_supported ..).1, (R.emptyBoundaryOps.binary_supported ..).2.1]; exact g))

/-! Erasure at vacuum. -/

def erase (d : PhaseErasure R) (M : Manifold.Collars.CollaredPiece 2) :
    VacuumEnd R .lifted M →ₐ[ℂ] VacuumEnd R .bare M :=
  ((d.forgetPhase _).endAt emptyTangle).ring

lemma erase_reflect (d : PhaseErasure R) (hi : Injective (erase d M))
    (x : VacuumEnd R .lifted M) {g} (h : Morita.Homogeneous g (erase d M x).val) :
    Morita.Homogeneous g x.val := by
  refine ((d.forgetPhase _).mapCohomology (i := emptyTangle) (i' := emptyTangle)).reflects_degree ?_
    h
  intro a b e
  exact hi (a₁ := a) (a₂ := b) e

def eraseCobordism (p : VacuumCobordism K .lifted M) : VacuumCobordism K .bare M where
  diagram := p.diagram
  phase := 1
  strip := p.strip
  small := by simp
  compatiblePhase := FramedFamily.compatiblePhase_bare_iff.mpr rfl
  collar := ⟨TorusSheets.quarter, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

structure ErasureLaws (Q : FilmEvaluation K R) (d : PhaseErasure R) : Prop where
  pushforward (M N : Manifold.Collars.CollaredPiece 2) (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) (x) :
    erase d N (pushforward R .lifted M N e x) = pushforward R .bare M N e (erase d M x)
  evaluation {M : Manifold.Collars.CollaredPiece 2} (p : VacuumCobordism K .lifted M) : erase d M (evaluation Q p) = evaluation Q (eraseCobordism p)
  injective {M : Manifold.Collars.CollaredPiece 2} : NoCompactInteriorComponent M → Injective (erase d M)

section
variable {P : TangleCategories} {L' : PhaseLift P} {d : PhaseErasure L'.phased} (τ : d.Traces L')
include τ

private lemma forgetPhase_mapCohomology_toEnd {s t : PhasedSite .lifted} (p : UnaryOp s t)
    (q : UnaryOp s.forget t.forget) (eq : p.forget = q)
    (a : EnhancedSewing.PhasedTangle s) (b : EnhancedSewing.PhasedTangle t) (hp : p.obj a = b)
      (hq : q.obj a.forget = b.forget)
    (x : (L'.phased.C s).cohomHom a a) :
    (d.forgetPhase t).mapCohomology (((L'.phased.one p).toEnd a b hp).mapCohomology
      (i := ()) (i' := ()) x) =
      ((L'.phased.one q).toEnd _ _ hq).mapCohomology
        (i := ()) (i' := ()) ((d.forgetPhase s).mapCohomology x) := by
  subst q b
  exact τ.erase_one p x

private lemma erase_pushforward (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) (x) :
    erase d N (pushforward L'.phased .lifted M N e x) =
      pushforward L'.phased .bare M N e (erase d M x) := by
  let a := L'.phased.emptyBoundaryOps
  obtain ⟨p, k⟩ := a.unary_supported .lifted M N e
  obtain ⟨q, l⟩ := a.unary_supported .bare M N e
  exact (forgetPhase_mapCohomology_toEnd τ _ _
    (UnaryOp.forget_eq k l (congrArg Manifold.Collars.OrientedEmbedding.f (p.trans q.symm)))
    emptyTangle emptyTangle (a.unary_empty ..) (a.unary_empty ..) x.val)

private lemma erase_inj (h : NoCompactInteriorComponent M) : Injective (erase d M) := by
  intro x y e
  apply (show ∀ {A : Morita.DGAlgebra} {x y : Morita.AlgebraCohomology A}, x.val = y.val → x =
      y from fun h => h)
  apply L'.inj (t := nil .lifted M) h
  rw [← τ, ← τ]
  exact congrArg (fun z : VacuumEnd L'.phased .bare M =>
    (L'.drop (nil .bare M)).mapCohomology (i := emptyTangle) (i' := emptyTangle) z.val) e

end

open Skein.TangleCategory in
lemma erasureLaws {c : FilmComposition K} {z : Placements K} {b : DiskCategories c z}
    {S : DiskExtension b} {L' : PhaseLift S.categories} (Q : GeometricRepresentation S L')
    {d : PhaseErasure L'.phased} (τ : d.Traces L') :
    ErasureLaws Q.eval_phasedFilm d where
  pushforward _ _ := erase_pushforward τ
  injective := erase_inj τ
  evaluation {M} p := by
    apply (show ∀ {A : Morita.DGAlgebra} {x y : Morita.AlgebraCohomology A}, x.val = y.val → x =
        y from fun h => h)
    apply (L'.bare (nil .bare M) EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle).injective
    exact (τ (nil .lifted M) (Q.eval_phasedFilm.eval p)).trans ((Q.erase p).trans
        (Q.erase (eraseCobordism p)).symm)

abbrev torusModelCylinder := models.torus.cylinder

def sheet (Q : FilmEvaluation K R) (pos : Bool) : VacuumEnd R .bare torusModelCylinder :=
  evaluation Q (bareSheet models K pos)

lemma evaluation_sheet (Q : FilmEvaluation K R) {p : VacuumCobordism K .bare torusModelCylinder} {pos}
    (hp : SingleSheet (M := models) p pos) :
    evaluation Q p = sheet Q pos :=
  (hp.equal_value (singleSheet_bareSheet ..) Q)

lemma sheet_gr (Q : FilmEvaluation K R) (pos) :
    Morita.Homogeneous 0 (sheet Q pos).val :=
  (singleSheet_bareSheet models K pos).degree_zero ▸ Q.degree (bareSheet models K pos)

lemma erase_twin {Q : FilmEvaluation K R} {d : PhaseErasure R} (τ : ErasureLaws Q d)
    {p : VacuumCobordism K .lifted torusModelCylinder} (hp : OppositeSheets (M := models) p) (pos : Bool) :
    erase d torusModelCylinder (evaluation Q p) = sheet Q (!pos) * sheet Q pos := by
  rw [τ.evaluation]
  exact (hp.factor Q pos)

/-! Affine chart jet. -/

open Skein.TangleCategory AnnularWords.TorusSheets Skein.FramedFamily Filter
open scoped _root_.Topology

lemma axes_jet (e : Manifold.Collars.OrientedEmbedding torusModelCylinder.inside torusModelCylinder.inside) (c m : ℝ)
    (h : ∀ x, height (e.f x) = c + m * height x)
    (x : spacetime.X) (v : ModelSpace spacetime) :
    (derivAt spacetime spacetime (Prod.map e.f _root_.id) x v).2 = v.2 ∧
    ((derivAt spacetime spacetime (Prod.map e.f id) x v).1.2 : ℝ) = m * (id (α := ℝ) v.1.2) := by
  let f : spacetime.X → spacetime.X := Prod.map e.f _root_.id
  have hf : SmoothAt spacetime spacetime f x := (PhasedFilm.place_here e x).smoothAt
  have he (x : spacetime.X) := (smooth_height x.1).comp (A := spacetime) (x := x) smoothAt_fst
  have de (x : spacetime.X) (w : ModelSpace spacetime) :
      derivAt spacetime R (height ∘ Prod.fst) x w = w.1.2 := by
    erw [(smooth_height x.1).d_comp smoothAt_fst, d_fst, ContinuousLinearMap.comp_apply, d_height]
    rfl
  constructor
  · have := d_time x v
    change derivAt spacetime R (time ∘ f) x v = _ at this
    erw [(smooth_time _).d_comp hf, ContinuousLinearMap.comp_apply, d_time] at this
    exact this
  · have := (affine_jet (f := (height ∘ Prod.fst) ∘ f) (he x) m c
      (.of_forall fun y => h y.1)).2 v
    erw [(he _).d_comp hf, ContinuousLinearMap.comp_apply, de, de] at this
    exact this

section Reflection
variable (e : Manifold.Collars.OrientedEmbedding torusModelCylinder.inside torusModelCylinder.inside)

private lemma flip_single
    (he : ∀ x, height (e.f x) = -height x)
    {p : VacuumCobordism K .bare torusModelCylinder} (cap : p.SupportedIn (M := torusModelCylinder) e)
    {pos : Bool} (hp : SingleSheet (M := models) p pos) :
    SingleSheet (M := models) cap.pull (!pos) := by
  obtain ⟨_, w, t, s, c, d', hc, hd, rate, f⟩ := hp
  let a : Band := ⟨-w.val, by constructor <;> linarith [w.prop.1, w.prop.2]⟩
  have level (x) : (e.f x).2 = w ↔ x.2 = a := by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact (show height (e.f x) = w.val ↔ height x = -w.val by rw [he, neg_eq_iff_eq_neg])
  refine ⟨rfl, a, t, ?_, c, -d', hc, neg_ne_zero.mpr hd, ?_, ?_⟩
  · ext ⟨x, u⟩
    rw [cap.pull_supp, s]
    exact and_congr_right (fun _ => level x)
  · rw [mul_neg, neg_pos]
    rw [lt_iff_le_and_ne, and_iff_left (mul_ne_zero hc hd), ← not_lt, rate]
    simp
  · intro z v
    let v' := derivAt spacetime spacetime (Prod.map e.f _root_.id) ((z, a), t) v
    obtain ⟨h1, h2⟩ := axes_jet e 0 (-1) (by simpa using he) ((z, a), t) v
    change p.diagram.w (e.f (z, a), t) v' 0 = _ ∧ p.diagram.w (e.f (z, a), t) v' 1 = _

    have h : e.f (z, a) = ((e.f (z, a)).1, w) := Prod.ext rfl ((level _).mpr rfl)
    rw [h, (f ..).1, (f ..).2]
    erw [h1, h2]
    simp

lemma capture_single (he : Surjective e.f) {p : VacuumCobordism K .bare torusModelCylinder} {pos}
    (hp : SingleSheet (M := models) p pos) :
    p.SupportedIn (M := torusModelCylinder) e := by
  obtain ⟨plain, w, t, s, _⟩ := hp
  refine ⟨plain, univ ×ˢ {w}, ?_, (he.range_eq ▸ subset_univ _), ?_⟩
  · exact (isCompact_univ (X := Circle × Circle)).prod isCompact_singleton
  · intro x hx u
    rw [compatiblePhase_bare_iff.mp p.compatiblePhase]
    refine ⟨?_, rfl⟩
    by_contra h
    have : (x, u) ∈ TangleCategory.support p.diagram.w := h
    rw [s] at this
    exact hx ⟨trivial, this.2⟩

lemma pushforward_flip (Q : FilmEvaluation K R)
    (he : Surjective e.f)
    (neg : ∀ x, height (e.f x) = -height x)
    (pos : Bool) :
    pushforward R .bare torusModelCylinder torusModelCylinder e (sheet Q pos) = sheet Q (!pos) := by
  have hp := singleSheet_bareSheet models K (!pos)
  have h := capture_single e he hp
  have s := flip_single e neg h hp
  rw [Bool.not_not] at s
  rw [← evaluation_sheet Q s, capture_evaluation]
  rfl

end Reflection

/-! Series of sheets. -/

abbrev slab (M : Manifold.Collars.CollaredPiece 2) := (nil .bare M).movieDomain.toOpenManifold

abbrev framing (M : Manifold.Collars.CollaredPiece 2) := Frame (slab M)

def pullFrame (M N : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) (w : framing N) :
    framing M :=
  TangleCategory.pullFrame (slab M) (B := slab N) (Prod.map e.f _root_.id) w

lemma pullFrame_pullFrame (M N L : Manifold.Collars.CollaredPiece 2)
    (a : Manifold.Collars.OrientedEmbedding M.inside N.inside)
      (b : Manifold.Collars.OrientedEmbedding N.inside L.inside)
    (w : framing L) :
    Trace.pullFrame M N a (Trace.pullFrame N L b w) = Trace.pullFrame M L (a.comp b) w := by
  funext x
  exact (PhasedFilm.place_here a x).smoothAt.pullFrame_comp (PhasedFilm.place_here b _).smoothAt w

lemma pullFrame_supp (M N : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (w : framing N) (x t) :
    (x, t) ∈ TangleCategory.support (Trace.pullFrame M N e w) ↔ (e.f x, t) ∈ TangleCategory.support w :=
  (PhasedFilm.place_here e (x, t)).supp_iff

/-- Uniform mark of a positive sheet at our standard center. -/
structure StandardSheet (w : framing torusModelCylinder) : Prop where
  supp (x t) :
    (x, t) ∈ TangleCategory.support w ↔ t = Profile.midpoint ∧ x.2 = Profile.zeroBand
  jet (z v) :
    w ((z, Profile.zeroBand), Profile.midpoint) v 0 = 1/2 * id (α := ℝ) v.2 ∧

    w ((z, Profile.zeroBand), Profile.midpoint) v 1 = 1/2 * id (α := ℝ) v.1.2

lemma single_of_standardSheet {p : VacuumCobordism K .bare torusModelCylinder}
    (hs : StandardSheet p.diagram.w) (hp : p.diagram.list = []) :
    SingleSheet (M := models) p true :=
  ⟨hp, Profile.zeroBand, Profile.midpoint, Set.ext (fun _ => hs.supp ..), 1/2, 1/2,
    by norm_num, by norm_num, by norm_num, hs.jet⟩

def CompactSupport (M : Manifold.Collars.CollaredPiece 2) (w : framing M) : Prop :=
  ∃ s, IsCompact s ∧ ∀ x ∉ s, ∀ t, w (x, t) = 0

lemma StandardSheet.compactSupport {w} (s : StandardSheet w) : CompactSupport _ w := by
  refine ⟨univ ×ˢ {Profile.zeroBand},
    (isCompact_univ (X := Circle × Circle)).prod isCompact_singleton, fun x hx t => ?_⟩
  by_contra g
  exact hx ⟨trivial, ((s.supp x t).mp g).2⟩

lemma exists_pull_compressed (M N : Manifold.Collars.CollaredPiece 2)
    (p : VacuumCobordism K .bare N)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) (hp : p.diagram.list = [])
    (hs : CompactSupport M (Trace.pullFrame M N e p.diagram.w)) :
    ∃ q : VacuumCobordism K .bare M, q.diagram.list = [] ∧ q.diagram.w =
      Trace.pullFrame M N e p.diagram.w := by
  let r : CompactMovie M .bare :=
    { frame := Trace.pullFrame M N e p.diagram.w
      phase := 1
      regular := fun x => (PhasedFilm.place_here e x).pull (p.nice_plain hp _)
      compatiblePhase := compatiblePhase_bare_iff.mpr rfl

      compactSupport := by
        obtain ⟨s, h, g⟩ := hs
        exact ⟨s, h, fun x hx t => ⟨g x hx t, rfl⟩⟩
      emptyNearEnds := by
        obtain ⟨d, a, b, _⟩ := p.strip.1
        refine ⟨d, fun x t h => ⟨?_, rfl⟩⟩
        change (p.diagram.w (e.f x, t)).comp _ = 0
        rcases h with h | h
        · rw [a _ _ h]; rfl
        rw [b _ _ h]; rfl }
  exact ⟨r.phasedFilm K, rfl, rfl⟩

private lemma insert_pullback {e : Manifold.Collars.OrientedEmbedding M.inside N.inside}
    {p : VacuumCobordism K .bare N} {q : VacuumCobordism K .bare M}
    (hq : q.diagram.list = [])
    (eq : q.diagram.w = Trace.pullFrame M N e p.diagram.w) :
    q.IsPart e p [] := by
  refine ⟨⟨?_, eq.symm⟩, ?_⟩
  · unfold Filling.Sends
    rw [hq]
    exact .nil
  · rw [compatiblePhase_bare_iff.mp q.compatiblePhase, compatiblePhase_bare_iff.mp
        p.compatiblePhase]
    rfl

variable {I : Type}

structure DisjointCollars (N : Manifold.Collars.CollaredPiece 2) (I : Type) where
  compress (i : I) : Manifold.Collars.OrientedEmbedding N.inside N.inside
  collar (i : I) : Manifold.Collars.OrientedEmbedding torusModelCylinder.inside N.inside
  apart (i) : Disjoint (range (compress i).f) (range (collar i).f)
  fixes {i j} : j ≠ i → (collar j).comp (compress i) = collar j

namespace DisjointCollars
variable (r : DisjointCollars N I)

structure SheetUnion (s : List I) (w : framing N) : Prop where
  standard (i) : i ∈ s → StandardSheet (Trace.pullFrame torusModelCylinder N (r.collar i) w)
  covers {x t} : (x, t) ∈ TangleCategory.support w → ∃ i ∈ s, x ∈ range (r.collar i).f

def split (i : I) : SplitPlace N.inside torusModelCylinder.inside N.inside :=
  ⟨_, _, r.apart i⟩

variable {r} {i : I} {s : List I} {w : framing N}

lemma fixed {j : I} (h : j ≠ i) (x) :
    (r.compress i).f ((r.collar j).f x) = (r.collar j).f x :=
  congrArg (fun p => p.f x) (r.fixes h)

lemma apart_collar {j : I} (h : j ≠ i) :
    Disjoint (range (r.collar j).f) (range (r.collar i).f) :=
  (r.apart i).mono_left (by rintro _ ⟨x, rfl⟩; exact ⟨_, fixed h x⟩)

lemma SheetUnion.compactSupport (g : r.SheetUnion s w) : CompactSupport N w := by
  let f (j : I) (z : Circle × Circle) :=
    (r.collar j).f (z, Profile.zeroBand)
  refine ⟨⋃ j ∈ s, range (f j), ?_, ?_⟩
  · apply s.finite_toSet.isCompact_biUnion
    intro j _
    exact isCompact_range ((r.collar j).embedding.continuous.comp
      (continuous_id.prodMk continuous_const))
  · intro x hx t
    by_contra e
    obtain ⟨j, hj, ⟨⟨z, w'⟩, rfl⟩⟩ := g.covers e
    obtain ⟨_, rfl⟩ := ((g.standard j hj).supp (z, w') t).mp ((pullFrame_supp ..).mpr e)
    exact hx (mem_iUnion₂.mpr ⟨j, hj, z, rfl⟩)

lemma SheetUnion.tail (g : r.SheetUnion (i::s) w) (hi : i ∉ s) :
    r.SheetUnion s (Trace.pullFrame N N (r.compress i) w) where
  standard j hj := by
    rw [pullFrame_pullFrame, r.fixes (by rintro rfl; contradiction : j ≠ i)]
    exact g.standard j (List.mem_cons_of_mem _ hj)
  covers := by
    intro x t h
    obtain ⟨j, hj, y, e⟩ := g.covers ((pullFrame_supp ..).mp h)
    have n : j ≠ i := by
      rintro rfl
      exact disjoint_left.mp (r.apart j) (mem_range_self x) ⟨y, e⟩
    exact ⟨j, (List.mem_cons.mp hj).resolve_left n, y,
      (r.compress i).inj ((fixed n y).trans e)⟩

lemma SheetUnion.decompose {p : VacuumCobordism K .bare N} (g : r.SheetUnion (i::s) p.diagram.w)
    (hp : p.diagram.list = []) (hi : i ∉ s) :
    ∃ (q : VacuumCobordism K .bare N) (a : VacuumCobordism K .bare torusModelCylinder),
      Fork (r.split i).l (r.split i).r q a p ∧
      q.diagram.list = [] ∧ r.SheetUnion s q.diagram.w ∧
      SingleSheet (M := models) a true := by
  have u := g.tail hi
  have v := g.standard i List.mem_cons_self
  obtain ⟨q, q1, q2⟩ := exists_pull_compressed N N p (r.compress i) hp u.compactSupport
  obtain ⟨a, a1, a2⟩ := exists_pull_compressed torusModelCylinder N p (r.collar i) hp v.compactSupport
  refine ⟨q, a, ⟨⟨[],[], hp, insert_pullback q1 q2, insert_pullback a1 a2⟩, ?_⟩,
    q1, q2.symm ▸ u, single_of_standardSheet (a2.symm ▸ v) a1⟩

  constructor
  · intro x h
    change p.diagram.w x = _
    have hz : p.diagram.w x = 0 := by
      rcases x with ⟨x, t⟩
      by_contra hh
      obtain ⟨j, hj, y, rfl⟩ := g.covers hh
      by_cases n : j = i
      · cases n; exact h (.inr ⟨y, rfl⟩)
      exact h (.inl ⟨_, fixed n y⟩)
    rw [hz]
    rfl
  · rw [compatiblePhase_bare_iff.mp p.compatiblePhase]
    exact fun _ _ => rfl

lemma SheetUnion.empty_eq_id {p : VacuumCobordism K .bare N} (g : r.SheetUnion [] p.diagram.w)
    (hp : p.diagram.list = []) : p.Id := by
  refine ⟨⟨hp, ?_⟩, compatiblePhase_bare_iff.mp p.compatiblePhase⟩
  funext x
  change p.diagram.w x = _
  rcases x with ⟨x, t⟩
  have e : p.diagram.w (x, t) = 0 := by
    by_contra h
    obtain ⟨_, ⟨⟩, _⟩ := g.covers h
  rw [e]
  rfl

variable (r)

def legSheet (Q : FilmEvaluation K R) (pos : Bool) (i : I) : VacuumEnd R .bare N :=
  pushforward R .bare torusModelCylinder N (r.collar i) (sheet Q pos)

lemma legSheet_gr (Q : FilmEvaluation K R) (pos i) :
    Morita.Homogeneous 0 (r.legSheet Q pos i).val :=
  pushforward_gr _ (sheet_gr ..)

def CompressionInvariant (R : PhasedCategories) : Prop :=
  ∀ (i : I) (x), pushforward R .bare N N (r.compress i) x = x

variable (C : AlgebraAction R .bare) {r}

include C

lemma CompressionInvariant.central (h : r.CompressionInvariant R) (Q : FilmEvaluation K R) (pos i)
    (x) :
    Commute (r.legSheet Q pos i) x := by
  rw [← h i x]
  exact (commute_pushforward C (r.split i) x (sheet Q pos) (sheet_gr ..)).symm

lemma SheetUnion.eval_eq_product (h : r.CompressionInvariant R) (Q : FilmEvaluation K R)
    {p : VacuumCobordism K .bare N} (g : r.SheetUnion s p.diagram.w) (hp : p.diagram.list = [])
    (nd : s.Nodup) :
    evaluation Q p = (s.map (r.legSheet Q true)).prod := by
  induction s generalizing p with
  | nil =>
    rw [List.map_nil, List.prod_nil]
    exact Q.eval_id _ (g.empty_eq_id hp)
  | cons i s ih =>
    obtain ⟨hi, n⟩ := List.nodup_cons.mp nd
    obtain ⟨q, a, u, v, s', one⟩ := g.decompose hp hi
    rw [paired_evaluation Q (r.split i) q a p u, evaluation_sheet Q one,
        paired_prod_rev C _ _ _ (sheet_gr ..), List.map_cons, List.prod_cons]
    exact congrArg (r.legSheet Q true i * ·) ((h i _).trans (ih s' v n))

end DisjointCollars

end Restoration.Trace

end

end OAI.Geometry.ExoticSphere
