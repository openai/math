import OAI.Geometry.ExoticSphere.Excision.PausedReparametrizations
import OAI.Geometry.Skein.BoundaryAction.MovieComposition
import OAI.Geometry.Skein.BoundaryShift
import OAI.Geometry.Skein.GradedPairing

/-!
The evaluation of a straight tangle pairs its two pieces and accounts for the sign of relabeling.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

def round {W : Manifold.Collars.CompactPiece 3} (s : Manifold.Collars.CornerCut W) :
    Skein.EnhancedSewing.BoundaryCuts s where
  left := west s
  right := east s
  outside := outer s
  read_left := ⟨rfl, rfl⟩
  read_right := ⟨rfl, rfl⟩
  read_out := ⟨rfl, rfl⟩
  leftEmbedding := leftEmbedding s
  rightEmbedding := rightEmbedding s
  via_left := funext s.cut.map_innerLeft
  via_right := funext s.cut.map_innerRight

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

/-! We check degree first. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

open OAI.Topology.AlexanderSpanier

variable {p : Marks h s} {l : LeftTangle s p} {n : RightTangle s p} {m : SeamTangle s p}

lemma euler_seam (m : SeamTangle s p) :
    HasEuler (TangleCategory.support m.tangle.w) (EnhancedSewing.boundaryShift (seamPiece s) p) :=
  show HasEuler _ ((0, EnhancedSewing.boundaryShift (seamPiece s) p) : ℤ × ℤ).2 by
    rw [← Skein.PrismEvaluation.degreeShift_eq_boundaryShift m]
    exact SurfaceDegree.tangle_hasEuler m.tangle

lemma euler_collar {a : UnrestrictedSheet K W} {l r : Band}
    (hm : ∀ t ∈ Ioo l r, ∀ x, AgreesAtSeam m a.field (x, t)) (hlr : l < r) :
    HasEuler (TangleCategory.support a.w ∩ slab s (Ioo l r) : Set _) (EnhancedSewing.boundaryShift
        (seamPiece s) p) := by
  have e {x t} (ht : t ∈ Ioo l r) :
      collar s (x, t) ∈ TangleCategory.support a.w ↔ x ∈ TangleCategory.support m.tangle.w := by
    rw [← (collar_localDiffeo s _).supp_iff]
    have eq := congrArg Fiber.frame (hm t ht x)
    change (collarField s a.field (x, t)).frame ≠ 0 ↔ _
    rw [eq]
    exact SurfaceDegree.supp_fst (B := Manifold.Gluing.openBand) m.tangle.w (x, t)
  have hs : TangleCategory.support a.w ∩ slab s (Ioo l r) = collar s '' (TangleCategory.support m.tangle.w ×ˢ Ioo l r) :=
    le_antisymm
      (by rintro _ ⟨hx, ⟨x, t⟩, ht, rfl⟩; exact ⟨_, ⟨(e ht.2).mp hx, ht.2⟩, rfl⟩)
      (by
        rintro _ ⟨⟨x, t⟩, ht, rfl⟩
        exact ⟨(e ht.2).mpr ht.1, (slab_collar ..).mpr ht.2⟩)
  rw [hs]
  apply hasEuler_image (collar_emb s).isEmbedding
  have he : IsEmbedding (Prod.map id Subtype.val :
      s.seam.toCollaredPiece.inside.X × Band → s.seam.toCollaredPiece.inside.X × ℝ) :=
    .prodMap .id .subtypeVal
  rw [← Euler.image_iff he, prodMap_image_prod, image_id]
  have hi : Subtype.val '' (Ioo l r) = Ioo l.val r.val :=
    le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      (fun t ht => ⟨⟨t, l.2.1.trans ht.1, ht.2.trans r.2.2⟩, ht, rfl⟩)
  rw [hi]
  exact Euler.prod_Ioo (euler_seam m) hlr

section Cost

variable [BallRealization]

variable {c : Gluing} {w : Sheet K (whole c l n)}

lemma Straight.side_counts (h : SeamIsotopy.Straight m w.val) (hc : c.PreservesSeam) (i : Bool) :
    HasEuler (TangleCategory.support w.val.w ∩ pieceInterior s i : Set _) (χ (TangleCategory.support (h.half hc i).val.w)) := by
  have e (x) : (pieceInclusion s i).f x ∈ TangleCategory.support w.val.w ↔ x ∈ TangleCategory.support (h.half hc i).val.w := by
    rw [← (place_here (pieceInclusion s i) x).supp_iff]
    have e := congrArg Field.frame (h.split hc i).pull_mark
    exact (congrArg (fun a => x ∈ TangleCategory.support a) e).to_iff
  have hs :
      TangleCategory.support w.val.w ∩ pieceInterior s i = (pieceInclusion s i).f '' TangleCategory.support (h.half hc i).val.w :=
    le_antisymm
      (by rintro _ ⟨hx, x, rfl⟩; exact ⟨x, (e x).mp hx, rfl⟩)
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨(e x).mpr hx, x, rfl⟩)
  rw [hs]
  exact hasEuler_image (pieceInclusion s i).embedding.isEmbedding ⟨Sheet.finite (h.half hc i), rfl⟩

lemma Straight.euler (h : SeamIsotopy.Straight m w.val) (hc : c.PreservesSeam) :
    χ (TangleCategory.support w.val.w) =
      χ (TangleCategory.support (h.left hc).val.w) + χ (TangleCategory.support (h.right hc).val.w) - EnhancedSewing.boundaryShift
        (seamPiece s) p := by
  obtain ⟨a, b, ⟨ha, hb⟩, hm⟩ := mem_nhds_iff_exists_Ioo_subset.mp h.center
  have := SurfaceDegree.metrizable (Interior W)
  refine (Euler.seam w.thick.lc (pieceInclusion s false).embedding.isOpen_range
      (pieceInclusion s true).embedding.isOpen_range
    (slab_open s isOpen_Ioo) ?_ ?_ (h.side_counts hc false) (h.side_counts hc true)
    (euler_collar (fun _ hz => hm hz) (ha.trans hb)) ?_ ?_).2
  · intro x _
    by_cases hx : x ∈ range (centralSlice s)
    · obtain ⟨x, rfl⟩ := hx
      exact .inl (.inr ((slab_collar s (x, 0)).mpr ⟨ha, hb⟩))
    exact (pieceInclusion_cover s x hx).imp_left Or.inl
  · exact disjoint_left.mpr (by rintro _ ⟨x, rfl⟩; exact pieceInclusion_apart s false x)
  · erw [inter_assoc, slab_left s hb.le]
    exact euler_collar (m := m) (fun _ hz => hm ⟨hz.1, hz.2.trans hb⟩) ha
  · erw [inter_assoc, slab_right s ha.le]
    exact euler_collar (m := m) (fun _ hz => hm ⟨ha.trans hz.1, hz.2⟩) hb

omit [BallRealization] in
lemma placedLabels_grade (s : Manifold.Collars.CornerCut W) (i : Bool)
    (a : UnrestrictedSheet K (piece s i)) :
    (placedLabels s i a).map (fun k => k.label.g) = a.labeledGerms.map (fun k => k.label.g) := by
  unfold placedLabels
  rw [List.map_map]
  rfl

lemma Straight.degree_eq (h : SeamIsotopy.Straight m w.val) (hc : c.PreservesSeam) :
    w.val.degree =
      (h.left hc).val.degree + (h.right hc).val.degree + (0, EnhancedSewing.boundaryShift
          (seamPiece s) p) := by
  unfold GermDiagram.degree
  erw [((h.via hc).perm.map _).sum_eq, List.map_append, placedLabels_grade, placedLabels_grade,
    List.sum_append, h.euler hc]
  apply Prod.ext <;> simp
  abel

end Cost

open Skein.SeparatingCut (SignedPerm)

variable [HasMovieOperations] {r : PhasedCategories} {R : FilmEvaluation K r}
variable {P : GradedEvaluation R} {B : GluingAdjoints r}
variable {HL : Morita.LeftModule (r.C (boundarySite h s.L))}
  {HR : Morita.LeftModule (r.C (boundarySite h s.R))}
variable {J : SewnModule B (round s).toCutTriple HL HR}

set_option genInjectivity false

structure PieceEvaluations (P : GradedEvaluation R)
    (J : SewnModule B (round s).toCutTriple HL HR) where
  rigid : B.gluing.PreservesSeam
  left : BoundaryEvaluation P s.L HL
  right : BoundaryEvaluation P s.R HR

namespace PieceEvaluations

variable (C : PieceEvaluations P J)
variable {w v : Sheet K (whole B.gluing l n)}

def pairEvaluations (m : SeamTangle s p)
    (a : Sheet K (leftPieceWire B.gluing l m)) (b : Sheet K (rightPieceWire B.gluing m n)) :
    J.paste.cohomology (whole B.gluing l n) () :=
  J.pairing l n m (C.left.eval a) (C.right.eval b)

def evaluateStraight (w : Sheet K (whole B.gluing l n)) (h : SeamIsotopy.Straight m w.val) :=
  permutationSign s w.val • C.pairEvaluations m (h.left C.rigid) (h.right C.rigid)

theorem evaluateStraight_graded [BallRealization] (h : SeamIsotopy.Straight m w.val) :
    Morita.Homogeneous w.val.degree (C.evaluateStraight w h) := by
  rw [h.degree_eq C.rigid]
  exact (J.gr_pairing ((C.left.sheetEvaluation _).degree _)
      ((C.right.sheetEvaluation _).degree _)).smul _

variable {a a' : Sheet K (leftPieceWire B.gluing l m)}
  {b b' : Sheet K (rightPieceWire B.gluing m n)}

lemma pairEvaluations_relist {x y} (ha : SignedPermutation a.val x a'.val)
    (hb : SignedPermutation b.val y b'.val) :
    C.pairEvaluations m a b = (x*y) • C.pairEvaluations m a' b' := by
  have e : C.left.eval a = x • C.left.eval a' :=
    (C.left.sheetEvaluation _).honest.signedPermutation ha
  have f : C.right.eval b = y • C.right.eval b' :=
    (C.right.sheetEvaluation _).honest.signedPermutation hb
  change J.pairingLinear l n m (C.left.eval a) (C.right.eval b) = _
  erw [e, map_smul, LinearMap.smul_apply, f, map_smul, smul_smul]
  rfl

lemma evaluateStraight_relist (h : SeamIsotopy.Straight m w.val) {z}
    (e : SignedPermutation w.val z v.val) :
    C.evaluateStraight w h = z • C.evaluateStraight v (h.relist e) := by
  obtain ⟨x, y, hx, hy, he⟩ := h.half_relist C.rigid (h.relist e) e
  unfold evaluateStraight
  rw [C.pairEvaluations_relist hx hy, smul_smul, he, smul_smul]

lemma evaluateStraight_gluesPieces (h : SeamIsotopy.Straight m w.val)
    (he : GluesPieces s a.val b.val w.val) :
    C.evaluateStraight w h = C.pairEvaluations m a b := by
  have e : h.left C.rigid = a := h.half_eq C.rigid he.half_left
  have f : h.right C.rigid = b := h.half_eq C.rigid he.half_right
  rw [evaluateStraight, he.permutationSign_one, one_smul, e, f]

lemma evaluateStraight_via (h : SeamIsotopy.Straight m w.val)
    (a : Sheet K (leftPieceWire B.gluing l m)) (b : Sheet K (rightPieceWire B.gluing m n))
    (e : halfField s false w.val.field = a.val.field)
    (f : halfField s true w.val.field = b.val.field)
    {z} (v : SignedPerm LabeledGerm.gradeZ w.val.labeledGerms
        (placedLabels s false a.val ++ placedLabels s true b.val) z) :
    C.evaluateStraight w h = z • C.pairEvaluations m a b := by
  have he : SignedPermutation w.val z (restoreGerms w v.perm).val := ⟨rfl, v⟩
  rw [C.evaluateStraight_relist h he, C.evaluateStraight_gluesPieces (a := a) (b := b) (h.relist he)
      ⟨e, f, rfl⟩]

end PieceEvaluations
end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

/-! `StraightIsotopyInvariant` (post-motion) is the principle of invariance across straight
families. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

variable {d : OpenUnit} {c : Gluing} {p : Marks h s}
variable {l : LeftTangle s p} {n : RightTangle s p} {m : SeamTangle s p} {t : Band}
variable {w v : Sheet K (whole c l n)}

lemma Retimed.motion {f : CollarPause d} (hd : ProductBoundaryCollar c l n d)
    (hr : Retimed s d f.run w.val v.val) :
    Motion h 1 w.val v.val := by
  choose b hb using fun r => (f.interpolate_admissibleReparam (.idMap d) s w.val hr.toAdmissibleReparam
    (fun x => .inl (CollarPause.positiveDerivative_idMap _ _)) r).retime hd
  have hw : SheetFamily R unitIntervalSet b :=
    family_retime hd (.const w) (f.interpolate_smoothReparamFamily (.idMap d) _) hb
  have hv : b 0 = v := Retimed.unique (by simpa only [CollarPause.interpolate_zero] using hb 0) hr
  have hu : b 1 = w :=
    Retimed.unique (by simpa only [CollarPause.interpolate_one, CollarPause.idMap_run] using hb 1)
      (retimed_id ..)
  exact hv ▸ hu ▸ hw.motion.symm

structure SliceEvaluation (d : OpenUnit) (w : Sheet K (whole c l n)) (t : Band) where
  inside : t ∈ SeamIsotopy.openBand d
  regular : RegularSlice s w.val t
  seam : SeamTangle s p
  representsSlice : RepresentsSlice seam w.val t
  collarPause : CollarPause d
  holds : LocallyConstantAtZero collarPause.run t
  output : Sheet K (whole c l n)
  retimed : Retimed s d collarPause.run w.val output.val

lemma SliceEvaluation.straight (r : SliceEvaluation d w t) :
    SeamIsotopy.Straight r.seam r.output.val :=
  r.retimed.straight r.regular r.representsSlice r.holds

lemma sliceEvaluation (hd : ProductBoundaryCollar c l n d)
    (ht : t ∈ SeamIsotopy.openBand d) (hr : RegularSlice s w.val t) :
      Nonempty (SliceEvaluation d w t) := by
  obtain ⟨m, hm⟩ := hr.representsSlice hd (openBand_closedBand ht)
  obtain ⟨e, he⟩ := exists_lt d
  obtain ⟨p⟩ := pause he ht
  obtain ⟨v, hv⟩ := (p.admissibleReparam hr).retime hd
  exact ⟨ht, hr, m, hm, p.toCollarPause, p.holds, v, hv⟩

lemma some_sliceEvaluation (hd : ProductBoundaryCollar c l n d) (w : Sheet K (whole c l n)) :
    ∃ t, Nonempty (SliceEvaluation d w t) :=
  let ⟨t, ht, hr⟩ := exists_regular s w.thick d
  ⟨t, sliceEvaluation hd ht hr⟩

variable [HasMovieOperations] {r : PhasedCategories} {R : FilmEvaluation K r}
variable {P : GradedEvaluation R} {B : GluingAdjoints r}
variable {HL : Morita.LeftModule (r.C (boundarySite h s.L))}
  {HR : Morita.LeftModule (r.C (boundarySite h s.R))}
variable {J : SewnModule B (round s).toCutTriple HL HR}

namespace PieceEvaluations

variable {C : PieceEvaluations P J}
variable {w v : Sheet K (whole B.gluing l n)}

def StraightIsotopyInvariant (C : PieceEvaluations P J) :=
  ∀ ⦃p : Marks h s⦄ ⦃l n⦄
    ⦃w : ℝ → Sheet K (whole B.gluing l n)⦄ ⦃m : ℝ → SeamTangle s p⦄
    (u : StraightFamily s FramedFamily.R unitIntervalSet m w),
    C.evaluateStraight (w 0) (u.straight (0 : ℝ)) = C.evaluateStraight (w 1) (u.straight (1 : ℝ))

lemma evaluateStraight_congr (C : PieceEvaluations P J) {m' : SeamTangle s p}
    {hw : SeamIsotopy.Straight m w.val} {hv : SeamIsotopy.Straight m' v.val}
    (h : w = v) : C.evaluateStraight w hw = C.evaluateStraight v hv := by
  subst v
  cases hw.same hv
  rfl

def evaluateSlice (C : PieceEvaluations P J) (q : SliceEvaluation d w t) :=
  C.evaluateStraight q.output q.straight

lemma StraightIsotopyInvariant.pause (pm : C.StraightIsotopyInvariant)
    (hd : ProductBoundaryCollar B.gluing l n d)
    (q : SliceEvaluation d w t) {e} (g : Pause d e t)
    (h : ∀ x ∈ closedBand e, q.collarPause.run x = t)
    (hv : Retimed s d g.run w.val v.val) :
    C.evaluateSlice q = C.evaluateStraight v (hv.straight q.regular q.representsSlice g.holds) := by
  choose b hb using fun r =>
    (g.mix_admissibleReparam q.regular q.collarPause q.retimed.toAdmissibleReparam h r).retime hd
  have u : StraightFamily s FramedFamily.R unitIntervalSet (fun _ => q.seam) b :=
    straightFamily_plateau hd (.const w) (q.collarPause.interpolate_smoothReparamFamily g.toCollarPause _) hb
      (openBand_closedBand q.inside) (fun _ => q.regular) (fun _ => q.representsSlice)
      ((q.holds.and g.holds).mono fun _ h => q.collarPause.interpolate_same g.toCollarPause h.1 h.2)
  have h₀ := hb 0
  have h₁ := hb 1
  rw [CollarPause.interpolate_zero] at h₀
  rw [CollarPause.interpolate_one] at h₁
  exact (C.evaluateStraight_congr (hw := q.straight) (q.retimed.unique h₀)).trans
    ((pm u).trans (C.evaluateStraight_congr (h₁.unique hv)))

lemma StraightIsotopyInvariant.evaluateSlice_eq_of_sameHeight (pm : C.StraightIsotopyInvariant)
    (hd : ProductBoundaryCollar B.gluing l n d) (q q' : SliceEvaluation d w t) :
    C.evaluateSlice q = C.evaluateSlice q' := by
  obtain ⟨e, he, hz, hz'⟩ := ((eventually_lt_atBot d).and
    ((closedBand_near q.holds).and (closedBand_near q'.holds))).exists
  obtain ⟨g⟩ := SeamIsotopy.pause he q.inside
  obtain ⟨v, hv⟩ := (g.admissibleReparam q.regular).retime hd
  rw [pm.pause hd q g hz hv, pm.pause hd q' g hz' hv]
  exact C.evaluateStraight_congr rfl

lemma StraightIsotopyInvariant.evaluateSlice_eq_evaluateStraight (pm : C.StraightIsotopyInvariant)
    (hd : ProductBoundaryCollar B.gluing l n d) (q : SliceEvaluation d w 0)
    (hw : SeamIsotopy.Straight m w.val) : C.evaluateSlice q = C.evaluateStraight w hw := by
  choose b hb using fun r => (q.collarPause.interpolate_admissibleReparam (.idMap d) s w.val q.retimed.toAdmissibleReparam
    (fun _ => .inl (CollarPause.positiveDerivative_idMap ..)) r).retime hd
  let f (r) := (q.collarPause.interpolate (.idMap d) r).run
  have h₀ := hb 0
  have h₁ := hb 1
  rw [CollarPause.interpolate_zero] at h₀
  rw [CollarPause.interpolate_one, CollarPause.idMap_run] at h₁
  have hf (r) : f r 0 = 0 := q.collarPause.interpolate_same _ q.holds.eq_of_nhds rfl r
  have hz : ∀ᶠ u in 𝓝 (0 : Band), ∀ r x, AgreesAtSeam m (b r).val.field (x, u) := by
    obtain ⟨e, he⟩ := (closedBand_near hw.center).exists
    filter_upwards [q.holds, openBand_nhds e] with u hu hz r x
    exact (hb r).center (he _ (q.collarPause.interpolate_closedBand (CollarPause.idMap d)
      (by rw [hu]; exact closedBand_zero e) (openBand_closedBand hz) r) x)
  have hs (r) : SeamIsotopy.Straight m (b r).val :=
    ⟨(hb r).avoidsLabels (fun x => disjoint_left.mp hw.noLabels ((collar_centralSlice ..).mpr (hf r))),
      hz.mono fun _ h => h r⟩
  have u : StraightFamily s FramedFamily.R unitIntervalSet (fun _ => m) b :=
    ⟨family_retime hd (.const w) (q.collarPause.interpolate_smoothReparamFamily (.idMap d) _) hb, hs,
      hz.mono fun _ h r _ => h r, DecoratedTangleFamilyOn.const _⟩
  exact (C.evaluateStraight_congr (hw := q.straight) (q.retimed.unique h₀)).trans
    ((pm u).trans (C.evaluateStraight_congr (h₁.unique (retimed_id ..))))

def IndependentOfSlice (C : PieceEvaluations P J) :=
  ∀ ⦃p : Marks h s⦄ ⦃l : LeftTangle s p⦄ ⦃n : RightTangle s p⦄ ⦃d⦄,
    ProductBoundaryCollar B.gluing l n d → ∀ ⦃w : Sheet K (whole B.gluing l n)⦄ ⦃t u⦄
      (q : SliceEvaluation d w t) (q' : SliceEvaluation d w u),
      C.evaluateSlice q = C.evaluateSlice q'

abbrev Evaluation (J : SewnModule B (round s).toCutTriple HL HR) (l : LeftTangle s p)
    (n : RightTangle s p) :=
  Sheet K (whole B.gluing l n) → J.paste.cohomology (whole B.gluing l n) ()

structure RepresentsEvaluation (C : PieceEvaluations P J) (d : OpenUnit)
    (f : Evaluation (K := K) J l n) :
    Prop where
  isotopyInvariant : C.StraightIsotopyInvariant
  productBoundaryCollar : ProductBoundaryCollar B.gluing l n d
  reads : ∀ w t (q : SliceEvaluation d w t), f w = C.evaluateSlice q

lemma representsEvaluation (pm : C.StraightIsotopyInvariant) (tc : C.IndependentOfSlice)
    (hd : ProductBoundaryCollar B.gluing l n d) :
    ∃ f : Evaluation (K := K) J l n, RepresentsEvaluation C d f :=
  have h := some_sliceEvaluation hd
  ⟨fun w => C.evaluateSlice (Classical.choice (h w).choose_spec), pm, hd,
    fun _ _ q => tc hd _ q⟩

namespace RepresentsEvaluation

variable {f : Evaluation (K := K) J l n}

lemma evaluateStraight (hf : RepresentsEvaluation C d f) (hw : SeamIsotopy.Straight m w.val) :
    f w = C.evaluateStraight w hw :=
  let ⟨q⟩ := sliceEvaluation hf.productBoundaryCollar (openBand_zero d) (hw.regular w.thick)
  (hf.reads _ _ q).trans (hf.isotopyInvariant.evaluateSlice_eq_evaluateStraight
      hf.productBoundaryCollar q hw)

lemma relist (hf : RepresentsEvaluation C d f) {z} (e : SignedPermutation w.val z v.val) :
    f w = z • f v := by
  obtain ⟨t, ⟨q⟩⟩ := some_sliceEvaluation hf.productBoundaryCollar w
  obtain ⟨u, hu⟩ := (q.retimed.toAdmissibleReparam.relist e).retime hf.productBoundaryCollar
  have hk := q.retimed.relist w.thick e hu
  have hs : RepresentsSlice q.seam v.val t :=
    show sliceField s v.val.field t = _ by rw [←e.1]; exact q.representsSlice
  let q' : SliceEvaluation d v t :=
    ⟨q.inside, q.regular.relist e, q.seam, hs, q.collarPause, q.holds, u, hu⟩
  rw [hf.reads _ _ q, hf.reads _ _ q']
  exact C.evaluateStraight_relist q.straight hk

lemma fixed (hf : RepresentsEvaluation C d f) {w : ℝ → Sheet K (whole B.gluing l n)}
    (hw : SheetFamily FramedFamily.R unitIntervalSet w)
    (ht : t ∈ SeamIsotopy.openBand d) (hr : ∀ r, RegularSlice s (w r).val t) :
    f (w 0) = f (w 1) := by
  obtain ⟨e, he⟩ := exists_lt d
  obtain ⟨g⟩ := pause he ht
  choose m hm using fun r => (hr r).representsSlice hf.productBoundaryCollar (openBand_closedBand ht)
  choose v hv using fun r => (g.admissibleReparam (hr r)).retime hf.productBoundaryCollar
  let q (r) : SliceEvaluation d (w r) t :=
    ⟨ht, hr r, m r, hm r, g.toCollarPause, g.holds, v r, hv r⟩
  have u : StraightFamily s FramedFamily.R unitIntervalSet m v :=
    straightFamily_plateau hf.productBoundaryCollar hw
      (fun z _ => ((g.toCollarPause.collarReparam.smoothAt z.2).comp smoothAt_snd).smoothGermWithin) hv
      (openBand_closedBand ht) hr hm (g.holds.mono fun _ h _ => h)
  rw [hf.reads _ _ (q 0), hf.reads _ _ (q 1)]
  exact hf.isotopyInvariant u

lemma isotopy_and_swap (hf : RepresentsEvaluation C d f) : IsotopyAndSwapInvariant f where
  motion {w v} h := by
    obtain ⟨g, hg, rfl, rfl⟩ := motion_sheetFamily h
    suffices hc : IsLocallyConstant (fun x : ℝ => f (g x)) from
      hc.apply_eq_of_preconnectedSpace 0 1
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨t, ht, hr⟩ := exists_regular s (g x).thick d
    have h := regular_near hg hf.productBoundaryCollar (openBand_closedBand ht) (mem_univ x) hr
    rw [nhdsWithin_univ] at h
    change ∀ᶠ y in 𝓝 (x : ℝ), RegularSlice s (g y).val t at h
    obtain ⟨a, b, hx, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    let σ r := (1-Real.smoothTransition r)*y + Real.smoothTransition r*x
    have hm (r) : σ r ∈ Ioo a b :=
      convex_Ioo a b hy hx (sub_nonneg.mpr (Real.smoothTransition.le_one r))
        (Real.smoothTransition.nonneg r) (sub_add_cancel (1 : ℝ) _)
    have hd : SmoothChangeOn FramedFamily.R FramedFamily.R unitIntervalSet univ σ := by
      have hσ : ContDiff ℝ (⊤:ℕ∞) σ :=
        ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
          (Real.smoothTransition.contDiff.mul contDiff_const)
      exact ⟨fun _ _ => trivial, fun _ _ =>
        (smoothAt_of_global (A := Skein.FramedFamily.R) (B := Skein.FramedFamily.R) (f := σ) hσ.contMDiff _).smoothGermWithin⟩
    have e : f (g (σ 0)) = f (g (σ 1)) :=
      hf.fixed (hg.reparam hd) ht (fun r => h (hm r))
    simpa [σ, Real.smoothTransition.zero, Real.smoothTransition.one] using e
  swap e := hf.relist e.signedPermutation

end RepresentsEvaluation

end PieceEvaluations
end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere
