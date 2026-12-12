import OAI.Geometry.ExoticSphere.Disk.PerfectObjects
import OAI.Geometry.ExoticSphere.DiskSubstitution.ExtensionCriteria
import OAI.Geometry.Skein.SignedDisk.Generators.MovieSpan
import OAI.Geometry.Skein.SignedDisk.ResolutionCube.PlanarColoring
import OAI.Geometry.Skein.SignedDisk.TangleCategory.BraidFraming
import OAI.Geometry.Skein.SignedDisk.TangleCategory.CrossingLaws
import OAI.Geometry.Skein.SignedDisk.WebSector.FullFaithfulness
import OAI.Geometry.Skein.SignedDisk.Writhe.Splicing

/-!
Graded comparisons for elementary strands and crossings extend to complexes for words of tangles.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory EnhancedSewing PhasedTangle ExoticSphere.Disk.Barrel
open WebSector _root_.OAI.Geometry.Skein.SignedDisk.ResolutionCube MovieMap
open ExoticSphere.Disk.Matching SignedDisk
open Lee.Diagram (OrientedBoundary Word Step)

variable {K : BallOperations} {T : TangleCategory.TangleOperations} {F : TangleOperad} {P : F.OperadLaws}
variable {V : TangleAction K T webSector} (L : FramingComparison V) (v : PerfectedComparison V F P)
variable {p : ExoticSphere.Disk.Barrel.Ends} {w : BarrelFrame}

abbrev orientedBoundary (r : ExoticSphere.Disk.Barrel.Boundary) :=
  r.toOrderedConfig.orderedDiagram.boundary

abbrev degree (r : ExoticSphere.Disk.Barrel.Boundary) :=
  MovieMap.boundaryDegree (orientedBoundary r)

lemma degree_n (r : ExoticSphere.Disk.Barrel.Boundary) : (Braid.degree r).size = r.n :=
  r.toOrderedConfig.single_size

abbrev complexes (p : ExoticSphere.Disk.Barrel.Ends) :=
  ResolutionCube.WebComplexes .special (Braid.degree p.l) (Braid.degree p.r)

abbrev realization (p : ExoticSphere.Disk.Barrel.Ends) : complexes p ⥤ₕ F.disk p :=
  Realization.realizationFunctor v p

lemma realization_ff (p : ExoticSphere.Disk.Barrel.Ends) :
    (realization v p).underlying.FullyFaithful :=
  Realization.realizationFunctor_ff v p

lemma realization_web (p : ExoticSphere.Disk.Barrel.Ends)
    (z : Web (Braid.degree p.l) (Braid.degree p.r)) :
    (Realization.realization v).Pure p (Realization.unmarkedData z)
      ((realization v p).obj (ResolutionCube.webObject _ z)) 0 :=
  Realization.realizationFunctor_webAtZero v p z

lemma realization_pure (p : ExoticSphere.Disk.Barrel.Ends) (b x d) :
    (Realization.realization v).Pure p b x d ↔
      ∃ z : Web (Braid.degree p.l) (Braid.degree p.r),
        (Realization.unmarkedData z).Similar b ∧
        Nonempty ((F.disk p).ShiftedIso ((realization v p).obj (ResolutionCube.webObject _ z)) x
            d) :=
  Realization.qDegree_iff v p b x d

private def StackOp {A B C : Morita.BundledCategory} (F : TangleOperad)
    (l m r : ExoticSphere.Disk.Barrel.Boundary)
    (op : A.tensorProduct B ⥤₀ C) (u : A ⥤ₕ F.disk ⟨l, m⟩)
    (w : B ⥤ₕ F.disk ⟨m, r⟩) (z : C ⥤ₕ F.disk ⟨l, r⟩) : Prop :=
  ∀ x y g, (F.disk ⟨l, r⟩).Isomorphic
    (F.composeDiskObjects l m r g (u.obj x) (w.obj y)) (z.obj (op.obj (x, y)))

private lemma src (l m r : ExoticSphere.Disk.Barrel.Boundary) :
    StackOp F l m r (Realization.reducedSector.stack l.boundaryList m.boundaryList r.boundaryList)
      (Realization.realizationFunctor v ⟨l, m⟩) (Realization.realizationFunctor v ⟨m, r⟩)
        (Realization.realizationFunctor v ⟨l, r⟩) :=
  Realization.realizationFunctor_pair v

private lemma mid (l m r : ExoticSphere.Disk.Barrel.Boundary) :
    StackOp F l m r (CategoryTheory.TwistedComplex.extendFunctor₂
        ((WebSector.stack (Braid.degree l) (Braid.degree m)
            (Braid.degree r)).gradedCategory .special))
      (realization v ⟨l, m⟩) (realization v ⟨m, r⟩) (realization v ⟨l, r⟩) :=
  src v l m r

private lemma dst (l m r : ExoticSphere.Disk.Barrel.Boundary) :
    StackOp F l m r (stackFunctor (a := Braid.degree l) (b := Braid.degree m)
        (c := Braid.degree r) .special)
      (realization v ⟨l, m⟩) (realization v ⟨m, r⟩) (realization v ⟨l, r⟩) :=
  mid v l m r

lemma realization_pair {l m r : ExoticSphere.Disk.Barrel.Boundary} (x : complexes ⟨l, m⟩)
    (y : complexes ⟨m, r⟩)
    (g : CylinderReparam.OrderedPair) :
    (F.disk ⟨l, r⟩).Isomorphic
      (F.composeDiskObjects l m r g ((realization v ⟨l, m⟩).obj x) ((realization v ⟨m, r⟩).obj y))
      ((realization v ⟨l, r⟩).obj (ResolutionCube.stack x y)) := by
  exact dst v l m r x y g

abbrev tangleObject (V : TangleAction K T webSector) (p : ExoticSphere.Disk.Barrel.Ends)
    (a : p.DiskTangle) :
    complexes p := V.obj a

lemma realization_way (p : ExoticSphere.Disk.Barrel.Ends) (a : p.DiskTangle) :
    (F.disk p).Isomorphic ((realization v p).obj (tangleObject V p a)) (F.objectOfDiagram p a) :=
  Realization.realizationFunctor_actual v p a

lemma realization_braid (j : ExoticSphere.Disk.Barrel.Tangle p w) :
    (F.disk p).Isomorphic ((realization v p).obj (tangleObject V p j.diskTangle)) (j.value F) := by
  unfold ExoticSphere.Disk.Barrel.Tangle.value
  rw [show j.actual = unphasedDecoratedTangle _ j.diskTangle from DecoratedTangle.unphased_ext rfl]
  exact realization_way v p j.diskTangle

lemma realization_change (j : ExoticSphere.Disk.Barrel.Tangle p w) {z : complexes p} {d}
    (h : (complexes p).ShiftedIso z (tangleObject V p j.diskTangle) d) :
    Nonempty ((F.disk p).ShiftedIso ((realization v p).obj z) (j.value F) d) :=
  zero_add d ▸ ⟨(h.map (realization v p)).trans (realization_braid v j).some.change⟩

include L in
lemma realization_named (j : ExoticSphere.Disk.Barrel.Tangle p w)
    {x : Word (orientedBoundary p.l) (orientedBoundary p.r)}
    (h : ReadsWord (Braid.basedTangle j).toTangle x) :
    Nonempty ((F.disk p).ShiftedIso ((realization v p).obj (ResolutionCube.reduce
            (structureData.cube x)))
      (j.value F) (0, -(Braid.basedTangle j).framingIndex)) :=
  realization_change v j (L.diagramShift h)

lemma similar_braid (j : ExoticSphere.Disk.Barrel.Tangle p w)
    {z : Generators.BoundaryWeb (orientedBoundary p.l) (orientedBoundary p.r)}
    (h : Generators.RepresentsColorings (Braid.basedTangle j).toTangle z) :
    (Realization.unmarkedData z).Similar j.matching := by
  obtain ⟨e, c⟩ := h
  refine Coloring.Similar.symm ⟨⟨(Equiv.ofBijective _ (strandColoring_bij j)).trans e.symm,
    fun a => ?_, fun a => ?_, fun i => i.elim⟩⟩
  · refine ((c (e.symm (strandColoring j a))).1).trans ?_
    rw [e.apply_symm_apply]
    exact congrArg List.ofFn (funext fun i => congrArg (LocallyConstantColor.color a) (tipW j i))
  · refine ((c (e.symm (strandColoring j a))).2).trans ?_
    rw [e.apply_symm_apply]
    exact congrArg List.ofFn (funext fun i => congrArg (LocallyConstantColor.color a) (tipE j i))

include L in
lemma graded_of_flat (j : ExoticSphere.Disk.Barrel.Tangle p w) (h : Flat w) :
    (Realization.realization v).Pure p j.matching (j.value F) (0,
        -(Braid.basedTangle j).framingIndex) := by
  obtain ⟨⟨z, s, _⟩, price⟩ := Generators.planar _ (silhouette j h)
  obtain ⟨i⟩ := price z s
  have c :
      (complexes p).ShiftedIso (reducedTangle (Braid.basedTangle j)) (tangleObject V p j.diskTangle)
        (0, -(Braid.basedTangle j).framingIndex) :=
    L.tangleShift _
  obtain ⟨g⟩ := realization_change v j c
  have k :
      (complexes p).Isomorphic (ResolutionCube.webObject _ z)
        (reducedTangle (Braid.basedTangle j)) :=
    ⟨(CategoryTheory.TwistedComplex.componentIso reduceBase z).iso.trans (reduceIso i).symm⟩
  have f := (realization_web v p z).similar (similar_braid j s)
  exact ((f.via (k.map (realization v p))).pluggingDegree g).cast (add_zero _)

include L

lemma flatRule [FramingLaws] : (Realization.realization v).FlatRule := by
  intro p w j h
  refine ⟨_, graded_of_flat L v j h, fun g => ?_⟩
  exact neg_eq_zero.mpr ((Braid.basedTangle j).hasBlackboardEnds.framingIndex_zero (upward j g)
      (silhouette j h).1)

lemma layoutLaws [FramingLaws] : (Realization.realization v).CompositionLaws P V.juxtaposition where
  flat := flatRule L v
  stitch := Realization.stitches v
  horizontal := Realization.horizontal v

lemma crossingTriple_linearIndependent [FramingLaws] [BraidsAreBricks]
    (p : ExoticSphere.Disk.Barrel.Ends) (l : p.l.n = 2)
    {a : Option Bool → p.DiskTangle} (b : CrossingTriple a 0) :
    (Realization.realization v).IndependentCorner p a := by
  obtain ⟨z⟩ := b.smoothings
  have i :
      (complexes p).Isomorphic (ResolutionCube.webObject _ z.throughWeb)
        (tangleObject V p (a none)) :=
    b.flat_like L z
  have e := (degree_n p.l).trans l
  have c :
      Nonempty ((complexes p).Crossing (tangleObject V p (a (some false)))
          (tangleObject V p (a (some true)))
      (tangleObject V p (a none)) (ResolutionCube.webObject _ z.turnWeb)) :=
    b.crossingTriangle L z
  refine GradedRealization.CornerSummand.like ⟨?_, _, ?_,
      ⟨c.some.map (realization v p) (realization_ff v p)⟩⟩
    (realization_way v p _) (realization_way v p _) (realization_way v p _)
  · exact ((realization_web v p z.throughWeb).similar
      (z.straight.silhouette_band e)).via (i.map (realization v p))
  exact (realization_web v p z.turnWeb).similar
    (z.bent.silhouette_bent e (z.straight.size.symm.trans e) .capCup_localColoring)

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory EnhancedSewing PhasedTangle ExoticSphere.Disk.Barrel
open WebSector _root_.OAI.Geometry.Skein.SignedDisk.ResolutionCube MovieMap
open ExoticSphere.Disk.Matching SignedDisk
open Lee.Diagram (OrientedBoundary Word Step)

variable {K : BallOperations} {T : TangleCategory.TangleOperations} {F : TangleOperad} {P : F.OperadLaws}
variable {V : TangleAction K T webSector} (L : FramingComparison V) (v : PerfectedComparison V F P)
variable {p : ExoticSphere.Disk.Barrel.Ends} {w : BarrelFrame}
open Projection.Braid (Realizes)

lemma orientedBoundary_surj : Function.Surjective orientedBoundary := by
  rintro ⟨n, x⟩
  let y (i : Fin n) : ℝ := (i.val : ℝ) / (n+1)
  have d : 0 < (n:ℝ)+1 := by positivity
  have small (i : Fin n) : |y i| < 1 := by
    have h : (i.val:ℝ) < n := by exact_mod_cast i.isLt
    rw [abs_of_nonneg (show 0 ≤ y i by unfold y; positivity)]
    exact (div_lt_one d).mpr (by linarith)
  have inc : StrictMono y := by
    intro i j h
    exact (div_lt_div_iff_of_pos_right d).mpr
      (by exact_mod_cast show i.val < j.val from h)
  exact ⟨.pins y small inc x, congrArg (OrientedBoundary.mk n)
      (funext (Boundary.pins_plus y small inc x))⟩

lemma size_of {l : ExoticSphere.Disk.Barrel.Boundary} {s} (h : l.signs = s) : l.n = s.length :=
  l.signs_length.symm.trans (congrArg List.length h)

lemma fw_of {l : ExoticSphere.Disk.Barrel.Boundary} {s} (h : l.signs = s) (a : ∀ b ∈ s, b = true)
    (i) : l.plus i = true :=
  a _ (h ▸ List.mem_ofFn.mpr ⟨i, rfl⟩)

variable {A B : OrientedBoundary} {s : Step A B} {u : Word A B}
variable {k : ℕ} {e : Bool}

/-- Slot and sign of the step. -/
structure CrossingAt (s : Step A B) (k : ℕ) (e : Bool) : Prop where
  kind : kind s = .inr e
  off : offset s = k

lemma CrossingAt.size (d : CrossingAt s k e) : A.n = B.n := by
  have := d.kind
  cases s <;> first | rfl | contradiction

lemma CrossingAt.bit (d : CrossingAt s k e) :
    matchBit s = if (ResolutionCube.direction A)[k]? = (ResolutionCube.direction A)[k+1]? then e
      else !e := by
  rw [match_of_kind d.kind, d.off]

private lemma peek_swap {n : ℕ} (x : Fin n → Bool) (a b : Fin n) (i : ℕ) :
    (List.ofFn (x ∘ (Equiv.swap a b)))[i]? =
      if i = a.val then (List.ofFn x)[b.val]?
      else if i = b.val then (List.ofFn x)[a.val]?
      else (List.ofFn x)[i]? := by
  by_cases h : i < n
  · simp only [List.getElem?_ofFn, dite_eq_left h, dite_eq_left a.isLt, dite_eq_left b.isLt,
      Function.comp_apply, Equiv.swap_apply_def, Fin.ext_iff, Fin.eta]
    split <;> first | rfl | split <;> rfl
  · rw [ite_eq_right (by rintro rfl; exact h a.isLt), ite_eq_right (by rintro rfl; exact h b.isLt)]
    simp only [List.getElem?_ofFn, dite_eq_right h]

lemma CrossingAt.peek (d : CrossingAt s k e) (i : ℕ) :
    (ResolutionCube.direction B)[i]? =
      if i = k then (ResolutionCube.direction A)[k+1]?
      else if i = k+1 then (ResolutionCube.direction A)[k]?
      else (ResolutionCube.direction A)[i]? := by
  obtain ⟨a, rfl⟩ := d
  cases s with
  | cup | cap => contradiction
  | cross j e x y g =>
    subst y
    exact peek_swap x j.top j.bot i

abbrev singleStep (s : Step A B) : Word A B := .cons s (.nil _)

lemma writheSign_smoothings (e : Bool) :
    SmoothingPair.writhe e = ExoticSphere.Disk.Matching.sign e := by
  cases e <;> rfl

lemma CrossingAt.writhe (d : CrossingAt s k e) :
    wordWrithe (singleStep s) = ExoticSphere.Disk.Matching.sign (matchBit s) := by
  simp [wordWrithe, writheStep, d.kind, writheSign_smoothings]

lemma crossingWord_nil (h : Realizes u []) : ResolutionCube.width u = 0 ∧ wordWrithe u = 0 := by
  cases h
  exact ⟨rfl, by rw [wordWrithe]⟩

lemma crossingWord_singleStep (h : Realizes u [(k, e)]) :
    ∃ s, CrossingAt s k e ∧ u = singleStep s := by
  generalize g : [(k, e)] = l at h
  cases h with
  | nil => contradiction
  | cross _ _ _ _ _ t =>
    cases g
    cases t
    exact ⟨_, ⟨rfl, rfl⟩, rfl⟩

private lemma pair {j : ℕ} (h : Realizes u [(k, e), (j, e)]) :
    ∃ (C : OrientedBoundary) (s : Step A C) (t : Step C B),
      CrossingAt s k e ∧ CrossingAt t j e ∧ u = (singleStep s).cat (singleStep t) := by
  generalize g : [(k, e), (j, e)] = l at h
  cases h with
  | nil => contradiction
  | cross i _ x y h t =>
    cases g
    obtain ⟨_, d, rfl⟩ := crossingWord_singleStep t
    exact ⟨_, .cross i e x y h, _, ⟨rfl, rfl⟩, d, rfl⟩

lemma crossingWord_pair {j : ℕ} (h : Realizes u [(k, e), (j, e)]) :
    ∃ (m : ExoticSphere.Disk.Barrel.Boundary) (s : Step A (orientedBoundary m))
      (t : Step (orientedBoundary m) B),
      CrossingAt s k e ∧ CrossingAt t j e ∧ u = (singleStep s).cat (singleStep t) := by
  obtain ⟨C, s, t, a, b, c⟩ := pair h
  obtain ⟨m, rfl⟩ := orientedBoundary_surj C
  exact ⟨m, s, t, a, b, c⟩

variable {C : OrientedBoundary} {t : Step B C}

lemma pass_slots (f e : Bool) :
    crossingOrder f e = [((!f).toNat,e), (f.toNat,e)] := by cases f <;> rfl

lemma pass_bits {f b : Bool}
    (h : ResolutionCube.direction A = capCupThroughRow true b f)
    (l : CrossingAt s (!f).toNat e) (r : CrossingAt t f.toNat e) :
    matchBit s = (if b then e else !e) ∧
    matchBit t = (if b then e else !e) := by
  rw [l.bit, r.bit, l.peek, l.peek, h]
  cases f <;> cases b <;> exact ⟨rfl, rfl⟩

lemma turn_bits (h : ResolutionCube.direction A = [true, true])
    (l : CrossingAt s 0 e) (r : CrossingAt t 0 e) :
    matchBit s = e ∧ matchBit t = e := by
  rw [l.bit, r.bit, l.peek, l.peek, h]
  exact ⟨rfl, rfl⟩

lemma singleStep_bit {a b : Bool} (h : ResolutionCube.direction A = [a, b]) (d : CrossingAt s 0 e) :
    matchBit s = if a = b then e else !e := by
  rw [d.bit, h]; simp

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory EnhancedSewing PhasedTangle ExoticSphere.Disk.Barrel
open WebSector _root_.OAI.Geometry.Skein.SignedDisk.ResolutionCube MovieMap
open ExoticSphere.Disk.Matching SignedDisk
open Lee.Diagram (OrientedBoundary Word Step)

variable {K : BallOperations} {T : TangleCategory.TangleOperations} {F : TangleOperad} {P : F.OperadLaws}
variable {V : TangleAction K T webSector} (L : FramingComparison V) (v : PerfectedComparison V F P)
variable {p : ExoticSphere.Disk.Barrel.Ends} {w : BarrelFrame}

variable {l m r : ExoticSphere.Disk.Barrel.Boundary}

def RepresentsCube (p : ExoticSphere.Disk.Barrel.Ends) (u : Word (orientedBoundary p.l)
      (orientedBoundary p.r)) (x : F.disk p) (d : Degree) :
    Prop :=
  Nonempty ((F.disk p).ShiftedIso ((realization v p).obj (ResolutionCube.reduce
          (structureData.cube u))) x d)

lemma representsCube_exists (p : ExoticSphere.Disk.Barrel.Ends)
    (u : Word (orientedBoundary p.l) (orientedBoundary p.r)) (d : Degree) :
    ∃ x, RepresentsCube v p u x d :=
  ⟨_, ⟨(F.shift p.index).iso _ _⟩⟩

variable {v} {d f : Degree}

lemma RepresentsCube.change {u x y}
    (a : RepresentsCube v p u x d) (b : RepresentsCube v p u y f) :
    Nonempty ((F.disk p).ShiftedIso x y (f-d)) := by
  rw [sub_eq_add_neg]
  obtain ⟨c⟩ := a
  obtain ⟨g⟩ := b
  exact ⟨c.symm.trans g⟩

lemma stitch_changes (P : F.OperadLaws)
    {x x' : F.disk ⟨l, m⟩} {y y' : F.disk ⟨m, r⟩}
    (a : (F.disk ⟨l, m⟩).ShiftedIso x x' d)
    (b : (F.disk ⟨m, r⟩).ShiftedIso y y' f)
    (g) :
    Nonempty ((F.disk ⟨l, r⟩).ShiftedIso
      (F.composeDiskObjects l m r g x y) (F.composeDiskObjects l m r g x' y') (d + f)) :=
  ⟨(b.map ((P.composeDisks l m r g).right x)).trans
    (a.map ((P.composeDisks l m r g).left y'))⟩

lemma RepresentsCube.stitch {u t x y}
    (a : RepresentsCube v ⟨l, m⟩ u x d) (b : RepresentsCube v ⟨m, r⟩ t y f)
    (g) :
    RepresentsCube v ⟨l, r⟩ (u.cat t) (F.composeDiskObjects l m r g x y) (d+f) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  have e : (complexes ⟨l, r⟩).Isomorphic
      (ResolutionCube.stack (ResolutionCube.reduce (structureData.cube u)) (ResolutionCube.reduce (structureData.cube t))) (ResolutionCube.reduce (structureData.cube (u.cat t))) :=
    ⟨(reduceStackIso ..).trans (reduceIso (structureData.stackIso u t).iso)⟩
  have s := (realization_pair v _ _ g).trans (e.map (realization v ⟨l, r⟩))
  obtain ⟨c⟩ := stitch_changes P a b g
  exact add_zero (d+f) ▸ (show RepresentsCube v ⟨l, r⟩ (u.cat t) _ (_ + 0) from
    ⟨s.symm.some.change.trans c⟩)

variable {s : Step (orientedBoundary p.l) (orientedBoundary p.r)} {k : ℕ} {e : Bool} {x : F.disk p}

lemma RepresentsCube.tri (a : RepresentsCube v p (singleStep s) x d)
    (h : CrossingAt s k e)
    {b : Coloring Empty} (sty : LocalColoring p.l.n p.l.n k .bent b) :
    ∃ y : Bool → F.disk p,
      (∀ i, (Realization.realization v).Pure p (if e = i then .through p.l.n else b)
        (y i) (d + SmoothingPair.raw (matchBit s) i)) ∧
      (F.disk p).FormsTriangle (y true) x (y false) := by
  obtain ⟨c⟩ := a
  obtain ⟨n⟩ := smoothingPair_exists h.kind
  have tw :
      (complexes p).ShiftedCone (ResolutionCube.reduce (structureData.cube (singleStep s)))
        (n.complex e)
      (fun i => 0 + SmoothingPair.raw (matchBit s) i) :=
    crossingCone_step h.kind (.refl ..) n
  obtain ⟨w, g, _, _, _, t⟩ := tw.some_perfectTriangle
  let f (i) := (F.shift p.index).iso d ((realization v p).obj (w i))
  refine ⟨fun i => (F.shift p.index).obj d ((realization v p).obj (w i)), ?_,
      (t.formsTriangle.map (realization v p)).shift (f true) c (f false)⟩
  intro i
  have e₁ := ((g i).map (realization v p)).trans (f i)
  have e₂ := ((realization_web v p (n.face e i)).pluggingDegree e₁).cast
    (show _ = d + SmoothingPair.raw (matchBit s) i by rw [add_zero, zero_add])
  apply e₂.similar
  unfold SmoothingPair.face
  split
  · exact n.straight.silhouette_through.trans
      (by rw [← degree_n]; exact .refl _)
  · exact n.bent.silhouette_bent (degree_n p.l)
      (n.straight.size.symm.trans (degree_n p.l)) (h.off.symm ▸ sty)

variable (v)
include L

lemma representsCube_named (j : ExoticSphere.Disk.Barrel.Tangle p w) {u}
    (h : ReadsWord (Braid.basedTangle j).toTangle u) :
    RepresentsCube v p u (j.value F) (0, -(Braid.basedTangle j).framingIndex) :=
  realization_named L v j h

variable [FramingLaws]

lemma blue_turn (j : ExoticSphere.Disk.Barrel.Tangle p w) {k : ℤ}
    (a : p.l.signs = [true]) (rate : CrossingData w []) (frame : WindingTurn w k) :
    (Realization.realization v).Pure p (.through 1) (j.value F) (0, -k) := by
  have size : p.l.n = 1 := size_of a
  obtain ⟨u, n, t, cost⟩ := exists_crossing_word_turn j (fw_of a (by simp)) rate frame
  obtain ⟨h, wr⟩ := crossingWord_nil t
  obtain ⟨z, style⟩ := FramingComparison.flat_web 0 h
  have c :
      (complexes p).ShiftedIso (ResolutionCube.webObject _ z) (tangleObject V p j.diskTangle)
        (0, -(Braid.basedTangle j).framingIndex) :=
    L.flat n h style
  obtain ⟨g⟩ := realization_change v j c
  have t := (realization_web v p z).similar style.silhouette_through
  have e := (t.pluggingDegree g).cast (show _ = (0, -k) by simp [cost, wr, size])
  rwa [← (degree_n p.l).trans size]

omit L [FramingLaws] in
lemma writheCorrection_add_raw (g i : Bool) :
    (0, -ExoticSphere.Disk.Matching.sign g) + SmoothingPair.raw g i =
      ExoticSphere.Disk.Matching.shift g i := by
  cases g <;> cases i <;> rfl

lemma single (j : ExoticSphere.Disk.Barrel.Tangle p w) {a b e : Bool}
    (h : p.l.signs = [a, b]) (rate : CrossingData w [(0, e)]) (sky : PositiveVertical w) :
    ∃ x : Bool → F.disk p,
      (∀ i, (Realization.realization v).Pure p (.smoothing e i) (x i)
        (ExoticSphere.Disk.Matching.shift (if a = b then e else !e) i)) ∧
      (F.disk p).FormsTriangle (x true) (j.value F) (x false) := by
  have size : p.l.n = 2 := size_of h
  obtain ⟨_, n, t, cost⟩ := exists_crossing_word_upright j rate sky
  obtain ⟨s, d, rfl⟩ := crossingWord_singleStep t
  obtain ⟨x, r, tri⟩ := (representsCube_named L v j n).tri d
    (b := Coloring.capCup.erase) (by rw [size]; exact .capCup_localColoring)
  refine ⟨x, fun i => ?_, tri⟩
  have g := r i
  rw [cost, d.writhe, writheCorrection_add_raw, singleStep_bit (A := orientedBoundary p.l) h d] at g
  apply g.similar
  unfold Coloring.smoothing
  rw [size]
  split
  · exact Coloring.band_through.symm
  · exact .refl _

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory EnhancedSewing PhasedTangle ExoticSphere.Disk.Barrel
open WebSector _root_.OAI.Geometry.Skein.SignedDisk.ResolutionCube MovieMap
open ExoticSphere.Disk.Matching SignedDisk
open Lee.Diagram (OrientedBoundary Word Step)

variable {K : BallOperations} {T : TangleCategory.TangleOperations} {F : TangleOperad} {P : F.OperadLaws}
variable {V : TangleAction K T webSector} (L : FramingComparison V) (v : PerfectedComparison V F P)
variable {p : ExoticSphere.Disk.Barrel.Ends} {w : BarrelFrame}
open ExoticSphere.AnnularWords (writheShift)
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory (Crossing)
variable {l m r : ExoticSphere.Disk.Barrel.Boundary}

variable {v}

lemma exists_gradedBrick_of_pure {b x d} (a : (Realization.realization v).Pure p b x d)
    (t : b.InjectiveBoundary) :
    ∃ y : complexes p, Generators.GradedBrick y ∧
      Nonempty ((F.disk p).ShiftedIso ((realization v p).obj y) x d) := by
  obtain ⟨z, h, c⟩ := (realization_pure v ..).mp a
  exact ⟨_, Generators.gradedBrick_thin _ ((Realization.circleFree z _).mp (t.to h.symm)), c⟩

lemma simpleDegreeZeroEnd_of_gradedBrick (v : PerfectedComparison V F P) {y : complexes p}
    (h : Generators.GradedBrick y) :
    Crossing.SimpleDegreeZeroEnd ((realization v p).obj y) := by
  obtain ⟨n, bd, line⟩ := h
  exact (Crossing.SimpleDegreeZeroEnd.map_iff _ (realization_ff v p _ _)).mpr
    ⟨(complexes p).underlying.one_degree _, n, fun g => line _ g, fun g => bd _ _ g⟩

lemma simpleDegreeZeroEnd_of_pure {b x d} (a : (Realization.realization v).Pure p b x d) (t : b.InjectiveBoundary) :
    Crossing.SimpleDegreeZeroEnd (S := F.disk p) x :=
  let ⟨_, h, ⟨c⟩⟩ := exists_gradedBrick_of_pure a t
  (simpleDegreeZeroEnd_of_gradedBrick v h).shiftedIso c

variable {Q : PlanarRealization F P} (ok : Q.toGradedRealization = Realization.realization v)

include ok in
lemma RepresentsCube.keeps {u x d} (c : RepresentsCube v ⟨m, r⟩ u x d)
    (h : Generators.BraidWord u) :
    Q.Keeps m r x := by
  intro l b y f a t g
  rw [ok] at a
  obtain ⟨z, p, ⟨e⟩⟩ := exists_gradedBrick_of_pure a t
  have q :
      Generators.GradedBrick (ResolutionCube.stack z (ResolutionCube.reduce
            (structureData.cube u))) := by
    have half :=
      p.equivalenceOnHomology (Generators.stackInvertible_braidWord Generators.generatorLayouts
          h).reduce.post
    exact half
  obtain ⟨j⟩ := realization_pair v z (ResolutionCube.reduce (structureData.cube u)) g
  obtain ⟨c⟩ := c
  exact ((simpleDegreeZeroEnd_of_gradedBrick (p := ⟨l, r⟩) v q).iso j.symm).shiftedIso
    (stitch_changes P e c g).some

lemma CrossingAt.braidWord {A B : OrientedBoundary} {s : Step A B} {k e} (d : CrossingAt s k e) :
    Generators.BraidWord (singleStep s) := by
  have := d.kind
  cases s with
  | cup | cap => contradiction
  | cross => simp [Generators.BraidWord,Generators.NoncrossingStep]

variable {e : Bool} {k : ℕ}

def center (e a : Bool) : Degree := -SmoothingPair.raw a e

lemma center_bent (e a : Bool) :
    center e a + SmoothingPair.raw a (!e) = writheShift (-ExoticSphere.Disk.Matching.sign e) := by
  cases e <;> cases a <;> rfl

include ok

lemma RepresentsCube.crossingFactor {s : Step (orientedBoundary m) (orientedBoundary r)} {x}
    (c : RepresentsCube v ⟨m, r⟩ (singleStep s) x (center e (matchBit s)))
    (d : CrossingAt s k e) {b : Coloring Empty} (sty : LocalColoring m.n m.n k .bent b) :
    Q.CrossingFactor m r e b x := by
  refine ⟨c.keeps ok d.braidWord, ?_⟩
  obtain ⟨y, h, t⟩ := c.tri d sty
  rw [ok]
  refine ⟨y e, y (!e), ?_, ?_, ?_⟩
  · have l := h e
    rw [ite_eq_left rfl, center, neg_add_cancel] at l
    exact l
  · have l := h (!e)
    rw [ite_eq_right (by cases e <;> decide), center_bent] at l
    exact l
  · cases e <;> exact t

lemma RepresentsCube.pair {s : Step (orientedBoundary l) (orientedBoundary m)}
    {t : Step (orientedBoundary m) (orientedBoundary r)}
    {x d} (c : RepresentsCube v ⟨l, r⟩ ((singleStep s).cat (singleStep t)) x d)
    {j} (a : CrossingAt s k e) (b : CrossingAt t j e)
    {f g : Coloring Empty}
    (sty : LocalColoring l.n l.n k .bent f)
    (sty' : LocalColoring l.n l.n j .bent g)
    {h : Degree} (cost : d - (center e (matchBit s) + center e (matchBit t)) = h) :
    Q.CrossingFactors l r e f g x h := by
  have size : l.n = m.n := a.size
  obtain ⟨y, p⟩ := representsCube_exists v ⟨l, m⟩ (singleStep s) (center e (matchBit s))
  obtain ⟨z, q⟩ := representsCube_exists v ⟨m, r⟩ (singleStep t) (center e (matchBit t))
  have h := p.stitch q .half
  exact ⟨⟨m, y, z, p.crossingFactor ok a sty, q.crossingFactor ok b (size ▸ sty'),
    h.keeps ok ((Generators.braidWord_cat ..).mpr ⟨a.braidWord, b.braidWord⟩),
    cost ▸ h.change c⟩⟩

variable [FramingLaws]
include L

lemma pass_read (j : ExoticSphere.Disk.Barrel.Tangle ⟨m, r⟩ w) {b f : Bool}
    (h : m.signs = capCupThroughRow true b f) (rate : CrossingData w (crossingOrder f e))
      (sky : PositiveVertical w) :
    Q.CrossingFactors m r e (Coloring.capCupThrough (!f) (!f)).erase
      (Coloring.capCupThrough f f).erase
      (j.value F) (writheShift (ExoticSphere.Disk.Matching.sign e - ExoticSphere.Disk.Matching.sign
            (if b then e else !e))) := by
  have size : m.n = 3 := (size_of h).trans (by cases f <;> rfl)
  rw [pass_slots] at rate
  obtain ⟨u, n, k, cost⟩ := exists_crossing_word_upright j rate sky
  obtain ⟨_, s, t, l, p, rfl⟩ := crossingWord_pair k
  obtain ⟨i, w'⟩ := pass_bits (A := orientedBoundary m) h l p
  apply (representsCube_named L v j n).pair ok l p
  · rw [size]; exact .threeStrandTurn _
  · rw [size]; exact .threeStrandTurn _
  · rw [cost, wordWrithe_cat, l.writhe, p.writhe, i, w']
    cases e <;> cases b <;> rfl

lemma turn_read (j : ExoticSphere.Disk.Barrel.Tangle ⟨m, r⟩ w)
    (h : m.signs = [true, true]) (rate : CrossingData w [(0, e), (0, e)])
    (frame : WindingTurn w (ExoticSphere.Disk.Matching.sign e)) :
    Q.CrossingFactors m r e Coloring.capCup.erase Coloring.capCup.erase
      (j.value F) (0, -2 * ExoticSphere.Disk.Matching.sign e) := by
  have size : m.n = 2 := size_of h
  obtain ⟨u, n, k, cost⟩ := exists_crossing_word_turn j (fw_of h (by simp)) rate frame
  obtain ⟨_, s, t, l, p, rfl⟩ := crossingWord_pair k
  obtain ⟨i, w'⟩ := turn_bits (A := orientedBoundary m) h l p
  apply (representsCube_named L v j n).pair ok l p
  · rw [size]; exact .capCup_localColoring
  · rw [size]; exact .capCup_localColoring
  · rw [cost, wordWrithe_cat, l.writhe, p.writhe, i, w']
    change (0, -(ExoticSphere.Disk.Matching.sign e + ExoticSphere.Disk.Matching.sign e +
          (m.n : ℤ)*ExoticSphere.Disk.Matching.sign e)) - _ = _
    rw [size]
    cases e <;> rfl

theorem purityLaws : Q.DoubleCrossingLaws where
  pure a t := simpleDegreeZeroEnd_of_pure (v := v) (ok ▸ a) t
  concentrated a b := Realization.concentrated v (ok ▸ a) (ok ▸ b)
  stable := P.stable_crossing
  blue_turn j a h g := ok.symm ▸ blue_turn L v j a h g
  single j _ _ _ h rate sky := ok.symm ▸ single L v j h rate sky
  crossingOrder_read j _ _ _ h rate sky := pass_read L ok j h rate sky
  turn_read j _ h rate frame := turn_read L ok j h rate frame

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory SignedDisk ExoticSphere.Disk.Matching SpatialAlgebra MovieMap

variable {K : BallOperations} {T : TangleCategory.TangleOperations} {F : TangleOperad} {P : F.OperadLaws}
variable {V : TangleAction K T webSector} [FramingLaws] [BraidsAreBricks]

def crossingRealization (e : ExoticSphere.DiskSubstitution.PlanarSubstitution)
    (L : FramingComparison V) (v : PerfectedComparison V F P) :
    CrossingRealization F P where
  toCrossingLaws :=
    (purityLaws L (Q := e.planarEvaluation (layoutLaws L v)) (v := v) rfl).crossingLaws
  crossingTriple := crossingTriple_linearIndependent L v

def present (e : ExoticSphere.DiskSubstitution.PlanarSubstitution) (L : FramingComparison V)
    {S : PhasePair}
    (g : DiskComparison V S.places) (R : S.Reflection)
      (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) :
    CrossingRealization (R.hullComparison H).action (R.hullData H) :=
  crossingRealization e L (g.perfectedComparison R H)

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid
