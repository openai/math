import OAI.CategoryTheory.DG.CenteredDiagram
import OAI.Geometry.Skein.QuantumGrading
import OAI.Geometry.Skein.ReflectedComposition.Transport

/-!
Doubling and transport of a path of boundary labels commute up to a natural comparison. Both
projections of the comparison recover the corresponding path maps.
-/

namespace OAI.Geometry.Skein.CupTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.RepLift
  OAI.CategoryTheory.DG.CenteredDiagram
open EnhancedSewing PhasedTangle CupDescent ReflectedComposition Cylinder MirrorComparison

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

open MirrorComparison.ReversalTest
open OAI.CategoryTheory.DG.PathColor hiding Diagram

abbrev pathIndex (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) (i : I) :=
  OrderedContext (PathColor (SurfacePoints h (Y i)))

variable {i j : I}

section
variable {x y : pathIndex h Y i}

lemma pathEmbedding_wire (f : x ⟶ y) (k) :
    slotMap ((includeSingleton Y i).map f) k = slotMap f k := by
  obtain a := (LabeledBoundary.embed_restrictBand h Y i).slotMaps f k
  obtain b :=
    (Grothendieck.strictOnSlots_fiberInclusion (preservesOrderedContexts
          (LabeledBoundary.ConstantBoundary h Y)).restriction (.op Topology.Prism.unit)).slotMaps
    ((LabeledBoundary.embed h Y i).map f) k
  obtain c :=
    ((LabeledBoundary.realizeHeightsTrivialHeight h Y).orderedStrictOnSlots _).slotMaps
      ((pathEmbedding h Y i).map f) k
  refine c.trans ((congrArg (fun s => Option.map id s)
        (b.trans (congrArg (fun s => Option.map id s) a))).trans ?_)
  cases slotMap f k <;> rfl

lemma pathEmbedding_live (f : x ⟶ y) :
    live ((includeSingleton Y i).map f) = live f :=
  Set.ext (fun k => exists_congr fun _ => by rw [pathEmbedding_wire])

lemma pathEmbedding_stroke (f : x ⟶ y) : VerticalPlain ((includeSingleton Y i).map f) := by
  refine ⟨⟨fun _ => rfl, ?_⟩, ⟨rfl, rfl⟩⟩
  rintro j k _ ⟨d, t, rfl⟩
  change (⟨k, d⟩ : InputRect Topology.Prism.unit (fun _ : Slot x => Y i) (Y i)) ∈
    List.map (LabeledBoundary.InputRect.realizeHeights (LabeledBoundary.trivialHeight _))
      (List.map (LabeledBoundary.InputRect.arg (fun _ => Y i)) (InputOrder.order (f.hom.term j))) at t
  obtain ⟨_, ht, e⟩ := List.mem_map.mp t
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
  cases e
  rfl

abbrev pathTransport (f : (labelQuiver h Y).Edge i j) :
    includeSingleton Y i ⟶ change ((labelQuiver h Y).mapColors f) ⋙ includeSingleton Y j :=
  Functor.whiskerRight ((pathEmbeddingFamily h Y).transport f) (realizeUnspaced h Y)

lemma pathTransport_active (f : (labelQuiver h Y).Edge i j) (x) :
    Active ((pathTransport f).app x) :=
  (realizeUnspacedS h Y).active ((pathEmbeddingFamily h Y).active f x)

lemma pathTransport_fixed (f : (labelQuiver h Y).Edge i j) (x : pathIndex h Y i)
    (a : (reflectBoundaries h Y .unspaced).obj ((includeSingleton Y i).obj x) =
        (includeSingleton Y i).obj x)
    (b : (reflectBoundaries h Y .unspaced).obj
        (((change ((labelQuiver h Y).mapColors f)) ⋙ includeSingleton Y j).obj x) =
      ((change ((labelQuiver h Y).mapColors f)) ⋙ includeSingleton Y j).obj x) :
    eqToHom a ≫ (pathTransport f).app x =
      (reflectBoundaries h Y .unspaced).map ((pathTransport f).app x) ≫ eqToHom b := by

  refine (fixed_iff (x := ⟨_, a⟩) (y := ⟨_, b⟩) ((pathTransport f).app x)).mpr ?_
  constructor
  · let p : RectPrism Topology.Prism.unit (Y i) (Y j) := ⟨.stationary _ f, 1⟩
    let t : RectLabel Y := ⟨_, i, j, p⟩
    have r : t.rev = t :=
      congrArg (RectLabel.mk _ i j) (RectPrism.ext rfl flipHeight_one)
    have e (k l : Slot x) (τ) : Passes ((pathTransport f).app x) k l τ ↔ k = l ∧ τ = t := by
      change (∃ d, (⟨k, d⟩ : InputRect Topology.Prism.unit (fun _ : Slot x => Y i) (Y j)) ∈
        [⟨l, p⟩] ∧ τ = ⟨_, i, j, d⟩) ↔ _
      simp only [List.mem_singleton]
      constructor
      · rintro ⟨_, eq, rfl⟩
        cases eq; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨_, rfl, rfl⟩
    intro k l τ
    rw [e, e]
    exact and_congr Fin.rev_inj
      ⟨fun e => by rw [← RectLabel.rev_rev τ, e, r], fun e => by rw [e, r]⟩
  · exact fun _ => congrArg (PhaseDataRectLabel.mk _ j) (map_zero reverseLog)

end

/-! Wires of scales under reflection. -/

section
open OAI.CategoryTheory.DG.RepLift.CenteredString
  OAI.CategoryTheory.DG.RepLift.CenteredString.Palindrome
variable {V : Type} {x y : CenteredString false V}

private lemma neg_rev (i : x.Pos) : (neg i).rev = Palindrome.pos i :=
  Fin.ext (by
    have := gapCount_bound i
    simp only [Fin.rev, width]
    omega)

private lemma pos_rev (i : x.Pos) : (Palindrome.pos i).rev = neg i := by
  rw [← neg_rev, Fin.rev_rev]

lemma label_eq_reverse (x : CenteredString false V) (k) :
    ((DoubledAlgebra.palindrome V).obj x).color (Fin.rev k) =
      ((DoubledAlgebra.palindrome V).obj x).color k := by
  change (x.palindrome (algebra_size_ne_zero x)).color _ =
    (x.palindrome (algebra_size_ne_zero x)).color k
  induction k using halves (algebra_size_ne_zero x) with
  | neg => rw [neg_rev,color_pos,color_neg]
  | pos => rw [pos_rev,color_neg,color_pos]

lemma reflected_rev (f : x ⟶ y) (k) :
    (DoubledAlgebra.palindrome V).map f (Fin.rev k) =
      ((DoubledAlgebra.palindrome V).map f k).rev := by
  change Palindrome.map (algebra_size_ne_zero x) (algebra_size_ne_zero y) f _ =
    (Palindrome.map (algebra_size_ne_zero x) (algebra_size_ne_zero y) f k).rev
  induction k using halves (algebra_size_ne_zero y) with
  | neg => rw [neg_rev,map_pos,Palindrome.map_neg,neg_rev]
  | pos => rw [pos_rev,Palindrome.map_neg,map_pos,pos_rev]

private lemma rev_left {n} (k : Fin n) :
    k.rev.castSucc = k.succ.rev :=
  Fin.ext (by simp [Fin.rev])

private lemma rev_right {n} (k : Fin n) :
    k.rev.succ = k.castSucc.rev :=
  Fin.ext (by simp only [Fin.rev, Fin.val_succ, Fin.val_castSucc]; omega)

lemma reflected_fixed (x : CenteredString false V) :
    (reverse V).obj ((DoubledAlgebra.indexing V).row.obj x) =
      ((DoubledAlgebra.indexing V).row.obj x) := by
  let c := ((DoubledAlgebra.palindrome V).obj x).color
  have e : (fun k : Fin (width x) => PathColor.of (c k.rev.succ) (c k.rev.castSucc)) =
      (fun k => PathColor.of (c k.castSucc) (c k.succ)) := by
    unfold c; funext k; rw [rev_left, rev_right, label_eq_reverse, label_eq_reverse]
  exact congrArg (fun f => (⟨⟨_, f⟩, trivial⟩ : OrderedContext (PathColor V))) e

lemma height_wire {s t : VertexString V} (f : s ⟶ t) (k : s.Gap) (j : t.Gap) :
    slotMap ((edgeContext V).map f) k = some j ↔
      (f j.castSucc).val ≤ k.val ∧ k.val < (f j.succ).val := by
  change slotMap ((edgeContext V).map f).hom k = _ ↔ _
  rw [TermContext.slotMap_some_iff, ← InputOrder.mem_order, order_edgeContext,
      VertexString.mem_steps]

private lemma rev_option {n} {a b : Option (Fin n)}
    (h : ∀ j, a = some (Fin.rev j) ↔ b = some j) :
    a = b.map Fin.rev := by
  cases b with
  | none =>
    cases a with
    | none => rfl
    | some j =>
      have := (h j.rev).mp (by rw [Fin.rev_rev])
      cases this
  | some j => exact (h j).mpr rfl

lemma gapMap_rev (f : x ⟶ y) (k : Fin (width x)) :
    slotMap ((DoubledAlgebra.indexing V).row.map f) k.rev =
      (slotMap ((DoubledAlgebra.indexing V).row.map f) k).map Fin.rev := by
  apply rev_option
  intro j
  change slotMap ((edgeContext V).map ((DoubledAlgebra.palindrome V).map f)) _ = _ ↔
    slotMap ((edgeContext V).map ((DoubledAlgebra.palindrome V).map f)) _ = _
  rw [height_wire, height_wire, rev_left, rev_right, reflected_rev, reflected_rev]
  let s := (DoubledAlgebra.palindrome V).map f j.succ
  let t := (DoubledAlgebra.palindrome V).map f j.castSucc
  change s.rev.val ≤ k.rev.val ∧ k.rev.val < t.rev.val ↔ t.val ≤ k.val ∧ k.val < s.val
  generalize s = s', t = t'
  change Fin (width x + 1) at s' t'
  change s'.rev.val ≤ k.rev.val ∧ k.rev.val < t'.rev.val ↔ t'.val ≤ k.val ∧ k.val < s'.val
  simp only [Fin.rev]
  omega

lemma slotPair_wire {s t : VertexString V} (p : VertexString.GapEmbedding s t)
    (h : ∀ j, p.gap j.rev = (p.gap j).rev) (k : s.Gap) :
    slotMap p.project k.rev = (slotMap p.project k).map Fin.rev := by
  apply rev_option
  intro j
  change slotMap p.project.hom _ = _ ↔ slotMap p.project.hom _ = _
  simp only [TermContext.slotMap_some_iff, ← InputOrder.mem_order,
      VertexString.GapEmbedding.project_order,
    List.mem_singleton, h]
  exact ⟨fun e => by rw [← k.rev_rev, e, Fin.rev_rev], congrArg Fin.rev⟩

variable {l r : CenteredString false V}

lemma core_rev (p : Split x l r) (j : Fin (width l)) :
    p.inner.gap j.rev = (p.inner.gap j).rev :=
  Fin.ext (by
    have := p.lengths
    change j.rev.val + gapCount r = width x - ((j.val + gapCount r) + 1)
    simp only [Fin.rev]
    omega)

lemma gap_rev (p : Split x l r) (j : Fin (width r)) :
    p.outer.gap j.rev = (p.outer.gap j).rev :=
  Fin.ext (by
    have := p.lengths
    change Split.fill l r j.rev.val = width x - (Split.fill l r j.val + 1)
    simp only [Fin.rev, Split.fill]
    split <;> split <;> omega)

end

abbrev Labels (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) (i : I) :=
  SurfacePoints h (Y i)

abbrev PathDiagram (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) (i : I) :=
  CenteredString false (Labels h Y i)

abbrev envelopingDiagram (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) (i : I) :
    Indexing (Labels h Y i) (UnspacedBoundaries h Y) :=
  (DoubledAlgebra.indexing _).into (includeSingleton_preservesCuts Y i)

lemma envelopingDiagram_fixed (x : PathDiagram h Y i) :
    (reflectBoundaries h Y .unspaced).obj ((envelopingDiagram h Y i).row.obj x) =
      (envelopingDiagram h Y i).row.obj x :=
  congrArg (includeSingleton Y i).obj (reflected_fixed x)

private lemma envelopingDiagram_still {x y : PathDiagram h Y i}
    {g : (DoubledAlgebra.indexing _).row.obj x ⟶ (DoubledAlgebra.indexing _).row.obj y}
    (hw : ∀ k, slotMap g (Fin.rev k) = (slotMap g k).map Fin.rev) :
    eqToHom (envelopingDiagram_fixed x) ≫ (includeSingleton Y i).map g =
      (reflectBoundaries h Y .unspaced).map ((includeSingleton Y i).map g) ≫
        eqToHom (envelopingDiagram_fixed y) := by
  refine TrivialGeometry.fixed (x := ⟨_, envelopingDiagram_fixed x⟩)
    (y := ⟨_, envelopingDiagram_fixed y⟩)
    (pathEmbedding_stroke g).toTrivialGeometry fun k => ?_
  rw [pathEmbedding_wire, pathEmbedding_wire]
  exact hw k

def fixedDiagram (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) (i : I) :
    Indexing (Labels h Y i) (FixedDiagrams h Y) :=
  (envelopingDiagram h Y i).restrictFixed _ envelopingDiagram_fixed
    (fun f => envelopingDiagram_still (gapMap_rev f))
    (fun p => envelopingDiagram_still (slotPair_wire p.inner (core_rev p)))
    (fun p => envelopingDiagram_still (slotPair_wire p.outer (gap_rev p)))

abbrev mapLabels (f : (labelQuiver h Y).Edge i j) := (labelQuiver h Y).mapColors f

abbrev relabel (f : (labelQuiver h Y).Edge i j) := CenteredString.relabel false (mapLabels f)

abbrev fixedTransport (f : (labelQuiver h Y).Edge i j) (x : PathDiagram h Y i) :
    (fixedDiagram h Y i).row.obj x ⟶ (fixedDiagram h Y j).row.obj ((relabel f).obj x) :=
  ⟨_, pathTransport_fixed f _ (envelopingDiagram_fixed x) (envelopingDiagram_fixed
        ((relabel f).obj x))⟩

section
variable (f : (labelQuiver h Y).Edge i j) {x y l r : PathDiagram h Y i}

lemma fixedTransport_active (x) : Active (fixedTransport f x) :=
  (FixedSubcategory.active _).mpr (pathTransport_active _ _)

lemma pathTransport_natural {a b : pathIndex h Y i} (g : a ⟶ b)
    {t : (change (mapLabels f)).obj a ⟶ (change (mapLabels f)).obj b}
    (e : (change (mapLabels f)).map g = t) :
    (includeSingleton Y i).map g ≫ (pathTransport f).app b = (pathTransport f).app a ≫
      (includeSingleton Y j).map t := by
  subst t; exact (pathTransport f).naturality g

lemma fixedTransport_natural (g : x ⟶ y) :
    (fixedDiagram h Y i).row.map g ≫ fixedTransport f y =
      fixedTransport f x ≫ (fixedDiagram h Y j).row.map ((relabel f).map g) :=
  FixedSubcategory.Hom.ext (pathTransport_natural f _ (change_edgeContext _
        ((DoubledAlgebra.palindrome _).map g)))

lemma fixedTransport_fst (p : CenteredString.Split x l r) :
    (fixedDiagram h Y i).fst p ≫ fixedTransport f l =
      fixedTransport f x ≫ (fixedDiagram h Y j).fst (p.relabel (mapLabels f)) :=
  FixedSubcategory.Hom.ext (pathTransport_natural f _ (p.inner.project_change _))

lemma fixedTransport_snd (p : CenteredString.Split x l r) :
    (fixedDiagram h Y i).snd p ≫ fixedTransport f r =
      fixedTransport f x ≫ (fixedDiagram h Y j).snd (p.relabel (mapLabels f)) :=
  FixedSubcategory.Hom.ext (pathTransport_natural f _ (p.outer.project_change _))

end

section
open OAI.CategoryTheory.DG.RepLift.CenteredString
  OAI.CategoryTheory.DG.RepLift.CenteredString.Palindrome

private lemma contract_injective {D : Type} {x : CenteredString false D} (u : CanPull x) :
    Function.Injective ((DoubledAlgebra.palindrome D).map (pullStep u)) := by
  have ni : Function.Injective (pullStep u).idx :=
    fun _ _ e => Fin.ext (Nat.succ.inj (congrArg Fin.val e))
  have sep (i j) : neg ((pullStep u).idx i) ≠ Palindrome.pos ((pullStep u).idx j) := by
    intro h; have := bounds x
    have : gapCount x - ((pullStep u).idx i).val = offset x + (j.val+1) := congrArg Fin.val h
    omega
  change Function.Injective (map (algebra_size_ne_zero x) (algebra_size_ne_zero (tail u))
      (pullStep u))
  intro i j
  induction i using halves (algebra_size_ne_zero (tail u)) <;>
    induction j using halves (algebra_size_ne_zero (tail u))
  · rw [Palindrome.map_neg, Palindrome.map_neg]
    exact fun e => congrArg _ (ni (neg_anti.injective e))
  · rw [Palindrome.map_neg, map_pos]; exact fun e => (sep _ _ e).elim
  · rw [map_pos, Palindrome.map_neg]; exact fun e => (sep _ _ e.symm).elim
  · rw [map_pos, map_pos]; exact fun e => congrArg _ (ni (pos_mono.injective e))

private lemma onto {D : Type} {s t : VertexString D} (f : s ⟶ t)
    (h : Function.Injective f) (j : t.Gap) :
    ∃ k, slotMap ((edgeContext D).map f) k = some j := by
  have e : (f j.castSucc).val < (f j.succ).val :=
    f.mono.strictMono_of_injective h j.castSucc_lt_succ
  exact ⟨⟨(f j.castSucc).val, by change _ < s.n; omega⟩, (height_wire ..).mpr ⟨le_refl _, e⟩⟩

private lemma singlePath {D : Type} {s t : VertexString D} (f : s ⟶ t)
    (g : t ⟶ s) (e : f ≫ g = 𝟙 _) :
    Function.Injective (slotMap ((edgeContext D).map f)) := by
  intro i j h
  apply Option.some.inj
  rw [← slotMap_id i, ← slotMap_id j, ← (edgeContext D).map_id, ← e,
    (edgeContext D).map_comp, slotMap_comp, slotMap_comp, h]

variable {x : PathDiagram h Y i}

lemma fixedDiagram_contract (s : ArityRecursion h Y) (u : CanPull x) :
    s.recursion.PullClosure (arrow ((fixedDiagram h Y i).active (pullStep u))) := by
  refine s.contractRule _ (pathEmbedding_stroke _) ?_ ?_
  · change width x = width (tail u) + 1
    have := algebra_size_ne_zero (tail u)
    change x.size - 1 ≠ 0 at this
    simp only [width, offset, gapCount, u.1, Bool.toNat_true, Bool.toNat_false]
    omega
  · intro j
    obtain ⟨k, h⟩ := onto _ (contract_injective u) j
    exact ⟨k, (pathEmbedding_wire _ _).trans h⟩

lemma fixedDiagram_expand (s : ArityRecursion h Y) (u : CanPush x) :
    s.recursion.PushClosure (arrow ((fixedDiagram h Y i).active (pushStep u))) := by
  refine s.insertRule _ (pathEmbedding_stroke _) ?_ ?_
  · change width x = width (src u) + 1
    simp only [width, offset, gapCount, u.1, Bool.toNat_true, Bool.toNat_false]
    omega
  · obtain ⟨g, eq⟩ := retract_e u
    intro a b w
    let f := (DoubledAlgebra.indexing _).row.map (pushStep u)
    exact singlePath _ g eq (((pathEmbedding_wire f a).symm.trans w).trans (pathEmbedding_wire f b))

end

abbrev positiveDiagram (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) (i : I) :=
  (plus _).into (includeSingleton_preservesCuts (h := h) Y i)

/-- The horizontal comparison. -/
abbrev positiveTransport (f : (labelQuiver h Y).Edge i j) (x : VertexString (Labels h Y i)) :
    (positiveDiagram h Y i).obj x ⟶ (positiveDiagram h Y j).obj (x.relabel (mapLabels f)) :=
  (pathTransport f).app ((plus _).obj x)

lemma positiveTransport_active (f : (labelQuiver h Y).Edge i j) (x : VertexString (Labels h Y i)) :
    Active (positiveTransport f x) :=
  pathTransport_active _ _

variable (x : VertexString (Labels h Y i))

abbrev fixedPair : FixedDiagrams h Y :=
  (fixedDiagram h Y i).algebraDiagram.obj x

abbrev positiveObj : UnspacedBoundaries h Y :=
  (positiveDiagram h Y i).obj x

private abbrev unpairEmbedding := (unpair _).into (includeSingleton_preservesCuts (h := h) Y i)

abbrev positiveProj : (fixedPair x).val ⟶ positiveObj x :=
  (includeSingleton Y i).map (toPlus x)

abbrev negativeProj : (fixedPair x).val ⟶ (reflectBoundaries h Y .unspaced).obj (positiveObj x) :=
  (includeSingleton Y i).map (toMinus x)

lemma operations : Cuts (positiveProj x) (negativeProj x) :=
  unpairEmbedding.cuts _

lemma sequence : OrderedCut (negativeProj x) (positiveProj x) := by
  refine ⟨(operations x).flip, ?_⟩
  have p : live (positiveProj x) = Set.range x.posGap :=
    (pathEmbedding_live _).trans (TermContext.select_live _ VertexString.posGap_strict.injective OAI.CategoryTheory.DG.PathColor.posGap_color)
  have q : live (negativeProj x) = Set.range x.negGap :=
    (pathEmbedding_live _).trans (TermContext.select_live _ VertexString.negGap_strict.injective negGap_color)
  rw [p, q]
  rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  exact Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)

lemma same : fixedPair x = (doubleToFixed h Y).obj (positiveObj x) := by
  obtain ⟨e, _⟩ := (parts (positiveObj x)).unique (sequence x)
  exact FixedSubcategory.ext e

abbrev doubleComparison : fixedPair x ⟶ (doubleToFixed h Y).obj (positiveObj x) := eqToHom (same x)

lemma doubleComparison_active : Active (doubleComparison x) := by
  suffices ∀ a b : FixedDiagrams h Y, ∀ e : a = b, Active (eqToHom e) from this _ _ (same x)
  rintro a _ rfl; exact Active.id _

private lemma valEq {a b : FixedDiagrams h Y} (e : a = b) :
    (eqToHom e).val = eqToHom (congrArg FixedSubcategory.val e) := by subst e; rfl

lemma doubleComparison_positiveProjection :
    (doubleComparison x).val ≫ positiveProjection.app (positiveObj x) = positiveProj x := by
  obtain ⟨_, _, e⟩ := (parts (positiveObj x)).unique (sequence x)
  unfold doubleComparison; rw [valEq]; exact e.symm

lemma doubleComparison_negativeProjection :
    (doubleComparison x).val ≫ negativeProjection.app (positiveObj x) = negativeProj x := by
  obtain ⟨_, e, _⟩ := (parts (positiveObj x)).unique (sequence x)
  unfold doubleComparison; rw [valEq]; exact e.symm

variable {x} {y l r : VertexString (Labels h Y i)}

private lemma mono_face {s : FixedDiagrams h Y} {t : UnspacedBoundaries h Y}
    {f g : s ⟶ (doubleToFixed h Y).obj t}
    (e : f.val ≫ positiveProjection.app t = g.val ≫ positiveProjection.app t) : f = g := by
  apply FixedSubcategory.Hom.ext
  apply cut_ext (sides t) e
  change f.val ≫ projectOriginal t = g.val ≫ projectOriginal t at e
  have z := congrArg (reflectBoundaries h Y .unspaced).map e
  rw [(reflectBoundaries _ _ _).map_comp, (reflectBoundaries _ _ _).map_comp,
      reverse_projectOriginal, ← assoc,
    ← assoc, ← f.fixed, ← g.fixed, assoc, assoc] at z
  exact (cancel_epi _).mp z

private lemma doubleComparison_natural {z : VertexString (Labels h Y j)}
    {p : positiveObj x ⟶ positiveObj z} {q : fixedPair x ⟶ fixedPair z}
    (a : q.val ≫ positiveProj z = positiveProj x ≫ p) :
    q ≫ doubleComparison z = doubleComparison x ≫ (doubleToFixed h Y).map p := by
  apply mono_face
  change (q.val ≫ (doubleComparison z).val) ≫ _ =
    ((doubleComparison x).val ≫ (doubleFunctor h Y .unspaced).map p) ≫ _
  rw [assoc, doubleComparison_positiveProjection, a, assoc, positiveProjection.naturality, ← assoc,
      doubleComparison_positiveProjection]
  rfl

lemma doubleComparison_map (f : VertexString.ActiveMap false x y) :
    (fixedDiagram h Y i).algebraDiagram.map f ≫ doubleComparison y =
      doubleComparison x ≫ (doubleToFixed h Y).map ((positiveDiagram h Y i).map f) :=
  doubleComparison_natural (unpairEmbedding.nat f).1

lemma doubleComparison_fst (p : VertexString.CutAt x l r) :
    (fixedDiagram h Y i).algebraDiagram.fst p ≫ doubleComparison l =
      doubleComparison x ≫ (doubleToFixed h Y).map ((positiveDiagram h Y i).fst p) :=
  doubleComparison_natural (unpairEmbedding.grid p).1.symm

lemma doubleComparison_snd (p : VertexString.CutAt x l r) :
    (fixedDiagram h Y i).algebraDiagram.snd p ≫ doubleComparison r =
      doubleComparison x ≫ (doubleToFixed h Y).map ((positiveDiagram h Y i).snd p) :=
  doubleComparison_natural (unpairEmbedding.grid p).2.1.symm

variable (x) (f : (labelQuiver h Y).Edge i j)

lemma doubleComparison_fixedTransport :
    fixedTransport f (CenteredString.plain false x) ≫ doubleComparison (x.relabel (mapLabels f)) =
      doubleComparison x ≫ (doubleToFixed h Y).map (positiveTransport f x) :=
  doubleComparison_natural (x := x) (z := x.relabel (mapLabels f)) (p := positiveTransport f x)
    (q := fixedTransport f _) (pathTransport_natural f _ (change_toPlus _ x)).symm

end

end OAI.Geometry.Skein.CupTransport
