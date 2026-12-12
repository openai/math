import OAI.Geometry.Skein.CouponArray.SubstitutionMaps

/-!
Forgetting the order of the marked inputs gives a comparison functor for the right Kan extension.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor OAI.CategoryTheory.DG
open CouponArray SpatialAlgebra LabeledGrids

variable {v : ArrayAction} {H : Decoration} {L : InputColors H} {I : FiniteIndex} {σ : I ≃ L.Pos}
  {P : Topology.Prism} {A : ArrayFamily}

abbrev InputColors.underlyingColors (L : InputColors H) :=
  fun k => (Decoration.forgetDecoration H).color (L.color k)

abbrev substitutionGrids (v : ArrayAction) (L : InputColors H) :=
  TermArray.chargedArrays v L.underlyingColors

abbrev OrderedSubstitutions (v : ArrayAction) (σ : I ≃ L.Pos) :=
  LabeledElements σ.toEmbedding H (substitutionGrids v L)

namespace SubstitutionFamily

variable {x : LayoutFamily P A}

def outputOfInput (t : SubstitutionFamily L x) (k) := (t.uses_all k).choose

lemma has (t : SubstitutionFamily L x) (k) : k ∈ (t.substitution (t.outputOfInput k)).used :=
  (t.uses_all k).choose_spec

def decoration (t : SubstitutionFamily L x) (k) := Decoration.decorationAt _ (t.has k)

lemma decoration_eq (t : SubstitutionFamily L x) {k i} (p : k ∈ (t.substitution i).used) :
    Decoration.decorationAt _ p = t.decoration k := by
  obtain rfl := t.apart p (t.has k)
  rfl

def draw (t : SubstitutionFamily L x) (v : ArrayAction) : (substitutionGrids v L).Arrays P A :=
  fun j => ⟨x j, fun i => (Decoration.forgetDecoration H).operation (t.substitution ⟨j, i⟩), by
    intro i i' k h h'
    have e : (⟨j, i⟩ : A.Cells) = ⟨j, i'⟩ := t.apart h h'
    cases e; rfl⟩

lemma mem_labels_iff_used (t : SubstitutionFamily L x) (v : ArrayAction) (i k) :
    k ∈ LabeledGrids.cellLabels (substitutionGrids v L) (t.draw v) i ↔ k ∈
      (t.substitution i).used :=
  Charge.mem_ofSet ..

lemma mass (t : SubstitutionFamily L x) (v : ArrayAction) (σ : I ≃ L.Pos) :
    LabeledGrids.allLabels (substitutionGrids v L) (t.draw v) = inputLabels σ.toEmbedding := by
  have n : (LabeledGrids.allLabels (substitutionGrids v L) (t.draw v)).Nodup := by
    refine Charge.nodup (fun _ => Charge.ofSet_nodup _) ?_ _
    intro i j k
    erw [mem_labels_iff_used, mem_labels_iff_used]
    exact fun h => t.apart h
  exact (n.ext inputLabels_nodup).mpr fun k =>
    iff_of_true (Multiset.mem_sum.mpr ⟨_, Finset.mem_univ _, (mem_labels_iff_used ..).mpr (t.has k)⟩)
      (mem_inputLabels.mpr (σ.surjective _))

def record (t : SubstitutionFamily L x) (v : ArrayAction) (σ : I ≃ L.Pos) :
    OrderedSubstitutions v σ :=
  ⟨P, ⟨A, t.outputOfInput ∘ σ⟩,
    ⟨t.draw v, t.decoration ∘ σ, t.mass v σ, fun i => (mem_labels_iff_used ..).mpr (t.has (σ i))⟩⟩

end SubstitutionFamily

namespace OrderedSubstitutions

def layout (z : (substitutionGrids v L).Arrays P A) : LayoutFamily P A :=
  fun i => (z i).layout

section
variable (x : OrderedSubstitutions v σ)

abbrev face := layout x.state.grids

def substitution (i) : Operation (L.colorsAt x.prism) (x.face.color H i) :=
  Decoration.decorate ((Decoration.trivialDecoration H).operation
      ((x.state.grids i.1).operation i.2))
    (fun k => x.state.colors (σ.symm k))

lemma mem_labels_iff_used (i k) :
    k ∈ LabeledGrids.cellLabels (substitutionGrids v L) x.state.grids i ↔ k ∈
      (x.substitution i).used :=
  Charge.mem_ofSet ..

lemma uses (i) : σ i ∈ (x.substitution (x.color.positions i)).used :=
  (mem_labels_iff_used ..).mp (x.state.labels.has i)

def substitutionFamily : SubstitutionFamily L x.face where
  substitution := x.substitution
  apart := by
    intro a b k
    obtain ⟨i, rfl⟩ := σ.surjective k
    rw [← mem_labels_iff_used, ← mem_labels_iff_used]
    exact fun h g => (x.state.labels.only h).trans (x.state.labels.only g).symm
  uses_all k := by
    obtain ⟨i, rfl⟩ := σ.surjective k
    exact ⟨_, x.uses i⟩

lemma decorationAt_eq {i j} (p : σ i ∈ (x.substitutionFamily.substitution j).used) :
    Decoration.decorationAt _ p = x.state.colors i :=
  congrArg x.state.colors (σ.symm_apply_apply i)

end

lemma substitutionFamily_record {x : LayoutFamily P A} (t : SubstitutionFamily L x)
    (v : ArrayAction) (σ : I ≃ L.Pos) :
    (t.record v σ).substitutionFamily = t := by
  refine SubstitutionFamily.ext (funext fun i => Decoration.ext rfl fun k _ p => ?_)
  change t.decoration (σ (σ.symm k)) = _
  rw [σ.apply_symm_apply]
  exact (t.decoration_eq (i := i) (k := k) p).symm

variable {x y : OrderedSubstitutions v σ}

section
variable (x y)
  {r : y.prism ⟶ x.prism} {w : ArrayMap H y.prism x.color.shapes y.color.shapes}
  (e : v.ActsOn w (x.face.pull r) y.face)

lemma forgetColors_substitution (j) :
    (Decoration.forgetDecoration H).operation (x.substitutionFamily.substitutedOperation e j) =
      (v.induce (e.atBar _) j.2).sub _
        (((x.state.grids (w.src j.1)).pull r).disjointUses) := by
  erw [SubstitutionFamily.substitutedOperation, DecorationMap.sub, v.forgetDecoration_cellOp,
      ArrayAction.undecoratedOp, OperationOps.sub_shift]
  rfl

lemma map_pull_grids_iff :
    (substitutionGrids v L).mapArrays w ((substitutionGrids v L).pullArrays r x.state.grids) =
      y.state.grids ↔
      ∀ j, (Decoration.forgetDecoration H).operation (x.substitutionFamily.substitutedOperation e j) =
        (Decoration.forgetDecoration H).operation (y.substitutionFamily.substitution j) := by
  rw [funext_iff]
  simp_rw [forgetColors_substitution x y]
  exact (forall_congr' (fun k => TermArray.act_eq (x := (x.state.grids (w.src k)).pull r)
    (y := y.state.grids k) (e.atBar k))).trans
    ⟨fun h j => h j.1 j.2, fun h k i => h ⟨k, i⟩⟩

lemma decorationAt_substitution (i) {j}
    (p : w.hit (x.color.positions i) j) (k : σ i ∈ (x.substitutionFamily.substitutedOperation e j).used) :
    Decoration.decorationAt _ k = w.decorationAt p * (x.state.colors i).shift r := by
  have a := (v.uses_cellOp e j _).mpr p
  refine (Decoration.decorationAt_sub _ _ _ a (x.uses i)).trans ?_
  erw [v.decorationAt_cellOp e p, Decoration.decorationAt_pull, decorationAt_eq x]

variable {e}

lemma exact_tone (a : x.substitutionFamily.Compatible y.substitutionFamily e) (i) :
    w.decorationAt (a.hit (x.uses i) (y.uses i)) * (x.state.colors i).shift r =
      y.state.colors i := by
  have p : σ i ∈ (x.substitutionFamily.substitutedOperation e (y.color.positions i)).used := by
    rw [a _]
    exact y.uses i
  rw [← decorationAt_substitution x y e _ _ p]
  revert p
  rw [a _]
  intro p
  exact y.decorationAt_eq _

def move (l : w.Linear) (a : x.substitutionFamily.Compatible y.substitutionFamily e) : x ⟶ y :=
  ⟨r, ⟨w, l, fun i => a.hit (x.uses i) (y.uses i)⟩,
    LabeledFamily.ext ((map_pull_grids_iff x y e).mpr (fun j => congrArg _ (a j)))
      (funext (exact_tone x y a))⟩

end

lemma actsOn_face (f : x ⟶ y) : v.ActsOn f.operation.operation (x.face.pull f.base) y.face :=
  congrArg layout (map_pull_grids f)

lemma law (f : x ⟶ y) : x.substitutionFamily.Compatible y.substitutionFamily (actsOn_face f) := by
  intro j
  refine Decoration.ext ((map_pull_grids_iff x y _).mp (map_pull_grids f) j) ?_
  intro k
  obtain ⟨i, rfl⟩ := σ.surjective k
  intro p q
  obtain rfl := y.substitutionFamily.apart q (y.uses i)
  exact ((decorationAt_substitution x y _ _ (f.operation.preserves_position i) p).trans
      (map_decoration f i)).trans (y.decorationAt_eq q).symm

def forgetOrder (v : ArrayAction) (σ : I ≃ L.Pos) :
    OrderedSubstitutions v σ ⥤ SubstitutionCategory v L where
  obj x := x.substitutionFamily.toObject v
  map {x y} f := SubstitutionCategory.arrow (x.substitutionFamily.precise v) (y.substitutionFamily.precise v).1 f.operation.linear (law f)
  map_id _ := SubstitutionCategory.arrow_ext rfl rfl
  map_comp _ _ := SubstitutionCategory.arrow_ext rfl rfl

lemma precise (x : OrderedSubstitutions v σ) :
    ((forgetOrder v σ).obj x).Precise x.substitutionFamily :=
  x.substitutionFamily.precise v

variable (σ) {F : SubstitutionCategory v L ⥤ SmallSSet}

lemma invertsSelections (h : SubstitutionCategory.InvertsEquivalences F) :
    InvertsSelections (forgetOrder v σ ⋙ F) :=
  fun x y f s => h _ (SubstitutionCategory.right_isEquivalence (precise x).1 (precise y)
      ((forgetOrder v σ).map f) s)

section

variable {b : SubstitutionCategory v L} {t : SubstitutionFamily L b.face} (r : b.Realizes t)

include r in
lemma realizes : b.Realizes (t.record v σ).substitutionFamily := by
  rw [substitutionFamily_record]
  exact r

def read : (forgetOrder v σ).obj (t.record v σ) ⟶ b :=
  SubstitutionCategory.arrow (precise _) (realizes σ r) .id (SubstitutionFamily.Compatible.id v
      (t.record v σ).substitutionFamily)

lemma factor (z : OrderedSubstitutions v σ) (f : (forgetOrder v σ).obj z ⟶ b) :
    ∃! g, (forgetOrder v σ).map g ≫ read σ r = f := by
  have a := SubstitutionCategory.law z.precise.1 (realizes σ r) f
  refine ⟨move z _ (SubstitutionCategory.arrayMap f).linear a, SubstitutionCategory.arrow_ext rfl
      ((SubstitutionCategory.arrayMap f).arrayMap.seq_id), ?_⟩
  intro g e
  exact LabeledGrids.arrow_ext (congrArg (fun h => (SubstitutionCategory.arrayMap h).base) e)
    (g.operation.operation.seq_id.symm.trans (congrArg (fun h => (SubstitutionCategory.arrayMap h).arrayMap) e))

end

lemma rightKan_forgetOrder (h : SubstitutionCategory.InvertsEquivalences F) :
    PreservesHolim (forgetOrder v σ) F := by
  refine (PreservesHolim.before_iff (SubstitutionCategory.isRightKan_split h)
    ((SubstitutionCategory.split v L).lift (forgetOrder v σ) (fun z => z.precise.1.ok))).mpr ?_
  apply PreservesHolim.by_counit
  intro b
  obtain ⟨t, r⟩ := SubstitutionCategory.exists_realizes _ b.property
  refine ⟨t.record v σ, ⟨read σ r⟩, ?_⟩
  intro z f
  obtain ⟨g, w, u⟩ := factor σ r z f.hom
  exact ⟨g, (SubstitutionCategory.split v L).hom_ext w, fun _ k => u _
      (congrArg (fun a => a.hom) k)⟩

lemma computesLimit {b : SubstitutionCategory v L} {t : SubstitutionFamily L b.face}
    (r : b.Precise t) (h : SubstitutionCategory.InvertsEquivalences F)
    (s : ComputesLimit (forgetOrder v σ ⋙ F) (t.record v σ)) :
    ComputesLimit F b :=
  (ComputesLimit.slide (read σ r.1) (h _ (SubstitutionCategory.right_isEquivalence
          (precise _).1 r _ .id))).mp
    (s.push (rightKan_forgetOrder σ h))

end OrderedSubstitutions

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon
