import OAI.CategoryTheory.HorizontalBar.ExternalProduct
import OAI.Geometry.ExoticSphere.BigradedTrace.JointIncidence
import OAI.Geometry.ExoticSphere.HorizontalDescent.TileBimodules

/-!
A partition of the slots incident to a vertex defines its bimodule and its boundary action.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace HorizontalDescent.TileDiagram
open Incidence _root_.CategoryTheory MonoidalCategory RowMap
open OAI.CategoryTheory.DG hiding HasSlots.Slot

abbrev Partition := TileSplit false

/-- Band partition. -/
structure BandPartition (S I J : Band) : Prop where
  slots : S.slots = I.slots ∪ J.slots
  disj : Disjoint I.slots J.slots
  left : I.isUpper = S.isUpper
  right : J.isUpper = S.isUpper

variable {S I J : Band}

namespace BandPartition

lemma subL (k : BandPartition S I J) : I.slots ⊆ S.slots :=
  k.slots.symm ▸ Set.subset_union_left

lemma subR (k : BandPartition S I J) : J.slots ⊆ S.slots :=
  k.slots.symm ▸ Set.subset_union_right

lemma flip (k : BandPartition S I J) : BandPartition S.flip I.flip J.flip where
  slots := k.slots
  disj := k.disj
  left := by rw [I.isUpper_flip,S.isUpper_flip,k.left]
  right := by rw [J.isUpper_flip,S.isUpper_flip,k.right]

lemma partition (k : BandPartition S I J) (n) :
    Partition (S.only n) (I.only n) (J.only n) where
  vertices := Set.union_empty _
  disj := Set.disjoint_empty _
  width s := by
    by_cases h : s ∈ S.slots
    · rw [S.only_onBand _ h]
      rw [k.slots] at h
      cases h with
      | inl l =>
        rw [I.only_onBand _ l, J.only_offBand _ (Set.disjoint_left.mp k.disj l), Nat.add_zero]
      | inr r =>
        rw [J.only_onBand _ r, I.only_offBand _ (Set.disjoint_left.mp k.disj.symm r), Nat.zero_add]
    · rw [S.only_offBand _ h, I.only_offBand _ (fun p => h (k.subL p)),
        J.only_offBand _ (fun p => h (k.subR p)), Nat.zero_add]

end BandPartition

section

variable {x y z : ℕ → Tile} {d e : Bool} {i j n : ℕ}

lemma complement_width_zero (X : BandLayout S x) (Y : BandLayout I y)
    {w : Tile} (p : TileSplit d (x i) (y i) w)
    (k : I.slots ⊆ S.slots) {s} (h : s ∈ I.slots) :
    w.width s = 0 := by
  have t := p.width s
  rw [X.onBand _ (k h), Y.onBand _ h] at t
  omega

lemma respectsRowSplit_bandPartition (X : BandLayout S x) (Y : BandLayout I y) (Z : BandLayout J z)
    (k : BandPartition S I J) (p : Partition (x i) (y i) (z i))
    {f : CategoryTheory.HorizontalBar.SimplexMap i j} {a : TileMap (x i) (x j)}
      {b : TileMap (y i) (y j)} {c : TileMap (z i) (z j)}
    (A : InducesRowMap S x f a) (B : InducesRowMap I y f b) (C : InducesRowMap J z f c) :
    RespectsSplit false a b c := by
  intro s
  by_cases h : s ∈ S.slots
  · rw [A.onBand h]
    rw [k.slots] at h
    cases h with
    | inl l =>
      have r := Set.disjoint_left.mp k.disj l
      rw [← k.left, ← B.onBand l, C.offBand r, Z.offBand j i r,
          complement_width_zero X Y p k.subL l]
      exact RespectsRowSplit.single _ (b.admissible s)
    | inr r =>
      have l := Set.disjoint_left.mp k.disj.symm r
      rw [← k.right, ← C.onBand r, B.offBand l, Y.offBand j i l,
          complement_width_zero X Z p.flip k.subR r]
      exact RespectsRowSplit.single' _ (c.admissible s)
  · have l : s ∉ I.slots := fun t => h (k.subL t)
    have r : s ∉ J.slots := fun t => h (k.subR t)
    rw [A.offBand h, B.offBand l, C.offBand r, Y.offBand j i l, Z.offBand j i r]
    exact RespectsRowSplit.rest _ (p.width s)

namespace Evaluation

variable (E : Evaluation)

lemma splitMap_bandPartition (X : BandLayout S x) (Y : BandLayout I y) (Z : BandLayout J z)
    (k : BandPartition S I J) (p : ∀ i, Partition (x i) (y i) (z i)) (t : i+j = n)
    (hx : ∀ i, E.Admissible (x i))
    (hy : ∀ i, E.Admissible (y i))
    (hz : ∀ i, E.Admissible (z i)) :
    E.splitMap (p n) (hx n) ≫
      (E.splitMap (Y.restrictBand t) (hy n) ⊗ₘ E.splitMap (Z.restrictBand t) (hz n)) ≫
        tensorμ _ _ _ _ =
    E.splitMap (X.restrictBand t) (hx n) ≫
      (E.splitMap (p i) (hx i) ⊗ₘ E.splitMap (k.partition j) (S.admissible E j)) := by
  refine E.splitMap_quad _ _ _ _ _ _ _
    (fun _ _ _ => k.left) .same ?_ ?_ .same (fun _ _ _ => k.right)
  · intro s a b
    rw [complement_width_zero X Z (p i).flip k.subR (width_only b)] at a
    omega
  · intro s a b
    rw [complement_width_zero X Y (p i) k.subL (width_only a)] at b
    omega

def splitAlgebra (k : BandPartition S I J) : E.algebra S ⟶ E.algebra I ⊗ E.algebra J where
  app n := E.splitMap (k.partition n) (S.admissible E n)
  act f :=
    E.splitMap_natural _ _ (S.admissible E _) _ _ _
      (respectsRowSplit_bandPartition S.bandLayout I.bandLayout J.bandLayout k (k.partition _) (S.inducesRowMap f) (I.inducesRowMap f) (J.inducesRowMap f))
  split i j t := by
    rw [CategoryTheory.HorizontalBar.BarAlgebra.split_tensor]
    exact E.splitMap_bandPartition S.bandLayout I.bandLayout J.bandLayout k k.partition t
      (S.admissible E) (I.admissible E) (J.admissible E)

lemma splitAlgebra_weakEq (k : BandPartition S I J) : WeakEq (E.splitAlgebra k) :=
  E.splitMap_weakEq _ _

lemma moduleAction_bandPartition (X : ActionLayout S x) (Y : ActionLayout I y)
    (Z : ActionLayout J z)
    (k : BandPartition S I J) (p : ∀ i, Partition (x i) (y i) (z i))
    (hx : ∀ i, E.Admissible (x i))
    (hy : ∀ i, E.Admissible (y i))
    (hz : ∀ i, E.Admissible (z i)) :
    (E.moduleAction X hx).RespectsAction ((E.moduleAction Y hy).extTensor (E.moduleAction Z hz))
      (E.splitAlgebra k)
      (fun i => E.splitMap (p i) (hx i)) where
  act f :=
    E.splitMap_natural _ _ (hx _) _ _ _
      (respectsRowSplit_bandPartition X.toBandLayout Y.toBandLayout Z.toBandLayout k (p _)
        (X.inducesRowMap f) (Y.inducesRowMap f) (Z.inducesRowMap f))
  split _ _ t := E.splitMap_bandPartition X.toBandLayout Y.toBandLayout Z.toBandLayout k p t hx hy hz

end Evaluation

end

namespace Evaluation

variable (E : Evaluation)

def panelSplit {T K L : Band} {x y z : ℕ → ℕ → Tile}
    (U : BimoduleLayout S T x) (V : BimoduleLayout I K y) (W : BimoduleLayout J L z)
    (a : BandPartition S I J) (b : BandPartition T K L) (p : ∀ l r, Partition (x l r) (y l r)
        (z l r))
    (hx : E.admits x) (hy : E.admits y) (hz : E.admits z) :
    (E.bimodule U hx).HomOver ((E.bimodule V hy).extTensor (E.bimodule W hz))
      (E.splitAlgebra a) (E.splitAlgebra b) where
  app _ _ := E.splitMap (p _ _) (hx _ _)
  left r := E.moduleAction_bandPartition (U.left r) (V.left r) (W.left r)
    a (p · r) (hx · r) (hy · r) (hz · r)
  right l := E.moduleAction_bandPartition (U.right l) (V.right l) (W.right l)
    b (p l) (hx l) (hy l) (hz l)

lemma empty_only (k : S.slots = ∅) (n : ℕ) : EmptyTile (S.only n) :=
  ⟨rfl, fun _ => S.only_offBand _ (k.symm ▸ id)⟩

def emptyBandAlgebra (k : S.slots = ∅) : 𝟙_ CategoryTheory.HorizontalBar.BarAlgebra ≅ E.algebra S :=
  CategoryTheory.HorizontalBar.BarAlgebra.pointIso (fun n => (E.unit (empty_only k n)
        (S.admissible E n)).symm)
    (fun _ => CategoryTheory.HorizontalBar.InitialUnit.uniq ..)
      (fun _ _ _ => CategoryTheory.HorizontalBar.InitialUnit.uniq ..)

end Evaluation

lemma EvaluationMap.splitAlgebra {E F : Evaluation} (f : EvaluationMap E F)
    (k : BandPartition S I J) :
    f.algebraMap S ≫ F.splitAlgebra k =
      E.splitAlgebra k ≫ (f.algebraMap I ⊗ₘ f.algebraMap J) :=
  CategoryTheory.HorizontalBar.BarAlgebra.Map.ext fun n => f.splitMap (k.partition n)
    (S.admissible E n)

end HorizontalDescent.TileDiagram

end

end OAI.Geometry.ExoticSphere

/-! ## Vertex sheets -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace HorizontalDescent.TileDiagram

open Incidence _root_.CategoryTheory MonoidalCategory
open SlotAction Manifold.TorusGluing BigradedTrace
open OAI.CategoryTheory.DG hiding HasSlots.Slot
open scoped Classical

structure VertexPartition (i : Incidence.Seam) (L R : Band) : Prop where
  union : L.slots ∪ R.slots = {s | Incident i s}
  disj : Disjoint L.slots R.slots
  left {s} : s ∈ L.slots → L.endpoint s = i
  right {s} : s ∈ R.slots → R.endpoint s = i

structure IncidentTile (i : Incidence.Seam) (x : Tile) : Prop where
  noVertices : x.vertices = ∅
  incident_width {s} : Incident i s → x.width s = 1
  other_width {s} : ¬ Incident i s → x.width s = 0

variable {x y : Tile} {L R : Band} {i : Incidence.Seam}

namespace VertexPartition

variable (d : VertexPartition i L R)

def tile (_d : VertexPartition i L R) (l r : ℕ) : Tile :=
  ⟨{i}, fun s => (L.only l).width s + (R.only r).width s⟩

lemma width (l r : ℕ) (s) :
    (d.tile l r).width s = (L.only l).width s + (R.only r).width s := rfl

lemma narrow (s) : (d.tile 0 0).width s = 0 := by
  rw [d.width, L.emptyTile.width_zero, R.emptyTile.width_zero]

lemma bimoduleLayout : BimoduleLayout L R d.tile where
  left r := {
    vertices := fun _ _ => rfl
    onBand := fun l _ h => by
      rw [d.width, L.only_onBand _ h, R.only_offBand _ (Set.disjoint_left.mp d.disj h),
        Nat.add_zero]
    offBand := fun _ _ _ h => by rw [d.width,d.width,L.only_offBand _ h,L.only_offBand _ h]
    near := fun _ _ h => d.left h }
  right l := {
    vertices := fun _ _ => rfl
    onBand := fun r _ h => by
      rw [d.width, R.only_onBand _ h, L.only_offBand _ (Set.disjoint_left.mp d.disj.symm h),
        Nat.zero_add]
    offBand := fun _ _ _ h => by rw [d.width,d.width,R.only_offBand _ h,R.only_offBand _ h]
    near := fun _ _ h => d.right h }

lemma admits (E : Evaluation) (h : i ∈ E.slotTurns.allows E.sign E.vertices) :
    E.admits d.tile :=
  fun _ _ => Set.singleton_subset_iff.mpr h

def boundaryTile : Tile := ⟨∅, (d.tile 1 1).width⟩

lemma pair : Partition d.boundaryTile (L.only 1) (R.only 1) :=
  ⟨Set.union_empty _, Set.disjoint_empty _, fun _ => rfl⟩

lemma incidentTile : IncidentTile i d.boundaryTile where
  noVertices := rfl
  incident_width {s} h := by
    change s ∈ {s | Incident i s} at h
    rw [← d.union] at h
    exact h.elim (fun k => (d.bimoduleLayout.left _).onBand _ k)
      (fun k => (d.bimoduleLayout.right _).onBand _ k)
  other_width {s} h := by
    change s ∉ {s | Incident i s} at h
    rw [← d.union] at h
    rw [← d.pair.width, L.only_offBand _ (fun k => h (.inl k)),
      R.only_offBand _ (fun k => h (.inr k))]

lemma boundaryPartition : Partition (d.tile 1 1) (d.tile 0 0) d.boundaryTile :=
  ⟨Set.union_empty _, Set.disjoint_empty _,
    fun s => by rw [d.narrow,Nat.zero_add]; rfl⟩

lemma admissible (E : Evaluation) : E.Admissible d.boundaryTile := Set.empty_subset _

lemma double_split (E : Evaluation) (h : E.admits d.tile) :
    E.splitMap ((d.bimoduleLayout.right 1).restrictBand (show 0+1 = 1 from rfl)) (h 1 1) ≫
      E.splitMap ((d.bimoduleLayout.left 0).restrictBand (show 0+1 = 1 from rfl)) (h 1 0) ▷ _ ≫
      (α_ _ _ _).hom =
      E.splitMap d.boundaryPartition (h 1 1) ≫ _ ◁ E.splitMap d.pair (d.admissible E) := by
  refine E.splitMap_triple _ _ _ _ _ ?_ ?_ (order_apart d.disj)
  all_goals
    intro s k
    rw [d.narrow] at k
    exact (lt_irrefl _ k).elim

end VertexPartition

namespace IncidentTile

variable (d : IncidentTile i x)

include d in
lemma pos {s} (h : Incident i s) : 0 < x.width s := by rw [d.incident_width h]; decide

def incidentRow (l : IncidentSlots i) : Cell x := .row l.1 0 (d.pos l.2)

lemma bijective : Function.Bijective d.incidentRow := by
  constructor
  · exact fun _ _ e => Subtype.ext (Cell.row.inj e).1
  · rintro (⟨j,h⟩|⟨s,n,k⟩)
    · rw [d.noVertices] at h; exact h.elim
    · by_cases h : Incident i s
      · have : n = 0 := by have := d.incident_width h; omega
        subst n; exact ⟨⟨s, h⟩, rfl⟩
      · rw [d.other_width h] at k; omega

include d in
lemma sub (v : Set Incidence.Seam) : x.vertices ⊆ v :=
  d.noVertices.symm ▸ Set.empty_subset _

abbrev handleVertices := {j : Incidence.Seam | j.val < 6}

def incidentEmbedding :
    CategoryTheory.HorizontalBar.ContextEmbedding (.ofCtx (Joint.ctx i))
      (x.context false (d.sub handleVertices)) where
  atCell j := d.incidentRow (Joint.incidentSlot i j)
  injective := d.bijective.1.comp (Joint.incidentSlot i).injective
  preservesColor := fun _ => rfl

lemma incidentTerm (r : VertexPartition i L R) (f : TileMap x (r.tile 0 0))
    {χ : SlotTurns} (s) (h : Incident i s) (c : χ.turn s = bridge i s) :
    f.leg χ i s = [(d.incidentRow ⟨s, h⟩, 1)] := by
  rcases h with h|h
  · subst i
    have w := (f.admissible s).finish (lo_lt s).ne.symm
    have h : Incident (lo s) s := .inl rfl
    have k : f.rowMap s 0 = 0+1 := by rw [r.narrow,d.incident_width h] at w; exact w
    rw [TileMap.leg_low, k, Tile.rowWord_unit (d.pos h), c, bridge_low]; rfl
  · subst i
    have h : Incident (hi s) s := .inr rfl
    have w : f.rowMap s ((r.tile 0 0).width s) = 0 := by
      rw [r.narrow]; exact (f.admissible s).start (lo_lt s).ne
    rw [TileMap.leg_high, w, d.incident_width h, show 1 = (0 : ℕ)+1 from rfl,
      Tile.rowWord_unit (d.pos h), twist_singleton, c, bridge_high, mirror_square]
    rfl

lemma comparison (r : VertexPartition i L R)
    (f : TileMap x (r.tile 0 0)) {χ : SlotTurns}
    (h : Admissible χ false handleVertices (r.tile 0 0)) :
    CategoryTheory.HorizontalBar.ContextEmbedding.Relabel d.incidentEmbedding
      ((r.tile 0 0).vertexEmbedding false h.vertices_sub rfl)
      ((ContextPresentation.ofCtx (Joint.ctx i)).decode _ (Joint.op i (h.vertices_sub rfl)))
      (f.contextMap (.same h)) where
  root := by
    rintro ⟨⟩
    erw [TileMap.root_site, decode_root, Tile.root, dite_eq_right (by rw [d.noVertices]; exact id)]
    rfl
  inputs := by
    rintro ⟨⟩ s
    erw [TileMap.inputs_site, decode_inputs]
    change f.leg χ i s = ((Joint.word i s).map _).map _
    rw [Joint.word]
    split
    · next k =>
        rw [d.incidentTerm r f s k ((h (show i ∈ _ from rfl)).2 rfl _ k)]
        change _ = [(d.incidentRow (Joint.incidentSlot i ((Joint.incidentSlot i).symm ⟨s, k⟩)), 1)]
        rw [Equiv.apply_symm_apply]
    · next k =>
        rw [TileMap.leg, ite_eq_right (fun u => k (.inl u)), ite_eq_right (fun u => k (.inr u))]
        rfl

lemma align {X : SplitDiagram (TermContext HandleColors) CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (hx : X.Segal)
    (r : VertexPartition i L R)
    (f : TileMap x (r.tile 0 0)) {χ : SlotTurns}
    (h : Admissible χ false handleVertices (r.tile 0 0)) :
    d.incidentEmbedding.send X ≫ (Evaluation.of hx χ).run f h =
      X.map (Joint.active i (h.vertices_sub rfl)) ≫
        (Evaluation.of hx χ).vertexInclusion h (show i ∈ _ from rfl) := by
  rw [← run_decoded X (.ofCtx (Joint.ctx i)) (.atom (.vertex i (h.vertices_sub rfl)))]
  exact (d.comparison r f h).send_square X _ _

lemma iso (X : SplitDiagram (TermContext HandleColors) CategoryTheory.BigradedDG.Morita.DGAlgebra) :
    IsIso (d.incidentEmbedding.send X) :=
  CategoryTheory.HorizontalBar.ContextEmbedding.send_iso X _ (d.bijective.2.comp
      (Joint.incidentSlot i).surjective)

end IncidentTile
end HorizontalDescent.TileDiagram

end

end OAI.Geometry.ExoticSphere
