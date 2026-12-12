import OAI.Geometry.ExoticSphere.HorizontalDescent.ChangeOfDiagram

/-!
Varying the widths on bands realizes horizontal algebras and bimodules. Cutting adjacent tiles gives
a bar presentation.
-/

/-! ## Setting rows in motion -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace HorizontalDescent.TileDiagram
open Incidence _root_.CategoryTheory MonoidalCategory RowMap
open OAI.CategoryTheory.DG hiding HasSlots.Slot
open scoped Classical

/-- Oriented set of slots. Keep both orientations explicitly, to coordinate with strict
horizontal reversal. -/
structure Band where
  slots : Set Slot
  isUpper : Bool
  isLower : Bool
  isLower_eq : isLower = !isUpper

namespace Band

variable (B : Band)

def flip : Band :=
  ⟨B.slots, B.isLower, B.isUpper, (by rw [B.isLower_eq, Bool.not_not])⟩

def side (slots : Set Slot) (d : Bool) : Band :=
  ⟨slots, d, !d, rfl⟩

lemma isUpper_flip : B.flip.isUpper = !B.isUpper := B.isLower_eq

def endpoint (s : Slot) := if B.isUpper then hi s else lo s

def only (i : ℕ) : Tile :=
  ⟨∅, fun s => if s ∈ B.slots then i else 0⟩

lemma only_onBand (i) {s} (h : s ∈ B.slots) : (B.only i).width s = i := ite_eq_left h

lemma only_offBand (i) {s} (h : s ∉ B.slots) : (B.only i).width s = 0 := ite_eq_right h

lemma emptyTile : EmptyTile (B.only 0) :=
  ⟨rfl, fun s => by dsimp [only]; exact ite_self ..⟩

lemma admissible (E : Evaluation) (i) : E.Admissible (B.only i) :=
  Set.empty_subset _

end Band

structure BandLayout (B : Band) (x : ℕ → Tile) : Prop where
  vertices (i j) : (x i).vertices = (x j).vertices
  onBand (i) {s} (h : s ∈ B.slots) : (x i).width s = i
  offBand (i j) {s} (h : s ∉ B.slots) : (x i).width s = (x j).width s

structure ActionLayout (B : Band) (x : ℕ → Tile) : Prop extends BandLayout B x where
  near (i) {s} (h : s ∈ B.slots) : B.endpoint s ∈ (x i).vertices

structure BarDirection (B : Band) (x : ℕ → Tile) : Prop extends BandLayout B x where
  both (i) {s} (h : s ∈ B.slots) : lo s ∈ (x i).vertices ∧ hi s ∈ (x i).vertices

lemma Band.bandLayout (B : Band) : BandLayout B B.only where
  vertices _ _ := rfl
  onBand := B.only_onBand
  offBand _ _ _ h := by rw [B.only_offBand _ h,B.only_offBand _ h]

variable {i j k l m n : ℕ} {B : Band} {x y : ℕ → Tile}

lemma BandLayout.restrictBand (L : BandLayout B x) (h : i+j = n) :
    TileSplit B.isUpper (x n) (x i) (B.only j) where
  vertices := by rw [L.vertices i n]; exact Set.union_empty _
  disj := Set.disjoint_empty _
  width s := by
    by_cases p : s ∈ B.slots
    · rw [L.onBand _ p, B.only_onBand _ p, L.onBand _ p, h]
    · rw [B.only_offBand _ p, Nat.add_zero, L.offBand i n p]

/-- Motion of the band only. -/
structure InducesRowMap (B : Band) (x : ℕ → Tile) (f : CategoryTheory.HorizontalBar.SimplexMap i j)
    (c : TileMap (x i) (x j)) :
    Prop where
  onBand {s} (h : s ∈ B.slots) : c.rowMap s = orientedCut B.isUpper f
  offBand {s} (h : s ∉ B.slots) : c.rowMap s = truncateRow ((x i).width s)

namespace BandLayout

def inducedMap (L : BandLayout B x) (f : CategoryTheory.HorizontalBar.SimplexMap i j)
    (h : ∀ (s), s ∈ B.slots →
      AdmissibleRowMap (orientedCut B.isUpper f) i j (lo s ∈ (x j).vertices) (hi s ∈ (x j).vertices)) :
    TileMap (x i) (x j) where
  rowMap s := if s ∈ B.slots then orientedCut B.isUpper f else truncateRow ((x i).width s)
  vertices_mono := (L.vertices i j).le
  admissible s := by
    split
    · next k =>
        rw [L.onBand _ k, L.onBand _ k]; exact h s k
    · next k =>
        rw [L.offBand i j k]; exact truncateRow_admissibleRowMap _

lemma inducesRowMap_inducedMap (L : BandLayout B x)
    (f : CategoryTheory.HorizontalBar.SimplexMap i j) {h} :
    InducesRowMap B x f (L.inducedMap f h) where
  onBand k := ite_eq_left k
  offBand k := ite_eq_right k

end BandLayout

def Band.move (B : Band) (f : CategoryTheory.HorizontalBar.ActiveMap i j) :=
  B.bandLayout.inducedMap f.toSimplexMap (fun _ _ => orientedCut_active B.isUpper f)

lemma Band.inducesRowMap (B : Band) (f : CategoryTheory.HorizontalBar.ActiveMap i j) :
    InducesRowMap B B.only f.toSimplexMap (B.move f) :=
  B.bandLayout.inducesRowMap_inducedMap _

def ActionLayout.move (C : ActionLayout B x) (f : CategoryTheory.HorizontalBar.LastPreserving i
      j) :=
  C.inducedMap f.toSimplexMap (fun s h => orientedCut_lastPreserving f (by
    have v := C.near j h
    unfold Band.endpoint at v
    split at v <;> simp [*]))

lemma ActionLayout.inducesRowMap (C : ActionLayout B x)
    (f : CategoryTheory.HorizontalBar.LastPreserving i j) :
    InducesRowMap B x f.toSimplexMap (C.move f) :=
  C.inducesRowMap_inducedMap _

def BarDirection.move (C : BarDirection B x) (f : CategoryTheory.HorizontalBar.SimplexMap i j) :=
  C.inducedMap f (fun _ h => orientedCut_admissibleRowMap B.isUpper f (C.both _ h).1 (C.both _ h).2)

lemma BarDirection.inducesRowMap (C : BarDirection B x)
    (f : CategoryTheory.HorizontalBar.SimplexMap i j) :
    InducesRowMap B x f (C.move f) :=
  C.inducesRowMap_inducedMap _

namespace InducesRowMap

variable {f : CategoryTheory.HorizontalBar.SimplexMap i j} {c c' : TileMap (x i) (x j)}

lemma unique (p : InducesRowMap B x f c) (p' : InducesRowMap B x f c') : c = c' := by
  refine TileMap.ext fun s => ?_
  by_cases h : s ∈ B.slots
  · rw [p.onBand h, p'.onBand h]
  · rw [p.offBand h, p'.offBand h]

lemma id (L : BandLayout B x) (i) : InducesRowMap B x (.id i) (.id _) where
  onBand h := by dsimp only [TileMap.id]; rw [orientedCut_id,L.onBand i h]
  offBand _ := rfl

lemma seq (L : BandLayout B x) {g : CategoryTheory.HorizontalBar.SimplexMap j k}
    {d : TileMap (x j) (x k)}
    (p : InducesRowMap B x f c) (q : InducesRowMap B x g d) :
    InducesRowMap B x (f.seq g) (c.seq d) where
  onBand h := by dsimp only [TileMap.seq]; rw [p.onBand h,q.onBand h,orientedCut_seq]
  offBand h := by dsimp only [TileMap.seq]; rw [p.offBand h,q.offBand h,L.offBand i j h,truncateRow_self]

lemma flip (p : InducesRowMap B x f.rev c) :
    InducesRowMap B.flip x f c where
  onBand h := by rw [p.onBand h,orientedCut_rev,B.isUpper_flip]
  offBand h := p.offBand h

lemma bisect (L : BandLayout B x)
    {g : CategoryTheory.HorizontalBar.SimplexMap k l} {d : TileMap (x k) (x l)}
      {w : CategoryTheory.HorizontalBar.ActiveMap m n}
    (s : f.Bisects g w.toSimplexMap)
    (p : InducesRowMap B x f c) (q : InducesRowMap B x g d) :
    RespectsSplit B.isUpper c d (B.move w) := by
  intro t
  by_cases h : t ∈ B.slots
  · rw [L.onBand _ h, L.onBand _ h, B.only_onBand _ h, B.only_onBand _ h,
      p.onBand h, q.onBand h, (B.inducesRowMap w).onBand h]
    exact RespectsRowSplit.from_split _ s
  · rw [p.offBand h, q.offBand h, (B.inducesRowMap w).offBand h,
      B.only_offBand _ h, B.only_offBand _ h, L.offBand l k h, L.offBand i k h]
    exact RespectsRowSplit.rest _ rfl

end InducesRowMap

namespace Evaluation
variable (E : Evaluation)

def algebraData (B : Band) : CategoryTheory.HorizontalBar.SegalData
    (fun i => E.panelValue (B.only i) (B.admissible E i))
    (E.unit B.emptyTile (B.admissible E 0)) where
  act f := E.run (B.move f) (B.admissible E _)

  split _ _ h := E.splitMap (B.bandLayout.restrictBand h) (B.admissible E _)
  weakEq _ _ h := E.splitMap_weakEq _ _
  act_id i := by
    rw [(B.inducesRowMap (.id i)).unique (InducesRowMap.id B.bandLayout i), E.run_id]
  act_seq f g := by
    rw [E.run_seq, (B.inducesRowMap (f.seq g)).unique ((B.inducesRowMap f).seq B.bandLayout
          (B.inducesRowMap g))]
  act_split {i j k l n m f p q} h e s :=
    E.splitMap_natural (B.bandLayout.restrictBand h) (B.bandLayout.restrictBand e) _ _ _ _
      ((B.inducesRowMap f).bisect B.bandLayout ⟨s, h, e⟩ (B.inducesRowMap p))
  split_zero i := E.splitMap_empty_right _ B.emptyTile _
  zero_split i := E.splitMap_empty_left _ B.emptyTile _
  coassoc _ _ _ _ _ p q h e :=
    E.splitMap_triple _ _ _ _ _ .same .same .same

lemma splitMap_reverse {b c : Bool} {u v w : Tile}
    (p : TileSplit b u v w) (q : TileSplit c u w v) (h : E.Admissible u) (e : c = !b) :
    E.splitMap q h = E.splitMap p h ≫ (β_ _ _).hom := by
  subst c; exact E.splitMap_flip ..

def algebra (B : Band) : CategoryTheory.HorizontalBar.BarAlgebra where
  obj i := E.panelValue (B.only i) (B.admissible E i)
  unitIso := E.unit B.emptyTile (B.admissible E 0)
  forward := E.algebraData B
  backward := E.algebraData B.flip
  backward_act f := by
    have e : B.flip.move f = B.move f.rev :=
      (B.flip.inducesRowMap f).unique (B.inducesRowMap f.rev).flip
    apply E.run_congr
    intro s
    rw [e]
  backward_split i j h g :=
    E.splitMap_reverse (B.bandLayout.restrictBand g) (B.flip.bandLayout.restrictBand h) _ B.isUpper_flip

def moduleAction (C : ActionLayout B x) (h : ∀ i, E.Admissible (x i)) :
    CategoryTheory.HorizontalBar.ModuleAction (E.algebra B) (fun i => E.panelValue (x i)
        (h i)) where
  act f := E.run (C.move f) (h _)
  split _ _ p := E.splitMap (C.restrictBand p) (h _)
  weakEq _ _ p := E.splitMap_weakEq _ _
  act_id i := by
    rw [(C.inducesRowMap (.id i)).unique (InducesRowMap.id C.toBandLayout i), E.run_id]
  act_seq f g := by
    rw [E.run_seq, (C.inducesRowMap (f.seq g)).unique ((C.inducesRowMap f).seq C.toBandLayout
          (C.inducesRowMap g))]
  act_split {i j k l n m f p q} a b s :=
    E.splitMap_natural (C.restrictBand a) (C.restrictBand b) _ _ _ _
      ((C.inducesRowMap f).bisect C.toBandLayout ⟨s, a, b⟩ (C.inducesRowMap p))
  split_zero _ := E.splitMap_empty_right _ B.emptyTile _
  coassoc _ _ _ _ _ p q a b :=
    E.splitMap_triple (C.restrictBand a) (C.restrictBand p) (C.restrictBand b) (B.bandLayout.restrictBand q)
      _ .same .same .same

end Evaluation

structure BandLayoutMap (B : Band) {x y : ℕ → Tile} (p : ∀ i, TileMap (x i) (y i)) : Prop where
  onBand (i : ℕ) {s} (h : s ∈ B.slots) : (p i).rowMap s = truncateRow i
  offBand (i j : ℕ) {s} (h : s ∉ B.slots) : (p i).rowMap s = (p j).rowMap s

namespace BandLayoutMap

variable {p : ∀ i, TileMap (x i) (y i)}

lemma commutes (L : BandLayout B x) (_M : BandLayout B y)
    {f : CategoryTheory.HorizontalBar.SimplexMap i j} {u : TileMap (x i) (x j)}
      {v : TileMap (y i) (y j)}
    (r : BandLayoutMap B p) (a : InducesRowMap B x f u) (b : InducesRowMap B y f v) :
    u.seq (p j) = (p i).seq v := by
  refine TileMap.ext fun s => ?_
  dsimp only [TileMap.seq]
  by_cases h : s ∈ B.slots
  · have k := u.admissible s
    rw [L.onBand _ h, L.onBand _ h, a.onBand h] at k
    rw [a.onBand h, b.onBand h, r.onBand _ h, r.onBand _ h, truncateRow_comp k, comp_truncateRow k]
  · rw [a.offBand h, b.offBand h, r.offBand j i h, truncateRow_comp ((p i).admissible s),
      comp_truncateRow ((p i).admissible s)]

lemma run (E : Evaluation) (L : BandLayout B x) (M : BandLayout B y)
    {f : CategoryTheory.HorizontalBar.SimplexMap i j} {u : TileMap (x i) (x j)}
      {v : TileMap (y i) (y j)}
    (r : BandLayoutMap B p) (a : InducesRowMap B x f u) (b : InducesRowMap B y f v)
      (h : E.Admissible (y j)) :
    E.run u (h.sub (p j).vertices_mono) ≫ E.run (p j) h =
      E.run (p i) (h.sub v.vertices_mono) ≫ E.run v h := by
  rw [E.run_seq, E.run_seq, r.commutes L M a b]

lemma splitMap (E : Evaluation) (L : BandLayout B x) (M : BandLayout B y)
    (r : BandLayoutMap B p) (t : i+j = n) (h : E.Admissible (y n)) :
    E.run (p n) h ≫ E.splitMap (M.restrictBand t) h =
      E.splitMap (L.restrictBand t) (h.sub (p n).vertices_mono) ≫
        (E.run (p i) (h.sub (M.restrictBand t).left_vertices_sub) ⊗ₘ 𝟙 _) := by
  rw [← E.run_id (B.admissible E j)]
  apply E.splitMap_natural
  intro s
  dsimp only [TileMap.id]
  by_cases k : s ∈ B.slots
  · rw [L.onBand _ k, M.onBand _ k, B.only_onBand _ k,
      r.onBand _ k, r.onBand _ k]
    exact RespectsRowSplit.rest _ t
  · rw [B.only_offBand _ k, r.offBand n i k]
    exact RespectsRowSplit.single _ ((p i).admissible s)

lemma respectsAction (E : Evaluation) (C : ActionLayout B x) (D : ActionLayout B y)
    (hx : ∀ i, E.Admissible (x i)) (hy : ∀ i, E.Admissible (y i))
    (r : BandLayoutMap B p) :
    (E.moduleAction C hx).RespectsAction (E.moduleAction D hy) (𝟙 _)
      (fun i => E.run (p i) (hy i)) where
  act f := r.run E C.toBandLayout D.toBandLayout (C.inducesRowMap f) (D.inducesRowMap f) (hy _)
  split _ _ t := r.splitMap E C.toBandLayout D.toBandLayout t (hy _)

end BandLayoutMap

def BandLayout.post (L : BandLayout B x) (i) : TileMap (B.only i) (x i) :=
  (L.restrictBand (Nat.zero_add i)).includeRight

lemma BandLayout.bandLayoutMap (L : BandLayout B x) : BandLayoutMap B L.post where
  onBand i s k := by
    dsimp only [post, TileSplit.includeRight, TileSplit.includeLeft]
    rw [L.onBand _ k, offset_zero, restrictInterval_zero, B.only_onBand _ k]
  offBand i j s k := by
    dsimp only [post, TileSplit.includeRight, TileSplit.includeLeft]
    rw [B.only_offBand _ k, B.only_offBand _ k]

def ActionLayout.contractBand (C : ActionLayout B x) (i) : TileMap (B.only i) (x 0) :=
  (C.post i).seq (C.move (.contract i))

lemma orientedCut_contract (d : Bool) (i a) :
    orientedCut d (CategoryTheory.HorizontalBar.LastPreserving.contract i).toSimplexMap a =
      if d then 0 else i := by
  cases d
  · rfl
  · exact Nat.sub_self _

lemma ActionLayout.contractBand_yes (C : ActionLayout B x) (i) {s} (k : s ∈ B.slots) (a) :
    (C.contractBand i).rowMap s a = if B.isUpper then 0 else i := by
  dsimp only [contractBand, TileMap.seq]
  rw [Function.comp_apply, C.bandLayoutMap.onBand i k, (C.inducesRowMap _).onBand k,
      orientedCut_contract]
  split
  · exact min_eq_right (Nat.zero_le _)
  · exact min_self _

lemma ActionLayout.side (C : ActionLayout B x) (i) {s} (k : s ∈ B.slots)
    (n : ℕ) (hi : n < i) :
    (C.contractBand i).MapsToEndpoint (B.endpoint s) s n := by
  unfold TileMap.MapsToEndpoint Band.endpoint
  rw [C.contractBand_yes i k, C.contractBand_yes i k]
  split
  · exact Or.inr ⟨rfl, Nat.zero_le n⟩
  · exact Or.inl ⟨rfl, hi⟩

namespace Evaluation

variable (E : Evaluation)

def hasUnitLift (C : ActionLayout B x) (h : ∀ i, E.Admissible (x i)) :
    (E.moduleAction C h).UnitLift where
  app i := E.run (C.post i) (h i)
  act f := C.bandLayoutMap.run E B.bandLayout C.toBandLayout (B.inducesRowMap f) (C.inducesRowMap f.toLastPreserving) (h _)
  split _ _ k := by
    have a := C.bandLayoutMap.splitMap E B.bandLayout C.toBandLayout k (h _)
    rw [tensorHom_id] at a
    exact a

lemma leg (C : ActionLayout B x) (h : ∀ i, E.Admissible (x i)) :
    (E.moduleAction C h).leg = ho (E.run (C.contractBand 1) (h _)) := by
  rw [CategoryTheory.HorizontalBar.ModuleAction.leg, ← (E.hasUnitLift C h).ho_app, ← ho_comp]
  exact congrArg ho (E.run_seq (C.post 1) (C.move (.contract 1)) (h 0))

end Evaluation

namespace EvaluationMap

variable {E F : Evaluation}

def algebraMap (f : EvaluationMap E F) (B : Band) : E.algebra B ⟶ F.algebra B where
  app i := f.app (B.admissible E i)
  act w := f.run (B.move w) (B.admissible E _)
  split _ _ h := f.splitMap (B.bandLayout.restrictBand h) (B.admissible E _)

lemma respectsAction (f : EvaluationMap E F) (C : ActionLayout B x) (h : ∀ i, E.Admissible (x i)) :
    (E.moduleAction C h).RespectsAction (F.moduleAction C (fun i => f.admissible (h i)))
      (f.algebraMap B)
      (fun i => f.app (h i)) where
  act w := f.run (C.move w) (h _)
  split _ _ t := f.splitMap (C.restrictBand t) (h _)

end EvaluationMap

end HorizontalDescent.TileDiagram

end

end OAI.Geometry.ExoticSphere

/-! Having two bands at once gives a bimodule. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace HorizontalDescent.TileDiagram
open Incidence _root_.CategoryTheory MonoidalCategory RowMap
open OAI.CategoryTheory.DG hiding HasSlots.Slot

structure BimoduleLayout (L R : Band) (x : ℕ → ℕ → Tile) : Prop where
  left (r) : ActionLayout L (x · r)
  right (l) : ActionLayout R (x l)

structure BimoduleLayoutMap (L R : Band) {x y : ℕ → ℕ → Tile}
    (p : ∀ l r, TileMap (x l r) (y l r)) : Prop where
  left (r) : BandLayoutMap L (p · r)
  right (l) : BandLayoutMap R (p l)

variable {L R S : Band} {x y : ℕ → ℕ → Tile}
  {i j k l m n : ℕ}

lemma BimoduleLayout.flip (U : BimoduleLayout L R x) : BimoduleLayout R L (fun r l => x l r) :=
  ⟨U.right, U.left⟩

lemma bandLayout_apart
    (U : ∀ r, BandLayout L (x · r)) (V : ∀ l, BandLayout R (x l)) :
    Disjoint L.slots R.slots := by
  rw [Set.disjoint_left]
  intro s a b
  have q := (U 0).onBand 1 a
  rw [(V 1).onBand _ b] at q
  cases q

lemma BimoduleLayout.apart (U : BimoduleLayout L R x) : Disjoint L.slots R.slots :=
  bandLayout_apart (fun r => (U.left r).toBandLayout) (fun l => (U.right l).toBandLayout)

lemma width_only {s} {B : Band} {i} (h : 0 < (B.only i).width s) :
    s ∈ B.slots := by
  by_contra k
  rw [B.only_offBand _ k] at h
  exact Nat.lt_irrefl _ h

lemma order_apart {d e} {i j} (h : Disjoint L.slots R.slots) :
    AgreeOnOverlap (L.only i) (R.only j) d e :=
  fun _ a b => (Set.disjoint_left.mp h (width_only a) (width_only b)).elim

lemma bandLayoutMap_inducesRowMap (U : ∀ r, BandLayout L (x · r)) (V : ∀ l, BandLayout R (x l))
    (f : CategoryTheory.HorizontalBar.SimplexMap i j) {p : ∀ l, TileMap (x l i) (x l j)}
    (h : ∀ l, InducesRowMap R (x l) f (p l)) :
    BandLayoutMap L p where
  onBand l s k := by
    rw [(h l).offBand (Set.disjoint_left.mp (bandLayout_apart U V) k), (U i).onBand l k]
  offBand l m s k := by
    by_cases r : s ∈ R.slots
    · rw [(h l).onBand r, (h m).onBand r]
    · rw [(h l).offBand r, (h m).offBand r, (U i).offBand l m k]

lemma BimoduleLayout.bandLayoutMap (U : BimoduleLayout L R x)
    (f : CategoryTheory.HorizontalBar.LastPreserving i j) :
    BandLayoutMap L (fun l => (U.right l).move f) :=
  bandLayoutMap_inducesRowMap (fun r => (U.left r).toBandLayout) (fun l => (U.right l).toBandLayout)
    f.toSimplexMap (fun l => (U.right l).inducesRowMap f)

namespace Evaluation

variable (E : Evaluation)

abbrev admits (x : ℕ → ℕ → Tile) := ∀ l r, E.Admissible (x l r)

def bimodule (U : BimoduleLayout L R x) (h : E.admits x) :
    CategoryTheory.HorizontalBar.Bimodule (E.algebra L) (E.algebra R) where
  obj l r := E.panelValue _ (h l r)
  leftAction r := E.moduleAction (U.left r) (h · r)
  rightAction l := E.moduleAction (U.right l) (h l)
  hasUnitLiftL := ⟨E.hasUnitLift ..⟩
  hasUnitLiftR := ⟨E.hasUnitLift ..⟩
  act_act f g :=
    (U.bandLayoutMap g).run E (U.left _).toBandLayout (U.left _).toBandLayout
      ((U.left _).inducesRowMap f) ((U.left _).inducesRowMap f) (h _ _)
  actL f _ _ t := by
    have q :=
      (U.flip.bandLayoutMap f).splitMap E (U.right _).toBandLayout (U.right _).toBandLayout t
        (h _ _)
    rw [tensorHom_id] at q
    exact q
  actR f _ _ t := by
    have q :=
      (U.bandLayoutMap f).splitMap E (U.left _).toBandLayout (U.left _).toBandLayout t (h _ _)
    rw [tensorHom_id] at q
    exact q
  split_comm _ _ _ _ p q :=
    E.splitMap_twist ((U.left _).restrictBand p) ((U.right _).restrictBand q)
      ((U.right _).restrictBand q) ((U.left _).restrictBand p) (h _ _)
      .same .same (order_apart U.apart.symm)

def bimoduleMap (U : BimoduleLayout L R x) (V : BimoduleLayout L R y)
    (h : E.admits y)
    {p : ∀ l r, TileMap (x l r) (y l r)}
    (t : BimoduleLayoutMap L R p) :
    E.bimodule U (fun l r => (h l r).sub (p l r).vertices_mono) ⟶ E.bimodule V h where
  app l r := E.run (p l r) (h l r)
  left r := (t.left r).respectsAction E (U.left r) (V.left r) _ _
  right l := (t.right l).respectsAction E (U.right l) (V.right l) _ _

end Evaluation

def EvaluationMap.bimoduleOver {E F : Evaluation} (f : EvaluationMap E F)
    (U : BimoduleLayout L R x) (h : E.admits x) :
    CategoryTheory.HorizontalBar.Bimodule.HomOver (E.bimodule U h)
      (F.bimodule U (fun l r => f.admissible (h l r)))
      (f.algebraMap L) (f.algebraMap R) where
  app l r := f.app (h l r)
  left r := f.respectsAction (U.left r) (h · r)
  right l := f.respectsAction (U.right l) (h l)

/-- Through a third band, for merges or for forming internal bars. -/
structure BarLayout (L R S : Band) (z : ℕ → ℕ → ℕ → Tile) : Prop where
  bimoduleLayout (n : ℕ) : BimoduleLayout L R (z n)
  along (l r : ℕ) : BarDirection S (z · l r)

variable {z : ℕ → ℕ → ℕ → Tile}

lemma BarLayout.bimoduleLayoutMap (W : BarLayout L R S z)
    (f : CategoryTheory.HorizontalBar.SimplexMap i j) :
    BimoduleLayoutMap L R (fun l r => (W.along l r).move f) where
  left r := bandLayoutMap_inducesRowMap
    (fun n => ((W.bimoduleLayout n).left r).toBandLayout) (fun l => (W.along l r).toBandLayout)
    f (fun l => (W.along l r).inducesRowMap f)
  right l := bandLayoutMap_inducesRowMap
    (fun n => ((W.bimoduleLayout n).right l).toBandLayout) (fun r => (W.along l r).toBandLayout)
    f (fun r => (W.along l r).inducesRowMap f)

namespace Evaluation

variable (E : Evaluation)

def simplicialBimodule (W : BarLayout L R S z) (h : ∀ n, E.admits (z n)) :
    SimplexCategoryᵒᵖ ⥤ CategoryTheory.HorizontalBar.Bimodule (E.algebra L) (E.algebra R) :=
  CategoryTheory.HorizontalBar.simplicialObj (fun n => E.bimodule (W.bimoduleLayout n) (h n))
    (fun {_ j} f => E.bimoduleMap (W.bimoduleLayout _) (W.bimoduleLayout j) (h j)
        (W.bimoduleLayoutMap f))
    (fun i => CategoryTheory.HorizontalBar.Bimodule.HomOver.ext fun l r => by
      change E.run ((W.along l r).move (.id i)) _ = 𝟙 _
      rw [((W.along l r).inducesRowMap _).unique (InducesRowMap.id (W.along l r).toBandLayout i),
        E.run_id])
    (fun f g => CategoryTheory.HorizontalBar.Bimodule.HomOver.ext fun l r => by
      change E.run ((W.along l r).move (f.seq g)) _ =
        E.run ((W.along l r).move f) _ ≫ E.run ((W.along l r).move g) _
      rw [E.run_seq, ((W.along l r).inducesRowMap (f.seq g)).unique
        (((W.along l r).inducesRowMap f).seq (W.along l r).toBandLayout ((W.along l r).inducesRowMap g))])

lemma simplicialBimodule_map (W : BarLayout L R S z) (h : ∀ n, E.admits (z n))
    (f : CategoryTheory.HorizontalBar.SimplexMap i j) (l r : ℕ) :
    ((E.simplicialBimodule W h).map f.toHom).app l r = E.run ((W.along l r).move f) (h j l r) := by
  unfold simplicialBimodule
  rw [CategoryTheory.HorizontalBar.simplicialObj_map_toHom]
  rfl

end Evaluation
section Cuts

variable {u v : ℕ → Tile} {d e : Bool} {w : Tile}

lemma edge_rest (U : BandLayout L u) (V : BandLayout L v)
    (p : TileSplit d (u i) (v i) w) {s} (h : s ∈ L.slots) :
    w.width s = 0 := by
  have := p.width s
  rw [U.onBand _ h, V.onBand _ h] at this
  omega

lemma edge_order (U : BandLayout L u) (V : BandLayout L v)
    (p : TileSplit d (u i) (v i) w) (f : Bool) :
    AgreeOnOverlap (L.only j) w f e := by
  intro s a b
  rw [edge_rest U V p (width_only a)] at b
  omega

lemma edge_order' (U : BandLayout L u) (V : BandLayout L v)
    (p : TileSplit d (u i) (v i) w) (f : Bool) :
    AgreeOnOverlap w (L.only j) f e :=
  fun s a b => edge_order U V p f s b a

lemma respectsRowSplit_left (U : ActionLayout L u) (V : ActionLayout L v)
    (p : TileSplit d (u i) (v i) w) (f : CategoryTheory.HorizontalBar.LastPreserving i j) :
    RespectsSplit d (U.move f) (V.move f) (.id w) := by
  intro s
  dsimp only [TileMap.id]
  by_cases h : s ∈ L.slots
  · have q := (V.move f).admissible s
    rw [(V.inducesRowMap f).onBand h] at q
    rw [(U.inducesRowMap f).onBand h, (V.inducesRowMap f).onBand h,
        edge_rest U.toBandLayout V.toBandLayout p h]
    exact RespectsRowSplit.single _ q
  · rw [(U.inducesRowMap f).offBand h, (V.inducesRowMap f).offBand h, V.offBand j i h]
    exact RespectsRowSplit.rest _ (p.width s)

lemma respectsRowSplit_right (U : ActionLayout L u) (V : ActionLayout L v)
    (p : TileSplit d (u i) w (v i)) (f : CategoryTheory.HorizontalBar.LastPreserving i j) :
    RespectsSplit d (U.move f) (.id w) (V.move f) := by
  intro s
  simpa only [Bool.not_not] using (respectsRowSplit_left U V p.flip f s).flip

lemma respectsRowSplit_barDirection {t : ℕ → Tile} (U : BarDirection S u) (V : ActionLayout S v)
    (T : ActionLayout S.flip t)
    (p : TileSplit S.isUpper (u n) (v i) (t j))
    {f : CategoryTheory.HorizontalBar.SimplexMap n m}
      {a : CategoryTheory.HorizontalBar.LastPreserving i k}
      {b : CategoryTheory.HorizontalBar.LastPreserving j l} (w : f.Twins a b) :
    RespectsSplit S.isUpper (U.move f) (V.move a) (T.move b) := by
  intro s
  by_cases h : s ∈ S.slots
  · rw [(U.inducesRowMap f).onBand h, (V.inducesRowMap a).onBand h, (T.inducesRowMap b).onBand h,
      V.onBand _ h, V.onBand _ h, T.onBand _ h, T.onBand _ h, S.isUpper_flip]
    exact RespectsRowSplit.from_twins _ w
  · rw [(U.inducesRowMap f).offBand h, (V.inducesRowMap a).offBand h, (T.inducesRowMap b).offBand h,
      V.offBand k i h, T.offBand l j h]
    exact RespectsRowSplit.rest _ (p.width s)

end Cuts

abbrev CutsAlong (S : Band) (z : ℕ → ℕ → ℕ → Tile)
    (x y : ℕ → ℕ → Tile) :=
  ∀ (l r : ℕ) {i j n}, i+j = n → TileSplit S.isUpper (z n l r) (x l i) (y j r)

namespace Evaluation

variable (E : Evaluation)

def barPresentation (U : BimoduleLayout L S x) (V : BimoduleLayout S.flip R y)
    (W : BarLayout L R S z)
    (c : CutsAlong S z x y) (hx : E.admits x) (hy : E.admits y)
    (h : ∀ n, E.admits (z n)) :
    CategoryTheory.HorizontalBar.BarPresentation (E.bimodule U hx) (E.bimodule V hy)
      (E.simplicialBimodule W h) where
  cut l r _ _ p := E.splitMap (c l r p) (h _ l r)
  weakEq _ _ _ _ _ := E.splitMap_weakEq _ _
  move l r {n m i j i' j' f p q} s := by
    rw [E.simplicialBimodule_map]
    exact E.splitMap_natural _ _ (h _ l r) _ _ _
      (respectsRowSplit_barDirection (W.along l r) (U.right l) (V.left r)
        (c l r s.src) s)
  actL {l l' n} f r i j p := by
    have e := E.splitMap_natural (c l r p) (c l' r p) (h _ _ _) _ _ _
      (respectsRowSplit_left ((W.bimoduleLayout n).left r) (U.left i) (c l r p) f)
    rw [E.run_id, tensorHom_id] at e
    exact e
  actR {r r' n} f l i j p := by
    have e := E.splitMap_natural (c l r p) (c l r' p) (h _ _ _) _ _ _
      (respectsRowSplit_right ((W.bimoduleLayout n).right l) (V.right j) (c l r p) f)
    rw [E.run_id, id_tensorHom] at e
    exact e
  match_cut l r i t j a b p q u v := by
    have e := E.splitMap_triple (c l r u) ((U.right l).restrictBand p)
      (c l r v) ((V.left r).restrictBand q).flip (h _ l r) .same .same
      (fun _ _ _ => by rw [S.isUpper_flip, Bool.not_not])
    rw [E.splitMap_flip] at e
    exact e
  splitL {n l} a b r i j t p := by
    refine (cancel_mono (α_ _ _ _).hom).mp ?_
    set_option backward.isDefEq.respectTransparency false in simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (E.splitMap_twist (c l r p) ((U.left i).restrictBand t)
      (((W.bimoduleLayout n).left r).restrictBand t) (c a r p)
      (h _ l r) .same .same
      (edge_order ((W.bimoduleLayout n).left r).toBandLayout (U.left i).toBandLayout (c l r p) _)).symm
  splitR {n r} l a b i j t p := by
    refine (cancel_mono (α_ _ _ _).hom).mp ?_
    set_option backward.isDefEq.respectTransparency false in simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact E.splitMap_triple (((W.bimoduleLayout n).right l).restrictBand t) (c l a p)
      (c l r p) ((V.right j).restrictBand t)
      (h _ l r) .same
      (edge_order' ((W.bimoduleLayout n).right l).toBandLayout (V.right j).toBandLayout (c l r p).flip _) .same

end Evaluation

end HorizontalDescent.TileDiagram

end

end OAI.Geometry.ExoticSphere
