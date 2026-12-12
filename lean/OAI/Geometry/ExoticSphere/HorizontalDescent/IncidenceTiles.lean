import OAI.Geometry.ExoticSphere.HorizontalDescent.Tiles
import OAI.Geometry.ExoticSphere.SlotAction.GluingSquare

/-!
Full and omitted vertex sets index the incidence diagrams of tiles and their comparison.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace HorizontalDescent.IncidenceBars
open TileDiagram TileDiagram.RowMap
open SlotAction hiding Word
open Incidence

variable {k m n : ℕ}

/-! ## Interval words used in ringlets -/

/-- Endpoint-preserving interpolation from interior cuts. -/
structure BoundedIndexMap (n m : ℕ) where
  fn : ℕ → ℕ
  mono : Monotone fn
  le : ∀ i, fn i ≤ n

def BoundedIndexMap.stop (p : BoundedIndexMap n m) (i : ℕ) :=
  if i = 0 then 0 else if i ≤ m+1 then p.fn (i-1) else n

def BoundedIndexMap.activeMap (p : BoundedIndexMap n m) :
    CategoryTheory.HorizontalBar.ActiveMap n (m+2) where
  cut := p.stop
  mono := by
    intro i j h
    unfold stop
    split
    · exact Nat.zero_le _
    split
    · split
      · omega
      split
      · exact p.mono (by omega)
      · exact p.le _
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  le i := by
    unfold stop
    split
    · exact Nat.zero_le _
    split
    · exact p.le _
    exact le_rfl
  top i h := by
    unfold stop
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
  first := by simp [stop]
  last := by simp [stop]

lemma BoundedIndexMap.eval (p : BoundedIndexMap n m) (i : ℕ) (h : i ≤ m) :
    p.activeMap (i+1) = p.fn i := by
  change p.stop (i+1) = _
  rw [stop, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]

private lemma inner {p q : CategoryTheory.HorizontalBar.ActiveMap n (m+2)}
    (h : ∀ i ≤ m, p (i+1) = q (i+1)) : p = q := by
  apply CategoryTheory.HorizontalBar.ActiveMap.ext
  rintro (_ | i) hi
  · rw [p.first, q.first]
  · by_cases hi : i ≤ m
    · exact h i hi
    rw [show i + 1 = m+2 from by omega, p.last, q.last]

lemma orientedCut_activeMap_seq (d : Bool) (p : CategoryTheory.HorizontalBar.ActiveMap n m)
    (q : CategoryTheory.HorizontalBar.ActiveMap m k) :
    orientedCut d p.toSimplexMap ∘ orientedCut d q.toSimplexMap = orientedCut d
      (p.seq q).toSimplexMap :=
  orientedCut_seq ..

/-- Lift a strand to the endpoint framing. -/
def adjoinEndpoints (f : CategoryTheory.HorizontalBar.SimplexMap n m) :
    CategoryTheory.HorizontalBar.ActiveMap (n+2) (m+2) :=
  BoundedIndexMap.activeMap ⟨fun i => f i + 1, fun _ _ h => Nat.succ_le_succ (f.mono h),
    fun i => by have := f.le i; omega⟩

lemma adjoinEndpoints_eval (f : CategoryTheory.HorizontalBar.SimplexMap n m) (i) (hi : i ≤ m) :
    adjoinEndpoints f (i+1) = f i + 1 := by
  rw [adjoinEndpoints, BoundedIndexMap.eval _ _ hi]

lemma adjoinEndpoints_id (n) :
    adjoinEndpoints (.id n) = CategoryTheory.HorizontalBar.ActiveMap.id (n+2) := by
  apply inner
  intro i hi
  rw [adjoinEndpoints_eval _ _ hi, CategoryTheory.HorizontalBar.SimplexMap.id_at hi]
  exact (CategoryTheory.HorizontalBar.SimplexMap.id_at (by omega)).symm

lemma adjoinEndpoints_seq (f : CategoryTheory.HorizontalBar.SimplexMap n m)
    (g : CategoryTheory.HorizontalBar.SimplexMap m k) :
    (adjoinEndpoints f).seq (adjoinEndpoints g) = adjoinEndpoints (f.seq g) := by
  apply inner
  intro i hi
  change adjoinEndpoints f (adjoinEndpoints g (i+1)) = _
  rw [adjoinEndpoints_eval _ _ hi, adjoinEndpoints_eval _ _ (g.le i), adjoinEndpoints_eval _ _ hi]
  rfl

def mergeAll (n : ℕ) : CategoryTheory.HorizontalBar.ActiveMap n 1 where
  cut i := if i = 0 then 0 else n
  mono := by intro _ _ _; dsimp; split <;> split <;> omega
  le _ := by split <;> omega
  top _ h := by rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  first := ite_eq_left rfl
  last := ite_eq_right (by decide)

def includeWord (n : ℕ) : CategoryTheory.HorizontalBar.ActiveMap 1 (n+2) :=
  BoundedIndexMap.activeMap ⟨fun _ => 1, fun _ _ _ => le_rfl, fun _ => le_rfl⟩

lemma includeWord_eval (i) (hi : i ≤ n) :
    includeWord n (i+1) = 1 := by
  rw [includeWord, BoundedIndexMap.eval _ _ hi]

lemma includeWord_seq (f : CategoryTheory.HorizontalBar.SimplexMap n m) :
    (includeWord n).seq (adjoinEndpoints f) = includeWord m := by
  apply inner
  intro i hi
  change includeWord n (adjoinEndpoints f (i+1)) = _
  rw [adjoinEndpoints_eval _ _ hi, includeWord_eval _ (f.le i), includeWord_eval _ hi]

/-- Drift cuts to the right endpoint when time reaches 1. -/
def homotopyWord (t : CategoryTheory.HorizontalBar.SimplexMap 1 n) :
    CategoryTheory.HorizontalBar.ActiveMap (n+2) (n+2) :=
  BoundedIndexMap.activeMap {
    fn i := if t i = 0 then min n i + 1 else n+2
    mono := by
      intro i j h
      have := t.mono h
      dsimp
      split <;> split <;> omega
    le _ := by split <;> omega }

lemma homotopyWord_eval (t : CategoryTheory.HorizontalBar.SimplexMap 1 n) (i) (hi : i ≤ n) :
    homotopyWord t (i+1) = if t i = 0 then i+1 else n+2 := by
  rw [homotopyWord, BoundedIndexMap.eval _ _ hi]
  dsimp
  rw [min_eq_right hi]

lemma homotopyWord_seq (t : CategoryTheory.HorizontalBar.SimplexMap 1 n)
    (f : CategoryTheory.HorizontalBar.SimplexMap n m) :
    (homotopyWord t).seq (adjoinEndpoints f) = (adjoinEndpoints f).seq
      (homotopyWord (t.seq f)) := by
  apply inner
  intro i hi
  change homotopyWord t (adjoinEndpoints f (i+1)) = adjoinEndpoints f (homotopyWord _ (i+1))
  rw [adjoinEndpoints_eval _ _ hi, homotopyWord_eval _ _ (f.le i), homotopyWord_eval _ _ hi,
      CategoryTheory.HorizontalBar.SimplexMap.seq_apply]
  split
  · rw [adjoinEndpoints_eval _ _ hi]
  · rw [(adjoinEndpoints f).last]

lemma homotopyWord_zero (t : CategoryTheory.HorizontalBar.SimplexMap 1 n) (h : ∀ i, t i = 0) :
    homotopyWord t = CategoryTheory.HorizontalBar.ActiveMap.id (n+2) := by
  apply inner
  intro i hi
  rw [homotopyWord_eval _ _ hi, ite_eq_left (h _)]
  exact (CategoryTheory.HorizontalBar.SimplexMap.id_at (by omega)).symm

lemma homotopyWord_one (t : CategoryTheory.HorizontalBar.SimplexMap 1 n) (h : ∀ i, t i = 1) :
    homotopyWord t = (mergeAll (n+2)).seq (includeWord n) := by
  apply inner
  intro i hi
  rw [homotopyWord_eval _ _ hi, h, ite_eq_right (by decide)]
  change _ = mergeAll _ (includeWord n _)
  rw [includeWord_eval _ hi, (mergeAll _).last]

lemma orientedCut_adjoinEndpoints_eval (d) (f : CategoryTheory.HorizontalBar.SimplexMap n m) (i)
    (hi : i ≤ m) :
    orientedCut d (adjoinEndpoints f).toSimplexMap (i+1) = orientedCut d f i + 1 := by
  cases d
  · exact adjoinEndpoints_eval _ _ hi
  · change n+2 - adjoinEndpoints f (m+2-(i+1)) = n - f (m-i) + 1
    rw [show m+2-(i+1) = m-i+1 from by omega, adjoinEndpoints_eval _ _ (by omega)]
    have := f.le (m-i)
    omega

lemma orientedCut_activeMap_first (d) (f : CategoryTheory.HorizontalBar.ActiveMap n m) :
    orientedCut d f.toSimplexMap 0 = 0 := by
  cases d
  · exact f.first
  · exact f.rev.first

lemma orientedCut_activeMap_last (d) (f : CategoryTheory.HorizontalBar.ActiveMap n m) :
    orientedCut d f.toSimplexMap m = n := by
  cases d
  · exact f.last
  · exact f.rev.last

def atOmittedVertex (s : Slot) := decide (hi s = 3)

def vertexTile (b : Bool) (n : ℕ) : Tile where
  vertices := live b
  width s := if hi s ∈ live b then n else 0

lemma vertexTile_zero (b s) : (vertexTile b 0).width s = 0 := by simp [vertexTile]

def vertexTileMap (b : Bool) (f : CategoryTheory.HorizontalBar.SimplexMap n m) :
    TileMap (vertexTile b n) (vertexTile b m) where
  rowMap s := if hi s ∈ live b then orientedCut (atOmittedVertex s) f else truncateRow 0
  vertices_mono := le_rfl
  admissible s := by
    simp only [vertexTile]
    split
    · next h => exact orientedCut_admissibleRowMap _ _ (low_live ..) h
    · exact truncateRow_admissibleRowMap _

lemma vertexTileMap_id (b n) :
    vertexTileMap b (.id n) = .id _ := by
  apply TileMap.ext
  intro s
  simp only [vertexTileMap, TileMap.id, vertexTile]
  split
  · exact orientedCut_id ..
  · rfl

lemma vertexTileMap_seq (b) (f : CategoryTheory.HorizontalBar.SimplexMap n m)
    (g : CategoryTheory.HorizontalBar.SimplexMap m k) :
    (vertexTileMap b f).seq (vertexTileMap b g) = vertexTileMap b (f.seq g) := by
  apply TileMap.ext
  intro s
  simp only [vertexTileMap, TileMap.seq]
  split
  · exact orientedCut_seq ..
  · exact truncateRow_self _

def restore (n) : TileMap (vertexTile false n) (vertexTile true n) where
  rowMap s := truncateRow ((vertexTile false n).width s)
  vertices_mono := fun _ _ => trivial
  admissible s := by
    simp only [vertexTile, ite_eq_left (show hi s ∈ live true from trivial)]
    split
    · exact truncateRow_admissibleRowMap _
    · rw [truncateRow_zero]
      exact zeroMap_admissibleRowMap _

lemma vertexTileMap_restore (f : CategoryTheory.HorizontalBar.SimplexMap n m) :
    (vertexTileMap false f).seq (restore m) = (restore n).seq (vertexTileMap true f) := by
  apply TileMap.ext
  intro s
  change (vertexTileMap false f).rowMap s ∘ truncateRow _ = _
  rw [comp_truncateRow ((vertexTileMap false f).admissible s)]
  simp only [vertexTileMap, TileMap.seq, restore, vertexTile, ite_eq_left (show hi s ∈
        live true from trivial)]
  split
  · exact (truncateRow_comp (orientedCut_admissibleRowMap _ _ trivial trivial)).symm
  · rw [truncateRow_zero]; rfl

/-! ## Ringlet columns -/

def boundaryTile (b : Bool) (n : ℕ) : Tile where
  vertices := ∅
  width s := if hi s ∈ live b then n+2 else 1

def boundaryTileMap (b : Bool) (w : CategoryTheory.HorizontalBar.ActiveMap (n+2) (m+2)) :
    TileMap (boundaryTile b n) (boundaryTile b m) where
  rowMap s := if hi s ∈ live b then orientedCut (atOmittedVertex s) w.toSimplexMap else truncateRow 1
  vertices_mono := le_rfl
  admissible s := by
    simp only [boundaryTile]
    split
    · exact orientedCut_active ..
    · exact truncateRow_admissibleRowMap _

lemma boundaryTileMap_seq (b) (v : CategoryTheory.HorizontalBar.ActiveMap (n+2) (m+2))
    (w : CategoryTheory.HorizontalBar.ActiveMap (m+2) (k+2)) :
    (boundaryTileMap b v).seq (boundaryTileMap b w) = boundaryTileMap b (v.seq w) := by
  apply TileMap.ext
  intro s
  simp only [TileMap.seq, boundaryTileMap]
  split
  · exact orientedCut_activeMap_seq ..
  · exact truncateRow_self _

lemma boundaryTileMap_id (b n) :
    boundaryTileMap b (.id (n+2)) = .id _ := by
  apply TileMap.ext
  intro s
  simp only [boundaryTileMap, TileMap.id, boundaryTile]
  split
  · exact orientedCut_id ..
  · rfl

def incidenceTileMap (b : Bool) (n) : TileMap (boundaryTile b n) (vertexTile b n) where
  rowMap s i := truncateRow ((vertexTile b n).width s) i + 1
  vertices_mono := Set.empty_subset _
  admissible s := {
    mono := fun _ _ h => Nat.succ_le_succ (min_le_min le_rfl h)
    le i := by dsimp [vertexTile, boundaryTile, truncateRow]; split <;> omega
    top i h := by dsimp [truncateRow]; omega
    start h := (h (low_live ..)).elim
    finish h := by
      change hi s ∉ live b at h
      simp [vertexTile, boundaryTile, truncateRow, h]
  }

lemma incidenceTileMap_seq (b) (f : CategoryTheory.HorizontalBar.SimplexMap n m) :
    (incidenceTileMap b n).seq (vertexTileMap b f) =
    (boundaryTileMap b (adjoinEndpoints f)).seq (incidenceTileMap b m) := by
  apply TileMap.ext
  intro s
  simp only [TileMap.seq, incidenceTileMap, vertexTileMap, boundaryTileMap, vertexTile]
  funext i
  rw [Function.comp_apply, Function.comp_apply]
  split
  · rw [orientedCut_adjoinEndpoints_eval _ _ (truncateRow m i) (min_le_left ..)]
    have d := orientedCut_admissibleRowMap (atOmittedVertex s) f trivial trivial
    exact congrArg Nat.succ (congrFun
      ((truncateRow_comp d).trans (comp_truncateRow d).symm) i)
  · simp [truncateRow]

/-- Sweeping across the slots. -/
def slotTile : Tile where
  vertices := ∅
  width _ := 1

def mergeBoundary (b n) : TileMap (boundaryTile b n) slotTile where
  rowMap s := if hi s ∈ live b then orientedCut (atOmittedVertex s) (mergeAll (n+2)).toSimplexMap else truncateRow 1
  vertices_mono := le_rfl
  admissible s := by
    simp only [boundaryTile, slotTile]
    split
    · exact orientedCut_active ..
    · exact truncateRow_admissibleRowMap _

lemma slotTile_unique {x} (f g : TileMap x slotTile) : f = g := by
  apply TileMap.ext
  intro s
  have val (p : TileMap x slotTile) (i) :
      p.rowMap s i = if i = 0 then 0 else x.width s := by
    have a := p.admissible s
    split
    · subst i; exact a.start (by simp [slotTile])
    · rw [a.top i (by change 1 ≤ _; omega), a.finish (by simp [slotTile])]
  funext i
  rw [val, val]

def includeSlot (b n) : TileMap slotTile (boundaryTile b n) where
  rowMap s := if hi s ∈ live b then orientedCut (atOmittedVertex s) (includeWord n).toSimplexMap else truncateRow 1
  vertices_mono := le_rfl
  admissible s := by
    simp only [boundaryTile, slotTile]
    split
    · exact orientedCut_active ..
    · exact truncateRow_admissibleRowMap _

lemma includeSlot_seq (b) (f : CategoryTheory.HorizontalBar.SimplexMap n m) :
    (includeSlot b n).seq (boundaryTileMap b (adjoinEndpoints f)) = includeSlot b m := by
  apply TileMap.ext
  intro s
  simp only [TileMap.seq, includeSlot, boundaryTileMap]
  split
  · rw [orientedCut_activeMap_seq, includeWord_seq]
  · exact truncateRow_self _

/-- Column homotopy between identity and contraction. -/
def homotopyMap (b) (t : CategoryTheory.HorizontalBar.SimplexMap 1 n) :
    TileMap (boundaryTile b n) (boundaryTile b n) :=
  boundaryTileMap b (homotopyWord t)

lemma homotopyMap_seq (b) (t : CategoryTheory.HorizontalBar.SimplexMap 1 n)
    (f : CategoryTheory.HorizontalBar.SimplexMap n m) :
    (homotopyMap b t).seq (boundaryTileMap b (adjoinEndpoints f)) =
      (boundaryTileMap b (adjoinEndpoints f)).seq (homotopyMap b (t.seq f)) := by
  rw [homotopyMap, homotopyMap, boundaryTileMap_seq, boundaryTileMap_seq, homotopyWord_seq]

lemma homotopyMap_zero (b) (t : CategoryTheory.HorizontalBar.SimplexMap 1 n) (h : ∀ i, t i = 0) :
    homotopyMap b t = .id _ := by
  rw [homotopyMap, homotopyWord_zero t h, boundaryTileMap_id]

lemma homotopyMap_one (b) (t : CategoryTheory.HorizontalBar.SimplexMap 1 n) (h : ∀ i, t i = 1) :
    homotopyMap b t = (mergeBoundary b n).seq (includeSlot b n) := by
  rw [homotopyMap, homotopyWord_one t h]
  apply TileMap.ext
  intro s
  simp only [TileMap.seq, mergeBoundary, includeSlot, boundaryTileMap]
  split
  · rw [orientedCut_activeMap_seq]
  · exact (truncateRow_self _).symm

def middleTile (b : Bool) (n : ℕ) : Tile where
  vertices := ∅
  width := (vertexTile b n).width

lemma middleWidth_lt_boundaryWidth (b n s) :
    1 + (middleTile b n).width s ≤ (boundaryTile b n).width s := by
  simp only [middleTile, vertexTile, boundaryTile]
  split <;> omega

def middleTileLeft (b n) : TileMap (middleTile b n) (boundaryTile b n) where
  rowMap s := restrictInterval 1 ((middleTile b n).width s)
  vertices_mono := le_rfl
  admissible s := restrictInterval_admissibleRowMap (middleWidth_lt_boundaryWidth b n s)

def middleTileRight (b n) : TileMap (middleTile b n) (vertexTile b n) where
  rowMap s := truncateRow ((middleTile b n).width s)
  vertices_mono := Set.empty_subset _
  admissible _ := truncateRow_admissibleRowMap _

lemma middleTile_incidenceTileMap (b n) :
    (middleTileLeft b n).seq (incidenceTileMap b n) = middleTileRight b n := by
  apply TileMap.ext
  intro s
  funext i
  change restrictInterval 1 ((vertexTile b n).width s) (truncateRow _ i + 1) =
    truncateRow ((vertexTile b n).width s) i
  unfold restrictInterval truncateRow
  omega

/-- Low-endpoint letter keeps position zero and high-endpoint letter (position one) slides. -/
def slide (n j : ℕ) := if j = 0 then 0 else n+j

lemma slide_inj (n) : Function.Injective (slide n) := by
  intro i j
  unfold slide
  split <;> split <;> omega

lemma slide_lt {b j s} (n) (hj : j < (boundaryTile b 0).width s) :
    slide n j < (boundaryTile b n).width s := by
  simp only [boundaryTile] at *
  unfold slide
  by_cases h : hi s ∈ live b
  · rw [ite_eq_left h] at hj ⊢
    split <;> omega
  · rw [ite_eq_right h] at hj ⊢
    split <;> omega

lemma slide_or_middle (b n s j) (hj : j < (boundaryTile b n).width s) :
    (∃ k < (boundaryTile b 0).width s, slide n k = j) ↔
      ¬ (1 ≤ j ∧ j < 1 + (middleTile b n).width s) := by
  simp only [boundaryTile, middleTile, vertexTile, slide] at *
  by_cases h : hi s ∈ live b <;> [simp only [ite_eq_left h] at hj ⊢; simp only [ite_eq_right h] at hj ⊢]
  · constructor
    · rintro ⟨_, _, rfl⟩; split <;> omega
    · intro h
      by_cases ej : j = 0
      · exact ⟨0, by omega, ej.symm⟩
      · exact ⟨1, by omega, by rw [ite_eq_right (by decide)]; omega⟩
  · constructor
    · intro _; omega
    · intro _
      exact ⟨0, by omega, by rw [ite_eq_left rfl]; omega⟩

lemma boundaryTileMap_slide (b) (f : CategoryTheory.HorizontalBar.SimplexMap 0 n) (s j)
    (hj : j < (boundaryTile b 0).width s) :
    (boundaryTileMap b (adjoinEndpoints f)).rowMap s (slide n j) = j ∧
    (boundaryTileMap b (adjoinEndpoints f)).rowMap s (slide n j + 1) = j+1 := by
  have van (i) : orientedCut (atOmittedVertex s) f i = 0 :=
    Nat.eq_zero_of_le_zero ((turn (atOmittedVertex s) f).le i)
  simp only [boundaryTile] at hj
  simp only [boundaryTileMap]
  by_cases h : hi s ∈ live b <;> [simp only [ite_eq_left h] at hj ⊢; simp only [ite_eq_right h] at hj ⊢]
  · have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl
    · rw [slide, ite_eq_left rfl, orientedCut_activeMap_first,
          orientedCut_adjoinEndpoints_eval _ _ _ (Nat.zero_le _), van]
      exact ⟨rfl, rfl⟩
    · rw [slide, ite_eq_right (by decide), orientedCut_activeMap_last,
          orientedCut_adjoinEndpoints_eval _ _ _ le_rfl, van]
      exact ⟨rfl, rfl⟩
  · have : j = 0 := by omega
    subst j
    exact ⟨rfl, rfl⟩

end HorizontalDescent.IncidenceBars

end

end OAI.Geometry.ExoticSphere
