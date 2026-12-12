import OAI.CategoryTheory.HorizontalBar.Composition
import OAI.Geometry.ExoticSphere.HorizontalDescent.IncidenceTiles
import OAI.Geometry.ExoticSphere.HorizontalDescent.VertexBimodules

/-!
The restoration diagram partitions its slots into three ranges. A second bar direction allows
simultaneous composition along disjoint bands.
-/

/-! ## Sew in presence of a second set of seams -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace HorizontalDescent.TileDiagram
open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho
open OAI.CategoryTheory.DG.SimplicialTotal OAI.CategoryTheory.HorizontalBar.Realization
  OAI.CategoryTheory.HorizontalBar.BimoduleClass

attribute [local irreducible] functor
local notation "ice" => Functor.const CategoryTheory.HorizontalBar.SimplexOp
local notation "O" => CategoryTheory.HorizontalBar.simplex 0

open Incidence

open RowMap

structure DoubleBarLayout (L R S T : Band) (z : ℕ → ℕ → ℕ → ℕ → Tile) : Prop where
  barLayout (m) : BarLayout L R S (z m)
  along (n l r) : BarDirection T (z · n l r)

variable {L R S T : Band}
variable {z : ℕ → ℕ → ℕ → ℕ → Tile}

namespace DoubleBarLayout

variable (W : DoubleBarLayout L R S T z)

include W in
lemma back (n) : BarLayout L R T (z · n) where
  bimoduleLayout m := (W.barLayout m).bimoduleLayout n
  along := W.along n

lemma actsOnBand {i j : ℕ} (l r) (f : CategoryTheory.HorizontalBar.SimplexMap i j) :
    BandLayoutMap S (fun n => (W.along n l r).move f) :=
  bandLayoutMap_inducesRowMap (fun m => ((W.barLayout m).along l r).toBandLayout)
    (fun n => (W.along n l r).toBandLayout) f
    (fun n => (W.along n l r).inducesRowMap _)

/-- Simultaneous motion, S then T. -/
def respectsSplit {i j} (l r) (f : CategoryTheory.HorizontalBar.SimplexMap i j) :
    TileMap (z i i l r) (z j j l r) :=
  (((W.barLayout i).along l r).move f).seq ((W.along j l r).move f)

variable {i j : ℕ}

lemma disjoint (W : DoubleBarLayout L R S T z) : Disjoint S.slots T.slots :=
  bandLayout_apart (fun m => ((W.barLayout m).along 0 0).toBandLayout)
    (fun n => (W.along n 0 0).toBandLayout)

lemma seam (l r) (f : CategoryTheory.HorizontalBar.SimplexMap i j) {s} (h : s ∈ S.slots) :
    (W.respectsSplit l r f).rowMap s = orientedCut S.isUpper f := by
  dsimp only [respectsSplit, TileMap.seq]
  rw [((W.along j l r).inducesRowMap f).offBand (Set.disjoint_left.mp W.disjoint h),
    comp_truncateRow ((((W.barLayout i).along l r).move f).admissible s)]
  exact (((W.barLayout i).along l r).inducesRowMap f).onBand h

lemma extra (l r) (f : CategoryTheory.HorizontalBar.SimplexMap i j) {s} (h : s ∈ T.slots) :
    (W.respectsSplit l r f).rowMap s = orientedCut T.isUpper f := by
  have k := Set.disjoint_left.mp W.disjoint.symm h
  dsimp only [respectsSplit, TileMap.seq]
  rw [(((W.barLayout i).along l r).inducesRowMap f).offBand k,
      ((W.barLayout i).along l r).offBand i j k,
    truncateRow_comp (((W.along j l r).move f).admissible s)]
  exact ((W.along j l r).inducesRowMap f).onBand h

lemma elsewhere (l r) (f : CategoryTheory.HorizontalBar.SimplexMap i j) {s} (h : s ∉ S.slots)
    (k : s ∉ T.slots) :
    (W.respectsSplit l r f).rowMap s = truncateRow ((z i i l r).width s) := by
  dsimp only [respectsSplit, TileMap.seq]
  rw [((W.along j l r).inducesRowMap f).offBand k, comp_truncateRow
      ((((W.barLayout i).along l r).move f).admissible s)]
  exact (((W.barLayout i).along l r).inducesRowMap f).offBand h

end DoubleBarLayout

structure TotalEvaluation where
  evaluation : Evaluation
  admissible : ∀ t, evaluation.Admissible t

namespace TotalEvaluation

variable (p : TotalEvaluation)

abbrev bimodule {x : ℕ → ℕ → Tile} (U : BimoduleLayout L R x) :=
  p.evaluation.bimodule U (fun _ _ => p.admissible _)

abbrev simplicialBimodule {w : ℕ → ℕ → ℕ → Tile} (U : BarLayout L R S w) :=
  p.evaluation.simplicialBimodule U (fun _ _ _ => p.admissible _)

structure BarMaps {w : ℕ → ℕ → ℕ → Tile} (U : BarLayout L R S w) where
  map {i j : CategoryTheory.HorizontalBar.SimplexOp} (f : i ⟶ j) :
    (p.simplicialBimodule U).obj i ⟶ (p.simplicialBimodule U).obj j
  map_id (i) : map (𝟙 i) = 𝟙 _
  map_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) : map (f ≫ g) = map f ≫ map g
  run_map {i j} (f : CategoryTheory.HorizontalBar.SimplexMap i j) (l r) :
    (map f.toHom).app l r =
      p.evaluation.run ((U.along l r).move f) (p.admissible _)

section
variable {w : ℕ → ℕ → ℕ → Tile}

def barMaps (U : BarLayout L R S w) : p.BarMaps U where
  __ := p.simplicialBimodule U
  run_map _ _ _ := p.evaluation.simplicialBimodule_map ..

variable {p}

def BarMaps.act {U : BarLayout L R S w} (h : p.BarMaps U) :
    SimplicialBimodule (p.evaluation.algebra L) (p.evaluation.algebra R) where
  obj := (p.simplicialBimodule U).obj
  __ := h

end

variable (W : DoubleBarLayout L R S T z)

def bisimplicialBar : BisimplicialBimodule (p.evaluation.algebra L) (p.evaluation.algebra R) where
  obj i := p.simplicialBimodule (W.barLayout i.unop.len)
  map f := CategoryTheory.HorizontalBar.simplicialMap (fun n => (p.simplicialBimodule (W.back n)).map f) (fun g => by
    apply CategoryTheory.HorizontalBar.Bimodule.HomOver.ext
    intro l r
    rw [CategoryTheory.HorizontalBar.Bimodule.comp_app,
        CategoryTheory.HorizontalBar.Bimodule.comp_app]
    rw [←CategoryTheory.HorizontalBar.SimplexMap.toHom_of f]
    rw [p.evaluation.simplicialBimodule_map, p.evaluation.simplicialBimodule_map,
        p.evaluation.simplicialBimodule_map, p.evaluation.simplicialBimodule_map]
    exact (W.actsOnBand l r (CategoryTheory.HorizontalBar.SimplexMap.ofToHom f)).run p.evaluation
      ((W.barLayout _).along l r).toBandLayout ((W.barLayout _).along l r).toBandLayout
      (((W.barLayout _).along l r).inducesRowMap g) (((W.barLayout _).along l r).inducesRowMap g) _)
  map_id i := NatTrans.ext <| funext fun n =>
    (p.simplicialBimodule (W.back _)).map_id i
  map_comp f g := NatTrans.ext <| funext fun n =>
    (p.simplicialBimodule (W.back _)).map_comp f g

abbrev diagonalBar := CategoryTheory.HorizontalBar.Realization.diagonal (p.bisimplicialBar W).flip

lemma diagonalBar_map {i j} (f : CategoryTheory.HorizontalBar.SimplexMap i j) (l r) :
    ((p.diagonalBar W).map f.toHom).app l r =
      p.evaluation.run (W.respectsSplit l r f) (p.admissible _) := by
  change (((p.simplicialBimodule (W.barLayout i)).map f.toHom) ≫
      ((p.simplicialBimodule (W.back j)).map f.toHom)).app l r = _
  rw [CategoryTheory.HorizontalBar.Bimodule.comp_app, p.evaluation.simplicialBimodule_map,
      p.evaluation.simplicialBimodule_map]
  exact p.evaluation.run_seq ..

lemma diagonalBar_inducesRowMap {D : Band}
    (s : S.isUpper = D.isUpper) (t : T.isUpper = D.isUpper) (u : S.slots ∪ T.slots = D.slots)
    {i j} (l r) (f : CategoryTheory.HorizontalBar.SimplexMap i j) :
    InducesRowMap D (fun n => z n n l r) f (W.respectsSplit l r f) where
  onBand h := by
    rw [←u] at h
    rcases h with h | h
    · rw [W.seam l r f h, s]
    · rw [W.extra l r f h, t]
  offBand h := by
    rw [←u] at h
    exact W.elsewhere l r f (fun hs => h (.inl hs)) (fun ht => h (.inr ht))

def diagonal {D : Band} (U : BarLayout L R D (fun n => z n n))
    (s : S.isUpper = D.isUpper) (t : T.isUpper = D.isUpper) (u : S.slots ∪ T.slots = D.slots) :
    p.BarMaps U where
  __ := p.diagonalBar W
  run_map f l r := by
    rw [p.diagonalBar_map,
      (diagonalBar_inducesRowMap W s t u l r f).unique ((U.along l r).inducesRowMap f)]

end TotalEvaluation

variable {x : ℕ → ℕ → Tile} {y : ℕ → ℕ → ℕ → Tile}

structure DoubleBarCut (L R S T : Band)
    (x : ℕ → ℕ → Tile) (y : ℕ → ℕ → ℕ → Tile)
    (z : ℕ → ℕ → ℕ → ℕ → Tile) : Prop extends DoubleBarLayout L R S T z where
  left : BimoduleLayout L S x
  right : BarLayout S.flip R T y
  cuts (m) : CutsAlong S (z m) x (y m)

variable (W : DoubleBarCut L R S T x y z)

namespace DoubleBarCut

lemma respectsRowSplit {a b} (f : CategoryTheory.HorizontalBar.SimplexMap a b) (l r) {n i j}
    (e : i+j = n) :
    RespectsSplit S.isUpper ((W.along n l r).move f) (.id (x l i))
      ((W.right.along j r).move f) := by
  intro s
  dsimp only [TileMap.id]
  by_cases h : s ∈ T.slots
  · have q := ((W.right.along j r).move f).admissible s
    rw [((W.right.along j r).inducesRowMap f).onBand h] at q
    rw [((W.along n l r).inducesRowMap f).onBand h,
      ((W.right.along j r).inducesRowMap f).onBand h,
      edge_rest (W.along n l r).toBandLayout (W.right.along j r).toBandLayout
        (W.cuts a l r e).flip h]
    exact RespectsRowSplit.single' _ q
  · rw [((W.along n l r).inducesRowMap f).offBand h,
      ((W.right.along j r).inducesRowMap f).offBand h, (W.right.along j r).offBand b a h]
    exact RespectsRowSplit.rest _ ((W.cuts a l r e).width s)

include W in
lemma split (m) : TileSplit S.isUpper (z m 0 0 0) (x 0 0) (y m 0 0) :=
  W.cuts m 0 0 rfl

end DoubleBarCut

namespace TotalEvaluation

variable (p : TotalEvaluation)
variable (V : DoubleBarCut L R S T x y z)
local notation "track" => V.toDoubleBarLayout

variable (h : p.BarMaps V.right)

def barFamily :
    CategoryTheory.HorizontalBar.BarFamily ((ice).obj (p.bimodule V.left)) h.act
      (p.bisimplicialBar track) where
  presentation m := p.evaluation.barPresentation V.left (V.right.bimoduleLayout m.unop.len) (V.barLayout _)
    (V.cuts _) (fun _ _ => p.admissible _) (fun _ _ => p.admissible _) (fun _ _ _ => p.admissible _)
  preservesCuts := by
    intro a b f n l r i j e
    rw [←CategoryTheory.HorizontalBar.SimplexMap.toHom_of f]
    change ((p.simplicialBimodule ((track).back n)).map _).app l r ≫
      p.evaluation.splitMap (V.cuts _ l r e) _ =
      p.evaluation.splitMap (V.cuts _ l r e) _ ≫ ((𝟙 _) ⊗ₘ (h.map _).app j r)
    rw [p.evaluation.simplicialBimodule_map, h.run_map,
      p.evaluation.splitMap_natural (V.cuts _ l r e) _ _ _ _ _
        (V.respectsRowSplit (CategoryTheory.HorizontalBar.SimplexMap.ofToHom f) l r e), p.evaluation.run_id]

def rightInclusion :
    row h.act 0 0 ⟶ row ((p.bisimplicialBar track).flip.obj O) 0 0 :=
  CategoryTheory.HorizontalBar.simplicialMap (fun m => p.evaluation.run (V.split m).includeRight
      (p.admissible _))
    (fun {i j} f => by
      change (h.map f.toHom).app 0 0 ≫ _ = _ ≫ ((p.simplicialBimodule ((track).back 0)).map
          f.toHom).app 0 0
      rw [h.run_map, p.evaluation.simplicialBimodule_map, p.evaluation.run_seq,
          p.evaluation.run_seq,
        RespectsSplit.right (V.split i) (V.split j) (V.respectsRowSplit f 0 0 rfl)])

def viaRight :
    row h.act 0 0 ⟶ row (p.diagonalBar track) 0 0 :=
  p.rightInclusion V h ≫ CategoryTheory.HorizontalBar.DiagonalComposition.includeColumn _

lemma viaRight_app (n : ℕ) :
    (p.viaRight V h).app (CategoryTheory.HorizontalBar.simplex n) =
      p.evaluation.run ((V.split n).includeRight.seq (((V.barLayout n).along 0 0).move
        (CategoryTheory.HorizontalBar.SimplexMap.ofToHom (degeneracy (CategoryTheory.HorizontalBar.simplex n))))) (p.admissible _) := by
  rw [←p.evaluation.run_seq]
  rfl

lemma viaRight_zero :
    (p.viaRight V h).app O = p.evaluation.run (V.split 0).includeRight (p.admissible _) := by
  change _ ≫ ((Diagonal.includeFirstRow (p.bisimplicialBar track).flip).app O).app 0 0 = _
  rw [Diagonal.includeFirstRow_O]
  exact comp_id _

lemma isComposite [CategoryTheory.HorizontalBar.HasUniversalBars] :
    CategoryTheory.HorizontalBar.IsComposite (ofBimodule (p.bimodule V.left))
      (ofBimodule (realizeBimodule h.act))
      (ofBimodule (realizeBimodule (p.diagonalBar track)))
      (ho (p.evaluation.run (V.split 0).includeLeft (p.admissible _) ≫
            includeZero (row (p.diagonalBar track) 0 0)))
      (ho (functor.map (p.viaRight V h))) :=
  CategoryTheory.HorizontalBar.DiagonalComposition.isComposite (p.barFamily V h) _
    (p.rightInclusion V h)
    (p.evaluation.left_comp_split (V.split 0) (p.admissible _))
    (fun _ => p.evaluation.right_comp_split (V.split _) (p.admissible _))

end TotalEvaluation

end HorizontalDescent.TileDiagram

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace HorizontalDescent.SlotPartition

open TileDiagram TileDiagram.RowMap Incidence
open IncidenceBars (vertexTile vertexTileMap atOmittedVertex restore)
open SlotAction (live)

def lowerVertices : Set Seam := {i | i.val < 3}

def upperVertices : Set Seam := {i | 3 < i.val}

inductive SlotType
  | central | cross | upper
deriving DecidableEq

def slotType (s : Slot) : SlotType :=
  if hi s = 3 then .central else if (lo s).val < 3 then .cross else .upper

def centralSlots : Set Slot := {s | slotType s = .central}

def crossSlots : Set Slot := {s | slotType s = .cross}

def upperSlots : Set Slot := {s | slotType s = .upper}

lemma centralSlot_iff (s : Slot) : slotType s = .central ↔ hi s = 3 := by
  unfold slotType
  split_ifs with h <;> simp [h]

lemma above : ∀ s, 3 ≤ (hi s).val := by decide

lemma never : ∀ s, lo s ≠ 3 := by decide

lemma centralSlots_iff (s : Slot) : s ∈ centralSlots ↔ Incident 3 s :=
  (centralSlot_iff s).trans ⟨Or.inr, fun h => h.resolve_left (never s)⟩

lemma centralSlot_lo : ∀ s, slotType s = .central → (lo s).val < 3 := by decide

lemma crossSlot_lo : ∀ s, slotType s = .cross → (lo s).val < 3 := by decide

lemma crossSlot_hi : ∀ s, slotType s = .cross → 3 < (hi s).val := by decide

lemma upperSlot_lo : ∀ s, slotType s = .upper → 3 < (lo s).val := by decide

lemma upperSlot_hi : ∀ s, slotType s = .upper → 3 < (hi s).val := by decide

lemma lowerVertices_sub (i) (h : i ∈ lowerVertices) : i ∈ live false :=
  Fin.ne_of_lt h

lemma upperVertices_sub (i) (h : i ∈ upperVertices) : i ∈ live false :=
  Fin.ne_of_gt h

lemma partialVertices_sub : lowerVertices ∪ upperVertices = live false :=
  Set.ext fun i => by
    change (i.val < 3 ∨ 3 < i.val) ↔ i ≠ 3
    exact (show i < 3 ∨ 3 < i ↔ i ≠ 3 from
      ⟨Or.rec (ne_of_lt) (ne_of_gt), lt_or_gt_of_ne⟩)

def centralBand := Band.side centralSlots true

def crossBand := Band.side crossSlots false

def upperBand := Band.side upperSlots false

def noncentralBand := Band.side {s | slotType s ≠ .central} false

def emptyBand := Band.side ∅ false

lemma union_eq_noncentralSlots : crossBand.slots ∪ upperBand.slots = noncentralBand.slots :=
  Set.ext fun s => by
  change (slotType s = .cross ∨ slotType s = .upper) ↔ slotType s ≠ .central
  cases slotType s <;> decide

lemma centralPartition : VertexPartition 3 emptyBand centralBand where
  union := (Set.empty_union _).trans (Set.ext centralSlots_iff)
  disj := Set.empty_disjoint _
  left := fun h => h.elim
  right := (centralSlot_iff _).mp

def row (k : SlotType) (i j l : ℕ) : ℕ :=
  match k with
  | .central => i
  | .cross => j
  | .upper => l

def tileWithWidths (U : Set Seam) (i j k : ℕ) : Tile :=
  ⟨U, fun s => row (slotType s) i j k⟩

def lowerTile (l r : ℕ) := tileWithWidths lowerVertices l r 0

def upperTile (m l _r : ℕ) := tileWithWidths upperVertices 0 l m

def partialTile (m n l _r : ℕ) := tileWithWidths (live false) l n m

def partialDiagonal (m) := partialTile m m

def fullTile (m n _l _r : ℕ) := tileWithWidths (live true) n m m

lemma actionLayout_emptyBand (x) : ActionLayout emptyBand (fun _ => x) where
  vertices _ _ := rfl
  onBand := fun _ _ h => h.elim
  offBand _ _ _ _ := rfl
  near _ _ h := h.elim

private lemma centralLayout (U) (j k) (D : Band) (e : D.slots = centralBand.slots) :
    BandLayout D (fun i => tileWithWidths U i j k) where
  vertices _ _ := rfl
  onBand i {s} h := by
    rw [e] at h; change slotType s = .central at h
    change row (slotType s) i j k = _
    revert h; cases slotType s <;> (intro h; first | rfl | contradiction)
  offBand m n {s} h := by
    rw [e] at h; change ¬ (slotType s = .central) at h
    change row (slotType s) m j k = row (slotType s) n j k
    revert h; cases slotType s <;> (intro h; first | rfl | exfalso; revert h; decide)

private lemma crossLayout (U) (i k) (D : Band) (e : D.slots = crossBand.slots) :
    BandLayout D (fun j => tileWithWidths U i j k) where
  vertices _ _ := rfl
  onBand j {s} h := by
    rw [e] at h; change slotType s = .cross at h
    change row (slotType s) i j k = _
    revert h; cases slotType s <;> (intro h; first | rfl | contradiction)
  offBand m n {s} h := by
    rw [e] at h; change ¬ (slotType s = .cross) at h
    change row (slotType s) i m k = row (slotType s) i n k
    revert h; cases slotType s <;> (intro h; first | rfl | exfalso; revert h; decide)

private lemma upperLayout (U) (i j) (D : Band) (e : D.slots = upperBand.slots) :
    BandLayout D (fun k => tileWithWidths U i j k) where
  vertices _ _ := rfl
  onBand k {s} h := by
    rw [e] at h; change slotType s = .upper at h
    change row (slotType s) i j k = _
    revert h; cases slotType s <;> (intro h; first | rfl | contradiction)
  offBand m n {s} h := by
    rw [e] at h; change ¬ (slotType s = .upper) at h
    change row (slotType s) i j m = row (slotType s) i j n
    revert h; cases slotType s <;> (intro h; first | rfl | exfalso; revert h; decide)

private lemma noncentralLayout (U) (i) (D : Band) (e : D.slots = noncentralBand.slots) :
    BandLayout D (fun j => tileWithWidths U i j j) where
  vertices _ _ := rfl
  onBand j {s} h := by
    rw [e] at h; change slotType s ≠ .central at h
    change row (slotType s) i j j = _
    revert h; cases slotType s <;> (intro h; first | rfl | contradiction)
  offBand m n {s} h := by
    rw [e] at h; change ¬ (slotType s ≠ .central) at h
    change row (slotType s) i m m = row (slotType s) i n n
    revert h; cases slotType s <;> (intro h; first | rfl | exfalso; revert h; decide)

lemma lowerBimoduleLayout : BimoduleLayout centralBand.flip crossBand lowerTile where
  left _ := ⟨centralLayout _ _ _ _ rfl, fun _ => centralSlot_lo _⟩
  right _ := ⟨crossLayout _ _ _ _ rfl, fun _ => crossSlot_lo _⟩

lemma upperBarLayout : BarLayout crossBand.flip emptyBand upperBand upperTile where
  bimoduleLayout _ := ⟨fun _ => ⟨crossLayout _ _ _ _ rfl, fun _ => crossSlot_hi _⟩, fun _ => actionLayout_emptyBand _⟩

  along _ _ := ⟨upperLayout _ _ _ _ rfl,
    fun _ _ h => ⟨upperSlot_lo _ h, upperSlot_hi _ h⟩⟩

lemma extra_live {s} (h : slotType s ≠ .central) :
    lo s ∈ live false ∧ hi s ∈ live false :=
  ⟨never s, fun k => h ((centralSlot_iff s).mpr k)⟩

lemma partialBimoduleLayout (m n) :
    BimoduleLayout centralBand.flip emptyBand (partialTile m n) where
  left _ := ⟨centralLayout _ _ _ _ rfl, fun _ _ _ => never _⟩
  right _ := actionLayout_emptyBand _

lemma partialBarLayout : BarLayout centralBand.flip emptyBand noncentralBand partialDiagonal where
  bimoduleLayout _ := partialBimoduleLayout _ _
  along _ _ := ⟨noncentralLayout _ _ _ rfl, fun _ => extra_live⟩

lemma partialComposition :
    DoubleBarCut centralBand.flip emptyBand crossBand upperBand lowerTile upperTile
      partialTile where
  left := lowerBimoduleLayout
  right := upperBarLayout
  barLayout m := ⟨partialBimoduleLayout m, fun _ _ => ⟨crossLayout _ _ _ _ rfl, fun _ _ h =>
    ⟨never _, upperVertices_sub _ (crossSlot_hi _ h)⟩⟩⟩
  along _ _ _ := ⟨upperLayout _ _ _ _ rfl,
    fun _ _ h => ⟨never _, upperVertices_sub _ (upperSlot_hi _ h)⟩⟩
  cuts m l r {i j n} e := {
    vertices := partialVertices_sub
    disj := Set.disjoint_left.mpr (fun x h k =>
      (not_lt_of_gt (show 3 < x.val from k)) h)
    width s := by
      change row (slotType s) l i 0 + row (slotType s) 0 j m = row (slotType s) l n m
      cases slotType s <;> simp [row, e] }

lemma centralPartition_width (l i s) :
    (centralPartition.tile l i).width s = row (slotType s) i 0 0 := by
  rw [VertexPartition.width, emptyBand.only_offBand l (show s ∉
        emptyBand.slots from fun h => h.elim), zero_add]
  cases e : slotType s with
  | central => exact centralBand.only_onBand _ e
  | cross | upper => exact centralBand.only_offBand _ (by change slotType s ≠ .central; rw [e]; decide)

lemma fullComposition :
    DoubleBarCut emptyBand emptyBand centralBand noncentralBand centralPartition.tile
      partialDiagonal fullTile where
  left := centralPartition.bimoduleLayout
  right := partialBarLayout
  barLayout _ := ⟨fun _ => ⟨fun _ => actionLayout_emptyBand _, fun _ => actionLayout_emptyBand _⟩, fun _ _ =>
    ⟨centralLayout _ _ _ _ rfl, fun _ _ _ => ⟨trivial, trivial⟩⟩⟩
  along _ _ _ := ⟨noncentralLayout _ _ _ rfl, fun _ _ _ => ⟨trivial, trivial⟩⟩
  cuts m l r {i j n} e := {
    vertices := Set.ext fun v => iff_true_intro (em (v = 3))
    disj := Set.disjoint_left.mpr (fun _ h k => k h)
    width s := by
      rw [centralPartition_width]
      change row (slotType s) i 0 0 + row (slotType s) j m m = row (slotType s) n m m
      cases slotType s <;> simp [row, e] }

def diagonalTile : Bool → ℕ → Tile
  | false, n => partialTile n n 0 0
  | true, n => fullTile n n 0 0

lemma vertices (q n) : (diagonalTile q n).vertices = live q := by cases q <;> rfl

lemma width (q n s) : (diagonalTile q n).width s = (vertexTile q n).width s := by
  cases q with
  | false =>
    simp only [vertexTile]
    change row (slotType s) 0 n n = _
    split
    · next h =>
        have : slotType s ≠ .central := fun k => h ((centralSlot_iff s).mp k)
        revert this
        cases slotType s <;> (intro h; first | rfl | contradiction)
    · next h =>
        have : hi s = 3 := not_not.mp h
        rw [(centralSlot_iff s).mpr this]; rfl
  | true =>
    simp only [vertexTile, ite_eq_left (show hi s ∈ live true from trivial)]
    change row (slotType s) n n n = _
    cases slotType s <;> rfl

def toVertexTile (q n) : TileMap (diagonalTile q n) (vertexTile q n) where
  rowMap s := truncateRow ((vertexTile q n).width s)
  vertices_mono := (SlotPartition.vertices q n).le
  admissible s := by rw [width]; exact truncateRow_admissibleRowMap _

def fromVertexTile (q n) : TileMap (vertexTile q n) (diagonalTile q n) where
  rowMap s := truncateRow ((vertexTile q n).width s)
  vertices_mono := (SlotPartition.vertices q n).ge
  admissible s := by rw [width]; exact truncateRow_admissibleRowMap _

lemma toVertexTile_inverse (q n) :
    (toVertexTile q n).seq (fromVertexTile q n) = TileMap.id _ :=
  TileMap.ext fun s => (truncateRow_self _).trans
    (congrArg truncateRow (width q n s).symm)

lemma inverse_toVertexTile (q n) :
    (fromVertexTile q n).seq (toVertexTile q n) = TileMap.id _ :=
  TileMap.ext fun _ => truncateRow_self _

def simplicialMap {i j} (q : Bool) (f : CategoryTheory.HorizontalBar.SimplexMap i j) :
    TileMap (diagonalTile q i) (diagonalTile q j) :=
  match q with
  | false => partialComposition.respectsSplit 0 0 f
  | true => fullComposition.respectsSplit 0 0 f

lemma simplicialMap_stroke {i j} (q) (f : CategoryTheory.HorizontalBar.SimplexMap i j) (s) :
    (simplicialMap q f).rowMap s = (vertexTileMap q f).rowMap s := by
  cases q with
  | false =>
    have p :=
      TotalEvaluation.diagonalBar_inducesRowMap partialComposition.toDoubleBarLayout
        (D := noncentralBand) rfl rfl union_eq_noncentralSlots
      0 0 f
    dsimp only [simplicialMap, vertexTileMap]
    split
    · next h =>
        have d : atOmittedVertex s = false := by
          unfold atOmittedVertex
          exact decide_eq_false h
        rw [d]
        exact p.onBand (fun k => h ((centralSlot_iff s).mp k))
    · next h =>
        have e := (centralSlot_iff s).mpr (not_not.mp h)
        rw [p.offBand (fun k => k e)]
        change truncateRow (row (slotType s) 0 i i) = truncateRow 0
        rw [e]; rfl
  | true =>
    simp only [simplicialMap, vertexTileMap, ite_eq_left (show hi s ∈ live true from trivial)]
    by_cases h : hi s = 3
    · rw [fullComposition.seam 0 0 f ((centralSlot_iff s).mpr h), atOmittedVertex, decide_eq_true h]
      rfl
    · rw [fullComposition.extra 0 0 f (fun k => h ((centralSlot_iff s).mp k)), atOmittedVertex,
          decide_eq_false h]
      rfl

lemma toVertexTile_stroke {i j} (q) (f : CategoryTheory.HorizontalBar.SimplexMap i j) :
    (simplicialMap q f).seq (toVertexTile q j) = (toVertexTile q i).seq (vertexTileMap q f) := by
  refine TileMap.ext fun s => ?_
  dsimp only [TileMap.seq, toVertexTile]
  rw [simplicialMap_stroke, comp_truncateRow ((vertexTileMap q f).admissible s),
      truncateRow_comp ((vertexTileMap q f).admissible s)]

def restoreTileMap (n) (f : CategoryTheory.HorizontalBar.SimplexMap 0 n) :
    TileMap (diagonalTile false n) (diagonalTile true n) :=
  (fullComposition.split n).includeRight.seq (((fullComposition.barLayout n).along 0 0).move f)

lemma restoreTileMap_stroke (n) (f : CategoryTheory.HorizontalBar.SimplexMap 0 n) (s) :
    (restoreTileMap n f).rowMap s = (restore n).rowMap s := by
  change _ = truncateRow _
  rw [←width]
  by_cases h : s ∈ centralBand.slots
  · have e : (diagonalTile false n).width s = 0 := by
      change row (slotType s) 0 n n = _
      rw [show slotType s = .central from h]; rfl
    have k := (restoreTileMap n f).admissible s
    rw [e] at k ⊢
    rw [eq_zeroMap k, truncateRow_zero]
  · dsimp only [restoreTileMap, TileMap.seq]
    rw [(((fullComposition.barLayout n).along 0 0).inducesRowMap f).offBand h,
      comp_truncateRow ((fullComposition.split n).includeRight.admissible s)]
    exact restrictInterval_zero _

lemma restoreTileMap_restore (n) (f : CategoryTheory.HorizontalBar.SimplexMap 0 n) :
    (restoreTileMap n f).seq (toVertexTile true n) = (toVertexTile false n).seq (restore n) := by
  refine TileMap.ext fun s => ?_
  dsimp only [TileMap.seq, toVertexTile]
  rw [restoreTileMap_stroke, comp_truncateRow ((restore n).admissible s),
      truncateRow_comp ((restore n).admissible s)]

end HorizontalDescent.SlotPartition

end

end OAI.Geometry.ExoticSphere
