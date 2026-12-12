import OAI.CategoryTheory.HorizontalBar.BarAlgebra
import OAI.Geometry.ExoticSphere.SlotAction.Colors

/-!
A tile records a set of vertices and a width at each slot. Bands distinguish the ends of the slots
and determine how tiles split.
-/

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false
noncomputable section

namespace HorizontalDescent.TileDiagram
open Incidence

structure Tile where
  vertices : Set Seam
  width : Slot → ℕ

variable {i j k l m n : ℕ} {d : Bool}

/-- Valid row motion from width n to m. -/
structure AdmissibleRowMap (p : ℕ → ℕ) (n m : ℕ) (L R : Prop) : Prop where
  mono : Monotone p
  le : ∀ a, p a ≤ n
  top : ∀ a, m ≤ a → p a = p m
  start : ¬L → p 0 = 0
  finish : ¬R → p m = n

variable {p q : ℕ → ℕ} {L R L' R' : Prop}

theorem AdmissibleRowMap.seq (hp : AdmissibleRowMap p n m L R) (hq : AdmissibleRowMap q m k L' R')
    (h₁ : L → L') (h₂ : R → R') : AdmissibleRowMap (p ∘ q) n k L' R' where
  mono := hp.mono.comp hq.mono
  le _ := hp.le _
  top a h := congrArg p (hq.top a h)
  start h := (congrArg p (hq.start h)).trans (hp.start (h <| h₁ ·))
  finish h := (congrArg p (hq.finish h)).trans (hp.finish (h <| h₂ ·))

namespace RowMap

def turn (d : Bool) (p : CategoryTheory.HorizontalBar.SimplexMap i j) :=
  if d then p.rev else p

def orientedCut (d : Bool) (p : CategoryTheory.HorizontalBar.SimplexMap i j) :=
  (turn d p).cut

lemma orientedCut_rev (d : Bool) (p : CategoryTheory.HorizontalBar.SimplexMap i j) :
    orientedCut d p.rev = orientedCut (!d) p := by
  cases d
  · rfl
  · exact congrArg _ p.rev_rev

lemma orientedCut_seq (d : Bool) (p : CategoryTheory.HorizontalBar.SimplexMap i j)
    (q : CategoryTheory.HorizontalBar.SimplexMap j k) :
    orientedCut d p ∘ orientedCut d q = orientedCut d (p.seq q) := by
  cases d
  · rfl
  · exact (congrArg CategoryTheory.HorizontalBar.SimplexMap.cut (p.rev_seq q)).symm

lemma orientedCut_admissibleRowMap (d : Bool) (p : CategoryTheory.HorizontalBar.SimplexMap i j)
    (hl : L) (hr : R) :
    AdmissibleRowMap (orientedCut d p) i j L R :=
  ⟨(turn d p).mono, (turn d p).le, (turn d p).top,
    fun h => (h hl).elim, fun h => (h hr).elim⟩

lemma orientedCut_lastPreserving (p : CategoryTheory.HorizontalBar.LastPreserving i j)
    (h : if d then R else L) :
    AdmissibleRowMap (orientedCut d p.toSimplexMap) i j L R := by
  refine ⟨(turn ..).mono, (turn ..).le, (turn ..).top, fun nh => ?_, fun nh => ?_⟩
  · cases d
    · exact (nh h).elim
    · exact p.rev_first.mpr p.last
  · cases d
    · exact p.last
    · exact (nh h).elim

lemma orientedCut_active (d : Bool) (p : CategoryTheory.HorizontalBar.ActiveMap i j) :
    AdmissibleRowMap (orientedCut d p.toSimplexMap) i j L R := by
  refine ⟨(turn ..).mono, (turn ..).le, (turn ..).top, fun _ => ?_, fun _ => ?_⟩
  · cases d
    · exact p.first
    · exact p.rev.first
  · cases d
    · exact p.last
    · exact p.rev.last

def truncateRow (n : ℕ) (a : ℕ) := min n a

lemma orientedCut_id (d : Bool) (i) : orientedCut d (.id i) = truncateRow i := by
  have h : orientedCut false (.id i) = truncateRow i := funext (fun _ => min_comm ..)
  cases d
  · exact h
  · exact (congrArg CategoryTheory.HorizontalBar.SimplexMap.cut
        (CategoryTheory.HorizontalBar.SimplexMap.rev_id i)).trans h

lemma truncateRow_admissibleRowMap (n) : AdmissibleRowMap (truncateRow n) n n L R := by
  rw [← orientedCut_id false]
  exact orientedCut_active false (.id n)

lemma truncateRow_comp (h : AdmissibleRowMap p n m L R) :
    truncateRow n ∘ p = p :=
  funext fun _ => min_eq_right (h.le _)

lemma comp_truncateRow (h : AdmissibleRowMap p n m L R) :
    p ∘ truncateRow m = p := by
  funext a
  dsimp [truncateRow]
  rcases le_total a m with ha|ha
  · rw [min_eq_right ha]
  · rw [min_eq_left ha, h.top a ha]

lemma truncateRow_self (n : ℕ) : truncateRow n ∘ truncateRow n = truncateRow n :=
  truncateRow_comp (L := True) (R := True) (truncateRow_admissibleRowMap n)

def zeroMap : ℕ → ℕ := fun _ => 0

lemma zeroMap_admissibleRowMap (n) : AdmissibleRowMap zeroMap 0 n L R :=
  ⟨fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma eq_zeroMap (h : AdmissibleRowMap p 0 n L R) : p = zeroMap :=
  funext fun a => Nat.eq_zero_of_le_zero (h.le a)

lemma truncateRow_zero : truncateRow 0 = zeroMap :=
  eq_zeroMap (L := True) (R := True) (truncateRow_admissibleRowMap _)

lemma zeroMap_comp (p) : zeroMap ∘ p = zeroMap := rfl

def restrictInterval (k i a : ℕ) := min i (a-k)

lemma restrictInterval_admissibleRowMap (h : k+i ≤ m) :
    AdmissibleRowMap (restrictInterval k i) i m L R where
  mono := fun _ _ e => min_le_min le_rfl (Nat.sub_le_sub_right e _)
  le _ := min_le_left ..
  top a e := by unfold restrictInterval; omega
  start _ := min_eq_right (by omega) |>.trans (show 0-k = 0 by omega)
  finish _ := min_eq_left (by omega)

lemma restrictInterval_zero (n) : restrictInterval 0 n = truncateRow n := funext fun a => by
  rw [restrictInterval, truncateRow, Nat.sub_zero]

lemma zero_restrictInterval (k) : restrictInterval k 0 = zeroMap :=
  funext fun _ => min_eq_left (Nat.zero_le _)

end RowMap

open RowMap

def offset (d : Bool) (n : ℕ) := if d then n else 0

lemma offset_le (d : Bool) (n) : offset d n ≤ n := by unfold offset; split <;> omega

lemma offset_zero (d : Bool) : offset d 0 = 0 := by cases d <;> rfl

structure RespectsRowSplit (d : Bool) (i j k l : ℕ) (f p q : ℕ → ℕ) : Prop where
  fst : restrictInterval (offset d k) i ∘ f = p ∘ restrictInterval (offset d l) j
  snd : restrictInterval (offset (!d) i) k ∘ f = q ∘ restrictInterval (offset (!d) j) l

namespace RespectsRowSplit

variable {f : ℕ → ℕ}

lemma flip (h : RespectsRowSplit d i j k l f p q) : RespectsRowSplit (!d) k l i j f q p where
  fst := h.snd
  snd := by rw [Bool.not_not]; exact h.fst

lemma primal {f : CategoryTheory.HorizontalBar.SimplexMap n m}
    {p : CategoryTheory.HorizontalBar.SimplexMap i j}
    {q : CategoryTheory.HorizontalBar.SimplexMap k l}
    (h : f.Bisects p q) : RespectsRowSplit false i j k l f.cut p.cut q.cut where
  fst := by
    change restrictInterval 0 _ ∘ _ = _ ∘ restrictInterval 0 _
    rw [restrictInterval_zero, restrictInterval_zero]
    funext a
    change min i (f a) = p (min j a)
    rcases le_total a j with ha|ha
    · rw [min_eq_right ha, h.fst a ha, min_eq_right (p.le a)]
    · rw [min_eq_left ha, h.last, min_eq_left (h.cut.ge.trans (f.mono ha))]
  snd := by
    funext a
    change restrictInterval i k (f a) = q (restrictInterval j l a)
    have := h.tgt
    unfold restrictInterval
    rcases le_total a j with ha|ha
    · have := (f.mono ha).trans h.cut.le
      rw [Nat.sub_eq_zero_of_le ha,min_eq_right (Nat.zero_le _),h.first]
      omega
    have h' : f a = f (j+min l (a-j)) := by
      rcases le_total a m with e|e
      · congr 1; omega
      · rw [f.top a e]; congr 1; omega
    rw [h', h.snd _ (min_le_left ..)]
    have := q.le (min l (a-j))
    omega

lemma from_split (d : Bool) {f : CategoryTheory.HorizontalBar.SimplexMap n m}
    {p : CategoryTheory.HorizontalBar.SimplexMap i j}
    {q : CategoryTheory.HorizontalBar.SimplexMap k l}
    (h : f.Bisects p q) :
    RespectsRowSplit d i j k l (orientedCut d f) (orientedCut d p) (orientedCut d q) := by
  cases d
  · exact primal h
  · exact (primal h.rev).flip

lemma from_twins (d : Bool) {f : CategoryTheory.HorizontalBar.SimplexMap n m}
    {p : CategoryTheory.HorizontalBar.LastPreserving i j}
    {q : CategoryTheory.HorizontalBar.LastPreserving k l}
    (h : f.Twins p q) :
    RespectsRowSplit d i j k l (orientedCut d f) (orientedCut d p.toSimplexMap)
      (orientedCut (!d) q.toSimplexMap) := by
  rw [← orientedCut_rev]
  exact from_split d h

lemma rest (d : Bool) (h : i+k = n) :
    RespectsRowSplit d i i k k (truncateRow n) (truncateRow i) (truncateRow k) := by
  simpa only [orientedCut_id] using from_split d (CategoryTheory.HorizontalBar.SimplexMap.id_bisects
      h)

lemma single (d : Bool) (h : AdmissibleRowMap p i j L R) :
    RespectsRowSplit d i j 0 0 p p (truncateRow 0) where
  fst := by rw [offset_zero,restrictInterval_zero,restrictInterval_zero,truncateRow_comp h,comp_truncateRow h]
  snd := by rw [truncateRow_zero,zeroMap_comp,zero_restrictInterval,zeroMap_comp]

lemma single' (d : Bool) (h : AdmissibleRowMap p i j L R) :
    RespectsRowSplit d 0 0 i j p (truncateRow 0) p := by
  simpa only [Bool.not_not] using (single (!d) h).flip

end RespectsRowSplit

structure TileMap (x y : Tile) where
  rowMap : Slot → ℕ → ℕ
  vertices_mono : x.vertices ⊆ y.vertices
  admissible (s) : AdmissibleRowMap (rowMap s) (x.width s) (y.width s) (lo s ∈ y.vertices) (hi s ∈ y.vertices)

variable {x y z u v u' v' : Tile}

namespace TileMap

theorem ext {f g : TileMap x y} (e : ∀ s, f.rowMap s = g.rowMap s) : f = g := by
  cases f; cases g; congr; exact funext e

def id (x : Tile) : TileMap x x where
  rowMap s := truncateRow (x.width s)
  vertices_mono := le_rfl
  admissible _ := truncateRow_admissibleRowMap _

def seq (f : TileMap x y) (g : TileMap y z) : TileMap x z where
  rowMap s := f.rowMap s ∘ g.rowMap s
  vertices_mono := f.vertices_mono.trans g.vertices_mono
  admissible s := (f.admissible s).seq (g.admissible s) (fun h => g.vertices_mono h) (fun h => g.vertices_mono h)

lemma seq_id (f : TileMap x y) : f.seq (id y) = f := ext fun s => comp_truncateRow (f.admissible s)

lemma id_seq (f : TileMap x y) : (id x).seq f = f := ext fun s => truncateRow_comp (f.admissible s)

lemma unique (e : ∀ s, x.width s = 0) (f g : TileMap x y) : f = g := by
  refine ext fun s => ?_
  have h := f.admissible s
  have k := g.admissible s
  rw [e] at h k
  exact (eq_zeroMap h).trans (eq_zeroMap k).symm

end TileMap

/-- `TileSplit` x into u then v, direction d. -/
structure TileSplit (_d : Bool) (x u v : Tile) : Prop where
  vertices : u.vertices ∪ v.vertices = x.vertices
  disj : Disjoint u.vertices v.vertices
  width (s) : u.width s + v.width s = x.width s

namespace TileSplit

variable (h : TileSplit d x u v)

lemma flip (h : TileSplit d x u v) : TileSplit (!d) x v u where
  vertices := (Set.union_comm ..).trans h.vertices
  disj := h.disj.symm
  width _ := (Nat.add_comm ..).trans (h.width _)

include h

lemma left_vertices_sub : u.vertices ⊆ x.vertices := h.vertices ▸ Set.subset_union_left

lemma right_vertices_sub : v.vertices ⊆ x.vertices := h.flip.left_vertices_sub

lemma offset_add_width_le (s) :
    offset d (v.width s) + u.width s ≤ x.width s := by
  have := offset_le d (v.width s)
  have := h.width s
  omega

omit h

def includeLeft (h : TileSplit d x u v) : TileMap u x where
  rowMap s := restrictInterval (offset d (v.width s)) (u.width s)
  vertices_mono := h.left_vertices_sub
  admissible s := restrictInterval_admissibleRowMap (h.offset_add_width_le s)

abbrev includeRight (h : TileSplit d x u v) := h.flip.includeLeft

end TileSplit

abbrev RespectsSplit (d : Bool) (f : TileMap x y) (p : TileMap u u') (q : TileMap v v') : Prop :=
  ∀ s, RespectsRowSplit d (u.width s) (u'.width s) (v.width s) (v'.width s)
    (f.rowMap s) (p.rowMap s) (q.rowMap s)

variable {f : TileMap x y} {p : TileMap u u'} {q : TileMap v v'}

lemma RespectsSplit.left (h : TileSplit d x u v) (g : TileSplit d y u' v')
    (t : RespectsSplit d f p q) :
    h.includeLeft.seq f = p.seq g.includeLeft :=
  TileMap.ext fun s => (t s).fst

lemma RespectsSplit.right (h : TileSplit d x u v) (g : TileSplit d y u' v')
    (t : RespectsSplit d f p q) :
    h.includeRight.seq f = q.seq g.includeRight :=
  TileMap.ext fun s => (t s).snd

end HorizontalDescent.TileDiagram

end

end OAI.Geometry.ExoticSphere
