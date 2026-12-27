module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FlagsCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeBox

/-!
# Rectangular layouts

For use in a reading of the H restriction argument. This is in
**emitter** (dual) orientation: a larger rectangle gives a larger
cut; larger scores mean more restrictive priors imposed.

In addition to the positive axes `ι` there is one more axis
(arithmetic). It has a discrete color and continuous coordinates
(band coordinate, age). Ages on each positive axis are normalized
to the unit interval. See `Layout.Good` for the rules.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical

namespace BSD.P2.Primary

open SharedCat

variable {ι : Type}

/-! ## Generating scores in [0,1] -/

section

variable {α : Sort*} {X : Type*} [CompleteLattice X]
  (s : α → X) (v : α → ℝ)

def openLevel (t : ℝ) : X :=
  if t < 0 then ⊤ else ⨆ i, ⨆ (_ : t < min 1 (v i)), s i

lemma openLevel_one : openLevel s v 1 = ⊥ := by simp [openLevel]

/-- Generate levels on [0,1] by giving a family of cuts and scores. -/
def emit : Score X where
  level a := ⨅ b < a, openLevel s v b
  left _ := le_antisymm
    (le_iInf₂ fun _ h ↦ le_iInf₂ fun b hb ↦ iInf₂_le_of_le b (hb.trans h) le_rfl)
    (le_iInf₂ fun b h ↦
      let ⟨c,hbc,hca⟩ := exists_between h
      iInf₂_le_of_le c hca (iInf₂_le_of_le b hbc le_rfl))
  exhaustive := top_unique <| le_iSup_of_le 0 (le_iInf₂ fun b h ↦ by simp [openLevel,h])
  separates := bot_unique <| iInf_le_of_le 2 (iInf₂_le_of_le 1 (by norm_num) (openLevel_one s v).le)

lemma emit_nonneg : 0 ≤ emit s v := by
  apply (Score.const_le_iff _).mpr
  exact top_unique (le_iInf₂ fun b h ↦ by simp [openLevel,h])

lemma emit_le_one : emit s v ≤ Score.const 1 := by
  apply (Score.le_const_iff _).mpr
  exact bot_unique <| iSup₂_le fun t h ↦ iInf₂_le_of_le 1 h (openLevel_one s v).le

lemma le_level_emit {i t} (h : t ≤ min 1 (v i)) :
    s i ≤ (emit s v).level t := by
  apply le_iInf₂
  intro b hb
  rw [openLevel]
  split
  · exact le_top
  · exact le_iSup₂_of_le i (hb.trans_le h) le_rfl

lemma emit_strict {t : ℝ} (ht : 0 ≤ t) :
    (emit s v).strict t = ⨆ i, ⨆ (_ : t < min 1 (v i)), s i := by
  apply le_antisymm
  · exact iSup₂_le fun b hb ↦ iInf₂_le_of_le t hb (by simp [openLevel, not_lt.mpr ht])
  · exact iSup₂_le fun i h ↦ (le_level_emit s v le_rfl).trans ((emit s v).level_le_strict h)

end

/-! ## Primitive data -/

structure Ink (ι : Type) where
  Color : Type
  [colors : Fintype Color]
  [ne : Nonempty Color]
  Label : ι → Type
  [many (i : ι) : Nontrivial (Label i)]

attribute [instance] Ink.colors Ink.ne Ink.many

variable {I : Ink ι}

namespace Ink

abbrev Paint (I : Ink ι) (i : ι) := I.Color → I.Label i

abbrev Labels (I : Ink ι) := ∀ i, I.Label i

def cnt (I : Ink ι) : ℝ := Fintype.card I.Color

def frac (I : Ink ι) (s : Finset I.Color) : ℝ := s.card / I.cnt

lemma cnt_pos (I : Ink ι) : 0 < I.cnt := Nat.cast_pos.mpr Fintype.card_pos

lemma frac_univ (I : Ink ι) : I.frac univ = 1 := by
  rw [frac, card_univ]
  exact div_self I.cnt_pos.ne'

end Ink

/-- Layout of rectangles, one per color/box/labelling/vector of depths. -/
structure Layout (I : Ink ι) (X : Type*) where
  rect : I.Color → FreqBox → I.Labels → (ι → ℝ) → X

/-- Simplex prefix test. Independently paint labels on each color.
Slopes `k` are reciprocal normalized apertures; zero omits an axis. -/
@[ext] structure Blob (I : Ink ι) where
  B : FreqBox
  tint : Finset I.Color
  paint : ∀ i, I.Paint i
  k : ι → ℝ

abbrev Cube (y : ι → ℝ) : Prop := y ∈ Set.Icc (0 : ι → ℝ) 1


lemma cube_one : Cube (1 : ι → ℝ) := ⟨fun _ ↦ zero_le_one, le_rfl⟩

namespace Blob

def labels (a : Blob I) (c : I.Color) : I.Labels := fun i ↦ a.paint i c

structure OK (W : ℝ) (a : Blob I) : Prop where
  usable : a.B.μ ≤ W
  nn : 0 ≤ a.k

/-- All generators used in the simplex flag. -/
structure Piece (a : Blob I) where
  c : I.Color
  B : FreqBox
  y : ι → ℝ
  mem : c ∈ a.tint
  sub : B ≤ a.B
  cube : Cube y

def value [Fintype ι] (a : Blob I) (h : ℝ) (y : ι → ℝ) : ℝ :=
  1 - h/a.B.h - ∑ i, a.k i * y i

abbrev Piece.val [Fintype ι] {a : Blob I} (p : a.Piece) : ℝ := a.value p.B.h p.y

variable {W : ℝ} {a : Blob I}

lemma Piece.val_lt_one [Fintype ι] (p : a.Piece) (ha : a.OK W) : p.val < 1 :=
  lt_of_le_of_lt (sub_le_self _ (sum_nonneg (fun i _ ↦ mul_nonneg (ha.nn i) (p.cube.1 i))))
    (sub_lt_self _ (div_pos p.B.pos a.B.pos))

lemma Piece.usable (p : a.Piece) (ha : a.OK W) : p.B.μ ≤ W :=
  (FreqBox.μ_mono p.sub).trans ha.usable

end Blob


namespace Layout

variable {X : Type*} (g : Layout I X)

def piece {a : Blob I} (p : a.Piece) : X :=
  g.rect p.c p.B (a.labels p.c) p.y

def col (c : I.Color) (B : FreqBox) : X :=
  g.rect c B (fun _ ↦ Classical.ofNonempty) 1

variable [Fintype ι] [CompleteLattice X]

def simplex (a : Blob I) : Score X := emit g.piece (fun p : a.Piece ↦ p.val)

lemma simplex_nonneg (a : Blob I) : 0 ≤ g.simplex a := emit_nonneg _ _

lemma simplex_le_one (a : Blob I) : g.simplex a ≤ Score.const 1 := emit_le_one _ _

variable {W : ℝ} {a : Blob I}

lemma simplex_strict (ha : a.OK W) {t : ℝ} (ht : 0 ≤ t) :
    (g.simplex a).strict t = ⨆ p : a.Piece, ⨆ (_ : t < p.val), g.piece p := by
  rw [simplex, emit_strict _ _ ht]
  apply iSup_congr
  intro p
  rw [min_eq_right (p.val_lt_one ha).le]

lemma piece_le (ha : a.OK W) (p : a.Piece) {t : ℝ} (ht : t ≤ p.val) :
    g.piece p ≤ (g.simplex a).level t :=
  le_level_emit _ _ (le_min (ht.trans (p.val_lt_one ha).le) ht)


variable [MetricSpace X] [LengthLattice X]

/-- Elementary rectangular rank laws. These suffice for the Boolean
two-list calculation: on each axis one can use two labels, in
opposite orientations. -/
structure Good (W : ℝ) : Prop where
  pos : 0 < W
  mass : 0 < size (⊤ : X)
  rect_size (c : I.Color) {B : FreqBox} (hB : B.μ ≤ W) (P : I.Labels) {y} (hy : Cube y) :
    size (g.rect c B P y) =
      B.μ / I.cnt * (∏ i, y i) * (size (⊤ : X) / W)
  rect_le (c : I.Color) {B B' : FreqBox} {P P' : I.Labels} {y y' : ι → ℝ}
      (hB : B ≤ B') (hB' : B'.μ ≤ W)
      (hy : 0 ≤ y) (hle : y ≤ y') (hy' : y' ≤ 1)
      (hp : ∀ i, y' i < 1 → P i = P' i) :
    g.rect c B P y ≤ g.rect c B' P' y'
  col_comp (c : I.Color) {B : FreqBox} (hB : B.μ ≤ W) : IsComplemented (g.col c B)
  col_indep {J : Type} (s : Finset J) (c : J → I.Color) (B : J → FreqBox)
      (hB : ∀ j ∈ s, (B j).μ ≤ W)
      (hd : (s : Set J).Pairwise (fun i j ↦ c i = c j → Disjoint (B i).band (B j).band))
      (hs : ∑ j ∈ s, (B j).μ / I.cnt ≤ W) :
    size (⨆ j ∈ s, g.col (c j) (B j)) = ∑ j ∈ s, size (g.col (c j) (B j))
  axis_indep (c : I.Color) {B : FreqBox} (hB : B.μ ≤ W)
      (i : ι) {J : Type} (s : Finset J) (P : J → I.Labels) (y : J → ι → ℝ)
      (hy : ∀ j ∈ s, Cube (y j))
      (full : ∀ j ∈ s, ∀ i', i' ≠ i → y j i' = 1)
      (hd : Set.InjOn (fun j ↦ P j i) s)
      (hs : ∑ j ∈ s, y j i ≤ 1) :
    size (⨆ j ∈ s, g.rect c B (P j) (y j)) =
      ∑ j ∈ s, size (g.rect c B (P j) (y j))


omit [MetricSpace X] [LengthLattice X] in
lemma simplex_le (ha : a.OK W) {f : Score X} (hf : 0 ≤ f)
    (h : ∀ p : a.Piece, g.piece p ≤ f.level p.val) : g.simplex a ≤ f := by
  intro t
  rw [f.left t]
  apply le_iInf₂; intro s hs
  obtain hs0|hs0 := le_total 0 s
  · refine ((g.simplex a).level_le_strict hs).trans ?_
    rw [g.simplex_strict ha hs0]
    exact iSup₂_le fun p hp ↦ (h p).trans (f.antitone hp.le)
  · apply le_trans _ (hf s)
    simp [hs0]

namespace Good

variable {g} (hg : g.Good W) (c : I.Color)
include hg

lemma rect_le_col {B B' : FreqBox} (h : B ≤ B') (hB : B'.μ ≤ W) (P : I.Labels) {y} (hy : Cube y) :
    g.rect c B P y ≤ g.col c B' :=
  hg.rect_le c h hB hy.1 hy.2 le_rfl (by simp)

lemma rect_one {B : FreqBox} (hB : B.μ ≤ W) (P : I.Labels) :
    g.rect c B P 1 = g.col c B :=
  le_antisymm (hg.rect_le_col c le_rfl hB P cube_one)
    (hg.rect_le c le_rfl hB cube_one.1 le_rfl le_rfl (by simp))

lemma col_le {B B' : FreqBox} (h : B ≤ B') (hB : B'.μ ≤ W) : g.col c B ≤ g.col c B' :=
  hg.rect_le_col c h hB _ cube_one


lemma col_size {B : FreqBox} (hB : B.μ ≤ W) :
    size (g.col c B) = B.μ / I.cnt * (size (⊤ : X) / W) := by
  rw [col,hg.rect_size c hB _ cube_one]; simp

lemma simplex_mono {b : Blob I} (ha : a.OK W) (hb : b.OK W)
    (ht : a.tint ⊆ b.tint) (hB : a.B ≤ b.B) (hk : b.k ≤ a.k)
    (hp : ∀ c ∈ a.tint, ∀ i, 0 < b.k i → a.paint i c = b.paint i c) :
    g.simplex a ≤ g.simplex b := by
  apply g.simplex_le ha (g.simplex_nonneg b)
  intro p
  let z (i : ι) := if 0 < b.k i then p.y i else 1
  have hz : p.y ≤ z := fun i ↦ by unfold z; split; exact le_rfl; exact p.cube.2 i
  have hz' : z ≤ 1 := fun i ↦ by unfold z; split; exact p.cube.2 i; exact le_rfl
  let q : b.Piece := ⟨p.c,p.B,z,ht p.mem,p.sub.trans hB,⟨p.cube.1.trans hz,hz'⟩⟩
  have h : g.piece p ≤ g.piece q := by
    apply hg.rect_le p.c le_rfl (p.usable ha) p.cube.1 hz hz'
    intro i hi
    exact hp _ p.mem i (by by_contra h; simp [z,h] at hi)
  refine h.trans (g.piece_le hb q ?_)

  apply sub_le_sub (sub_le_sub_left
    (div_le_div_of_nonneg_left p.B.pos.le a.B.pos hB.2) _)
  apply sum_le_sum; intro i _
  change b.k i * z i ≤ _
  unfold z
  split
  · exact mul_le_mul_of_nonneg_right (hk i) (p.cube.1 i)
  · rw [mul_one]
    exact (not_lt.mp ‹_›).trans (mul_nonneg (ha.nn i) (p.cube.1 i))

end Good
end Layout
end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
