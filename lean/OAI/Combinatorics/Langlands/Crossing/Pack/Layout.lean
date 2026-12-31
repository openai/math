module

public import OAI.Combinatorics.Langlands.Crossing.Pack.Bundle
public import OAI.Combinatorics.Langlands.Crossing.Pack.Store
public import OAI.Combinatorics.Langlands.Crossing.Pack.Telescope

/-!
# Layout of boundary and middle blocks
-/

@[expose] public section
noncomputable section

namespace OAI.Combinatorics.Langlands.Crossing.Pack

open Finset Real

namespace Grid

variable (g : Grid)

/-- Range needed on each side in the store. -/
def need : ℤ := |g.Z| + 1 + g.P*g.w + 2*g.w

def start : Bool → ℤ
  | false => 0
  | true => -(g.w:ℤ)

def total (c : g.Case) := dir c.1 (g.Z + bit c.2.1)

def low (c : g.Case) : Bool → ℤ
  | false => c.2.2.val*g.w
  | true => g.total c - c.2.2.val*g.w - g.w

def little (i : Fin g.w) : Bool → ℤ
  | false => i.val
  | true => (g.w:ℤ) - i.val

def left (i : Fin g.w) (b : Bool) := g.start b + g.little i b

def center (c : g.Case) (i : Fin g.w) (b : Bool) := g.low c b + g.little i b

theorem little_ok (i : Fin g.w) (b : Bool) :
    0 ≤ g.little i b ∧ g.little i b ≤ g.w := by
  have := i.isLt
  cases b <;> simp only [little] <;> omega

theorem need_ge : g.R + g.w ≤ g.need := by
  unfold need; have := g.span; have := abs_nonneg g.Z; omega

theorem need_w : g.w ≤ g.need := by have := g.need_ge; have := g.ok; omega

theorem start_ok (b : Bool) : -(g.w:ℤ) ≤ g.start b ∧ g.start b ≤ 0 := by
  cases b <;> simp [start]

theorem low_ok (c : g.Case) (b : Bool) :
    -g.need ≤ g.low c b ∧ g.low c b ≤ g.need - g.w := by
  have hp := mem_Icc.mp c.2.2.property
  have h := mul_le_mul_of_nonneg_right hp.1 (show (0:ℤ) ≤ g.w by omega)
  have k := mul_le_mul_of_nonneg_right hp.2 (show (0:ℤ) ≤ g.w by omega)
  rw [neg_mul] at h
  have hab := abs_le.mp (le_refl |g.Z|)
  have t : -(|g.Z|+1) ≤ g.total c ∧ g.total c ≤ |g.Z|+1 := by
    unfold total dir bit
    split <;> split <;> omega
  cases b <;> simp only [low,need] <;> omega

theorem left_ok (i : Fin g.w) (b : Bool) : |g.left i b| ≤ g.need := by
  have := g.start_ok b
  have := g.little_ok i b
  have := g.need_w
  rw [left,abs_le]
  omega

theorem left_false (i : Fin g.w) : g.left i false = i.val := zero_add _

theorem center_ok (c : g.Case) (i : Fin g.w) (b : Bool) :
    |g.center c i b| ≤ g.need := by
  have := g.low_ok c b
  have := g.little_ok i b
  rw [center,abs_le]
  omega

abbrev Short (i : Fin g.w) (b : Bool) := Fin (size (g.little i b))

abbrev Token := Σ i : Fin g.w, (b : Bool) → g.Short i b

theorem card_token : Fintype.card g.Token = g.w * 2^g.w := by
  simp only [Token,Short,Fintype.card_sigma,Fintype.card_pi,Fintype.prod_bool,Fintype.card_fin]
  simp_rw [← size_add (g.little_ok _ _).1 (g.little_ok _ _).1]
  simp [little,size_nat]

theorem token_pos : 0 < Fintype.card g.Token :=
  g.card_token.symm ▸ Nat.mul_pos g.wp (by positivity)

end Grid

structure Layout (N : ℕ) where
  s : Store N
  g : Grid
  fits : g.need ≤ s.H

namespace Layout

variable {N : ℕ} (l : Layout N)

/-- Boundary and middle bundles. -/
def B : Bundle l.g.Token :=
  ⟨fun b => size (l.s.K + l.g.start b),fun _ => size_pos _⟩

def M (c : l.g.Case) : Bundle l.g.Token :=
  ⟨fun b => size (l.s.K + 4 + l.g.low c b),fun _ => size_pos _⟩

theorem fitsK : l.g.need ≤ l.s.K := l.fits.trans l.s.le

theorem boundary_ok (b : Bool) : 0 ≤ l.s.K + l.g.start b := by
  have := (l.g.start_ok b).1
  have := l.g.need_w.trans l.fitsK
  omega

theorem middle_ok (c : l.g.Case) (b : Bool) :
    0 ≤ l.s.K + 4 + l.g.low c b := by
  have := (l.g.low_ok c b).1
  have := l.fitsK
  omega

abbrev Rect (B : Bundle l.g.Token) (i : Fin l.g.w) (b : Bool) :=
  l.g.Short i b × Fin (B.base b)

theorem rect_card (B : Bundle l.g.Token) (i : Fin l.g.w) (b : Bool) :
    Fintype.card (l.Rect B i b) = B.base b * size (l.g.little i b) := by
  simp [Rect,Grid.Short,mul_comm]

theorem can_start (i : Fin l.g.w) (b : Bool) :
    Nonempty (l.Rect l.B i b ↪ l.s.port (l.g.left i b)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [l.rect_card,Fintype.card_coe]
  simp only [B]
  rw [←size_add (l.boundary_ok b) (l.g.little_ok i b).1,add_assoc]
  exact l.s.lower _ ((l.g.left_ok i b).trans l.fits)

theorem can_via (c : l.g.Case) (i : Fin l.g.w) (b : Bool) :
    ∃ v : l.Rect (l.M c) i b ↪ World, ∀ x ∈ l.s.mid (l.g.center c i b), x ∈ Set.range v := by
  apply fill_world
  rw [l.rect_card]
  simp only [M]
  rw [←size_add (l.middle_ok c b) (l.g.little_ok i b).1,add_assoc]
  exact l.s.upper _ ((l.g.center_ok c i b).trans l.fits)

/-- Choose injections for each block. -/
def start (i : Fin l.g.w) (b : Bool) : l.Rect l.B i b ↪ World :=
  (Classical.choice (l.can_start i b)).trans (Function.Embedding.subtype _)

theorem start_mem (i : Fin l.g.w) (b : Bool) (p : l.Rect l.B i b) :
    l.start i b p ∈ l.s.port (l.g.left i b) :=
  ((Classical.choice (l.can_start i b)) p).property

def via (c : l.g.Case) (i : Fin l.g.w) (b : Bool) : l.Rect (l.M c) i b ↪ World :=
  (l.can_via c i b).choose

def entry (b : Bool) (s : l.g.Token) (p : Fin (l.B.base b)) : World :=
  l.start s.1 b (s.2 b,p)

def boundary (x : Pair l.B.dim) (b : Bool) : World :=
  l.entry b (l.B.slot x) (l.B.body b (x b))

def vector (sq : l.g.Token × Pair l.B.base) (b : Bool) : World :=
  l.entry b sq.1 (sq.2 b)

theorem vector_inj : Function.Injective l.vector := by
  rintro ⟨⟨i,s⟩,q⟩ ⟨⟨j,t⟩,q'⟩ e
  have h (b) : l.start i b (s b,q b) = l.start j b (t b,q' b) := congrFun e b
  have atport (i) := (l.g.left_ok i false).trans l.fits
  have he := l.s.unique (atport i) (atport j) _
    (l.start_mem i false (s false, q false)) (by rw [h]; exact l.start_mem ..)
  rw [Grid.left_false,Grid.left_false] at he
  obtain rfl : i = j := Fin.ext (by exact_mod_cast he)
  have eq (b) : s b = t b ∧ q b = q' b :=
    Prod.mk.inj ((l.start i b).injective (h b))
  obtain rfl : s = t := funext (fun b => (eq b).1)
  obtain rfl : q = q' := funext (fun b => (eq b).2)
  rfl

theorem unpack_pair (x : Pair l.B.dim) :
    l.B.unpack x = (l.B.slot x, fun b => l.B.body b (x b)) := rfl

theorem boundary_inj : Function.Injective l.boundary := by
  intro x y e
  apply l.B.unpack.injective
  apply l.vector_inj
  rw [l.unpack_pair,l.unpack_pair]
  unfold boundary at e
  unfold vector
  exact e

/-- Junction shift for each block pair. -/
def shift (c : l.g.Case) (b : Bool) (i j : Fin l.g.w) :=
  dir c.1 (l.g.center c j b - l.g.left i b)

theorem shift_false (c : l.g.Case) (i j : Fin l.g.w) :
    l.shift c false i j = dir c.1 (l.g.loc c.2.2 j - l.g.left i false) := rfl

theorem shift_true (c : l.g.Case) (i j : Fin l.g.w) :
    l.shift c true i j = l.g.Z + bit c.2.1 - l.shift c false i j := by
  simp only [shift,Grid.center,Grid.low,Grid.total,Grid.left,Grid.start,Grid.little,dir]
  split <;> omega

theorem covers_via (c : l.g.Case) (j : Fin l.g.w) (b : Bool) (x : Pair l.B.dim) :
    Covers (l.via c j b) N (l.boundary x b)
      (dir c.1 (l.shift c b (l.B.slot x).1 j * l.s.scale)) := by
  let i := (l.B.slot x).1
  have hx : l.boundary x b ∈ l.s.port (l.g.left i b) :=
    l.start_mem i b _
  intro y hy
  have he : dir c.1 (l.shift c b i j * l.s.scale) =
      (l.g.center c j b - l.g.left i b) * l.s.scale := by
    simp only [shift,dir]; split <;> simp only [neg_mul,neg_neg]
  rw [show (l.B.slot x).1 = i from rfl, he] at hy
  exact (l.can_via c j b).choose_spec _ <|
    l.s.cover ((l.g.left_ok i b).trans l.fits) ((l.g.center_ok c j b).trans l.fits)
      _ hx _ hy

end Layout
end OAI.Combinatorics.Langlands.Crossing.Pack
