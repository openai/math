module

public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Trim action: statement -/

set_option autoImplicit false
open Filter Topology NNReal

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac

@[expose] public section

variable {C : Ac} [Tensor C]

namespace Trim

/-- `Cut i j` : the closed subinterval [i,j] is nondegenerate and inside [0,1]. -/
def Cut (i j : ℝ) : Prop := 0 ≤ i ∧ i < j ∧ j ≤ 1

/-- A price function on all arrows. No isomorphism invariance required. -/
structure Quote (C : Ac) where
  val {X Y : C} : Mor X Y → ℝ≥0

/-- Binary stack and tensor rules. -/
structure Soft (d : C → ℝ≥0) (e : Quote C) : Prop where
  cap (X : C) : e.val (aid X) ≤ d X
  lift {X Y Z : C} (f : Mor X Y) (g : Mor X Z) :
    e.val (bip.lift f g) ≤ e.val f + e.val g
  desc {X Y Z : C} (f : Mor X Z) (g : Mor Y Z) :
    e.val (bip.desc f g) ≤ e.val f + e.val g
  tensor {X Y Z W : C} (f : Mor X Y) (g : Mor Z W) :
    e.val (f ⊗ₐ g) ≤ e.val f * e.val g

structure Candidate (r : Rank C) (i j : ℝ) (e : Quote C) : Prop extends Soft r.dim e where
  cover {X Y : C} (f : Mor X Y) :
    r.val f ≤ r.dim X ^ i * e.val f ^ (j - i) * r.dim Y ^ (1 - j)

end Trim

def Rank.quoted (r : Rank C) : Trim.Quote C := ⟨r.val⟩

namespace Trim

structure IsTrim (r : Rank C) (i j : ℝ) (s : Rank C) : Prop where
  dim : s.dim = r.dim
  candidate : Candidate r i j s.quoted
  least {e : Quote C} : Candidate r i j e → ∀ {X Y : C} (f : Mor X Y), s.val f ≤ e.val f

end Trim

open Classical in
/-- Selected trim: we'll prove it's always a trim for `Cut` intervals. -/
def Rank.trim (r : Rank C) (i j : ℝ) : Rank C :=
  if h : ∃ s, Trim.IsTrim r i j s then h.choose else r

namespace Trim

omit [Tensor C] in
/-- Left-associated composite of the first n arrows of a string. -/
def compose (X : ℕ → C) (f : ∀ k, Mor (X k) (X (k+1))) : (n : ℕ) → Mor (X 0) (X n)
  | 0 => aid _
  | k+1 => compose X f k ≫ₐ f k

/-- The trim action theorem, including Hölder composition. -/
structure Action (C : Ac) [Tensor C] : Prop where
  isTrim (r : Rank C) {i j : ℝ} : Cut i j → IsTrim r i j (r.trim i j)
  le (r : Rank C) {i j : ℝ} : Cut i j → ∀ {X Y : C} (f : Mor X Y),
    (r.trim i j).val f ≤ r.val f
  scalar (r : Rank C) {i j : ℝ} : Cut i j → ∀ a : Mor (tUnit C) (tUnit C),
    (r.trim i j).val a = r.val a ^ (j - i)⁻¹
  whole (r : Rank C) : r.trim 0 1 = r
  action (r : Rank C) {i j a b : ℝ} : Cut i j → Cut a b →
    (r.trim i j).trim a b = r.trim (i + (j - i) * a) (i + (j - i) * b)
  natural {D : Ac} [Tensor D] (r : Rank C) (s : Rank D) (F : TFun C D)
      (h : r.Keeps s F) {i j : ℝ} : Cut i j → (r.trim i j).Keeps (s.trim i j) F
  continuous {ι : Type} (l : Filter ι) (r : ι → Rank C) (s : Rank C)
      (hr : ∀ ⦃X Y : C⦄ (f : Mor X Y), Tendsto (fun n => (r n).val f) l (𝓝 (s.val f)))
      (u v : ι → ℝ) (i j : ℝ)
      (hu : Tendsto u l (𝓝 i)) (hv : Tendsto v l (𝓝 j))
      (h : ∀ᶠ n in l, Cut (u n) (v n)) (hij : Cut i j)
      {X Y : C} (f : Mor X Y) :
    Tendsto (fun n => ((r n).trim (u n) (v n)).val f) l (𝓝 ((s.trim i j).val f))
  mono (r s : Rank C) (hd : r.dim = s.dim) (h : ∀ ⦃X Y : C⦄ (f : Mor X Y), r.val f ≤ s.val f)
      {i j : ℝ} : Cut i j → ∀ {X Y : C} (f : Mor X Y),
    (r.trim i j).val f ≤ (s.trim i j).val f
  holder (r : Rank C) (n : ℕ) (t : ℕ → ℝ) (ht : t 0 = 0) (ht' : t n = 1)
      (inc : ∀ k < n, t k < t (k+1))
      (X : ℕ → C) (f : ∀ k, Mor (X k) (X (k+1))) :
    r.val (compose X f n) ≤ ∏ k ∈ Finset.range n,
      (r.trim (t k) (t (k+1))).val (f k) ^ (t (k+1) - t k)

end Trim

end

end OAI.NumberTheory.Langlands.BlochKato.Price
