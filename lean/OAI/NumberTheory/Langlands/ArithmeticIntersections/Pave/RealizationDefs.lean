module

public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Bands and jet coordinates

Projective boxes on one color (P1 toric:forms), and also plain boxes
on setting `ι` empty (P1 fixed:slots). Geometric interface used for
the Gaussian search.

A `Block` is the band-age rectangle for `(x,x+ℓ]` and age `h`,
with unused coordinates unrestricted. A `Pavement` specifies block cuts
and cuts by depth in each coordinate separately. Jet depths are normalized
to [0,1]; so depth `y` here stands for physical depth `R * y` on
an axis of length `R`.

These are on **one** color, so the width parameter `w` of `Valid` etc.
is the width multiplied by the number of colors. Thus we have
the rank ratio `ℓ * h / w` on every block of area ≤ w.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave

open Set

@[ext]
structure Block where
  x : ℝ
  ℓ : ℝ
  h : ℝ
  deriving Inhabited

namespace Block

def band (b : Block) : Set ℝ := Ioc b.x (b.x + b.ℓ)

def age (b : Block) (h : ℝ) : Block := { b with h }

instance : Preorder Block where
  le b c := b.band ⊆ c.band ∧ b.h ≤ c.h
  le_refl _ := ⟨.rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

structure Weak (b : Block) (w : ℝ) : Prop where
  ℓ_nonneg : 0 ≤ b.ℓ
  h_nonneg : 0 ≤ b.h
  short : b.ℓ ≤ 0.54
  fits : b.ℓ * b.h ≤ w

structure Good (b : Block) (w : ℝ) : Prop where
  ℓ_pos : 0 < b.ℓ
  h_pos : 0 < b.h
  short : b.ℓ ≤ 0.54
  fits : b.ℓ * b.h ≤ w

lemma Good.weak {b : Block} {w : ℝ} (hb : b.Good w) : b.Weak w :=
  ⟨hb.ℓ_pos.le, hb.h_pos.le, hb.short, hb.fits⟩

end Block

variable {ι S L : Type} [Fintype ι] [CompleteLattice L]

/-- Rank and compatibility rules with no jets. -/
structure RectOK [Ranked L] (w : ℝ) (rect : Block → L) : Prop where
  pos : 0 < w
  rank {b : Block} : b.Weak w → rk (rect b) = rk (⊤ : L) * (b.ℓ * b.h / w)
  mono {b c : Block} : b.Weak w → c.Weak w → b ≤ c → rect b ≤ rect c
  direct {α : Type} [Fintype α] (b : α → Block) :
    (∀ i, (b i).Weak w) → Pairwise (fun i j => Disjoint (b i).band (b j).band) →
    ∑ i, (b i).ℓ * (b i).h ≤ w → rk (⨆ i, rect (b i)) = ∑ i, rk (rect (b i))

structure Pavement (ι S L : Type) where
  rect : Block → L
  jet : Block → ι → S → ℝ → L

namespace Pavement
variable (P : Pavement ι S L)

/-- Restrict depths simultaneously at sites `s`, one per axis. -/
def tile (b : Block) (s : ι → S) (y : ι → ℝ) : L :=
  P.rect b ⊓ ⨅ i, P.jet b i (s i) (y i)

structure Valid [Ranked L] (w : ℝ) : Prop extends RectOK w P.rect where
  sites : Nontrivial S
  jet_one {b : Block} (hb : b.Weak w) (i : ι) (s : S) : P.jet b i s 1 = P.rect b
  jet_mono {b c : Block} (hb : b.Weak w) (hc : c.Weak w) (le : b ≤ c) (i : ι) (s : S)
      {u v : ℝ} : 0 ≤ u → u ≤ v → v ≤ 1 → P.jet b i s u ≤ P.jet c i s v
  jet_direct {b : Block} (hb : b.Weak w) (i : ι) {α : Type} [Fintype α]
      {s : α → S} (hs : Function.Injective s) (t : α → ℝ) :
    0 ≤ t → ∑ a, t a ≤ 1 →
    rk (⨆ a, P.jet b i (s a) (t a)) = ∑ a, rk (P.jet b i (s a) (t a))
  rank_le_tile {b : Block} (hb : b.Weak w) (s : ι → S) {y : ι → ℝ} :
    y ∈ Icc 0 1 → rk (P.rect b) * (∏ i, y i) ≤ rk (P.tile b s y)

end Pavement

section
variable {α : Type} (c : α → L) (v : α → ℝ)

/-- `score c v` is the least nonnegative score whose closed level
at `min (v i) 1` contains `c i` for every `i`. -/
def score : Score L :=
  .ofAntitone (fun t => if t < 0 then ⊤ else ⨆ i, ⨆ _ : t < min (v i) 1, c i)
    (by
      intro s t h
      dsimp
      by_cases hs : s < 0
      · simp [hs]
      · simp only [hs, ite_false, not_lt.mpr ((not_lt.mp hs).trans h)]
        exact iSup_mono fun _ => iSup_mono' fun ht => ⟨h.trans_lt ht, le_rfl⟩)
    (top_unique (le_iSup_of_le (-1) (by simp)))
    (bot_unique (iInf_le_of_le 1 (by simp)))

end

def affine (h : ℝ) (r : ι → ℝ) (u : ℝ) (y : ι → ℝ) : ℝ :=
  1 - u / h - ∑ i, r i * y i

namespace Pavement
variable (P : Pavement ι S L)

/-- Normalized simplex score (`toric:score`).
`r i` ≥ 0 is axis length / aperture, zero for no marking. -/
def simplex (b : Block) (s : ι → S) (r : ι → ℝ) : Score L :=
  score (fun z : Icc (0 : ℝ) b.h × Icc (0 : ι → ℝ) 1 =>
    P.tile (b.age z.1) s z.2) (fun z => affine b.h r z.1 z.2)

/-- Ramp (no markings). -/
def ramp (b : Block) : Score L :=
  score (fun z : Icc (0 : ℝ) b.h => P.rect (b.age z)) (fun z => 1 - z.1 / b.h)

end Pavement
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
