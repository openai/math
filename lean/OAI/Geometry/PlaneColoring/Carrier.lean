module

public import OAI.Geometry.PlaneColoring.PostSurgeryPalettes
public import OAI.GeometricTopology.Continuum.Dust

/-!
# Interface of the carrier

A carrier approximates the projection to a planar set. Its wheel-center sites must be
connected, and its junction charts and incidences must be exact. Using two carriers lets the
second approximation error be chosen after the first.
-/

open OAI.GeometricTopology.Continuum

@[expose] public section
namespace OAI.Geometry.PlaneColoring
noncomputable section
open Set Filter
open scoped _root_.Topology

namespace Post

/-- Spokes by cyclic index. The center label is absent from the cycle by
`Post.spoke_color`. Odd indices are arc spokes, even indices jumps. -/
structure Star (P : Post) (c : P.Token) where
  n : ℕ
  odd : Odd n
  period : ℕ
  period_cases : period = 3 ∨ period = 5
  period_dvd : period ∣ n
  spoke : ℤ → P.Token
  edge (i : ℤ) : P.Edge c (spoke i)
  full {s : P.Token} : P.Edge c s → s ∈ range spoke
  spoke_eq {i j} : spoke i = spoke j ↔ i ≡ j [ZMOD 2*n]
  color_eq {i j} : P.color (spoke i) = P.color (spoke j) ↔ i ≡ j [ZMOD period]
  opposite (i : ℤ) : P.nu (spoke i) (spoke (i+n)) = false

/-- A palette count predicate convenient with finsets of colors. -/
def HasColors (P : Post) (S : Set P.Token) (I : Finset Color) : Prop :=
  ∀ i ∈ I, ∃ s ∈ S, P.color s = i

/-- Seed for wheel-5 case, independent of carrier. -/
structure Seed (P : Post) (c : P.Token) : Prop where
  center : P.Center c
  period : ∀ s : P.Star c, s.period = 5
  test : ∀ d ≠ P.color c, ∃ x p, dist x p = 1 ∧ P.Pos c x ∧ P.Pos c p ∧
    ∀ᶠ y in 𝓝 x, ∀ t, P.Pos t y → P.color t = P.color c ∨ P.color t = d

/-- Comparison edges share a center. -/
def Shares (P : Post) (s t u v : P.Token) : Prop :=
  P.Center s ∧ s = u ∨ P.Center t ∧ t = v

/-- Dust conflict property with outer patch union `U`. -/
structure Controls (P : Post) {δ : ℝ} (B : P.Comparison δ) (pal : ℂ → Set P.Token)
    (U : Set ℂ) : Prop where
  edge : ∀ ⦃x s t u v⦄, s ∈ pal x → t ∈ pal x → P.color s ≠ P.color t →
    P.Edge u v → P.color s = P.color u → P.color t = P.color v →
    B.b s u ≠ B.b t v → x ∈ U ∨ P.Shares s t u v
  tri : ∀ ⦃I : Finset Color⦄, I.card = 3 → ∀ ⦃x y⦄, P.HasColors (pal x) I → P.HasColors (pal y) I →
    ∀ ⦃s t u v⦄, s ∈ pal x → t ∈ pal x → P.color s ≠ P.color t →
      u ∈ pal y → v ∈ pal y → P.color s = P.color u → P.color t = P.color v →
      B.b s u ≠ B.b t v → P.Shares s t u v

/-- Exact Cartesian wedge junction. -/
def Junction {P : Post} (pal : ℂ → Set P.Token) (x : ℂ) (c l r : P.Token) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ t, t ∈ pal y ↔
    (t = c ∧ y.im ≤ x.im) ∨ (t = l ∧ x.im ≤ y.im ∧ y.re ≤ x.re) ∨
    (t = r ∧ x.im ≤ y.im ∧ x.re ≤ y.re)

/-- Junction and shield properties of a star. -/
structure Star.Adapted {P : Post} {c} (s : P.Star c) (pal : ℂ → Set P.Token) : Prop where
  pair : ∀ ⦃x t u⦄, c ∈ pal x → t ∈ pal x → u ∈ pal x → c ≠ t → c ≠ u → t ≠ u →
    ∃ i, (t = s.spoke i ∧ u = s.spoke (i+1)) ∨ (u = s.spoke i ∧ t = s.spoke (i+1))
  junction (i : ℤ) : ∃! x, c ∈ pal x ∧ s.spoke i ∈ pal x ∧ s.spoke (i+1) ∈ pal x
  shield : s.period = 5 → ∀ ⦃x t⦄, t ∈ pal x → ∀ i j, Odd j →
    P.HasColors (pal x)
      {P.color (s.spoke i), P.color (s.spoke (i+1)), P.color (s.spoke (i+2))} →
    P.nu (s.spoke j) t = false

end Post

/-- The carrier. Its sites are the source of `proj`; its target is the
physical plane, on which positions etc. are defined. The application
also controls how close `proj` remains to the identity (`Carrier.Close`). -/
structure Carrier (P : Post) where
  proj : ℂ → ℂ
  proper : IsProperMap proj
  pal : ℂ → Set P.Token
  closed : IsClosed {p : ℂ × P.Token | p.2 ∈ pal p.1}
  nonempty : ∀ x, (pal x).Nonempty
  card : ∀ x, (pal x).encard ≤ 3
  position : ∀ ⦃x t⦄, t ∈ pal x → P.Pos t (proj x)
  edge : ∀ ⦃x s t⦄, s ∈ pal x → t ∈ pal x → s ≠ t → P.Edge s t
  aa : ∀ ⦃x s t u⦄, s ∈ pal x → t ∈ pal x → u ∈ pal x →
    s ≠ t → P.color s = P.color t → P.color s ≠ P.color u →
    ∃ J, P.AA s t J ∧ P.color u ∈ J
  /-- Rule at full exterior multiplicity used for the limiting frontier. -/
  co_live : ∀ ⦃x s t⦄, (P.exPal (proj x)).card = 4 → s ∈ pal x → t ∈ pal x →
    ∀ y, dist y (proj x) = 1 → ¬P.raw y ⊆ {P.color s, P.color t}
  tame_tri : P.Tame → ∀ ⦃I : Finset Color⦄, I.card = 3 →
    ∀ ⦃x⦄, P.HasColors (pal x) I → proj x ∈ P.Outside ∧ ∀ t ∈ pal x, P.Occ t (proj x)

  center_connected : ∀ ⦃c⦄, P.Center c → IsConnected {x | c ∈ pal x}
  center_pos : ∀ ⦃c⦄, P.Center c → ∀ ⦃z⦄, P.Pos c z → ∃ x, proj x = z ∧ c ∈ pal x
  wedge : ∀ ⦃c⦄, P.Center c → ∀ ⦃x s t⦄, c ∈ pal x → s ∈ pal x → t ∈ pal x →
    c ≠ s → c ≠ t → s ≠ t →
    Post.Junction pal x c s t ∨ Post.Junction pal x c t s
  star (c : P.Token) (hc : P.Center c) : P.Star c
  adapted (c : P.Token) (hc : P.Center c) : (star c hc).Adapted pal

  dust : Set ℂ
  closed_dust : IsClosed dust
  isDust_dust : Dust dust
  fresh_dust : ∀ ⦃x⦄, x ∈ dust → ∀ᶠ y in 𝓝 x, InjOn P.color (pal y)
  compare : ∀ ⦃δ : ℝ⦄, 0 < δ → ∀ ⦃U⦄, IsOpen U → dust ⊆ U →
    ∃ B : P.Comparison δ, P.Controls B pal U

/-- Local carrier coordinates approximate physical coordinates with given error. -/
def Carrier.Close {P} (C : Carrier P) (ε : ℝ) : Prop := ∀ x, dist x (C.proj x) < ε

def Post.HasCarriers (P : Post) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : Carrier P, C.Close ε

end
end OAI.Geometry.PlaneColoring
