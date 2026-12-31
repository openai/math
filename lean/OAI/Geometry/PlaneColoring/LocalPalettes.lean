module

public import OAI.Geometry.PlaneColoring.ClosedCircularArc
public import OAI.Geometry.PlaneColoring.RegularCover
public import OAI.GeometricTopology.Continuum.Dust

/-!
# Local palettes and beams

The palette at a point records the closed color regions that contain it.
Unit-distance neighbors restrict which subsets of the palette are live. Beams
describe how a region is approached within a sector.
-/

open OAI.GeometricTopology.Continuum

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring

abbrev Palette := Finset Color

/-- A two-color palette is determined by any two distinct colors it contains. -/
lemma Palette.eq_pair {p : Palette} {a b : Color} (hc : p.card = 2) (ha : a ∈ p)
    (hb : b ∈ p) (hne : a ≠ b) : p = {a, b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  · rw [hc, Finset.card_pair hne]

/-- Two equal unordered pairs of colors agree in one of the two orders. -/
lemma Palette.pair_eq {a b c d : Color} (h : ({a, b} : Palette) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [← Set.pair_eq_pair_iff, ← Finset.coe_pair, ← Finset.coe_pair, h]

lemma Palette.ne_of_eq_pair {a b : Color} {p : Palette}
    (hp : p.card = 2) (he : p = {a, b}) : a ≠ b :=
  Finset.card_pair_eq_two_iff.mp (he ▸ hp)

lemma Palette.card_triple {a b c : Color} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Palette).card = 3 :=
  Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩

/-- Filter of beams at x pointing in direction t.
Eventually in this filter means in a sufficiently short and narrow open sector,
excluding the vertex. -/
def beam (x : ℂ) (t : ℝ) : Filter ℂ :=
  map (fun (p : ℝ × ℝ) => x + p.1 • ray p.2) (𝓝[>] 0 ×ˢ 𝓝 t)

/-- The adjacency e restricted to palette p is connected: every nontrivial
partition is crossed by an edge. The empty palette qualifies. -/
def PaletteConnected (p : Palette) (e : Color → Color → Prop) : Prop :=
  ∀ q : Palette, q ⊆ p → q.Nonempty → (p \ q).Nonempty →
    ∃ a ∈ q, ∃ b ∈ p \ q, e a b

namespace Cover

variable (H : Cover)

/-- Palette at x: colors present there. -/
def M (x : ℂ) : Palette := by
  classical
  exact Finset.univ.filter fun a => x ∈ H a

lemma mem_M {x : ℂ} {a : Color} : a ∈ H.M x ↔ x ∈ H a := by
  simp [M]

/-- Common locus of a set of colors. -/
def locus (p : Palette) : Set ℂ :=
  {x | p ⊆ H.M x}

/-- Colors appearing anywhere in s. -/
def used (s : Set ℂ) : Palette := by
  classical
  exact Finset.univ.filter fun a => ∃ x ∈ s, a ∈ H.M x

lemma mem_used {s : Set ℂ} {a : Color} : a ∈ H.used s ↔ ∃ x ∈ s, a ∈ H.M x := by
  simp [used]

/-- Live palettes. -/
def Live (x : ℂ) (p : Palette) : Prop :=
  p ⊆ H.M x ∧ ∀ y, dist x y = 1 → ¬ H.M y ⊆ p

lemma Live.mono {H : Cover} {x : ℂ} {p q : Palette} (h : H.Live x p) (hq : q ⊆ p) : H.Live x q :=
  ⟨hq.trans h.1, fun y hd hqp => h.2 y hd (hqp.trans hq)⟩

/-- Colors a,b are adjacent in the interface graph at x. -/
def Edge (x : ℂ) (a b : Color) : Prop :=
  a ≠ b ∧ ∀ U ∈ 𝓝 x, ¬ Dust (U ∩ (H a ∩ H b))

/-- Hard points: every color has a contact. -/
def Hard (x : ℂ) : Prop :=
  ∀ a ∈ H.M x, ∃ y, dist x y = 1 ∧ a ∈ H.M y

/-- A regular reading of p at angle t on S(x). -/
def Reading (x : ℂ) (t : ℝ) (p : Palette) : Prop :=
  ∀ᶠ s in 𝓝 t, H.M (x + ray s) = p

/-- Regular angles on S(x). -/
def Regular (x : ℂ) (t : ℝ) : Prop :=
  H.Reading x t (H.M (x + ray t))

/-- Membership in the family Gₓ of regular readings. -/
def Letter (x : ℂ) (p : Palette) : Prop :=
  ∃ t, H.Reading x t p

/-- Blockers at x: non-singleton regular readings on S(x). -/
def Blocker (x : ℂ) (p : Palette) : Prop :=
  H.Letter x p ∧ 2 ≤ p.card

end Cover

end OAI.Geometry.PlaneColoring
