module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Fuse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Prices
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rates

/-!
# Catalyst–noise geometry
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {I : Batch}


open HB

/-- Pair of marked seams. We store both facing the star center:
b : x ← y, g : x ← z. Our Fuse will work with g reversed. -/
structure Cable (I : Batch) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] where
  b : HS I G
  g : HS I G
  fare : HB I

namespace Cable
variable {p : Panel G}

/-- Valid for crossing tests. -/
structure OK (c : Cable I G) (p : Panel G) : Prop where
  pigment : ∃ t, Broad p.P c.b t
  buzz : Noise c.g
  rate : (Sample p.P c.b ∧ c.fare = cubeFee) ∨ c.fare = natScale^5

structure Rich (c : Cable I G) (p : Panel G) : Prop where
  sample : Sample p.P c.b
  noise : NoiseStrong p.P c.g
  fare : c.fare = cubeFee

theorem Rich.ok {c : Cable I G} (r : c.Rich p) : c.OK p :=
  ⟨⟨_,r.sample.broad⟩, r.noise.noise, Or.inl ⟨r.sample,r.fare⟩⟩

abbrev fuse (c : Cable I G) (S : Finset (Place ℚ)) (x y z : ℕ) : Fuse I G x y z :=
  ⟨⟨c.b,pike S x c.fare⟩,⟨turn c.g, ice S z⟩⟩

namespace OK
variable {c : Cable I G} (S : Finset (Place ℚ)) {x y z : ℕ}

open scoped Studio.Slices Studio.RowGrowth

theorem thickB (h : c.OK p) (ne : x ≠ y) (z : ℕ) :
    (c.fuse S x y z).b.Thick (Envoy S) := by
  obtain ⟨_,b⟩ := h.pigment
  have k : Envoy S x y (c.b+c.b) (pike S x c.fare) := by
    rcases h.rate with ⟨s,e⟩ | e
    · rw [e]
      exact (s.pencil I.oneBlock).envoy_double ne (by row_growth [])
    · rw [e]
      exact b.envoy_double ne (pow_le_pow_right₀ natScale_ge_one (by decide))
  exact ⟨b.nonneg,k.single b.nonneg,k⟩

theorem thickG (h : c.OK p) (ne : x ≠ z) (y : ℕ) :
    (c.fuse S x y z).g.Thick (Envoy S) := by
  have nn : 0 ≤ turn c.g := turn_nonneg.mpr h.buzz.nonneg
  have k : Envoy S z x (turn c.g + turn c.g) (ice S z) := by
    unfold ice coin
    rw [← map_add, ← pike_add]
    exact (h.buzz.envoy_double ne (by row_growth [])).turn
  exact ⟨nn, k.single nn, k⟩

theorem cheapG (h : c.OK p) (ne : x ≠ z) :
    Envoy S z x (turn c.g) (coin S z) :=
  (h.buzz.envoy ne (by row_growth [])).turn

theorem b_nonneg (h : c.OK p) : 0 ≤ c.b :=
  h.pigment.choose_spec.nonneg

theorem b_short (h : c.OK p) : c.b.Short :=
  h.pigment.choose_spec.short

theorem cheapB (h : c.OK p) : c.fare ≤ natScale ^ 5 := by
  rcases h.rate with ⟨_,e⟩ | e
  · rw [e]
    row_growth []
  · exact e.le

end OK

theorem flagG (c : Cable I G) (S : Finset (Place ℚ)) (x y z : ℕ) :
    (c.fuse S x y z).g.flag = seam x z c.g :=
  seam_turn ..

theorem flagB (c : Cable I G) (S : Finset (Place ℚ)) (x y z : ℕ) :
    (c.fuse S x y z).b.flag = seam x y c.b := rfl

end Cable

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
