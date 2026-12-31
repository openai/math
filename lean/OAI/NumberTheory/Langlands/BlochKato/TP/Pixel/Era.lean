module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Eligible
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Cover

/-!
# Pixel: geometry erasure and eligibility

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel


open Studio Light Real TimeGroup

section
variable {K : Type}

/-- In x dimensions, positive set in closed time interval, bounded by h. -/
structure Span (f : TimeGroup K → ℝ) (l u h : ℝ) : Prop where
  length : l ≤ u
  height : 0 ≤ h
  nonneg (z) : 0 ≤ f z
  upper (z) : f z ≤ h
  support (z) : 0 < f z → z.1.toAdd ∈ Set.Icc l u

end
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Duration sufficient for the x pin to pay for a y pin of duration a
at the same place v. -/
def debt (l u h : ℝ) (v : Place ℚ) (a : ℝ) :=
  10 * (h * (u-l + v.period + 1) + a * exp (-l))

def stamp (S : Finset (Place ℚ)) (a : ℝ) : Pin :=
  ∑ v ∈ S, a • Pin.base v

def Toll (l u h : ℝ) (s t : Pin) : Prop :=
  ∀ x : PinPoint, 0 < s x →
    ∀ y : PinPoint, y.rational = x.rational →
      debt l u h x.rational (s x) ≤ t y

/-- Wind resonant places. -/
def Resonant (Δ : ℝ) (v : Place ℚ) : Prop :=
  v.period = 0 ∨ ∃ k : ℤ, |Δ - k*v.period| ≤ 1/2

variable (K) in
structure EraAPI : Prop where
  coupon {F : Profile K} {l u h s t} : Gentle F → Span F.dual l u h →
    0 ≤ s → 0 ≤ t → Toll l u h s t →
    Covered F (Pole.pin K s) (Pole.pin K t)
  erase {i j} {p : Seam K} {l u h s t} : i ≠ j → Span p l u h →
    0 ≤ s → 0 ≤ t → Toll l u h s t →
    Eligible (seam i j p) (mark j (Pole.pin K s)) (mark i (Pole.pin K t))
  wind {i j} {p q : Seam K} {c d h k} {t : Pin} :
    i ≠ j → Span p (c-1/4) (c+1/4) h → Span q (d-1/4) (d+1/4) k →
    2 ≤ c-d → 0 ≤ t →
    (∀ x : PinPoint, Resonant (c-d) x.rational → 20 * (c-d) * max h k ≤ t x) →
    Eligible (seam i j p) (seam i j q) (mark i (Pole.pin K t))
  plateau {i j} {p : Seam K} {v : Place ℚ} {x y} :
    i ≠ j → 0 ≤ p → (∃ T, p.InBox T) →
    0 ≤ x → 0 ≤ y → 0 < v.period →
    (∃ c, ∀ a : TimeGroup K, a.1.toAdd ∈ Set.Ico c (c + v.period) →
      max (2*x) (2*y / scale a) ≤ v.period * p a) →
    Eligible (mark i (coin K v x)) (mark j (coin K v y)) (seam i j p)
  table {F : Profile K} : Gentle F → ∀ S : Finset (Place ℚ), ∃ C : ℝ, 1 ≤ C ∧
    ∀ G : Profile K, Gentle G → G ≤ F → ∀ v ∈ S, ∀ a b, 1 ≤ a → C * a ≤ b →
      Covered G (coin K v a) (coin K v b)
  pass {i j} {p : Seam K} :
    i ≠ j → 0 ≤ p → (∃ T, p.InBox T) →
    ∀ b, ∃ a c d e : Pole K,
      a ⊓ c = 0 ∧ d ⊓ e = 0 ∧ b ≤ Pole.width a ∧ b ≤ Pole.width c ∧
      Eligible (seam i j p) (mark i a) (mark j d) ∧
      Eligible (seam i j p) (mark i c) (mark j e)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
