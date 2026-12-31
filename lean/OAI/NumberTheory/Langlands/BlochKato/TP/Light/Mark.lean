module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Cover

/-!
# Light: marker API

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D]
/-- The y increment b misses any propagated marker a by its place. -/
inductive Miss : Pole K → Pole K → Prop
  | anchor (u : Anchor K) (t : Pin) (ht : 0 ≤ t) : Miss (Pole.anchor u) (Pole.pin K t)
  | coin (v : Place ℚ) (h : ℝ) (b : Pole K) (hb : Pole.pin K (Pin.base v) ⊓ b = 0) :
      Miss (Light.coin K v h) b

namespace Film
variable (p : Film K E A D)

def marked (F : Profile K) (a : Pole K) (d : D) : Submodule E.R A :=
  p.z F d ⊔ p.w (d - p.x a)

/-- Width test both axes. -/
def Wide (r : ℝ) (d : D) : Prop := r < p.u d ∧ r < p.v d

def turn : Film K E A D where
  x := p.y
  y := p.x
  u := p.v
  v := p.u
  f := p.f
  w := p.w
  z F := p.z F.dual


/-- Abstract marker claims, to be proved for lit films.
'f' is the spectator factor. x and y can be swapped via turn. -/
structure Marks (R : Rates K) : Prop where
  turn : p.turn.Lit R
  cover {F r d a b} : R.Rated F r → 0 ≤ a → 0 ≤ b → Covered F a b →
    p.Wide r (d - p.x a) →
    p.w (d - p.y b) ≤ p.marked F a d
  stable {F r d a h b} : R.Rated F r → a ⊓ h = 0 → Miss a b →
    p.Wide r (d - p.x a) →
    p.w d ⊓ p.marked F a (d + p.x h + p.y b) = p.marked F a d ∧
    p.w d ⊔ p.marked F a (d + p.x h + p.y b) = p.w (d + p.x h + p.y b)
  critical {F r d a h b} : R.Rated F r → a ⊓ h = 0 → Miss a b →
    p.u d = Pole.width a → p.v d = F.moment →
    p.Wide r (d + p.x h + p.y b - p.x a) →
    p.w d ⊓ p.marked F a (d + p.x h + p.y b) = ⊥ ∧
    p.w d ⊔ p.marked F a (d + p.x h + p.y b) = p.w (d + p.x h + p.y b)
  detect {F d z} : Gentle F → z ∈ p.w d →
    (∀ a : Anchor K, 0 ≤ a → ∃ h b : Pin, 0 ≤ h ∧ 0 ≤ b ∧
      z ∈ p.marked F (Pole.anchor a) (d + p.x (Pole.pin K h) + p.y (Pole.pin K b))) →
    z ∈ p.z F d
  divide {F r d a b x y} : R.Rated F r → a ⊓ b = 0 → p.Wide r d →
    x ∈ p.w (d + p.x a) → y ∈ p.w (d + p.x b) →
    x - y ∈ p.z F (d + p.x a + p.x b) →
    ∃ z ∈ p.w d, x - z ∈ p.z F (d + p.x a) ∧ y - z ∈ p.z F (d + p.x b)

end Film

/-- Marker API assumed by clients; to be proved for valid Rates. -/
def MarkAPI (R : Rates K) : Prop :=
  ∀ {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
    {D : Type} [AddCommGroup D] {p : Film K E A D},
    p.Lit R → p.Marks R

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
