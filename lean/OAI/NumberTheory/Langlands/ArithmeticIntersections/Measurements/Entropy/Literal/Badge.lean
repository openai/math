module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Pigment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI

/-!
# Order tags on cells

For noncentral cells the sector-dependent condition uses saturation.
For central cells the condition is much simpler: a central tag
of positive order forces zero value at *every label*.

For the connection with joint Witt projections see Central.lean.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {L M X : Type} [Finite L] [Finite M] [Finite X]

/-- Cell color tag (color automorphism absorbed in the embedding). -/
def Seal (s : Raster V L) (A : Set (V.B.sample p)) (a : Apt V.N)
    (x : L → X) (y : X → 𝓞 K) (e : K →+* Cp p) (m : ℕ) (d : Cell Plane) : Prop :=
  (d.IsCentral → 0 < m → ∀ l, y (x l) = 0) ∧
  (¬d.IsCentral → Saturated s A a x (Reading.arith e m y) d)

lemma Retains.seal [ProfileAPI] {s : Raster V L} {t : Raster V M}
    {f : M → L} {c : Code L} (h : Retains s t f c)
    {A : Set (V.B.sample p)} {a : Apt V.N} {x : L → X} {y : X → 𝓞 K}
    {e : K →+* Cp p} {m d} (hx : info x ≤ c) (cv : Cell.CompactVert d)
    (b : Seal s A a x y e m d) :
    Seal t A a (x ∘ f) y e m d :=
  ⟨fun hd hm l => b.1 hd hm (f l), fun hd => h hx (Reading.valid_branch ..) hd cv (b.2 hd)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
