module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Pair
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import Mathlib.RingTheory.Idempotents

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet OAI.NumberTheory.HeckeWeil.AR

section
variable (C : Sheet) [C.Tensor] [C.Length]

/-- After adding spectator `S`, an epi has subobject of domain mapping
nearly isomorphically onto target. -/
def ApproxSplit : Prop :=
  ∀ f : C.Arr, f.Epi → 0 < f.src.rk →
  ∀ ε : ℝ, 0 < ε →
  ∃ S : C.Ob, S.rk = 1 ∧ ∃ U : C.Cut, U ≤ (f.src * S).full ∧
    len (U ⊓ (f * S.id).ker) +
      ((f.tgt * S).rk - len ((f * S.id).map U)) ≤ ε * (f.src * S).rk

/-- Exact split epi property, used as assumption. -/
def SplitEpi : Prop :=
  ∀ f : C.Arr, f.Epi →
  ∃ S : C.Ob, 0 < S.rk ∧ ∃ g : C.Arr, (g :ₒ f.tgt * S ⟶ f.src * S) ∧
    (f * S.id) ⊚ g = (f.tgt * S).id

end

variable {C : Sheet} [C.Tensor] {K : Type} [MetricSpace K] [Group K] {L : Type}

variable [C.Length]

/-- Cubic forward-edge tests for approximate input cocycle measurement. -/
def Flat (δ α : ℝ) (X : C.Ob) (p : L → (X * X).End) (k : L → K) : Prop :=
  let a := fun i => (p i).arr * X.id
  let b := fun i => X.id * (p i).arr
  let s := X.id * X.swap X
  let c := fun i => s ⊚ a i ⊚ s
  let bnd := α * (X * X * X).rk
  (∀ i j, len (a i ⊚ b j - b j ⊚ a i) ≤ bnd) ∧
  (∀ i l, len (a i ⊚ c l - c l ⊚ a i) ≤ bnd) ∧
  (∀ j l, len (b j ⊚ c l - c l ⊚ b j) ≤ bnd) ∧
  (∀ i j l, δ < dist (k i * k j) (k l) → len (a i ⊚ b j ⊚ c l) ≤ bnd)

variable [C.Rectangle]

/-- Decoding quality. On the sum of the displayed intersections, one
can read off an approximate outcome via eigenvalue of d. -/
def Reads [Fintype L] (ε : ℝ) (X : C.Ob) (p : L → (X * X).End)
    (k : L → K) {J : Type} [Fintype J] (n : J ↪ ℕ) (v : J → K)
    (S H : C.Ob) (d : (X * S * (X * S) * H).End) : Prop :=
  (1 - ε) * (X * S * (X * S) * H).rk ≤
    ∑ j, len ((d - ↑(n j)).arr.ker ⊓ ((Slot.ampTest X S H).op
      (∑ l ∈ Finset.univ.filter (fun l => dist (k l) (v j) ≤ ε), p l)).arr.im)

/-- Low-rank commutator for the test d. -/
def LowComm (η : ℝ) (B H : C.Ob) (d : (B * B * H).End) : Prop :=
  let f := (Slot.test₁ B H).op d
  let g := (Slot.test₂ B H).op d
  len (f * g - g * f).arr ≤ η * (pairHost B H).rk

/-- Approximate commutation lemma. -/
def ApproxComm (C : Sheet) [C.Tensor] [C.Length] [C.Rectangle] : Prop :=
  SplitEpi C →
  ∀ (G : Type) [MetricSpace G] [CompactSpace G] [Group G],
    (∀ a b c : G, dist (a * b) (a * c) = dist b c) →
    (∀ a b c : G, dist (a * c) (b * c) = dist a b) →
  ∀ ε : ℝ, 0 < ε → ε < 1 →
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (I : Type) [Fintype I] [Nonempty I], ∃ α : ℝ, 0 < α ∧
  ∀ (X : C.Ob) (p : I → (X * X).End) (k : I → G),
    0 < X.rk → CompleteOrthogonalIdempotents p → Flat δ α X p k →
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (n : J ↪ ℕ) (v : J → G),
  ∀ η : ℝ, 0 < η →
  ∃ (S H : C.Ob) (d : (X * S * (X * S) * H).End), S.rk = 1 ∧ H.rk = 1 ∧
    Reads ε X p k n v S H d ∧ LowComm η _ _ d ∧
    LowComm η _ _ ((Slot.revTest _ _).op d)

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
