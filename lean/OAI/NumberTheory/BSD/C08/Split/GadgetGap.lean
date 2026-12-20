module

public import OAI.NumberTheory.BSD.C08.Split.Measure
public import OAI.NumberTheory.BSD.C08.Split.Channel
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.MRP.Catalyst.Defs
public import Mathlib.Topology.MetricSpace.IsometricSMul

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C08.Split

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

section

/-- A finite target for repair (typically transferred to this category).
`event J` is the cut where one reads an outcome in J. -/
structure Target {C : Stage} [C.Tensor] (T : C.Obj) (L : ℕ) (K : Type) where
  val : Fin L → K
  event : Set (Fin L) → (T ⊗ₒ T).Cut

variable {K : Type} {L : ℕ}

variable {C : Stage} [C.Full] [C.Tensor] {T : C.Obj}

def Measurement.target (M : Measurement (T ⊗ₒ T) L K) : Target T L K where
  val := M.val
  event J := ⨆ l ∈ J, (M.p l).range

end

variable {C : Stage} [C.Tensor] {A S T B W R : C.Obj}

/-- Two rows incongruent with exchange only by a low-rank error. -/
def exchangeError (q : A ⊗ₒ S ⟶ₒ B) (r : B ⊗ₒ S ⟶ₒ R) (σ : R.End) :
    A ⊗ₒ S ⊗ₒ S ⟶ₒ R :=
  (r ∘ₒ withTail q S) - (σ ∘ₒ (r ∘ₒ withTail q S) ∘ₒ A.id ⊗ₕ (S.braid S).hom)

def predSlot (A S T W : C.Obj) : Slot (A ⊗ₒ T) (A ⊗ₒ S ⊗ₒ T ⊗ₒ W) :=
  (Slot.id A).tens ((Slot.right S _).comp (Slot.left T W))

variable {L N : ℕ}

/-- On each of the link cuts, the predictor is well approximated (after passing
through `q`) by the scalar corresponding to that link value. Pay relative to
the volume of `B`, i.e. the would-be fraction of information making it through
`q`. -/
def Predicts (q : A ⊗ₒ S ⟶ₒ B) (p : (S ⊗ₒ T ⊗ₒ W).End)
    (F : Fin N → (A ⊗ₒ T).Cut) (ξ : ℝ) : Prop :=
  ∀ k : Fin N,
    len ((feed q (p - (k.val : (S ⊗ₒ T ⊗ₒ W).End))).map ((predSlot A S T W).cut (F k))) ≤ ξ * B.vol

/-- Four link values, in path order: T₁ -- A₁ -- T₃ -- A₂ -- T₂. -/
abbrev Quad (N : ℕ) := Fin N × Fin N × Fin N × Fin N

namespace Quad

/-- Four-link test space. -/
abbrev space (A T : C.Obj) := ((A ⊗ₒ T) ⊗ₒ (A ⊗ₒ T)) ⊗ₒ T

variable (A T) in
def pair : Slot (T ⊗ₒ T) (space A T) :=
  (Slot.left _ T).comp ((Slot.right A T).tens (Slot.right A T))

variable (A T) in
def one : Slot (A ⊗ₒ T) (space A T) :=
  (Slot.left _ T).comp (Slot.left ..)

variable (A T) in
def two : Slot (A ⊗ₒ T) (space A T) :=
  ((Slot.left _ _).comp (Slot.left A T)).tens (Slot.id T)

variable (A T) in
def three : Slot (A ⊗ₒ T) (space A T) :=
  ((Slot.right _ _).comp (Slot.left A T)).tens (Slot.id T)

variable (A T) in
def four : Slot (A ⊗ₒ T) (space A T) :=
  (Slot.left _ T).comp (Slot.right ..)

/-- Simultaneous readout. -/
def read (F : Fin N → (A ⊗ₒ T).Cut) (i : Quad N) : (space A T).Cut :=
  (one A T).cut (F i.1) ⊓ (two A T).cut (F i.2.1) ⊓
  (three A T).cut (F i.2.2.1) ⊓ (four A T).cut (F i.2.2.2)

def value {K : Type} [Group K] (d : Fin N → K) (i : Quad N) : K :=
  (d i.1)⁻¹ * d i.2.1 * (d i.2.2.1)⁻¹ * d i.2.2.2

end Quad

variable {K : Type} [Group K] [MetricSpace K] [C.Full]

/-- Four-link readouts recover the original measurement up to Prokhorov error ε. -/
def Recovers (t : Target T L K) (d : Fin N → K)
    (F : Fin N → (A ⊗ₒ T).Cut) (ε : ℝ) : Prop :=
  ∀ J : Set (Fin L),
    gap ((Quad.pair A T).cut (t.event J))
      (⨆ i : Quad N, ⨆ (_ : ∃ l ∈ J, dist (t.val l) (i.value d) < ε),
        Quad.read F i) ≤ ε

/-- Two-block data. Think of S as the input symbol of a row (plus randomness);
q feeds a symbol, compressing to the image B. Then r feeds another. σ expresses
swapping the two symbols in the final output. -/
structure Kit (t : Target T L K) (d : Fin N → K) (ε ξ ζ : ℝ) where
  A : C.Obj
  S : C.Obj
  W : C.Obj
  B : C.Obj
  R : C.Obj
  vol_A : A.vol = 1
  vol_S : S.vol = 1
  vol_W : W.vol = 1
  vol_B : B.vol ∈ Set.Icc (1 / L : ℝ) 1
  vol_R : R.vol ≤ 2
  q : A ⊗ₒ S ⟶ₒ B
  r : B ⊗ₒ S ⟶ₒ R
  σ : R.End
  exchange : (exchangeError q r σ).rk ≤ ζ
  F : Fin N → (A ⊗ₒ T).Cut
  p : (S ⊗ₒ T ⊗ₒ W).End
  predicts : Predicts q p F ξ
  recovers : Recovers t d F ε

/-- Two-block gadget, including both channel estimates. -/
structure Gadget (t : Target T L K) (d : Fin N → K) (ε ξ ζ : ℝ) extends Kit t d ε ξ ζ where
  channel_q : Channel q B.vol ζ
  channel_r : Channel r B.vol ζ

class GadgetGap : Prop where
  exists_gadget (K : Type) [Group K] [MetricSpace K] [CompactSpace K]
      [IsIsometricSMul K K] [IsIsometricSMul Kᵐᵒᵖ K] (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ ξ : ℝ, 0 < ξ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, 0 < L →
        ∃ α : ℝ, 0 < α ∧
          ∀ (C : Stage) [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
            [C.Rational] [MRP.Catalyst C],
            (∀ x : ℝ, 0 < x → ∃ X : C.Obj, X.vol = x) →
            ∀ (T : C.Obj), T.vol = 1 → ∀ M : Measurement (T ⊗ₒ T) L K, Good7 M δ α →
              ∃ d : Fin N → K, ∀ ζ : ℝ, 0 < ζ → Nonempty (Gadget M.target d ε ξ ζ)

end OAI.NumberTheory.BSD.C08.Split
