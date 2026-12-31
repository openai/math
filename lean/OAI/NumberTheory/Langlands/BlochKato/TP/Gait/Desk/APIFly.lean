module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.APISun
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.APIDay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Wet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Pitch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Shape

/-!
# Rain: an AV transfer criterion

Take a batch signal in solution balls, two distinct active axes x, y,
and a fixed seam from y to x. At each of these axes assume

* blindness, and
* actual lifts of the ∞ prefix crops (through reach),
  i.e., pro-pulses within quasipolynomial error of
  the crop pulse scaled by pitch.

Rain asks that eventually, at the reduced modulus, these lifts satisfy
the Peel `Wet` criterion across the seam to any fixed finite depth h.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio CX Filter
open scoped TargetRingTC NNReal

namespace Desk

variable {epochIndex : Unit} [epoch : Epoch epochIndex]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
  (T : TanShift D.E) (U : Zoom T.target) (I : Batch)
variable {J : Type} [Fintype J] (r : Echo.Radar K J)

variable (D) in
abbrev Basket (x : ℕ) :=
  U.Obj fun n => I n → T.copy (D.tower (d.sun x (reachN n))).Full

local notation "C" => d.concerto B T r

def Catching (z : U.Obj (fun n => I n → (C).Score)) (x : ℕ)
    (g : J → d.Basket D T U I x) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ ω in U.env, let n := U.idx ω
    ∀ i j, let lane := fun k => U.rep z ω i x k j
      d.Blind B T x lane ∧
        (B.bass _).lat T (U.rep (g j) ω i) -
          (2 ^ Amp.beat n : ℕ) • d.crop B T x (reachN n) lane ∈
          (B.cloud T _).ball (f n).toNNReal

variable (D) in
abbrev pour (x : ℕ) (g : J → d.Basket D T U I x) (ω : U.Ω) (i : I (U.idx ω)) (σ : T.Ω) (j : J) :=
  ((D.tower _).proj (dg (U.idx ω)) (T.rep (U.rep (g j) ω i) σ)).val

def Rain : Prop :=
  ∀ {x y : ℕ} (_ : x ≠ y) (A : Finset ℕ) (_ : x ∈ A) (_ : y ∈ A)
    (h : ℕ) (e : Seam K) (_ : Postcard e)
    (_ : POL' (fun n => (Nat.card (I n) : ℝ)))
    (z : U.Obj (fun n => I n → (C).Score)) (b : ℝ≥0)
    (_ : ∀ᶠ ω in U.env, ∀ i, U.rep z ω i ∈ (C).Ball A (tests 0.06) b)
    (gx : J → d.Basket D T U I x) (gy : J → d.Basket D T U I y)
    (f : ℕ → ℝ) (_ : QP' f)
    (_ : d.Catching B T U I r z x gx f)
    (_ : d.Catching B T U I r z y gy f),
    ∀ᶠ ω in U.env, ∀ i, ∀ᶠ σ in T.env, let n := U.idx ω
      Peel.Wet r D dye d.v x y n h e (dg n)
        (d.pour D T U I x gx ω i σ)
        (d.pour D T U I y gy ω i σ)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
