module

public import OAI.NumberTheory.BSD.C14.Cost.Link
public import OAI.NumberTheory.BSD.C14.Tape.Tensor
public import OAI.NumberTheory.HeckeWeil.JM.Layer
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.JM
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen BigOperators

namespace OAI.NumberTheory.BSD.C14.Loom

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {w : Word A}
  (K : Frames w) {ι κ : Type} [Fintype ι] (S : X.Sector ι κ)
  (W : Sites A)

/-- Neutral tape output. -/
structure Lamp (a : Sites A) where
  lam : (κ → K.B.X) → K.B.X
  on {n f} : n ⊆ W → (∀ k, K.B.Step n (f k)) →
    K.B.On (a ∪ n) (lam f)
  neutral {f} : (∀ k, K.B.Step W (f k)) → K.B.Neutral (lam f)
  trace {f} : (∀ k, K.B.Step W (f k)) →
    len (lam f) = 𝔼 i, len (f (S.key i))
  mono {f f'} : (∀ k, K.B.Step W (f k)) → (∀ k, K.B.Step W (f' k)) →
    (∀ k, f k ≤ f' k) → lam f ≤ lam f'
  cash {f} : (∀ k, K.B.Step W (f k)) → ∀ c : ℝ,
    lam (fun k => shift (f k) c) = shift (lam f) c
  act {f} {g : Gate} {s : Finset ℕ} : (∀ k, K.B.Step W (f k)) →
    g.On s → bits s ⊆ W →
    lam (fun k => K.B.act g (f k)) = K.B.act g (lam f)
  add {n m f b} : n ⊆ W → m ⊆ W → Disjoint n m →
    (∀ k, K.B.Step n (f k)) → K.B.Split m b →
    lam (fun k => cadd (f k) b) = cadd (lam f) b

/-- Slot outputs. -/
structure Panel {B : Box} {d : Sites A} (e : K.Generic (X.slot B 0).fiber d) where
  Λ : (κ → K.B.X) → K.B.X
  paint : (κ → K.B.X) → K.B.X

  on {n f} : n ⊆ W → (∀ k, K.B.Step n (f k)) → K.B.On (d ∪ n) (Λ f)
  cap {f u v} : (∀ k, K.B.Step W (f k)) →
    (∀ i, InCap u v (shift (f (S.key i)) (S.score i))) → InCap u v (Λ f)
  mono {f f'} : (∀ k, K.B.Step W (f k)) → (∀ k, K.B.Step W (f' k)) →
    (∀ k, f k ≤ f' k) → Λ f ≤ Λ f'
  cash {f} : (∀ k, K.B.Step W (f k)) → ∀ c : ℝ,
    Λ (fun k => shift (f k) c) = shift (Λ f) c
  act {f} {g : Gate} {s : Finset ℕ} : (∀ k, K.B.Step W (f k)) →
    g.On s → bits s ⊆ W →
    Λ (fun k => K.B.act g (f k)) = K.B.act g (Λ f)
  edge {f} : (∀ k, K.B.Step W (f k)) → ∀ {C : Box} (h : C ≤ B),
    value (e.send (X.part h)) (Λ f) =
      len (e.send (X.part h)) * 𝔼 i, len (f (S.key i))
  paint_on {n f} : n ⊆ W → (∀ k, K.B.Step n (f k)) → K.B.On (d ∪ n) (paint f)
  paint_cap {f u v} : (∀ k, K.B.Step W (f k)) →
    (∀ i, InCap u v (shift (f (S.key i)) (S.score i))) → InCap u v (paint f)
  rect {f} : (∀ k, K.B.Step W (f k)) → ∀ i t,
    e.send (S.cell B i) ⊓ cut (f (S.key i)) t ≤ cut (paint f) (S.score i + t)

/-- Slot charge on a marker ("J"). -/
def turned {σ : Type} [Fintype σ] (b : Blocks K.B.L σ) (g : σ → Gate)
    (C : K.B.X) (P : ℝ) (D : K.B.L) : K.B.X :=
  b.mix (fun j => K.B.act (g j) (shift (cadd C (dil P (indic D))) (-P)))

/-- Pairing deficit against a slot witness U (in the bank) and a cut R
(the part from a subband). -/
def Fair (U : K.B.L) (Λ J : K.B.X) (bias : ℝ) (R : K.B.L) : Prop :=
  value (R ⊓ U) Λ - value (R ⊓ U) J ≤ bias * len R

/-- Spectators in the lift bound. -/
structure Scene (v : A.Place) (σ : Type) [Fintype σ] where
  (Z N I : A.Bundle)
  (z n i : Sites A)
  ni : Disjoint n i
  zni : Disjoint z (n ∪ i)
  sub : z ∪ (n ∪ i) ⊆ W
  fz : K.Frame Z z
  fn : K.Frame N n
  fi : K.Frame I i
  D : I.DCut
  good : I.DGood D
  block : σ → Z.DCut
  block_good (j) : Z.DGood (block j)
  span {t : ℝ} (ht : 0 < t) : Finset.univ.sup (fun j => v.dspec t Z (block j)) = ⊤
  b : Blocks K.B.L σ
  part (j) : b.block j = fz.send (block j)
  g : σ → Gate
  s : Finset ℕ
  on (j) : (g j).On s
  support : bits s ⊆ n ∪ i

namespace Scene

variable {K W} {v : A.Place} {σ : Type} [Fintype σ] (R : Scene K W v σ)

abbrev bundle := R.Z ⊗ᵦ (R.N ⊗ᵦ R.I)
abbrev sites := R.z ∪ (R.n ∪ R.i)
abbrev marker := R.fi.send R.D

def frame : K.Frame R.bundle R.sites :=
  R.fz.tens (R.fn.tens R.fi R.ni) R.zni

def extend {Y : A.G.Obj} {d : Sites A} (e : K.Generic Y d) (dis : Disjoint d W) :
    K.Generic (Y ⊗ₒ R.bundle.fiber) (d ∪ R.sites) :=
  e.tens R.frame.toGeneric (dis.mono_right R.sub)

/-- The extension frame on a tensor slot. -/
def slotFrame {B : Box} {d : Sites A}
    (e : K.Generic (X.slot B 0).fiber d) (dis : Disjoint d W) :
    K.Generic ((X.tensor R.bundle).slot B 0).fiber (d ∪ R.sites) :=
  R.extend e dis

end Scene

/-- The common comparison. -/
structure Comparison (Δ : ℝ) (a : Sites A) extends Lamp K S W a where
  slot {B : Box} {d : Sites A} (e : K.Generic (X.slot B 0).fiber d) (dis : Disjoint d W) :
    Panel K S W e
  turn {T : ℝ} {purse : Purse K.B} (hp : K.Lifted (V.place p) T purse)
      {B : Box} {P : ℝ} (hP : 0 < P) (hT : T ≤ B.depthLo p P)
      {σ : Type} [Fintype σ] (R : Scene K W (V.place p) σ)
      {f} (hf : ∀ k, K.B.Step R.n (f k))
      (fix : ∀ j k, K.B.act (R.g j) (f k) = f k)
      {d : Sites A} (e : K.Generic (X.slot B 0).fiber d) (dis : Disjoint d W)
      {U : (X.tensor R.bundle).Core B} (hU : (X.tensor R.bundle).Split U)
      {bias : ℝ} (hb : 0 ≤ bias)
      (fair : ∀ {C : Box} (h : Divide.Sub C B),
        Fair K ((R.slotFrame (X:=X) e dis).send U)
          ((slot e dis).Λ f)
          (turned K R.b R.g ((slot e dis).paint f) P R.marker)
          bias
          (e.send (X.part h.le))) :
    purse.turn R.b R.g (cadd (dil B.m⁻¹ (lam f)) (indic R.marker)) ≤
      2 / T * ((X.tensor R.bundle).fee B B.m U /
          ((X.tensor R.bundle).rho * B.m) + (bias + 2 * Δ) * B.band.upper) +
        len R.marker - len ((R.slotFrame (X:=X) e dis).send U) + Δ / B.m

class CompareThm : Prop where
  compare_slots {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} (ok : X.OK)
    {w : Word A} {K : Frames w}
    {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ]
    {S : X.Sector ι κ} (hS : S.OK)
    {Δ : ℝ} (hΔ : 0 < Δ) {a W : Sites A}
    (aux : K.Frame (X.tape Δ) a) (dis : Disjoint a W) :
      Nonempty (Comparison K S W Δ a)

end OAI.NumberTheory.BSD.C14.Loom
