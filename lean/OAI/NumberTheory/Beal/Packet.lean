module
public import OAI.NumberTheory.Beal.WindowPrice.Test
public import OAI.NumberTheory.ABC.LogRootDiscriminant
public import OAI.NumberTheory.Beal.Angle

@[expose] public section
noncomputable section

open NumberField
open scoped Matrix BigOperators

namespace OAI.NumberTheory.Beal
open WindowPrice Cone

namespace Angle

/-- Share-expanded half-frequency marker band for the leaf windows producing
jets on band `D`. -/
def leaf (g : Angle) (D : Band) : Band where
  lo := (1 - g.η) / 2 * D.lo
  hi := (1 + g.η) / 2 * D.hi
  pos := mul_pos (by linarith [g.small]) D.pos
  lt := by
    have := g.pos
    exact mul_lt_mul'' (by linarith) D.lt (by linarith [g.small]) D.pos.le

variable (g : Angle)

/-- Standard ambient to middle cut. -/
@[simps] def cut : Cut := ⟨g.all, g.mid, g.mid_le⟩

@[simp] theorem leaf_lo (D : Band) : (g.leaf D).lo = (1 - g.η) / 2 * D.lo := rfl

@[simp] theorem leaf_hi (D : Band) : (g.leaf D).hi = (1 + g.η) / 2 * D.hi := rfl

end Angle

section
variable (K : Type) [Field K] (q : ℕ) (A : Type)

/-- Input signal and alphabet. -/
structure Leaf where
  α : Type
  [fin : Fintype α]
  [ne : Nonempty α]
  sig : α → Fin q → 𝓞 K

attribute [instance] Leaf.fin Leaf.ne

/-- Preliminary matrix and wrap-around scalar determine the gate. -/
structure Stage where
  δ : 𝓞 K
  M : Matrix (Fin q) (Fin q) (𝓞 K)

/-- Whole array of packets. -/
structure Packet where
  angle : Angle
  stage : Stage K q
  leaf : A → Leaf K q

/-- Slot. Input signal is conjugated by `σ⁻¹` and read across `angle.leaf band`. -/
@[ext] structure Slot (K : Type) [Field K] [CharZero K] where
  σ : K ≃ₐ[ℚ] K
  /-- Target band. -/
  band : Band

end

variable {K : Type} [Field K] {q : ℕ} {A : Type}

namespace Leaf
variable [NumberField K] (R : Leaf K q)

/-- Width (Ω in planning). -/
def width : ℝ := Real.log (Fintype.card R.α) / (q * (Module.finrank ℚ K : ℝ))

def Shaped (ε : ℝ) : Prop :=
  Real.log (1 + 𝔼 i, 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ (R.sig x i)‖ ^ 2) / 2 ≤
    R.width + OAI.NumberTheory.ABC.logRootDiscriminant K / 2 - Real.log (2 * Real.pi * Real.exp 1) / 2 + ε
end Leaf

namespace Stage
variable (S : Stage K q)

/-- Twisted cyclic convolution. -/
def mul (x y : Fin q → 𝓞 K) (k : Fin q) : 𝓞 K :=
  ∑ i, ∑ j,
    if i.val + j.val = k.val then x i * y j
    else if i.val + j.val = k.val + q then S.δ * (x i * y j) else 0

/-- Bilinear gate. -/
def gate (x y : Fin q → 𝓞 K) : Fin q → 𝓞 K :=
  S.mul (S.M *ᵥ x) (S.M *ᵥ y)

/-- Size tolerance `c` for this gate and alphabet. -/
structure Tame [NumberField K] (R : Leaf K q) (c : ℝ) : Prop where
  input (σ : K →+* ℂ) (x : R.α) (i : Fin q) :
    ‖σ (R.sig x i)‖ ≤ Real.exp (R.width + c)
  output (σ : K →+* ℂ) (x y : R.α) (i : Fin q) :
    ‖σ (S.gate (R.sig x) (R.sig y) i)‖ ≤ Real.exp (2 * R.width + c)
end Stage

namespace Packet
variable (P : Packet K q A)

abbrev Assign := ∀ a, Bool → (P.leaf a).α

/-- Independent variables. -/
def env [Finite A] : Env P.Assign :=
  .pi fun a => .pi fun b => .atom (P.angle.side b) (P.leaf a).α

def sig (a : A) (b : Bool) (i : Fin q) (x : P.Assign) : 𝓞 K :=
  (P.leaf a).sig (x a b) i

/-- Output. -/
def out (a : A) (i : Fin q) (x : P.Assign) : 𝓞 K :=
  P.stage.gate ((P.leaf a).sig (x a false)) ((P.leaf a).sig (x a true)) i

/-- Linear combination of outputs. -/
def row [Fintype A] (u : A → 𝓞 K) (i : Fin q) (x : P.Assign) : 𝓞 K :=
  ∑ a, u a * P.out a i x

section
variable [Finite A]

theorem typed_proj (a : A) (b : Bool) :
    P.env.Typed (P.angle.side b) (fun x => x a b) :=
  fun _ _ h => h a b le_rfl

theorem typed_sig (a : A) (b : Bool) (i : Fin q) :
    P.env.Typed (P.angle.side b) (P.sig a b i) :=
  (P.typed_proj a b).post (fun x => (P.leaf a).sig x i)

theorem typed {Y : Type} (f : P.Assign → Y) :
    P.env.Typed P.angle.all f :=
  fun _ _ h => congrArg f (funext fun a => funext fun b => h a b (P.angle.side_le b))

theorem typed_out (a : A) (i : Fin q) : P.env.Typed P.angle.all (P.out a i) :=
  P.typed _

end

theorem typed_row [Fintype A] (u : A → 𝓞 K) (i : Fin q) :
    P.env.Typed P.angle.all (P.row u i) :=
  P.typed _

section

variable [NumberField K] [Fintype A]

def markerWin (a : A) (s : Slot K) (b : Bool) (i : Fin q) : Win K P.env :=
  Win.marker (P.angle.side b) (fun x => s.σ⁻¹ • P.sig a b i x)
    ((P.typed_sig a b i).post (s.σ⁻¹ • ·))

/-- Mark one slot on both leaves. -/
def marker (a : A) (s : Slot K) (h : ℝ) : Test K P.env :=
  ∑ b : Bool, ∑ i : Fin q, Test.win (P.markerWin a s b i) (P.angle.leaf s.band) h

/-- Mark slots on the packet leaves. -/
def markers (s : A → Multiset (Slot K)) (h : ℝ) : Test K P.env :=
  ∑ a, ((s a).map (fun z => P.marker a z h)).sum

def rowTap (u : A → 𝓞 K) (i : Fin q) (m : ℕ) : Tap K P.env :=
  ⟨P.angle.cut, P.row u i, P.typed_row u i, m⟩

/-- Tap all batch coordinates of the row, exactly or modulo `m`. -/
def tap (u : A → 𝓞 K) (h : ℝ) (m : ℕ := 0) : Test K P.env :=
  ∑ i, Test.tap (P.rowTap u i m) h

/-- Array of taps after taking linear combinations. -/
def taps (B : Matrix A A (𝓞 K)) (h : A → ℝ) (m : ℕ := 0) : Test K P.env :=
  ∑ a, P.tap (B a) (h a) m
end

end Packet
end OAI.NumberTheory.Beal
