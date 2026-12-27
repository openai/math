module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Width
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Tag

/-!
## Catalytic tag elimination: statement

This is the interface of the catalytic part of the dimension argument.
It turns a kernel for repeated workers equipped with a tag call
into an approximation using only ordinary trivalent gates, with blocks of
workers and tiny descriptors (settings for those blocks).

The estimate has two kinds of error:
* gaps on the full rail tensor, i.e. errors costing *strictly less*
  than full rail space, with controlled dyadic denominator;
* numerical tail errors, negligible in prescribed ranges of digits.
See `Approx` for definitions.

All as part of a mathematical contradiction argument. As throughout this
project, small trivalent descriptions do not mean quick evaluation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

namespace Cataly

/-- Descriptor label space. Permutations are reported by worker-at-location. -/
@[ext] structure Desc (p : Params) (I J O : Type) where
  perm : I × J → Fin p.T
  opt : I → O
  exponent : ℤ
  bijective : Function.Bijective perm
  abs_exponent : exponent.natAbs ≤ p.S

namespace Desc

variable {p : Params} {I J O : Type}

def raw (d : Desc p I J O) := (d.perm, d.opt, d.exponent)

lemma inj : Function.Injective (raw (p := p) (I := I) (J := J) (O := O)) := by
  intro x y h
  simp only [raw, Prod.mk.injEq] at h
  exact Desc.ext h.1 h.2.1 h.2.2

instance instView [View O] : View (Desc p I J O) := View.comap raw inj

lemma wired_raw [View O] : Wired (raw (p := p) (I := I) (J := J) (O := O)) := Wired.comap raw inj

section
variable [Finite I] [Finite J] [Finite O]

instance instFinite : Finite (Desc p I J O) :=
  let send : Desc p I J O → (I × J → Fin p.T) × (I → O) × Fin (2*p.S + 1) :=
    fun d => (d.perm, d.opt, ⟨(d.exponent + p.S).toNat, by have := d.abs_exponent; omega⟩)
  Finite.of_injective send (by
    intro x y h
    simp only [send, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Desc.ext h.1 h.2.1 (by have := x.abs_exponent; have := y.abs_exponent; omega))

noncomputable instance instFintype : Fintype (Desc p I J O) := Fintype.ofFinite _
end

end Desc

/-- Block hardware on worker pins `W`, described as an easy kernel
jointly with a planner kernel. -/
structure Blocks (p : Params) (W : Type) [View W] where
  /-- Blocks -/
  I : Type
  /-- Positions for workers within a block -/
  J : Type
  /-- Block setting options -/
  O : Type
  [fI : Fintype I]
  [fJ : Fintype J]
  [fO : Fintype O]
  [vO : View O]
  /-- Enough blocks for SIMD. -/
  dvd : p.H ∣ Fintype.card I
  shape : Fintype.card I * Fintype.card J = p.T
  ker : O × (J → W) → ℚ
  cost : ℕ
  easy : Easy cost ker
  size : Fintype.card I * cost ≤ p.T * p.P * hpow p.n (7*p.a)
  desc : Desc p I J O → ℚ
  easy_desc : Easy p.tiny desc
  thin : Thin p.tiny O
  count : Fintype.card (Desc p I J O) ≤ 2 ^ p.tiny

attribute [instance] Blocks.fI Blocks.fJ Blocks.fO Blocks.vO

variable {p : Params}

/-- Value for splitting workers into blocks in all ways described. -/
def Blocks.val {W : Type} [View W] (b : Blocks p W) (w : Fin p.T → W) : ℚ :=
  ∑ d, b.desc d * (2 ^ d.exponent *
    ∏ i, b.ker (d.opt i, fun j => w (d.perm (i,j))))

variable {Slot A : Type}

/-- Distribute rails to workers. -/
def deal (p : Params) (v : Fin p.T → A)
    (rail : Rail p.k (Fin p.T × Slot)) (i : Fin p.T) : Rail p.k Slot × A :=
  ((fun j e s => rail j e (i,s)), v i)

/-- Error guarantee, private pins fixed. -/
def Blocks.Accurate [Fintype Slot] [View A] (b : Blocks p (Rail p.k Slot × A))
    (d : ℝ) (worker : Rail p.k Slot × A → ℚ) : Prop :=
  ∀ v : Fin p.T → A,
    Approx ((2-d)*p.E)
      ((p.T*p.P*hpow p.n (20*p.a) : ℕ) : ℤ) ((p.T*p.P*hpow p.n p.a : ℕ) : ℤ)
      (fun rail => ∏ i, worker (deal p v rail i))
      (fun rail => b.val (deal p v rail))

/-- Catalytic tag elimination. -/
def Elim (p : Params) (d : ℝ) : Prop :=
  ∀ {Slot A : Type} [Fintype Slot] [Fintype A] [View A], Fintype.card Slot = p.P →
    ∀ worker : Rail p.k Slot × A → ℚ,
      Tagged p.h (p.h * hpow p.n p.a) (p.P * hpow p.n (3*p.a)) worker →
      ∃ b : Blocks p (Rail p.k Slot × A), b.Accurate d worker

end Cataly
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
