module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Dial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Skip

/-! Tapes and echoes using flexible collections of windows. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open scoped Ac
open Filter WireSys ArithmeticIntersections Arith

variable {R : Arith} {I G : Type}
variable (v : I → R.Place)

structure Request (G I : Type) where
  low : G → Prop
  claim : G → G → I → ℝ → Prop

/-- A finite family of windows of charge at the places,
assigned to (one of n) low readings. -/
structure Bill (I : Type) (n : ℕ) where
  entries : Finset I
  width : I → ℝ
  label : I → Fin n

variable {n : ℕ}

def Request.allows (t : Request G I) (b : Fin n → G) (a : G) (d : Bill I n) : Prop :=
  ∀ i ∈ d.entries, t.claim (b (d.label i)) a i (d.width i)

def total (d : Bill I n) : ℝ :=
  ∑ i ∈ d.entries, (v i).weight * width 0 (d.width i)

variable [R.NeutralTensor] {X : R.N}
variable {S : WireSys R.N}
variable (u : S.Emb R.wires)

/-- Specialization through the billed window. -/
abbrev charged (d : Bill I n) (i : I) (x : S.pred X) :=
  (v i).canSpec.sp 0 (d.width i) (R.ofN X) (u x)

def owing (d : Bill I n) (x : Fin n → S.pred X) (y : S.pred X) :=
  ∑ i ∈ d.entries, gap (charged v u d i (x (d.label i))) (charged v u d i y)


/-- Approximate a recording cut by a cheap rational cut. -/
def Economy (x : R.wires.pred X) (ε cost : ℝ) : Prop :=
  ∃ y, (R.ofN X).Rational y ∧ rdist x y ≤ ε ∧ -((R.ofN X).d y).toReal ≤ cost

variable (l : Filter G) (amp : G → ℝ)

/-- Echo condition on low and high readings on this motion axis,
after fixing a request. -/
def Repays (t : Request G I) (ε C : ℝ) (x : G → S.pred X) : Prop :=
  ∀ {n} (b : Fin n → G), (∀ i, t.low (b i)) →
    ∀ᶠ a in l, Economy (u (x a)) ε (C * amp a) ∧
      ∀ d, t.allows b a d →
        owing v u d (x ∘ b) (x a) ≤ ε * total v d + C * amp a

/-- Unary tape. There are n low readings with slots, and a high
denominator to be shifted along this axis. -/
structure Tape (S : WireSys R.N) (G : Type) where
  A : R.N
  W : R.N
  q : Mor W A
  n : ℕ
  b : Fin n → G
  slot : Fin n → S.pred A
  focus : S.pred A

variable (r : G → S.Emb S)

/-- Focus at price y. -/
def Sharp (p : R.wires.pred X) (e m y : ℝ) : Prop :=
  (R.ofN X).Rational p ∧ ((R.ofN X).drop p).dPlus y ≤ m * e^2 * y



/-- A tape served at this price, with successful billing under the
request constraint. -/
structure Serves (t : Request G I) (e w : ℝ) (k : Tape S G) : Prop where
  pos : 0 < S.mass k.A
  gain : 0 < S.mass k.W
  low : ∀ i, t.low (k.b i)
  used : (∑ i, (S.mass k.A - Ranked.rk (k.slot i))) ≤ (1 + 4 * e) * S.mass k.A
  needle : ∀ a, S.Needle k.q (r a k.focus)
  slices : S.Slices l (S.mass k.W) e (fun a => r a k.focus)
  paid : ∀ᶠ a in l,
    Sharp (u (r a k.focus)) e (S.mass k.W) (w * amp a) ∧
    ∃ d, t.allows k.b a d ∧ (1 + e) * (w * amp a) ≤ total v d ∧
      ∀ i ∈ d.entries,
        charged v u d i (k.slot (d.label i)) ≤ charged v u d i (r a k.focus)

def Servable (t : Request G I) : Prop :=
  ∀ (e : ℝ), 0 < e → e ≤ 1/10 →
    ∃ᶠ w in atTop, ∃ k, Serves v u l amp r t e w k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
