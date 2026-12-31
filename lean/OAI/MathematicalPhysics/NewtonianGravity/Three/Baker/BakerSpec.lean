module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.RawQ
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Index
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Code
public import OAI.MathematicalPhysics.NewtonianGravity.Complex

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Baker

open NC Filter

variable {d : ℕ}

/-- Quasipolynomial bound at size `n`. -/
def qp (k n : ℕ) : ℕ := 2 ^ ((n.size + 2) ^ k)

/-- A margin exponentially small in `n`. -/
def gap (k n : ℕ) : ℝ := 1 / 2 ^ (k * n)

/-- Local step error. -/
def eps (n : ℕ) : ℝ := 1 / 2 ^ (n ^ 2)

abbrev Word (d : ℕ) := List (Elem d RawQ)

/-- Operation of an elementary command, including lifted action. -/
def op (e : Elem d RawQ) : Lift d ℝ :=
  e.1.lift (e.2.toRat : ℝ)

def Valid (w : Word d) : Prop := ∀ e ∈ w, |e.2.toRat| ≤ 1

def pairFn (M : Lift d ℝ) (z : Pairs d ℝ) : Pairs d ℝ × ℝ := (M.f z, M.k z)

/--
Ideal path about `z`, with tube radius `r`, bound `B` and step accuracy `η`.
Steps are exact, except that a null command may incur the stated error.
-/
structure Path (z : Pairs d ℝ) (r B η : ℝ) (w : Word d) (M : Lift d ℝ)
    (P : ℕ → Lift d ℝ) : Prop where
  start : P 0 = 1
  finish : P w.length = M
  bound (i) (hi : i ≤ w.length) : ABound r (pairFn (P i)) z B
  det (i) (hi : i ≤ w.length) : |(fderiv ℝ (P i).f z).det| = 1
  step (i) (hi : i < w.length) :
    P (i + 1) = op w[i] * P i ∨
    w[i].2.toRat = 0 ∧ ABound r (pairFn (P (i + 1)) - pairFn (P i)) z η

/-- Prefix realization on a tube, with specified exponents. -/
def Realizes (K n : ℕ) (z : Pairs d ℝ) (w : Word d) (M : Lift d ℝ) : Prop :=
  ∃ P, Path z (gap K n) (qp K n) (eps n) w M P

/-! ## Grid words -/

/-- An address in a register array (0 = least significant bit). -/
abbrev Wire (d : ℕ) := Axis d × ℕ

abbrev Label (d width : ℕ) := Axis d → BitVec width

variable {width : ℕ}

def mesh (b : ℕ) : ℝ := 1 / 2 ^ b

/-- Center at mesh depth `b`, signed convention. -/
def mid (b : ℕ) (h : BitVec width) : ℝ :=
  ((h.toInt : ℝ) + 1 / 2) * mesh b

def center (b : ℕ) (u : Label d width) : Pairs d ℝ := fun a => mid b (u a)

def Interior (δ : ℝ) (b : ℕ) (h : BitVec width) (x : ℝ) : Prop :=
  |x - mid b h| ≤ mesh b / 2 - δ

def bit (u : Label d width) (t : Wire d) : Bool :=
  (u t.1).getLsbD t.2

def flip (u : Label d width) (t : Wire d) : Label d width :=
  Function.update u t.1 (u t.1 ^^^ (1 <<< t.2))

def tof (u : Label d width) (t : Wire d) (p q : Option (Wire d)) : Label d width :=
  if p.elim true (bit u) && q.elim true (bit u) then flip u t else u

def Control (width : ℕ) (t : Wire d) (p : Option (Wire d)) : Prop :=
  ∀ c ∈ p, c ≠ t ∧ c.2 < width

/-- Between cells, unchanged offset and cell base. -/
def move (b : ℕ) (u u' : Label d width) : Lift d ℝ :=
  Lift.translate (center b u') * (Lift.translate (center b u))⁻¹

/-- Target operation of a conditional quadratic shear. -/
def controlled (bit : Bool) (a : Axis d) (r : RawQ) : Lift d ℝ :=
  if bit then (Shape.quad a).lift (r.toRat : ℝ) else 1

/-! ## API -/

/--
Macros for ordinary grid computation and for reading a cell digit
into a shear on another pair.

* `d`: number of coordinate pairs
* `side`: log₂ side length of centered grid box
* `k`: allowance parameter, for margin, depth and other coordinate sizes
* `n`: instance size parameter
* `b`: grid depth, allowed up to `k * n`; widths are `b + side`
* `J`: schedule length exponent
* `K`: realization exponent

Length and command coefficient bounds hold even on malformed requests.
Computability is random access (in particular NC for NC operands).
-/
structure Compiler (d side k : ℕ) where
  J : ℕ
  K : ℕ
  tob (n b : ℕ) (t : Wire d) (p q : Option (Wire d)) : Word d
  read (n b : ℕ) (t : Wire d) (a : Axis d) (r : RawQ) : Word d
  length_tob (n b t p q) : (tob n b t p q).length = qp J n
  length_read (n b t a r) : (read n b t a r).length = qp J n
  valid_tob (n b t p q) : Valid (tob n b t p q)
  valid_read (n b t a r) : Valid (read n b t a r)
  index_tob {α : Type} {m : Mode} {C : Ctx α} {n b t p q}
      (hn : Runs .nc C n) (pn : C.Poly n)
      (hb : Runs m C b) (ht : Runs m C t) (hp : Runs m C p) (hq : Runs m C q) :
    Index m C (fun x => tob (n x) (b x) (t x) (p x) (q x))
  index_read {α : Type} {m : Mode} {C : Ctx α} {n b t a r}
      (hn : Runs .nc C n) (pn : C.Poly n)
      (hb : Runs m C b) (ht : Runs m C t) (ha : Runs m C a) (hr : Runs m C r) :
    Index m C (fun x => read (n x) (b x) (t x) (a x) (r x))
  sound_tob : ∀ᶠ n in atTop, ∀ b, b ≤ k * n → ∀ (t : Wire d), t.2 < b + side →
    ∀ p q, Control (b + side) t p → Control (b + side) t q →
    ∀ (z : Pairs d ℝ) (u : Label d (b + side)),
      (∀ a, Interior (gap k n) b (u a) (z a)) →
      Realizes K n z (tob n b t p q) (move b u (tof u t p q))
  sound_read : ∀ᶠ n in atTop, ∀ b, b ≤ k * n → ∀ (t : Wire d), t.2 < b + side →
    ∀ (a : Axis d), t.1.pair ≠ a.pair → ∀ (r : RawQ), |r.toRat| ≤ 1 →
    ∀ (z : Pairs d ℝ) (u : Label d (b + side)), ‖z‖ ≤ qp k n →
      (∀ i, Axis.pair i = t.1.pair → Interior (gap k n) b (u i) (z i)) →
      Realizes K n z (read n b t a r) (controlled (bit u t) a r)

def CompilerTheorem : Prop :=
  ∀ d k : ℕ, 2 ≤ d → ∃ K, ∀ side, 0 < side → ∃ M : Compiler d side k, M.K = K

end OAI.MathematicalPhysics.NewtonianGravity.Three.Baker
