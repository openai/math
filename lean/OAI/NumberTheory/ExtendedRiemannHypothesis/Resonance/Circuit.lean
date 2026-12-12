module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Sig
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds

/-!
# Pulse certificates

An exact account of one finished vector computation. Records signal
values, holdings and exact identities *after* all extensions to realize
integer splits. No size, price or asymptotics here.

Paper: "The circuit" in "A filtered power of one signal". We describe
it for signals with values in any commutative ring; in particular:

* 𝓞 K × 𝓞 K: run full-value and leading-coefficient computations
  in parallel, rather than computing all coefficients (the difference
  tracks lower coefficients);
* ZMod q: for saturation, just leading signals reduced.

`Fork` is the multiplication stage up through (t:rawsum), whose two
branches split input factors and products by angular sectors. We split
even products for rejected pairs (not required, same bounds). `Run`
iterates such stages, gap-splitting and taking the up component.
`Pulse` ends without splitting after the last multiplication. This is
the interface supplied by the integer construction; the final `Fork`
is separately available to pass geometric data to the high seed.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}

/-- Lane vector held on the specified cell. -/
def Held (V : View Plane E) (U : Cell) (x : Sig n E R) : Prop :=
  ∀ l, V.center.HoldsOn U (x l)

/-- The setup for one pulse: geometry, controller, and input signal. -/
structure Setup (p : Params q) (V : View Plane E) (n : ℕ) (R : Type) where
  walls : Walls p
  ctrl : E → Equiv.Perm (Fin n)
  Y : Sig n E R
  hctrl : V.center.HoldsOn p.S ctrl
  hY : Held V p.Kin Y

/-- Permuted input, before the gap split. -/
def Setup.b (s : Setup p V n R) : Sig n E R :=
  scramble s.ctrl s.Y

/-- All packets in a filtered product branch. -/
structure Branch (p : Params q) (n : ℕ) (E R : Type) where
  x : p.Bin → Sig n E R
  y : p.Bin → Sig n E R
  w : p.Bin → p.Bin → p.Bin → Sig n E R

/-- Data in a multiplication stage (before gap split). -/
structure Fork (p : Params q) (n : ℕ) (E R : Type) where
  fst : Branch p n E R
  snd : Branch p n E R

variable [CommRing R]

open scoped Classical in
/-- Bins retained at degree `d` after multiplying bins `i` and `j`. -/
def retained (d : ℕ) (i j : p.Bin) : Finset p.Bin :=
  {l | i.Retain j l d}

@[simp]
theorem mem_retained {d : ℕ} {i j l : p.Bin} :
    l ∈ retained d i j ↔ i.Retain j l d := by
  classical
  simp [retained]

/-- Branch sum over retained packets at degree `d`. -/
def Branch.out (g : Branch p n E R) (d : ℕ) : Sig n E R :=
  ∑ i, ∑ j, ∑ l ∈ retained d i j, g.w i j l

/-- Raw output at degree `d`. -/
def Fork.raw (f : Fork p n E R) (ctrl : E → Equiv.Perm (Fin n)) (d : ℕ) :
    Sig n E R :=
  scramble ctrl (f.fst.out d) - f.snd.out d

/-- Exact circuit equations for a branch with inputs `X` held on
`U` and `Y` held on `p.Kup`. -/
structure Branch.Valid (g : Branch p n E R) (V : View Plane E) (W : Walls p)
    (U : Cell) (X Y : Sig n E R) : Prop where
  sum_x : ∑ i, g.x i = X
  sum_y : ∑ j, g.y j = Y
  sum_w (i j) : ∑ l, g.w i j l = g.x i * g.y j
  held_x (i) : Held V (U ⊔ W.poly i) (g.x i)
  held_y (j) : Held V (p.Kup ⊔ W.poly j) (g.y j)
  held_w (i j l) : Held V (p.Kcom ⊔ W.poly l) (g.w i j l)

/-- Exact circuit equations for the two branches in (t:two-products),
with lower packet `a` and previous vector `v`. -/
structure Fork.Valid (f : Fork p n E R) (s : Setup p V n R)
    (a v : Sig n E R) : Prop where
  fst : f.fst.Valid V s.walls p.Kin s.Y (scramble s.ctrl⁻¹ v)
  snd : f.snd.Valid V s.walls p.Kdown a v

/-- Gap split of `x` into upper and lower signals. -/
structure Gap (p : Params q) (V : View Plane E) (x u a : Sig n E R) : Prop where
  add_eq : u + a = x
  held_up : Held V p.Kup u
  held_down : Held V p.Kdown a

/-- Reaching a vector at a given degree by iterating multiplication
stages with gap splits. Parameters `u`, `a` record initial gap split. -/
inductive Run (s : Setup p V n R) (u a : Sig n E R) : ℕ → Sig n E R → Prop
| start (split : Gap p V s.b u a) : Run s u a 1 u
| step {d : ℕ} {v v' a' : Sig n E R} {f : Fork p n E R}
    (prev : Run s u a d v) (valid : f.Valid s a v)
    (split : Gap p V (f.raw s.ctrl (d + 1)) v' a') :
    Run s u a (d + 1) v'

/-- `f` is a final multiplication after a run of length `k - 1`. -/
def Fork.Final (f : Fork p n E R) (s : Setup p V n R) : Prop :=
  ∃ u a v, Run s u a (p.k - 1) v ∧ f.Valid s a v

/-- Output of a pulse: the raw output of the final multiplication. -/
def Pulse (s : Setup p V n R) (o : Sig n E R) : Prop :=
  ∃ f : Fork p n E R, f.Final s ∧ f.raw s.ctrl p.k = o

/-- Main-node closure for propagation.

`Derived s d h x` means `x` has a derivation from the input at
degree `d` and height ≤ `h`, using steps preserving the estimates
of (t:prop). Here only permutations and filtered products count
towards height (no band loss is needed at linear operations and splits).

All derived vectors are held on the common cell. -/
inductive Derived (s : Setup p V n R) : ℕ → ℕ → Sig n E R → Prop
| input : Derived s 1 0 s.Y
| mono {d h h' x} (dx : Derived s d h x) (le : h ≤ h') : Derived s d h' x
| zero {d h} (hd : 0 < d) : Derived s d h 0
| sub {d h x y} (dx : Derived s d h x) (dy : Derived s d h y) :
    Derived s d h (x - y)
| perm {d h x π} (dx : Derived s d h x) (hπ : V.center.HoldsOn p.S π) :
    Derived s d (h + 1) (scramble π x)
| gap {d h x u a} (dx : Derived s d h x) (split : Gap p V x u a) :
    Derived s d h u
| fan {d h} {z : p.Bin → Sig n E R} (dz : Derived s d h (∑ i, z i))
    (held : ∀ i, Held V (p.Kcom ⊔ s.walls.poly i) (z i))
    (i : p.Bin) :
    Derived s d h (z i)
| filtered {d h x y} {z : p.Bin → Sig n E R} {i j l : p.Bin}
    (dx : Derived s 1 h x) (dy : Derived s d h y)
    (hx : Held V (p.Kcom ⊔ s.walls.poly i) x)
    (hy : Held V (p.Kcom ⊔ s.walls.poly j) y)
    (sum : ∑ l, z l = x * y)
    (held : ∀ l, Held V (p.Kcom ⊔ s.walls.poly l) (z l))
    (retain : i.Retain j l (d + 1)) :
    Derived s (d + 1) (h + 1) (z l)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
