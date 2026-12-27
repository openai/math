module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl.Existence


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic
open BSD FP

private def machine := Classical.choice Impl.nonempty_machine

/-- Checker for a certificate `d` at `p` (intended prime). -/
def valid : ℕ → ℕ → Prop := machine.valid

/-- Addition. -/
def plus : ℕ → Element → Element → Element := machine.plus

/-- Multiplication. -/
def times : ℕ → Element → Element → Element := machine.times

/-- Rational input. -/
def coeff : ℕ → ℚ → Element := machine.coeff

/-- Equality check. -/
def same : ℕ → Element → Element → Prop := machine.same

/-- Finite action list for inertia. -/
def inertia : ℕ → List ℕ := machine.inertia

/-- Geometric Frobenius index. -/
def geo : ℕ → ℕ := machine.geo

/-- Galois action. -/
def act : ℕ → ℕ → Element → Element := machine.act

/-- Semantics; see `Impl.View` for `read` and its API. -/
abbrev Reading (v : FPlace ℚ) (d : ℕ) :=
  Impl.View v (plus d) (times d) (coeff d) (same d) (inertia d) (geo d) (act d)

theorem sound (v : FPlace ℚ) (d : ℕ) (h : valid v.p d) : Nonempty (Reading v d) :=
  machine.sound v d h

theorem cover (v : FPlace ℚ) (S : Finset (AlgebraicClosure ℚ)) :
    ∃ d, valid v.p d ∧ ∃ r : Reading v d, ↑S ⊆ Set.range r.read :=
  machine.full v S

variable {α : Type} [Code α]

@[fun_prop] theorem r_valid {p d : α → ℕ}
    (hp : R p) (hd : R d) : R (fun s => valid (p s) (d s)) :=
  machine.r_valid hp hd

@[fun_prop] theorem r_plus {d : α → ℕ} {x y : α → Element}
    (hd : R d) (hx : R x) (hy : R y) : R (fun s => plus (d s) (x s) (y s)) :=
  machine.r_plus hd hx hy

@[fun_prop] theorem r_times {d : α → ℕ} {x y : α → Element}
    (hd : R d) (hx : R x) (hy : R y) : R (fun s => times (d s) (x s) (y s)) :=
  machine.r_times hd hx hy

@[fun_prop] theorem r_coeff {d : α → ℕ} {q : α → ℚ}
    (hd : R d) (hq : R q) : R (fun s => coeff (d s) (q s)) :=
  machine.r_coeff hd hq

@[fun_prop] theorem r_same {d : α → ℕ} {x y : α → Element}
    (hd : R d) (hx : R x) (hy : R y) : R (fun s => same (d s) (x s) (y s)) :=
  machine.r_same hd hx hy

@[fun_prop] theorem r_inertia {d : α → ℕ}
    (hd : R d) : R (fun s => inertia (d s)) :=
  machine.r_inertia hd

@[fun_prop] theorem r_geo {d : α → ℕ}
    (hd : R d) : R (fun s => geo (d s)) :=
  machine.r_geo hd

@[fun_prop] theorem r_act {d i : α → ℕ} {x : α → Element}
    (hd : R d) (hi : R i) (hx : R x) : R (fun s => act (d s) (i s) (x s)) :=
  machine.r_act hd hi hx

@[expose]
def total (d : ℕ) (xs : List Element) : Element := xs.foldr (plus d) []

@[expose]
def product (d : ℕ) (xs : List Element) : Element := xs.foldr (times d) (coeff d 1)

@[fun_prop] theorem r_total {d : α → ℕ} {l : α → List Element} (hd : R d) (hl : R l) :
    R (fun s => total (d s) (l s)) := by
  unfold total
  with_reducible_and_instances fun_prop

@[fun_prop] theorem r_product {d : α → ℕ} {l : α → List Element} (hd : R d) (hl : R l) :
    R (fun s => product (d s) (l s)) := by
  unfold product
  with_reducible_and_instances fun_prop

variable {v : FPlace ℚ} {d : ℕ}

@[simp] theorem Reading.read_total (r : Reading v d) (xs : List Element) :
    r.read (total d xs) = (xs.map r.read).sum := by
  unfold total
  induction xs <;> simp [*]

@[simp] theorem Reading.read_product (r : Reading v d) (xs : List Element) :
    r.read (product d xs) = (xs.map r.read).prod := by
  unfold product
  induction xs <;> simp [*]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic
