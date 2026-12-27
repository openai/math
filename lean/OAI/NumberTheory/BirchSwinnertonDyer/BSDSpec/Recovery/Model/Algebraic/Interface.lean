module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois

/-!
# Certificate operations and their specification
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic
open BSD FP

/-- Codes for field elements, local to a certificate number d. -/
abbrev Element := List ℚ

namespace Impl

/-- Interpretation of the certificate operations (specialized to one d). -/
structure View (v : FPlace ℚ)
    (plus times : Element → Element → Element) (coeff : ℚ → Element)
    (same : Element → Element → Prop) (inertia : List ℕ) (geo : ℕ)
    (act : ℕ → Element → Element) where
  read : Element → AlgebraicClosure ℚ
  read_nil : read [] = 0
  read_plus (x y) : read (plus x y) = read x + read y
  read_times (x y) : read (times x y) = read x * read y
  read_coeff (q : ℚ) : read (coeff q) = algebraMap _ _ q
  same_iff (x y) : same x y ↔ read x = read y
  inertia_sound (i) : i ∈ inertia → ∃ σ ∈ v.inertia, ∀ x, read (act i x) = σ (read x)
  inertia_full (σ) : σ ∈ v.inertia → ∃ i ∈ inertia, ∀ x, read (act i x) = σ (read x)
  geo_sound : ∃ σ ∈ v.inertia, ∀ x, read (act geo x) = v.arithFrob⁻¹ (σ (read x))

attribute [simp] View.read_nil View.read_plus View.read_times View.read_coeff

structure Machine where
  valid : ℕ → ℕ → Prop
  plus : ℕ → Element → Element → Element
  times : ℕ → Element → Element → Element
  coeff : ℕ → ℚ → Element
  same : ℕ → Element → Element → Prop
  inertia : ℕ → List ℕ
  geo : ℕ → ℕ
  act : ℕ → ℕ → Element → Element
  sound (v : FPlace ℚ) (d) : valid v.p d →
    Nonempty (View v (plus d) (times d) (coeff d) (same d) (inertia d) (geo d) (act d))
  full (v : FPlace ℚ) (S : Finset (AlgebraicClosure ℚ)) :
    ∃ d, valid v.p d ∧
      ∃ r : View v (plus d) (times d) (coeff d) (same d) (inertia d) (geo d) (act d),
        ↑S ⊆ Set.range r.read
  r_valid {α : Type} [Code α] {p d : α → ℕ}
      (hp : R p) (hd : R d) : R (fun s => valid (p s) (d s))
  r_plus {α : Type} [Code α] {d : α → ℕ} {x y : α → Element}
      (hd : R d) (hx : R x) (hy : R y) : R (fun s => plus (d s) (x s) (y s))
  r_times {α : Type} [Code α] {d : α → ℕ} {x y : α → Element}
      (hd : R d) (hx : R x) (hy : R y) : R (fun s => times (d s) (x s) (y s))
  r_coeff {α : Type} [Code α] {d : α → ℕ} {q : α → ℚ}
      (hd : R d) (hq : R q) : R (fun s => coeff (d s) (q s))
  r_same {α : Type} [Code α] {d : α → ℕ} {x y : α → Element}
      (hd : R d) (hx : R x) (hy : R y) : R (fun s => same (d s) (x s) (y s))
  r_inertia {α : Type} [Code α] {d : α → ℕ}
      (hd : R d) : R (fun s => inertia (d s))
  r_geo {α : Type} [Code α] {d : α → ℕ}
      (hd : R d) : R (fun s => geo (d s))
  r_act {α : Type} [Code α] {d i : α → ℕ} {x : α → Element}
      (hd : R d) (hi : R i) (hx : R x) : R (fun s => act (d s) (i s) (x s))

end Impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic
