module
public import OAI.NumberTheory.HeckeWeil.T.Strip.Intermediate

/-!
# Recover complement by reversed strip
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

namespace Strip

open Gen

variable {K : Type} [Field K] {C : Tariff K} {P : Price Site C}
variable {r : ℝ} {s : Finset Plane} {k : ℕ}

section
variable {A Z : Type} [Finite A] [Finite Z] (P) (r)

lemma t_product {g : Gen K A} {h : Gen K Z} (hg : g.Full) (hh : h.Full) :
    P.total r (g.prod h) = μ Z * P.total r g + μ A * P.total r h :=
  (Law.dirac P).t_product r hg hh

lemma t_empty [IsEmpty A] (g : Gen K A) : P.total r g = 0 := by simp [Price.total]

lemma t_rows (g : Gen K A) (e : Z ≃ A) :
    P.total r (g.rows e) = P.total r g :=
  (Law.dirac P).t_rows r g e

lemma t_iso {g h : Gen K A} {e} (he : Iso g h e) : P.total r g = P.total r h :=
  congrArg (fun x => μ A * x) ((Law.dirac P).v_iso r he)

end

variable {N : Type} [Fintype N] [DecidableEq N]

variable {I O B D : Type}

namespace Cargo

local notation "M" => (I ⊕ O)

variable (t : Cargo K I O B D N)

/-- Blue rows. -/
def head := t.h.gen.rows t.blue

lemma head_full : t.head.Full := t.h.full.rows t.blue_inj

/-- Complement recovery instance. -/
def reverse : Cargo K Empty Unit D B N where
  g := Gen.wire _ _ 0
  h := t.h.dual
  chart := (Equiv.sumComm ..).trans t.chart

lemma reverse_tail : t.reverse.tail = t.head := by
  change t.h.dual.dual.gen.rows t.blue = _
  rw [t.h.dual_dual]; rfl

lemma empty_cargo [Finite I] [Finite O] [Finite B] [Finite D] [IsEmpty I]
    (P : Price Site C) (r : ℝ) :
    P.total r t.cargo = P.total r (t.g.prod t.head) := by
  exact (t_rows P r t.cargo (Equiv.sumEmpty (M × B) (I × D)).symm).symm

namespace Loaded

variable {t} (w : t.Loaded s k) (r)
include w

lemma reversed : t.reverse.Loaded s k :=
  ⟨full_wire .., in_wire (Finset.mem_insert_self ..), w.ih, t.h.tiled_dual w.tile⟩

variable [Finite B] [Finite D] [Nonempty B] [Nonempty D] [Nonempty N]

lemma complement (back : Backing P) :
    P.total r t.head - t.h.lot C - 8 * fog C r s k * μ N ≤
      P.flip.total r t.tail := by
  have h := w.reversed.intermediate r back.flip
  rw [t_empty (A := Empty), Price.flip_flip, t.reverse_tail, t.reverse.empty_cargo,
    t_product P.flip r w.reversed.full t.reverse.head_full,
    show t.reverse.h = t.h.dual from rfl, t.h.lot_dual,
    show t.reverse.head = t.tail from rfl,
    show μ (Empty ⊕ Unit) = 1 by simp [μ],
    show μ Unit = 1 by simp [μ]] at h
  linarith

/-- The strip bound in cargo form. -/
lemma strip [Finite I] [Finite O] [Nonempty O] (back : Backing P) :
    μ B * P.total r t.g + μ D * P.total r t.short + μ I * P.total r t.h.gen +
      μ O * P.total r t.head - 1000 * fog C r s k * μ M * μ N ≤
    P.total r t.cargo := by
  have step := w.intermediate r back
  have comp := mul_le_mul_of_nonneg_left (w.complement r back) (μ_nn O)
  have ceiling := mul_le_mul_of_nonneg_left (t.h.quote_upper r w.ih w.tile P) (μ_nn I)
  rw [← add_m] at step ⊢
  rw [← μ] at ceiling
  have sl (Z : Type) : 0 ≤ fog C r s k * μ Z * μ N :=
    mul_nonneg (mul_nonneg (fog_nn ..) (μ_nn Z)) (μ_nn N)
  linear_combination step + comp + ceiling + 991 * sl I + 984 * sl O

end Loaded
end Cargo
end Strip

end OAI.NumberTheory.HeckeWeil.T
