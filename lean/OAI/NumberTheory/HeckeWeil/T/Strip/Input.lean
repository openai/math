module
public import OAI.NumberTheory.HeckeWeil.T.Strip.Cargo

/-!
# Input payout
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

namespace Strip

open Gen Gen.Ctx

variable {K : Type} [Field K] {C : Tariff K} {P : Price Site C}
variable {r J : ℝ} {s : Finset Plane} {k : ℕ}

variable {N : Type} [Fintype N] [DecidableEq N]

variable {I O B D : Type} [Finite I] [Finite O] [Finite B] [Finite D]

lemma net_quote {A : Type} [Finite A] {g : Gen K A} (hg : g.Full) (ha : 0 < μ A)
    (P : Price Site C) (r J : ℝ) :
    P.hubPrice r g J = ↑(P.net r g J + (J + C.c) * Real.log (μ A)) := by
  have : Nonempty A := by
    by_contra! h; simp [μ] at ha
  rw [Price.net, rent, μ, sub_add_cancel, P.hub_coe r hg.tensor_ne_zero]

namespace Cargo

local notation "M" => (I ⊕ O)
local notation "R" => Rows I O B D

variable (t : Cargo K I O B D N)

variable (P) (r) (J)

/-- Cargo net of rent at negative shore. -/
def surplus := P.flip.net r t.cargo J

/-- Singleton fee. -/
def loan := t.surplus P r J + (J + C.c) * Real.log (μ O * μ D)

/-- Active flag read at parcel. -/
def active (p : t.Y) := p.1.isSome

namespace Loaded
variable {t} (w : t.Loaded s k)
include w

lemma active_input [Nonempty B] [Nonempty O] (α : ℝ) :
    P.lots (t.base r s J) (t.fee α) t.input t.active true =
      ↑(t.surplus P r J + (J + C.c) * Real.log (μ R)) := by
  rw [surplus, ← net_quote w.cargo (μ_pos R), ← P.reversed]
  symm
  refine P.sc_embed (fun p => (some (p.1, p.2.1), some p.2.2)) ?_ ?_
    (fun _ _ => rfl) ?_ ?_
  · rintro ⟨i, x, y⟩ ⟨j, a, b⟩ e
    have h₁ : (i, x) = (j, a) := Option.some.inj (congrArg Prod.fst e)
    have h₂ : y = b := Option.some.inj (congrArg Prod.snd e)
    exact congrArg₂ (fun (p : R × t.g.X) y => (p.1, p.2, y)) h₁ h₂
  · rintro a ⟨i, x, y⟩ ⟨j, u, v⟩
    change ((View.atom _ R).prod ((t.g.view.prod t.h.gen.view).map (cloud r))).rel a _ _ ↔ _
    rw [View.map_prod]
    exact and_assoc.symm.trans (and_congr (mail_rel w.ig).symm (box_rel w.ih).symm)
  · intro; rw [Set.indicator_of_mem] <;> rfl
  · rintro ⟨_ | ⟨j, x⟩, _ | y⟩ hp <;> simp [Set.indicator, active, input] at hp
    exact ⟨(j, x, y), rfl⟩

omit w in
lemma dormant (α : ℝ) :
    P.lots (t.base r s J) (t.fee α) t.input t.active false = ↑α := by
  have e : ({p | t.active p = false} : Set t.Y).indicator t.input = Pi.single (none, none) 1 := by
    ext ⟨_ | ⟨j, x⟩, _ | y⟩ <;> simp [Set.indicator, active, input]
  rw [Price.lots, e, P.sc_single, Tariff.scalar_one, zero_add]
  exact congrArg _ (add_zero _)

variable {J} [Nonempty B] [Nonempty O] [Nonempty D]

lemma bound_input (hJ : 0 < J) :
    P.score (t.base r s J) (t.fee (t.loan P r J)) t.input ≤
      ↑(t.surplus P r J + (J + C.c) * Real.log (μ M * μ N)) + ↑(fog C r s k) := by
  have hw := add_pos_of_pos_of_nonneg hJ C.c_nonneg
  have high := market_high C r s (hub (-J))
  rw [norm_hub, abs_neg, abs_of_pos hJ] at high
  refine (P.lots_upper (market_ne ..) t.base_sup (w.fee_sc _) hw.le (C.unit_nonneg ..)
    high t.input t.active).trans (add_le_add ?_ (WithBot.coe_le_coe.mpr (fog_bool ..)))
  exact (Gibbs.payout hw (μ_pos R) (mul_pos (μ_pos O) (μ_pos D)) t.add_mass _
    (w.active_input P r J _) (dormant P r J _)).le

variable {P}

/-- Upper balance after contraction. -/
lemma upper [Nonempty N] (back : Backing P) (hJ : 0 < J) :
    P.balance (t.base r s J) (t.offset C (t.loan P r J)) t.output 0 +
        ↑(t.h.lot C / μ N + dust C N) ≤
      ↑(t.surplus P r J + (J + C.c) * Real.log (μ M * μ N) + 3 * fog C r s k) := by
  rw [← t.conversion]
  refine (t.h.tele_contract back w.ih w.tile (mail_sep w.ig) (mail_score w.ig _) r _).trans
    ((add_le_add (w.bound_input P r hJ) le_rfl).trans ?_)
  rw [← WithBot.coe_add, ← WithBot.coe_add]
  exact le_of_eq (by congr 1; ring)

end Loaded
end Cargo
end Strip

end OAI.NumberTheory.HeckeWeil.T
