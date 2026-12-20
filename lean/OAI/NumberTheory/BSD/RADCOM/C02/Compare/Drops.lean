module
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Landing
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Stamp

/-!
# Dropping a Flight at an anchor

Physical Dusk asset of a (possibly moved/rescaled) family of
Flights, forgetting trimming data.
-/

@[expose] public noncomputable section

open Filter OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

namespace OAI.NumberTheory.BSD.RADCOM.Flight
open Dusk

variable {α β : Type} {p : Nat.Primes}

/-- Asset ledger from family of flights over temperature. -/
def ledger (S : Scene) (x : ℕ+ → Flight S.Site (α → Cp p)) : Ledger S p α :=
  Dusk.pack fun i => Aero.mint i.market (x ⟨i.t, i.pos⟩).device

section ledger

variable (S : Scene) (x y : ℕ+ → Flight S.Site (α → Cp p))

lemma ledger_rows (f : β → α) :
    ledger S (fun t => (x t).rows f) = pre f (ledger S x) := by
  unfold ledger
  rw [Dusk.pre_pack]
  simp_rw [Aero.pre_mint]
  rfl

lemma ledger_prod :
    ledger S (fun t => (x t).prod (y t)) = ledger S x + ledger S y := by
  unfold ledger
  rw [← Dusk.pack_add]
  simp_rw [device_prod, Aero.mint_prod]

lemma ledger_bonus (c : ℝ) :
    ledger S (fun t => (x t).bonus c) = ledger S x + cash c := by
  unfold ledger
  simp_rw [device_bonus, Aero.mint_bonus, Dusk.pack_add, pack_coin]

lemma ledger_tensor (y : ℕ+ → Flight S.Site (β → Cp p)) :
    ledger S (fun t => (x t).tensor (y t)) =
      pre Prod.fst (ledger S x) + pre Prod.snd (ledger S y) := by
  rw [← ledger_rows, ← ledger_rows, ← ledger_prod]
  rfl

lemma ledger_pi {I : Type} [Fintype I] (x : ℕ+ → I → Flight S.Site (α → Cp p)) :
    ledger S (fun t => pi (x t)) = ∑ i, ledger S (fun t => x t i) := by
  unfold ledger
  simp_rw [device_pi, Aero.mint_pi, Dusk.pack_sum]

lemma ledger_pack {I : Type} [Fintype I] {α : I → Type}
    (x : ℕ+ → ∀ i, Flight S.Site (α i → Cp p)) :
    ledger S (fun t => pack (x t)) =
      ∑ i, pre (· i) (ledger S (fun t => x t i)) := by
  simp_rw [← ledger_rows]
  rw [← ledger_pi S (fun t i => (x t i).rows (fun a : ∀ i, α i => a i))]
  unfold ledger
  refine pack_congr (.of_forall fun _ => Aero.mint_eq (.refl _) (fun _ _ _ => id) ?_ (fun _ => rfl))
  intro w
  ext
  symm
  exact Finset.prod_apply ..

lemma ledger_wire [Finite α] [Nonempty α] (a : S.Site) :
    ledger S (fun _ => wire (Cp p) α a) = stamp S p a id := by
  refine pack_congr (.of_forall fun i => ?_)
  rw [Aero.stamp_eq]
  rfl

end ledger

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : TPM.Deck E) (d : ℝ) (ι : Plane →ₗᵢ[ℝ] FloorSpace E) (a : FloorSpace E)

/-- Scale to physical units, place at the given anchor, then take the ledger. -/
def drops (x : ℕ+ → Flight Plane (α → Cp p)) : Ledger D.S p α :=
  ledger D.S (fun t => (x t).push (fun p => D.a.site (a + ι (d • p))) d)

variable (x y : ℕ+ → Flight Plane (α → Cp p))

lemma drops_rows (f : β → α) :
    drops D d ι a (fun t => (x t).rows f) = pre f (drops D d ι a x) := by
  simp only [drops, push_rows, ledger_rows]

lemma drops_prod :
    drops D d ι a (fun t => (x t).prod (y t)) = drops D d ι a x + drops D d ι a y := by
  simp only [drops, push_prod, ledger_prod]

lemma drops_bonus (c : ℝ) :
    drops D d ι a (fun t => (x t).bonus c) = drops D d ι a x + cash (d * c) := by
  simp only [drops, push_bonus, ledger_bonus]

lemma drops_tensor (y : ℕ+ → Flight Plane (β → Cp p)) :
    drops D d ι a (fun t => (x t).tensor (y t)) =
      pre Prod.fst (drops D d ι a x) + pre Prod.snd (drops D d ι a y) := by
  simp only [drops, push_tensor, ledger_tensor]

lemma drops_pi {I : Type} [Fintype I] (x : ℕ+ → I → Flight Plane (α → Cp p)) :
    drops D d ι a (fun t => pi (x t)) = ∑ i, drops D d ι a (fun t => x t i) := by
  simp only [drops, push_pi, ledger_pi]

lemma drops_pack {I : Type} [Fintype I] {α : I → Type}
    (x : ℕ+ → ∀ i, Flight Plane (α i → Cp p)) :
    drops D d ι a (fun t => pack (x t)) =
      ∑ i, pre (· i) (drops D d ι a (fun t => x t i)) := by
  simp only [drops, push_pack, ledger_pack]

lemma drops_wire [Finite α] [Nonempty α] (b : Plane) :
    drops D d ι a (fun _ => wire (Cp p) α b) = stamp D.S p (D.a.site (a + ι (d • b))) id := by
  simp only [drops, push_wire, ledger_wire]

lemma drops_sub (b : Plane) :
    drops D d ι a (fun t => (x t).move (· - b)) =
      drops D d ι (a - ι (d • b)) x := by
  simp only [drops, push_move, Function.comp_def, smul_sub, map_sub, ← add_sub_assoc,
    sub_add_eq_add_sub]

lemma drops_zero :
    drops D d ι 0 x = ledger D.S (fun t => (x t).push (fun p => D.a.site (ι (d • p))) d) := by
  simp only [drops, zero_add]

end OAI.NumberTheory.BSD.RADCOM.Flight
