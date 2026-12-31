module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Axis
public import OAI.NumberTheory.Langlands.BlochKato.Section.Ribbon

/-!
# Supermodularity and good cuts

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

theorem Gap.rank_modular {α : Type*} [Lattice α] [OrderBot α] (g : Gap α) (x y : α) :
    g x ⊥ + g y ⊥ = g (x ⊔ y) ⊥ + g (x ⊓ y) ⊥ := by
  rw [g.split x (bot_le (a := y)), ← g.add le_sup_right bot_le, g.sup, add_right_comm]

theorem Gap.rank_super {α : Type*} [Lattice α] [OrderBot α] (g : Gap α)
    {x y z w} (hz : g z ⊥ ≠ ⊤) (hw : g w ⊥ ≠ ⊤) (hs : x ⊔ y ≤ z) (hi : x ⊓ y ≤ w) :
    (g x ⊥).toReal + (g y ⊥).toReal ≤ (g z ⊥).toReal + (g w ⊥).toReal := by
  have e : g x ⊥ + g y ⊥ ≤ g z ⊥ + g w ⊥ := by
    rw [g.rank_modular]
    exact add_le_add (g.mono_left hs) (g.mono_left hi)
  rw [← ENNReal.toReal_add hz hw, ← ENNReal.toReal_add
    (ne_top_of_le_ne_top hz (g.mono_left (le_sup_left.trans hs)))
    (ne_top_of_le_ne_top hz (g.mono_left (le_sup_right.trans hs)))]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hz, hw⟩) e

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]

attribute [local instance] basicAPI

variable {x y : F.Generic}

namespace Model

variable (M : F.Model) (i : Bool)

omit [F.Sound] in
theorem ribbon_super (x y a) :
    M.ribbon i x a + M.ribbon i y a ≤ M.ribbon i (x ⊔ y) a + M.ribbon i (x ⊓ y) a := by
  refine Gap.rank_super _ (M.band_fin i a _ _) (M.band_fin i a _ _) (sup_le
    (inf_le_inf le_rfl (F.rep_mono le_sup_left))
    (inf_le_inf le_rfl (F.rep_mono le_sup_right))) ?_
  rw [inf_inf_inf_comm, inf_idem, rep_inf]

theorem charge_super (hx : F.Actual x) (hy : F.Actual y) :
    M.charge i x + M.charge i y ≤ M.charge i (x ⊔ y) + M.charge i (x ⊓ y) := by
  refine le_of_tendsto_of_tendsto'
    (add_limit (M.tendsto_charge i hx) (M.tendsto_charge i hy)
      (M.charge_ne_top i _) (M.charge_ne_top i _))
    (add_limit (M.tendsto_charge i (hx.sup hy)) (M.tendsto_charge i (hx.inf hy))
      (M.charge_ne_top i _) (M.charge_ne_top i _)) fun a => EReal.coe_le_coe_iff.mpr ?_
  rw [sub_add_sub_comm, ← add_mul, sub_add_sub_comm (M.ribbon i (x ⊔ y) a),
    ← add_mul, Ranked.rk_sup_add_rk_inf]
  exact sub_le_sub_right (M.ribbon_super i x y a) _

end Model

theorem good_bot (F : Fam D) : F.Good ⊥ :=
  ⟨F.actual_bot, fun i => by rw [Model.charge_bot]; simp⟩

theorem good_top (F : Fam D) [F.Sound] : F.Good ⊤ :=
  ⟨F.actual_top, fun i => by rw [← Model.charge_top]; exact EReal.coe_ne_bot _⟩

theorem Good.charge_finite (hx : F.Good x) (M : F.Model) (i) :
    M.charge i x ≠ ⊥ :=
  (F.free.charge_finite_iff M i hx.1).mp (hx.2 i)

theorem Good.charge (hx : F.Good x) (M : F.Model) (i) :
    ((M.charge i x).toReal : EReal) = M.charge i x :=
  EReal.coe_toReal (M.charge_ne_top i _) (hx.charge_finite M i)

private theorem both (hx : F.Good x) (hy : F.Good y) (i) :
    F.free.charge i (x ⊔ y) ≠ ⊥ ∧ F.free.charge i (x ⊓ y) ≠ ⊥ :=
  EReal.add_ne_bot_iff.mp (ne_bot_of_le_ne_bot
    (EReal.add_ne_bot_iff.mpr ⟨hx.2 i, hy.2 i⟩) (F.free.charge_super i hx.1 hy.1))

theorem Good.sup (hx : F.Good x) (hy : F.Good y) : F.Good (x ⊔ y) :=
  ⟨hx.1.sup hy.1, fun i => (both hx hy i).1⟩

theorem Good.inf (hx : F.Good x) (hy : F.Good y) : F.Good (x ⊓ y) :=
  ⟨hx.1.inf hy.1, fun i => (both hx hy i).2⟩

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
