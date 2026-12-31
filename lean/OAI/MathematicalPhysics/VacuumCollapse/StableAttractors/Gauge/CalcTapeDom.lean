module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts

-- internal

/-!
# Symbolic bounds via tapes of jets

Packaging unit-cost estimates on *all* derivatives through a finite order.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Gauge} {n : ℕ} {f g : ℋ (E → F)} {x : ℋ E} {a : ℋ ℝ}

theorem Sym.tape_dom (h : G.Sym n f x 1 a) : G.Dom (tape n f x) a := /-impl-/
  .pi fun w => h.bound_one w.val (Nat.cast_le.mpr w.property)

theorem Sym.of_tape_dom (hf : Ev (CAt n f x)) (h : G.Dom (tape n f x) a) :
    G.Sym n f x 1 a := /-impl-/
  .of_one_cost (.of_ev hf) fun w hw _ =>
    h.mono_left (.all (norm_le_pi_norm (tape n f x) ⟨w, Nat.cast_le.mp hw⟩))

theorem sym_iff_tape_dom :
    G.Sym n f x 1 a ↔ Ev (CAt n f x) ∧ G.Dom (tape n f x) a :=
  ⟨fun h => ⟨h.uc n le_rfl, h.tape_dom⟩, fun h => .of_tape_dom h.1 h.2⟩

/-- When bounding tape differences by bounds on the difference field,
it suffices to assume regularity of one of the fields (here the second). -/
theorem Sym.tape_difference (h : G.Sym n (f - g) x 1 a) (hg : Ev (CAt n g x)) :
    G.Dom (tape n f x - tape n g x) a := /-impl-/ by
  refine h.tape_dom.congr ?_
  evt [h.uc n le_rfl, hg] with hd hg
  have hf : CAt n f x := by simpa only [Pi.sub_apply, sub_add_cancel] using hd.add hg
  exact tape_sub hf hg

theorem Sym.tape_difference' (h : G.Sym n (f - g) x 1 a) (hf : Ev (CAt n f x)) :
    G.Dom (tape n f x - tape n g x) a := /-impl-/ by
  refine h.tape_difference ?_
  evt [h.uc n le_rfl, hf] with hd hf
  simpa only [Pi.sub_apply, sub_sub_cancel] using hf.sub hd

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
