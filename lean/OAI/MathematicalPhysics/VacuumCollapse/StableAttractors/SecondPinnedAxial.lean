module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Inlet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Regular representatives for axial jets

In `Transfer` we read axial jets from below: the increment on
insertion admits such a representative (coming from the **slow**
increment's split). We also want one for the new field itself:
combine increment with base (via the base field's own split).
Here we package the fact that a representative works and do that
addition abstractly — no need to carry over more detailed
information like tail bounds or precise size of the increment.

Used for regular traces along the axis (`Second.Kernel.Terminal`)
and alignment of the regular part (`Pitch`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

section
namespace Tail

open Wedge Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Drum} {f g a b : ℋ (X 4 → E)}

/-- `a` represents `f` below axis with bounded axial jets to all orders. -/
structure Axial (D : Drum) (f a : ℋ (X 4 → E)) : Prop where
  sym (t : ℋ ℝ) : ordinary.Sym ⊤ a (D.axis t) 1 1
  under : Ev (PBH.Under D f a)

theorem Axial.zero : Axial D (E := E) 0 0 := /-impl-/
  ⟨fun _ => .zero, Ev.all fun _ => .rfl⟩

theorem Axial.trans (hf : Axial D (f-g) a) (hg : Axial D g b) :
    Axial D f (a+b) := /-impl-/ by
  refine ⟨fun t => (hf.sym t).add (hg.sym t), ?_⟩
  evt [hf.under, hg.under] with ha hb
  intro t
  simpa only [sub_add_cancel] using (ha t).add (hb t)

/-- Transfer jets through any available regularity on the field itself. -/
theorem Axial.jets (h : Axial D f a) (hd : D.Sound) (n : ℕ) :
    Ev (∀ t, CAt n f (D.axis t) → JEq (D.axis t) n f a) := /-impl-/ by
  refine Ev.forall_iff.mpr fun t => ?_
  evt [h.under, (h.sym t).uc n le_top] with he ha
  exact fun hf => he.jets hd hf ha

theorem CoveSplit.axial {m : ℝ} (h : CoveSplit ordinary D Set.univ 1 m f a) (hd : D.Sound) :
    Axial D f a := /-impl-/ by
  have hc := fun t => PBH.cove_near hd t hd.tail_pos
  refine ⟨fun t => h.regular _ (Ev.all ⟨trivial, (hc t).self_of_nhds⟩), ?_⟩
  evt [h.pure.below] with h
  intro t
  unfold PBH.inlet
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hc t)] with x hx hc
  exact sub_eq_zero.mp (h x trivial hc (PBH.bay_punct hx) (le_of_lt hx))

end Tail
end

namespace Focus
open Aug ER

theorem Presented.axial {c : Source.Config} {j : Job c} {v : j.Venue}
    {K : Scale} {p : ℋ (Play c)} {f : ℋ Image} {a : ℋ TenF}
    (h : Presented v K p) (hf : Resolves j K p f)
    (hs : Tail.CoveSplit K.g j.D Set.univ (fun _ => j.drift K.val) j.m
      (f.slow - j.base.pull) a) :
    Tail.Axial j.D (p.pull - j.base.pull) a := /-impl-/
  ⟨fun t => forget_drift (h.reg_tip hs t), h.below_axis hf hs⟩

end Focus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
