module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Cut
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Rig

/-! # Rig a cropped station -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG Supply Lab

variable {σ D ι : Type} [AddCommGroup D] {I J : Type} {M : Machine I} {N : Machine J}
variable {P : Playbill M D ι} (c : Cut P.grove)

-- Avoid expanding cropped playbills for projection compatibility.
set_option backward.isDefEq.lazyProjDelta false

lemma Cut.stroke {T : Type} [SmallCategory T] (a : Abacus M D T)
    {x y} (e : (c.bill P).seeds.edge x y) (t) :
    a.stroke (c.bill P) e t = a.stroke P ((c.widen P).map e) t := by
  cases e <;> rfl

lemma Clutch.cut {d} (h : Clutch P d) : Clutch (c.bill P) d := by
  intro _ _ _ _ s a r v
  have w := h (s.comp (c.widen P)) a r
    ⟨⟨v.pos,v.scaled,v.packet,v.seed⟩,v.calibrated⟩
  refine ⟨w.ready,w.nav,?_⟩
  intro x y e t
  unfold Leg.stroke
  rw [c.stroke]
  exact w.stroke e t

lemma Rigged.cut [Finite σ] {p : Pattern σ D} {x d L s}
    (h : Rigged p P x d L s) : Rigged p (c.bill P) x d L s where
  polished := h.polished.imp fun _ => c.polished P
  funds := h.funds
  stencil := h.stencil
  enters := h.enters
  clutch := Clutch.cut _ h.clutch

namespace Rig

variable [Fintype σ] {p : Pattern σ D} {G : Graph}

/-- Same print and ink at fewer seeds. -/
abbrev crop (r : Rig p P G) {H : Graph} (seed : H.Map (c.bill P).seeds) :
    Rig p (c.bill P) H :=
  { r with seed }

lemma Ready.crop {r : Rig p P G} {L s} (h : r.Ready L s)
    {H : Graph} (seed : H.Map (c.bill P).seeds) : (r.crop c seed).Ready L s :=
  ⟨h.toRigged.cut c,h.slip⟩

end Rig
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
