module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus

/-! # Cropping a playbill to fewer seeds -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG

-- Avoid expanding stage objects during elaboration.
set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} {M : Machine I}

structure Cut (G : Grove M) where
  V : Type
  vertex : V → G.V

namespace Cut
section
variable {G : Grove M} (c : Cut G)

abbrev grove : Grove M := ⟨G.hedge,c.V,fun x => G.grain (c.vertex x)⟩

abbrev graph : c.grove.graph.Map G.graph := ⟨c.vertex,fun f => f⟩

end

variable (P : Playbill M D ι) (c : Cut P.grove)

abbrev bill : Playbill M D ι := { P with grove := c.grove }

variable [AddCommGroup D]

abbrev widen : (c.bill P).seeds.Map P.seeds := c.graph.box (.id _)

lemma roll :
    (c.bill P).roll = P.roll.pre (c.widen P) := by
  unfold Playbill.roll Roll.pre
  apply congrArg
  funext _ _ e
  cases e <;> rfl

lemma count {T : Type} [SmallCategory T] (a : Abacus M D T) :
    a.roll (c.bill P) = (a.roll P).pre (c.widen P) := by
  unfold Abacus.roll Roll.pre
  apply congrArg
  funext _ _ e
  cases e <;> rfl

lemma studio :
    (c.bill P).studio = P.studio.pre (c.widen P) := by
  unfold Playbill.studio
  rw [roll]
  rfl

variable {L : Lab ι} {m : ℕ}

lemma production (h : P.Production L m) : (c.bill P).Production L m where
  station := h.station
  roles := h.roles
  regions := h.regions
  guard := h.guard
  grown x := h.grown (c.vertex x)
  stamp := h.stamp
  basic := h.basic
  rise := h.rise
  verified := h.verified
  rich := h.rich
  inside := h.inside
  plank := by
    rw [studio]
    exact h.plank.pre _

lemma polished (h : P.Polished L m) : (c.bill P).Polished L m where
  toProduction := c.production P h.toProduction
  switch {T} _ {G a r f} s v := by
    have q : a.Placed P r (f.comp (c.widen P)) :=
      ⟨v.pos,v.scaled,v.packet,v.seed⟩
    unfold Abacus.Switch
    rw [count, count]
    exact h.switch (a := a) (f := f.comp (c.widen P)) s q

end Cut
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
