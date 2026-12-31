module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Present
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# The battery presentation in any coherent category

The low gate `gamma` exchanges with the low equation `eps`,
so it passes to the cokernel. Adjoining one more relation then
measures agreement of the passed gate with the active roof.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {C : Ac.{0}} [Tensor C]

def mount (X : C) {H U V : C} (g : Mor (H ⊗ₒ U) (H ⊗ₒ V)) :
    Mor ((X ⊗ₒ H) ⊗ₒ U) ((X ⊗ₒ H) ⊗ₒ V) :=
  (tAssoc ..).hom ≫ₐ X ◁ₐ g ≫ₐ (tAssoc ..).inv

structure Comb (C : Ac.{0}) [Tensor C] where
  aux : C
  z : C
  n : C
  a : Mor aux n
  P : C
  U : C
  V : C
  den : Mor P U
  num : Mor P V
  H : C
  eps : Mor (z ⊗ₒ H) (n ⊗ₒ H)
  gamma : Mor (H ⊗ₒ U) (H ⊗ₒ V)

namespace Comb

variable (c : Comb C)

def Exchange : Prop :=
  c.eps ▷ₐ c.U ≫ₐ mount c.n c.gamma = mount c.z c.gamma ≫ₐ c.eps ▷ₐ c.V

abbrev target := c.n ⊗ₒ c.H
abbrev rel := bip.desc (c.a ▷ₐ c.H) c.eps
abbrev relAt (X : C) := bip.desc ((c.a ▷ₐ c.H) ▷ₐ X) (c.eps ▷ₐ X)


def extra : Mor (c.target ⊗ₒ c.P) (c.target ⊗ₒ c.V) :=
  (c.target ◁ₐ c.num) - c.target ◁ₐ c.den ≫ₐ mount c.n c.gamma

abbrev joint := bip.desc (c.relAt c.V) c.extra

variable [Abel C]

def Z := co c.rel
def q : Mor c.target c.Z := proj c.rel

theorem presentation : Present c.rel c.q := present _

/-- The object measuring coincidence. -/
def jointCo := co c.joint

variable [TensorRightExact C]

theorem atPresentation (X : C) : Present (c.relAt X) (c.q ▷ₐ X) :=
  c.presentation.map₂ (tRight_rightExact X)

structure Pass (g : Mor (c.Z ⊗ₒ c.U) (c.Z ⊗ₒ c.V)) : Prop where
  law : c.q ▷ₐ c.U ≫ₐ g = mount c.n c.gamma ≫ₐ c.q ▷ₐ c.V

variable {c}

theorem Exchange.pass (h : c.Exchange) : ∃ g, c.Pass g := by
  have ha : (c.a ▷ₐ c.H) ▷ₐ c.U ≫ₐ mount c.n c.gamma =
      mount c.aux c.gamma ≫ₐ (c.a ▷ₐ c.H) ▷ₐ c.V := by unfold mount; strings
  obtain ⟨g,hg⟩ := (c.atPresentation c.U).desc (mount c.n c.gamma ≫ₐ c.q ▷ₐ c.V)
    (by rw [← Mor.seq_assoc, ha, Mor.seq_assoc, (c.atPresentation _).left, Mor.seq_zero])
    (by rw [← Mor.seq_assoc, h, Mor.seq_assoc, (c.atPresentation _).right, Mor.seq_zero])
  exact ⟨g,⟨hg⟩⟩


variable (c) in
def discrepancy (g : Mor (c.Z ⊗ₒ c.U) (c.Z ⊗ₒ c.V)) :
    Mor (c.Z ⊗ₒ c.P) (c.Z ⊗ₒ c.V) :=
  (c.Z ◁ₐ c.num) - c.Z ◁ₐ c.den ≫ₐ g

def Pass.co {g : Mor (c.Z ⊗ₒ c.U) (c.Z ⊗ₒ c.V)}
    (h : c.Pass g) : IsoA c.jointCo (co (c.discrepancy g)) :=
  (c.atPresentation c.V).coAdjoin (c.atPresentation c.P).epic (by
    have he : c.q ▷ₐ c.P ≫ₐ c.Z ◁ₐ c.den = c.target ◁ₐ c.den ≫ₐ c.q ▷ₐ c.U := by strings
    rw [extra,discrepancy,Mor.sub_seq,Mor.seq_sub]
    congr 1
    · strings
    · rw [← Mor.seq_assoc (c.q ▷ₐ _),he,Mor.seq_assoc,Mor.seq_assoc,h.law])


omit [Abel C] [TensorRightExact C] in
theorem exchange_literal {g : Mor c.U c.V} (h : c.gamma = c.H ◁ₐ g) :
    c.Exchange := by
  unfold Exchange mount; rw [h]; strings

def literalZ {e : Mor c.z c.n} (h : c.eps = e ▷ₐ c.H) :
    IsoA c.Z (co (bip.desc c.a e) ⊗ₒ c.H) :=
  have hp := (present (bip.desc c.a e)).map₂ (tRight_rightExact c.H)
  have hp : Present c.rel ((proj (bip.desc c.a e)) ▷ₐ c.H) := by
    unfold rel; rw [h]; exact hp
  hp.iso

def literalJoint {g : Mor c.U c.V} (h : c.gamma = c.H ◁ₐ g) :
    IsoA c.jointCo (c.Z ⊗ₒ co (c.num - c.den ≫ₐ g)) :=
  have pass : c.Pass (c.Z ◁ₐ g) := ⟨by unfold mount; rw [h]; strings⟩
  have eq : c.discrepancy (c.Z ◁ₐ g) = (tLeft c.Z).map (c.num - c.den ≫ₐ g) := by
    rw [AF.map_sub, AF.map_seq]; rfl
  have p : Present (c.discrepancy (c.Z ◁ₐ g)) (c.Z ◁ₐ proj (c.num - c.den ≫ₐ g)) := by
    rw [eq]
    exact (present _).map (tLeft_rightExact c.Z)
  pass.co.trans p.iso

end Comb
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
