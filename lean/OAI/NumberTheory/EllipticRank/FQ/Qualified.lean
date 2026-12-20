module
public import OAI.NumberTheory.EllipticRank.FQ.Frame

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems OAI.NumberTheory.RankCircuits Flow NSA
set_option synthInstance.maxSize 4096

namespace Gems.Qualified

variable {P : Ports} {Ω Ω' : Type} {q : P.Label → Prop} {t u : Test P Ω}

@[simp] theorem zero : Qualified q (0 : Test P Ω) := by simp [Qualified]

@[simp] theorem exact {d} {f : Ω → Ω'} :
    Qualified q (Test.exact d f) := by
  intro r hr
  cases Test.mem_exact.mp hr
  trivial

@[simp] theorem add_iff :
    Qualified q (t + u) ↔ Qualified q t ∧ Qualified q u := by
  simp [Qualified,or_imp,forall_and]

theorem add (h : Qualified q t) (k : Qualified q u) : Qualified q (t+u) :=
  add_iff.mpr ⟨h,k⟩

theorem pull (h : Qualified q t) {f : Ω' → Ω} : Qualified q (t.pull f) := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := Test.mem_pull.mp hr
  exact h s hs

theorem retime (h : Qualified q t) {f} : Qualified q (t.retime f) := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := Test.mem_retime.mp hr
  exact h s hs

theorem shift (h : Qualified q t) {d} : Qualified q (t.shift d) := h.retime

theorem sum {ι : Type*} {s : Finset ι} {t : ι → Test P Ω}
    (h : ∀ i ∈ s, Qualified q (t i)) :
    Qualified q (∑ i ∈ s, t i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Gems.Qualified
