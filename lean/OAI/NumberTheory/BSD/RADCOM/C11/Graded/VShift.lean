module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.VRelax

/-!
# Shifts of relaxed degrees
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Filter
open scoped Topology

variable {ι : Type*} {L : ι → Type*} {X V : Type*}
  [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
  [PartialOrder V] [IsOrderedAddMonoid V]
  {l : Filter ι} {rep : (∀ i, L i) → X → Prop}
  {d e : ∀ i, Deg (L i) V} {D E : Deg X V}
  {x : X} {xs : ∀ i, L i} {δ : V}
variable (hd : VRelax l rep d D) (he : VRelax l rep e E)
  (hr : ∀ᶠ i in l, ∀ y, (d i).Reg y ↔ (e i).Reg y)
  (hδ : ∀ ⦃xs⦄, rep xs x → (∀ᶠ i in l, (d i).Reg (xs i)) →
    Tendsto (fun i => (e i).deg (xs i) - (d i).deg (xs i)) l (𝓝 δ))
include hd he hr hδ

theorem VRelax.shift :
    (D.Reg x ↔ E.Reg x) ∧ (D.Reg x → E.deg x - D.deg x = δ) := by
  have h₁ (hx : D.Reg x) : E.Reg x ∧ δ ≤ E.deg x - D.deg x := by
    obtain ⟨xs,hs⟩ := hd.upper hx
    rw [le_sub_iff_add_le]
    exact he.lower hs.rep
      ((hs.ev.and hr).mono fun _ hi => (hi.2 _).mp hi.1)
      (by simpa using (hδ hs.rep hs.ev).add hs.lim)
  have h₂ (hx : E.Reg x) : D.Reg x ∧ E.deg x - D.deg x ≤ δ := by
    obtain ⟨xs,hs⟩ := he.upper hx
    have ev := (hs.ev.and hr).mono fun _ hi => (hi.2 _).mpr hi.1
    rw [sub_le_comm]
    exact hd.lower hs.rep ev (by simpa using hs.lim.sub (hδ hs.rep ev))
  exact ⟨⟨fun hx => (h₁ hx).1,fun hx => (h₂ hx).1⟩,
    fun hx => (h₁ hx).2.antisymm' (h₂ (h₁ hx).1).2⟩

theorem VRelax.shift_vrecover_iff :
    VRecover l rep d D xs x ↔ VRecover l rep e E xs x := by
  obtain ⟨r,f⟩ := hd.shift he hr hδ
  constructor
  · intro hs
    refine ⟨hs.rep,r.mp hs.reg,(hs.ev.and hr).mono fun _ hi => (hi.2 _).mp hi.1,?_⟩
    rw [sub_eq_iff_eq_add.mp (f hs.reg)]
    simpa using (hδ hs.rep hs.ev).add hs.lim
  · intro hs
    have ev := (hs.ev.and hr).mono fun _ hi => (hi.2 _).mpr hi.1
    refine ⟨hs.rep,r.mpr hs.reg,ev,?_⟩
    rw [show D.deg x = E.deg x - δ by rw [← f (r.mpr hs.reg)]; abel]
    simpa using hs.lim.sub (hδ hs.rep ev)

end OAI.NumberTheory.BSD.RADCOM.Deg
