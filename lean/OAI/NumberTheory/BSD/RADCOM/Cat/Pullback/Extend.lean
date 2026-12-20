module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Basic

/-!
# Existence and closure of pullbacks
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob

variable {C : Sheet}

/-- Existence of pullbacks: take the kernel of the difference map.
Only regularity of the sheet is needed. -/
theorem exists_isPullback [C.Reg] {h k : C.Arr} (e : h.tgt = k.tgt) :
    ∃ f g, IsPullback f g h k := by
  let d := (-h).copair k
  let i := d.src.incl d.ker
  have ti : i.tgt = h.src ⊞ k.src := by unfold i d; wt
  refine ⟨h.src.fst k.src ⊚ i, h.src.snd k.src ⊚ i,
    by wt, e, by wt, by wt, ?_, ?_⟩
  · rw [pair_eta ti]; exact mono_incl ..
  · rw [pair_eta ti]; exact ⟨by wt, im_incl d.ker_le_full⟩

namespace IsPullback
variable {f g h k f' g' h' k' a b c d : C.Arr}

/-- Fill the remaining arrow to get a morphism of pullback squares. -/
theorem lift_square (p : IsPullback f g h k) (p' : IsPullback f' g' h' k')
    (tb : b :ₒ f.tgt ⟶ f'.tgt)
    (tc : c :ₒ g.tgt ⟶ g'.tgt)
    (eh : d ⊚ h = h' ⊚ b)
    (ek : d ⊚ k = k' ⊚ c) :
    ∃ a, (a :ₒ f.src ⟶ f'.src) ∧ b ⊚ f = f' ⊚ a ∧ c ⊚ g = g' ⊚ a := by
  have comm : h' ⊚ b ⊚ f = k' ⊚ c ⊚ g := by
    rw [← comp_assoc, ← eh, ← comp_assoc k', ← ek, comp_assoc, p.comm, comp_assoc]
  obtain ⟨a, ta, ef, eg⟩ := p'.lift (by wt) (by wt) comm
  exact ⟨a, by wt, ef.symm, eg.symm⟩

/-- A morphism of pullbacks with monic verticals at top and bottom
has monic vertical on the left. -/
theorem mono_lift (p : IsPullback f g h k)
    (mb : b.Mono) (mc : c.Mono)
    (tb : b.src = f.tgt) (tc : c.src = g.tgt)
    (ef : b ⊚ f = f' ⊚ a) (eg : c ⊚ g = g' ⊚ a) : a.Mono := by
  have ta : f.src = a.src := by simpa using congrArg Arr.src ef
  apply Arr.mono_iff.mpr
  intro x hx e
  apply p.inj (by wt) (by wt)
  · apply mb.inj (by wt) (by wt)
    rw [← comp_apply, ef, comp_apply, e, map_zero, map_zero, map_zero]
  · apply mc.inj (by wt) (by wt)
    rw [← comp_apply, eg, comp_apply, e, map_zero, map_zero, map_zero]

/-- Dually for epimorphisms if one also assumes a monic vertical
on the right. -/
theorem epi_lift (p : IsPullback f g h k) (p' : IsPullback f' g' h' k')
    (eb : b.Epi) (ec : c.Epi) (md : d.Mono)
    (ta : a :ₒ f.src ⟶ f'.src)
    (tb : b :ₒ f.tgt ⟶ f'.tgt)
    (tc : c :ₒ g.tgt ⟶ g'.tgt)
    (td : d.src = h.tgt)
    (ef : b ⊚ f = f' ⊚ a) (eg : c ⊚ g = g' ⊚ a)
    (eh : d ⊚ h = h' ⊚ b) (ek : d ⊚ k = k' ⊚ c) : a.Epi := by
  apply Arr.epi_iff.mpr
  intro z hz
  obtain ⟨x, hx, bx⟩ := eb.surj (y := f' z) (by wt)
  obtain ⟨y, hy, cy⟩ := ec.surj (y := g' z) (by wt)
  have e : h x = k y := by
    apply md.inj (by wt) (by wt)
    rw [← comp_apply, ← comp_apply d, eh, ek, comp_apply, comp_apply, bx, cy, p'.comm_apply]
  obtain ⟨w, hw, fx, gy⟩ := p.lift_el (by wt) (by wt) e
  refine ⟨w, by wt, p'.inj (by wt) (by wt) ?_ ?_⟩
  · rw [← comp_apply, ← ef, comp_apply, fx, bx]
  · rw [← comp_apply, ← eg, comp_apply, gy, cy]

theorem iso_lift (p : IsPullback f g h k) (p' : IsPullback f' g' h' k')
    (ib : b.Iso) (ic : c.Iso) (id : d.Iso)
    (ta : a :ₒ f.src ⟶ f'.src)
    (tb : b :ₒ f.tgt ⟶ f'.tgt)
    (tc : c :ₒ g.tgt ⟶ g'.tgt)
    (td : d :ₒ h.tgt ⟶ h'.tgt)
    (ef : b ⊚ f = f' ⊚ a) (eg : c ⊚ g = g' ⊚ a)
    (eh : d ⊚ h = h' ⊚ b) (ek : d ⊚ k = k' ⊚ c) : a.Iso :=
  ⟨p.mono_lift ib.1 ic.1 tb.src tc.src ef eg,
    p.epi_lift p' ib.2 ic.2 id.1 ta tb tc td.src ef eg eh ek⟩

theorem plus (p : IsPullback f g h k) (p' : IsPullback f' g' h' k') :
    IsPullback (f ⊞ f') (g ⊞ g') (h ⊞ h') (k ⊞ k') := by
  apply of_lift_el (by wt) (by wt)
  · rwₒ [plus_comp_plus, plus_comp_plus, p.comm, p'.comm]
  · rwₒ [Mono, ker_pair, ker_plus, ker_plus, p.left, p'.left, ← box_inf, p.ker, p'.ker]
    simp
  · intro x y hx hy e
    rw [src_plus] at hx hy
    obtain ⟨x, mx, x', hx', rfl⟩ := exists_zip hx
    obtain ⟨y, my, y', hy', rfl⟩ := exists_zip hy
    rwₒ [plus_zip, plus_zip, p.right, p'.right, zip_eq_iff] at e
    obtain ⟨z, hz, rfl, rfl⟩ := p.lift_el mx my e.1
    obtain ⟨z', hz', rfl, rfl⟩ := p'.lift_el hx' hy' e.2
    refine ⟨f.src.zip f'.src z z', by wt, ?_, ?_⟩
    · rwₒ [plus_zip, p.top, p'.top]
    · rwₒ [plus_zip, p.bot, p'.bot]

end IsPullback
end OAI.NumberTheory.BSD.RADCOM.Sheet
