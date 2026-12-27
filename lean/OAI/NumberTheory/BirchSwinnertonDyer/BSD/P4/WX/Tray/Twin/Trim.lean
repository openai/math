module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Away
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CutCalc

/-!
Extend the guard to the tray with a band pin; only pay at that pin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

open LegTwist
open scoped List

variable {C : Context} {W : WX C}
variable {t : W.Tray} {p g : Cut W.T}

lemma Tray.Twin.extend (h : t.Twin p g) (z : Cut W.T) :
    IsGuard (RΓ (W.XG (.clear _) t.w)) (p :: z :: t.ps) g := by
  obtain ⟨hok, r, m, reg, guard⟩ := h
  refine (W.isPMatG (.clear _) hok).toIsSheaf.guard_slot reg guard ?_
  refine (List.Perm.swap ..).subperm.trans ?_
  exact (List.subperm_cons _).mpr (List.singleton_subperm_iff.mpr (List.mem_cons_of_mem _ m))

variable (i : W.I) (v : W.Plc) (s d : W.Depth)

lemma Tray.Twin.trim (h : t.Twin p g) (b : W.Cap) (e : g.val = W.pole i b)
    (pay : v.get b ≤ d) :
    IsGuard (RΓ (W.XG (.clear _) t.w)) (p :: W.pin i v s :: t.ps) (W.pin i v d) := by
  let a := v.single (d ⊔ 0)
  let c := (a ⊔ b) - a
  have off : v.get c = 0 := by
    unfold c a
    rw [Places.get_sub, Places.get_sup, Places.get_single,
      sup_eq_left.mpr (pay.trans le_sup_left), sub_self]
  let u : Cut W.P := ⟨c.uniform, by
    rw [← Ctrl.uniform_zero, Ctrl.uniform_le_uniform]
    exact sub_nonneg.mpr le_sup_left⟩
  refine (h.extend _).mono_add (u := pinCut i u) ?_ ?_
  · let z : Cut W.P := ⟨(v.single (s ⊔ 0)).uniform, by
      rw [← Ctrl.uniform_zero, Ctrl.uniform_le_uniform]; simp⟩
    have hz : apart u.val z.val := v.apart_single off _
    exact ((W.frameG (.clear _) h.1).sliced.cr i hz).of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
  · change g.val ≤ W.pole i a + W.pole i ((a ⊔ b) - a)
    rw [← map_add, add_sub_cancel, e]
    exact (W.pole_le ..).mpr le_sup_right

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
