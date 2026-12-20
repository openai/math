module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Rack
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-! Boundary-piece errors. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Rack

open Sheet Sheet.Arr
open OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {C : Sheet} {ι : Type} {F : Finset ι}
variable {s t : Rack C F} {i j : ι} {f g h k : C.Arr}

theorem Match.ker (a : s.Match i f g) : (s.leg i).im ≤ (f-g).ker := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_im.mp hx
  rw [mem_ker, src_sub, a.src, sub_apply a.par, ← comp_apply, ← comp_apply, a.eq, sub_self]
  exact ⟨(s.leg_on i).tgt ▸ (s.leg i).apply_mem y, rfl⟩

theorem Moves.cover {s' : Rack C F} (a : s.Moves t i j f h) (b : s'.Moves t i j g k)
    (e : h.im ⊔ k.im = (t.X j).full) :
    (t.leg j).im ≤ f.im ⊔ g.im := by
  rw [← map_full (t.leg_on j).src, ← e, Arr.map_sup,
    ← im_comp, ← im_comp, ← a.comm, ← b.comm]
  exact sup_le_sup (im_comp_le_im ..) (im_comp_le_im ..)

variable [C.Length] (s) {r : ℝ}

theorem length (hr : ∀ i ∈ F, (s.X i).rk = r) :
    s.total.rk = F.card * r := by
  rw [total, s.pile.rk_total]
  simp [s.part_eq, fun i : F => hr _ i.2]

theorem bound (hr : ∀ i ∈ F, (s.X i).rk = r) {Z : C.Cut}
    (P : ι → Prop) [DecidablePred P]
    (a : ∀ i ∈ F, ¬ P i → (s.leg i).im ≤ Z) :
    gap s.total.full Z ≤ (F.filter P).card * r := by
  rw [total, ← s.pile.box_full, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter,
    ← F.sum_attach]
  apply (s.pile.gap_box_left_le _ Z).trans
  rw [Finset.attach_eq_univ]
  apply Finset.sum_le_sum
  intro i _
  rw [← s.pile.src_inc, gap]
  split
  · rw [← hr i i.2, ← s.part_eq, ← s.pile.src_inc]
    exact sub_le_self _ (Cut.len_nonneg _)
  · next h =>
      have le := (s.pile.inc i).comap_mono (s.leg_eq i ▸ a i i.2 h)
      rw [comap_im] at le
      rw [inf_eq_left.mpr le, sub_self]

theorem diff (hr : ∀ i ∈ F, (s.X i).rk = r) (src : f.src = s.total)
    (P : ι → Prop) [DecidablePred P]
    (a : ∀ i ∈ F, ¬ P i → s.Match i f g) :
    len (f-g) ≤ (F.filter P).card * r := by
  rw [← Arr.len_im, ← map_full ((src_sub f g).trans src), len_map]
  · exact s.bound hr P fun i hi h => (a i hi h).ker
  · rw [src_sub, src]

end OAI.NumberTheory.BSD.RADCOM.C05.Rack
