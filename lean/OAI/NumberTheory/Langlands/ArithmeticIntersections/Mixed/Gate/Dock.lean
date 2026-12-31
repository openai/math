module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AssemblyAPI.AssemblyAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.SimultaneousAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Load
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.Medium

/-!
# Loading a live dock stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate

open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {C : GField → ℝ}
  {o : OrdFrame} {D : BX.Ordinary B T C o} {M : Machine o T}
  {P : Pool B} {a : Marking B}

def Berth (P : Pool B) (T : PlaceTower) (k : ℕ) (w : ℝ) : Prop :=
  ∃ (z : Stage B T k) (i u : Marking B), z.Valid ∧ z.W.w = w ∧
    i.Joint ∧ u ≤ i ∧ u ∈ P ∧ z.Live i

theorem berth [API] [WidthTheory] [ResonanceTheory] [HaveGroupingKit]
    (hd : D.Correct) (h : M.Launch (press D) D.screen)
    (g : P.Gathers) (ha : a ∈ P) (hj : Marking.Joint (D.marking ⊔ a))
    (k : ℕ) {w} (hw : 0 < w) :
    Berth P T k w := by
  obtain ⟨r, dense, c⟩ := g dockU
    (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum)
  obtain ⟨u, hu, hl⟩ := c (fun _ => a) (fun _ => ha)
  obtain ⟨W, rfl⟩ : ∃ W : o.Width, W.w = w :=
    ⟨_, OrdFrame.width_w hw.le⟩
  let m := o.stdAxes
  have hm : 0 < m.ρ := one_pos
  obtain ⟨d, dv⟩ := h.dock r k m W hm hw _ (inv_pos.mpr (m.r_pos hm (T.K k)))
  obtain ⟨E, full, sync, base⟩ := load h.offer hm hw dv.returns
  let z : Stage B T k := ⟨o, C, D, M, r, m, W, d, E⟩
  have hz : z.Valid :=
    ⟨hd, dv, hw, hm, h.offer.medium.toSlots.valid hm hw, full, sync, base⟩
  obtain ⟨i, ji, ui, live⟩ := API.live hz hj hl
  exact ⟨z, i, u, hz, rfl, ji, ui, hu, live⟩

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
