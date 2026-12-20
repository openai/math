module

public import OAI.NumberTheory.BSD.C09.Chart.Defs
public import OAI.NumberTheory.BSD.Prob.Degree.Splits
public import OAI.NumberTheory.BSD.Prob.Label.Proj
import OAI.NumberTheory.BSD.Cat.Form.ChartBase

set_option autoImplicit false

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.Chart

variable {G : Stage} [G.Full] {P : Palette G}
  (D : Chart P) (x : P.Expr) (p : Cell (P.obj x).Cut)

open HeckeWeil.AR

theorem graph_proj :
    (D.paired x x).extd p.proj.graph = (D.d x).extd p.yes + (D.d x).extd p.no := by
  apply le_antisymm
  · have h := D.split_snd x x p.proj.graph
    have e : (inl ..).comap p.proj.graph = p.proj.ker := by ext; rfl
    rw [e, p.ker_proj, ← graphOn_top p.proj, Hom.snd_map_graphOn, Hom.map_top,
      p.range_proj, graphOn_top p.proj, add_comm] at h
    exact h
  · let U := (P.obj x).id.graphOn p.yes
    let V := (0 : P.obj x ⟶ₒ P.obj x).graphOn p.no
    have hu : U ≤ p.proj.graph := by
      rintro ⟨a,b⟩ hb
      obtain ⟨ha, e⟩ := Hom.mem_graphOn.mp hb
      exact Hom.mem_graph.mpr ((p.isProj.fix ha).trans e)
    have hv : V ≤ p.proj.graph := by
      rintro ⟨a,b⟩ hb
      obtain ⟨ha, e⟩ := Hom.mem_graphOn.mp hb
      rw [← p.ker_proj, Hom.mem_ker] at ha
      exact Hom.mem_graph.mpr (ha.trans e)
    have hd : U ⊓ V = ⊥ := by
      apply le_bot_iff.mp
      rintro ⟨a,b⟩ hb
      simp [U, V] at hb
      rcases hb with ⟨⟨_,rfl⟩,_,rfl⟩
      exact Cut.zero_mem _
    have hs : U ⊔ V = p.proj.graph := by
      refine eq_of_len (sup_le hu hv) ?_
      have h := len_val U V
      rw [hd, len_bot, zero_add] at h
      rw [h, ← graphOn_top]
      simp [U, V, p.len_add]
    have h := (D.paired x x).supermod_extd U V
    rw [hd, hs, Degree.extd_bot, zero_add, (D.integral_id x).extd_graphOn,
      (D.integral_zero x x).extd_graphOn] at h
    exact h

theorem splits_iff :
    (D.d x).Splits p ↔ D.Integral x x p.proj := by
  rw [Degree.Splits, Integral, graph_proj]

end OAI.NumberTheory.BSD.Chart
