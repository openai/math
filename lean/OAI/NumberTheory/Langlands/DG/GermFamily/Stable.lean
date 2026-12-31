module

public import OAI.NumberTheory.Langlands.DG.GermFamily.HZero
import OAI.NumberTheory.Langlands.DG.DGCat.PiStable
import OAI.NumberTheory.Langlands.DG.Tri

/-! Stability of germ categories. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.GermFamily

variable (s : GermFamily)

def shift {x n} (v : s.P.Shift x n) : s.cat.Shift (s.q.obj x) n where
  obj := s.q.obj v.obj
  to_ := s.q.map v.to_
  from_ := s.q.map v.from_
  to_deg := s.q.map.deg v.to_deg
  from_deg := s.q.map.deg v.from_deg
  d_to := by rw [Chain.d,v.d_to,map_zero]
  left_inv := by rw [← Strict.map_comp,v.left_inv,Strict.map_id]
  right_inv := by rw [← Strict.map_comp,v.right_inv,Strict.map_id]

instance [∀ i, Stable (s.C i)] : Stable s.cat where
  zero := by
    obtain ⟨x,h⟩ := Stable.zero (C := s.P)
    exact ⟨s.q.obj x,by rw [← Strict.map_id,h,map_zero]⟩
  cone {x y} f := by
    obtain ⟨x,rfl⟩ := s.q_surj_obj x
    obtain ⟨y,rfl⟩ := s.q_surj_obj y
    obtain ⟨f,rfl⟩ := s.q_zmap_surjective x y f
    exact ⟨s.q.cone (s.P.cone f)⟩
  shift x n := by
    obtain ⟨x,rfl⟩ := s.q_surj_obj x
    exact ⟨s.shift (s.P.shift x n)⟩

end OAI.NumberTheory.Langlands.DG.GermFamily
