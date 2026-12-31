module

public import OAI.NumberTheory.Langlands.AG.Sturdy
public import OAI.NumberTheory.Langlands.AG.GD.Stable

/-! # Stable support -/

public section

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

lemma EQC.Inv.zeros_stable {M : EQC G} {s : M.val.Sec} (h : M.Inv s) :
    G.Stable s.zeroSet := by
  intro p
  induction p using Pt.inductionField with
  | point K y =>
    rw [ptMap_point,ptMap_point,QC.Sec.zeroSet_field,QC.Sec.zeroSet_field]
    have e : G.Edge y (G.src.app y) (G.tgt.app y) := ⟨rfl,rfl⟩
    rw [← (M.act_bij e).1.eq_iff, map_zero,h e]

variable {t : Parameter G}

lemma VDiv.Effective.stable {d : VDiv t} (h : d.Effective) (g : t.Good) :
    G.Stable d.supp := by
  obtain ⟨L,rfl,s,e⟩ := h
  rw [e.supp g.toRegular]
  exact (e.inv g).zeros_stable

lemma VDivR.Eff.stable {d : VDivR t} (h : Eff d) (g : t.Good) :
    G.Stable (supp d) := by
  obtain ⟨n,hn,a,ha,e⟩ := h
  rw [supp_eq g.toRegular ha hn e]
  exact ha.stable g

end OAI.NumberTheory.Langlands.AG
