module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSh
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ShStalk

/-! # Split points -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site Function

variable {S : Site} {X : Spc}

def Site.Pt.Split (p : S.Pt X) : Prop :=
  ∀ N : S.Nhd p.x, ∃ e, p.x ≫ e = N.t ∧ e ≫ N.u = 𝟙 _

lemma Psh.split_η (A : Psh X) (p : S.Pt X) (h : p.Split) :
    Bijective (A.η S p.x) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨N, hz⟩ := (A.η_eq_zero ..).mp hx
    obtain ⟨e, _, he⟩ := h N
    have := A.res_ρ e he x
    rwa [hz, map_zero, A.ρ_id, eq_comm] at this
  · intro y
    obtain ⟨N, x, rfl⟩ := A.exists_germ y
    obtain ⟨e, hw, he⟩ := h N
    exact ⟨_, A.germ_res (show N ⟶ Nhd.self _ _ from ⟨e, he, hw⟩) x⟩

lemma Sh.split_eval (F : Sh S X) (p : S.Pt X) (h : p.Split) :
    Bijective (fun x : F.Γ => x.val p) := by
  have he : F.atPoint p ∘ F.psh.η S p.x = fun x => x.val p :=
    funext fun x => F.atPoint_eval (S.id X) p x
  apply (congrArg Bijective he).mp
  exact Bijective.comp ⟨F.injective_atPoint p, F.surjective_atPoint p⟩ (F.psh.split_η p h)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
