module

public import OAI.NumberTheory.Langlands.EquivDefs
public import OAI.NumberTheory.Langlands.AbelConcrete
import OAI.NumberTheory.Langlands.ConcreteBasic

/-! Pull back abelian coordinates along an equivalence. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

universe u
variable {C D : Ac.{u}} [Abel D] (F : AF C D)

def recoveredModel : ModelA.{u,u} C where
  El X := El (F X)
  act f := (F.map f).addHom
  act_aid {X} x := by
    rw [F.map_aid]
    exact Mor.aid_apply x
  act_seq f g x := by
    rw [F.map_seq]
    exact Mor.seq_apply (F.map f) (F.map g) x
  act_add f g x := by
    rw [F.map_add]
    exact Mor.add_apply (F.map f) (F.map g) x

variable {F}

theorem IsEquiv.recoveredGood (h : F.IsEquiv) : F.recoveredModel.Good where
  faithful _ _ eq := h.faithful (Mor.ext eq)
  hasKer {X Y} f := by
    obtain ⟨K, i, hi, hi'⟩ := Abel.good.hasKer (F.map f)
    change ExactA i (F.map f) at hi'
    obtain ⟨K', ⟨e⟩⟩ := h.essSurj K
    obtain ⟨j, hj⟩ := h.full (e.hom ≫ₐ i)
    refine ⟨K', j, ?_⟩
    change (F.map j).Monic ∧ ExactA (F.map j) (F.map f)
    rw [hj]
    refine ⟨e.hom_monic.seq hi, fun x => (hi' x).trans ⟨?_, ?_⟩⟩
    · rintro ⟨k, rfl⟩
      exact ⟨e.inv k, by simp⟩
    · rintro ⟨k, rfl⟩
      exact ⟨e.hom k, by simp⟩
  hasCoker {X Y} f := by
    obtain ⟨Q, p, hp, hp'⟩ := Abel.good.hasCoker (F.map f)
    change p.Epic at hp
    change ExactA (F.map f) p at hp'
    obtain ⟨Q', ⟨e⟩⟩ := h.essSurj Q
    obtain ⟨q, hq⟩ := h.full (p ≫ₐ e.inv)
    refine ⟨Q', q, ?_⟩
    change (F.map q).Epic ∧ ExactA (F.map f) (F.map q)
    rw [hq]
    refine ⟨hp.seq e.inv_epic, fun y => ?_⟩
    rw [Mor.seq_apply, ← hp']
    exact ⟨fun h => e.inv_monic (h.trans e.inv.map_zero.symm),
      fun h => by rw [h, Mor.map_zero]⟩
  reflects f hb := by
    obtain ⟨g, h1, h2⟩ := Abel.good.reflects (F.map f) hb
    obtain ⟨g, rfl⟩ := h.full g
    exact ⟨g, h.faithful (by rw [F.map_aid, F.map_seq, h1]),
      h.faithful (by rw [F.map_aid, F.map_seq, h2])⟩

abbrev IsEquiv.recovered (h : F.IsEquiv) : Abel C :=
  ⟨F.recoveredModel, h.recoveredGood⟩

end OAI.NumberTheory.Langlands.AF
