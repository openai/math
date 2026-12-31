module

public import OAI.NumberTheory.Langlands.Hide
public import OAI.NumberTheory.Langlands.Equip.EquipPlus
public import OAI.NumberTheory.Langlands.Body.BodyComap

/-! Hiding through a surjective homomorphism. -/

public section

namespace OAI.NumberTheory.Langlands.Equip

variable {W V : Type} [Finite V]

theorem pre_comap {f : W → V} (hf : Equip f) (r : Reading V) :
    (hf.pre r).part = r.part.comap f := by ext; rw [pre_same, Partn.same_comap]

variable [AddCommGroup W] [AddCommGroup V] {f : W →+ V} (hf : Equip f) (r : Reading V)

theorem diff_pre : (hf.pre r).diff = r.diff.comap f := by
  ext w
  rw [Body.mem_comap]
  constructor
  · rintro ⟨x,y,h,rfl⟩
    rw [map_sub]; rw [pre_same] at h
    exact r.sub_mem_diff h
  · rintro ⟨x,y,h,e⟩
    obtain ⟨v,rfl⟩ := hf.surjective y
    refine ⟨w+v,v,?_,add_sub_cancel_right ..⟩
    rwa [pre_same, map_add, ← e, sub_add_cancel]

variable [Finite W]

theorem hidden_pre :
    (hf.pre r).hidden =
      r.hidden + (Real.log (Nat.card W) - Real.log (Nat.card V)) := by
  have hm : (hf.pre r).part.mass = r.part.mass := by
    rw [pre_comap, Partn.mass, Partn.count_comap hf.surjective]; rfl
  rw [← r.mass_add_hidden, ← (hf.pre r).mass_add_hidden, hm]
  abel

theorem hideCost_pre (A : Body V) :
    (hf.pre r).hideCost (A.comap f) = r.hideCost A := by
  rw [Reading.hideCost_eq, Reading.hideCost_eq, diff_pre, Body.drift_comap _ _ hf.surjective,
    Body.vol_comap A hf.surjective, hidden_pre, add_sub_add_right_eq_sub]

end OAI.NumberTheory.Langlands.Equip
