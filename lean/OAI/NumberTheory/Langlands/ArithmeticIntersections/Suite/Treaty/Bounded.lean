module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Treaty

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Treaty

open Arith
set_option autoImplicit false

theorem bounded_partner (h : Treaty) (A : Base) [Full A.R] [A.R.Trimmed] :
    ∃ B : Base, Full B.R ∧ B.R.Trimmed ∧ A.SizePreserved B ∧ ∃ r, A.Dual B r := by
  have := h.duality
  obtain ⟨B,hs,r,hr⟩ := Base.DualBaseAPI.exists_dual A
  exact ⟨B, Base.DualBaseAPI.full hr inferInstance, Base.DualBaseAPI.trimmed hr inferInstance,
    hs, r, hr⟩

theorem size_scale {A B : Base} (h : A.SizePreserved B) (c : PosReal) :
    (A.scale c).SizePreserved (B.scale c) := by
  rintro κ hi ⟨s,t⟩
  obtain ⟨s',t'⟩ := h κ hi ⟨s,t⟩
  exact ⟨s',t'⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Treaty
