module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HS
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.SUL
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AbPull

/-! Helpers for `HS.Setup`. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.HS.Setup
open OAI.NumberTheory.Transcendence CategoryTheory _root_.AlgebraicGeometry

variable {X Y : Scheme.{0}} {π : Y ⟶ X} {φ : Y ⟶ Y}
variable (h : Setup π φ)

lemma sul (h : Setup π φ) : StrictUniqueLift π := by
  cases h with
  | @mk k Ω _ _ _ _ _ _ _ _ _ pb =>
    have := StrictUniqueLift.of_separable k Ω
    exact StrictUniqueLift.base_change pb.flip

universe u
variable {A : AbSh.{1,u} (EtSite X)} {B : AbSh.{1,u} (EtSite Y)}

include h

/-- HS data induced from any chosen pullback. -/
abbrev induce (u : A.Arrow B) (hu : u.IsPull) (e : u.base = EtSite.map π) :
    Data A B where
  res := u
  Φ := hu.factor u (EtSite.map φ) (by rw [e,← EtSite.map_comp,h.over])
  comm := hu.factor_comp ..

lemma valid_induce (u : A.Arrow B) (hu : u.IsPull) (e : u.base = EtSite.map π) :
    (h.induce u hu e).Valid :=
  ⟨h,e,rfl,hu⟩

variable (A)

/-- HS data of canonical pullback. -/
abbrev pull : Data A ((EtSite.map π).pullAb A) :=
  h.induce _ ((EtSite.map π).isPull_pullAbArrow A) rfl

lemma valid_pull : (h.pull A).Valid := h.valid_induce ..

end OAI.AlgebraicGeometry.FunctionFieldBSD.HS.Setup
