module

public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Sheet

/-- A tape with its kernel map. -/
@[ext] structure Kernel (W : Coh) (G : QGroup) where
  obj : W.C.Ob
  ker : Profile G → W.G.Cut
  width : ℝ
  ρ : ℝ

namespace Kernel

variable {W : Coh} {G : QGroup} (T : Kernel W G)

/-- Elementary axioms. -/
structure Basic : Prop where
  neutral : W.Neutral T.obj
  width_nonneg : 0 ≤ T.width
  ρ_pos : 0 < T.ρ
  rank : W.r T.obj = T.ρ * T.width
  visible (P) : W.Visible T.obj (T.ker P)
  ker_sup (P Q) : T.ker (P ⊔ Q) = T.ker P ⊓ T.ker Q
  len_ker (P) : len (T.ker P) = T.ρ * max (T.width - P.mass) 0

/-- Tape with left spectator. -/
@[simps] def amplify (A : W.C.Ob) : Kernel W G where
  obj := A * T.obj
  ker P := (W.η.ob A).full * T.ker P
  width := T.width
  ρ := W.r A * T.ρ

/-- Tape with right spectator. -/
@[simps] def amplifyRight (A : W.C.Ob) : Kernel W G where
  obj := T.obj * A
  ker P := T.ker P * (W.η.ob A).full
  width := T.width
  ρ := T.ρ * W.r A

/-- Transport along an isomorphism. -/
@[simps] def map (B : W.C.Ob) (f : W.G.Arr) : Kernel W G where
  obj := B
  ker P := f.map (T.ker P)
  width := T.width
  ρ := T.ρ

/-- Tagged copy of a tape. -/
def tag [W.Strict] (r : ℝ) : Kernel W G :=
  T.map (T.obj.tag r) ((W.η.ob T.obj).enter r)

section
variable [W.Strict] (r : ℝ)
@[simp] theorem tag_obj : (T.tag r).obj = T.obj.tag r := rfl
@[simp] theorem tag_ker (P) :
    (T.tag r).ker P = ((W.η.ob T.obj).enter r).map (T.ker P) := rfl
@[simp] theorem tag_width : (T.tag r).width = T.width := rfl
@[simp] theorem tag_ρ : (T.tag r).ρ = T.ρ := rfl
end

end Kernel
end OAI.NumberTheory.BSD.RADCOM
