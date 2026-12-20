module
public import OAI.NumberTheory.BSD.C03.Maps
public import OAI.NumberTheory.BSD.C03.ProjAttr
public import OAI.NumberTheory.BSD.Cat.Zero

/-!
# The zero bundle
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage

variable {C : Stage}

theorem TF.vol_eq_zero {X : C.Obj} (h : TF X) : X.vol = 0 ↔ Subsingleton X :=
  ⟨fun hv => Obj.subsingleton_iff_top_eq_bot.mpr (h _ hv),
    Obj.vol_eq_zero_of_subsingleton⟩

namespace AC.Bundle

variable {A : AC} {B D : A.Bundle}

instance : Zero A.Bundle :=
  ⟨⟨0, 0, A.η.zeroLink, fun _ _ => Subsingleton.elim ..⟩⟩

@[acproj] theorem zero_obj : (0 : A.Bundle).obj = 0 := rfl
@[acproj] theorem zero_fiber : (0 : A.Bundle).fiber = 0 := rfl
@[acproj] theorem zero_link : (0 : A.Bundle).link = A.η.zeroLink := rfl

instance : Subsingleton (0 : A.Bundle).obj := Obj.subsingleton_zero
instance : Subsingleton (0 : A.Bundle).fiber := Obj.subsingleton_zero

@[simp] theorem rank_zero : (0 : A.Bundle).rank = 0 := Obj.vol_zero

theorem rank_eq_zero : B.rank = 0 ↔ Subsingleton B.obj := by
  rw [← B.vol_obj, B.free.vol_eq_zero]

theorem subsingleton_fiber_iff : Subsingleton B.fiber ↔ Subsingleton B.obj := by
  rw [← Obj.vol_eq_zero, ← rank_eq_zero]
  rfl

instance (priority := low) [Subsingleton (B.obj ⟶ₒ D.obj)] : Subsingleton (B ⟶ᵦ D) :=
  ⟨fun _ _ => Hom.ext (Subsingleton.elim ..)⟩

instance (priority := low) [Subsingleton (B.obj ≅ₒ D.obj)] : Subsingleton (B ≅ᵦ D) :=
  ⟨fun _ _ => Iso.ext (Subsingleton.elim ..)⟩

def Iso.ofSubsingleton (hb : Subsingleton B.obj) (hd : Subsingleton D.obj) : B ≅ᵦ D :=
  B.ofIso D (.ofSubsingleton hb hd)

end AC.Bundle
end OAI.NumberTheory.BSD
