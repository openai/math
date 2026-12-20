module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Defs
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-!
# Term lifts along amplifications and stage extensions

These preserve joins, meets, top and bottom. Composition is literal,
and isomorphic amplifications give the same lift.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

variable {s : Kit}

namespace Term

variable {I : Type} [Fintype I] {P : Pins I} {X Y Z : s.N.Ob}

theorem fat_mono {U V : Term s P X} (h : U ≤ V) (u : Fat X Y) :
    U.fat u ≤ V.fat u :=
  map_mono (amp_mono h _) _ _

@[simp] theorem fat_bot (u : Fat X Y) :
    (⊥ : Term s P X).fat u = ⊥ := by rw [fat, amp_bot, map_bot]

@[simp] theorem fat_top (u : Fat X Y) :
    (⊤ : Term s P X).fat u = ⊤ := by
  rw [fat, amp_top, map_top_of_epi u.f_on u.f_iso.2]

@[simp] theorem fat_sup (U V : Term s P X) (u : Fat X Y) :
    (U ⊔ V).fat u = U.fat u ⊔ V.fat u := by
  rw [fat, amp_sup, map_sup]; rfl

@[simp] theorem fat_inf [s.N.FlatRects] (U V : Term s P X) (u : Fat X Y) :
    (U ⊓ V).fat u = U.fat u ⊓ V.fat u := by
  rw [fat, amp_inf, map_inf_of_mono _ _ u.f_on u.f_iso.1]; rfl

@[simp] theorem fat_refl (U : Term s P X) :
    U.fat (.refl X) = U := by
  rw [fat, Fat.refl_W, Fat.refl_f, amp_one, map_cast, map_id]

@[simp] theorem fat_tensor (U : Term s P X) (Y : s.N.Ob) :
    U.fat (.tensor X Y) = U.amp Y :=
  map_id (U.amp Y)

theorem fat_trans (U : Term s P X) (u : Fat X Y) (v : Fat Y Z) :
    U.fat (u.trans v) = (U.fat u).fat v := by
  unfold fat
  have hid : v.W.id :ₒ v.W ⟶ v.W := ⟨rfl, rfl⟩
  rw [amp_map _ u.f_on, map_map _ (u.f_on.mul hid) v.f_on, amp_amp, map_cast]
  rfl

theorem fat_eq (U : Term s P X) {u v : Fat X Y} (h : u.Sim v) :
    U.fat u = U.fat v := by
  rcases h with ⟨i, hi, ii, ei⟩
  have hii : (X.id * i) :ₒ X * u.W ⟶ X * v.W := Arr.On.mul ⟨rfl, rfl⟩ hi
  rw [fat, ← ei, ← map_map _ hii v.f_on, map_id_mul_amp_of_epi U hi ii.2]
  rfl

theorem lift_fat {I' : Type} [Fintype I'] {P' : Pins I'}
    (U : Term s P X) (u : Fat X Y) (e : PinEmb P P') :
    (U.fat u).lift e = (U.lift e).fat u :=
  rfl

end Term

namespace Stage

variable {Ω : Samples} {D C : Type} {a : D → C} {S T T' : Stage s Ω a}

namespace Ext

theorem lift_mono (e : Ext S T) : Monotone e.lift :=
  fun _ _ h => Term.fat_mono (Term.lift_mono h _) _

@[simp] theorem lift_bot (e : Ext S T) : e.lift ⊥ = ⊥ := by
  rw [lift, Term.lift_bot, Term.fat_bot]

@[simp] theorem lift_top (e : Ext S T) : e.lift ⊤ = ⊤ := by
  rw [lift, Term.lift_top, Term.fat_top]

@[simp] theorem lift_sup (e : Ext S T) (U V : S.Tpl) :
    e.lift (U ⊔ V) = e.lift U ⊔ e.lift V := by
  rw [lift, Term.lift_sup, Term.fat_sup]; rfl

@[simp] theorem lift_inf [s.N.FlatRects] (e : Ext S T) (U V : S.Tpl) :
    e.lift (U ⊓ V) = e.lift U ⊓ e.lift V := by
  rw [lift, Term.lift_inf, Term.fat_inf]; rfl

@[simp] theorem refl_lift (U : S.Tpl) : (refl S).lift U = U :=
  Term.fat_refl U

theorem trans_lift (e : Ext S T) (f : Ext T T') (U : S.Tpl) :
    (e.trans f).lift U = f.lift (e.lift U) := by
  unfold lift
  rw [trans_amp, Scale.Amp.trans_toFat, Term.fat_trans, Term.lift_fat]
  rfl

theorem Sim.lift_eq {e f : Ext S T} (h : e.Sim f) (U : S.Tpl) :
    e.lift U = f.lift U := by
  rw [lift, lift, h.geo]
  exact Term.fat_eq _ h.amp

end Ext

variable (S)

theorem geoExt_lift {g : Geo Ω a} (e : S.toGeo.Ext g) (U : S.Tpl) :
    (S.geoExt e).lift U = U.lift e.pe :=
  Term.fat_refl (U.lift e.pe)

theorem ampExt_lift {m : Scale s} (u : S.toScale.Amp m) (U : S.Tpl) :
    (S.ampExt u).lift U = U.fat u.toFat :=
  rfl

end Stage
end OAI.NumberTheory.BSD.RADCOM.C10
