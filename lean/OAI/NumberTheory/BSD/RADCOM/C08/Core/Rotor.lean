module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.RotorDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Base
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact

/-!
# Canonical rotor in arithmetic systems
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Ob Arr

variable [EvalTheory] {W : Coh}

namespace Coh.Place
variable [W.Strict] {v : W.Place} (ω : v.Ev)


private lemma local_tensor {A B : W.C.Ob} (h : ω.len.Local B.full) :
    ω.len.Local (A * B).full := by
  have BA : v.Local (B * A) := by
    obtain ⟨h, s, e⟩ := ω.local_full_iff.mp h
    refine ⟨h, s, ?_⟩
    unfold power incoming at e ⊢
    rw [id_mul, ← mul_assoc, im_mul, e, Cut.bot_mul_cut]
  rw [← src_swap A B]
  apply ω.len.local_of_mono (mono_swap _ _)
  rw [tgt_swap]
  exact ω.local_full BA

theorem Ev.len_bundle_mul_cut {A B : W.C.Ob} {U : W.C.Cut}
    (ha : W.Bundle A) (hb : v.Local B) (hu : U ≤ B.full) :
    ω.len (A.full * U) = W.r A * ω.len U := by
  have h := (ω.len.local_im_iff (mono_incl B U)).mp (by
    rw [im_incl hu]
    exact (ω.local_full hb).of_le hu)
  have e := ω.len.arr_of_mono (mono_incl B U) h
  have E := ω.len.arr_of_mono (ha.flat.mono_id_mul (mono_incl B U)) (by
    rw [src_mul, src_id]; exact local_tensor ω h)
  rw [LocLen.arr, im_incl hu] at e
  rw [LocLen.arr, im_mul, im_id, im_incl hu, src_mul, src_id,
      ω.len_bundle_mul ha (ω.local_full_iff.mp h), ← e] at E
  exact E

end Coh.Place

namespace Rotation

variable [W.Here] {P : GoodSet} {G : QGroup} (R : Rotation (W.evalBase P) G)

/-- Canonical rotor in arithmetic systems. -/
abbrev rotor : Rotor W G where
  base := W.evalBase P
  rotation := R
  v p := W.place (some p.val)
  eval _ := Coh.Place.Ev.len

theorem rotor_law {R : Rotation (W.evalBase P) G} (h : R.Haar) : R.rotor.Law where
  haar := h
  extended p := W.extended _
  weight p := W.place_weight _
  coprime _ _ h := W.coprime (fun e => h (Subtype.ext (Option.some.inj e)))
  local_eval p ω _ := Coh.Place.Ev.local_full ω
  measurable p _ U _ _ := (Coh.Place.continuous_len _ U).measurable
  integral p _ U hl hu := (R.rotor.v p).integral_len hl hu |>.trans (by
    change W.charge U / (W.place _).weight = _
    rw [W.place_weight, div_one])
  eval_mul p ω _ _ _ := Coh.Place.Ev.len_bundle_mul_cut ω
  eval_spec p ω _ _ _ hx hh :=
    Coh.Place.Ev.len_spec ω hh ((W.extended _).dom hx.toHost)
  eval_spec_mul p ω _ _ _ _ _ hx hh :=
    Coh.Place.Ev.len_spec_mul ω hh ((W.extended _).dom hx.toHost)

end Rotation
end OAI.NumberTheory.BSD.RADCOM
