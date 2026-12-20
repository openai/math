module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub

/-!
# API for the unique zero object convention
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} {X : C.Ob} {U : C.Cut} {f : C.Arr}

theorem Arr.Mono.src_full_eq_bot (m : f.Mono) :
    f.src.full = ⊥ ↔ f.im = ⊥ := by
  simpa only [Arr.map_bot, Arr.map_full] using (m.map_inj le_rfl bot_le).symm

theorem Arr.Epi.tgt_full_eq_bot (e : f.Epi) :
    f.tgt.full = ⊥ ↔ f.ker = f.src.full := by
  rw [eq_comm, ← e.comap_inj bot_le le_rfl, Arr.comap_bot, Arr.comap_full rfl]

theorem Ob.full_sub_eq_bot [C.Reg] (h : U ≤ X.full) :
    (X.sub U).full = ⊥ ↔ U = ⊥ := by
  simpa only [src_incl, im_incl h] using (X.mono_incl U).src_full_eq_bot

theorem Ob.full_quot_eq_bot [C.Coker] (h : U ≤ X.full) :
    (X.quot U).full = ⊥ ↔ U = X.full := by
  simpa only [src_proj, tgt_proj, ker_proj h] using (X.epi_proj U).tgt_full_eq_bot

variable [C.Ab] [C.StrictZero]

namespace Ob

theorem full_eq_bot : X.full = ⊥ ↔ X = 0 :=
  ⟨StrictZero.eq_zero _, fun h => h ▸ full_zero⟩

theorem full_ne_bot : X.full ≠ ⊥ ↔ X ≠ 0 := not_congr full_eq_bot

theorem sub_eq_zero (h : U ≤ X.full) :
    X.sub U = 0 ↔ U = ⊥ :=
  full_eq_bot.symm.trans (full_sub_eq_bot h)

theorem quot_eq_zero (h : U ≤ X.full) :
    X.quot U = 0 ↔ U = X.full :=
  full_eq_bot.symm.trans (full_quot_eq_bot h)

variable (X)

theorem sub_bot : X.sub ⊥ = 0 := (sub_eq_zero bot_le).mpr rfl

theorem quot_full : X.quot X.full = 0 := (quot_eq_zero le_rfl).mpr rfl

theorem incl_bot : X.incl ⊥ = (0 : C.Ob).zero X := by
  rw [← sub_bot X, Arr.eq_zero_iff_im (X.incl_on ⊥)]
  exact im_incl bot_le

theorem proj_full : X.proj X.full = X.zero 0 := by
  rw [← quot_full X, Arr.eq_zero_iff_ker (X.proj_on X.full)]
  exact ker_proj le_rfl

theorem incl_full : X.incl X.full = X.id :=
  StrictZero.incl_full X

theorem proj_bot : X.proj ⊥ = X.id :=
  StrictZero.proj_bot X

theorem sub_full : X.sub X.full = X := by
  simpa using congrArg Arr.src X.incl_full

theorem quot_bot : X.quot ⊥ = X := by
  simpa using congrArg Arr.tgt X.proj_bot

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
