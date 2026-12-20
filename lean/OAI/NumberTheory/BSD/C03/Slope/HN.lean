module
public import OAI.NumberTheory.BSD.C03.Slope.Defs
import OAI.NumberTheory.BSD.Prob.Degree.Opt
import OAI.NumberTheory.RankCircuits.Cash

/-!
# HN prefixes of bundles

We use the smallest (`strict`) and largest (`weak`) optimizers in the
generic lattice. Their saturations `objStrict` and `objWeak` are
also smallest and largest optimizers over all arithmetic
subobjects; here the score is modular.

A morphism `f` of bundles sends either prefix into its counterpart.
Indeed, for arithmetic subobjects U, V in the source and target,
the sum of scores is unchanged on replacing

* U by U ∩ f⁻¹V,
* V by fU + V.

Thus if U and V are optimizers so are the new pair. Functoriality
follows by extremality.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD.AC.Bundle
variable {A : AC} (B : A.Bundle) {s t : ℝ}

theorem opt_strict (s : ℝ) : B.D.Opt s (B.strict s) :=
  B.closed_D.opt_strict s

theorem opt_weak (s : ℝ) : B.D.Opt s (B.weak s) :=
  B.closed_D.opt_weak s

@[simp] theorem good_strict (s : ℝ) : B.Good (B.strict s) :=
  (B.opt_strict s).reg

@[simp] theorem good_weak (s : ℝ) : B.Good (B.weak s) :=
  (B.opt_weak s).reg

theorem price_strict (s : ℝ) : B.price (B.strict s) = B.call s + s * len (B.strict s) :=
  sub_eq_iff_eq_add.mp (B.opt_strict s).eq

theorem price_weak (s : ℝ) : B.price (B.weak s) = B.call s + s * len (B.weak s) :=
  sub_eq_iff_eq_add.mp (B.opt_weak s).eq

theorem antitone_strict : Antitone B.strict := B.closed_D.antitone_strict

theorem antitone_weak : Antitone B.weak := B.closed_D.antitone_weak

theorem strict_le_weak (s : ℝ) : B.strict s ≤ B.weak s := B.closed_D.strict_le_weak s

theorem weak_le_strict (h : s < t) : B.weak t ≤ B.strict s := B.closed_D.weak_le_strict h

theorem strict_eq_bot : B.strict s = ⊥ ↔ B.SlopesLE s := by
  constructor
  · intro h
    have e := B.price_strict s
    rw [h] at e
    simpa [SlopesLE] using e.symm
  · intro h
    have e : B.D.Opt s ⊥ := B.D.opt_iff.mpr
      ⟨B.D.reg_bot, by simp [h.call_eq]⟩
    exact bot_unique e.strict_le

theorem weak_eq_top : B.weak s = ⊤ ↔ B.SlopesGE s := by
  have r : len (⊤ : B.Cut) = B.rank := rfl
  constructor
  · intro h
    have e := B.price_weak s
    rw [h, price_top, r] at e
    rw [SlopesGE, put_eq, e]
    ring
  · intro h
    rw [SlopesGE, put_eq] at h
    have e : B.D.Opt s ⊤ := B.D.opt_iff.mpr ⟨B.D.reg_top, by
      rw [d_D, price_top, r, call_D]
      cash only [h]⟩
    exact top_unique e.le_weak

variable {B}

theorem SlopesLE.strict (h : B.SlopesLE s) : B.strict s = ⊥ := B.strict_eq_bot.mpr h
theorem SlopesGE.weak (h : B.SlopesGE s) : B.weak s = ⊤ := B.weak_eq_top.mpr h

theorem SlopesLE.weak (h : B.SlopesLE s) (hst : s < t) : B.weak t = ⊥ :=
  bot_unique ((B.weak_le_strict hst).trans_eq h.strict)

theorem SlopesGE.strict (h : B.SlopesGE s) (hts : t < s) : B.strict t = ⊤ :=
  top_unique (h.weak.ge.trans (B.weak_le_strict hts))

theorem Semistable.strict (h : B.Semistable s) (t : ℝ) :
    B.strict t = if t < s then ⊤ else ⊥ := by
  split
  · exact h.slopesGE.strict ‹_›
  · exact (h.slopesLE.mono (not_lt.mp ‹_›)).strict

theorem Semistable.weak (h : B.Semistable s) (t : ℝ) :
    B.weak t = if t ≤ s then ⊤ else ⊥ := by
  split
  · exact (h.slopesGE.mono ‹_›).weak
  · exact h.slopesLE.weak (not_le.mp ‹_›)

/-! ## Arithmetic optimizers -/

variable (B) {U : B.obj.Cut}

def ObjOpt (s : ℝ) (U : B.obj.Cut) : Prop :=
  A.dlen U - s * len U = B.call s

def objStrict (s : ℝ) : B.obj.Cut := B.sat (B.strict s)

def objWeak (s : ℝ) : B.obj.Cut := B.sat (B.weak s)

@[simp] theorem generic_objStrict (s : ℝ) : B.generic (B.objStrict s) = B.strict s :=
  (B.good_strict s).generic_sat

@[simp] theorem generic_objWeak (s : ℝ) : B.generic (B.objWeak s) = B.weak s :=
  (B.good_weak s).generic_sat

@[simp] theorem len_objStrict (s : ℝ) : len (B.objStrict s) = len (B.strict s) :=
  (B.good_strict s).len_sat

@[simp] theorem len_objWeak (s : ℝ) : len (B.objWeak s) = len (B.weak s) :=
  (B.good_weak s).len_sat

theorem objOpt_sat {x : B.Cut} (hx : B.D.Opt s x) : B.ObjOpt s (B.sat x) := by
  rw [ObjOpt, B.len_sat hx.reg]
  exact hx.eq

theorem objOpt_strict (s : ℝ) : B.ObjOpt s (B.objStrict s) :=
  B.objOpt_sat (B.opt_strict s)

theorem objOpt_weak (s : ℝ) : B.ObjOpt s (B.objWeak s) :=
  B.objOpt_sat (B.opt_weak s)

namespace ObjOpt
variable {B} (h : B.ObjOpt s U)
include h

theorem eq : A.dlen U - s * len U = B.call s := h

theorem saturated : TF U.quot := by
  rw [B.saturated_iff]
  have k := B.le_call (B.good_generic U) s
  rw [B.len_generic, ← h.eq] at k
  exact (sub_le_sub_iff_right _).mp k

theorem generic : B.D.Opt s (B.generic U) := by
  refine B.D.opt_iff.mpr ⟨B.good_generic _, ?_⟩
  rw [d_D, call_D, B.len_generic, B.price_generic h.saturated]
  exact h

theorem strict_le : B.objStrict s ≤ U := by
  rw [← B.generic_le_iff h.saturated, generic_objStrict]
  exact h.generic.strict_le

theorem le_weak : U ≤ B.objWeak s :=
  (B.le_sat_iff (B.good_weak s)).mpr h.generic.le_weak

end ObjOpt

/-! ## Functoriality -/

variable (C : A.Bundle)

theorem dlen_uncross (f : B.obj ⟶ₒ C.obj) (U : B.obj.Cut) (V : C.obj.Cut) :
    A.dlen U + A.dlen V =
      A.dlen (U ⊓ f.comap V) + A.dlen (V ⊔ f.map U) := by
  rw [← A.dlen_rank f (U ⊓ _)]
  rw [Obj.Hom.map_inf_comap, inf_assoc, inf_eq_right.mpr (f.ker_le_comap V), sup_comm]
  cash only [A.dlen_rank f U, A.dlen_mod (f.map U) V]

theorem score_uncross (f : B.obj ⟶ₒ C.obj) (U : B.obj.Cut) (V : C.obj.Cut) (s : ℝ) :
    A.dlen U - s * len U + (A.dlen V - s * len V) =
      (A.dlen (U ⊓ f.comap V) - s * len (U ⊓ f.comap V)) +
      (A.dlen (V ⊔ f.map U) - s * len (V ⊔ f.map U)) := by
  have e := f.gap_map U V
  rw [gap_eq_sup, sup_comm, gap_eq] at e
  cash only [B.dlen_uncross C f U V, congrArg (s * ·) e]

theorem ObjOpt.uncross {B C : A.Bundle} (f : B.obj ⟶ₒ C.obj)
    {U : B.obj.Cut} {V : C.obj.Cut} (hu : B.ObjOpt s U) (hv : C.ObjOpt s V) :
    B.ObjOpt s (U ⊓ f.comap V) ∧ C.ObjOpt s (V ⊔ f.map U) := by
  have hu' := B.dlen_le_call (U ⊓ f.comap V) s
  have hv' := C.dlen_le_call (V ⊔ f.map U) s
  rw [ObjOpt, ObjOpt]
  constructor <;> cash only [hu', hv', hu.eq, hv.eq, B.score_uncross C f U V s]

theorem map_objStrict_le (f : B.obj ⟶ₒ C.obj) (s : ℝ) :
    f.map (B.objStrict s) ≤ C.objStrict s :=
  let h := ObjOpt.uncross f (B.objOpt_strict s) (C.objOpt_strict s)
  Obj.Hom.map_le.mpr (h.1.strict_le.trans inf_le_right)

theorem map_objWeak_le (f : B.obj ⟶ₒ C.obj) (s : ℝ) :
    f.map (B.objWeak s) ≤ C.objWeak s :=
  let h := ObjOpt.uncross f (B.objOpt_weak s) (C.objOpt_weak s)
  le_sup_right.trans h.2.le_weak

variable {B C}

theorem Hom.map_strict_le (f : B ⟶ᵦ C) (s : ℝ) :
    f.fiber.map (B.strict s) ≤ C.strict s := by
  have h := C.generic_mono (B.map_objStrict_le C f.obj s)
  rwa [f.generic_map, generic_objStrict, generic_objStrict] at h

theorem Hom.map_weak_le (f : B ⟶ᵦ C) (s : ℝ) :
    f.fiber.map (B.weak s) ≤ C.weak s := by
  have h := C.generic_mono (B.map_objWeak_le C f.obj s)
  rwa [f.generic_map, generic_objWeak, generic_objWeak] at h

namespace Integral
variable {f : B.fiber ⟶ₒ C.fiber} (h : B.Integral C f)
include h

theorem map_strict_le (s : ℝ) : f.map (B.strict s) ≤ C.strict s := h.lift.map_strict_le s
theorem map_weak_le (s : ℝ) : f.map (B.weak s) ≤ C.weak s := h.lift.map_weak_le s

theorem len_strict_le (hf : Injective f) (s : ℝ) : len (B.strict s) ≤ len (C.strict s) := by
  rw [← Obj.Hom.len_map_of_injective hf]
  exact len_mono (h.map_strict_le s)

theorem len_weak_le (hf : Injective f) (s : ℝ) : len (B.weak s) ≤ len (C.weak s) := by
  rw [← Obj.Hom.len_map_of_injective hf]
  exact len_mono (h.map_weak_le s)

omit h in
private theorem corank (hf : Surjective f) {x y} (hxy : f.map x ≤ y) :
    C.rank - len y ≤ B.rank - len x := by
  have e := f.gap_map ⊤ y
  rw [f.map_top, Obj.Hom.range_eq_top.mpr hf, gap_of_ge le_top, gap_of_ge le_top] at e
  exact e.trans_le (sub_le_sub_left (len_mono (Obj.Hom.map_le.mp hxy)) _)

theorem corank_strict_le (hf : Surjective f) (s : ℝ) :
    C.rank - len (C.strict s) ≤ B.rank - len (B.strict s) :=
  corank hf (h.map_strict_le s)

theorem corank_weak_le (hf : Surjective f) (s : ℝ) :
    C.rank - len (C.weak s) ≤ B.rank - len (B.weak s) :=
  corank hf (h.map_weak_le s)

theorem strict_le_ker (hc : C.SlopesLE s) : B.strict s ≤ f.ker :=
  Obj.Hom.map_le.mp ((h.map_strict_le s).trans_eq hc.strict)

theorem range_le_weak (hb : B.SlopesGE s) : f.range ≤ C.weak s := by
  simpa only [hb.weak, f.map_top] using h.map_weak_le s

theorem vanishes (hb : B.SlopesGE t) (hc : C.SlopesLE s) (hst : s < t) : f = 0 := by
  have k : ⊤ ≤ f.ker := (hb.strict hst).ge.trans (h.strict_le_ker hc)
  exact Obj.Hom.ext fun _ => Obj.Hom.mem_ker.mp (k (by simp))

theorem slopesLE (hf : Injective f) (hc : C.SlopesLE s) : B.SlopesLE s :=
  B.strict_eq_bot.mp (bot_unique ((h.strict_le_ker hc).trans_eq (Obj.Hom.ker_eq_bot.mpr hf)))

theorem slopesGE (hf : Surjective f) (hb : B.SlopesGE s) : C.SlopesGE s :=
  C.weak_eq_top.mp (top_unique ((Obj.Hom.range_eq_top.mpr hf).ge.trans (h.range_le_weak hb)))

end Integral

/-! ## Calls on short exact sequences -/

theorem call_le_of_injective (B C : A.Bundle) {f : B.obj ⟶ₒ C.obj} (hf : Injective f)
    (s : ℝ) : B.call s ≤ C.call s := by
  refine B.call_le_of_dlen fun U => ?_
  have k := C.dlen_le_call (f.map U) s
  rwa [A.dlen_map_of_injective hf, Obj.Hom.len_map_of_injective hf] at k

theorem Hom.call_le (f : B ⟶ᵦ C) (hf : Injective f.fiber) (s : ℝ) :
    B.call s ≤ C.call s :=
  B.call_le_of_injective C (f.injective_iff.mp hf) s

theorem Integral.call_le {f} (h : B.Integral C f) (hf : Injective f) (s : ℝ) :
    B.call s ≤ C.call s :=
  h.lift.call_le hf s

theorem Hom.put_le (f : B ⟶ᵦ C) (hf : Surjective f.fiber) (s : ℝ) :
    C.put s ≤ B.put s := by
  rw [C.put_eq, B.put_eq, ← le_sub_iff_add_le, sub_le_iff_le_add]
  refine C.call_le_of_dlen fun V => ?_
  have e := B.score_uncross C f.obj ⊤ V s
  rw [A.dlen_top, show len (⊤ : B.obj.Cut) = B.rank from B.vol_obj, top_inf_eq, Obj.Hom.map_top] at e
  have hv : len (V ⊔ f.obj.range) = C.rank := by
    rw [← C.len_generic, C.generic_sup, f.generic_range, Obj.Hom.range_eq_top.mpr hf,
      sup_top_eq]
    rfl
  rw [hv] at e
  have dv : A.dlen (V ⊔ f.obj.range) ≤ C.mass :=
    A.dlen_le_degree (hv.trans C.vol_obj.symm)
  cash only [dv, e, B.dlen_le_call (f.obj.comap V) s] unfold [mass]

theorem Integral.put_le {f} (h : B.Integral C f) (hf : Surjective f) (s : ℝ) :
    C.put s ≤ B.put s :=
  h.lift.put_le hf s

theorem call_le_of_lexact (B C E : A.Bundle)
    {f : B.obj ⟶ₒ C.obj} {g : C.obj ⟶ₒ E.obj} (h : f.LExact g) (s : ℝ) :
    C.call s ≤ B.call s + E.call s := by
  refine C.call_le_of_dlen fun U => ?_
  have he : f.map (f.comap U) = U ⊓ g.ker := by
    have hek : f.range = g.ker := h.2
    rw [f.map_comap, hek, inf_comm]
  have d := A.dlen_rank g U
  have r := g.rank U
  rw [← he, A.dlen_map_of_injective h.1] at d
  rw [← he, Obj.Hom.len_map_of_injective h.1] at r
  rw [← d, ← r, mul_add, add_sub_add_comm, add_comm]
  exact add_le_add (B.dlen_le_call _ _) (E.dlen_le_call _ _)

theorem put_le_of_short (B C E : A.Bundle)
    {f : B.obj ⟶ₒ C.obj} {g : C.obj ⟶ₒ E.obj} (h : f.Short g) (s : ℝ) :
    C.put s ≤ B.put s + E.put s := by
  have r := h.vol
  rw [B.vol_obj, C.vol_obj, E.vol_obj] at r
  have d : B.mass + E.mass = C.mass := A.degree_short h
  rw [put_eq, put_eq, put_eq, ← d, r]
  cash only [B.call_le_of_lexact C E h.lexact s]

namespace Iso
variable (e : B ≅ᵦ C)

theorem map_strict (s : ℝ) : e.fiber.hom.map (B.strict s) = C.strict s := by
  refine le_antisymm (e.hom.map_strict_le s) ?_
  rw [← e.fiber.hom_symm_map (C.strict s)]
  exact e.fiber.hom.map_mono (e.symm.hom.map_strict_le s)

theorem map_weak (s : ℝ) : e.fiber.hom.map (B.weak s) = C.weak s := by
  refine le_antisymm (e.hom.map_weak_le s) ?_
  rw [← e.fiber.hom_symm_map (C.weak s)]
  exact e.fiber.hom.map_mono (e.symm.hom.map_weak_le s)

include e

theorem call_eq : B.call = C.call :=
  funext fun s => le_antisymm
    (B.call_le_of_injective C e.obj.bijective.1 s)
    (C.call_le_of_injective B e.symm.obj.bijective.1 s)

theorem put_eq : B.put = C.put := by
  funext s
  rw [B.put_eq, C.put_eq, e.call_eq, e.rank_eq, e.mass_eq]

theorem law_eq : B.law = C.law :=
  B.D.law_congr e.call_eq

theorem slopesLE_iff : B.SlopesLE s ↔ C.SlopesLE s := by
  rw [SlopesLE, SlopesLE, e.call_eq]

theorem slopesGE_iff : B.SlopesGE s ↔ C.SlopesGE s := by
  rw [SlopesGE, SlopesGE, e.put_eq]

end Iso
end OAI.NumberTheory.BSD.AC.Bundle
