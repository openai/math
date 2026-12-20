module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Basic

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

-- API for strict categories.
set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr}
  {X Y : W.G.Cut} {h k : ℝ}

namespace Place
variable (v : W.Place)

attribute [wt_fwd] Isogeny.source Isogeny.target Isogeny.on Isogeny.generic

/-! ## Defect between cuts -/

theorem cutDefect_eq (h : ℝ) (hf : f :ₒ A ⟶ B) (X Y : W.G.Cut) :
    v.cutDefect h f X Y =
      v.weight * h * gap ((W.η.arr f).map X) Y
        - W.charge.gap ((v.redArr h f).map (v.spec h A X)) (v.spec h B Y) := by
  rw [cutDefect, hf.src, hf.tgt]

section
variable (p : 0 ≤ h) (hf : f :ₒ A ⟶ B) (a : v.Dom A X) (b : v.Dom B Y)
include p hf a b

theorem cutDefect_eq_sup :
    v.cutDefect h f X Y =
      W.charge (v.spec h B ((W.η.arr f).map X ⊔ Y)) -
        W.charge ((v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y) := by
  rw [v.cutDefect_eq h hf, gap_eq_sup, mul_sub, W.charge.gap_eq_sup, b.charge_spec p,
    ((a.map b.bundle hf).sup b).charge_spec p]
  abel

theorem cutDefect_sup_le :
    (v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y ≤
      v.spec h B ((W.η.arr f).map X ⊔ Y) :=
  (sup_le_sup (a.map_spec_le p b.bundle hf) le_rfl).trans
    ((a.map b.bundle hf).le_spec_sup p b)

theorem cutDefect_eq_inf :
    v.cutDefect h f X Y =
      W.charge (v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y)) -
        W.charge (v.spec h A (X ⊓ (W.η.arr f).comap Y)) := by
  rwₒ [v.cutDefect_eq h hf, Arr.gap_map, W.charge.gap_map, gap, Charge.gap, a.charge_spec p,
    (a.inf (b.comap a.bundle hf)).charge_spec p, mul_sub]
  abel

theorem cutDefect_inf_le :
    v.spec h A (X ⊓ (W.η.arr f).comap Y) ≤
      v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y) :=
  (a.spec_inf_le p (b.comap a.bundle hf)).trans
    (inf_le_inf le_rfl (b.spec_comap_le p a.bundle hf))

theorem cutDefect_nonneg : 0 ≤ v.cutDefect h f X Y := by
  rw [v.cutDefect_eq_inf p hf a b, sub_nonneg]
  exact (v.tor_red p A).strict.mono_le (by wt) (v.cutDefect_inf_le p hf a b)

theorem cutDefect_le : v.cutDefect h f X Y ≤
    v.weight * h * gap ((W.η.arr f).map X) Y := by
  rw [v.cutDefect_eq h hf, Charge.gap, sub_le_self_iff, sub_nonneg]
  exact (v.tor_red p B).strict.mono_le (by wt) inf_le_left

theorem cutDefect_zero_sup :
    v.cutDefect h f X Y = 0 ↔
      v.spec h B ((W.η.arr f).map X ⊔ Y) =
        (v.redArr h f).map (v.spec h A X) ⊔ v.spec h B Y := by
  rw [v.cutDefect_eq_sup p hf a b, _root_.sub_eq_zero]
  refine ⟨fun e => ?_, congrArg _⟩
  by_contra n
  exact ((v.tor_red p B).strict.mono_lt
    (((a.map b.bundle hf).sup b).spec_le p)
    ((v.cutDefect_sup_le p hf a b).lt_of_ne (Ne.symm n))).ne' e

theorem cutDefect_zero_inf :
    v.cutDefect h f X Y = 0 ↔
      v.spec h A (X ⊓ (W.η.arr f).comap Y) =
        v.spec h A X ⊓ (v.redArr h f).comap (v.spec h B Y) := by
  rw [v.cutDefect_eq_inf p hf a b, _root_.sub_eq_zero, eq_comm]
  refine ⟨fun e => ?_, congrArg _⟩
  by_contra n
  exact ((v.tor_red p A).strict.mono_lt (by wt)
    ((v.cutDefect_inf_le p hf a b).lt_of_ne n)).ne e

end

theorem down_map_red_spec (p : 0 ≤ h) (le : h ≤ k) (hf : f :ₒ A ⟶ B)
    (a : v.Dom A X) :
    (v.down k h B).map ((v.redArr k f).map (v.spec k A X)) =
      (v.redArr h f).map (v.spec h A X) := by
  have t := v.redArr_reduce h (v.redArr_on k hf)
  rw [v.redArr_redArr_of_le p le] at t
  rw [← a.down_spec p le, down, down, ← map_comp, ← t, map_comp]

private theorem charge_map_bound {A} {U V : W.C.Cut} (t : W.Tor A)
    (s : f.src = A) (u : U ≤ A.full) (l : V ≤ U) :
    W.charge (f.map U) - W.charge (f.map V) ≤ W.charge U - W.charge V := by
  rwₒ [W.charge.map_eq_gap, W.charge.map_eq_gap, Charge.gap, Charge.gap,
    sub_sub_sub_comm, sub_le_self_iff, sub_nonneg]
  exact t.strict.mono_le (by wt) (inf_le_inf l le_rfl)

theorem cutDefect_mono (p : 0 ≤ h) (le : h ≤ k) (hf : f :ₒ A ⟶ B)
    (a : v.Dom A X) (b : v.Dom B Y) :
    v.cutDefect h f X Y ≤ v.cutDefect k f X Y := by
  have q := p.trans le
  have c := (a.map b.bundle hf).sup b
  rw [v.cutDefect_eq_sup p hf a b, v.cutDefect_eq_sup q hf a b,
    ← c.down_spec p le, ← b.down_spec p le,
    ← v.down_map_red_spec p le hf a, ← map_sup]
  exact charge_map_bound (v.tor_red q B) (src_reduce ..)
    (c.spec_le q) (v.cutDefect_sup_le q hf a b)

theorem cutDefect_full_bot (p : 0 ≤ h) (hf : f :ₒ A ⟶ B) (a : W.Bundle A) (b : W.Bundle B) :
    v.cutDefect h f (W.η.ob A).full ⊥ = v.defect h f := by
  rwₒ [v.cutDefect_eq h hf, v.spec_full p a, v.spec_bot p b, map_full, map_full]
  simp [defect, gap, Charge.gap]

theorem cutDefect_id (p : 0 ≤ h) (a : v.Dom A X) (Y : W.G.Cut) :
    v.cutDefect h A.id X Y =
      v.weight * h * gap X Y - W.charge.gap (v.spec h A X) (v.spec h A Y) := by
  rwₒ [v.cutDefect_eq h (A := A) (B := A), W.η.arr_idT, map_id, redArr_id, map_id,
    inf_of_le_left, inf_of_le_left]

/-! ## Defect for a map -/

theorem im_red_le (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    (v.redArr h f).im ≤ v.spec h B (W.η.arr f).im := by
  rw [v.im_redArr h t, (b.reg_im t).spec_eq_reduce v p]
  apply map_mono
  rwₒ [(b.reg_im t).le_sat_iff, W.η.cut_imT]

theorem defect_eq_im (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    v.defect h f = W.charge (v.spec h B (W.η.arr f).im) - W.charge (v.redArr h f).im := by
  rw [((b.reg_im t).dom v).charge_spec p, defect, len_im]

theorem defect_nonneg (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    0 ≤ v.defect h f := by
  rw [v.defect_eq_im p t b, sub_nonneg]
  exact (v.tor_red p B).strict.mono_le (((b.reg_im t).dom v).spec_le p) (v.im_red_le p t b)

theorem defect_zero_im (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    v.defect h f = 0 ↔ v.spec h B (W.η.arr f).im = (v.redArr h f).im := by
  rw [v.defect_eq_im p t b, _root_.sub_eq_zero]
  refine ⟨fun e => ?_, congrArg _⟩
  by_contra n
  exact ((v.tor_red p B).strict.mono_lt (((b.reg_im t).dom v).spec_le p)
    ((v.im_red_le p t b).lt_of_ne (Ne.symm n))).ne' e

theorem defect_of_eta_epi (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B)
    (e : (W.η.arr f).Epi) :
    v.defect h f = W.d (v.red h B) - W.charge (v.redArr h f).im := by
  rw [v.defect_eq_im p t b, e.im, W.η.tgt_arr, t, v.spec_full p b, charge_full]

theorem defect_zero_epi (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B)
    (e : (W.η.arr f).Epi) :
    v.defect h f = 0 ↔ (v.redArr h f).Epi := by
  rw [v.defect_zero_im p t b, e.im, W.η.tgt_arr, t, v.spec_full p b, Epi, tgt_redArr, t, eq_comm]

theorem defect_le (p : 0 ≤ h) (f : W.C.Arr) :
    v.defect h f ≤ v.weight * h * len (W.η.arr f) := by
  rw [defect, sub_le_self_iff, ← W.charge.zero]
  exact (v.tor_red p f.tgt).strict.mono_le (by wt) bot_le

theorem down_im_red (p : 0 ≤ h) (le : h ≤ k) (t : f.tgt = B) :
    (v.down k h B).map (v.redArr k f).im = (v.redArr h f).im := by
  rw [v.im_redArr k t, v.im_redArr h t, down, ← map_comp, v.reduce_reduce_of_le p le]

theorem defect_mono (p : 0 ≤ h) (le : h ≤ k) (t : f.tgt = B) (b : W.Bundle B) :
    v.defect h f ≤ v.defect k f := by
  have q := p.trans le
  have c := (b.reg_im t).dom v
  rw [v.defect_eq_im p t b, v.defect_eq_im q t b, ← c.down_spec p le, ← v.down_im_red p le t]
  exact charge_map_bound (v.tor_red q B) (src_reduce ..)
    (c.spec_le q) (v.im_red_le q t b)

section
variable (p : 0 ≤ h) (hf : f :ₒ A ⟶ B) (a : W.Bundle A) (b : W.Bundle B)
include p hf a b

theorem le_ker_red :
    v.spec h A (W.η.arr f).ker ≤ (v.redArr h f).ker := by
  have le := (b.dom_bot v).spec_comap_le p a hf
  rwa [v.spec_bot p b, comap_bot, comap_bot] at le

theorem defect_eq_ker :
    v.defect h f = W.charge (v.redArr h f).ker - W.charge (v.spec h A (W.η.arr f).ker) := by
  rwₒ [← v.cutDefect_full_bot p hf a b, v.cutDefect_eq_inf p hf (a.dom_full v) (b.dom_bot v),
    v.spec_full p a, v.spec_bot p b, comap_bot, comap_bot, inf_of_le_right, inf_of_le_right]

theorem defect_zero_ker :
    v.defect h f = 0 ↔ v.spec h A (W.η.arr f).ker = (v.redArr h f).ker := by
  rwₒ [← v.cutDefect_full_bot p hf a b, v.cutDefect_zero_inf p hf (a.dom_full v) (b.dom_bot v),
    v.spec_full p a, v.spec_bot p b, comap_bot, comap_bot, inf_of_le_right, inf_of_le_right]

theorem defect_of_eta_mono (m : (W.η.arr f).Mono) :
    v.defect h f = W.charge (v.redArr h f).ker := by
  rw [v.defect_eq_ker p hf a b, m.ker, v.spec_bot p a, W.charge.zero, sub_zero]

theorem defect_zero_mono (m : (W.η.arr f).Mono) :
    v.defect h f = 0 ↔ (v.redArr h f).Mono := by
  rw [v.defect_zero_ker p hf a b, m.ker, v.spec_bot p a, eq_comm]
  rfl

end
end Place

namespace Isogeny
variable (hf : W.Isogeny A B f) (v : W.Place) (p : 0 ≤ h)
include hf p

theorem defect_eq_ker : v.defect h f = W.charge (v.redArr h f).ker :=
  v.defect_of_eta_mono p hf.on hf.source hf.target hf.generic.mono

theorem defect_zero : v.defect h f = 0 ↔ (v.redArr h f).Iso := by
  have a := v.defect_zero_mono p hf.on hf.source hf.target hf.generic.mono
  have b := v.defect_zero_epi p hf.on.tgt hf.target hf.generic.epi
  exact ⟨fun e => ⟨a.mp e, b.mp e⟩, fun i => a.mpr i.mono⟩

end Isogeny
end OAI.NumberTheory.BSD.RADCOM.Coh
