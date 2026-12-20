module

public import OAI.NumberTheory.BSD.C03.Form.Embed
public import OAI.NumberTheory.BSD.C03.Form.ShiftPrice
import OAI.NumberTheory.BSD.C03.Place.Local

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} {X : A.G.Obj} {v : A.BarePlace}

@[expose] public section

namespace Near

variable {L M : A.Form X} {U : X.Cut}

theorem sub (h : v.Near L M) {hl : L.Good U} {hm : M.Good U} :
    v.Near (L.sub U hl) (M.sub U hm) := by
  obtain ⟨l,u,ha,hb⟩ := h
  refine ⟨l,u,?_,?_⟩
  · rw [v.shift_sub]; exact Form.sub_mono ha
  · rw [v.shift_sub]; exact Form.sub_mono hb

theorem quot (h : v.Near L M) {hl : L.Good U} {hm : M.Good U} :
    v.Near (L.quot U hl) (M.quot U hm) := by
  obtain ⟨l,u,ha,hb⟩ := h
  refine ⟨l,u,?_,?_⟩
  · rw [v.shift_quot]; exact Form.quot_mono ha
  · rw [v.shift_quot]; exact Form.quot_mono hb

end Near

namespace Lat

variable {B : A.Bundle} (L : v.Lat B)

@[simp] theorem good_iff (U : B.Cut) :
    L.form.Good U ↔ B.Good U :=
  L.near.close.good_iff.trans (B.form_good U)

@[simp] theorem bundle_good (U : B.Cut) :
    L.bundle.Good U ↔ B.Good U :=
  L.good_iff U

variable (U : B.Cut) (h : B.Good U)

def sub : v.Lat (B.sub U h) where
  form := L.form.sub U ((L.good_iff U).mpr h)
  near := by rw [Bundle.sub_form]; exact L.near.sub

def quot : v.Lat (B.quot U h) where
  form := L.form.quot U ((L.good_iff U).mpr h)
  near := by rw [Bundle.quot_form]; exact L.near.quot

@[simp] theorem form_sub :
    (L.sub U h).form = L.form.sub U ((L.good_iff U).mpr h) := rfl

@[simp] theorem form_quot :
    (L.quot U h).form = L.form.quot U ((L.good_iff U).mpr h) := rfl

theorem le_sub_iff (N : v.Lat (B.sub U h)) :
    N ≤ L.sub U h ↔ N.Integral L U.incl :=
  Form.le_sub_iff _

theorem quot_le_iff (N : v.Lat (B.quot U h)) :
    L.quot U h ≤ N ↔ L.Integral N U.proj :=
  Form.quot_le_iff _

theorem sub_mono : Monotone (fun L : v.Lat B => L.sub U h) :=
  fun _ _ k => Form.sub_mono k

theorem quot_mono : Monotone (fun L : v.Lat B => L.quot U h) :=
  fun _ _ k => Form.quot_mono k

theorem sub_inf (M : v.Lat B) :
    (L ⊓ M).sub U h = L.sub U h ⊓ M.sub U h :=
  ext (L.close M).sub_meet

theorem quot_sup (M : v.Lat B) :
    (L ⊔ M).quot U h = L.quot U h ⊔ M.quot U h :=
  ext (L.close M).quot_join

theorem sub_shift (t : ℝ) :
    (shift L t).sub U h = shift (L.sub U h) t :=
  ext (v.shift_sub t L.form U ((L.good_iff U).mpr h)).symm

theorem quot_shift (t : ℝ) :
    (shift L t).quot U h = shift (L.quot U h) t :=
  ext (v.shift_quot t L.form U ((L.good_iff U).mpr h)).symm

@[simp] theorem sub_zero : (0 : v.Lat B).sub U h = 0 :=
  ext (B.sub_form U h).symm

@[simp] theorem quot_zero : (0 : v.Lat B).quot U h = 0 :=
  ext (B.quot_form U h).symm

@[simp] theorem sub_anchor (t : ℝ) : (anchor t : v.Lat B).sub U h = anchor t := by
  unfold anchor
  rw [sub_shift, sub_zero]

@[simp] theorem quot_anchor (t : ℝ) : (anchor t : v.Lat B).quot U h = anchor t := by
  unfold anchor
  rw [quot_shift, quot_zero]

theorem len_sub_add_len_quot : len (L.sub U h) + len (L.quot U h) = len L := by
  rw [len_def, len_def, len_def, form_sub, form_quot, Form.mass_sub, Form.mass_quot,
      Bundle.mass_sub, Bundle.mass_quot]
  ring

theorem gap_sub_add_gap_quot_le (M : v.Lat B) :
    gap (L.sub U h) (M.sub U h) + gap (L.quot U h) (M.quot U h) ≤ gap L M := by
  have q : (L ⊓ M).quot U h ≤ L.quot U h ⊓ M.quot U h :=
    le_inf (quot_mono U h inf_le_left) (quot_mono U h inf_le_right)
  rw [gap_eq, gap_eq, gap_eq, ← sub_inf]
  linarith only [len_mono q, L.len_sub_add_len_quot U h, (L ⊓ M).len_sub_add_len_quot U h]

theorem d1_sub_add_d1_quot_le (M : v.Lat B) :
    d1 (L.sub U h) (M.sub U h) + d1 (L.quot U h) (M.quot U h) ≤ d1 L M := by
  unfold d1
  linarith only [L.gap_sub_add_gap_quot_le U h M, M.gap_sub_add_gap_quot_le U h L]

theorem price_eq :
    L.form.price U = B.price U + v.n * len (L.sub U h) := by
  have g := (L.sub U h).mass_eq
  rwa [form_sub, Form.mass_sub, Bundle.mass_sub] at g

end Lat

variable (v) (t : ℝ) (B : A.Bundle)

theorem sub_embed (U : B.Cut) (h : B.Good U) (Z : (v.R t B).Cut) :
    (v.embed t B Z).sub U h =
      v.embed t (B.sub U h) (((v.red t).map (B.incl U h).obj).comap Z) := by
  let L := (v.embed t B Z).sub U h
  have hi : L.Integral (v.embed t B Z) U.incl :=
    (Lat.le_sub_iff ..).mp le_rfl
  apply le_antisymm
  · apply (v.le_embed_iff ..).mpr
    constructor
    · exact (Lat.sub_mono U h (v.embed_nonpos t B Z)).trans (Lat.sub_zero U h).le
    · have k := v.map_cut_le t (B.incl U h) hi
      rw [cut_embed, Hom.gc] at k
      exact k
  · rw [Lat.le_sub_iff, ← B.incl_fiber U h, integral_embed_iff, Hom.gc]

theorem quot_embed (U : B.Cut) (h : B.Good U) (Z : (v.R t B).Cut) :
    (v.embed t B Z).quot U h =
      v.embed t (B.quot U h) (((v.red t).map (B.proj U h).obj).map Z) := by
  let L := (v.embed t B Z).quot U h
  have hi : (v.embed t B Z).Integral L U.proj :=
    (Lat.quot_le_iff ..).mp le_rfl
  apply le_antisymm
  · rw [Lat.quot_le_iff, ← B.proj_fiber U h, integral_embed_iff]
  · apply (v.embed_le_iff ..).mpr
    constructor
    · exact (Lat.quot_anchor U h _).ge.trans
        (Lat.quot_mono U h (v.anchor_le_embed t B Z))
    · have k := v.map_cut_le t (B.proj U h) hi
      rwa [cut_embed] at k

theorem dlen_comap_red_incl (U : B.Cut) (h : B.Good U) (Z : (v.R t B).Cut) :
    A.dlen (((v.red t).map (B.incl U h).obj).comap Z) =
      A.dlen (v.sp t B U ⊓ Z) := by
  have hi := v.red_injective t (B.short U h).lexact (B.quot U h).free
  rw [dlen_comap, Hom.ker_eq_bot.mpr hi, dlen_bot, add_zero]
  rfl

theorem len_sub_embed (U : B.Cut) (h : B.Good U) (Z : (v.R t B).Cut) :
    len ((v.embed t B Z).sub U h) =
      A.dlen (v.sp t B U ⊓ Z) / v.n - max t 0 * len U := by
  rw [sub_embed, len_embed, dlen_comap_red_incl, Bundle.rank_sub]

theorem price_embed (Z : (v.R t B).Cut) {U : B.Cut} (h : B.Good U) :
    (v.embed t B Z).form.price U =
      B.price U + v.n * (A.dlen (v.sp t B U ⊓ Z) / v.n - max t 0 * len U) := by
  rw [Lat.price_eq _ U h, len_sub_embed]

theorem deg_embed (Z : (v.R t B).Cut) (U : B.Cut) :
    (v.embed t B Z).form.deg U =
      B.deg U + ↑(v.n * (A.dlen (v.sp t B U ⊓ Z) / v.n - max t 0 * len U)) := by
  by_cases h : B.Good U
  · rw [Form.deg_eq _ ((Lat.good_iff ..).mpr h), h.deg_eq, price_embed _ _ _ _ h,
        WithBot.coe_add]
  · rw [Form.deg_of_not_good _ (mt (Lat.good_iff ..).mp h),
        Bundle.deg_of_not_good _ h, WithBot.bot_add]

theorem price_shift_embed (s : ℝ) (Z : (v.R t B).Cut) {U : B.Cut} (h : B.Good U) :
    (shift (v.embed t B Z) s).form.price U =
      B.price U + v.n * (A.dlen (v.sp t B U ⊓ Z) / v.n + (s - max t 0) * len U) := by
  rw [Lat.form_shift, v.price_shift _ _ ((Lat.good_iff ..).mpr h), price_embed _ _ _ _ h]
  ring

end
end OAI.NumberTheory.BSD.AC.BarePlace
