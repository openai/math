module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.WinSpec
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR BackLocalData

variable [BackAPI] {W : Coh} [W.Strict] {h s : ℝ}
  {A B : W.C.Ob} {X Y : W.G.Back.Cut} {U V : W.C.Back.Cut}

/-! ### Reduction -/

lemma tape_back (v : W.Place) (hh : 0 ≤ h) (hu : U ≤ (v.bred h A).full) :
    (v.tape h).back.full ⊛ U = U := by
  have k := v.killed_red hh A
  have e : v.tape h * v.red h A = v.red h A := k.red_eq
  rw [← perp_orth hu, ← perp_full_mul _ (orth_le ..), k.tape_mul (orth_le ..), e]

variable (W) in
public theorem redRules : RedRules W where
  tor_bred v hh A := by rw [front_bred]; exact v.tor_red hh _
  strict_bred v hh A := (v.tor_red hh A).strict_back
  bmass_bred v hh a := by rw [bred, bmass_full_back, v.d_red hh a]
  shortExact_bredArr v {_} _ {_ _} p a _ _ := by
    rw [bredArr, bredArr, shortExact_back]
    exact v.shortExact_redArr _ ((shortExact_front ..).mpr p) (by simpa using a)
  empty_bred v A := by rw [bred, red_zero, back_zero]
  bline_central v s D := by
    rw [← D.back_front, bline, apart_back]
    exact v.central_line _ _
  bred_mul_left v _ A B := by rw [bred, bred, mul_red, Ob.back_mul]
  bred_mul v _ A B := by rw [bred, bred, bred, ← Ob.back_mul, red_mul_red]
  apart_bred v _ ap := by
    rw [bred, bred, apart_back, Apart, ← redArr_swap, ap.swap, redArr_id, red_mul_red]
  bredArr_mul_left v _ f g := by rw [bredArr, bredArr, Arr.front_mul,
    mul_redArr, Arr.back_mul, Arr.back_front]
  bredArr_mul v _ f g := by rw [bredArr, bredArr, bredArr,
    Arr.front_mul, ← Arr.back_mul, redArr_mul_redArr]
  bredArr_swap v _ A B := by rw [← back_swap, bredArr_back, redArr_swap, back_swap, bred, bred]
  bredArr_local v hh rf := by
    rw [bredArr, (v.killed_red hh _).redArr_eq (v.killed_red hh _) rf.front_eq, Arr.back_front]
  rmul_full_bred {h A U} v hh hu B := by
    have ap := (v.central_tape h (v.red h A)).back
    rw [bred_eq, ← full_rmul_full, ← rmul_assoc hu le_rfl le_rfl, ap.symm.rmul_comm hu le_rfl,
      tape_back v hh hu]
  full_bred_rmul {h B V} v hh A hv := by
    have ap := (v.central_tape h A).back
    rw [bred_eq, ap.eq, ← full_rmul_full, rmul_assoc le_rfl le_rfl hv, tape_back v hh hv]

attribute [local instance] redRules

/-! ### Bar -/

lemma epi_barProj (v : W.Place) (hh : 0 ≤ h) (x : W.Regular A X) :
    (v.bredArr h (W.bproj A X)).Epi :=
  (v.shortExact_bredArr hh (W.shortExact_binc ..)
    (by simpa using x.bpre) (by simpa using x.bundle) (by simpa using x.bpost)).epi

namespace Extended
variable {v : W.Place} {f : W.C.Back.Arr}

lemma mass (e : v.Extended) (hh : 0 ≤ h) (x : W.BHost A X) :
    W.bmass (v.bar h A X) = v.weight * h * len X := by
  rw [bmass_orth (bar_le ..), e.orth_bar hh x, v.d_red hh x.bundle,
    e.charge_spec hh x.host, x.len_orth, mul_sub, sub_sub_cancel]

lemma bar_mono_arr (e : v.Extended) (hh : 0 ≤ h) (x : W.BHost A X) (b : W.Bundle B)
    (hf : f :ₒ A.back ⟶ B.back) (m : f.Mono) :
    (v.bredArr h f).map (v.bar h A X) = v.bar h B ((W.Harr f).map X) := by
  have y : W.BHost B ((W.Harr f).map X) := by wt
  refine (v.strict_bred hh _).eq_of_eq (bar_le ..) (e.map_bar hh x y hf le_rfl) ?_
  rwₒ [W.bmass.map_mono_arr, e.mass hh x, e.mass hh y, (W.mono_Harr m).len_map]

lemma bar_epi_arr (e : v.Extended) (hh : 0 ≤ h) (a : W.Bundle A) (y : W.BHost B Y)
    (hf : f :ₒ A.back ⟶ B.back) (p : f.Epi) (r : (v.bredArr h f).Epi) :
    (v.bredArr h f).comap (v.bar h B Y) = v.bar h A ((W.Harr f).comap Y) := by
  have x : W.BHost A ((W.Harr f).comap Y) := by wt
  symm
  refine (v.strict_bred hh A).eq_of_eq (by wt) ?_ ?_
  · rw [← map_le_iff_le_comap (by wt)]
    exact e.map_bar hh x y hf (by rw [map_comap]; exact inf_le_right)
  · have ep := Arr.gap_map (W.Harr f) le_rfl Y
    rwₒ [map_full, (W.epi_Harr p).im, gap, gap, inf_of_le_right, inf_of_le_right,
      (W.Harr_on hf).src, (W.Harr_on hf).tgt, len_full, len_full, rk_H, rk_H] at ep
    have er := W.bmass.gap_map (v.bredArr h f) le_rfl (v.bar h B Y)
    rwₒ [map_full, r.im, Charge.gap_of_ge, Charge.gap_of_ge,
      (v.bredArr_on _ hf).src, (v.bredArr_on _ hf).tgt, v.bmass_bred hh a, v.bmass_bred hh y.bundle,
      e.mass hh y, ← mul_sub, ep, mul_sub] at er
    rw [e.mass hh x]
    exact sub_right_inj.mp er

omit [W.Strict] in
lemma inf_bar_le (e : v.Extended) (hh : 0 ≤ h) (x : W.BHost A X) (y : W.BHost A Y) :
    v.bar h A (X ⊓ Y) ≤ v.bar h A X ⊓ v.bar h A Y :=
  le_inf (e.bar_mono hh x inf_le_left) (e.bar_mono hh y inf_le_right)

end Extended

variable (W) in
public theorem barRules : BarRules W where
  bmass_bar := Extended.mass
  bar_inf_le := Extended.inf_bar_le
  le_bar_sup e hh x y :=
    sup_le (e.bar_mono hh (by wt) le_sup_left) (e.bar_mono hh (by wt) le_sup_right)
  gap_bar_le {v _ A _ _} e hh x y := by
    have z := (v.strict_bred hh A).mono_le (by wt) (e.inf_bar_le hh x y)
    rwₒ [Charge.gap, gap, mul_sub, ← e.mass hh x, ← e.mass hh (A := A)]
    exact sub_le_sub_left z _
  map_bar_of_iso e hh x b hf i := e.bar_mono_arr hh x b hf i.1
  comap_bar_of_iso e hh a y hf i := e.bar_epi_arr hh a y hf i.2 (iso_bredArr _ _ i).2
  epi_bredArr_bproj := epi_barProj
  map_bar_binc {_} e {_} hh {_ _ _} x y := by
    rw [← x.Harr_binc]
    exact e.bar_mono_arr hh y x.bundle (by wt) (by wt)
  comap_bar_bproj {_} e {_} hh {_ _ _} x y := by
    rw [← x.Harr_bproj]
    exact e.bar_epi_arr hh x.bundle y (by wt) (by wt) (epi_barProj _ hh x)

attribute [local instance] barRules

variable (W) in
public theorem normalRules : NormalRules W where
  bmass_bred {v} {_ _} n hh a := by rw [v.bmass_bred hh a, n.one, one_mul]
  bmass_bar n hh x := by rw [n.toExtended.bmass_bar hh x, n.one, one_mul]
  gap_bar_le n hh x y := by simpa only [n.one, one_mul] using n.toExtended.gap_bar_le hh x y

/-! ### Slice -/

lemma tail_on' (v : W.Place) (s h A) :
    v.tail s h A :ₒ v.bred h A ⟶ v.bline s * v.bred (h-s) A := by
  have t := (v.up_on (h-s) h A).back
  rw [shift, Ob.back_mul, show h - s - h = -s by abel] at t
  exact t

lemma paste_shortExact (v : W.Place) (hs : 0 ≤ s) (le : s ≤ h) (a : W.Bundle A) :
    ShortExact (v.paste s h A) (v.tail s h A) := by
  rw [paste, tail, shortExact_back]
  have t := v.shortExact_up_down (sub_nonneg.mpr le) (sub_le_self _ hs) a
  rwa [sub_sub_cancel] at t

variable (W) in
public theorem sliceRules : SliceRules W where
  src_paste v hs le A := (v.down_on hs le A).back.src
  tgt_paste v hs le A := (v.down_on hs le A).back.tgt
  src_tail v _ _ _ := (v.tail_on' ..).src
  tgt_tail v _ _ _ := (v.tail_on' ..).tgt
  paste_on v hs le A := (v.down_on hs le A).back
  tail_on v _ _ _ := v.tail_on' ..
  shortExact_paste := paste_shortExact
  mono_paste v _ _ _ := (mono_back _).mpr (v.epi_down ..)
  epi_tail v hs le a := (v.paste_shortExact hs le a).epi
  paste_nat v hs le hf := by rw [bredArr, paste, ← back_comp, v.down_redArr hs le hf.front_eq,
    back_comp, paste, bredArr]
  tail_nat {s h _ _ _} v _ _ hf := by
    rw [tail, bredArr, ← back_comp, ← v.up_redArr _ _ hf.front_eq, back_comp, tail, bredArr,
      shiftArr, Arr.back_mul, show h - s - h = -s by abel, back_id, bline]
  paste_mul_right v _ _ A B := by rw [paste, down_mul, Arr.back_mul, back_id, paste]
  tail_mul_right v _ _ A B := by rw [tail, up_mul, Arr.back_mul, back_id, tail]
  paste_mul_left v _ _ A B := by rw [paste, mul_down, Arr.back_mul, back_id, paste]
  tail_mul_left v _ _ A B := by rw [tail, mul_up, Arr.back_mul, back_id, tail]
  paste_self v _ A := by rw [paste, down_self, back_id, bred]
  paste_comp v hs lt le A := by rw [paste, paste, ← back_comp, v.down_down hs lt le, paste]

attribute [local instance] sliceRules

/-! ### Parts -/

omit [W.Strict] in
lemma map_tail' (v : W.Place) (s h A U) :
    (v.tail s h A).map U = (v.bline s).full ⊛ v.tailPart s h A U :=
  (v.bline_rmul_neg_rmul s (map_le_full ..)).symm

lemma tailPart_le' (v : W.Place) (hs : 0 ≤ s) (le : s ≤ h) (A U) :
    v.tailPart s h A U ≤ (v.bred (h-s) A).full := by unfold tailPart; wt

attribute [local wt] tailPart_le'

variable (W) in
public theorem partRules : PartRules W where
  frontPart_le v hs le A U := by unfold frontPart; wt
  tailPart_le := tailPart_le'
  tailPre_le v hs le A V := by unfold tailPre; wt
  frontPart_mono v s h A := fun _ _ e => comap_mono _ e
  tailPart_mono v s h A := fun _ _ e => rmul_mono le_rfl (map_mono _ e)
  tailPre_mono v s h A := fun _ _ e => comap_mono _ (rmul_mono le_rfl e)
  map_frontPart v s h A U := map_comap ..
  map_tail v _ _ _ _ := v.map_tail' ..
  tailPart_le_iff {s _ _ _ _} v hs le hu hv := by
    rwₒ [tailPre, ← map_le_iff_le_comap]
    constructor
    · intro e
      rw [map_tail']
      exact rmul_mono le_rfl e
    · intro e
      exact le_trans (rmul_mono le_rfl e) (v.bline_neg_rmul_rmul s hv).le
  tailPre_tailPart v hs le a hu := by
    rwₒ [tailPre, ← map_tail', comap_map, inf_of_le_left, (v.shortExact_paste hs le a).eq]
  tailPart_tailPre v hs le a hv := by
    rwₒ [tailPart, tailPre, (v.epi_tail hs le a).map_comap, v.bline_neg_rmul_rmul _ hv]
  bmass_split {s h A U} v hs le a hu := by
    have hu' := v.tailPart_le' hs le A U
    rwₒ [frontPart, W.bmass.comap_mono_arr, (v.shortExact_paste hs le a).eq,
      ← v.bmass_bline_rmul s (v.tor_red (sub_nonneg.mpr le) A) hu', ← map_tail',
      inf_comm, add_comm, W.bmass.map]
  frontPart_comap v hs le hf V := by
    rwₒ [frontPart, frontPart, ← comap_comp, v.paste_nat hs le hf, comap_comp]
  tailPart_map {s _ _ _ _} v hs le hf U := by
    rwₒ [tailPart, ← map_comp, v.tail_nat hs le hf, map_comp, map_tail',
      (v.flat_bline s).map_full_rmul, v.bline_neg_rmul_rmul s (map_le_full ..)]
  tailPre_comap v {_ _} hs le {_ _ _} hf {_} hv := by
    rwₒ [tailPre, ← comap_full_rmul, ← comap_comp, ← v.tail_nat hs le hf, comap_comp, tailPre]
  map_frontPart_le v {_ _} hs le {_ _ _} hf {_} hu {_} l := by
    rwₒ [frontPart, frontPart, map_le_iff_le_comap, ← comap_comp, ← v.paste_nat hs le hf,
      comap_comp]
    exact comap_mono _ ((map_le_iff_le_comap (by wt)).mp l)

attribute [local instance] partRules

/-! ### Restriction -/

variable {v : W.Place}

lemma Extended.front_bar (e : v.Extended) (hs : 0 ≤ s) (le : s ≤ h) (x : W.BHost A X) :
    v.frontPart s h A (v.bar h A X) = v.bar s A X := by
  rw [frontPart, paste, bar, ← (v.down_on hs le A).perp_map, e.down_spec hs le x.host, bar]

lemma Extended.tail_bar (e : v.Extended) (hs : 0 ≤ s) (le : s ≤ h) (x : W.BHost A X) :
    v.tailPart s h A (v.bar h A X) = v.bar (h-s) A X := by
  have hk := sub_nonneg.mpr le
  rw [tailPart, tail, bar, ← (v.up_on ..).perp_comap, (e.dom x.host).up_spec hk (sub_le_self _ hs),
    show h - s - h = -s by abel, shiftCut, shift, perp_full_mul _ (e.spec_le hk x.host)]
  exact v.bline_neg_rmul_rmul s (bar_le ..)

variable (v)

lemma cylinder (hh : 0 ≤ h) (hu : U ≤ (v.bred h A).full) (hv : V ≤ (v.bred h B).full) :
    U ⊛ B.back.full ⊓ A.back.full ⊛ V = U ⊛ V := by
  rw [v.rmul_full_bred hh hu, v.full_bred_rmul hh A hv, exchange_rmul hu hv]

lemma front_rmul (hs : 0 ≤ s) (le : s ≤ h)
    (hu : U ≤ (v.bred h A).full) (hv : V ≤ (v.bred h B).full) :
    v.frontPart s h (A*B) (U ⊛ V) = v.frontPart s h A U ⊛ v.frontPart s h B V := by
  rw [← v.cylinder (hs.trans le) hu hv, ← v.cylinder hs (v.frontPart_le hs le A U)
      (v.frontPart_le hs le B V), frontPart, comap_inf]
  apply congrArg₂ (· ⊓ ·)
  · rwₒ [v.paste_mul_right hs le, comap_rmul_full, frontPart]
  · rwₒ [v.paste_mul_left hs le, comap_full_rmul, frontPart]

lemma tail_rmul_le (hs : 0 ≤ s) (le : s ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (hu : U ≤ (v.bred h A).full) (hv : V ≤ (v.bred h B).full) :
    v.tailPart s h (A*B) (U ⊛ V) ≤ v.tailPart s h A U ⊛ v.tailPart s h B V := by
  rw [← v.cylinder (hs.trans le) hu hv, ← v.cylinder (sub_nonneg.mpr le) (v.tailPart_le hs le A U)
      (v.tailPart_le hs le B V)]
  apply le_inf
  · refine (v.tailPart_mono _ _ _ inf_le_left).trans_eq ?_
    rwₒ [tailPart, v.tail_mul_right hs le, b.flat.back.map_rmul_full,
      ← rmul_assoc le_rfl (map_le_full ..) le_rfl, tailPart]
  · refine (v.tailPart_mono _ _ _ inf_le_right).trans_eq ?_
    rwₒ [tailPart, v.tail_mul_left hs le, a.flat.back.map_full_rmul,
      ← rmul_assoc le_rfl le_rfl (map_le_full ..),
      (v.bline_central _ _).rmul_comm le_rfl le_rfl,
      rmul_assoc le_rfl le_rfl (map_le_full ..), tailPart]

lemma tail_rmul_eq (hs : 0 ≤ s) (le : s ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (hu : U ≤ (v.bred h A).full) (hv : V ≤ (v.bred h B).full)
    (mass :
      W.bmass (v.frontPart s h A U ⊛ v.frontPart s h B V) +
        W.bmass (v.tailPart s h A U ⊛ v.tailPart s h B V) =
      W.bmass (U ⊛ V)) :
    v.tailPart s h (A*B) (U ⊛ V) = v.tailPart s h A U ⊛ v.tailPart s h B V := by
  have hh := hs.trans le
  have hk := sub_nonneg.mpr le
  refine (v.strict_bred hk (A*B)).eq_of_eq (by wt) (v.tail_rmul_le hs le a b hu hv) ?_
  rwₒ [← v.front_rmul hs le hu hv, ← v.bmass_split hs le (a.mul b) (U := U ⊛ V)] at mass
  exact (add_left_cancel mass).symm

variable (W) in
public theorem restrictRules [ProductRules W] : RestrictRules W where
  frontPart_bar := Extended.front_bar
  tailPart_bar := Extended.tail_bar
  frontPart_rmul := front_rmul
  tailPart_rmul_le := tail_rmul_le
  tailPart_bar_rmul {v _ _ _ _ _ _} e hs le x b hv := by
    have hh := hs.trans le
    have hk := sub_nonneg.mpr le
    rw [← e.tail_bar hs le x]
    apply v.tail_rmul_eq hs le x.bundle b (v.bar_le ..) hv
    rwₒ [e.front_bar hs le x, e.tail_bar hs le x, e.bmass_bar_rmul hs x b,
      e.bmass_bar_rmul hk x b, ← mul_add, v.bmass_split hs le b hv, e.bmass_bar_rmul hh x b hv]
  tailPart_rmul_bar {v _ _ _ _ _ _} e hs le a hu y := by
    have hh := hs.trans le
    have hk := sub_nonneg.mpr le
    rw [← e.tail_bar hs le y]
    apply v.tail_rmul_eq hs le a y.bundle hu (v.bar_le ..)
    rwₒ [e.front_bar hs le y, e.tail_bar hs le y, e.bmass_rmul_bar hs a,
      e.bmass_rmul_bar hk a, ← add_mul, v.bmass_split hs le a hu, e.bmass_rmul_bar hh a hu y]

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
