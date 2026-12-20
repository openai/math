module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Basics: rank, degree, torsion and bundles

This API does not assume strictness unless indicated, for use in the
construction of strictification.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

/-! ## Rank -/

@[simp] theorem rk_eta (A) : (W.η.ob A).rk = W.r A := rfl

theorem r_nonneg (A) : 0 ≤ W.r A := (W.η.ob A).rk_nonneg

theorem tor_iff : W.Tor A ↔ (W.η.ob A).full = ⊥ := Ob.rk_eq_zero

theorem tor_iff_zero : W.Tor A ↔ W.η.ob A = 0 :=
  (W.tor_iff).trans ⟨StrictZero.eq_zero _, fun h => by simp [h]⟩

@[simp] theorem tor_zero : W.Tor 0 := W.tor_iff.mpr W.η.full_ob_zero

@[simp] theorem r_zero : W.r 0 = 0 := W.tor_zero

theorem r_mono (hf : f :ₒ A ⟶ B) (m : f.Mono) : W.r A ≤ W.r B := by
  simpa only [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt, rk_eta] using (W.η.mono_arrT m).rk_le

theorem r_epi (hf : f :ₒ A ⟶ B) (m : f.Epi) : W.r B ≤ W.r A := by
  simpa only [W.η.src_arr, W.η.tgt_arr, hf.src, hf.tgt, rk_eta] using (W.η.epi_arrT m).rk_le

theorem r_iso (hf : f :ₒ A ⟶ B) (m : f.Iso) : W.r A = W.r B :=
  (W.r_mono hf m.mono).antisymm (W.r_epi hf m.epi)

theorem r_shortExact (h : ShortExact f g) : W.r f.tgt = W.r f.src + W.r g.tgt := by
  simpa only [W.η.src_arr, W.η.tgt_arr, rk_eta] using (W.η.shortExact_arrT h).rk_eq

@[simp] theorem r_plus (A B) : W.r (A ⊞ B) = W.r A + W.r B :=
  W.r_shortExact (A.shortExact_inl_snd B)

theorem r_sub (h : U ≤ A.full) : W.r (A.sub U) = len (W.η.cut U) := by
  have m := W.η.mono_arrT (A.mono_incl U)
  rw [← Ob.im_incl h, W.η.cut_imT, Arr.len_im, m.len_eq, W.η.src_arr, Ob.src_incl,
    W.rk_eta, Ob.im_incl h]

theorem r_quot (h : U ≤ A.full) :
    W.r (A.quot U) = W.r A - len (W.η.cut U) := by
  rw [eq_sub_iff_add_eq, add_comm, ← W.r_sub h]
  simpa only [Ob.src_incl, Ob.tgt_incl, Ob.tgt_proj] using (W.r_shortExact (A.shortExact U)).symm

@[simp] theorem tor_plus : W.Tor (A ⊞ B) ↔ W.Tor A ∧ W.Tor B := by
  unfold Tor
  rw [r_plus, add_eq_zero_iff_of_nonneg (W.r_nonneg A) (W.r_nonneg B)]

theorem tor_shortExact (h : ShortExact f g) :
    W.Tor f.tgt ↔ W.Tor f.src ∧ W.Tor g.tgt := by
  unfold Tor
  rw [W.r_shortExact h, add_eq_zero_iff_of_nonneg (W.r_nonneg _) (W.r_nonneg _)]

theorem tor_sub (h : U ≤ A.full) : W.Tor (A.sub U) ↔ W.η.cut U = ⊥ := by
  rw [Tor, W.r_sub h, Cut.len_eq_zero]

namespace Tor
variable {W}

theorem r_eq (h : W.Tor A) : W.r A = 0 := h

theorem eta (h : W.Tor A) : W.η.ob A = 0 := W.tor_iff_zero.mp h

theorem of_mono (h : W.Tor B) (hf : f :ₒ A ⟶ B) (m : f.Mono) : W.Tor A :=
  le_antisymm ((W.r_mono hf m).trans_eq h.r_eq) (W.r_nonneg _)

theorem of_epi (h : W.Tor A) (hf : f :ₒ A ⟶ B) (e : f.Epi) : W.Tor B :=
  le_antisymm ((W.r_epi hf e).trans_eq h.r_eq) (W.r_nonneg _)

@[wt] theorem sub (h : W.Tor A) (U) : W.Tor (A.sub U) :=
  h.of_mono (A.incl_on U) (A.mono_incl U)

@[wt] theorem quot (h : W.Tor A) (U) : W.Tor (A.quot U) :=
  h.of_epi (A.proj_on U) (A.epi_proj U)

@[wt] theorem plus (h : W.Tor A) (k : W.Tor B) : W.Tor (A ⊞ B) :=
  W.tor_plus.mpr ⟨h,k⟩

theorem cut (h : W.Tor A) (hu : U ≤ A.full) : W.η.cut U = ⊥ :=
  (W.tor_sub hu).mp (h.sub U)

end Tor

/-! ## Degree and positivity -/

@[simp] theorem charge_full (A) : W.charge A.full = W.d A := rfl

@[simp] theorem charge_obj (A) : W.charge.obj A = W.d A := rfl

@[simp] theorem d_zero : W.d 0 = 0 := W.charge.obj_zero

@[simp] theorem d_plus (A B) : W.d (A ⊞ B) = W.d A + W.d B := W.charge.obj_plus ..

theorem d_iso (hf : f :ₒ A ⟶ B) (i : f.Iso) : W.d A = W.d B := by
  rw [← hf.src, ← hf.tgt]
  exact W.charge.obj_iso i

theorem d_im (hf : f.src = A) (m : f.Mono) : W.charge f.im = W.d A := by
  rw [← hf]; exact W.charge.arr_mono m

theorem d_shortExact (h : ShortExact f g) : W.d f.tgt = W.d f.src + W.d g.tgt :=
  W.charge.shortExact h

theorem d_sub (h : U ≤ A.full) : W.d (A.sub U) = W.charge U := W.charge.obj_sub h

theorem d_quot (h : U ≤ A.full) : W.d (A.quot U) = W.d A - W.charge U := W.charge.obj_quot h

namespace Tor
variable {W}

theorem d_nonneg (h : W.Tor A) : 0 ≤ W.d A := by
  by_cases e : A.full = ⊥
  · rw [d,e,W.charge.zero]
  · exact (W.tor_pos h e).le

theorem full_eq_bot (h : W.Tor A) (k : W.d A ≤ 0) : A.full = ⊥ :=
  by_contra fun h' => (W.tor_pos h h').not_ge k

theorem eq_zero [W.Strict] (h : W.Tor A) (k : W.d A ≤ 0) : A = 0 :=
  StrictZero.eq_zero _ (h.full_eq_bot k)

end Tor

theorem charge_pos (h : U ≤ A.full) (e : W.η.cut U = ⊥) (hU : U ≠ ⊥) : 0 < W.charge U := by
  rw [← W.d_sub h]
  apply W.tor_pos ((W.tor_sub h).mpr e)
  intro E
  apply hU
  have := Arr.map_full (A.src_incl U)
  rw [E, Arr.map_bot, Ob.im_incl h] at this
  exact this.symm

theorem charge_lt (l : U < V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V) :
    W.charge U < W.charge V := by
  have u := l.le.trans h
  have ne : (A.proj U).map V ≠ ⊥ := by
    rwₒ [Ne, Arr.map_eq_bot_iff, Ob.ker_proj u]
    exact l.not_ge
  have eq : W.η.cut ((A.proj U).map V) = ⊥ := by
    rwₒ [W.η.cut_mapT, ← e, ← W.η.cut_mapT, Ob.map_proj_self, W.η.cut_bot]
  have pos := W.charge_pos ((A.proj U).map_le_full V) eq ne
  rwa [W.charge.map_proj u h, Charge.gap, inf_eq_right.mpr l.le, sub_pos] at pos

theorem charge_le (l : U ≤ V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V) :
    W.charge U ≤ W.charge V := by
  rcases l.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (W.charge_lt lt h e).le

theorem eq_of_charge_le (l : U ≤ V) (h : V ≤ A.full) (e : W.η.cut U = W.η.cut V)
    (h' : W.charge V ≤ W.charge U) : U = V :=
  l.eq_or_lt.resolve_right fun lt => h'.not_gt (W.charge_lt lt h e)

theorem charge_strict (h : U ≤ A.full) (e : W.η.cut U = ⊥) : W.charge.Strict U := by
  intro L l R r hLR
  apply W.charge_lt hLR (le_trans r h)
  rw [le_bot_iff.mp ((W.η.cut_mono l).trans_eq e), le_bot_iff.mp ((W.η.cut_mono r).trans_eq e)]

theorem Tor.strict {W : Coh} {A} (h : W.Tor A) : W.charge.Strict A.full :=
  W.charge_strict le_rfl (h.cut le_rfl)

theorem eta_iso_of_mono (hf : f :ₒ A ⟶ B) (m : f.Mono) (h : W.r B ≤ W.r A) :
    (W.η.arr f).Iso :=
  (W.η.mono_arrT m).iso_of_le (by simpa [hf.src, hf.tgt])

theorem eta_iso_of_epi (hf : f :ₒ A ⟶ B) (m : f.Epi) (h : W.r A ≤ W.r B) :
    (W.η.arr f).Iso :=
  (W.η.epi_arrT m).iso_of_le (by simpa [hf.src, hf.tgt])

theorem d_mono (hf : f :ₒ A ⟶ B) (m : f.Mono) (e : (W.η.arr f).Epi) : W.d A ≤ W.d B := by
  rw [← W.d_im hf.src m, ← W.charge_full, ← hf.tgt]
  apply W.charge_le f.im_le_full le_rfl
  rw [W.η.cut_imT, W.η.cut_fullT, e.im, W.η.tgt_arr]

theorem iso_of_mono (hf : f :ₒ A ⟶ B) (m : f.Mono) (e : (W.η.arr f).Epi)
    (h : W.d B ≤ W.d A) : f.Iso := by
  rw [← W.d_im hf.src m, ← W.charge_full, ← hf.tgt] at h
  refine ⟨m, W.eq_of_charge_le f.im_le_full le_rfl ?_ h⟩
  rw [W.η.cut_imT, W.η.cut_fullT, e.im, W.η.tgt_arr]

theorem d_epi_eq (hf : f :ₒ A ⟶ B) (e : f.Epi) : W.d A = W.d B + W.charge f.ker := by
  rw [← hf.src, ← hf.tgt, ← W.charge_obj, ← W.charge.arr_add_ker f, W.charge.arr_epi e]
  rfl

theorem charge_nonneg (h : U ≤ A.full) (e : W.η.cut U = ⊥) : 0 ≤ W.charge U := by
  rw [← W.charge.zero]
  exact W.charge_le bot_le h ((W.η.cut_bot).trans e.symm)

theorem d_epi (hf : f :ₒ A ⟶ B) (e : f.Epi) (m : (W.η.arr f).Mono) : W.d B ≤ W.d A := by
  rw [W.d_epi_eq hf e, le_add_iff_nonneg_right]
  exact W.charge_nonneg f.ker_le_full ((W.η.cut_kerT f).trans m.ker)

theorem iso_of_epi (hf : f :ₒ A ⟶ B) (e : f.Epi) (m : (W.η.arr f).Mono)
    (h : W.d A ≤ W.d B) : f.Iso := by
  refine ⟨?_, e⟩
  rw [W.d_epi_eq hf e, add_le_iff_nonpos_right] at h
  exact by_contra fun ne =>
    h.not_gt (W.charge_pos f.ker_le_full ((W.η.cut_kerT f).trans m.ker) ne)

/-! ## Bundles -/

theorem bundle_of_full (h : A.full = ⊥) : W.Bundle A :=
  (W.bundle_iff _).mpr fun _ l _ => le_bot_iff.mp (l.trans_eq h)

@[simp,wt] theorem bundle_zero : W.Bundle 0 := W.bundle_of_full (by simp)

namespace Bundle
variable {W}

theorem cut_eq_bot (h : W.Bundle A) (u : U ≤ A.full) (e : W.η.cut U = ⊥) : U = ⊥ :=
  (W.bundle_iff _).mp h u e

theorem full_eq_bot (h : W.Bundle A) (t : W.Tor A) : A.full = ⊥ :=
  h.cut_eq_bot le_rfl (t.cut le_rfl)

theorem eq_zero [W.Strict] (h : W.Bundle A) (t : W.Tor A) : A = 0 :=
  StrictZero.eq_zero _ (h.full_eq_bot t)

theorem r_pos' (h : W.Bundle A) (ne : A.full ≠ ⊥) : 0 < W.r A :=
  (W.r_nonneg A).lt_of_ne' fun t => ne (h.full_eq_bot t)

theorem r_pos [W.Strict] (h : W.Bundle A) (ne : A ≠ 0) : 0 < W.r A :=
  (W.r_nonneg A).lt_of_ne' fun t => ne (h.eq_zero t)

theorem map_eq_bot (h : W.Bundle B) (ht : f.tgt = B)
    (u : U ≤ f.src.full) (e : W.η.cut U = ⊥) : f.map U = ⊥ := by
  apply h.cut_eq_bot (by wt)
  rw [W.η.cut_mapT u, e, Arr.map_bot]

theorem le_ker (h : W.Bundle B) (ht : f.tgt = B)
    (u : U ≤ f.src.full) (e : W.η.cut U ≤ (W.η.arr f).ker) : U ≤ f.ker := by
  rw [← Arr.map_eq_bot_iff u]
  apply h.cut_eq_bot (by wt)
  rwa [W.η.cut_mapT u, Arr.map_eq_bot_iff (W.η.cut_le_srcT u)]

theorem of_mono (h : W.Bundle B) (hf : f :ₒ A ⟶ B) (m : f.Mono) : W.Bundle A := by
  rw [← hf.src, W.bundle_iff]
  intro U u e
  apply (m.map_inj u bot_le).mp
  rw [h.map_eq_bot hf.tgt u e, Arr.map_bot]

@[wt] theorem sub (h : W.Bundle A) (U) : W.Bundle (A.sub U) :=
  h.of_mono (A.incl_on U) (A.mono_incl U)

theorem of_iso (h : W.Bundle A) (hf : f :ₒ A ⟶ B) (i : f.Iso) : W.Bundle B :=
  h.of_mono (by wt) i.inv.mono

theorem mono (h : W.Bundle A) (s : f.src = A) (m : (W.η.arr f).Mono) : f.Mono :=
  h.cut_eq_bot (by wt) ((W.η.cut_kerT f).trans m.ker)

theorem mono_iff (h : W.Bundle A) (s : f.src = A) : (W.η.arr f).Mono ↔ f.Mono :=
  ⟨h.mono s, W.η.mono_arrT⟩

theorem d_le (h : W.Bundle A) (hf : f :ₒ A ⟶ B) (i : (W.η.arr f).Iso) :
    W.d A ≤ W.d B :=
  W.d_mono hf (h.mono hf.src i.mono) i.epi

theorem iso (h : W.Bundle A) (hf : f :ₒ A ⟶ B) (i : (W.η.arr f).Iso)
    (d : W.d B ≤ W.d A) : f.Iso :=
  W.iso_of_mono hf (h.mono hf.src i.mono) i.epi d

theorem eq_zero_of_tor (h : W.Bundle B) (hf : f :ₒ A ⟶ B) (t : W.Tor A) :
    f = A.zero B := by
  rw [Arr.eq_zero_iff_im hf, ← Arr.map_full hf.src]
  exact h.map_eq_bot hf.tgt (by wt) (t.cut le_rfl)

theorem ext (h : W.Bundle B) (hf : f :ₒ A ⟶ B) (hg : g :ₒ A ⟶ B)
    (e : W.η.arr f = W.η.arr g) : f = g := by
  have p := hf.par hg
  have zero : f - g = A.zero B := by
    rwₒ [Arr.eq_zero_iff_im]
    apply h.cut_eq_bot (by wt)
    rw [W.η.cut_imT, W.η.arr_subT p, e]
    change (W.η.arr g + -(W.η.arr g)).im = ⊥
    rw [Arr.add_neg_arr, Ob.im_zero]
  refine Arr.ext p.src p.tgt fun x => ?_
  rw [← sub_eq_zero, ← Arr.sub_apply p, zero]
  rfl

end Bundle

theorem bundle_iso (hf : f :ₒ A ⟶ B) (i : f.Iso) : W.Bundle A ↔ W.Bundle B :=
  ⟨fun h => h.of_iso hf i, fun h => h.of_mono hf i.mono⟩

theorem bundle_exact (ex : Exact f g) (m : f.Mono) (l : W.Bundle f.src) (r : W.Bundle g.tgt) :
    W.Bundle f.tgt := by
  rw [W.bundle_iff]
  intro U u e
  have u' : U ≤ g.src.full := ex.mid ▸ u
  have le := (Arr.map_eq_bot_iff u').mp (r.map_eq_bot rfl u' e)
  rw [← ex.eq] at le
  have eq : f.comap U = ⊥ := by
    apply l.cut_eq_bot (by wt)
    rw [W.η.cut_comapT u, e, Arr.comap_bot, (W.η.mono_arrT m).ker]
  rw [← Arr.map_comap_of_le le, eq, Arr.map_bot]

theorem bundle_shortExact (ex : ShortExact f g) (l : W.Bundle f.src) (r : W.Bundle g.tgt) :
    W.Bundle f.tgt :=
  W.bundle_exact ex.toExact ex.mono l r

theorem bundle_of_sub_quot (h : W.Bundle (A.sub U)) (k : W.Bundle (A.quot U)) :
    W.Bundle A := by
  simpa only [Ob.tgt_incl] using W.bundle_shortExact (A.shortExact U)
    (by rwa [Ob.src_incl]) (by rwa [Ob.tgt_proj])

@[simp] theorem bundle_plus : W.Bundle (A ⊞ B) ↔ W.Bundle A ∧ W.Bundle B := by
  constructor
  · exact fun h => ⟨h.of_mono (by wt) (A.mono_inl B), h.of_mono (by wt) (A.mono_inr B)⟩
  · exact fun h => W.bundle_shortExact (A.shortExact_inl_snd B) h.1 h.2

@[wt] theorem Bundle.plus {W : Coh} {A B} (h : W.Bundle A) (k : W.Bundle B) :
    W.Bundle (A ⊞ B) :=
  W.bundle_plus.mpr ⟨h,k⟩

attribute [wt] Bundle.mul bundle_one Bundle.flat tor_zero

end OAI.NumberTheory.BSD.RADCOM.Coh
