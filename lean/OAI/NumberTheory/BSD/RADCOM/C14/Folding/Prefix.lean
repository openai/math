module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Length
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision

/-!
# Prefix cuts on a dual reduction

`v.pfx h A s` on `v.bred h A` is the prefix of duration `s ≤ h`.
This file includes prefix transport (including across the tail),
cylinder descriptions, and mass computations on direct summands.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place

open Sheet Ob Arr Cut

variable {W : Coh} [W.Strict] [BackLocal] (v : W.Place)
  {A B : W.C.Ob} {U V : W.C.Back.Cut} {h s t : ℝ}

def pfx (h : ℝ) (A : W.C.Ob) (s : ℝ) : W.C.Back.Cut :=
  (v.paste s h A).im

@[wt] theorem pfx_le (p : 0 ≤ s) (l : s ≤ h) (A) :
    v.pfx h A s ≤ (v.bred h A).full := by unfold pfx; wt

theorem pfx_self (p : 0 ≤ h) (A) : v.pfx h A h = (v.bred h A).full := by
  rw [pfx, v.paste_self p, im_id]

theorem pfx_zero (p : 0 ≤ h) (A) : v.pfx h A 0 = ⊥ := by
  rw [pfx, ← map_full (v.src_paste le_rfl p A), empty_bred, full_zero, map_bot]

theorem map_paste_pfx (p : 0 ≤ s) (st : s ≤ t) (l : t ≤ h) (A) :
    (v.paste t h A).map (v.pfx t A s) = v.pfx h A s := by
  rwₒ [pfx, ← im_comp, v.paste_comp p st l, pfx]

theorem pfx_mono (p : 0 ≤ s) (st : s ≤ t) (l : t ≤ h) (A) :
    v.pfx h A s ≤ v.pfx h A t := by
  rw [← v.map_paste_pfx p st l A]
  exact map_le_im ..

theorem map_pfx_le (p : 0 ≤ s) (l : s ≤ h) {f}
    (hf : f :ₒ v.bred h A ⟶ v.bred h B) :
    f.map (v.pfx h A s) ≤ v.pfx h B s :=
  v.map_im_paste_le p l hf

theorem bmass_pfx (p : 0 ≤ s) (l : s ≤ h) (a : W.Bundle A) :
    W.bmass (v.pfx h A s) = v.weight * s * W.r A := by
  rw [pfx, ← map_full (v.src_paste p l A),
    W.bmass.map_mono_arr (by wt) (by wt), v.bmass_bred p a]

theorem Normal.bmass_pfx {v : W.Place} (n : v.Normal)
    (p : 0 ≤ s) (l : s ≤ h) (a : W.Bundle A) :
    W.bmass (v.pfx h A s) = s * W.r A := by
  rw [v.bmass_pfx p l a, n.one, one_mul]

theorem bmass_inf_pfx (p : 0 ≤ s) (l : s ≤ h) (A U) :
    W.bmass (U ⊓ v.pfx h A s) = W.bmass (v.frontPart s h A U) := by
  rw [inf_comm, pfx, ← v.map_frontPart, W.bmass.map_mono_arr (by wt) (by wt)]

theorem bmass_inf_pfx_bound (p : 0 ≤ s) (l : s ≤ h) (a : W.Bundle A)
    (u : U ≤ (v.bred h A).full) :
    s * W.bmass U ≤ h * W.bmass (U ⊓ v.pfx h A s) := by
  rw [v.bmass_inf_pfx p l]; exact v.prefix_bound p l a u

/-- Prefix length is exactly linear on direct summands. -/
theorem bmass_inf_pfx_direct (p : 0 ≤ s) (l : s ≤ h) (a : W.Bundle A)
    {ι : Type*} [Fintype ι] {g : ι → W.C.Back.Cut} (d : Direct (v.bred h A) g)
    (i : ι) :
    h * W.bmass (g i ⊓ v.pfx h A s) = s * W.bmass (g i) := by
  by_contra ne
  have le (j) := v.bmass_inf_pfx_bound p l a (d.le j)
  have lt := Finset.sum_lt_sum (fun j _ => le j)
    ⟨i, Finset.mem_univ i, (le i).lt_of_ne (Ne.symm ne)⟩
  rw [← Finset.mul_sum, ← d.indep.charge_sup, d.sup_eq, v.bmass_bred (p.trans l) a,
    ← Finset.mul_sum, ← (d.indep_sub
      (fun _ => show _ ⊓ v.pfx h A s ≤ _ from inf_le_left)).charge_sup] at lt
  have m := (v.strict_bred (p.trans l) A).mono_le (v.pfx_le p l A)
    (Finset.sup_le (s := Finset.univ) fun j _ => show g j ⊓ _ ≤ _ from inf_le_right)
  rw [v.bmass_pfx p l a] at m
  linarith only [lt, mul_le_mul_of_nonneg_left m (p.trans l)]

theorem ker_tail (p : 0 ≤ s) (l : s ≤ h) (a : W.Bundle A) :
    (v.tail s h A).ker = v.pfx h A s :=
  (v.shortExact_paste p l a).eq.symm

variable [BackAPI]

theorem pfx_mul_right (p : 0 ≤ s) (l : s ≤ h) (A B) :
    v.pfx h (A*B) s = v.pfx h A s ⊛ (v.bred h B).full := by
  rw [← v.rmul_full_bred (p.trans l) (v.pfx_le p l A),
    pfx, v.paste_mul_right p l, (v.mono_paste p l A).im_rmul_full, pfx]

theorem pfx_mul_left (p : 0 ≤ s) (l : s ≤ h) (A B) :
    v.pfx h (A*B) s = (v.bred h A).full ⊛ v.pfx h B s := by
  rw [← v.full_bred_rmul (p.trans l) A (v.pfx_le p l B),
    pfx, v.paste_mul_left p l, (v.mono_paste p l B).im_full_rmul, pfx]

omit [BackLocal] in
theorem tail_comp (p : 0 ≤ s) (st : s ≤ t) (h : ℝ) (A) :
    (v.bline s).id * v.tail (t-s) (h-s) A ⊚ v.tail s h A =
      v.tail t h A := by
  apply Arr.front_injective
  rwₒ [Arr.front_comp, Arr.front_mul, Ob.front_id]
  unfold bline tail
  rw [Ob.front_back, Arr.front_back, Arr.front_back, Arr.front_back,
    show h-s-(t-s) = h-t by ring]
  simpa only [shiftArr, show h-s-h = -s by ring] using
    v.up_up (sub_le_sub_left st h) (sub_le_self h p) A

theorem tailPre_pfx (p : 0 ≤ s) (st : s ≤ t) (l : t ≤ h) (a : W.Bundle A) :
    v.tailPre s h A (v.pfx (h-s) A (t-s)) = v.pfx h A t := by
  have pos := sub_nonneg.mpr st
  have le := sub_le_sub_right l s
  rwₒ [tailPre, ← v.ker_tail pos le a, ← ker_full_rmul, ← ker_comp,
    v.tail_comp p st, v.ker_tail (p.trans st) l a]

theorem tailPart_pfx (p : 0 ≤ s) (st : s ≤ t) (l : t ≤ h) (a : W.Bundle A) :
    v.tailPart s h A (v.pfx h A t) = v.pfx (h-s) A (t-s) := by
  rw [← v.tailPre_pfx p st l a,
    v.tailPart_tailPre p (st.trans l) a
      (v.pfx_le (sub_nonneg.mpr st) (sub_le_sub_right l s) A)]

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
