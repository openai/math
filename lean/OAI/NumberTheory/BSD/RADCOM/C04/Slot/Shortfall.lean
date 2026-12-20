module

public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defect
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Local cokernel charge

Call the charge of the cokernel after reduction the `shortfall`. It is
subadditive in duration.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr

variable {W : Coh} {A B C D : W.C.Ob} {f g i j : W.C.Arr}

/-- Cokernel charge decreases in an epi square. -/
theorem cokerCharge_le (hf : f :ₒ A ⟶ B) (hg : g :ₒ C ⟶ D)
    (hj : j :ₒ B ⟶ D) (sq : j ⊚ f = g ⊚ i) (epi : j.Epi) (hb : W.Tor B) :
    W.d D - W.charge g.im ≤ W.d B - W.charge f.im := by
  have incl : f.im ≤ j.comap g.im := by
    rwₒ [← Arr.map_le_iff_le_comap, ← im_comp, sq]
    exact im_comp_le_im ..
  have comp := hb.strict.mono_le (by wt) incl
  rwₒ [W.charge.comap, epi.im, inf_of_le_right] at comp
  have e := W.charge.arr_add_ker j
  rw [W.charge.arr_epi epi, hj.src, hj.tgt, W.charge_obj, W.charge_obj] at e
  linarith

namespace Place

variable (v : W.Place) {h : ℝ}

@[expose] def shortfall (h : ℝ) (f : W.C.Arr) : ℝ :=
  W.d (v.red h f.tgt) - W.charge (v.redArr h f).im

theorem shortfall_eq (t : f.tgt = B) :
    v.shortfall h f = W.d (v.red h B) - W.charge (v.redArr h f).im := by subst B; rfl

variable [W.Strict]

theorem shortfall_le (p : 0 ≤ h)
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ C ⟶ D)
    (hi : i :ₒ A ⟶ C) (hj : j :ₒ B ⟶ D) (sq : j ⊚ f = g ⊚ i)
    (epi : (v.redArr h j).Epi) :
    v.shortfall h g ≤ v.shortfall h f := by
  rw [v.shortfall_eq hf.tgt, v.shortfall_eq hg.tgt]
  apply cokerCharge_le (i := v.redArr h i) (v.redArr_on h hf) (v.redArr_on h hg)
    (v.redArr_on h hj) _ epi (v.tor_red p B)
  rwₒ [← v.redArr_comp, sq, v.redArr_comp]

theorem shortfall_eq_of_square
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ C ⟶ D)
    (hi : i :ₒ A ⟶ C) (hj : j :ₒ B ⟶ D) (sq : j ⊚ f = g ⊚ i)
    (e : (v.redArr h i).Epi) (iso : (v.redArr h j).Iso) :
    v.shortfall h g = v.shortfall h f := by
  have eq : (v.redArr h j).map (v.redArr h f).im = (v.redArr h g).im := by
    rwₒ [← im_comp, ← v.redArr_comp, sq, v.redArr_comp, e.im_comp]
  have eqd := W.charge.obj_iso iso
  rw [(v.redArr_on h hj).src, (v.redArr_on h hj).tgt, W.charge_obj, W.charge_obj] at eqd
  rwₒ [v.shortfall_eq hf.tgt, v.shortfall_eq hg.tgt, eqd, ← eq, W.charge.map_mono_arr iso.mono]

omit [W.Strict] in
theorem shortfall_diag {ι : Type*} [Fintype ι] (s t : W.C.Stack ι)
    {a : ι → W.C.Arr} (on : ∀ i, a i :ₒ s.part i ⟶ t.part i) (h : ℝ) :
    v.shortfall h (s.diag t a) = ∑ i, v.shortfall h (a i) := by
  let m := (v.tape h).tensorLeft
  have ae := m.arr_diagT s t on
  have ty (i) : m.arr (a i) :ₒ (s.map m).part i ⟶ (t.map m).part i :=
    m.arr_on (on i)
  rw [v.shortfall_eq (s.diag_on t a).tgt]
  change W.charge.obj (t.map m).total - W.charge.arr (m.arr _) = _
  rw [ae, Stack.charge_total, Stack.charge_diag _ _ _ ty, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [v.shortfall_eq (on i).tgt]
  rfl

theorem shortfall_add {k : ℝ} (p : 0 ≤ h) (q : 0 ≤ k)
    (hf : f :ₒ A ⟶ B) (b : W.Bundle B) :
    v.shortfall (h+k) f ≤ v.shortfall h f + v.shortfall k f := by
  have hk := add_nonneg p q
  have ht : h ≤ h+k := by linarith
  have kt : k ≤ h+k := by linarith
  have hi : (v.down (h+k) k B).map (v.redArr (h+k) f).im = (v.redArr k f).im := by
    rwₒ [← im_comp, v.down_redArr q kt hf, (v.epi_down ..).im_comp]
  have lo : (v.up h (h+k) B).map (v.shiftCut (h-(h+k)) (v.redArr h f).im) ≤
      (v.redArr (h+k) f).im ⊓ (v.down (h+k) k B).ker := by
    apply le_inf
    · rw [shiftCut_im, ← im_comp, v.up_redArr _ _ hf]
      exact im_comp_le_im ..
    · have eq := (v.exact_up_down p ht B).eq
      rw [add_sub_cancel_left] at eq
      rw [← eq]
      exact map_le_im ..
  have le := (v.tor_red hk B).strict.mono_le (by wt) lo
  rwₒ [W.charge.map_mono_arr (v.mono_up p ht b),
    (v.tor_red p B).charge_shiftCut] at le
  simp only [v.shortfall_eq hf.tgt, v.d_red hk b, v.d_red p b, v.d_red q b]
  rwₒ [← hi, W.charge.map_eq_gap, Charge.gap]
  linarith only [le]

theorem shortfall_le_of_small (hf : f :ₒ A ⟶ B) (b : W.Bundle B)
    {δ R : ℝ} (hδ : 0 < δ)
    (small : ∀ d : ℝ, 0 ≤ d → d ≤ δ → v.shortfall d f ≤ R*d)
    (p : 0 ≤ h) :
    v.shortfall h f ≤ R*h := by
  obtain ⟨n,le⟩ := Archimedean.arch h hδ
  induction n generalizing h with
  | zero =>
    exact small h p (le.trans (by simpa using hδ.le))
  | succ n ih =>
    rcases le_total h δ with a|a
    · exact small h p a
    have q := sub_nonneg.mpr a
    have l : h - δ ≤ n • δ := by rw [succ_nsmul] at le; linarith
    rw [← sub_add_cancel h δ, mul_add]
    exact (v.shortfall_add q hδ.le hf b).trans
      (_root_.add_le_add (ih q l) (small δ hδ.le le_rfl))

theorem shortfall_bound (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    v.shortfall h f ≤ v.weight * h * W.r B := by
  rw [v.shortfall_eq t, v.d_red p b]
  exact sub_le_self _ (W.charge.zero ▸ (v.tor_red p B).strict.mono_le (by wt) bot_le)

theorem shortfall_eq_defect (p : 0 ≤ h) (t : f.tgt = B)
    (b : W.Bundle B) (e : (W.η.arr f).Epi) :
    v.shortfall h f = v.defect h f := by
  rw [v.shortfall_eq t, v.defect_of_eta_epi p t b e]

end Place
end OAI.NumberTheory.BSD.RADCOM.Coh
