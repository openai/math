module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail

/-!
# Call defects for arrows

For an arrow of bundles define its call defect as kernel call + target call − source call,
at a fixed strike. It is nonnegative, subadditive in composition and a composite's defect
is at least that of the last arrow.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet

variable (W : Coh)

def callDefect (f : W.C.Arr) (t : ℝ) : ℝ :=
  (W.slope (f.src.sub f.ker)).call t + (W.slope f.tgt).call t - (W.slope f.src).call t

variable [W.Metric] {A B C : W.C.Ob} {f g : W.C.Arr}

theorem call_mono_of_mono (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ A ⟶ B) (m : f.Mono) (t) :
    (W.slope A).call t ≤ (W.slope B).call t :=
  ((W.integral_eta a b hf).tailLE (W.η.mono_arrT m)).callLE t

theorem call_ker_add (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ A ⟶ B) (t) :
    (W.slope A).call t ≤ (W.slope (A.sub f.ker)).call t + (W.slope B).call t := by
  have r := a.reg_ker hf.src
  have hp := W.proj_on A (W.η.arr f).ker
  refine (r.call_subadd t).trans (add_le_add ?_ ?_)
  · rw [pre, b.sat_ker hf]
  · exact W.call_mono_of_mono r.bundle_post b (f := f.outOf (W.proj A (W.η.arr f).ker)) (by wt)
      (Arr.mono_outOf (by wt) (by wt) (by rw [r.ker_proj, b.sat_ker hf])) t

theorem callDefect_nonneg (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ A ⟶ B) (t) :
    0 ≤ W.callDefect f t := by
  rw [callDefect, hf.src, hf.tgt]
  exact sub_nonneg.mpr (W.call_ker_add a b hf t)

theorem callDefect_eq_of_exact
    (a : W.Bundle A) (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ C)
    (m : f.Mono) (e : Exact f g) (t) :
    W.callDefect g t = (W.slope A).call t + (W.slope C).call t - (W.slope B).call t := by
  have eq : W.slope A = W.slope (B.sub g.ker) :=
    W.slope_iso a (f := f.into (B.incl g.ker)) (by wt)
      (Arr.iso_into m (by wt) (by wt) (by rwₒ [e.eq, Ob.im_incl]))
  rw [callDefect, eq, hg.src, hg.tgt]

private theorem le_ker (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ A ⟶ B) (m : f.Mono) (hg : g.src = B)
    (h : f.im ≤ g.ker) (t) :
    (W.slope A).call t ≤ (W.slope (B.sub g.ker)).call t :=
  W.call_mono_of_mono a (b.sub _) (f := f.into (B.incl g.ker)) (by wt)
    (Arr.mono_into m (by wt) (by wt) (by rwₒ [Ob.im_incl]; exact h)) t

theorem callDefect_comp_le (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ C) (t) :
    W.callDefect (g ⊚ f) t ≤ W.callDefect g t + W.callDefect f t := by
  let K := (g ⊚ f).ker
  let A' := A.sub K
  let i := A.incl K
  have hi : i :ₒ A' ⟶ A := by unfold i A'; wt
  have hi' : i.Mono := by unfold i; wt
  have e : i.im = f.comap g.ker := by unfold i K; rwₒ [Ob.im_incl, Arr.ker_comp]
  let p := (f ⊚ i).into (B.incl g.ker)
  have hp : p :ₒ A' ⟶ (B.sub g.ker) := by unfold p; wt
  have ker : p.ker = i.comap f.ker := by
    have : (f ⊚ i).im ≤ (B.incl g.ker).im := by
      rwₒ [Ob.im_incl, Arr.im_comp, e, Arr.map_comap]; exact inf_le_right
    unfold p; rwₒ [Arr.ker_into (by wt) (by wt) this, Arr.ker_comp]
  have h := W.le_ker ((a.sub K).sub p.ker) a (f := i ⊚ (A'.incl p.ker))
    (by wt) (hi'.comp (by wt) (by wt)) hf.src
    (by rwₒ [Arr.im_comp, Ob.im_incl, ker, Arr.map_comap]; exact inf_le_right) t
  have h' := W.call_ker_add (a.sub K) (b.sub _) hp t
  rw [callDefect, callDefect, callDefect, Arr.src_comp, Arr.tgt_comp, hf.src, hf.tgt, hg.src]
  linarith only [h,h']

variable [W.Strict]

theorem le_callDefect_comp (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ C) (t) :
    W.callDefect g t ≤ W.callDefect (g ⊚ f) t := by
  let K := B.sub g.ker
  let i := B.incl g.ker
  have hi : i :ₒ K ⟶ B := by unfold i K; wt
  have mi : i.Mono := by unfold i; wt
  have ei : i.im = g.ker := Ob.im_incl (by wt)
  let p := f.copair i
  have hp : p :ₒ (A ⊞ K) ⟶ B := hf.copair hi
  let j := (A ⊞ K).incl p.ker
  have hj : j :ₒ ((A ⊞ K).sub p.ker) ⟶ (A ⊞ K) := by unfold j; wt
  have mj : j.Mono := by unfold j; wt
  have ej : j.im = p.ker := Ob.im_incl (by wt)
  have eq (x) :
      f (A.fst K (j x)) + i (A.snd K (j x)) = 0 := by
    have hx := j.apply_mem_im x
    rw [ej, Arr.mem_ker] at hx
    simpa only [p, Arr.copair_apply (show f.tgt = i.tgt by wt), hf.src, hi.src] using hx.2
  have m : (A.fst K ⊚ j).Mono := by
    rw [Arr.mono_iff]
    intro x hx he
    rw [Arr.comp_apply] at he
    have ex := eq x
    rw [he, map_zero, zero_add] at ex
    have he' := Arr.mono_iff.mp mi (by wt) ex
    apply Arr.mono_iff.mp mj hx
    rw [← Ob.id_apply (show j x ∈ (A ⊞ K).full by wt)]
    rwₒ [← Ob.zip_fst_snd (X := A) (Y := K), he, he', Ob.zip_zero_zero]
  have e : (A.fst K ⊚ j).im ≤ (g ⊚ f).ker := by
    intro y h
    obtain ⟨x,-,rfl⟩ := Arr.mem_im.mp h
    refine Arr.mem_ker.mpr ⟨by wt, ?_⟩
    rw [Arr.comp_apply, Arr.comp_apply, eq_neg_of_add_eq_zero_left (eq x), map_neg]
    rw [(Arr.mem_ker.mp (ei ▸ i.apply_mem_im _)).2, neg_zero]
  have k : W.Bundle K := b.sub _
  have h := W.le_ker ((a.plus k).sub p.ker) a (by wt) m (by wt) e t
  have h' := W.call_ker_add (a.plus k) b hp t
  rw [W.slope_plus a k, SLaw.call_add] at h'
  rw [callDefect, callDefect, Arr.src_comp, Arr.tgt_comp, hf.src, hg.src]
  linarith only [h,h']

theorem callDefect_plus {A' B'} (a : W.Bundle A) (b : W.Bundle B)
    (a' : W.Bundle A') (b' : W.Bundle B')
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ A' ⟶ B') (t) :
    W.callDefect (f ⊞ g) t = W.callDefect f t + W.callDefect g t := by
  have e : Exact (A.incl f.ker) f := ⟨by wt, Ob.im_incl (by wt)⟩
  have e' : Exact (A'.incl g.ker) g := ⟨by wt, Ob.im_incl (by wt)⟩
  rw [W.callDefect_eq_of_exact ((a.sub f.ker).plus (a'.sub g.ker)) (by wt) (hf.plus hg)
    (by wt) (e.plus e')]
  rw [W.slope_plus (a.sub _) (a'.sub _), W.slope_plus a a', W.slope_plus b b',
    SLaw.call_add, SLaw.call_add, SLaw.call_add, callDefect, callDefect,
    hf.src, hf.tgt, hg.src, hg.tgt]
  ring

end OAI.NumberTheory.BSD.RADCOM.Coh
