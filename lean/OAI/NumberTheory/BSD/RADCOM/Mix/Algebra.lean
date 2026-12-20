module
public import OAI.NumberTheory.BSD.RADCOM.Mix.GenericMap
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
import OAI.NumberTheory.BSD.RADCOM.LitMult.Basic

/-! Algebra laws of interpolated actions. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

open Sheet Arr Ob LitMult Filter

variable {T : Tower} {W : Coh} {a : ℕ}

section
variable [T.CoreBridge] [W.Coords] (M : Mix T W a) [M.Interpolated]
    {b : Frame a} {Q d e : HMat ℕ} {m n : LitMult T.E}

namespace Interpolated

attribute [local wt] src_mult tgt_mult src_gm tgt_gm

variable [T.Laws] [Pen.Laws] [Coh.HorizontalAPI]

lemma congr (hq : b.Fits Q d) (hm : Adm d m) (e : m =ᶠ[divFilter] n) :
    M.mult b Q d m = M.mult b Q d n := by
  have hn := hm.congr e
  obtain ⟨A,B,h,hle⟩ := hq.above_box
  apply M.gm_ext hq.ok h.fits.ok hle (M.mult_on ..) (M.mult_on ..)
  intro x hx
  rw [M.gm_mult hq h.fits hm hx, M.gm_mult hq h.fits hn hx,
    M.mult_box h hm, M.mult_box h hn, W.act_congr h.src h.tgt (by simpa) e]

lemma add (hq : b.Fits Q d) (hm : Adm d m) (hn : Adm d n) :
    M.mult b Q d (m+n) = M.mult b Q d m + M.mult b Q d n := by
  have g := hm.add hn
  obtain ⟨A,B,h,hle⟩ := hq.above_box
  apply M.gm_ext hq.ok h.fits.ok hle (M.mult_on ..)
    (by wt)
  intro x hx
  have h1 : Adm (A-(A-d)) m := by simpa
  have h2 : Adm (A-(A-d)) n := by simpa
  rwₒ [comp_add, M.gm_mult hq h.fits g hx, M.gm_mult hq h.fits hm hx, M.gm_mult hq h.fits hn hx,
    ← add_comp, M.mult_box h g, M.mult_box h hm, M.mult_box h hn, W.act_add h.src h.tgt h1 h2,
    add_mul_arr]

lemma one (hq : b.OK Q) :
    M.mult b Q 0 1 = (M.go b Q).id := by
  obtain ⟨A,B,h,hle⟩ := hq.fits_zero.above_box
  apply M.gm_ext hq h.fits.ok hle (M.mult_on ..) (by rw [sub_zero]; wt)
  intro x hx
  have atop : M.mult b (A+B) 0 1 = (M.go b (A+B)).id := by
    rw [M.mult_box h .one, sub_zero, W.act_one _ h.tgt,
      M.go_box h.valid h.tgt h.rear, id_mul]
  rwₒ [M.gm_mult hq.fits_zero h.fits .one hx, atop, sub_zero, sub_zero,
    id_comp, comp_id]

lemma zero (hq : b.Fits Q d) :
    M.mult b Q d 0 = (M.go b (Q-d)).zero (M.go b Q) := by
  have hz : Adm d (0 : LitMult T.E) := .zero hq.allowed
  have h := add M hq hz hz
  rw [add_zero] at h
  refine Arr.ext (by wt) (by wt) fun x => ?_
  have k := Arr.congr_apply h.symm x
  rwₒ [add_apply] at k
  simpa using k

lemma mul (hq : b.Fits Q d) (hr : b.Fits (Q-d) e)
    (hm : Adm d m) (hn : Adm e n) :
    M.mult b Q (d+e) (m*n) = M.mult b Q d m ⊚ M.mult b (Q-d) e n := by
  obtain ⟨A,B,h,hle⟩ := (hq.trans hr).above_box
  have hd := hq.of_le h.fits.ok.width hle
  have he := hr.of_le hd.sub.width (by simpa)
  have g := hm.mul hn
  have hd' := hd.box h.tgt.on h.on_aux
  have he' : b.FitBox (A-d) B e :=
    ⟨h.valid, by rw [sub_sub]; exact h.src, hd'.src, h.rear⟩
  have atop :
      M.mult b (A+B) (d+e) (m*n) =
        M.mult b (A+B) d m ⊚ M.mult b (A+B-d) e n := by
    have h1 : Adm (A-(A-d)) m := by simpa
    have h2 : Adm (A-d-(A-d-e)) n := by simpa
    rwₒ [add_sub_right_comm, M.mult_box h g, M.mult_box hd' hm, M.mult_box he' hn,
      ← comp_mul_comp, id_comp, W.act_comp he'.src he'.tgt h.tgt h2 h1, sub_sub]
  apply M.gm_ext hq.ok h.fits.ok hle (M.mult_on ..) (by rw [← sub_sub]; wt)
  intro x hx
  rw [M.gm_mult (hq.trans hr) h.fits g hx, ← comp_assoc, M.gm_mult hq hd hm hx,
    comp_assoc, M.gm_mult hr he hn (by simpa), atop, comp_assoc, sub_sub, sub_sub]

end Interpolated

lemma Interpolated.marker (hq : b.Fits Q d) (he : b.slots = ∅) (hm : Adm d m) :
    M.mult b Q d m = W.act T.E (Q-d) Q m := by
  have er : b.rear = ⊥ := by rw [Frame.rear, he]; rfl
  have ef : b.front = b := Frame.ext rfl he.symm
  have h : b.FitBox Q 0 d := ⟨hq.valid,
    hq.valid.ok_front.mp (ef.symm ▸ hq.sub), hq.valid.ok_front.mp (ef.symm ▸ hq.ok),
    er.symm ▸ Frame.OK.bot⟩
  have g : M.go b.rear 0 = 1 := by
    rw [er, go, M.unit, W.η.ob_one]
  calc
    _ = M.mult b (Q+0) d m := by simp
    _ = _ := by rw [M.mult_box h hm, g, Ob.id_one, mul_one]

end

variable [T.Laws] [T.Levels] [T.Bridge] [W.Coords]
    [Coh.MarkerAPI] [Pen.Laws] [Tower.BaseMultAPI]
    (M : Mix T W a) [M.Interpolated]
    {b : Frame a} {Q d : HMat ℕ}

lemma Interpolated.baseMult {y} (hq : b.Fits Q d) (hy : y ∈ T.H d) :
    M.mult b Q d (T.baseMult d y) = M.gm b (Q-d) Q y := by
  have g := T.adm_baseMult hq.allowed hy
  obtain ⟨A,B,h,hle⟩ := hq.above_box
  have atop :
      M.mult b (A+B) d (T.baseMult d y) = M.gm b (A+B-d) (A+B) y := by
    have hy' : y ∈ T.H (A-(A-d)) := by simpa
    rw [add_sub_right_comm, M.mult_box h g, M.gm_box h.valid h.src h.tgt h.rear hy',
      W.eta_mark T h.src h.tgt hy', sub_sub_cancel]
  apply M.gm_ext hq.ok h.fits.ok hle (M.mult_on ..) (M.gm_on ..)
  intro x hx
  rw [M.gm_mult hq h.fits g hx, atop,
    M.gm_comp hq.sub h.fits.sub h.fits.ok (by simpa) (by simpa),
    M.gm_comp hq.sub hq.ok h.fits.ok (by simpa) hx, mul_comm]

end OAI.NumberTheory.BSD.RADCOM.Mix
