module
public import OAI.NumberTheory.BSD.RADCOM.Mix.GenericMap
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
import OAI.NumberTheory.BSD.RADCOM.LitMult.Basic

/-! Tensor property of interpolated actions. -/

namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet Arr Ob LitMult

variable {a : ℕ} {b c : Frame a} {A A' B B' Q R d e : HMat ℕ}

lemma front_le (b : Frame a) : b.front ≤ b := ⟨le_rfl, bot_le⟩
lemma rear_le (b : Frame a) : b.rear ≤ b := ⟨bot_le, le_rfl⟩

lemma sup_rear (b c : Frame a) : b.rear ⊔ c.rear = (b ⊔ c).rear :=
  Frame.ext (by simp [Frame.rear]) rfl

lemma fitBox_add (hd : b.Apart c)
    (h : b.FitBox A B d) (k : c.FitBox A' B' e) :
    (b ⊔ c).FitBox (A+A') (B+B') (d+e) := by
  apply Frame.Fits.box
  · rw [add_add_add_comm]
    exact h.fits.add k.fits hd
  · exact (h.tgt.on.mono Finset.subset_union_left).add
      (k.tgt.on.mono Finset.subset_union_right)
  · rw [Frame.aux_sup]
    exact (h.on_aux.mono Finset.subset_union_left).add
      (k.on_aux.mono Finset.subset_union_right)

variable {T : Tower} {W : Coh} [T.CoreBridge] [W.Coords]
    (M : Mix T W a) [M.Interpolated] {m n : LitMult T.E}

variable [Coh.HorizontalAPI]

lemma tensor_box (hd : b.Apart c)
    (h : b.FitBox A B d) (k : c.FitBox A' B' e)
    (hm : Adm d m) (hn : Adm e n) :
    M.mult (b ⊔ c) (A+B + (A'+B')) (d+e) (m*n) =
      M.mult b (A+B) d m * M.mult c (A'+B') e n := by
  have sep := hd.symm.mono (front_le _) (rear_le _)
  have sw : Commute (W.act T.E (A'-e) A' n) (M.go b.rear B).id := by
    apply commute_of_apart
    · rw [W.src_act, ← M.go_front hd.right, src_id]
      exact M.go_apart sep (k.valid.ok_front.mpr k.src) h.rear
    · rw [W.tgt_act, ← M.go_front hd.right, tgt_id]
      exact M.go_apart sep (k.valid.ok_front.mpr k.tgt) h.rear
  have both := hd.mono (rear_le _) (rear_le _)
  rw [add_add_add_comm, M.mult_box (fitBox_add hd h k) (hm.mul hn),
    M.mult_box h hm, M.mult_box k hn, add_sub_add_comm,
    W.act_tensor h.src h.tgt k.src k.tgt hd.mark (by simpa) (by simpa),
    ← sup_rear, M.go_add both h.rear k.rear, id_mul]
  exact sw.mul_mul_mul_comm _ _

attribute [local wt] src_mult tgt_mult src_gm tgt_gm

public lemma Interpolated.tensor [T.Laws] [Pen.Laws] (hd : b.Apart c)
    (hq : b.Fits Q d) (hr : c.Fits R e)
    (hm : Adm d m) (hn : Adm e n) :
    M.mult (b ⊔ c) (Q+R) (d+e) (m*n) = M.mult b Q d m * M.mult c R e n := by
  obtain ⟨_,_,h,h1⟩ := hq.above_box
  obtain ⟨_,_,k,h2⟩ := hr.above_box
  have on : M.mult b Q d m * M.mult c R e n :ₒ
      M.go (b ⊔ c) (Q+R - (d+e)) ⟶ M.go (b ⊔ c) (Q+R) := by
    rw [add_sub_add_comm, M.go_add hd hq.sub hr.sub, M.go_add hd hq.ok hr.ok]
    wt
  apply M.gm_ext_mul hd hq.ok h.fits.ok hr.ok k.fits.ok h1 h2 (M.mult_on ..) on
  intro x hx y hy
  rwₒ [M.gm_mult (hq.add hr hd) (h.fits.add k.fits hd) (hm.mul hn)
      (Pen.split_mul_mem hx hy), tensor_box M hd h k hm hn,
    add_sub_add_comm, add_sub_add_comm,
    M.gm_add_mul hd hq.sub h.fits.sub hr.sub k.fits.sub (by simpa) (by simpa),
    M.gm_add_mul hd hq.ok h.fits.ok hr.ok k.fits.ok hx hy,
    ← comp_mul_comp, ← M.gm_mult hq h.fits hm hx, ← M.gm_mult hr k.fits hn hy,
    comp_mul_comp]

end OAI.NumberTheory.BSD.RADCOM.Mix
