module
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.HMat.Scale
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Wt
public import OAI.NumberTheory.BSD.RADCOM.Mix.RatPacket
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Rect

/-!
# Packet cylinder laws

Transfer through tensor products by commutation with meets.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

open Sheet LitMult

variable {a : ℕ} {b c : Frame a} {Q R d : HMat ℕ}

/-- Split widths: reducing only the first frame. -/
lemma Frame.Apart.fits_left (hd : b.Apart c) (hq : b.OK Q) (hr : c.OK R)
    (hw : d.Width b.mark) :
    (b ⊔ c).Fits (Q+R) d ↔ b.Fits Q d := by
  refine ⟨fun h => ⟨hq, ⟨hq.valid, hq.width.sub (hw.mono b.mark_sub), ?_⟩, hw.on⟩,
    fun h => h.add_right hr hd⟩
  have hp : (Q+R-d).PosDefOn b.mark :=
    h.sub.pd.mono Finset.subset_union_left
  rw [← HMat.posDefOn_onSet _ _ subset_rfl, HMat.onSet_sub, HMat.onSet_add,
    hr.on.onSet_eq_zero (hd.symm.disj.mono_right b.mark_sub), add_zero,
    ← HMat.onSet_sub, HMat.posDefOn_onSet _ _ subset_rfl] at hp
  exact hp


variable {T : Tower} {W : Coh} (M : Mix T W a)

section
variable [W.Strict] [M.Laws]

lemma apart_gen (hd : b.Apart c) (hq : b.OK Q) (hr : c.OK R) :
    (W.η.ob (M.obj b Q)).Apart (W.η.ob (M.obj c R)) :=
  W.η.apart_ob (by wt) (by wt) (M.apart hd hq hr)

variable [BackAPI]

lemma apart_H (hd : b.Apart c) (hq : b.OK Q) (hr : c.OK R) :
    (M.H b Q).Apart (M.H c R) :=
  (M.apart_gen hd hq hr).back

end

/-- Reindex a bounded meet on a subtype. -/
lemma meets_subtype_congr {α ι : Type*} [InfSet α]
    {p q : ι → Prop} {x y : α} {u : Subtype p → α} {v : Subtype q → α}
    (e : x = y) (h : ∀ i, p i ↔ q i) (f : ∀ i (hp : p i) (hq : q i), u ⟨i,hp⟩ = v ⟨i,hq⟩) :
    meets x u = meets y v := by
  subst y
  obtain rfl : p = q := funext fun i => propext (h i)
  exact congrArg (meets x) (funext fun i => f i i.property i.property)

variable [W.Here] [M.Action] [Arithmetic] {v : QRow ℕ} (P : T.E.dyadic)

lemma wallMult_tensor (hd : b.Apart c) (hr : c.OK R)
    (hv : b.Row v) {s : ℚ} (hs : 0 ≤ s) (hf : b.Fits Q (s • v.sq)) :
    M.wallMult (b ⊔ c) (Q+R) v P s = M.wallMult b Q v P s * (W.η.ob (M.obj c R)).id := by
  simpa only [add_zero, mul_one, M.mult_one hr] using
    M.mult_tensor hd hf hr.fits_zero (hv.adm P hs) .one

variable [M.Laws]

lemma packet_tensor_left (hd : b.Apart c) (hq : b.OK Q) (hr : c.OK R)
    (hv : b.Row v) (r : ℝ) :
    M.packet (b ⊔ c) (Q+R) v P r = M.packet b Q v P r * (W.η.ob (M.obj c R)).full := by
  have hf (s : ℚ) := hd.fits_left hq hr (hv.width.rat_smul s)
  rw [packet, packet, Cut.meets_mul_cut (C := W.G) le_rfl _ le_rfl]
  · apply meets_subtype_congr
    · rw [M.obj_add hd hq hr, W.η.ob_mul (by wt) (by wt), Ob.full_mul]
    · simp only [hf, implies_true]
    · intro s _ h
      change (M.wallMult _ _ _ _ s).im = _
      rw [M.wallMult_tensor P hd hr hv h.1 h.2.2, Arr.im_mul, Ob.im_id]
  · intro s
    simpa [wallMult] using (M.wallMult b Q v P s).im_le_full

lemma packet_tensor_right (hd : b.Apart c) (hq : b.OK Q) (hr : c.OK R)
    (hv : c.Row v) (r : ℝ) :
    M.packet (b ⊔ c) (Q+R) v P r = (W.η.ob (M.obj b Q)).full * M.packet c R v P r := by
  rw [sup_comm, add_comm, M.packet_tensor_left P hd.symm hr hq hv]
  exact (M.apart_gen hd.symm hr hq).commute_cut (M.packet_le ..) le_rfl

variable [BackAPI]

lemma dualPacket_tensor_left (hd : b.Apart c) (hq : b.OK Q) (hr : c.OK R)
    (hv : b.Row v) (r : ℝ) :
    M.dualPacket (b ⊔ c) (Q+R) v P r = M.dualPacket b Q v P r * (M.H c R).full := by
  rw [dualPacket, M.packet_tensor_left P hd hq hr hv, M.obj_add hd hq hr,
    W.η.ob_mul (by wt) (by wt), Ob.perp_mul_full (M.packet_le ..), Cut.rmul_eq_mul]
  rfl

lemma dualPacket_tensor_right (hd : b.Apart c) (hq : b.OK Q) (hr : c.OK R)
    (hv : c.Row v) (r : ℝ) :
    M.dualPacket (b ⊔ c) (Q+R) v P r = (M.H b Q).full * M.dualPacket c R v P r := by
  rw [sup_comm, add_comm, M.dualPacket_tensor_left P hd.symm hr hq hv]
  exact (M.apart_H hd.symm hr hq).commute_cut (M.dualPacket_le ..) le_rfl

end OAI.NumberTheory.BSD.RADCOM.Mix
