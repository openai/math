module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Literal
public import OAI.NumberTheory.BSD.RADCOM.Mix.PacketAPI
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
import OAI.NumberTheory.BSD.RADCOM.Cat.Cancel

/-!
# Wall tests in mixed systems

Lift the ordinary kernel tests of `Literal` to rules for packets.
Basic operations on packet data.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect.Step
open Mix Sheet LitMult

variable {a : ℕ} {b : Frame a} {Q : HMat ℕ}
variable {ι : Type}

section
variable {E : Curve} {s : Finset ℕ} {f : Step E}

theorem valid (hv : b.Row f.v) (hp : 0 < f.r) : f.Valid b.mark :=
  ⟨hv.integral, hv.cols, hv.ne, hp⟩

theorem Valid.row (hf : f.Valid b.mark) : b.Row f.v :=
  ⟨hf.integral, hf.cols, hf.ne⟩

theorem Valid.mono {t} (hf : f.Valid s) (h : s ⊆ t) : f.Valid t :=
  ⟨hf.integral, hf.cols.mono h, hf.ne, hf.pos⟩

theorem Valid.nonneg (hf : f.Valid s) : 0 ≤ f.dec :=
  smul_nonneg hf.pos.le f.v.sq_nonneg

theorem Valid.width (hf : f.Valid s) : f.dec.Width s :=
  ((HMat.Step.sq hf.integral.coeff).width hf.cols.sq).rat_smul _

private theorem width_sum {h : ι → Step E}
    (hv : ∀ i, (h i).Valid s) (t : Finset ι) :
    (∑ i ∈ t, (h i).dec).Width s :=
  HMat.Width.sum (fun i _ => (hv i).width)

theorem fits (hq : b.OK Q) {d} (hd : HMat.Width d b.mark)
    (pd : (Q - d).PosDefOn b.mark) :
    b.Fits Q d :=
  ⟨hq, ⟨hq.valid, hq.width.sub (hd.mono b.mark_sub), pd⟩, hd.on⟩

theorem Valid.fits (hf : f.Valid b.mark) (hq : b.OK Q)
    (pd : (Q - f.dec).PosDefOn b.mark) : b.Fits Q f.dec :=
  Step.fits hq hf.width pd

private theorem fits_second {d e} (hf : b.Fits Q d)
    (both : b.Fits Q (d + e)) : b.Fits (Q-d) e :=
  ⟨hf.sub, by rw [sub_sub]; exact both.sub,
   by simpa only [add_sub_cancel_left] using both.on.sub hf.on⟩

private theorem fits_first {g} (hf : f.Valid b.mark) (hg : Valid (E := E) g b.mark)
    (both : b.Fits Q (f.dec + g.dec)) : b.Fits Q f.dec :=
  both.mono hf.width (le_add_of_nonneg_right hg.nonneg)

private theorem fits_single [Fintype ι] {h : ι → Step E}
    (hv : ∀ i, (h i).Valid b.mark)
    (total : b.Fits Q (∑ i, (h i).dec)) (i : ι) : b.Fits Q (h i).dec :=
  total.mono (hv i).width
    (Finset.single_le_sum (fun j _ => (hv j).nonneg) (Finset.mem_univ i))

theorem Valid.adm [Arithmetic] (hf : f.Valid s) : Adm f.dec f.m :=
  adm_wall _ hf.integral (E.dyadic_le_tors f.g.property) hf.pos.le

end

variable {T : Tower} {W : Coh} (M : Mix T W a)
variable {f g : Step T.E}

def packet (f : Step T.E) (b : Frame a) (Q : HMat ℕ) :=
  M.dualPacket b Q f.v f.g f.r

def short (f : Step T.E) (b : Frame a) (Q : HMat ℕ) :=
  M.short b Q f.dec f.m

variable [BackAPI]

section
variable (f : Step T.E) (b : Frame a) (Q : HMat ℕ)

theorem packet_le : f.packet M b Q ≤ (M.H b Q).full :=
  M.dualPacket_le ..

theorem on_short : f.short M b Q :ₒ M.H b Q ⟶ M.H b (Q - f.dec) :=
  M.short_on ..

@[simp] theorem src_short : (f.short M b Q).src = M.H b Q :=
  (f.on_short M b Q).src

@[simp] theorem tgt_short : (f.short M b Q).tgt = M.H b (Q - f.dec) :=
  (f.on_short M b Q).tgt

end

variable [W.Zonal] [M.Action]

private theorem short_mul {d e m n}
    (hd : b.Fits Q d) (he : b.Fits (Q-d) e)
    (hm : Adm d m) (hn : Adm e n) :
    M.short b Q (d+e) (m*n) =
      M.short b (Q-d) e n ⊚ M.short b Q d m := by
  unfold Mix.short
  rw [M.mult_mul hd he hm hn, Arr.back_comp]

variable [Arithmetic]

theorem comm
    (fv : f.Valid b.mark) (gv : g.Valid b.mark)
    (hf : b.Fits Q f.dec) (hg : b.Fits (Q-f.dec) g.dec) :
    g.short M b (Q-f.dec) ⊚ f.short M b Q =
      f.short M b (Q-g.dec) ⊚ g.short M b Q := by
  have both : b.Fits Q (g.dec + f.dec) := add_comm f.dec _ ▸ hf.trans hg
  have hg' := fits_first gv fv both
  unfold short
  rw [← short_mul M hf hg fv.adm gv.adm,
    ← short_mul M hg' (fits_second hg' both) gv.adm fv.adm, add_comm f.dec, mul_comm f.m]

theorem short_tensor {c : Frame a} {R}
    (apart : b.Apart c) (hq : b.OK Q)
    (fv : f.Valid c.mark) (hf : c.Fits R f.dec) :
    f.short M (b ⊔ c) (Q+R) = (M.H b Q).id * f.short M c R := by
  have h := M.mult_tensor apart hq.fits_zero hf Adm.one fv.adm
  rw [zero_add, one_mul, M.mult_one hq] at h
  unfold short Mix.short
  rw [h, Arr.back_mul, Ob.back_id]
  rfl

variable [M.Transfer]

omit [M.Action] [Arithmetic] in
private theorem test [Fintype ι] [Nonempty ι] {d m} {e : ι → HMat ℕ} {n : ι → LitMult T.E}
    (hd : b.Fits Q d) (had : Adm d m) (he : ∀ i, b.Fits Q (e i)) (hae : ∀ i, Adm (e i) (n i))
    (hit : ImgLE (Q.onSet b.mark) d m e n)
    {X} (hx : ∀ i, X ≤ (M.short b Q (e i) (n i)).ker) :
    X ≤ (M.short b Q d m).ker := by
  have xt : X ≤ (M.H b Q).full := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    simpa only [Mix.src_short] using (hx i).trans (Arr.ker_le_full _)
  have iff (d m) : X ≤ (M.short b Q d m).ker ↔
      (M.mult b Q d m).im ≤ (W.η.ob (M.obj b Q)).orth X := by
    rw [Mix.short, ← (M.mult_on ..).perp_im]
    exact Ob.le_perp_iff (by simpa using (M.mult b Q d m).im_le_full) xt
  exact (iff ..).mpr ((M.im_le hd had he hae hit).trans
    (Finset.sup_le fun i _ => (iff ..).mp (hx i)))

variable [T.Laws] [M.Laws] [M.Energy] [PacketAPI]

omit [BackAPI] [Arithmetic] in
theorem packet_eq (fv : f.Valid b.mark) (hf : b.Fits Q f.dec) :
    f.packet M b Q = (f.short M b Q).ker :=
  M.packets.dualPacket_eq fv.row fv.pos.le hf

/-- Shortening along f carries g-packets to g-packets. -/
theorem map_packet
    (fv : f.Valid b.mark) (gv : g.Valid b.mark)
    (hf : b.Fits Q f.dec) (hg : b.Fits (Q-f.dec) g.dec) :
    (f.short M b Q).map (g.packet M b Q) ≤ g.packet M b (Q-f.dec) := by
  have hg' := fits_first gv fv (add_comm f.dec _ ▸ hf.trans hg)
  rw [packet_eq M gv hg, packet_eq M gv hg']
  refine Arr.map_le_iff_inf_le_comap.mpr (inf_le_left.trans ?_)
  rw [← Arr.ker_comp (by simp), comm M fv gv hf hg]
  exact Arr.ker_le_ker_comp ..

variable [Fintype ι] {h : ι → Step T.E}

/-- All packets fall in the kernel of shortening by the product of the list. -/
private theorem sup_le_ker
    (hv : ∀ i, (h i).Valid b.mark)
    (total : b.Fits Q (∑ i, (h i).dec)) :
    (Finset.univ.sup fun i => (h i).packet M b Q) ≤
      (M.short b Q (∑ i, (h i).dec) (∏ i, (h i).m)).ker := by
  classical
  apply Finset.sup_le
  intro i hi
  have fi := fits_single hv total i
  have e := Finset.add_sum_erase _ (fun j => (h j).dec) hi
  rw [← e] at total
  rw [packet_eq M (hv i) fi, ← e, ← Finset.mul_prod_erase _ (fun j => (h j).m) hi,
    short_mul M fi (fits_second fi total) (hv i).adm (Adm.prod fun j _ => (hv j).adm)]
  exact Arr.ker_le_ker_comp ..

variable [Nonempty ι] [Kernel]

/-- Ordinary kernel test for packet intersections. -/
theorem rectangle (fv : f.Valid b.mark) (hf : b.Fits Q f.dec)
    (hv : ∀ i, (h i).Valid b.mark)
    (hi : Independent h) (hit : f.Hit h)
    (total : b.Fits Q (∑ i, (h i).dec))
    {X} (hx : ∀ i, X ≤ (h i).packet M b Q) :
    X ≤ f.packet M b Q := by
  have fs := fits_single hv total
  rw [packet_eq M fv hf]
  refine test M hf fv.adm fs (fun i => (hv i).adm)
    (Kernel.rectangle hf.valid.color_mark fv hv hi hit hf.ok.width_mark total.mark.sub.pd) ?_
  intro i
  exact (hx i).trans_eq (packet_eq M (hv i) (fs i))

/-- Ordinary kernel test with a product, giving an inclusion involving
a *sum* of packets. -/
theorem product (fv : f.Valid b.mark) (hf : b.Fits Q f.dec)
    (gv : g.Valid b.mark) (hv : ∀ i, (h i).Valid b.mark)
    (hi : g.Transverse h) (hit : f.ManyHit g h)
    (pd : (Q - g.dec - ∑ i, (h i).dec).PosDefOn b.mark) :
    g.packet M b Q ⊓ (Finset.univ.sup fun i => (h i).packet M b Q) ≤
      f.packet M b Q := by
  rw [sub_sub] at pd
  have w := width_sum hv Finset.univ
  have tot := fits hf.ok (gv.width.add w) pd
  have hg := tot.mono gv.width (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => (hv i).nonneg))
  have total := tot.mono w (le_add_of_nonneg_left gv.nonneg)
  rw [packet_eq M fv hf, packet_eq M gv hg]
  refine test M hf fv.adm ?_ ?_
    (Kernel.product hf.valid.color_mark fv gv hv hi hit hf.ok.width_mark
      (by rw [sub_sub]; exact tot.mark.sub.pd)) ?_
  · intro i
    fin_cases i
    · exact hg
    · exact total
  · intro i
    fin_cases i
    · exact gv.adm
    · exact Adm.prod fun j _ => (hv j).adm
  · intro i
    fin_cases i
    · exact inf_le_left
    · exact inf_le_right.trans (sup_le_ker M hv total)

end OAI.NumberTheory.BSD.RADCOM.C14.Detect.Step
