module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Basic

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) {f g : W.C.Arr} {A B D : W.C.Ob}
  {X X' Y Y' : W.G.Cut}

theorem loss_nonneg (hf : f :ₒ A ⟶ B) (hb : W.Bundle B) : 0 ≤ W.loss f := by
  rw [W.loss_eq hf]
  exact sub_nonneg.mpr (W.deg_ker_im hf hb)

theorem loss_eq_sub (hf : f :ₒ A ⟶ B) (hb : W.Bundle B) :
    W.loss f = W.deg B (W.η.arr f).im - W.charge f.im := by
  have e : W.charge f.im + W.charge f.ker = W.d A := hf.src ▸ W.charge.arr_add_ker f
  rw [W.loss_eq hf, deg, hb.sat_ker hf, ← e]; abel

theorem loss_eq_zero (hf : f :ₒ A ⟶ B) (hb : W.Bundle B) :
    W.loss f = 0 ↔ W.Saturated B f.im := by
  rw [W.loss_eq_sub hf hb, sub_eq_zero]
  constructor
  · intro e
    exact W.sat_eq_of_le (by wt) (W.η.cut_imT f) e.le ▸ (hb.reg_im hf.tgt).saturated
  · intro h
    exact h.deg_eq (W.η.cut_imT f)

theorem loss_of_epi (hf : f :ₒ A ⟶ B) (hb : W.Bundle B) (he : f.Epi) :
    W.loss f = 0 :=
  (W.loss_eq_zero hf hb).mpr (by rw [he.im, hf.tgt]; wt)

theorem loss_of_mono (hf : f :ₒ A ⟶ B) (hb : W.Bundle B) (hm : f.Mono) :
    W.loss f = W.deg B (W.η.arr f).im - W.d A := by
  rw [W.loss_eq_sub hf hb, W.d_im hf.src hm]

theorem loss_of_eta_epi (hf : f :ₒ A ⟶ B) (he : (W.η.arr f).Epi) :
    W.loss f = W.deg A (W.η.arr f).ker + W.d B - W.d A := by
  rw [W.loss_eq hf, he.im, (W.η.arr_on hf).tgt, deg_full]

theorem loss_eq_zero_iff_epi (hf : f :ₒ A ⟶ B) (hb : W.Bundle B)
    (he : (W.η.arr f).Epi) :
    W.loss f = 0 ↔ f.Epi := by
  refine ⟨fun e => ?_, W.loss_of_epi hf hb⟩
  unfold Arr.Epi
  rw [hf.tgt]
  refine ((W.loss_eq_zero hf hb).mp e).eq_of_eta (W.saturated_full B) ?_
  rw [W.η.cut_imT, he.im, (W.η.arr_on hf).tgt, W.η.cut_fullT]

theorem cutLoss_nonneg (hf : f :ₒ A ⟶ B) (hx : W.Reg A X) (hy : W.Reg B Y) :
    0 ≤ W.cutLoss f X Y := by
  rw [W.cutLoss_eq hf, sup_comm, sub_sub]
  exact sub_nonneg.mpr (W.map_supermod hf hx hy)

theorem cutLoss_eq_sub (hf : f :ₒ A ⟶ B) (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.cutLoss f X Y =
      W.deg B ((W.η.arr f).map X ⊔ Y) - W.charge (f.map (W.sat A X) ⊔ W.sat B Y) := by
  rw [W.cutLoss_eq hf, sub_sub, W.map_balance hf hx hy, sup_comm (f.map _)]
  abel

theorem cutLoss_eq_zero (hf : f :ₒ A ⟶ B) (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.cutLoss f X Y = 0 ↔ W.Saturated B (f.map (W.sat A X) ⊔ W.sat B Y) := by
  rw [W.cutLoss_eq_sub hf hx hy, sup_comm (f.map _), sup_comm _ Y, sub_eq_zero]
  constructor
  · intro e
    rw [← W.sat_eq_of_le (by wt) (W.eta_sup_map_sat hf hx hy) e.le]
    exact (hy.sup (hx.map hy.bundle hf)).saturated
  · intro h
    exact h.deg_eq (W.eta_sup_map_sat hf hx hy)

theorem cutLoss_full_bot (hf : f :ₒ A ⟶ B) (hb : W.Bundle B) :
    W.cutLoss f (W.η.ob A).full ⊥ = W.loss f := by
  rw [W.cutLoss_eq hf, hb.deg_bot, W.deg_full, sub_zero, Arr.comap_bot,
    Arr.map_full (W.η.arr_on hf).src, sup_bot_eq, inf_of_le_right (by wt), W.loss_eq hf]

theorem cutLoss_le_of_split (hf : f :ₒ A ⟶ B)
    (hx : W.Reg A X) (hy : W.Reg B Y) (hy' : W.Reg B Y')
    (h : Y ≤ Y') (h' : Y' ≤ (W.η.arr f).map X ⊔ Y) :
    W.cutLoss f X Y' ≤ W.cutLoss f X Y := by
  rw [W.cutLoss_split h h']
  exact le_add_of_nonneg_left (W.cutLoss_nonneg hf (hx.inf (hy'.comap hx.bundle hf)) hy)

theorem cutLoss_le_of_split' (hf : f :ₒ A ⟶ B)
    (hx : W.Reg A X) (hx' : W.Reg A X') (hy : W.Reg B Y)
    (h : X' ≤ X) (h' : X ⊓ (W.η.arr f).comap Y ≤ X') :
    W.cutLoss f X' Y ≤ W.cutLoss f X Y := by
  rw [W.cutLoss_split' h h' (hf.src.symm ▸ hx'.le)]
  exact le_add_of_nonneg_right (W.cutLoss_nonneg hf hx ((hx'.map hy.bundle hf).sup hy))

theorem loss_comp_eq_add (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ D)
    (hb : W.Bundle B) (hd : W.Bundle D)
    (he : (W.η.arr f).Epi) (hm : (W.η.arr g).Mono) :
    W.loss (g ⊚ f) = W.loss f + W.loss g := by
  rw [← W.cutLoss_full_bot (hg.comp hf) hd, W.cutLoss_comp (hf.tgt.trans hg.src.symm),
    Arr.comap_bot, hm.ker, sup_bot_eq, Arr.map_full (W.η.arr_on hf).src, he.im,
    (W.η.arr_on hf).tgt, W.cutLoss_full_bot hf hb, W.cutLoss_full_bot hg hd]

namespace Isogeny
variable {W}

theorem loss (h : W.Isogeny A B f) : W.loss f = W.d B - W.d A := by
  rw [W.loss_of_mono h.on h.target h.mono, h.generic.epi.im, (W.η.arr_on h.on).tgt, deg_full]

theorem loss_eq_zero (h : W.Isogeny A B f) : W.loss f = 0 ↔ f.Iso := by
  rw [W.loss_eq_zero_iff_epi h.on h.target h.generic.epi]
  exact ⟨fun e => ⟨h.mono, e⟩, Arr.Iso.epi⟩

theorem loss_comp (hg : W.Isogeny B D g) (hf : W.Isogeny A B f) :
    W.loss (g ⊚ f) = W.loss f + W.loss g :=
  W.loss_comp_eq_add hf.on hg.on hf.target hg.target hf.generic.epi hg.generic.mono

theorem loss_plus {E : W.C.Ob} (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.loss (f ⊞ g) = W.loss f + W.loss g := by
  rw [(hf.plus hg).loss, hf.loss, hg.loss, d_plus, d_plus]
  abel

theorem loss_mul {E : W.C.Ob} (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.loss (f * g) = W.r A * W.loss g + W.loss f * W.r D := by
  rw [(hf.mul hg).loss, hf.loss, hg.loss, W.d_mul hf.target, W.d_mul hf.source,
    hf.r_eq, hg.r_eq, mul_sub, sub_mul]
  abel

end Isogeny
end OAI.NumberTheory.BSD.RADCOM.Coh
