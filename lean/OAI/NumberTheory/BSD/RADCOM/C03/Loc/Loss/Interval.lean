module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Generic

/-!
# Intervals and isogenies
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {A B D : W.C.Ob} {f g : W.C.Arr} {X Y Z : W.G.Cut}

variable (W)

/-- Zero cut loss in a saturated interval. -/
theorem cutLoss_zero
    (hf : f :ₒ A ⟶ B) (hs : W.Saturated B f.im)
    (hx : W.Reg A X) (hy : W.Reg B Y)
    (h₁ : (W.η.arr f).ker ≤ X) (h₂ : Y ≤ (W.η.arr f).map X) :
    W.cutLoss f X Y = 0 := by
  rw [W.cutLoss_eq_zero hf hx hy]
  have hs' := hx.saturated.map hf hs ((hx.ker_le_sat_iff hf.src).mpr h₁)
  have le : W.sat B Y ≤ f.map (W.sat A X) := by
    rw [hs'.le_iff hy.sat_le, hy.eta_sat, hx.eta_map_sat hf.src]
    exact h₂
  rwa [sup_of_le_left le]

theorem cutLoss_comp_left
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ D) (hs : W.Saturated D g.im)
    (hb : W.Bundle B)
    (hx : W.Reg A X) (hz : W.Reg D Z) (hle : Z ≤ (W.η.arr g).im) :
    W.cutLoss (g ⊚ f) X Z = W.cutLoss f X ((W.η.arr g).comap Z) := by
  rw [W.cutLoss_comp (hf.tgt.trans hg.src.symm), W.cutLoss_zero hg hs
      ((hx.map hb hf).sup (hz.comap hb hg)) hz, add_zero]
  · exact le_sup_of_le_right (Arr.ker_le_comap _ _)
  · rw [Arr.map_sup, Arr.map_comap_of_le hle]
    exact le_sup_right

theorem cutLoss_comp_right
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ D) (hs : W.Saturated B f.im)
    (hb : W.Bundle B)
    (hx : W.Reg A X) (hz : W.Reg D Z) (hle : (W.η.arr f).ker ≤ X) :
    W.cutLoss (g ⊚ f) X Z = W.cutLoss g ((W.η.arr f).map X) Z := by
  rw [W.cutLoss_comp' (hf.tgt.trans hg.src.symm), W.cutLoss_zero hf hs hx
      ((hx.map hb hf).inf (hz.comap hb hg)) hle inf_le_left, zero_add]

theorem loss_comp_mono
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ D) (ha : W.Bundle A) (hd : W.Bundle D)
    (hm : g.Mono) (hs : W.Saturated D g.im) :
    W.loss (g ⊚ f) = W.loss f := by
  have hb := hd.of_mono hg hm
  rw [← W.cutLoss_full_bot (hg.comp hf) hd,
    W.cutLoss_comp_left hf hg hs hb ha.reg_full hd.reg_bot bot_le, Arr.comap_bot,
    (W.η.mono_arrT hm).ker, W.cutLoss_full_bot hf hb]

theorem loss_comp_epi
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ D) (ha : W.Bundle A)
    (hb : W.Bundle B) (hd : W.Bundle D) (he : f.Epi) :
    W.loss (g ⊚ f) = W.loss g := by
  have hs : W.Saturated B f.im := by rw [he.im, hf.tgt]; wt
  rw [← W.cutLoss_full_bot (hg.comp hf) hd,
    W.cutLoss_comp_right hf hg hs hb ha.reg_full hd.reg_bot (by wt),
    Arr.map_full (W.η.arr_on hf).src, (W.η.epi_arrT he).im, (W.η.arr_on hf).tgt,
    W.cutLoss_full_bot hg hd]

variable {W}

namespace Reg

theorem loss_comp_inc (hx : W.Reg A X) (hf : f :ₒ A ⟶ B) (hb : W.Bundle B) :
    W.loss (f ⊚ W.inc A X) = W.cutLoss f X ⊥ := by
  let i := W.inc_on A X
  rw [← W.cutLoss_full_bot (hf.comp i) hb,
    W.cutLoss_comp_right i hf hx.saturated_inc hx.bundle hx.bundle_pre.reg_full
      hb.reg_bot (by wt),
    Arr.map_full (W.η.arr_on i).src, ← W.η.cut_imT, hx.im_inc, hx.eta_sat]

theorem loss_proj_comp (hy : W.Reg B Y) (hf : f :ₒ A ⟶ B) (ha : W.Bundle A) :
    W.loss (W.proj B Y ⊚ f) = W.cutLoss f (W.η.ob A).full Y := by
  let p := W.proj_on B Y
  have hs : W.Saturated (W.post B Y) (W.proj B Y).im := by rw [(W.epi_proj ..).im, p.tgt]; wt
  rw [← W.cutLoss_full_bot (p.comp hf) hy.bundle_post,
    W.cutLoss_comp_left hf p hs hy.bundle ha.reg_full hy.bundle_post.reg_bot bot_le,
    Arr.comap_bot, ← W.η.cut_kerT, hy.ker_proj, hy.eta_sat]

theorem loss_proj_comp_inc (hx : W.Reg A X) (hy : W.Reg B Y) (hf : f :ₒ A ⟶ B) :
    W.loss (W.proj B Y ⊚ (f ⊚ W.inc A X)) = W.cutLoss f X Y := by
  let i := W.inc_on A X
  rw [hy.loss_proj_comp (hf.comp i) hx.bundle_pre,
    W.cutLoss_comp_right i hf hx.saturated_inc hx.bundle hx.bundle_pre.reg_full hy (by wt),
    Arr.map_full (W.η.arr_on i).src, ← W.η.cut_imT, hx.im_inc, hx.eta_sat]

theorem loss_preMap (hx : W.Reg A X) (hy : W.Reg B Y) (hf : f :ₒ A ⟶ B)
    (le : (W.η.arr f).map X ≤ Y) :
    W.loss (W.preMap f X Y) = W.cutLoss f X ⊥ := by
  rw [← W.loss_comp_mono (W.preMap_on hf X Y) (W.inc_on B Y) hx.bundle_pre
      hy.bundle (by wt) hy.saturated_inc, W.inc_preMap hf hx hy le,
    hx.loss_comp_inc hf hy.bundle]

theorem loss_postMap (hx : W.Reg A X) (hy : W.Reg B Y) (hf : f :ₒ A ⟶ B)
    (le : (W.η.arr f).map X ≤ Y) :
    W.loss (W.postMap f X Y) = W.cutLoss f (W.η.ob A).full Y := by
  rw [← W.loss_comp_epi (W.proj_on A X) (W.postMap_on hf X Y) hx.bundle
      hx.bundle_post hy.bundle_post (by wt), W.postMap_proj hf hx hy le,
    hy.loss_proj_comp hf hx.bundle]

end Reg

namespace Isogeny

variable (hf : W.Isogeny A B f)
include hf

theorem map_comap (hy : W.Host B Y) :
    (W.η.arr f).map ((W.η.arr f).comap Y) = Y :=
  hf.generic.epi.map_comap (by rw [(W.η.arr_on hf.on).tgt]; exact hy.le)

theorem comap_map (hx : W.Host A X) :
    (W.η.arr f).comap ((W.η.arr f).map X) = X :=
  hf.generic.mono.comap_map (by rw [(W.η.arr_on hf.on).src]; exact hx.le)

theorem reg_map (hx : W.Reg A X) :
    W.Reg B ((W.η.arr f).map X) :=
  hx.map hf.target hf.on

theorem reg_comap (hy : W.Reg B Y) :
    W.Reg A ((W.η.arr f).comap Y) :=
  hy.comap hf.source hf.on

theorem map_sat (hx : W.Reg A X) :
    f.map (W.sat A X) = f.im ⊓ W.sat B ((W.η.arr f).map X) := by
  rw [← Arr.map_comap, ← (hf.reg_map hx).sat_comap hf.on, hf.comap_map hx.toHost]

theorem le_deg_map (hx : W.Reg A X) :
    W.deg A X ≤ W.deg B ((W.η.arr f).map X) :=
  hx.le_deg_map hf.on hf.mono

theorem deg_comap_le (hy : W.Reg B Y) :
    W.deg A ((W.η.arr f).comap Y) ≤ W.deg B Y := by
  simpa only [hf.map_comap hy.toHost] using hf.le_deg_map (hf.reg_comap hy)

theorem deg_map_diff (hx : W.Reg A X) :
    W.deg B ((W.η.arr f).map X) - W.deg A X = W.cutLoss f X ⊥ := by
  rw [W.cutLoss_eq hf.on, Arr.comap_bot, hf.generic.mono.ker, inf_bot_eq, sup_bot_eq,
    hx.bundle.deg_bot, hf.target.deg_bot, zero_add, sub_zero]

theorem deg_map_diff_sub {X' : W.G.Cut} (hx : W.Reg A X) (hx' : W.Reg A X') (le : X ≤ X') :
    (W.deg B ((W.η.arr f).map X') - W.deg A X') -
      (W.deg B ((W.η.arr f).map X) - W.deg A X) =
      W.cutLoss f X' ((W.η.arr f).map X) := by
  rw [hf.deg_map_diff hx', hf.deg_map_diff hx,
      W.cutLoss_split' le _ (hf.on.src.symm ▸ hx.le), sup_bot_eq, add_sub_cancel_left]
  rw [Arr.comap_bot, hf.generic.mono.ker, inf_bot_eq]
  exact bot_le

theorem deg_map_diff_mono {X' : W.G.Cut} (hx : W.Reg A X) (hx' : W.Reg A X') (le : X ≤ X') :
    W.deg B ((W.η.arr f).map X) - W.deg A X ≤
      W.deg B ((W.η.arr f).map X') - W.deg A X' := by
  rw [← sub_nonneg, hf.deg_map_diff_sub hx hx' le]
  exact W.cutLoss_nonneg hf.on hx' (hf.reg_map hx)

theorem loss_split (hx : W.Reg A X) (e : (W.η.arr f).map X = Y) :
    W.loss f = W.loss (W.preMap f X Y) + W.loss (W.postMap f X Y) := by
  subst Y
  have hy := hf.reg_map hx
  rw [hx.loss_preMap hy hf.on le_rfl, hx.loss_postMap hy hf.on le_rfl,
    ← W.cutLoss_full_bot hf.on hf.target,
    W.cutLoss_split' hx.le _ (hf.on.src.symm ▸ hx.le), sup_bot_eq]
  rw [Arr.comap_bot, hf.generic.mono.ker, inf_bot_eq]
  exact bot_le

theorem preMap [W.Strict] (hx : W.Reg A X) (e : (W.η.arr f).map X = Y) :
    W.Isogeny (W.pre A X) (W.pre B Y) (W.preMap f X Y) := by
  subst Y
  have hy := hf.reg_map hx
  refine ⟨hx.bundle_pre, hy.bundle_pre, W.preMap_on hf.on .., ?_⟩
  rw [W.eta_preMap hf.on hx hy le_rfl]
  exact hf.generic.subMap rfl

theorem postMap [W.Strict] (hx : W.Reg A X) (e : (W.η.arr f).map X = Y) :
    W.Isogeny (W.post A X) (W.post B Y) (W.postMap f X Y) := by
  subst Y
  have hy := hf.reg_map hx
  refine ⟨hx.bundle_post, hy.bundle_post, W.postMap_on hf.on .., ?_⟩
  rw [W.eta_postMap hf.on hx hy le_rfl]
  exact hf.generic.quotMap (by rw [(W.η.arr_on hf.on).src]; exact hx.le) rfl

end Isogeny

theorem Integral.isogeny {u : W.G.Arr} (h : W.Integral A B u) (hi : u.Iso) :
    W.Isogeny A B (W.lift A B u) := by
  refine ⟨h.left, h.right, W.lift_on .., ?_⟩
  rwa [h.eta_lift]

theorem Below.isogeny (h : W.Below A B) :
    W.Isogeny A B (W.incl A B) :=
  h.toIntegral.isogeny (by wt)

theorem Below.deg_diff_mono (h : W.Below A B) (hx : W.Reg A X) (hy : W.Reg A Y) (le : X ≤ Y) :
    W.deg B X - W.deg A X ≤ W.deg B Y - W.deg A Y := by
  simpa only [h.eta_incl, Ob.map_id, inf_of_le_left hx.le, inf_of_le_left hy.le]
    using h.isogeny.deg_map_diff_mono hx hy le

end OAI.NumberTheory.BSD.RADCOM.Coh
