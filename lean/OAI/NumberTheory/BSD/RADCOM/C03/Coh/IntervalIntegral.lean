module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral

/-!
# Integrality, isometry and inclusions on bundle intervals
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {A B D : W.C.Ob} {X Y : W.G.Cut}
  {f g : W.G.Arr} {i p : W.C.Arr}

variable (W) in
theorem integral_cancel_mono (hd : W.Bundle D)
    (hi : i :ₒ B ⟶ D) (hm : i.Mono) (hs : W.Saturated D i.im)
    (ht : f.tgt = W.η.ob B) :
    W.Integral A D (W.η.arr i ⊚ f) ↔ W.Integral A B f := by
  have hb := hd.of_mono hi hm
  refine ⟨fun h => ?_, fun h => (W.integral_eta hb hd hi).comp h⟩
  obtain ⟨j, hj, he⟩ := h.lift
  have : j.im ≤ i.im := by
    rwₒ [hs.le_iff, W.η.cut_imT, W.η.cut_imT, he]
    exact Arr.im_comp_le_im ..
  obtain ⟨k, hk, hk'⟩ := (Arr.exists_comp_eq_iff hm (by wt)).mpr this
  refine W.integral h.left hb (show k :ₒ A ⟶ B by wt)
    ((W.η.mono_arrT hm).cancel (by wt) (by wt) ?_)
  rwₒ [← W.η.arr_compT, hk', he]

variable (W) in
theorem integral_cancel_epi (ha : W.Bundle A) (hb : W.Bundle B)
    (hp : p :ₒ A ⟶ B) (he : p.Epi) (hs : f.src = W.η.ob B) :
    W.Integral A D (f ⊚ W.η.arr p) ↔ W.Integral B D f := by
  refine ⟨fun h => ?_, fun h => h.comp (W.integral_eta ha hb hp)⟩
  obtain ⟨j, hj, hj'⟩ := h.lift
  have : p.ker ≤ j.ker := by
    rwₒ [(h.right.saturated_ker hj).le_iff, W.η.cut_kerT, W.η.cut_kerT, hj']
    exact Arr.ker_le_ker_comp ..
  obtain ⟨k, hk, hk'⟩ := (Arr.exists_eq_comp_iff he (by wt)).mpr this
  refine W.integral hb h.right (show k :ₒ B ⟶ D by wt)
    ((W.η.epi_arrT he).cancel (by wt) (by wt) ?_)
  rwₒ [← W.η.arr_compT, hk', hj']

theorem Integral.reg_map (h : W.Integral A B f) (hx : W.Reg A X) :
    W.Reg B (f.map X) := by
  obtain ⟨j, hj, rfl⟩ := h.lift
  exact hx.map h.right hj

theorem Integral.reg_comap (h : W.Integral A B f) (hy : W.Reg B Y) :
    W.Reg A (f.comap Y) := by
  obtain ⟨j, hj, rfl⟩ := h.lift
  exact hy.comap h.left hj

theorem Integral.le_deg_map (h : W.Integral A B f) (m : f.Mono) (hx : W.Reg A X) :
    W.deg A X ≤ W.deg B (f.map X) := by
  obtain ⟨j, hj, rfl⟩ := h.lift
  exact hx.le_deg_map hj (h.left.mono hj.src m)

theorem Isom.deg_map (h : W.Isom A B f) (hx : W.Reg A X) :
    W.deg B (f.map X) = W.deg A X :=
  (congrArg (fun g : W.G.Arr => W.deg B (g.map X)) h.eta_lift.symm).trans
    (hx.deg_map_of_iso (W.lift_on ..) h.iso_lift)

theorem Below.host_iff (h : W.Below A B) : W.Host A X ↔ W.Host B X :=
  ⟨fun hx => ⟨h.right, h.eta ▸ hx.le⟩, fun hx => ⟨h.left, h.eta.symm ▸ hx.le⟩⟩

theorem Below.reg_iff (h : W.Below A B) : W.Reg A X ↔ W.Reg B X := by
  constructor
  · intro hx
    have := h.reg_map hx
    rwa [Ob.map_id, inf_of_le_left hx.le] at this
  · intro hx
    have := h.reg_comap hx
    rwa [h.eta, Ob.comap_id, inf_of_le_left hx.le] at this

theorem Below.visible_iff (h : W.Below A B) : W.Visible A X ↔ W.Visible B X := by
  have e : {Y | W.Reg A Y} = {Y | W.Reg B Y} := Set.ext fun _ => h.reg_iff
  exact ⟨fun hx => ⟨h.host_iff.mp hx.toHost, e ▸ hx.mem_closure⟩,
    fun hx => ⟨h.host_iff.mpr hx.toHost, e.symm ▸ hx.mem_closure⟩⟩

theorem Below.deg_le (h : W.Below A B) (hx : W.Reg A X) :
    W.deg A X ≤ W.deg B X := by
  have := h.le_deg_map (by wt) hx
  rwa [Ob.map_id, inf_of_le_left hx.le] at this

variable [W.Strict]

namespace Reg
variable (hx : W.Reg A X)
include hx

theorem integral_incl :
    W.Integral (W.pre A X) A ((W.η.ob A).incl X) :=
  W.integral hx.bundle_pre hx.bundle (W.inc_on ..) hx.eta_inc

theorem integral_proj :
    W.Integral A (W.post A X) ((W.η.ob A).proj X) :=
  W.integral hx.bundle hx.bundle_post (W.proj_on ..) hx.eta_proj

theorem lift_incl : W.lift (W.pre A X) A ((W.η.ob A).incl X) = W.inc A X :=
  W.lift_eq hx.bundle_pre hx.bundle (W.inc_on ..) hx.eta_inc

theorem lift_proj : W.lift A (W.post A X) ((W.η.ob A).proj X) = W.proj A X :=
  W.lift_eq hx.bundle hx.bundle_post (W.proj_on ..) hx.eta_proj

theorem integral_incl_comp (ht : f.tgt = (W.η.ob A).sub X) :
    W.Integral B A ((W.η.ob A).incl X ⊚ f) ↔ W.Integral B (W.pre A X) f := by
  rw [← hx.eta_inc]
  exact W.integral_cancel_mono hx.bundle (W.inc_on ..) (by wt) hx.saturated_inc
    (ht.trans hx.eta_pre.symm)

theorem integral_comp_proj (hs : f.src = (W.η.ob A).quot X) :
    W.Integral A B (f ⊚ (W.η.ob A).proj X) ↔ W.Integral (W.post A X) B f := by
  rw [← hx.eta_proj]
  exact W.integral_cancel_epi hx.bundle hx.bundle_post (W.proj_on ..)
    (by wt) (hs.trans hx.eta_post.symm)

end Reg

namespace Integral

variable (h : W.Integral A B f) (hx : W.Reg A X) (hy : W.Reg B Y)
  (le : f.map X ≤ Y)

include h hx hy le

theorem eta_preMap_lift :
    W.η.arr (W.preMap (W.lift A B f) X Y) = f.subMap X Y := by
  rw [W.eta_preMap (W.lift_on ..) hx hy, h.eta_lift]
  rwa [h.eta_lift]

theorem eta_postMap_lift :
    W.η.arr (W.postMap (W.lift A B f) X Y) = f.quotMap X Y := by
  rw [W.eta_postMap (W.lift_on ..) hx hy, h.eta_lift]
  rwa [h.eta_lift]

theorem subMap : W.Integral (W.pre A X) (W.pre B Y) (f.subMap X Y) :=
  W.integral hx.bundle_pre hy.bundle_pre (by wt) (h.eta_preMap_lift hx hy le)

theorem lift_subMap :
    W.lift (W.pre A X) (W.pre B Y) (f.subMap X Y) = W.preMap (W.lift A B f) X Y :=
  W.lift_eq hx.bundle_pre hy.bundle_pre (by wt) (h.eta_preMap_lift hx hy le)

theorem quotMap : W.Integral (W.post A X) (W.post B Y) (f.quotMap X Y) :=
  W.integral hx.bundle_post hy.bundle_post (by wt) (h.eta_postMap_lift hx hy le)

theorem lift_quotMap :
    W.lift (W.post A X) (W.post B Y) (f.quotMap X Y) = W.postMap (W.lift A B f) X Y :=
  W.lift_eq hx.bundle_post hy.bundle_post (by wt) (h.eta_postMap_lift hx hy le)

end Integral

namespace Isom

theorem subMap (h : W.Isom A B f) (hx : W.Reg A X) (e : f.map X = Y) :
    W.Isom (W.pre A X) (W.pre B Y) (f.subMap X Y) := by
  subst Y
  have hy := h.reg_map hx
  apply (h.toIntegral.subMap hx hy le_rfl).isom (h.iso.subMap rfl)
  rw [hy.d_pre, hx.d_pre, h.deg_map hx]

theorem quotMap (h : W.Isom A B f) (hx : W.Reg A X) (e : f.map X = Y) :
    W.Isom (W.post A X) (W.post B Y) (f.quotMap X Y) := by
  subst Y
  have hy := h.reg_map hx
  apply (h.toIntegral.quotMap hx hy le_rfl).isom
    (h.iso.quotMap (by rw [h.on.src]; exact hx.le) rfl)
  rw [hy.d_post, hx.d_post, h.deg_map hx, h.d]

end Isom

namespace Below

variable (h : W.Below A B) (hx : W.Reg A X)
include h hx

theorem eta_preMap_incl :
    W.η.arr (W.preMap (W.incl A B) X X) = (W.η.ob (W.pre A X)).id := by
  rw [W.eta_preMap (W.incl_bundle_on ..) hx (h.reg_iff.mp hx), h.eta_incl,
    Arr.subMap_id, hx.eta_pre]
  rw [h.eta_incl, Ob.map_id]
  exact inf_le_left

theorem pre : W.Below (W.pre A X) (W.pre B X) :=
  W.below hx.bundle_pre (h.reg_iff.mp hx).bundle_pre
    (by wt) (h.eta_preMap_incl hx)

theorem incl_pre :
    W.incl (W.pre A X) (W.pre B X) = W.preMap (W.incl A B) X X :=
  W.incl_eq hx.bundle_pre (h.reg_iff.mp hx).bundle_pre
    (by wt) (h.eta_preMap_incl hx)

theorem eta_postMap_incl :
    W.η.arr (W.postMap (W.incl A B) X X) = (W.η.ob (W.post A X)).id := by
  rw [W.eta_postMap (W.incl_bundle_on ..) hx (h.reg_iff.mp hx), h.eta_incl,
    Arr.quotMap_id, hx.eta_post]
  rw [h.eta_incl, Ob.map_id]
  exact inf_le_left

theorem post : W.Below (W.post A X) (W.post B X) :=
  W.below hx.bundle_post (h.reg_iff.mp hx).bundle_post
    (by wt) (h.eta_postMap_incl hx)

theorem incl_post :
    W.incl (W.post A X) (W.post B X) = W.postMap (W.incl A B) X X :=
  W.incl_eq hx.bundle_post (h.reg_iff.mp hx).bundle_post
    (by wt) (h.eta_postMap_incl hx)

theorem deg_diff_le :
    W.deg B X - W.deg A X ≤ W.d B - W.d A := by
  have := (h.post hx).d_le
  rw [hx.d_post, (h.reg_iff.mp hx).d_post] at this
  rw [sub_le_sub_iff, add_comm]
  exact sub_le_sub_iff.mp this

end Below
end OAI.NumberTheory.BSD.RADCOM.Coh
