module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalSub
public import OAI.NumberTheory.BSD.RADCOM.Cat.StrictZero

/-!
# Subobject and quotient bundles

The syntax is `W.pre A X`, `W.inc A X` for subobject
and `W.post A X`, `W.proj A X` for quotient.
Their projections by η are the canonical subobject and quotient
at X, under `W.Reg A X`.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

@[simp,wt] theorem src_inc (A X) : (W.inc A X).src = W.pre A X :=
  A.src_incl _

@[simp,wt] theorem tgt_inc (A X) : (W.inc A X).tgt = A :=
  A.tgt_incl _

@[simp,wt] theorem src_proj (A X) : (W.proj A X).src = A :=
  A.src_proj _

@[simp,wt] theorem tgt_proj (A X) : (W.proj A X).tgt = W.post A X :=
  A.tgt_proj _

theorem inc_on (A X) : W.inc A X :ₒ W.pre A X ⟶ A := by wt

theorem proj_on (A X) : W.proj A X :ₒ A ⟶ W.post A X := by wt

theorem shortExact (A X) : ShortExact (W.inc A X) (W.proj A X) :=
  A.shortExact _

@[simp,wt] theorem mono_inc (A X) : (W.inc A X).Mono :=
  A.mono_incl _

@[simp,wt] theorem epi_proj (A X) : (W.proj A X).Epi :=
  A.epi_proj _

@[wt] theorem Bundle.pre {W : Coh} {A} (h : W.Bundle A) (X) :
    W.Bundle (W.pre A X) := h.sub _

namespace Reg
variable {W} (h : W.Reg A X)
include h

theorem im_inc : (W.inc A X).im = W.sat A X :=
  Ob.im_incl h.sat_le

theorem ker_proj : (W.proj A X).ker = W.sat A X :=
  Ob.ker_proj h.sat_le

theorem saturated_inc : W.Saturated A (W.inc A X).im := by
  rw [h.im_inc]; exact h.saturated

@[wt] theorem bundle_pre : W.Bundle (W.pre A X) :=
  h.bundle.pre X

@[wt] theorem bundle_post : W.Bundle (W.post A X) :=
  h.saturated.bundle

theorem d_pre : W.d (W.pre A X) = W.deg A X :=
  W.d_sub h.sat_le

theorem d_post : W.d (W.post A X) = W.d A - W.deg A X :=
  W.d_quot h.sat_le

theorem r_pre : W.r (W.pre A X) = len X := by
  rw [pre, W.r_sub h.sat_le, h.eta_sat]

theorem r_post : W.r (W.post A X) = W.r A - len X := by
  rw [post, W.r_quot h.sat_le, h.eta_sat]

variable [W.Strict]

@[wt] theorem eta_pre :
    W.η.ob (W.pre A X) = (W.η.ob A).sub X := by
  rw [pre, W.η.ob_subT h.sat_le, h.eta_sat]

@[wt] theorem eta_post :
    W.η.ob (W.post A X) = (W.η.ob A).quot X := by
  rw [post, W.η.ob_quotT h.sat_le, h.eta_sat]

theorem eta_inc :
    W.η.arr (W.inc A X) = (W.η.ob A).incl X := by
  rw [inc, W.η.arr_inclT h.sat_le, h.eta_sat]

theorem eta_proj :
    W.η.arr (W.proj A X) = (W.η.ob A).proj X := by
  rw [proj, W.η.arr_projT h.sat_le, h.eta_sat]

/-! ## Subobject bundle identifies the lower interval -/

theorem reg_incl_map (k : W.Reg (W.pre A X) Y) :
    W.Reg A (((W.η.ob A).incl X).map Y) := by
  rw [← h.eta_inc]
  exact k.map h.bundle (W.inc_on A X)

theorem reg_incl_comap (k : W.Reg A Y) :
    W.Reg (W.pre A X) (((W.η.ob A).incl X).comap Y) := by
  rw [← h.eta_inc]
  exact k.comap h.bundle_pre (W.inc_on A X)

theorem sat_incl_map (k : W.Reg (W.pre A X) Y) :
    W.sat A (((W.η.ob A).incl X).map Y) = (W.inc A X).map (W.sat (W.pre A X) Y) := by
  rw [← h.eta_inc]
  exact k.sat_map_of_mono (W.inc_on A X) (W.mono_inc ..) h.saturated_inc

theorem sat_incl_comap (k : W.Reg A Y) :
    W.sat (W.pre A X) (((W.η.ob A).incl X).comap Y) = (W.inc A X).comap (W.sat A Y) := by
  rw [← h.eta_inc]
  exact k.sat_comap (W.inc_on A X)

theorem deg_incl_map (k : W.Reg (W.pre A X) Y) :
    W.deg A (((W.η.ob A).incl X).map Y) = W.deg (W.pre A X) Y := by
  rw [← h.eta_inc]
  exact k.deg_map_of_mono (W.inc_on A X) (W.mono_inc ..) h.saturated_inc

theorem deg_incl_comap_inf (k : W.Reg A Y) :
    W.deg (W.pre A X) (((W.η.ob A).incl X).comap Y) = W.deg A (X ⊓ Y) := by
  rw [← h.deg_incl_map (h.reg_incl_comap k), Arr.map_comap, Ob.im_incl h.le]

theorem deg_incl_comap (k : W.Reg A Y) (l : Y ≤ X) :
    W.deg (W.pre A X) (((W.η.ob A).incl X).comap Y) = W.deg A Y := by
  rw [h.deg_incl_comap_inf k, inf_eq_right.mpr l]

theorem le_pre (k : W.Reg (W.pre A X) Y) : Y ≤ ((W.η.ob A).sub X).full := by
  rw [← h.eta_pre]
  exact k.le

theorem reg_incl_map_iff (y : Y ≤ ((W.η.ob A).sub X).full) :
    W.Reg A (((W.η.ob A).incl X).map Y) ↔ W.Reg (W.pre A X) Y := by
  refine ⟨fun k => ?_, h.reg_incl_map⟩
  have := h.reg_incl_comap k
  rwa [((W.η.ob A).mono_incl X).comap_map (by wt)] at this

theorem reg_incl_comap_iff (l : Y ≤ X) :
    W.Reg (W.pre A X) (((W.η.ob A).incl X).comap Y) ↔ W.Reg A Y := by
  refine ⟨fun k => ?_, h.reg_incl_comap⟩
  have := h.reg_incl_map k
  rwa [Arr.map_comap, Ob.im_incl h.le, inf_eq_right.mpr l] at this

/-! ## Quotient bundle identifies the upper interval -/

theorem reg_proj_map (k : W.Reg A Y) :
    W.Reg (W.post A X) (((W.η.ob A).proj X).map Y) := by
  rw [← h.eta_proj]
  exact k.map h.bundle_post (W.proj_on A X)

theorem reg_proj_comap (k : W.Reg (W.post A X) Y) :
    W.Reg A (((W.η.ob A).proj X).comap Y) := by
  rw [← h.eta_proj]
  exact k.comap h.bundle (W.proj_on A X)

theorem sat_proj_map (k : W.Reg A Y) (l : X ≤ Y) :
    W.sat (W.post A X) (((W.η.ob A).proj X).map Y) = (W.proj A X).map (W.sat A Y) := by
  rw [← h.eta_proj]
  apply k.sat_map_of_epi (W.proj_on A X) (W.epi_proj ..)
  rwa [h.eta_proj, Ob.ker_proj h.le]

theorem sat_proj_comap (k : W.Reg (W.post A X) Y) :
    W.sat A (((W.η.ob A).proj X).comap Y) = (W.proj A X).comap (W.sat (W.post A X) Y) := by
  rw [← h.eta_proj]
  exact k.sat_comap (W.proj_on A X)

theorem deg_proj_comap (k : W.Reg (W.post A X) Y) :
    W.deg A (((W.η.ob A).proj X).comap Y) = W.deg A X + W.deg (W.post A X) Y := by
  rw [← h.eta_proj, k.deg_comap_of_epi (W.proj_on A X) (W.epi_proj ..),
    h.ker_proj, W.charge_sat, add_comm]

theorem deg_proj_map_sup (k : W.Reg A Y) :
    W.deg (W.post A X) (((W.η.ob A).proj X).map Y) = W.deg A (X ⊔ Y) - W.deg A X := by
  rw [eq_sub_iff_add_eq, add_comm, ← h.deg_proj_comap (h.reg_proj_map k), Arr.comap_map,
    Ob.ker_proj h.le, Ob.src_proj, inf_eq_left.mpr k.le]

theorem deg_proj_map (k : W.Reg A Y) (l : X ≤ Y) :
    W.deg (W.post A X) (((W.η.ob A).proj X).map Y) = W.deg A Y - W.deg A X := by
  rw [h.deg_proj_map_sup k, sup_eq_right.mpr l]

theorem le_post (k : W.Reg (W.post A X) Y) : Y ≤ ((W.η.ob A).quot X).full := by
  rw [← h.eta_post]
  exact k.le

theorem reg_proj_comap_iff (y : Y ≤ ((W.η.ob A).quot X).full) :
    W.Reg A (((W.η.ob A).proj X).comap Y) ↔ W.Reg (W.post A X) Y := by
  refine ⟨fun k => ?_, h.reg_proj_comap⟩
  have := h.reg_proj_map k
  rwa [((W.η.ob A).epi_proj X).map_comap (by wt)] at this

theorem reg_proj_map_iff (l : X ≤ Y) (y : Y ≤ (W.η.ob A).full) :
    W.Reg (W.post A X) (((W.η.ob A).proj X).map Y) ↔ W.Reg A Y := by
  refine ⟨fun k => ?_, h.reg_proj_map⟩
  have := h.reg_proj_comap k
  rwa [Arr.comap_map, Ob.ker_proj h.le, Ob.src_proj, inf_eq_left.mpr y,
    sup_eq_right.mpr l] at this

end Reg

/-! ## Endpoints -/

section
variable [W.Strict]

theorem pre_full (A) : W.pre A (W.η.ob A).full = A := by
  rw [pre, sat_full, Ob.sub_full]

theorem post_full (A) : W.post A (W.η.ob A).full = 0 := by
  rw [post, sat_full, Ob.quot_full]

theorem inc_full (A) : W.inc A (W.η.ob A).full = A.id := by
  rw [inc, sat_full, Ob.incl_full]

theorem proj_full (A) : W.proj A (W.η.ob A).full = A.zero 0 := by
  rw [proj, sat_full, Ob.proj_full]

namespace Bundle
variable {W}

theorem pre_bot (a : W.Bundle A) : W.pre A ⊥ = 0 := by
  rw [Coh.pre, a.sat_bot, Ob.sub_bot]

theorem post_bot (a : W.Bundle A) : W.post A ⊥ = A := by
  rw [post, a.sat_bot, Ob.quot_bot]

theorem inc_bot (a : W.Bundle A) : W.inc A ⊥ = (0 : W.C.Ob).zero A := by
  rw [inc, a.sat_bot, Ob.incl_bot]

theorem proj_bot (a : W.Bundle A) : W.proj A ⊥ = A.id := by
  rw [proj, a.sat_bot, Ob.proj_bot]

end Bundle
end

/-! ## Induced maps -/

@[expose] noncomputable def preMap (f : W.C.Arr) (X Y : W.G.Cut) : W.C.Arr :=
  f.subMap (W.sat f.src X) (W.sat f.tgt Y)

@[expose] noncomputable def postMap (f : W.C.Arr) (X Y : W.G.Cut) : W.C.Arr :=
  f.quotMap (W.sat f.src X) (W.sat f.tgt Y)

@[simp,wt] theorem src_preMap (f X Y) : (W.preMap f X Y).src = W.pre f.src X :=
  f.src_subMap ..

@[simp,wt] theorem tgt_preMap (f X Y) : (W.preMap f X Y).tgt = W.pre f.tgt Y :=
  f.tgt_subMap ..

@[simp,wt] theorem src_postMap (f X Y) : (W.postMap f X Y).src = W.post f.src X :=
  f.src_quotMap ..

@[simp,wt] theorem tgt_postMap (f X Y) : (W.postMap f X Y).tgt = W.post f.tgt Y :=
  f.tgt_quotMap ..

theorem preMap_on (hf : f :ₒ A ⟶ B) (X Y) : W.preMap f X Y :ₒ W.pre A X ⟶ W.pre B Y :=
  by wt

theorem postMap_on (hf : f :ₒ A ⟶ B) (X Y) : W.postMap f X Y :ₒ W.post A X ⟶ W.post B Y :=
  by wt

section
variable (hf : f :ₒ A ⟶ B) (h : W.Reg A X) (k : W.Reg B Y)
variable (l : (W.η.arr f).map X ≤ Y)
include hf h k l

theorem inc_preMap : W.inc B Y ⊚ W.preMap f X Y = f ⊚ W.inc A X := by
  rw [preMap, hf.src, hf.tgt]
  exact hf.incl_subMap (h.map_sat_le k hf l)

theorem postMap_proj : W.postMap f X Y ⊚ W.proj A X = W.proj B Y ⊚ f := by
  rw [postMap, hf.src, hf.tgt]
  exact hf.quotMap_proj (h.map_sat_le k hf l)

theorem mono_preMap (m : f.Mono) : (W.preMap f X Y).Mono := by
  rw [preMap, hf.src, hf.tgt]
  exact m.subMap (h.map_sat_le k hf l)

theorem epi_postMap (e : f.Epi) : (W.postMap f X Y).Epi := by
  rw [postMap, hf.src, hf.tgt]
  exact e.quotMap (h.map_sat_le k hf l)

theorem eta_preMap [W.Strict] : W.η.arr (W.preMap f X Y) = (W.η.arr f).subMap X Y := by
  rwₒ [preMap, hf.src, hf.tgt, W.η.arr_subMapT (h.map_sat_le k hf l), h.eta_sat, k.eta_sat]

theorem eta_postMap [W.Strict] : W.η.arr (W.postMap f X Y) = (W.η.arr f).quotMap X Y := by
  rwₒ [postMap, hf.src, hf.tgt, W.η.arr_quotMapT (h.map_sat_le k hf l), h.eta_sat, k.eta_sat]

end

theorem preMap_id (A : W.C.Ob) (X) : W.preMap A.id X X = (W.pre A X).id :=
  Arr.subMap_id ..

theorem postMap_id (A : W.C.Ob) (X) : W.postMap A.id X X = (W.post A X).id :=
  Arr.quotMap_id ..

section
variable {D : W.C.Ob} {Z : W.G.Cut}
variable (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ D)
variable (h : W.Reg A X) (k : W.Reg B Y) (t : W.Reg D Z)
variable (l : (W.η.arr f).map X ≤ Y) (m : (W.η.arr g).map Y ≤ Z)
include hf hg h k t l m

theorem preMap_comp :
    W.preMap (g ⊚ f) X Z = W.preMap g Y Z ⊚ W.preMap f X Y := by
  simp only [preMap, Arr.src_comp, Arr.tgt_comp, hf.src, hf.tgt, hg.src, hg.tgt]
  exact Arr.subMap_comp (by wt) (h.map_sat_le k hf l) (k.map_sat_le t hg m)

theorem postMap_comp :
    W.postMap (g ⊚ f) X Z = W.postMap g Y Z ⊚ W.postMap f X Y := by
  simp only [postMap, Arr.src_comp, Arr.tgt_comp, hf.src, hf.tgt, hg.src, hg.tgt]
  exact Arr.quotMap_comp (by wt) (h.map_sat_le k hf l) (k.map_sat_le t hg m)

end

end OAI.NumberTheory.BSD.RADCOM.Coh
