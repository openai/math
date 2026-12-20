module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Affine
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Morphism
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Balanced
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Pack
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Degree
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Wide

/-!
# Exactness and the restriction category
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Sheet.Table OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {P : GoodSet} [W.KD P]
  [SlotTheory] [SlotAffine]
  {F G : W.C.RF} {m : SlotV → W.C.Arr}

lemma image_balanced (f : F.IsRF P) (g : G.IsRF P) (h : F.IsHom G m) :
    W.Balanced G (fun i => (m i).im) := by
  have k := h.kernel_balanced f.toWeakRF g.toWeakRF
  have u := h.satIm_balanced f.toWeakRF g.toWeakRF
  have coim := (f.split k).2
  have sat := (g.split u).1
  let K i := (m i).ker
  let U i := W.sat (G.obj i) (W.η.cut (m i).im)
  have eq (i) : W.r ((F.obj i).quot (m i).ker) = W.r ((G.obj i).sub (U i)) := by
    rw [W.r_quot (k.le i), W.r_sub (u.le i),
      (W.sat_of_cut (h.isCut_im.le i)).2,
      W.η.cut_kerT, W.η.cut_imT, sub_eq_iff_eq_add]
    exact ((W.η.arr (m i)).len_add_ker.trans
      (by rw [W.η.src_arr, (h.on i).src]; rfl)).symm

  have rho : (F.quot K).ρ = (G.sub U).ρ := eq (.tape 1)
  have sd : W.SD P := sd_of_kd
  suffices U = (fun i => (m i).im) by rw [← this]; exact u
  funext i
  have d := sd.deg_eq coim sat rho i
  rw [obj_quot, obj_sub, W.d_quot (k.le i), W.d_sub (u.le i)] at d
  apply W.sat_eq_of_le (h.isCut_im.le i) rfl
  change W.charge _ ≤ _
  rw [← d]
  rw [sub_le_iff_le_add]
  exact ((W.charge.arr_add_ker (m i)).trans (by rw [(h.on i).src]; rfl)).ge

public lemma regular_of_ops
    (zero : (0 : W.C.RF).IsRF P)
    (plus : ∀ ⦃F G : W.C.RF⦄, F.IsRF P → G.IsRF P → (F ⊞ G).IsRF P)
    (right : ∀ ⦃F : W.C.RF⦄ ⦃A⦄, F.IsRF P → W.Neutral A → (F.right A).IsRF P) :
    W.RRegular P where
  sd f g := sd_of_kd f g
  balanced f h := (f.split h).1
  right := @right
  pack :=
    have wide : Table.Wide (fun F : W.C.RF => F.IsRF P) :=
      { valid := fun f => f.valid
        zero := zero
        plus := @plus
        kernel := fun f g h => (f.split (h.kernel_balanced f.toWeakRF g.toWeakRF)).1
        cokernel := fun f g h => (g.split (image_balanced f g h)).2 }
    ⟨RRack.pack wide.rack sd_of_kd fun f h => (f.split h).1⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
