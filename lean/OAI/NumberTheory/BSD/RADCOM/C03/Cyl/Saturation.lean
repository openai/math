module

public import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# Cylinders, saturation and degree

`W.cyl A B X Y` is a sum of cylinders, also called the *cross*.
Its saturation and primal degree. More generally L-shaped cuts.

Use with `OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross` for the generic algebra (e.g.
`Sheet.Ob.cross_inf_left`). We require saturation hypotheses in the
integral category for similar rules.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {A B : W.C.Ob}

section Generic

@[simp] theorem cyl_bot_left (A B : W.C.Ob) (Y : W.G.Cut) :
    W.cyl A B ⊥ Y = (W.η.ob A).full * Y :=
  Ob.cross_bot_left ..

@[simp] theorem cyl_bot_right (A B : W.C.Ob) (X : W.G.Cut) :
    W.cyl A B X ⊥ = X * (W.η.ob B).full :=
  Ob.cross_bot_right ..

theorem cyl_mono (A B : W.C.Ob) {X X' Y Y' : W.G.Cut}
    (hx : X ≤ X') (hy : Y ≤ Y') : W.cyl A B X Y ≤ W.cyl A B X' Y' :=
  Ob.cross_mono _ _ hx hy

variable {X X' Y Y' : W.G.Cut}

theorem cyl_inf_left (hx : X ≤ (W.η.ob A).full) (hx' : X' ≤ (W.η.ob A).full)
    (hy : Y ≤ (W.η.ob B).full) :
    W.cyl A B (X ⊓ X') Y = W.cyl A B X Y ⊓ W.cyl A B X' Y :=
  Ob.cross_inf_left hx hx' hy

theorem cyl_inf_right (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob B).full)
    (hy' : Y' ≤ (W.η.ob B).full) :
    W.cyl A B X (Y ⊓ Y') = W.cyl A B X Y ⊓ W.cyl A B X Y' :=
  Ob.cross_inf_right hx hy hy'

theorem cyl_sup_sup (A B : W.C.Ob) (X X' Y Y' : W.G.Cut) :
    W.cyl A B (X ⊔ X') (Y ⊔ Y') = W.cyl A B X Y ⊔ W.cyl A B X' Y' :=
  Ob.cross_sup_sup ..

variable [W.Strict]

theorem cyl_assoc (A B C : W.C.Ob) (X Y Z : W.G.Cut) :
    W.cyl (A * B) C (W.cyl A B X Y) Z = W.cyl A (B * C) X (W.cyl B C Y Z) := by
  unfold cyl
  rw [W.η.ob_mulT, W.η.ob_mulT, Ob.cross_assoc]

theorem cyl_full_left (A : W.C.Ob) (hy : Y ≤ (W.η.ob B).full) :
    W.cyl A B (W.η.ob A).full Y = (W.η.ob (A * B)).full := by
  rw [W.η.ob_mulT]
  exact Ob.cross_full_left _ hy

theorem cyl_full_right (hx : X ≤ (W.η.ob A).full) (B : W.C.Ob) :
    W.cyl A B X (W.η.ob B).full = (W.η.ob (A * B)).full := by
  rw [W.η.ob_mulT]
  exact Ob.cross_full_right hx _

theorem cyl_comm (h : A.Apart B) (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob B).full) :
    W.cyl A B X Y = W.cyl B A Y X :=
  (W.η.apart_obT h).cross_comm hx hy

end Generic

section Integral
variable {S T U V : W.C.Cut}

/-- Cross of saturated cuts is saturated. -/
@[wt] theorem Saturated.cross (hU : W.Saturated A U) (hV : W.Saturated B V) :
    W.Saturated (A * B) (A.cross B U V) := by
  have ker := (hU.bundle.mul hV.bundle).saturated_ker
    (show A.proj U * B.proj V :ₒ A * B ⟶ A.quot U * B.quot V by wt)
  rwa [(A.epi_proj U).ker_mul (B.epi_proj V), Ob.src_proj, Ob.src_proj,
       Ob.ker_proj hU.le, Ob.ker_proj hV.le] at ker

theorem Saturated.cross_inf_rectangle
    (hS : W.Saturated A S) (hT : W.Saturated B T) (hu : U ≤ S) (hv : V ≤ T) :
    A.cross B U V ⊓ (S * T) = U * T ⊔ S * V := by
  rw [Ob.cross, ← hS.exchange hT.le, ← inf_assoc,
      sup_inf_assoc_of_le _ (mul_le_mul_left hu _),
      inf_comm (A.full * V), hS.exchange (hv.trans hT.le),
      inf_comm, ← inf_sup_assoc_of_le _ (mul_le_mul' hS.le hv),
      inf_comm, hT.exchange' (hu.trans hS.le)]

theorem Saturated.bend
    (hU : W.Saturated A U) (hS : W.Saturated A S) (hu : U ≤ S)
    (hV : W.Saturated B V) (hT : W.Saturated B T) (hv : V ≤ T)
    (a : W.Bundle A) (b : W.Bundle B) :
    W.Saturated (A * B) (U * T ⊔ S * V) :=
  hS.cross_inf_rectangle hT hu hv ▸ (hU.cross hV).inf (hS.mul hT a b)

theorem Saturated.inf_bend (hU : W.Saturated A U)
    (hu : U ≤ S) (hS : S ≤ A.full) (hv : V ≤ T) (hT : T ≤ B.full) :
    U * T ⊓ S * V = U * V := by
  apply le_antisymm
  · exact (inf_le_inf (mul_le_mul_right hT _) (mul_le_mul_left hS _)).trans
      (hU.exchange (hv.trans hT)).le
  · exact le_inf (mul_le_mul_right hv _) (mul_le_mul_left hu _)

end Integral

variable [W.Strict] {X Y S T : W.G.Cut}

@[wt] theorem cyl_le (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob B).full) :
    W.cyl A B X Y ≤ (W.η.ob (A * B)).full := by
  rw [W.η.ob_mulT]
  exact Ob.cross_le_full hx hy

@[wt] theorem Host.cyl (hx : W.Host A X) (hy : W.Host B Y) :
    W.Host (A * B) (W.cyl A B X Y) :=
  ⟨hx.bundle.mul hy.bundle, cyl_le hx.le hy.le⟩

namespace Reg

@[wt] theorem cyl (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.Reg (A * B) (W.cyl A B X Y) :=
  (hx.mul hy.bundle.reg_full).sup (hx.bundle.reg_full.mul hy)

theorem sat_bend (hx : W.Reg A X) (hS : W.Reg A S) (hu : X ≤ S)
    (hy : W.Reg B Y) (hT : W.Reg B T) (hv : Y ≤ T) :
    W.sat (A * B) (X * T ⊔ S * Y) =
      W.sat A X * W.sat B T ⊔ W.sat A S * W.sat B Y := by
  apply (hx.saturated.bend hS.saturated (hx.sat_mono hS hu)
      hy.saturated hT.saturated (hy.sat_mono hT hv) hx.bundle hy.bundle).sat_eq
  rw [W.η.cut_sup, hx.eta_mul_sat hT, hS.eta_mul_sat hy]

theorem deg_bend (hx : W.Reg A X) (hS : W.Reg A S) (hu : X ≤ S)
    (hy : W.Reg B Y) (hT : W.Reg B T) (hv : Y ≤ T) :
    W.deg (A * B) (X * T ⊔ S * Y) =
      W.deg (A * B) (X * T) + W.deg (A * B) (S * Y) - W.deg (A * B) (X * Y) := by
  unfold deg
  rw [hx.sat_bend hS hu hy hT hv, hx.sat_mul hT, hS.sat_mul hy, hx.sat_mul hy,
      eq_sub_iff_add_eq, add_comm]
  rw [← hx.saturated.inf_bend (hx.sat_mono hS hu) hS.saturated.le
      (hy.sat_mono hT hv) hT.saturated.le]
  exact W.charge.val ..

theorem sat_cyl (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.sat (A * B) (W.cyl A B X Y) = A.cross B (W.sat A X) (W.sat B Y) := by
  rw [Coh.cyl, Ob.cross, hx.sat_bend hx.bundle.reg_full hx.le hy hy.bundle.reg_full hy.le,
      W.sat_full, W.sat_full, Ob.cross]

theorem deg_cyl (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.deg (A * B) (W.cyl A B X Y) =
      W.deg A X * (W.r B - len Y) + (W.r A - len X) * W.deg B Y
      + W.d A * len Y + len X * W.d B := by
  rw [Coh.cyl, Ob.cross, hx.deg_bend hx.bundle.reg_full hx.le hy hy.bundle.reg_full hy.le,
      hx.deg_mul_full hy.bundle, hy.deg_full_mul hx.bundle, hx.deg_mul hy]
  ring

end Reg

end OAI.NumberTheory.BSD.RADCOM.Coh
