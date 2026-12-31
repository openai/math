module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Cam
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Camera toolkit. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ArithmeticIntersections Arith
open scoped Ac

variable {C D : Ac}

namespace Lens

private theorem separates {F : AF C D} {X Y : C} {X' Y' : D}
    (x : Lens F X X') (y : Lens F Y Y') (h : F.Faithful) :
    Function.Injective (x.send y) := by
  intro f g e
  apply h
  have a := congrArg (fun u => x.i.hom ≫ₐ u ≫ₐ y.i.inv) e
  simpa [send] using a

@[simp] theorem send_tensor [Tensor C] [Tensor D] {F : TFun C D}
    {X Y Z W : C} {X' Y' Z' W' : D} (x : Lens F.toAF X X') (y : Lens F.toAF Y Y')
    (z : Lens F.toAF Z Z') (w : Lens F.toAF W W') (f : Mor X Z) (g : Mor Y W) :
    (x.tensor y).send (z.tensor w) (f ⊗ₐ g) = x.send z f ⊗ₐ y.send w g := by
  change (x.i.inv ⊗ₐ y.i.inv ≫ₐ (F.mul _ _).hom) ≫ₐ F.map (f ⊗ₐ g) ≫ₐ (F.mul _ _).inv ≫ₐ
    z.i.hom ⊗ₐ w.i.hom = _
  rw [Mor.seq_assoc, ← Mor.seq_assoc (F.mul _ _).hom, ← F.mul_nat, Mor.seq_assoc,
    IsoA.hom_inv_seq, tMap_seq_tMap, tMap_seq_tMap]
  rfl

end Lens

namespace Cam

variable [Tensor C] {T : Arith} {g : TFun T.G C}
variable {X Y Z W : C} (x : Cam g X) (y : Cam g Y) (z : Cam g Z) (w : Cam g W)

@[simp] theorem send_aid : x.send x (aid _) = aid _ := by simp [send]

theorem send_seq (f : Mor x.obj y.obj) (h : Mor y.obj z.obj) :
    x.send z (f ≫ₐ h) = x.send y f ≫ₐ y.send z h := by
  rw [send, T.gen.map_seq, x.lens.send_seq y.lens]; rfl

@[simp] theorem send_add (f h : Mor x.obj y.obj) :
    x.send y (f+h) = x.send y f + x.send y h := by simp [send]

@[simp] theorem send_zero : x.send y 0 = 0 := by simp [send]

@[simp] theorem send_tensor (f : Mor x.obj z.obj) (h : Mor y.obj w.obj) :
    (x.tensor y).send (z.tensor w) (f ⊗ₐ h) = x.send z f ⊗ₐ y.send w h := by
  have a : T.gen.map (f ⊗ₐ h) = T.gen.map f ⊗ₐ T.gen.map h :=
    x.bundle.map_tensor y.bundle z.bundle w.bundle f h
  rw [send, a]
  exact Lens.send_tensor ..

@[simp] theorem send_lift (f : Mor x.obj y.obj) (h : Mor x.obj z.obj) :
    x.send (y.plus z) (bip.lift f h) = bip.lift (x.send y f) (x.send z h) := by
  have a : T.gen.map (bip.lift f h) = bip.lift (T.gen.map f) (T.gen.map h) :=
    x.bundle.map_lift y.bundle z.bundle f h
  rw [send, a]
  exact Lens.send_lift ..

@[simp] theorem send_desc (f : Mor y.obj x.obj) (h : Mor z.obj x.obj) :
    (y.plus z).send x (bip.desc f h) = bip.desc (y.send x f) (z.send x h) := by
  have a : T.gen.map (bip.desc f h) = bip.desc (T.gen.map f) (T.gen.map h) :=
    y.bundle.map_desc z.bundle x.bundle f h
  rw [send, a]
  exact Lens.send_desc ..

variable [Abel C] [Measured C] (tight : g.toAF.Scales 1)
include tight

theorem send_injective : Function.Injective (x.send y) :=
  fun _ _ e => T.faithful_gen (Lens.separates _ _ tight.faithful_one e)

theorem rank_eq : x.bundle.rank = len _ X := by
  rw [← (len C).iso x.lens.i, tight.len_mul, one_mul]; rfl

theorem cut_rk (K) : rk (x.lens.cut K) = rk K := by
  rw [Lens.cut, Sb.rk_eq, Sb.rk_eq, (len _).sb_push_monic x.lens.i.hom_monic,
    tight.sb_mul, one_mul]

theorem cut_injective : Function.Injective x.lens.cut :=
  Lens.cut_injective _ tight.faithful_one

end Cam
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
