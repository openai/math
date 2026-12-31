module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Coat
public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueBasic
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room
public import OAI.NumberTheory.Langlands.AbelRat
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Sb.SbTensorLength
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Thermal representation of a measured arithmetic category
-/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open CategoryTheory.Langlands

open Price
open scoped Ac

variable (C : Ac.{0}) [Tensor C] [Abel C] [Measured C]
  [QLinear C] [TensorMeasured C]

abbrev arithmetic : Venue (o k) where
  ac := C
  scale a f := toQ (a : k) • f
  scale_add := fun _ _ _ => smul_add ..
  add_scale := by simp [add_smul]
  mul_scale := by simp [mul_smul]
  one_scale := by simp
  scale_seq := fun _ _ _ => Mor.qsmul_seq ..
  seq_scale := fun _ _ _ => Mor.seq_qsmul ..
  scale_tMap a f g := by exact map_rat_smul (tMapRight _ _ g) _ _
  tMap_scale a f g := by exact map_rat_smul (tMapLeft f _ _) _ _

def arithmeticRank : Rank C where
  val f := ⟨(len C).rk f, (len C).rk_nonneg f⟩
  zero _ _ := by exact NNReal.eq ((len C).rk_zero ..)
  seq_left _ _ := by exact (len C).rk_seq_le_left ..
  seq_right _ _ := by exact (len C).rk_seq_le_right ..
  block _ _ := by exact NNReal.eq ((len C).rk_map ..)
  unit := by exact NNReal.eq (((len C).rk_aid _).trans (len_tUnit C))
  mul f g := NNReal.eq (by
    change (len C).rk _ = (len C).rk f * (len C).rk g
    rw [Length.rk, Mor.range_tensor, Sb.len_sb_tensor]
    rfl)

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
