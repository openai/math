module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.DescSym
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-!
# Linearity, tensors and tags for the ultraproduct map
-/

public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable {D : ι → Sheet} [∀ i, (D i).Length] (F : ∀ i, (C i).Map (D i))
variable [∀ i, (F i).Total] [∀ i, (F i).PP] [Uniform U F]

section
variable [Small.{1} ι] [UPTheory]
variable [∀ i, (C i).Reg] [∀ i, (D i).Reg]

variable {K : Type*} [Field K] [∀ i, (C i).Linear K] [∀ i, (D i).Linear K]

instance [∀ i, (F i).Linear K] : (map U F).Linear K where
  sca x _ a := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    rw [← arr_sca hx, map_arr F (hx.sca a), map_ob F hx, ← arr_sca (hx.ob F)]
    exact arr_congr (.of_forall fun _ => Map.Linear.sca _ (Map.dom_all ..) a)

end

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [∀ i, (D i).Tensor] [∀ i, (D i).Rectangle] [∀ i, (D i).ProductLength]

section
variable [Small.{1} ι] [UPTheory]
variable [∀ i, (C i).Reg] [∀ i, (D i).Reg]
variable [∀ i, (C i).Tag] [∀ i, (D i).Tag]

instance [∀ i, (F i).StrictTag] : (map U F).StrictTag where
  enter x r _ := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    rw [← arr_enter hx, map_arr F (hx.enter r), map_ob F hx, ← arr_enter (hx.ob F)]
    exact arr_congr (.of_forall fun _ => Map.StrictTag.enter _ r (Map.dom_all ..))

end

variable [∀ i, (F i).Sym]

theorem fits_unit : FitsArr U (fun i => (F i).unit) :=
  .of_on (fits_one.ob F) fits_one (.of_forall fun _ => Map.unit_on _)

theorem fits_split (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (F i).split (X i) (Y i)) :=
  .of_on ((hx.mul hy).ob F) ((hx.ob F).mul (hy.ob F)) (.of_forall fun _ => Map.split_on ..)

variable [Small.{1} ι] [UPTheory]
variable [∀ i, (D i).Reg]

instance : (mapPre U F).Sym where
  unit := arr U (fun i => (F i).unit)
  split X Y := arr U (fun i => (F i).split (X i) (Y i))
  unit_on := by
    rw [← ob_one (C := D) (U := U)]
    exact arr_on (.of_forall fun _ => Map.unit_on _)
  split_on hx hy := by
    simp only [mapPre]
    rw [← ob_mul (hx.ob F) (hy.ob F)]
    exact arr_on (.of_forall fun _ => Map.split_on ..)
  unit_iso := arr_iso (fits_unit F) (.of_forall fun _ => Map.iso_unit _)
  split_iso hx hy := arr_iso (fits_split F hx hy)
    (.of_forall fun _ => Map.iso_split _ (Map.dom_all ..) (Map.dom_all ..))
  split_one_mul hx := by
    simp only [mapPre]
    rw [← arr_id (hx.ob F), ← arr_mul (fits_unit F) (hx.ob F).id,
      ← arr_comp ((fits_unit F).mul (hx.ob F).id) (fits_split F fits_one hx)]
    exact arr_congr (.of_forall fun _ => Map.split_one_mul _ (Map.dom_all ..))
  split_mul_one hx := by
    simp only [mapPre]
    rw [← arr_id (hx.ob F), ← arr_mul (hx.ob F).id (fits_unit F),
      ← arr_comp ((hx.ob F).id.mul (fits_unit F)) (fits_split F hx fits_one)]
    exact arr_congr (.of_forall fun _ => Map.split_mul_one _ (Map.dom_all ..))
  split_assoc hx hy hz := by
    simp only [mapPre]
    rw [← arr_id (hx.ob F), ← arr_id (hz.ob F),
      ← arr_mul (fits_split F hx hy) (hz.ob F).id,
      ← arr_mul (hx.ob F).id (fits_split F hy hz),
      ← arr_comp ((fits_split F hx hy).mul (hz.ob F).id) (fits_split F (hx.mul hy) hz),
      ← arr_comp ((hx.ob F).id.mul (fits_split F hy hz)) (fits_split F hx (hy.mul hz))]
    exact arr_congr (.of_forall fun _ => Map.split_assoc _
      (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..))
  natural hf hg := by
    simp only [mapPre]
    rw [← arr_mul (hf.arr F) (hg.arr F),
      ← arr_comp ((hf.arr F).mul (hg.arr F)) (fits_split F hf.src hg.src),
      ← arr_comp (fits_split F hf.tgt hg.tgt) ((hf.mul hg).arr F)]
    exact arr_congr (.of_forall fun _ => Map.split_nat _
      (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..))
  swap hx hy := by
    simp only [mapPre]
    rw [← arr_swap (hx.ob F) (hy.ob F),
      ← arr_comp ((hx.ob F).swap (hy.ob F)) (fits_split F hx hy),
      ← arr_comp (fits_split F hy hx) ((hx.swap hy).arr F)]
    exact arr_congr (.of_forall fun _ => Map.split_swap _ (Map.dom_all ..) (Map.dom_all ..))

variable [∀ i, (C i).Reg]

instance : (map U F).Sym := (mapPre U F).descSym

theorem map_unit : (map U F).unit = arr U (fun i => (F i).unit) :=
  (mapPre U F).desc_unit

theorem map_split (hx : Fits U X) (hy : Fits U Y) :
    (map U F).split (ob U X) (ob U Y) = arr U (fun i => (F i).split (X i) (Y i)) :=
  (mapPre U F).desc_split hx hy

instance [∀ i, (F i).StrictMul] : (map U F).StrictMul where
  unit_one := by
    rw [map_unit]
    simp only [Map.StrictMul.unit_one]
    exact arr_one ..
  split_id x y _ _ := by
    obtain ⟨X,hx,rfl⟩ := ob_lift x
    obtain ⟨Y,hy,rfl⟩ := ob_lift y
    rw [map_split F hx hy, map_ob F hx, map_ob F hy, ← ob_mul (hx.ob F) (hy.ob F),
      ← arr_id ((hx.ob F).mul (hy.ob F))]
    exact arr_congr (.of_forall fun _ => Map.StrictMul.split_id _ _ (Map.dom_all ..) (Map.dom_all ..))

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
