module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Upgrade
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Install
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Execute
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Amplify
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Reduce
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Label
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Complete
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Splitting theorem: combining ingredients
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

universe u

variable [UPTheory] [UpgradeTask] [InstallTask.{u}] [ExecuteTask.{u}] [AmplifyTask.{u}]
  [ReduceTask]

private theorem split_equiv
    (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
    {ι : Type u} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U]
    (D : Sheet) [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
    (F : (UP U (fun _ => C)).Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]
    [C.FullScale] [C.Sat] [Splitting C] (char : ℚ →+* (1 : C.Ob).End) :
    RepSplitting D := by
  obtain ⟨tail, epiLift, exactComm⟩ := UpgradeTask.upgrade C char
  apply ReduceTask.reduce
  intro K _ _ _ _ _ _ bi align X₀ hX L hL
  obtain ⟨X, rfl⟩ := Map.UPLink.tgt_surjective (F := F) X₀
  obtain ⟨S, A, H, hS, hA, hH, T, hT, lim⟩ :=
    InstallTask.install C U D F char epiLift exactComm K bi X hX L hL
  obtain ⟨hLS, descend⟩ := AmplifyTask.amplify C U D F K _ _ hX hS L hL
  apply descend
  have hXS : 0 < (X.tgt * S.tgt).rk := by rw [Ob.rk_mul]; exact mul_pos hX hS
  obtain ⟨hLB, descend⟩ := AmplifyTask.amplify C U D F K _ _ hXS hA _ hLS
  apply descend
  have hB : 0 < (X.tgt * S.tgt * A.tgt).rk := by rw [Ob.rk_mul]; exact mul_pos hXS hA
  rw [Slot.ampTest, Slot.comp_lab] at lim
  exact ExecuteTask.execute C U D F tail K align (X * S * A) H hB hH _ hLB T hT lim

public theorem theory : Theory.{u} where
  splitting := by
    intro C _ _ _ _ _ _ _ _ _ char _ _ U _
    exact split_equiv C U _ (UP U (fun _ => C)).idMap char

end OAI.NumberTheory.BSD.RADCOM.Split
