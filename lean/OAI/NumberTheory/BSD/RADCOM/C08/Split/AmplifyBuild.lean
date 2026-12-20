module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Amplify
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.VenueTask
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Descends
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Placed

/-!
# Passing descent to rank ultralimits
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Filter
open scoped Topology

private theorem spl_descent {C : Sheet} [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [Splitting C]
    {X Y : C.Ob} {A : C.Cut} (ha : A ≤ (X * Y).full) :
    ∃ B, B ≤ X.full ∧ dist A ((Slot.right X Y).cut B) * Y.rk ≤
      dist ((Slot.right (X * Y) Y).cut A) ((Slot.mid X Y Y).cut A) := by
  obtain ⟨B, hb, d⟩ := Splitting.descent ha
  refine ⟨B, hb, ?_⟩
  rwa [Slot.right_cut _ hb, Slot.mid, Slot.comp_cut, Slot.right_cut _ ha]

private theorem pass
    [UPTheory]
    (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U]
    (D : Sheet) [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
    (F : (UP U (fun _ => C)).Map D) [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]
    [Splitting C] :
    Descends D := by
  intro X Y hx hy a ha e
  obtain ⟨x, rfl⟩ := Map.UPLink.tgt_surjective (F := F) X
  obtain ⟨y, rfl⟩ := Map.UPLink.tgt_surjective (F := F) Y
  obtain ⟨A, all, hA⟩ := (x * y).cut_surj_all ha
  choose B typed d using fun i =>
    spl_descent (X := x.src i) (Y := y.src i) (all i)
  have hB := x.cut_self (.of_forall typed)
  have le := le_of_tendsto_of_tendsto'
    ((hA.dist ((Placed.right x y).cut hB)).mul y.rk)
    (((Placed.right (x * y) y).cut hA).dist ((Placed.mid x y y).cut hA)) d
  change _ ≤ dist ((Slot.right (x.tgt * y.tgt) y.tgt).cut a) _ at le
  rw [e, dist_self] at le
  exact ⟨x.cut B, (dist_le_zero.mp (nonpos_of_mul_nonpos_left le hy)).symm⟩

public theorem amplifyTask [UPTheory] [VenueTask] : AmplifyTask where
  amplify := by
    intro C _ _ _ _ _ _ ι _ U _ D _ _ _ _ _ _ F _ _ _ _ _ _
      K _ _ _ _ _ _ X S hx hs L h
    exact ⟨amp_cocycle hx hs h, fun ⟨_, hm⟩ => descend_split (pass C U D F) hx hs hm⟩

end OAI.NumberTheory.BSD.RADCOM.Split
