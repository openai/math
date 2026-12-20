module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Theorem
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Outer
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Transport
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Service
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Service
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Service
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCatService
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Service
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Extract
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.VolumeCoupling
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Axes
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Agree
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Extend
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.ScaleBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PaddedMap
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Complete
import OAI.NumberTheory.BSD.RADCOM.MRP.CatalyticUP
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldTail

/-!
# Coupling: assembly

Working backwards through

* preparation and choice of axes,
* producing a world,
* producing grids,
* extraction,
* volume coupling,
* collapse.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

variable [UPTheory] {T : Tower} [T.Laws] {p : Pairs} {b : ℕ} {c : Color}

omit [UPTheory] in
private theorem exists_ul : ∃ U : Ultrafilter ℕ, FreeUl U :=
  ⟨Ultrafilter.of Filter.atTop, FreeUl.of_nat (Ultrafilter.of_le _)⟩

variable {C : Sheet} [C.Length] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength]
  [C.Biexact] [C.Linear KB] [C.Compatible KB]
variable {W : World T C} [W.Good]

variable [PairCollapse] [VolumeCoupling]

private theorem of_output [C.Complete] [C.HonestMeets]
    (scales : Scales C) (hp : p.Valid W.k W.pool)
    (hc : ∀ i ∈ W.pool, W.k i = true → color i = c)
    (ha : ∀ i ∈ p.axes b, color i = c) (hb : 2 ≤ b)
    (hstd : W.empty.IsStd p.pad true)
    (hout : GridOutput W.k p W.toPadGrid) :
    CanExtend T W.empty (p.axisSet false b) p.pad := by
  obtain ⟨U, _⟩ := exists_ul
  obtain ⟨_, _, _, h⟩ := VolumeCoupling.extract scales hp hc hout hb (FreeUl.le_atTop U)
  exact PairCollapse.collapse scales hp ha hstd h

variable [Iteration] [WorldTransport] [GridExtraction]

private theorem of_input [C.Ranked]
    (scales : Scales C) (hp : p.Valid W.k W.pool)
    (hc : ∀ i ∈ W.pool, W.k i = true → color i = c)
    (ha : ∀ i ∈ p.axes b, color i = c) (hb : 2 ≤ b)
    (hstd : W.empty.IsStd p.pad true)
    (hin : GridInput W.k p W.toPadGrid) :
    CanExtend T W.empty (p.axisSet false b) p.pad := by
  obtain ⟨U, _, hout⟩ := GridExtraction.extract hp (W.tail _ hp.pad_sub) hin
  let W' := W.transport (UP.diag U C)
  have : W'.Good := WorldTransport.good _ _ (UP.injective_diag_ob U)
  have hstd' : W'.empty.IsStd p.pad true :=
    hstd.map (UP.diag U C) (UP.injective_diag_ob U)
  apply CanExtend.of_up (V := U)
  exact of_output (W := W') (scales.map (UP.diag U C)) hp hc ha hb hstd' hout

variable [GridProduction] [InitialSeed]

private theorem of_world [C.Complete] [C.Catalytic]
    (scales : Scales C) (hp : p.Valid W.k W.pool)
    (hc : ∀ i ∈ W.pool, W.k i = true → color i = c)
    (ha : ∀ i ∈ p.axes b, color i = c) (hb : 2 ≤ b)
    (hbase : W.base.IsTwo W.k W.pool true)
    (htri : TensorTriangles W.empty W.k W.pool)
    (hperm : HasPerm C) :
    CanExtend T W.empty (p.axisSet false b) p.pad := by
  have warm := InitialSeed.warm (W := W) hperm hbase htri (p.work_subset _) hp.infinite
  obtain ⟨U, _⟩ := exists_ul
  have hin := GridProduction.produce scales hp warm U
  have hstd : W.empty.IsStd p.pad true := (hbase.isStd false).mono hp.pad_subset
  let W' := W.transport (UP.diag U C)
  have : W'.Good := WorldTransport.good _ _ (UP.injective_diag_ob U)
  have hstd' : W'.empty.IsStd p.pad true :=
    hstd.map (UP.diag U C) (UP.injective_diag_ob U)
  apply CanExtend.of_up (V := U)
  exact of_input (W := W') (scales.map (UP.diag U C)) hp hc ha hb hstd' hin

variable [WorldGeneration] [PermService]
variable {pool : Set ℕ} {k : Kinds} {D₀ : ℕ → ℕ}

private theorem of_two [C.Complete] [C.Catalytic]
    (scales : Scales C) (hsep : Sep.CatSep D₀ C)
    (hp : p.Valid k pool)
    (hc : ∀ i ∈ pool, k i = true → color i = c)
    (ha : ∀ i ∈ p.axes b, color i = c) (hb : 2 ≤ b)
    {P : Padded T C} (hbase : P.IsTwo k pool true)
    (htri : TensorTriangles P.toTensorWalls k pool) :
    CanExtend T P.toTensorWalls (p.axisSet false b) p.pad := by
  obtain ⟨Y, rfl, _⟩ := WorldGeneration.generate hbase hp.pool_infinite
  let := C.restrictLinear ℚ KB
  have hperm := PermService.hasPerm hsep
  exact of_world (W := ⟨Y,k,pool⟩) scales hp hc ha hb hbase htri hperm

variable [Preparation] [Sep.Transfer]

private theorem from_pairs [T.CouplingInput] [C.Ranked]
    (hsep : Sep.CatSep D₀ C)
    {Y : TensorWalls C} (hstd : Y.IsStd pool false) (htri : Y.Triangle pool)
    (hp : p.Valid k pool)
    (hc : ∀ i ∈ pool, k i = true → color i = c)
    (ha : ∀ i ∈ p.axes b, color i = c) (hb : 2 ≤ b) :
    CanExtend T Y (p.axisSet false b) p.pad := by
  obtain ⟨V, _, P, hbase, htri', hag⟩ := Preparation.prepare T hstd htri k hc
  have scales := (hbase.isStd true).scales (hp.pool_infinite true).nonempty
  have : (UPow V C).Catalytic := UP.catalytic scales.small
  have hsep' : Sep.CatSep D₀ (UPow V C) :=
    fun r hr => Sep.Transfer.map (UP.diag V C) ⟨C.restrictLinear ℚ KB⟩
      ⟨(UPow V C).restrictLinear ℚ KB⟩ (hsep r hr)
  exact ((of_two scales hsep' hp hc ha hb hbase htri').agree
    (hag.mono hp.pad_subset)).of_up

public theorem coupling : Coupling where
  extension := by
    intro T _ _ C _ _ _ _ _ _ _ _ _ _ _ _ hsep hstd htri _ _ _ hz hp hd hb hc hinf
    obtain ⟨_, _, hv, hc', ha, e, rfl⟩ := choosePairs hz hp hd hc hinf
    rw [← e]
    exact from_pairs (T := T) hsep hstd htri hv hc' ha hb

end OAI.NumberTheory.BSD.RADCOM.C05
