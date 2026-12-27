module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cargo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Long
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Freight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankApproxBan

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.LongAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Axle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Crate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Atlas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Listen

/-!
# All-degree estimates for the long-window recurrence

Use Listen for the long relay expression at each corner.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Original

open _root_.CategoryTheory CategoryTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P4 OpenPort Rope Wide Long Invariant Windows P3.Vol

attribute [local irreducible] Script.blocks

/-! ### The ambient pivot -/

section

variable {C : Context} {J L : Type} [Finite J] [Finite L]
variable {X : J → EntCat (InkCat C)} {Y : L → EntCat (InkCat C)}

theorem u_part (W : (DCat.sum X).obj ⟶ (DCat.sum Y).obj) (i j) :
    (InkCat.entU C).map ((DCat.sum X).ι i ≫ W ≫ (DCat.sum Y).π j) =
      (DCat.sum (fun k => (InkCat.entU C).obj (X k))).ι i ≫
      (InkCat.entU C).map W ≫
      (DCat.sum (fun k => (InkCat.entU C).obj (Y k))).π j := by
  refine MatSystem.hom_ext (Mat.ext fun a b => ?_)
  rw [WSys.Preserves.map_mat, Mat.map_apply,
    MatSystem.mat_comp, Mat.inj_comp_apply, MatSystem.mat_comp, Mat.comp_proj_apply,
    MatSystem.mat_comp, Mat.inj_comp_apply, MatSystem.mat_comp]
  exact (Mat.comp_proj_apply (X := fun k => ((InkCat.entU C).obj (Y k)).seq)
    ((InkCat.entU C).map W).mat j a _).symm

theorem u_proj {Z : EntCat (InkCat C)} (W : Z ⟶ (DCat.sum Y).obj) (j) :
    (InkCat.entU C).map (W ≫ (DCat.sum Y).π j) =
      (InkCat.entU C).map W ≫
      (DCat.sum (fun k => (InkCat.entU C).obj (Y k))).π j := by
  refine MatSystem.hom_ext (Mat.ext fun a b => ?_)
  rw [WSys.Preserves.map_mat, Mat.map_apply,
    MatSystem.mat_comp, Mat.comp_proj_apply, MatSystem.mat_comp]
  exact (Mat.comp_proj_apply (X := fun k => ((InkCat.entU C).obj (Y k)).seq)
    ((InkCat.entU C).map W).mat j a _).symm

end

section

variable (B : Basin) (d : Port) (U : Entries d.S)

variable (n : ℤ)

/-- The full shift on ambient lanes. -/
def ambient : (whole B d U n).obj ⟶ (whole B d U n).obj :=
  (InkCat.entU _).map (cargoShift B d U n)

lemma corner (i j : Center n) :
    (whole B d U n).ι i ≫ ambient B d U n ≫ (whole B d U n).π j =
      (beam _).map ((InkPM.ambient _).map (rawPM B d U n i j)) :=
  (u_part (cargoShift B d U n) i j).symm.trans
    (congrArg (InkCat.entU _).map (cargo_corner B d U n i j))

lemma fixed (j : Center n) :
    ambient B d U n ≫ (whole B d U n).π j ≫
        (beam _).map (((d.fleet B).sys U).residual 0 n j) =
      ambient B d U n ≫ (whole B d U n).π j := by
  have eq : (beam _).map (((d.fleet B).sys U).residual 0 n j) =
      (InkCat.entU _).map ((InkPM.lamp _).map
        ((InkPM.sys (d.fleet B) U).residual 0 n j)) :=
    congrArg (beam _).map
      ((InkPM.sys (d.fleet B) U).map_residual (InkPM.ambient _) 0 n j).symm
  have e : (InkCat.entU _).map (cargoShift B d U n ≫ (Invariant.hold B d U n).π j) =
      ambient B d U n ≫ (whole B d U n).π j :=
    u_proj (cargoShift B d U n) j
  have f := cargo_image B d U n j
  rw [← Category.assoc] at f ⊢
  have g := congrArg (InkCat.entU _).map f
  rw [Functor.map_comp] at g
  exact ((congrArg₂ CategoryStruct.comp e eq.symm).symm.trans g).trans e

end

/-! ### Joint rank -/

section

variable {I : Type*} {B : Basin} (d : I → Datum B) {Y : Primary}
    (p : I → Ports Y) (n : I → ℤ)

public theorem longY_freight :
    Freight (fun i => (p i).val.T) (fun i => |(n i : ℝ)|)
      (fun i => ((longY (d i) (p i).val).obj (p i).entry).blocks.p (n i) - 𝟙 _) := by
  have fam : Freight (fun i => (p i).val.T) (fun i => |(n i : ℝ)|)
      (fun i => (InkCat.entMinors (d i)).map
        (cargoShift B (p i).val (p i).entry (n i))) :=
    Freight.minor (fun i => (InkCat.entFlags (d i)).map (cargoShift B _ _ _))
      ((whole_freight B (Prod.fst (α := Ports Y)) Prod.snd
        (fun i => ambient B _ _ _) (fun i => fixed B _ _ _)).reindex (fun i => (p i, n i)))
  have eq : @longYAdd B = fun d p => pairAdd (cargo B p) (InkCat.entMinors d) :=
    funext fun d => funext fun p => longYAdd_eq d p
  unfold longY
  rw [eq]
  conv at fam =>
    enter [3,i]
    rw [cargoShift,Functor.map_sub,CategoryTheory.Functor.map_id]
  exact fam

end

/-! ### Taylor price -/

section

lemma hold_nonneg (B : Basin) (d : Port) (U : Entries d.S) (n : ℤ) (j : Center n) :
    (hold B d U j).seq.toShape.Nonneg :=
  (modal B d U j).Y_nonneg

variable {I : Type} (B : Basin) {Y : Primary} (p : I → Ports Y) (n : I → ℤ)

lemma whirr (x y : ∀ i, Center (n i)) :
    Wavelet (size p n) (small p n) (fun i => 0.08 * T p i) (fun i => 2 * T p i) 1
      (fun i => ((beam _).map ((InkPM.ambient _).map
        (rawPM B (p i).val (p i).entry (n i) (x i) (y i)))).mat) := by
  have r := rigged p n
  exact (Listen.pmY (d := fun i => (p i).val) (n := n) B r.slow r.fast (st p n) r.lane
    (fun i => (p i).property)).whole x y zero_lt_one

abbrev shift := fun i => ambient B (p i).val (p i).entry (n i)

lemma rates :
    ∃ K, (∀ i, 1 ≤ K i) ∧ ExpLin (small p n) K ∧
      Prices (T p) (size p n) K (tare (T p)) (shift B p n) := by
  let J := Σ i, Center (n i) × Center (n i)
  refine Prices.exists_sum (Prices.of_wavelet ?_
    ((small_lin p n).poly.comp Sigma.fst)
    (fun _ => hold_nonneg B _ _ _ _) (fun q => (p q.1).val.pos.le)
    (fun _ => add_le_add le_rfl (by norm_num)))
  refine (whirr B (p ∘ Sigma.fst) (n ∘ Sigma.fst)
    (fun q : J => q.2.1) (fun q => q.2.2)).congr ?_
  exact fun q => congrArg MatSystem.Hom.mat (corner B _ _ _ _ _).symm

lemma seat : Nonempty (Coach Ban.rank (T p) (N n) (shift B p n)) := by
  obtain ⟨K,one,b,r⟩ := rates B p n
  exact ⟨⟨K, ⟨fun i => le_trans (by norm_num) (p i).val.large, one,
    fun i x => hold_nonneg B _ _ _ x.1 x.2,
    whole_caliber B p n, r⟩, fun _ => abs_nonneg _, b⟩⟩

end

/-- Coarse estimates for the original perturbations on ambient lanes. -/
public theorem cargo_coach {I : Type*} (B : Basin) {Y : Primary} (p : I → Ports Y) (n : I → ℤ) :
    Nonempty (Coach Ban.rank (fun i => (p i).val.T) (fun i => |(n i : ℝ)|)
      (fun i => (InkCat.entU _).map (cargoShift B (p i).val (p i).entry (n i)))) :=
  ⟨(seat B (Prod.fst (α := Ports Y)) Prod.snd).some.reindex (fun i => (p i,n i))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Original
