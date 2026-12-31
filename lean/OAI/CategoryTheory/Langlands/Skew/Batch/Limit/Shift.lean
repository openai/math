module

public import OAI.CategoryTheory.Langlands.Skew.Batch.Plan
public import OAI.NumberTheory.Langlands.ULPlan.Family
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub

/-!
# Shifts on the limit model
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew.Batch.Limit

open NumberTheory.Langlands

open Depths _root_.MeasureTheory Filter
open scoped Ac Topology

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : ∀ i, J i → Model} {B : Batch M} {U : UFrame I}
variable [Serre.Available.{0}]
variable (L : B.Limit U) (s : ∀ i j, Shift (M i j))

@[instance_reducible]
def stage (i) : AF (Stage M i) (Stage M i) :=
  AF.piMap (fun j => (s i j).F)

theorem stagePass : L.P.PassFamily L.P id (stage s) := by
  have ok (X : L.P.cat) : L.P.ok (fun i => stage s i (X.rep i)) :=
    (L.ok _).mpr (((L.ok _).mp (L.P.ok_rep X)).mono fun i e t =>
      ((s i e.1).profile e.2 (X.rep i e.1) t).le)
  refine ⟨fun X => ok (L.P.q X), Eventually.of_forall ?_, ?_⟩
  · intro i
    exact (L.P.eval_exact i).seq (AF.piMap_exact fun j => (s i j).eqv.exact)
  · intro X
    let x := L.P.q X
    let y := L.P.obj _ (ok x)
    change elen _ y = elen _ x
    rw [← L.P.ofReal_len, ← L.P.ofReal_len]
    refine congrArg _ (tendsto_nhds_unique_of_eventuallyEq
      (L.tendsto_mean y) (L.tendsto_mean x) (Eventually.of_forall fun i =>
        integral_congr_ae (Eventually.of_forall fun e =>
          (s i e.1).length e.2 (x.rep i e.1))))

@[instance_reducible]
def F : AF L.P.cat L.P.cat :=
  L.P.sendFamily L.P id (stage s) (L.stagePass s)

theorem F_map (X Y : L.P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (L.F s).map (L.P.map X Y f) =
      L.P.map _ _ (fun i => (stage s i).map (f i)) :=
  L.P.sendFamily_map L.P id (stage s) (L.stagePass s) X Y f

theorem F_mapPi (X Y : L.P.cat) (f : ∀ i j, Mor (X.rep i j) (Y.rep i j)) :
    (L.F s).map (L.P.mapPi X Y f) =
      L.P.mapPi _ _ (fun i j => (s i j).F.map (f i j)) :=
  L.F_map s X Y _

theorem F_exact : (L.F s).Exact :=
  L.P.send_exact L.P _ (L.stagePass s)

theorem F_subPi (X : L.P.cat) (S : ∀ i j, Sb (X.rep i j)) :
    (L.F s).sub (L.P.subPi X S) =
      L.P.subPi _ (fun i j => (s i j).F.sub (S i j)) := by
  rw [ULPlan.subPi, (L.F_exact s).sub_range, ULPlan.inclPi,
    L.F_mapPi, ← ULPlan.subPi_range]
  rfl

theorem F_equiv : (L.F s).IsEquiv := by
  have hf : (L.F s).Faithful := L.P.send_faithful L.P _ (L.stagePass s)
  refine ⟨hf.full_of_sub_surjective ?_, hf, ?_⟩
  · intro X T
    obtain ⟨t, rfl⟩ := L.P.subPi_surjective _ T
    choose d hd using fun i j =>
      (s i j).eqv.sub_surjective (X := X.rep i j) (t i j)
    exact ⟨L.P.subPi X d, (L.F_subPi s X d).trans (congrArg _ (funext fun i => funext (hd i)))⟩
  · intro Y
    choose x e using fun i j => (s i j).eqv.essSurj (Y.rep i j)
    have ok : L.P.ok (fun i => Ac.piObj (x i)) :=
      (L.ok _).mpr (((L.ok _).mp (L.P.ok_rep Y)).mono fun i q t =>
        (((s i q.1).profile q.2 (x i q.1) t).symm.trans
          (Length.profile_iso _ (e i q.1).some _)).le)
    exact ⟨L.P.obj _ ok, ⟨L.P.iso _ _ fun i => Ac.piIso fun j => (e i j).some⟩⟩

def swap (X Y : L.P.cat) :
    IsoA (L.F s X ⊗ₒ Y) (L.F s (X ⊗ₒ Y)) :=
  L.P.iso _ _ fun i => Ac.piIso fun j => (s i j).swap (X.rep i j) (Y.rep i j)

theorem swap_hom (X Y : L.P.cat) : (L.swap s X Y).hom =
    L.P.map _ _ (fun i => Ac.piMor fun j => ((s i j).swap (X.rep i j) (Y.rep i j)).hom) :=
  rfl

theorem swap_nat_map (X Y X' Y' : L.P.cat)
    (f : ∀ i, Mor (X.rep i) (X'.rep i)) (g : ∀ i, Mor (Y.rep i) (Y'.rep i)) :
    (L.F s).map (L.P.map X X' f) ⊗ₐ L.P.map Y Y' g ≫ₐ (L.swap s X' Y').hom =
      (L.swap s X Y).hom ≫ₐ (L.F s).map (L.P.map X X' f ⊗ₐ L.P.map Y Y' g) := by
  rw [swap_hom, swap_hom, F_map, ← ULPlan.map_tensor, ← ULPlan.map_tensor, F_map,
    ← ULPlan.map_seq, ← ULPlan.map_seq]
  exact L.P.map_congr _ _ fun i => Mor.pi_ext fun j =>
    (s i j).natural ((f i).coord j) ((g i).coord j)

theorem swap_natural {X Y X' Y' : L.P.cat} (f : Mor X X') (g : Mor Y Y') :
    (L.F s).map f ⊗ₐ g ≫ₐ (L.swap s X' Y').hom =
      (L.swap s X Y).hom ≫ₐ (L.F s).map (f ⊗ₐ g) := by
  obtain ⟨A,a,b,ia,ea⟩ := L.P.roof f
  obtain ⟨Z,c,d,ic,ec⟩ := L.P.roof g
  have e : ((L.F s).map (L.P.map A X a) ⊗ₐ L.P.map Z Y c).Epic := by
    rw [← wl_seq_wr]
    exact ((tLeft _).map_isIso ic).epic.seq
      ((tRight Y).map_isIso ((L.F s).map_isIso ia)).epic
  apply e.cancel.mp
  rw [← Mor.seq_assoc, tMap_seq_tMap, ← AF.map_seq, ea, ec]
  conv_rhs =>
    rw [← Mor.seq_assoc, swap_nat_map, Mor.seq_assoc, ← AF.map_seq, tMap_seq_tMap, ea, ec]
  exact L.swap_nat_map s A Z X' Y' b d

@[instance_reducible]
def shift : Shift L.N where
  F := L.F s
  eqv := L.F_equiv s
  length e X := tendsto_nhds_unique_of_eventuallyEq (L.tendsto_ev e (L.F s X)) (L.tendsto_ev e X)
    (Eventually.of_forall fun z => (s z.1 z.2.1).length z.2.2
      ((X : L.P.cat).rep z.1 z.2.1))
  swap := L.swap s
  natural := L.swap_natural s

theorem shift_F_rep (X : L.P.cat) (i) (j) :
    ((L.shift s).F X : L.P.cat).rep i j = (s i j).F (X.rep i j) := rfl

theorem shift_F_map (X Y : L.P.cat) (f : ∀ i j, Mor (X.rep i j) (Y.rep i j)) :
    (L.shift s).F.map (L.P.mapPi X Y f) =
      L.P.mapPi _ _ (fun i j => (s i j).F.map (f i j)) :=
  L.F_mapPi s X Y f

theorem shift_swap (X Y : L.P.cat) :
    ((L.shift s).swap X Y).hom =
      L.P.mapPi _ _ (fun i j => ((s i j).swap (X.rep i j) (Y.rep i j)).hom) :=
  rfl

end OAI.CategoryTheory.Langlands.Skew.Batch.Limit
