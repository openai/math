module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalFamily
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Stamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChartModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UIOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-!
# Diagonal extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}

namespace DiagonalFamily

variable {S T L E : Arith} {s : Map T L}
  (l : ALim U R s) (m : ∀ i, Map S (R i)) (h : ∀ i, (m i).Strong)

@[instance_reducible]
def stamp (m : ∀ i, Map S (R i)) : Stamp U R S.G where
  g i := (m i).gT
  exact i := (m i).exactG
  bound P := ⟨_,Filter.Eventually.of_forall fun i => ((m i).rank_eq P).le⟩

inductive Marks (l : ALim U R s) (m : ∀ i, Map S (R i)) :
    ∀ A : S.Bundle, ∀ B : ∀ i, (R i).Bundle,
      Raw l (fun i => (B i).gen) ((stamp m).F l A.gen) → Prop where
  | hit (A : S.Bundle) : Marks l m A (fun i => (m i).bundle A) ((stamp m).point l A.gen)

theorem unit_eq :
    (Raw.unit l).map ((stamp m).point l S.unit.gen)
      (fun i => (R i).unit.map ((m i).bundle S.unit) (m i).tc.unit.hom) =
      ((stamp m).F l).unit.hom := by
  simp_rw [TMap.unit_hom]
  exact (stamp m).unit l

theorem tensor_eq (A B : S.Bundle) :
    (((stamp m).point l A.gen).tensor ((stamp m).point l B.gen)).map
      ((stamp m).point l (A.tensor B).gen)
      (fun i => (((m i).bundle A).tensor ((m i).bundle B)).map ((m i).bundle (A.tensor B))
        ((m i).tc.mul A.obj B.obj).hom) =
      (((stamp m).F l).mul A.gen B.gen).hom := by
  simp_rw [TMap.mul_hom]
  exact (stamp m).tensor l _ _

@[instance_reducible]
def chart (l : ALim U R s) (m : ∀ i, Map S (R i)) (h : ∀ i, (m i).Strong) :
    Chart l ((stamp m).F l) where
  exact := (stamp m).exact_F l
  rank X := tendsto_nhds_unique ((stamp m).rank_F l X)
    (tendsto_const_nhds.congr (fun i => ((m i).rank_eq X).symm))
  calibrated := by
    obtain ⟨i⟩ := U.f.nonempty_of_neBot
    exact ⟨_,l.coherent_src i,m i,h i⟩
  mark := Marks l m
  cover A := ⟨_,_,.hit _⟩
  ui := by
    rintro A _ _ ⟨⟩
    obtain ⟨i⟩ := U.f.nonempty_of_neBot
    have := l.coherent_src i
    have a : UI U (R := fun _ => S) (fun _ => A) :=
      (UI.const U ((m i).bundle A)).congr (Filter.Eventually.of_forall fun _ =>
        ⟨((m i).rank_eq _).symm, ((m i).deg_eq _).symm, (funext (h i A [])).symm⟩)
    exact a.map m (Filter.Eventually.of_forall h)
  test := by
    rintro A _ _ ⟨⟩
    exact ⟨fun p i => (m i).g.sub p,(stamp m).cut l,
      fun J t => tendsto_const_nhds.congr (fun i => (h i A J t).symm)⟩
  unit := ⟨_,_,.hit _,fun i => (m i).tc.unit.hom,
    Filter.Eventually.of_forall (fun i => (m i).tc.unit.hom_isIso),unit_eq l m⟩

  bip := by
    intro A _ _ C₀ _ _ h k; cases h; cases k
    refine ⟨_,_,.hit _,fun i => ((m i).c.bipIso A.obj C₀.obj).inv,
      Filter.Eventually.of_forall (fun _ => IsoA.inv_isIso _),?_⟩
    simp_rw [AddMap.bundle_bipIso_inv]
    exact (stamp m).bip l _ _
  tensor := by
    intro A _ _ C₀ _ _ h k; cases h; cases k
    exact ⟨_,_,.hit _,fun i => ((m i).tc.mul A.obj C₀.obj).hom,
      Filter.Eventually.of_forall (fun _ => IsoA.hom_isIso _),tensor_eq l m A C₀⟩

variable {l m h} {p : Passage U R E}

def ofSignal (d : Chart.Signal (chart l m h) p) : DiagonalFamily p m d.m where
  strong := d.strong
  bridge A := d.bridge (.hit A)
  cut A X := d.cut (d.sends _) ((stamp m).cut l X)
  mor A B f := by
    apply d.mor (d.sends _) (d.sends _)
    simp_rw [AddMap.bundle_map]
    exact (stamp m).map l _
  tensor A B := d.align _ _ _ (d.tensorSent (d.sends (.hit A)) (d.sends (.hit B)))
    (d.sends _) _ (tensor_eq l m A B)
  unit := d.align _ _ _ d.unitSent (d.sends _) _ (unit_eq l m)

end DiagonalFamily

theorem diagonalFamilyAPI [LiftAPI] [TrimFactorAPI] : DiagonalFamilyAPI where
  wide l m h := by
    obtain ⟨d⟩ := Chart.exists_signal l.pass (DiagonalFamily.chart l m h) (Routes.id _ _)
    exact ⟨_,⟨DiagonalFamily.ofSignal d⟩⟩
  diag p m h := by
    obtain ⟨d⟩ := Chart.exists_signal p (DiagonalFamily.chart _ m h) (p.core.routes _)
    exact ⟨_,⟨DiagonalFamily.ofSignal d⟩⟩

namespace Diagonal

open DiagonalFamily

variable {S T L E : Arith} {s : Map T L} {l : ALim U (fun _ => S) s}
  {p : Passage U (fun _ => S) E}

local notation "ms" => (fun _ : I => Map.id S)

theorem marks (A : S.Bundle) :
    DiagonalFamily.Marks l ms A (fun _ => A) ((stamp ms).point l A.gen) := by
  let z (i : IsoA (S.η A.obj) A.gen) :=
    DiagonalFamily.Marks l ms A (fun _ => {A with iso := i}) ((stamp ms).point l A.gen)
  exact (congrArg z (Map.id_bundle_iso A)).mp (.hit A)

def ofSignal (d : Chart.Signal (chart l ms (fun _ => Map.id_strong _)) p) :
    Diagonal p d.m where
  strong := d.strong
  bridge A := d.bridge (marks A)
  cut A X := d.cut (d.sends _) <| by
    rw [← (stamp ms).cut]
    exact congrArg _ (funext (fun _ => (AF.id_sub X).symm))
  mor A B f := d.mor (d.sends _) (d.sends _) _ _ ((stamp ms).map l _)
  tensor A B := d.unique (d.sends _) <| by
    erw [Raw.eq_via _ _ _ ((stamp ms).tensor l _ _)]
    exact d.tensorSent (d.sends _) (d.sends _)
  unit := d.unique (d.sends _) <| by
    erw [Raw.eq_via _ _ _ ((stamp ms).unit l)]
    exact d.unitSent

end Diagonal

theorem diagonalAPI [LiftAPI] [TrimFactorAPI] : DiagonalAPI where
  wide l := by
    obtain ⟨d⟩ := Chart.exists_signal l.pass
      (DiagonalFamily.chart _ (fun _ => Map.id _) (fun _ => Map.id_strong _)) (Routes.id _ _)
    exact ⟨_,⟨Diagonal.ofSignal d⟩⟩
  diag p := by
    obtain ⟨d⟩ := Chart.exists_signal p
      (DiagonalFamily.chart _ (fun _ => Map.id _) (fun _ => Map.id_strong _)) (p.core.routes _)
    exact ⟨_,⟨Diagonal.ofSignal d⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
