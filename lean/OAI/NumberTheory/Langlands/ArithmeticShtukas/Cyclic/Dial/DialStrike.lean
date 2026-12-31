module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Diag.Surge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial.DialLoop
public import OAI.NumberTheory.Langlands.AG.Cancel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Diag.Pinpoints
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-!
# Local coordinates ⇒ dial multiplicity one
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial

open Langlands

open _root_.CategoryTheory Langlands.AG Space

open Langlands.LatticeModifications Diag

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {θ : Equiv.Perm E} (d : Dial p k n E θ)

abbrev axle := fixed d.spin

/-- Local power coordinates at this fixed point. -/
def Basin (y : pt k ⟶ d.axle) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (s : ι → ι) (j : Bay p k ι ⟶ d.W), OpenImm j ∧
    j ≫ d.spin = surge p k s ≫ j ∧ y ≫ incl d.spin = origin p k ι ≫ j

instance [Finite E] : IsPerfect p d.W :=
  letI := perfectPt p k
  d.pathPB.isPerfect p

variable [ChowBM k] [Biv (Space k)] [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

lemma properW : BProper (toPt d.W) :=
  (chain.src_proper ..).base d.pathPB

variable [BMLaws (Space k)]

lemma rep_axle : BRep (toPt d.axle) :=
  ((ds_rep d.properW.rep).base (fixedPB d.spin)).comp d.properW.rep

lemma axle_point_proper [ProperCancel (Space k)] (y : pt k ⟶ d.axle) : BProper y :=
  BProper.of_comp (BProper.id _) d.rep_axle

variable [Finite E] [Orientation k] [FlatBasic k] [AffineHomotopyAPI k] [ChowModelAPI k]

lemma hit_basin (y : pt k ⟶ d.axle) (hy : d.Basin y) :
    BFlat y 0 ∧ d.hit.thenAs (flatOp y) (show y ≫ toPt _ = 𝟙 _ from rfl) = Op.unit _ := by
  classical
  obtain ⟨ι,_,s,j,o,e,f⟩ := hy
  let := Fintype.ofFinite ι
  obtain ⟨w,h,h'⟩ := wave_exists p k s j o _ e
  exact multiplicity d.omegaDial d.diagCut w d.properW.rep d.then_diagCut d.spin y f
    _ _ (pull_mark ..) h h'

theorem strike [IsAlgClosed k] [OpDetectAPI k] [ProperCancel (Space k)]
    {ι : Type} [Fintype ι] (x : ι → (pt k ⟶ d.axle)) (h : Function.Bijective x)
    (b : ∀ i, d.Basin (x i)) :
    d.hit = ∑ i, (Op.unit _).post (x i) rfl :=
  pinpoint_op _ h (fun _ => d.axle_point_proper _) (fun i => (d.hit_basin _ (b i)).1)
    d.hit d.rep_axle (fun i => (d.hit_basin _ (b i)).2)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
