module

public import OAI.CategoryTheory.Langlands.MC.Tablet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Lease
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Mist

/-!
# CineCut intervals on Mist
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open CategoryTheory.Langlands

open Filter Topology BT
open LatticeModifications EN Lab
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {R : KitRep K (FB C)}
variable {I J : Type} {U : Ultrafilter I} {V : Ultrafilter J}
variable {A B : Lab K} {d e : ℝ}


namespace CineCut
open Mist

def frame (U : Ultrafilter I) (X : CineCut R I A d) : Mist U (R.space A) :=
  drop U (fun i => MC.tablet (X i))

variable (U) (hd : 0 < d) (X Y : CineCut R I A d)
include hd

lemma rep : (mist U _).Strong (fun i => MC.tablet (X i)) (X.frame U) := by
  have mem (i) := MC.tablet_mem hd.le (X i)
  have bd : BT.Bounded U (fun i => MC.tablet (X i)) :=
    ⟨_, Eventually.of_forall fun i => BTMetric.dist_le_of_mem_Icc (mem i)
      ⟨le_rfl, le_shift _ hd.le⟩⟩
  have z := Limit.Strong.zero (mist U (R.space A))
  exact z.between (z.shift d) (rep_drop bd) (Eventually.of_forall fun i =>
    ⟨inf_le_left.trans (mem i).1, (mem i).2.trans le_sup_right⟩)

lemma size_frame : X.size U = rk (X.frame U) - rk (0 : Mist U (R.space A)) := by
  refine Tendsto.limUnder_eq ?_
  convert ((mist U _).tendsto_rk (X.rep U hd).rep).sub
    ((mist U _).tendsto_rk (mist U _).rep_zero) using 1
  ext i
  rw [MC.tablet_rk hd.le]
  ring

lemma loss_frame : X.loss U Y = gap (X.frame U) (Y.frame U) := by
  apply Tendsto.limUnder_eq
  simpa only [MC.tablet_gap hd.le] using (X.rep U hd).rep.tendsto_gap (Y.rep U hd).rep

lemma cost_frame : X.cost U Y = rdist (X.frame U) (Y.frame U) := by
  rw [cost, loss_frame U hd, loss_frame U hd]
  rfl

lemma agree {q : Mist U (R.space A)}
    {x : I → R.space A} (rep : (mist U _).Strong x q)
    (h : ∀ i, MC.tablet (X i) = x i) : X.frame U = q :=
  ((X.rep U hd).congr (Eventually.of_forall h)).rep.unique rep.rep

lemma frame_sup : frame U (X ⊔ Y) = frame U X ⊔ frame U Y :=
  agree U hd _ ((X.rep U hd).sup (Y.rep U hd)) (fun _ => MC.tablet_sup hd.le ..)

lemma frame_inf : frame U (X ⊓ Y) = frame U X ⊓ frame U Y :=
  agree U hd _ ((X.rep U hd).inf (Y.rep U hd)) (fun _ => MC.tablet_inf hd.le ..)

lemma frame_still (S : Sb (win d (R.wire A))) :
    frame U (still I S) = fog U (MC.tablet S) :=
  agree U hd _ (fog_spec ..) (fun _ => rfl)

lemma frame_lower (h : d ≤ e) : frame U (X.lower h) = frame U X :=
  agree U (hd.trans_le h) _ (X.rep U hd) (fun _ => MC.tablet_up hd.le h _)

lemma frame_raise (h : d ≤ e) : frame U (X.raise h) = shift (frame U X) (e-d) :=
  agree U (hd.trans_le h) _ ((X.rep U hd).shift _) (fun _ => MC.tablet_raise h _)

lemma frame_mem : frame U X ∈ Set.Icc 0 (shift 0 d) := by
  have r := X.rep U hd
  have z := Limit.Strong.zero (mist U (R.space A))
  constructor
  · rw [← sup_eq_right]
    exact ((z.sup r).congr (Eventually.of_forall fun i =>
      sup_eq_right.mpr (MC.tablet_mem hd.le (X i)).1)).rep.unique r.rep
  · rw [← inf_eq_left]
    exact ((r.inf (z.shift d)).congr (Eventually.of_forall fun i =>
      inf_eq_left.mpr (MC.tablet_mem hd.le (X i)).2)).rep.unique r.rep

variable {U}

lemma exists_frame {p : Mist U (R.space A)} (hp : p ∈ Set.Icc 0 (shift 0 d)) :
    ∃ X : CineCut R I A d, frame U X = p := by
  let z := Limit.Strong.zero (mist U (R.space A))
  have s := (z.sup (dew_spec p)).inf (z.shift d)
  rw [sup_eq_right.mpr hp.1, inf_eq_left.mpr hp.2] at s
  choose S hS using fun i => MC.tablet_exists hd.le (x := (0 ⊔ dew p i) ⊓ shift 0 d)
    ⟨le_inf le_sup_left (le_shift _ hd.le), inf_le_right⟩
  exact ⟨S,agree U hd S s hS⟩

end CineCut
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
