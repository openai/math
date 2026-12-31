module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Brine
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.EN.DispAlg
import OAI.NumberTheory.Langlands.CapMetric
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Shear allowance
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

namespace Screen
variable (T : Screen B S) (o : Bool) (i : T.I)

/-- Straight wing cell. -/
def twig (t : ℝ) : T.Ruler i :=
  warm (T.chart i (T.bedPart o) 1) (-t)

def twigFee :=
  disp (T.tile i) (.id _) (T.chart i (T.bedPart o) 1) (T.tempCell i o 0)

def hang (x : T.W i (T.bedPart (!o))) (t : ℝ) : T.W i T.bed :=
  (T.wing o i).merge x (T.twig o i t)

def allowance (_T : Screen B S) :=
  let P : Cov.Point (Entries n ⊕ Entries n) := (1 : Cov.Point _).prod 1
  Real.sqrt (speed n) * dist (Cov.lower (1 : Matrix (Entries n) (Entries n) ℂ) • P) P

end Screen

namespace Venue.Good
variable {A : Venue T} (h : A.Good) (o : Bool)
include h

lemma shear_diff (x : T.W i T.bed) (t) :
    |A.brine o i x t - A.call o i x t| ≤
      disp (T.tile i) (T.tailFin o i) x (T.rule i o t) := by
  have : IsCone (T.view o i).X := (h.sound o i).cone
  let e := shear (T.tile i) (T.tailFin o i)
  have eg := (h.axis o i false A.p h.good).1
  let b := A.dose (A.honey i T.bed o)
  have eq (l) : A.dose (A.salt o i) l = Tone.pull e (b l) := by
    change Tone.single _ A.s.d =
      Tone.single (fun z => (A.honey i T.bed o).pour l (e z)) A.s.d
    refine congrArg (Tone.single · A.s.d) (funext fun z => ?_)
    change z.2 + (A.honey i T.bed o l z.1 + (T.tailFin o i z.1 : T.tile i)) =
      z.2 + (T.tailFin o i z.1 : T.tile i) + A.honey i T.bed o l z.1
    abel
  have r y : A.axis o i (A.dose (A.salt o i)) y = A.axis o i b (push e y) := by
    unfold axis
    refine congrArg (· / _) (integral_congr_ae (Eventually.of_forall fun z => ?_))
    dsimp only; rw [eq]
    exact eg.J_pull e y (h.dose (A.honey i T.bed o) _).good _
  unfold brine call gauge probe
  rw [r, ← sub_div, abs_div, abs_of_pos A.s.dpos, div_le_iff₀' A.s.dpos]
  exact h.speed _ _ _ _

lemma shear_hang (x t) :
    |A.brine o i (T.hang o i x t) t - A.call o i (T.hang o i x 0) t| ≤ T.twigFee o i := by
  have eq (s) : A.call o i (T.hang o i x s) t = A.call o i x t :=
    h.silent_gauge o (A.insert_silent (T.bedJoin o) i o) _ _ _
  rw [eq, ← eq t]
  refine (h.shear_diff ..).trans ?_
  rw [Screen.hang,Tack.merge, disp_push]
  let j := T.wing o i
  have e : (T.tailFin o i).comp j.gate.symm.toMap = (Map.id _).comp (.snd _ _) := by
    ext y : 1
    exact congrArg Prod.snd (j.gate.apply_symm_apply y)
  rw [e, disp_snd]
  exact disp_warm_le _ _ _ _ le_rfl

end Venue.Good

namespace Screen
variable (T : Screen B S) (o : Bool)
open scoped _root_.Matrix

private def duo : Stack (Blocks n T.top) (Entries n ⊕ Entries n) :=
  (T.bedPart o).stack.sum (T.metKit o).stack

private def unitPair (n : ℕ) : Cov.Point (Entries n ⊕ Entries n) :=
  (1 : Cov.Point _).prod 1

private lemma twigFee_eq (i : T.I) :
    let W := T.letter i
    let p := T.loom i (T.duo o) (unitPair n)
    T.twigFee o i = dist (push (Strip.shear (1 : Matrix (Entries n) _ W)) p) p := by
  dsimp only
  rw [duo,unitPair,(T.loom i).split,Strip.shear, push_trans,push_trans,
    push_symm_push,dist_push]
  have e : Strip.tug (1 : Matrix (Entries n) _ (T.letter i)) =
      shear (T.tile i) (.id _) := by
    ext x : 1
    change (x.1,x.2 + 1 *ᵥ x.1) = (x.1,x.2+x.1)
    rw [Matrix.one_mulVec]
  rw [e,twigFee,tempCell,ballQ_zero]; rfl

variable {T}

private theorem Running.paid (h : T.Running) :
    Binds T.U.f T.loom (T.bedPart o).stack (T.metKit o).stack (fun _ => 1) 1 := by
  have k := h.pat.base T.U id tendsto_id
  cases o
  · have e := k.fixed (.d () (Shade.central _)) (show (0:Fin 20) < 1 from by decide) 1
    simp only [map_one,one_smul] at e
    exact e
  · have e := k.fixed (.c () (Shade.central _)) (show (0:Fin 20) < 1 from by decide) 1
    simp only [map_one,one_smul] at e
    exact e

theorem Running.allowance (h : T.Running) :
    Tendsto (T.twigFee o) T.U.f (𝓝 T.allowance) := by
  let P := unitPair n
  let Q := Cov.lower (1 : Matrix (Entries n) (Entries n) ℂ) • P
  have z := h.paid o P
  have m := h.pat.weighs.metric (T.duo o) Q P
  have m₁ := m.sub z
  have m₂ := z.add m
  rw [sub_zero] at m₁
  rw [zero_add] at m₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le m₁ m₂
    (fun i => ?_) (fun i => ?_)
  · rw [twigFee_eq,sub_le_iff_le_add',dist_comm (push ..) (T.loom _ _ _)]
    exact dist_triangle ..
  · rw [twigFee_eq]; exact dist_triangle ..

end Screen
end OAI.NumberTheory.Langlands.BlochKato.SR
