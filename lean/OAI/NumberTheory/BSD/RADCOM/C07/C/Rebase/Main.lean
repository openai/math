module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Rebase.Approx
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Task
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Tasks
import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul

/-!
# Rebase theorem

Run a calibrated step per axis then relabel.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Pen Filter

variable {T : Tower} {W : Coh} {P : GoodSet} {G H : QGroup}

namespace PhaseRF

variable [W.Strict]

lemma right_one (F : PhaseRF W P G) : F.right 1 = F := by
  refine PhaseRF.ext (Table.right_one _) ?_ rfl
  funext B w m
  rw [right_proj, Map.ob_one, Ob.id_one, mul_one]

lemma right_right (F : PhaseRF W P G) (A B : W.C.Ob) :
    (F.right A).right B = F.right (A*B) := by
  refine PhaseRF.ext (Table.right_right ..) ?_ rfl
  funext B w m
  rw [right_proj, right_proj, right_proj, W.η.ob_mul (by wt) (by wt), Ob.id_mul, mul_assoc]

lemma HasTurns.right {s : CosetGauge G H} {F : PhaseRF W P G}
    (h : F.HasTurns s) (hv : F.fam.Valid) (A : W.C.Ob) :
    (F.right A).HasTurns s := by
  intro m hm
  obtain ⟨f,hf,eq⟩ := h m hm
  refine ⟨_,hf.right hv hv (show A.id :ₒ A ⟶ A by wt),fun B w => ?_⟩
  rwₒ [Map.arr_mul, eq, Map.arr_id]
  rfl

end PhaseRF

namespace PhaseV

variable [W.Here] [W.RRegular P]

def relabel (v : PhaseV T W P G) (r : Relabel G H) : PhaseV T W P H where
  toVMark := v.toVMark
  proj A B w m := v.proj A B w (r ⁻¹' m)
  intensity := v.intensity.relabel r
  proj_on _ _ _ _ := v.proj_on ..

lemma Masks.relabel {v : PhaseV T W P G} {y} (h : v.Masks y) (r : Relabel G H) :
    (v.relabel r).Masks y where
  phase ha := (h.phase ha).relabel r
  proj_packet ha B w _ hm := h.proj_packet ha B w (r.measurable hm)
  proj_map ha ha' hs B w _ hm := h.proj_map ha ha' hs B w (r.measurable hm)
  proj_wall ha hi hr hn B w _ hm := h.proj_wall ha hi hr hn B w (r.measurable hm)

end PhaseV

namespace Rot
open PhaseV

variable [T.Bridge] [W.Coords] [W.RRegular P]

/-- Induction invariant after updating axes in `a`. -/
structure Partial (v : PhaseV T W P G) (s : CosetGauge G H)
    (Y : Tests T W.N) (K : ℝ) (y a : Finset ℕ) where
  now : PhaseV T W P G
  valid : now.toVMark.Valid y 1 K
  masks : now.Masks y
  turns {A : HMat ℕ} : A.DP y → (now.phase A).HasTurns s
  spectator : W.N.Ob
  rank : spectator.rk = 1
  phase A : now.phase A = (v.phase A).right spectator.widen
  cross {i} (g : Panel T y i) {m} : MeasurableSet m →
    g.cross Y now m =
      if i ∈ a then g.adjusted s now.intensity m else g.original now.intensity m

variable {v : PhaseV T W P G} {s : CosetGauge G H}
  {Y : Tests T W.N} {K : ℝ} {y a : Finset ℕ}

namespace Partial

variable (c : Partial v s Y K y a) (d : Dial G)
  (hy : Axes y) {x : ℕ} (hx : x ∈ y)

def drill (hy : Axes y) (hx : x ∈ y) : Drill T W P G where
  y := y
  K := K
  v := c.now
  valid := c.valid
  masks := c.masks
  r := d.recipe (hy.mod x hx)
  hx := hx
  bucket := d.key s
  measurable := d.measurable_key s
  lifts ha j m := c.turns ha (d.ix j ⁻¹' m) (d.measurable j (m.toFinite.measurableSet))

lemma spare : (c.drill d hy hx).Spare := by
  intro z hz
  change z ≠ 14 ∧ z ≠ 22
  omega

open Topology

lemma patch (hne : x ∉ a) (g : Panel T y x) {m} (hm : MeasurableSet m) :
    Tendsto ((c.drill d hy hx).patch g Y m) atTop (𝓝 (g.adjusted s c.now.intensity m)) := by
  refine (g.tendsto_patch _ _ d hm).congr (fun j => ?_)
  refine Finset.sum_congr rfl (fun i _ => congrArg (_ * ·) ?_)
  exact ((c.cross g (hm.inter (d.measurable_key s j (measurableSet_singleton i)))).trans
    (ite_eq_right hne)).symm

lemma advance (hne : x ∉ a) {U R} (step : (c.drill d hy hx).Step (U := U) Y R) :
    Nonempty (Partial v s Y K y (insert x a)) := by
  refine ⟨_,step.valid,step.masks,?_,c.spectator * U,?_,?_,?_⟩
  · intro A ha
    rw [Drill.phase]
    exact (c.turns ha).right (c.masks.phase ha).rf.valid _
  · rw [← W.r_widen, Ob.widen_mul, W.r_mul, W.r_widen,W.r_widen,c.rank,step.rank,mul_one]
  · intro A
    rw [Drill.phase, Ob.widen_mul, ← PhaseRF.right_right, ← c.phase]
    rfl
  · intro i g m hm
    by_cases h : i = x
    · subst i
      rw [ite_eq_left (Finset.mem_insert_self ..)]
      exact step.active g hm (c.patch d hy hx hne g hm)
    · simp only [Finset.mem_insert,h,false_or]
      exact (step.other h g hm).trans (c.cross g hm)

lemma finish (c : Partial v s Y K y y) :
    ∃ v' : PhaseV T W P H, v'.toVMark.Valid y 1 K ∧ v'.Masks y ∧ v'.Calibration Y y 1 ∧
      ∃ M, W.Neutral M ∧ W.r M = 1 ∧
        ∀ A, v'.phase A = ((v.phase A).relabel s.relabel).right M := by
  refine ⟨c.now.relabel s.relabel,c.valid,c.masks.relabel _,Panel.calibration ?_,_,
    W.neutral_widen c.spectator,(W.r_widen _).trans c.rank,?_⟩
  · intro i g m hm
    calc
      _ = g.cross Y c.now (s.relabel ⁻¹' m) := rfl
      _ = _ := (c.cross g (s.relabel.measurable hm)).trans
        ((ite_eq_left g.cal.mem).trans (g.original_relabel _ s hm).symm)
  · intro A
    exact congrArg (·.relabel s.relabel) (c.phase A)

lemma initial (hv : v.toVMark.Valid y 1 K) (hm : v.Masks y) (hc : v.Calibration Y y 1)
    (ht : ∀ ⦃A : HMat ℕ⦄, A.DP y → (v.phase A).HasTurns s) :
    Nonempty (Partial v s Y K y ∅) := by
  refine ⟨v,hv,hm,fun h => ht h,1,?_,fun _ => (PhaseRF.right_one _).symm,?_⟩
  · rw [← W.r_widen,Ob.widen_one,W.r_one]
  · intro i g m hm
    simp [g.cross_original hc hm]

end Partial

end Rot

open PhaseV Rot

theorem PhaseV.RebaseTheory.built
    [UnaryTheory] [RTheory]
    [Laws] [Eul.GramTheory] [MaskTheory] [SpectatorTheory] [VMark.JointTheory]
    [Coh.MarkerAPI] [VMark.VerticalTheory] [OperationTheory] :
    RebaseTheory where
  rebase := by
    intro T _ _ _ W _ _ _ _ _ _ P _ Y K cal y hy v hv H s ht
    have start := Partial.initial hv.toValid hv.toMasks hv.toCalibration ht
    have good := cal.good.good_g
    have hu := UnaryTheory.universal cal.good
    have primes : ∀ q ∈ P, T.E.Good q := cal.primes .E
    obtain ⟨d⟩ : Nonempty (Dial ⊤) := inferInstance
    have ih (a) (h : a ⊆ y) : Nonempty (Partial v s Y K y a) := by
      induction a using Finset.induction with
      | empty => exact start
      | @insert x a hne ih =>
        obtain ⟨hx,ha⟩ := Finset.insert_subset_iff.mp h
        obtain ⟨c⟩ := ih ha
        let p := c.drill d hy hx
        obtain ⟨U,l,series⟩ := RTheory.build good.valid hu P p.r
        have := series.neBot
        obtain ⟨R,step⟩ := (p.step primes good series (c.spare d hy hx)).exists
        exact c.advance d hy hx hne step
    obtain ⟨c⟩ := ih y (by rfl)
    obtain ⟨w,h₁,h₂,h₃,M,hM,r,eq⟩ := c.finish
    exact ⟨w,h₁,h₂,h₃,fun _ _ => ⟨M,hM,by rw [r]; exact zero_lt_one,eq _⟩⟩

end OAI.NumberTheory.BSD.RADCOM
