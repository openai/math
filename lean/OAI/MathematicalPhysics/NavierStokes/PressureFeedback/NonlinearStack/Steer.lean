module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Weave
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Structure
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.PullPush
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.AnalyticInfrastructure


open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer
open scoped Matrix Matrix.Norms.Elementwise

/-!
## Restoration formulas
-/

namespace Glue

variable {A : Type} {J : ℕ}

section

variable [CommRing A] (w : DifferentialLayer.Stack A J) (z : DifferentialLayer.Run A J)

theorem seed_zero : seed w z 0 = 0 :=
  funext fun _ => map_zero _

theorem rel_zero (Y) : rel w Y 0 = w.deform Y := by simp [rel, Stack.deform]

variable [Algebra ℚ A] [TopologicalSpace A]

theorem offset_zero : offset w z 0 = 0 := rfl

theorem offset_succ (i : Slot J) :
    offset w z i.succ = offset w z i.castSucc + step w z i :=
  Fin.induction_succ ..

theorem traj_eq (Y j) : w.traj z Y j = Y + (offset w z j).1 := by
  induction j using Fin.induction with
  | zero => exact (add_zero _).symm
  | succ i ih => rw [Stack.traj_succ, ih, offset_succ, add_assoc]; rfl

theorem carried_root (x) : carried w z 0 x = x := rfl

theorem carried_succ (i : Slot J) (x) :
    carried w z i.succ x =
      (w.cell i).pull ((w.cell i).h (z.X i).1) (carried w z i.castSucc x) :=
  Fin.induction_succ ..

theorem carried_fn (i : Slot J) :
    carried w z i.succ =
      (w.cell i).pull ((w.cell i).h (z.X i).1) ∘ carried w z i.castSucc :=
  funext (carried_succ w z i)

theorem traj_next (Y) (i : Slot J) :
    w.traj z Y i.succ = w.traj z Y i.castSucc + (step w z i).1 :=
  Stack.traj_succ w ..

theorem carried_zero (j) : carried w z j 0 = 0 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => rw [carried_succ, ih, Cell.pull_zero]

theorem carried_vec_zero (j) : carried w z j ∘ (0 : DifferentialLayer.Vec A) = 0 :=
  funext fun _ => carried_zero ..

end

section

variable [CommRing A] {w : DifferentialLayer.Stack A J} {z : DifferentialLayer.Run A J}
variable {Y P : DifferentialLayer.Vec A} {B : DifferentialLayer.Mat3 A} {j k : Node J}

theorem Aligned.jacY (h : Aligned w z j Y P B) : DifferentialLayer.jacobian w.dx Y = (z.F j).1 :=
  congrArg Prod.fst h.deform

variable [Algebra ℚ A] [TopologicalSpace A]

variable (hw : w.Structure)
include hw

theorem seed_succ (z : DifferentialLayer.Run A J) (i : Slot J) :
    seed w z i.succ = seed w z i.castSucc + w.ell i.castSucc • (w.init ∘ z.m i) := by
  unfold seed
  rw [Stack.launchAt_succ, ← (Stack.Structure.init_smul hw) (hw.ell _)]
  exact funext fun _ => map_add ..

theorem seed_init (z : DifferentialLayer.Run A J) (j) : w.init ∘ seed w z j = seed w z j :=
  funext fun _ => (Stack.Structure.physical_laws hw).init_init _

theorem seed_loc (hr : w.Region z) (j) : DifferentialLayer.VPred (w.compactAt j) (seed w z j) :=
  fun i => (Stack.Structure.compact_inv hw _).init (Stack.Structure.launch_loc hw hr.toLocal j i)

/-- Load criterion for a stack without extra force. -/
theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Load.of_launch
    (hm : ∀ i : Slot J, i.succ ≤ k → w.LaunchCov i (z.m i)) :
    Load w z k 0 where
  loc j _ _ := (Stack.Structure.compact_inv hw j).zero
  push i _ := funext fun _ => ((w.cell i).push_zero _).symm
  zero_mean i hi := by rw [(hm i hi).1, (hm i hi).2]
  rate i hi := by
    have e : w.prim ∘ (0 : DifferentialLayer.Vec A) = 0 := funext fun _ => map_zero _
    rw [Pi.zero_apply, Matrix.mulVec_zero, e, smul_zero, add_zero, (hm i hi).1]

end

/-- Summation through node. -/
theorem nodal_sum {E : Type*} [AddCommMonoid E] {f : Node J → E} {d : Slot J → E}
    (h₀ : f 0 = 0) (hd : ∀ i, f i.succ = f i.castSucc + d i) (j) :
    f j = ∑ i with i.castSucc < j, d i := by
  induction j using Fin.induction with
  | zero => simp [h₀]
  | succ i ih =>
    have e : (Finset.univ.filter fun n : Slot J => n.castSucc < i.succ) =
        insert i (Finset.univ.filter fun n => n.castSucc < i.castSucc) := by
      ext n; simp [le_iff_eq_or_lt]
    rw [hd, ih, e, Finset.sum_insert (by simp), add_comm]

theorem seed_sum [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
    {w : DifferentialLayer.Stack A J} (hw : w.Structure) (z : DifferentialLayer.Run A J) (j) :
    seed w z j =
      ∑ i : Slot J with i.castSucc < j, w.ell i.castSucc • (w.init ∘ z.m i) :=
  nodal_sum (seed_zero w z) (seed_succ hw z) _

section

variable [CommRing A] [Algebra ℚ A] [TopologicalSpace A]

theorem parent_eq {w : DifferentialLayer.Stack A J} (hw : w.Structure) {i : Slot J} {F}
    (hf : DifferentialLayer.DPred (w.pref i.castSucc) F) : (w.cell i).parent F = F :=
  Prod.ext (Matrix.ext fun j k => Stack.Structure.slow hw i (hf.1 j k))
    (Matrix.ext fun j k => Stack.Structure.slow hw i (hf.2 j k))

theorem pull_z (c : DifferentialLayer.Cell A) : c.pull 0 = id := by
  funext x
  rw [Cell.pull, tsum_eq_single 0]; · rfl
  rintro (_ | n) h
  · exact absurd rfl h
  · simp [Cell.tc]

theorem child_z (c : DifferentialLayer.Cell A) (F) : c.child F 0 = c.parent F := by
  simp [Cell.child, Cell.atQ, Cell.rateQ,
    Cell.km, Cell.h_zero, pull_z, DifferentialLayer.jacobian_zero]

end

/-- Segment estimate for any gauge. -/
theorem segment {J : ℕ} {E : Type*} [AddCommGroup E] {g : Gauge E}
    {f : Node J → E} {j l} {r : ℝ} (hj : j ≤ l)
    (h : ∀ i : Slot J, j ≤ i.castSucc → i.succ ≤ l → g.B (f i.succ - f i.castSucc) r) :
    g.B (f l - f j) r := by
  induction l using Fin.induction with
  | zero => rw [Fin.le_zero_iff.mp hj, sub_self]; exact g.zero
  | succ i ih =>
    rcases hj.eq_or_lt with rfl | hj'
    · rw [sub_self]; exact g.zero
    · have e : j ≤ i.castSucc := Fin.le_castSucc_iff.mpr hj'
      rw [← sub_add_sub_cancel _ (f i.castSucc)]
      exact g.add (h i e le_rfl)
        (ih e (fun n a b => h n a (b.trans Fin.castSucc_lt_succ.le)))

/-! ## Slot bounds, deformation support -/

variable [Scale] [NormedCommRing A] [IsUltrametricDist A]
  [Algebra ℚ A] [NormedAlgebra 𝓡 A]
variable {w : DifferentialLayer.Stack A J} {s : LayerSplice.Stock A} {t : Terms J}
  {z : DifferentialLayer.Run A J} {k : Node J}

variable (h : Weave w s t z k)

namespace Weave
include h

theorem laws : w.Structure := h.setup.toStructure

theorem seed_loc (j) : DifferentialLayer.VPred (w.compactAt j) (seed w z j) :=
  Glue.seed_loc h.laws h.region j

theorem F_bound (i : Slot J) (hi : i.succ ≤ k) :
    s.F.B (z.F i.castSucc) (t.p i) :=
  (h.bound i hi).1

theorem v_bound (i : Slot J) (hi : i.succ ≤ k) : s.v.B (z.X i).1 (t.p i) :=
  (h.bound i hi).2.2.2.1

theorem bill (i : Slot J) :
    LayerSplice.Est.Bill s (w.cell i) (Gauge.norm A) (t.p i) (t.a i.castSucc) :=
  (h.setup.cell i).bill h.setup.stock (h.setup.terms.tax_lt_a i)

theorem norm_v (i : Slot J) (hi : i.succ ≤ k) :
    (Gauge.norm A).vec.B (z.X i).1 (t.p i) :=
  fun j => h.setup.stock.bound (h.setup.stock.weaken (h.v_bound i hi j) (by decide)
    (by have := LayerSplice.tilt_range j; omega))

end Weave

variable [CompleteSpace A]

namespace Weave
include h

theorem slide (i : Slot J) (hi : i.succ ≤ k) : (w.cell i).Shift (z.X i).1 :=
  (h.setup.cell i).toGood.transfer (h.bill i).wide (h.norm_v i hi)

theorem converges (i : Slot J) (hi : i.succ ≤ k) :
    (w.cell i).Converges ((w.cell i).h (z.X i).1) :=
  (h.slide i hi).converges

theorem F_step_core (i : Slot J) (hi : i.succ ≤ k) :
    DifferentialLayer.DPred w.core (z.F i.succ - z.F i.castSucc) := by
  rw [h.F i hi]
  have hf := h.region.F i.castSucc
  have hi' := h.setup.core i
  have zc (x : A) : w.core (x - x) := by rw [sub_self]; exact hi'.zero
  have hr : DifferentialLayer.DPred w.core
      ((w.cell i).child (z.F i.castSucc) (z.X i).1 -
        (w.cell i).child (z.F i.castSucc) 0) :=
    hi'.rel.child (h.setup.laws i) (h.setup.laws i) (h.converges i hi) ((h.bill i).converges s.v.zero)
      ⟨fun _ _ => zc _, fun _ _ => zc _⟩
      (fun j => by simpa using VPred.core (h.region.X i).1 j)
  rwa [child_z, parent_eq h.setup.toStructure hf] at hr

theorem F_core {j l} (hj : j ≤ k) (hl : l ≤ k) : DifferentialLayer.DPred w.core (z.F j - z.F l) := by
  have hr (j) (hj : j ≤ k) : DifferentialLayer.DPred w.core (z.F j - z.F 0) := by
    induction j using Fin.induction with
    | zero => rw [sub_self]; exact (h.setup.core 0).zeroD
    | succ i ih =>
      rw [← sub_add_sub_cancel _ (z.F i.castSucc)]
      exact (h.setup.core 0).addD (h.F_step_core i hj)
        (ih (Fin.castSucc_lt_succ.le.trans hj))
  simpa using (h.setup.core 0).subD (hr j hj) (hr l hl)

theorem F_loc {j l} (hl : l ≤ j) (hj : j ≤ k) :
    DifferentialLayer.DPred (w.compactAt j) (z.F j - z.F l) :=
  have hc := h.F_core hj (hl.trans hj)
  have hp := (Stack.Structure.pref_inv h.setup.toStructure j).subD (h.region.F j)
    (DPred.mono (h.region.F l) (fun _ => Stack.Structure.pref_mono h.setup.toStructure hl))
  ⟨MPred.compact hp.1 hc.1, MPred.compact hp.2 hc.2⟩

/-!
## Scaling into the relative transfer

Throughout, a slot converts between stack units and wavelength
units. The scaling factor is reciprocal wavelength:

* for positions, velocities, launches, auxiliary forces;
* squared for stresses;
* no scaling for deformation (incl. the auxiliary velocity gradient).

This uses prefix-locality.
-/

section

variable {Y P : DifferentialLayer.Vec A} {B : DifferentialLayer.Mat3 A}

section

variable (i : Slot J)
local notation "L" => i.castSucc
local notation "R" => i.succ
local notation "C" => w.cell i
local notation "D" => w.ei L
local notation "V" => Prod.fst (z.X i)
local notation "T" => Cell.pull C (Cell.h C V)
local notation "Y'" => Y + Prod.fst (step w z i)
local notation "P'" => (T ∘ P)
local notation "B'" => B.map T

section
omit [CompleteSpace A]

theorem scale_slow (hy : DifferentialLayer.VPred (w.pref L) Y) : (C).Slow (D • Y) :=
  fun j => Stack.Structure.slow h.laws i
    ((Stack.Structure.pref_inv h.laws L).mul ((h.laws.ei L).pref L) (hy j))

theorem scale_relative (hy : DifferentialLayer.VPred (w.pref R) Y)
    (hp : DifferentialLayer.VPred (w.pref R) P) :
    (C).relative (D • Y) (D • P) = rel w Y P := by
  rw [Cell.relative, Stack.Structure.cell_velocity h.laws, ← smul_sub,
    Stack.Structure.cell_jac h.laws i hy, Stack.Structure.cell_jac h.laws i
      ((Stack.Structure.pref_inv h.laws R).subV (Stack.Structure.pref_velocity h.laws hy) hp)]
  rfl

theorem scale_aligned {j} (hy : DifferentialLayer.VPred (w.pref j) Y)
    (hp : DifferentialLayer.VPred (w.pref j) P)
    (hb : DifferentialLayer.MPred (w.pref j) B) (hj : j ≤ R) :
    Aligned w z j Y P B ↔
      (C).relative (D • Y) (D • P) = z.F j ∧
      (C).Volume (D • Y) ∧ (C).Potential (D • Y) (D • P) B := by
  have hy' := VPred.mono hy (fun _ => Stack.Structure.pref_mono h.laws hj)
  have hp' := VPred.mono hp (fun _ => Stack.Structure.pref_mono h.laws hj)
  rw [h.scale_relative i hy' hp', Stack.Structure.cell_volume h.laws i hy']
  constructor
  · intro H
    exact ⟨H.deform, H.vol, H.symm, by rw [Stack.Structure.cell_jac h.laws i hp',
      Stack.Structure.cell_jac h.laws i hy', H.jacP]⟩
  · rintro ⟨hd, hv, hs, hg⟩
    rw [Stack.Structure.cell_jac h.laws i hp', Stack.Structure.cell_jac h.laws i hy'] at hg
    exact ⟨hy, hd, hv, hp, hb, hs, hg⟩

theorem scale_integral (hy : DifferentialLayer.VPred (w.pref R) Y) (f) :
    (C).integral (D • Y) (D • f) =
      D • (w.prim ∘ ((DifferentialLayer.jacobian w.dx Y)ᵀ *ᵥ f)) := by
  rw [Cell.integral, Stack.Structure.cell_jac h.laws i hy,
    Matrix.mulVec_smul, Stack.Structure.cell_prim h.laws]

theorem scale_forced {S r f}
    (hy : DifferentialLayer.VPred (w.pref R) Y) (hs : DifferentialLayer.MPred (w.pref R) S)
    (hr : DifferentialLayer.VPred (w.pref R) r) (hf : DifferentialLayer.VPred (w.pref R) f) :
    (C).Forced (D • Y) (D ^ 2 • S) (D • r) (D • f) ↔ Mom w Y S r f := by
  have hh := (Stack.Structure.pref_inv h.laws R).toInv
  rw [Cell.Forced, h.scale_integral i hy, ← smul_add]
  exact Stack.Structure.cell_momentum h.laws i hy hs (hh.addV hr
    (fun j => hh.prim (hh.mulVec (Cell.Inv.transpose
      (Stack.Structure.pref_jac h.laws hy)) hf j)))

end

section Slot
variable (hi : i.succ ≤ k)
include hi

theorem scale_lift (hy : DifferentialLayer.VPred (w.pref L) Y) :
    D • (T ∘ Y) = (C).lift (D • Y) V := by
  funext j
  change D * T (Y j) = T (D * _)
  rw [(h.slide i hi).pull_mul (Stack.Structure.const_slow h.laws i (h.laws.ei _))
    (Stack.Structure.slow h.laws i (hy j)),
    Cell.pull_constant _
      (fun k => Stack.Structure.const_d h.laws i k (h.laws.ei _))]

theorem scale_push (f : DifferentialLayer.Vec A) :
    (C).push ((C).h V) ∘ (D • f) = D • ((C).push ((C).h V) ∘ f) := by
  funext j
  have e := (h.slide i hi).module_left (Stack.Structure.const_slow h.laws i (h.laws.ei L)) (f j)
  rw [Cell.pull_constant _
    (fun k => Stack.Structure.const_d h.laws i k (h.laws.ei _))] at e
  exact e

/-! ### Transfer in this slot -/

/-- Mean normalization (in the parent variables), and shift determinant. -/
theorem gate : (C).push ((C).h V) ∘ V = 0 ∧ ((C).km V).det = 1 := by
  obtain ⟨h1, h2, -⟩ := ((h.slide i hi).res_iff _ _ _ (z.X i).2).mp (h.res i hi)
  exact ⟨h1, h2⟩

theorem pull {x} (hx : w.pref L x) : w.pref R (T x) :=
  have hw := (h.laws.pref i).toInv
  hw.pull (h.slide i hi).converges (Stack.Structure.slow h.laws i hx)
    (hw.h (SPred.pref (h.region.X i)).1) (Stack.Structure.pref_succ h.laws i hx)

theorem step_loc :
    DifferentialLayer.VPred (w.compactAt R) (step w z i).1 ∧
      DifferentialLayer.VPred (w.compactAt R) (step w z i).2 :=
  have hc := (h.laws.core i).displ_core (z.F L) (SPred.core (h.region.X i)).1
  have hp := (h.laws.pref i).displ (h.laws.laws i) (h.slide i hi).converges
    (DPred.mono (h.region.F L) (fun _ => Stack.Structure.pref_succ h.laws i))
      (SPred.pref (h.region.X i)).1
  ⟨fun j => Stack.Structure.compact_mul h.laws ((h.laws.ell L).pref R) ⟨hp.1 j, hc.1 j⟩,
   fun j => Stack.Structure.compact_mul h.laws ((h.laws.ell L).pref R) ⟨hp.2 j, hc.2 j⟩⟩

omit hi [CompleteSpace A] in
theorem step_init : w.init ∘ (step w z i).1 = 0 := by
  have e (j) : w.init ((C).h V j) = 0 := by
    rw [Cell.h, h.laws.prim]
    exact Stack.Structure.init_prim h.laws _
  funext j
  simp [step, Cell.displ, Matrix.mulVec, dotProduct, e]

variable (hy : Aligned w z i.castSucc Y P B)
include hy

/-- The displacement observables really measure increments in position
and relative velocity (cell units left, stack units on the right). -/
theorem step_eq :
    ((C).lift (D • Y) V - (D • Y),
      ((C).velocity ((C).lift (D • Y) V) - (C).lift (D • P) V) -
      ((C).velocity (D • Y) - D • P)) = D • step w z i := by
  rw [(h.slide i hi).displ_rel (h.scale_slow i hy.pref) (h.scale_slow i hy.prefP),
    ((h.scale_aligned i hy.pref hy.prefP hy.prefB Fin.castSucc_lt_succ.le).mp hy).1,
    step, Stack.Structure.ei_ell_smul h.laws]

theorem step_lift : D • Y' = (C).lift (D • Y) V := by
  rw [smul_add, eq_comm, ← sub_eq_iff_eq_add']
  exact congrArg Prod.fst (h.step_eq i hi hy)

theorem step_velocity :
    w.velocity Y' - P' = (w.velocity Y - P) + (step w z i).2 := by
  have e := congrArg Prod.snd (h.step_eq i hi hy)
  rw [← h.step_lift i hi hy, ← h.scale_lift i hi hy.prefP, Stack.Structure.cell_velocity h.laws,
    Stack.Structure.cell_velocity h.laws, Prod.smul_snd] at e
  simp only [← smul_sub] at e
  have e' := congrArg (w.ell L • ·) e
  simpa only [Stack.Structure.ell_ei_smul h.laws, sub_eq_iff_eq_add'] using e'

/-- Child kinematics, with correction velocity and gradient carried
by pull. In particular the deformations in the run really do account for
the new trajectory. -/
theorem aligned : Aligned w z R Y' P' B' := by
  have hy' : DifferentialLayer.VPred (w.pref R) Y' := (h.laws.pref i).addV
    (VPred.mono hy.pref fun _ => Stack.Structure.pref_succ h.laws i) (VPred.pref (h.step_loc i hi).1)
  have hp' : DifferentialLayer.VPred (w.pref R) P' := fun j => h.pull i hi (hy.prefP j)
  have hb' : DifferentialLayer.MPred (w.pref R) B' := fun j l => h.pull i hi (hy.prefB j l)
  obtain ⟨hf, hv, has⟩ :=
    (h.scale_aligned i hy.pref hy.prefP hy.prefB Fin.castSucc_lt_succ.le).mp hy
  have sy := h.scale_slow i hy.pref
  have sp := h.scale_slow i hy.prefP
  have s := h.slide i hi
  rw [h.scale_aligned i hy' hp' hb' le_rfl, h.step_lift i hi hy, h.scale_lift i hi hy.prefP,
    s.jacobian_rel sy sp, hf]
  exact ⟨(h.F i hi).symm, (s.volume_lift sy hv).mpr (h.gate i hi).2,
    s.potential sy sp (fun j l => Stack.Structure.slow h.laws i (hy.prefB j l)) has⟩

/-- The momentum law passes between parent and child. Scale both sides
into the cell; then apply the relative RD rule. In particular the slot
input `z.m` carries *both* incremental launch and child force. -/
theorem momentum {r f} (hf : Load w z k f)
    (hr : DifferentialLayer.VPred (w.pref L) r) (ht : w.init ∘ r = r) :
    Mom w Y (w.stress z L) r (f L) ↔
      Mom w Y' (w.stress z R) (r + w.ell L • (w.init ∘ z.m i)) (f R) := by
  have hw := h.laws
  have a := h.aligned i hi hy
  have hr₁ := VPred.mono hr (fun _ => Stack.Structure.pref_succ hw i)
  have hr₂ : DifferentialLayer.VPred (w.pref R) (r + w.ell L • (w.init ∘ z.m i)) :=
    (hw.pref i).addV hr₁ ((hw.pref i).smulV ((hw.ell L).pref _)
      (fun j => Stack.Structure.pref_init hw R (VPred.pref (h.region.m i) j)))
  have h₁ := h.scale_forced i (VPred.mono hy.pref fun _ => Stack.Structure.pref_succ hw i)
    (MPred.mono (MPred.pref (Stack.Structure.stress_loc hw h.region L))
      fun _ => Stack.Structure.pref_succ hw i) hr₁
    (VPred.mono (VPred.pref (hf.loc L (Fin.castSucc_lt_succ.le.trans hi)))
      fun _ => Stack.Structure.pref_succ hw i)
  have h₂ := h.scale_forced i a.pref
    (MPred.pref (Stack.Structure.stress_loc hw h.region R)) hr₂ (VPred.pref (hf.loc R hi))
  obtain ⟨hF, hv, hp⟩ :=
    (h.scale_aligned i hy.pref hy.prefP hy.prefB Fin.castSucc_lt_succ.le).mp hy
  have s := h.slide i hi
  have he := h.res i hi
  rw [← hF] at he
  rw [← h₁, ← h₂, Stack.Structure.scale_stress hw, h.S i hi, ← hF, hf.push i hi, ← h.scale_push i hi,
    h.step_lift i hi hy, Stack.scale_supplied, smul_add, Stack.Structure.ei_ell_smul hw, ← hw.init i]
  refine s.transfer_rel (a := (z.X i).2) (h.scale_slow i hy.pref) (h.scale_slow i hy.prefP)
    (fun j l => Stack.Structure.slow hw i (hy.prefB j l)) hp hv he (h.scale_slow i hr) ?_ ?_ ?_
  · rw [hw.init, Stack.Structure.init_smul hw (hw.ei L), ht]
  · rw [hw.init, hf.zero_mean i hi]
  · rw [hw.init, ← h.step_lift i hi hy, h.scale_integral i a.pref, a.jacY]
    exact hf.rate i hi

end Slot
end

/-! ### Iterate through node -/

theorem carried_pref {x} (hx : w.pref 0 x) {j} (hj : j ≤ k) : w.pref j (carried w z j x) := by
  induction j using Fin.induction with
  | zero => exact hx
  | succ i ih =>
    rw [carried_succ]
    exact h.pull i hj (ih (Fin.castSucc_lt_succ.le.trans hj))

omit [CompleteSpace A] in
theorem offset_init (j) : w.init ∘ (offset w z j).1 = 0 := by
  induction j using Fin.induction with
  | zero => exact DifferentialLayer.post_zero _
  | succ i ih => rw [offset_succ, Prod.fst_add, DifferentialLayer.post_add, ih, h.step_init, add_zero]

theorem offset_loc (j) (hj : j ≤ k) :
    DifferentialLayer.VPred (w.compactAt j) (offset w z j).1 ∧
      DifferentialLayer.VPred (w.compactAt j) (offset w z j).2 := by
  induction j using Fin.induction with
  | zero => exact ⟨(Stack.Structure.compact_inv h.laws _).zeroV,
    (Stack.Structure.compact_inv h.laws _).zeroV⟩
  | succ i ih =>
    obtain ⟨u, v⟩ := ih (Fin.castSucc_lt_succ.le.trans hj)
    have a := h.step_loc i hj
    have b := Stack.Structure.compact_inv h.laws i.succ
    rw [offset_succ]
    exact ⟨b.addV (VPred.mono u fun _ => Stack.Structure.compact_succ h.laws i) a.1,
      b.addV (VPred.mono v fun _ => Stack.Structure.compact_succ h.laws i) a.2⟩

variable (hy : Aligned w z 0 Y P B)
include hy

/-- Deformation recovery at node `j`, starting with alignment at root. -/
theorem node (j) (hj : j ≤ k) :
    Aligned w z j (w.traj z Y j) (carried w z j ∘ P) (B.map (carried w z j)) := by
  induction j using Fin.induction with
  | zero => exact hy
  | succ i ih =>
    rw [traj_next, carried_fn]
    exact h.aligned i hj (ih (Fin.castSucc_lt_succ.le.trans hj))

theorem momentum_iff {r f} (hf : Load w z k f) (hr : DifferentialLayer.VPred (w.pref 0) r)
    (ht : w.init ∘ r = r) (j) (hj : j ≤ k) :
    Mom w Y (w.stress z 0) r (f 0) ↔
      Mom w (w.traj z Y j) (w.stress z j) (r + seed w z j) (f j) := by
  induction j using Fin.induction with
  | zero => rw [seed_zero, add_zero, Stack.traj_zero]
  | succ i ih =>
    have hi := Fin.castSucc_lt_succ.le.trans hj
    rw [ih hi, traj_next, seed_succ h.laws, ← add_assoc]
    refine h.momentum i hj (h.node hy _ hi) hf
      ((Stack.Structure.pref_inv h.laws _).addV
        (VPred.mono hr fun _ => Stack.Structure.pref_mono h.laws (Fin.zero_le _))
        (VPred.pref (h.seed_loc _))) ?_
    rw [DifferentialLayer.post_add, ht, seed_init h.laws]

theorem velocity (j) (hj : j ≤ k) :
    w.velocity (w.traj z Y j) - (carried w z j ∘ P) =
      w.velocity Y - P + (offset w z j).2 := by
  induction j using Fin.induction with
  | zero => exact (add_zero _).symm
  | succ i ih =>
    have hi := Fin.castSucc_lt_succ.le.trans hj
    rw [traj_next, carried_fn, Function.comp_assoc, h.step_velocity i hj (h.node hy _ hi), ih hi,
      offset_succ, Prod.snd_add, add_assoc]

theorem lift (i : Slot J) (hi : i.succ ≤ k) :
    w.ei i.castSucc • w.traj z Y i.succ =
      (w.cell i).lift (w.ei i.castSucc • w.traj z Y i.castSucc) (z.X i).1 := by
  rw [traj_next]
  exact h.step_lift i hi (h.node hy _ (Fin.castSucc_lt_succ.le.trans hi))

end

variable {Y : DifferentialLayer.Vec A} {B : DifferentialLayer.Mat3 A}

theorem velocity_abs (hy : Aligned w z 0 Y 0 B) {j} (hj : j ≤ k) :
    w.velocity (w.traj z Y j) = w.velocity Y + (offset w z j).2 := by
  simpa only [carried_vec_zero, sub_zero] using h.velocity hy j hj

theorem deform_abs (hy : Aligned w z 0 Y 0 B) {j} (hj : j ≤ k) :
    w.deform (w.traj z Y j) = z.F j := by
  simpa only [carried_vec_zero, rel_zero] using (h.node hy j hj).deform

/-! ## Transport and displacement prices -/

/-- Cost of carrying through many levels: bound the sum of increments
using the single-cell pull gap and non-Archimedean addition. -/
theorem carried_err {x : A} {j r} (hj : j ≤ k) (hx : w.pref 0 x)
    (hr : ∀ i : Slot J, i.succ ≤ j → tax (t.p i) - t.a i.castSucc ≤ r) :
    ‖carried w z j x - x‖ ≤ Real.exp r * ‖x‖ := by
  by_cases hz : x = 0
  · simp [hz, carried_zero]
  rw [← Real.exp_log (norm_pos_iff.mpr hz), ← Real.exp_add, add_comm]
  let g := Gauge.norm A
  let p := Real.log ‖x‖
  suffices g.B (carried w z j x) p ∧ g.B (carried w z j x - x) (p + r) from this.2
  have ht := h.setup.terms
  induction j using Fin.induction with
  | zero =>
    rw [carried_root, sub_self]
    exact ⟨(Real.exp_log (norm_pos_iff.mpr hz)).ge, g.zero⟩
  | succ i ih =>
    have e : i.castSucc ≤ i.succ := Fin.castSucc_lt_succ.le
    obtain ⟨a, b⟩ := ih (e.trans hj) (fun n l => hr n (l.trans e))
    have hy := Stack.Structure.slow h.setup.toStructure i (h.carried_pref hx (e.trans hj))
    have c := ((h.bill i).toHasEstimates.bill.pull_gap (i := 0) (j := 0)
      (h.norm_v i hj) a hy).mono (show _ ≤ p + (tax (t.p i) - t.a i.castSucc) by
        rw [tax]; linarith only [ht.p_pos i])
    rw [← sub_add_cancel (carried w z i.succ x) (carried w z i.castSucc x),
      add_sub_assoc, carried_succ]
    exact ⟨g.add (c.mono (add_le_of_nonpos_right
        (sub_nonpos.mpr (ht.tax_lt_a i).le))) a,
      g.add (c.mono (by gcongr; exact hr i le_rfl)) b⟩

end Weave

variable (hw : Setup w s t)

include hw in
omit [CompleteSpace A] in
private theorem ell_disp {d p} (hd : s.disp.B d p) (j) :
    s.disp.B (w.ell j • d) (p - t.w j) := by
  rw [hw.ell_eq, algebraMap_smul, sub_eq_add_neg, add_comm]
  exact ⟨fun n => hw.stock.smul (hw.terms.norm_ell _).le (hd.1 n),
    fun n => hw.stock.smul (hw.terms.norm_ell _).le (hd.2 n)⟩

section
variable [CellTheory]

namespace Weave
include h

theorem step_bound (i : Slot J) (hi : i.succ ≤ k) :
    s.disp.B (step w z i) (tax (t.p i) - t.w i.castSucc) :=
  ell_disp h.setup ((h.setup.est i).displ (h.F_bound i hi) (h.v_bound i hi)) _

theorem segment {j l r} (hj : j ≤ l) (hl : l ≤ k)
    (hr : ∀ i : Slot J, j ≤ i.castSucc → i.succ ≤ l → tax (t.p i) - t.w i.castSucc ≤ r) :
    s.disp.B (offset w z l - offset w z j) r := by
  refine Glue.segment hj ?_
  intro i ha hb
  rw [offset_succ, add_sub_cancel_left]
  exact (h.step_bound i (hb.trans hl)).mono (hr i ha hb)

theorem total {j r} (hj : j ≤ k)
    (hr : ∀ i : Slot J, i.succ ≤ j → tax (t.p i) - t.w i.castSucc ≤ r) :
    s.disp.B (offset w z j) r := by
  simpa only [offset_zero, sub_zero] using h.segment (Fin.zero_le j) hj (fun i _ => hr i)

theorem child (i : Slot J) (hi : i.succ ≤ k) :
    s.dF.B (z.F i.succ - z.F i.castSucc) (tax (t.p i)) := by
  have e := (h.setup.est i).child_change (h.F_bound i hi) (h.v_bound i hi)
  rwa [parent_eq h.laws (h.region.F _), ← h.F i hi] at e

end Weave

/-- Insertion price: through inserted slot, changes gain the wavelength. -/
theorem Weave.insert {z₀ : DifferentialLayer.Run A J} {i : Slot J} (h : Weave w s t z i.succ)
    (h₀ : Weave w s t z₀ i.castSucc) (hc : Change s t z z₀ i) :
    s.disp.B (offset w z i.succ - offset w z₀ i.castSucc)
      (tax (t.p i) - t.w i.castSucc) := by
  have hw := h.setup
  rw [offset_succ, add_comm, add_sub_assoc]
  refine s.disp.add (h.step_bound i le_rfl) ?_
  -- Compare at a common node. The solver's telescope estimate (`Change`)
  -- times one wavelength suffices, even for increments from lower levels.
  have prefix_bound (j) (hj : j ≤ i.castSucc) :
      s.disp.B (offset w z j - offset w z₀ j) (-t.w i.castSucc) := by
    induction j using Fin.induction with
    | zero => rw [offset_zero, offset_zero, sub_self]; exact s.disp.zero
    | succ l ih =>
      have hl := Fin.castSucc_lt_succ.le.trans hj
      have hl' := hj.trans Fin.castSucc_lt_succ.le
      rw [offset_succ, offset_succ, add_sub_add_comm, step, step, ← smul_sub]
      refine s.disp.add (ih hl) ?_
      have dv := (hc.knob l (Fin.succ_le_castSucc_iff.mp hj)).2.1
      have ht := hw.terms
      have d := ell_disp hw ((hw.est l).displ_lip (h.F_bound l hl') (h.v_bound l hl')
        (h₀.F_bound l hj) (h₀.v_bound l hj)
        ((hc.F _ hl).mono (by
          linarith only [ht.total_pos, ht.a_pos l.castSucc, ht.tax_pos l])) dv) l.castSucc
      exact d.mono (by
        linarith only [ht.total_pos, ht.tax_pos l, ht.gap l,
          ht.w_increasing.monotone hj, ht.floor l.succ])
  exact (prefix_bound _ le_rfl).mono (by linarith only [hw.terms.tax_pos i])

end

include hw
variable {m : Mark A} {g : 𝓡 → DifferentialLayer.Run A J} {j : Node J}
variable (hg : ∀ x, ‖x‖ < 1 → Weave w s t (g x) k)
  (hm : ∀ i, m.CellOK (w.cell i)) (hr : (m.runs J).ok g)
include hg hm hr

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Setup.offset_mark
    (hj : j ≤ k) : m.disp.ok (fun x => offset w (g x) j) := by
  have l := (hm 0).toLaws.disp
  induction j using Fin.induction with
  | zero => exact l.zero
  | succ i ih =>
    simp only [offset_succ, step, hw.ell_eq, algebraMap_smul]
    exact l.add (ih (Fin.castSucc_lt_succ.le.trans hj)) (l.smul _ ((hm i).displ
      (fun x hx => (hg x hx).converges i hj) (hw.laws i) (hr.1 _) (hr.2.2 i).2.1))

end Glue
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
