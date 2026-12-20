module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Scope
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Splitting graded frames

A graded frame is presented as a *shifted direct sum* of interval
frames, i.e. frames in the free chart. This is a condition on degrees:
regular iff split and all components regular, with degree equal to the
sum of component degrees plus grade shifts times lengths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Length] {γ : Type} [Finite γ] {S : Shell C}

/-- Presentation as a shifted direct sum. -/
structure ShiftStack (c : Chart S ℝ) (r : C.Stack γ) (a : γ → S.F) (s : γ → ℝ)
    (D : Deg C.Cut ℝ) : Prop where
  law : c.Law
  ok (i) : S.Ok (a i)
  eta (i) : S.η (a i) = r.part i
  reg {U} : D.Reg U ↔ r.Split U ∧ ∀ i, c.Reg (a i) ((r.pr i).map U)
  deg [Fintype γ] {U} : D.Reg U →
    D.deg U = ∑ i, (c.deg (a i) ((r.pr i).map U) + len ((r.pr i).map U) * s i)

namespace ShiftStack
variable {c : Chart S ℝ} {a : γ → S.F} {s : γ → ℝ} {D : Deg C.Cut ℝ}
    {r : C.Stack γ} {U : C.Cut} (h : c.ShiftStack r a s D)
include h


theorem split (hu : D.Reg U) : r.Split U := (h.reg.mp hu).1

theorem proj (hu : D.Reg U) (i) : c.Reg (a i) ((r.pr i).map U) := (h.reg.mp hu).2 i

theorem le {i} (hu : c.Reg (a i) U) : U ≤ (r.part i).full :=
  h.eta i ▸ h.law.le hu

theorem len_proj [Fintype γ] (hu : D.Reg U) : len U = ∑ i, len ((r.pr i).map U) :=
  (congrArg len (h.split hu).box_eq.symm).trans (r.len_box fun i => h.le (h.proj hu i))

theorem box {x : γ → C.Cut} (hx : ∀ i, c.Reg (a i) (x i)) : D.Reg (r.box x) := by
  refine h.reg.mpr ⟨r.split_box x, fun i => ?_⟩
  rw [r.map_pr_box (fun j => h.le (hx j))]
  exact hx i

theorem sup {V} (hu : D.Reg U) (hv : D.Reg V) : D.Reg (U ⊔ V) := by
  refine h.reg.mpr ⟨(h.split hu).sup (h.split hv), fun i => ?_⟩
  rw [Arr.map_sup]
  exact h.law.sup (h.proj hu i) (h.proj hv i)

theorem same {D' : Deg C.Cut ℝ} {r' : C.Stack γ} {b : γ → S.F}
    (k : c.ShiftStack r' b s D') (hr : r = r')
    (he : ∀ i, (c.D (a i)).Same (c.D (b i))) : D.Same D' := by
  subst r'
  have hu {U} : D.Reg U ↔ D'.Reg U := by
    rw [h.reg, k.reg]; exact and_congr_right' (forall_congr' fun i => (he i).iff _)
  refine ⟨fun _ => hu, fun {_} hx => ?_⟩
  let := Fintype.ofFinite γ
  rw [h.deg hx, k.deg (hu.mp hx)]
  exact Finset.sum_congr rfl fun i _ => congrArg (· + _) ((he i).eq (h.proj hx i))

end ShiftStack

variable {c : Chart S ℝ} {f : C.Fil γ} {A : S.F}

def cellFrame (A : S.F) (f : C.Fil γ) (i : γ) : S.Free := ⟨A, f.cell i⟩

theorem GradeFrame.shiftStack [C.Ab] [FreeTheory] {T : Shell C} {d : Chart T ℝ} {B : T.F}
    {s : γ → ℝ} (h : c.GradeFrame s d f A B) (hc : c.Law) :
    c.free.ShiftStack f.stack (cellFrame A f) s (d.D B) := by
  have ok i := (FreeTheory.ok_iff hc (cellFrame A f i)).mpr
    ⟨h.valid.cell i, (h.valid.host i).trans h.base, h.filters.lo i, h.filters.hi i⟩
  refine ⟨FreeTheory.law hc, ok, h.valid.obj, ?_, ?_⟩
  · intro U
    change d.Reg B U ↔ _
    rw [h.reg]
    refine and_congr_right' (forall_congr' fun i => ?_)
    rw [free_reg, and_iff_right (ok i)]
    change _ ↔ _ ≤ (f.cell i).obj.full ∧ _
    rw [h.valid.obj i, ← f.stack.tgt_pr i, and_iff_right (Arr.map_le_full ..)]
    rfl
  · intro _ U hu
    rw [h.same.eq hu, Deg.gradeFil_deg]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fil.pull, (h.valid.cell i).len_pull (by rw [h.valid.obj i]; wt), Fil.lo, add_sub_cancel_right]
    rfl

end OAI.NumberTheory.BSD.RADCOM.Chart
