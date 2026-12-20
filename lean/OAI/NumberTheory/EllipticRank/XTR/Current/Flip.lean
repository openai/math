module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Action
public import OAI.NumberTheory.EllipticRank.XTR.Current.Kit

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

namespace Core
variable {U R : Type}

/-- XOR translation. -/
def flip (a : R → U → Bool) : Equiv.Perm (R → U → Bool) :=
  Function.Involutive.toPerm (fun x r i => xor (x r i) (a r i)) (by intro x; funext; simp)

@[simp] theorem flip_app (a x : R → U → Bool) (r i) :
    flip a x r i = xor (x r i) (a r i) := rfl

end Core

open scoped Classical
variable {U R : NSA.Obj.{0}}

@[internal] def flip (a : Tape U R) : HPerm (Tape U R) := ★(Core.flip a)

@[simp] theorem flip_flip (a x : Tape U R) : flip a (flip a x) = x := by
  standardize; funext; simp

@[internal] def single (i : U) (b : Packet R) : HPerm (Tape U R) :=
  ★(Core.flip fun r j => if j = i then b r else false)

@[simp] theorem single_single (i : U) (b : Packet R) (x : Tape U R) :
    single i b (single i b x) = x := by standardize; funext; simp

@[internal] def column (i : U) (x : Tape U R) : Packet R := ★(fun r => x r i)

/-- Column permutation. -/
def ren (p : HPerm U) : HPerm (Tape U R) := align (sew p)
@[legal] theorem legal_ren : Legal (@ren) := by unfold ren; legal

theorem ren_column (p : HPerm U) (x : Tape U R) r i :
    ren p x r (p i) = x r i := by unfold ren; standardize; simp [Equiv.arrowCongr_apply]

theorem ren_mul (p q : HPerm U) :
    ren (p*q) = ren (R:=R) p * ren q := by
  apply HEquiv.ext; intro x
  unfold ren; standardize; rfl

theorem single_rename (p : HPerm U) (i : U) (b : Packet R) :
    single (p i) b = ren p * single i b * (ren p)⁻¹ := by
  rw [← mul_inv_eq_iff_eq_mul]
  apply HEquiv.ext; intro x
  unfold ren; standardize; funext; simp [Equiv.arrowCongr_apply,Equiv.symm_apply_eq]

@[internal] def mask (S : HFinset U) (a : Tape U R) : Tape U R :=
  ★(fun r i => if i ∈ S then a r i else false)

@[internal] def flipIn (S : HFinset U) (a : Tape U R) : HPerm (Tape U R) :=
  ★(Core.flip fun r i => if i ∈ S then a r i else false)

theorem flipIn_apply (S : HFinset U) (a x : Tape U R) :
    flipIn S a x = flip (mask S a) x := by standardize; rfl


@[internal] def flipPart (s : IPred U) (a : Tape U R) : HPerm (Tape U R) :=
  ★(Core.flip fun r i => if s i then a r i else false)

variable [Testable (Tape U R)] {X : Tape U R → V.Flag} (lx : Legal X)

include lx

theorem cost_single (p : HPerm U) (i : U) (b : Packet R) :
    cost X (single (p i) b) ≤ 6 * cost X (ren p) + 4 * cost X (single i b) := by
  rw [single_rename]
  apply (cost_comp lx _ _).trans
  rw [cost_inv lx]
  linarith only [cost_comp lx (ren p) (single i b)]

open IPred hiding cost
theorem cost_flip [G.Small U] (a : Tape U R) :
    cost X (flip a) ≤ Scale.sum (fun i => cost X (single i (column i a))) := by
  rw [show flip a = flipPart fullP a from by standardize; simp]
  refine cost_sections lx (fun s => flipPart s a) _ ?_ (fun _ _ => single_single ..) ?_
  · apply HEquiv.ext; intro; standardize; funext; simp
  · intro s j k x
    standardize with k
    constructor <;> funext r i <;> by_cases e : i = j <;> simp [e,k]

theorem cost_mask [G.Small U] (S : HFinset U) (a : Tape U R)
    {b : G.R} (h : ∀ i, i ∈ S → ∀ p, cost X (single i p) ≤ b) :
    cost X (flipIn S a) ≤ G.res (HFinset.card S) * b := by
  rw [show flipIn S a = flip (mask S a) from HEquiv.ext (flipIn_apply S a)]
  apply (cost_flip lx _).trans
  rw [← Scale.sumOn_const, ← Scale.sum_mask (by legal) (fun _ => Iff.rfl) (by legal)]
  focus_sum; intro i
  split
  · next m => exact h i m _
  · next m =>
      rw [show single i (column i (mask S a)) = 1 from ?_, cost_one]
      apply HEquiv.ext; intro; standardize with m; funext; simp [m]

theorem cost_all (S : HFinset U)
    (h : ∀ i, i ∈ S) :
    variance X = ravg (fun a => cost X (flipIn S a)) := by
  unfold cost variance
  rw [ravg_swap (fun a x => e (X x) (X (flipIn S a x)))]
  focus_sum; intro x
  rw [← ravg_equiv (flip x) _]
  focus_sum; intro a
  rw [show flipIn S a x = flip x a from by standardize with h; funext; simp [h,Bool.xor_comm]]
  rfl
