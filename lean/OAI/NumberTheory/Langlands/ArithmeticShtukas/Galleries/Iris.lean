module

public import OAI.NumberTheory.Langlands.Low.Gear
public import OAI.NumberTheory.Langlands.Transverse.Simultaneous
public import OAI.NumberTheory.Langlands.Transverse.Tails
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Shade
public import OAI.CategoryTheory.Langlands.WindowTensor
import OAI.NumberTheory.Langlands.Low.Project
import OAI.NumberTheory.Langlands.Transverse.Strong.SimultaneousProof
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Simultaneous projection in either system convention, also on windows of repeat
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open CategoryTheory.Langlands

open scoped Ac
open MeasureTheory Transverse Low

variable {A : Type} [MeasurableSpace A]

section
variable [StandardBorelSpace A] (μ : Measure A) [IsProbabilityMeasure μ]

theorem iris [BaseStrongAPI] [BaseStrongOpAPI] (B : Base) [B.Valid] [B.R.NeutralTensor]
    (h : Tails (len B.R.N)) (X : B.R.N) :
    Nonempty (Simultaneous μ X) ∧ Nonempty (Simultaneous μ X.op) := by
  refine ⟨(BaseStrongAPI.strong B).simultaneous_label h _ _, ?_⟩
  have := measured_op B.R.N
  apply Strong.simultaneous_label (BaseStrongOpAPI.strong B)
  intro a ha
  obtain ⟨b,hb,e⟩ := h (fun i => (a i).unop) ha
  exact ⟨fun i => (b i).op, hb, fun i => ⟨(e i).some.op.symm⟩⟩

end

variable {μ : Measure A} [IsProbabilityMeasure μ]
variable {N C : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (F : TFun N (FB C)) {d : ℝ} (hd : 0 < d) {X : N}
    [StarTensor C] [wt : WindowTensor C] [ab : Abel C.op]
include wt ab

/-- MDS in passive width windows. -/
theorem focus (size : rank F = len N)
    (i : Simultaneous μ X) (p : Sb (win d (F X))) {s : Set A}
    (hs : MeasurableSet s) (t : ℝ) :
    (len C).profile (((eval F d).map (i.proj s)).push ((port F hd).cyl i.W p)).obj t =
      min ((len C).profile p.obj t) (μ.real s * len N X) := by
  have rank : Low.rank F i.W = 1 := size.symm ▸ i.battery
  have y : Low.rank F (i.summand s ⊗ₒ i.W) = len N (i.summand s) := by
    rw [size, len_tObj, i.battery, mul_one]
  rw [profile_project F hd rank, y, i.summand_len hs]
  · congr 1
    have h := profile_overlap F hd p (⊤ : Sb (win d (F i.W))) t
    have z : lcyl F hd X (⊤ : Sb (win d (F i.W))) = ⊤ := (port F hd).ten.lcyl_top X
    rw [z, inf_top_eq] at h
    let q : Sb (win d (F i.W)) := ⊤
    let e := (q.incl_monic.isIso (Mor.epic_iff_range.mpr q.range_incl)).iso
    rw [h, (len C).profile_iso e, (len C).profile_win]
    split
    · rw [show len C (win 1 (F i.W)) = 1 from rank, mul_one]
    · rename_i l
      have : d ≤ t := not_lt.mp fun h => l (max_lt h hd)
      rw [(len C).profile_killed (((killed_win ..).sub p).mono this), zero_mul]
  · rw [y, size]
    exact i.works hs

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
