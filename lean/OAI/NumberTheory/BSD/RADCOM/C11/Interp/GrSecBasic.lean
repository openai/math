module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Match
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecCom
import OAI.NumberTheory.BSD.RADCOM.Selector.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Linear

/-!
# Basic rules for graded sections
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.GrAssign

open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC AG

variable {Ω : Type*} {C : Ω → Sheet} {D : Sheet}
variable [∀ ω, (C ω).Linear KB] [D.Linear KB]
variable {X : (ω : Ω) → (C ω).Ob} {W : D.Ob}
variable {gr : GrAssign X W}

variable {I : Type} [Fintype I] (ops : (ω : Ω) → GaugeOp (X ω) I)

omit [D.Linear KB] in
theorem Keeps.grSec {p : W.End} (h : gr.Keeps p) (a w L d) (S : Finset Γ) :
    (p.cols S).arr.map (gr.grSec ops a w L d S) ≤ gr.grSec ops a w L d S :=
  h fun ω => (ops ω).sec_le_full ..

variable [∀ ω, (C ω).Length] [D.Length]

namespace Valid
variable (h : gr.Valid KB)
include h

theorem picks {ι κ : Type} [Finite ι] [Finite κ] {U V}
    (hu : ∀ ω, U ω ≤ ((X ω).cols ι).full)
    (hv : ∀ ω, V ω ≤ ((X ω).cols κ).full)
    (f : κ → ι)
    (hh : ∀ ω, ((X ω).sel f).map (U ω) ≤ V ω) :
    (W.sel f).map (gr.cut ι U) ≤ gr.cut κ V := by
  classical
  rw [W.sel_eq_mtrx KB]
  refine h.incl hu hv _ fun ω => ?_
  rw [← (X ω).sel_eq_mtrx]
  exact hh ω

theorem grSec_le_full (a w L d S) :
    gr.grSec ops a w L d S ≤ (W.cols S).full :=
  h.ok fun ω => (ops ω).sec_le_full ..

theorem res_grSec (a w L d) {S T : Finset Γ} (i : T ⊆ S) :
    (W.colsRes i).map (gr.grSec ops a w L d S) ≤ gr.grSec ops a w L d T :=
  h.picks (fun ω => (ops ω).sec_le_full ..) (fun ω => (ops ω).sec_le_full ..)
    _ (fun ω => ((ops ω).res_sec a w L d i).le)

variable [GaugeOp.SecService]

theorem len_grSec {L d} (hL : IsTwist L d) (hd : 0 < d)
    (a w) {S : Finset Γ} (hS : d < S.card) :
    len (gr.grSec ops a w L d S) = d * W.rk :=
  h.rank (fun ω => (ops ω).sec_le_full ..) _ (fun ω => (ops ω).len_sec hL hd a w hS)

theorem mul_grSec {L d L' d'} (hL : IsTwist L d) (hd : 0 < d)
    (hL' : IsTwist L' d') (hd' : 0 < d')
    {u} (hu : u ∈ code (L'-L)) (a w) (S : Finset Γ) [DecidableEq (↥S)] :
    (W.mtrx (Matrix.diagonal (fun x : S => u x))).map (gr.grSec ops a w L d S) ≤
      gr.grSec ops a w L' d' S :=
  h.incl (fun ω => (ops ω).sec_le_full ..) (fun ω => (ops ω).sec_le_full ..) _
    (fun ω => (GaugeOp.SecService.sec (ops ω)).mul_sec hL hd hL' hd' hu a w S)

end Valid

namespace Setup

variable {Λ : Type*} [Fintype Λ] {sel : Selector W.End Λ} {T : Λ → Matrix I I ℤ}
variable (h : gr.Setup sel T)
include h

omit [Fintype I] in
theorem stable {ι : Type} [Finite ι] {U}
    (hu : ∀ ω, U ω ≤ ((X ω).cols ι).full) :
    (sel.cols ι).Stable (gr.cut ι U) :=
  ⟨h.valid.ok hu, fun s => h.keeps s hu⟩

theorem stable_grSec (a w L d) (S : Finset Γ) :
    (sel.cols S).Stable (gr.grSec ops a w L d S) :=
  h.stable (fun ω => (ops ω).sec_le_full ..)

theorem moment_qval (w : I → ℤ) :
    ∑ t, len (sel.cut {t}) * (qval (T t) w : ℝ) = 0 := by
  simp only [qval_expand, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  calc
    _ = (∑ t, len (sel.cut {t}) * (T t i j : ℝ)) * (w i * w j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    _ = 0 := by rw [h.moment, zero_mul]

theorem sum_cost (w : I → ℤ) (d : ℤ) :
    ∑ t, ((d + qval (T t) w : ℤ) : ℝ) * len (sel.cut {t}) = d * W.rk := by
  simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, sel.sum_len_cut]
  simp only [mul_comm _ (len _), h.moment_qval, add_zero]

end Setup
end OAI.NumberTheory.BSD.RADCOM.C11.GrAssign
