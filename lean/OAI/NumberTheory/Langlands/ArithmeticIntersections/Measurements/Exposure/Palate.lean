module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Common
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.State
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Uniform
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.PrintedState
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.Enter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.Test

/-!
# Price-independent purchases from common printing
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Oscillator OC
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L]
variable {s : Scale} {f : Frame s}
local notation "D" => FixedScene f p N

open Filter
variable [Engine] [Nontrivial N] {P : UpgradeProgram p L} {a : Apt N}
variable (A : Printer P a) (t : ℝ) (r : P.R → QpBar p) (b : ℝ)

/-- As in `Vertical.Printer.PrintedState`, allowing scene to vary. -/
lemma across {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∀ c : LocalScene p N,
      Abode c (A.state c t r b) ε ((A.place c n r t id 1).finalKit b)
        (-(A.place c n r t id 1).offset) := by
  by_contra! h
  choose c hc using h
  let d : Stage p N (.fixed L) := ⟨.of atTop,id,tendsto_id.mono_left (Ultrafilter.of_le _),c,1⟩
  let hm := d.tail
  let z := A.stack d hm (fun _ => r) t id 1
  have ha : (z.buy b).Allows (fun n => A.state (d.c n) t r b) := by
    simpa using (A.allows_state (w := z.buy b)).mpr
      ⟨(z.in_buy b).ledger.holds,A.grade_paid hm 1 le_rfl⟩
  have hb : Probe.Approx d.U (z.price b) (fun n => (A.state (d.c n) t r b).val) := by
    simpa [z,A.state_val] using A.approxStack («D» := d) r b t id 1
  obtain ⟨n,h₁,h₂,h₃⟩ := ((ha ε he).and ((hb.le ε he).and (hb.ge ε he))).exists
  exact hc n ⟨(z.z n).good_final b,A.printed_final _ _ ..,h₂,h₃,h₁⟩

theorem common_printer (h : A.atlas.Uniform) :
    Common (fun c : D => A.state c.toLocalScene t r b) := by
  intro ε he
  rcases isEmpty_or_nonempty D with hg|⟨⟨j⟩⟩
  · exact ⟨.empty,0,fun c => isEmptyElim c⟩
  obtain ⟨n,hn⟩ := across A t r b he
  let z (c : D) := A.place c.toLocalScene n r t id 1
  refine ⟨(z j).finalKit b,-(z j).offset,fun c => ?_⟩
  obtain ⟨hk,hx,ho⟩ := h.same j c n
  have hk' : (z j).kit = (z c).kit :=
    congrArg (fun K : Kit s p N L => ((K.shift t).pull id).rename 1) hk
  have hx' : (z j).signal = (z c).signal :=
    congrArg (fun x : P.V → Signal p L => run (fun i l => MvPolynomial.rename (1 : Equiv.Perm Var) (x i l)) P.polynomial r) hx
  have ho' : (z j).offset = (z c).offset := ho
  have hK : (z j).finalKit b = (z c).finalKit b :=
    congrArg₂ (fun (K : Kit s p N L) y => K.add (full f (0,t) y b)) hk' hx'
  exact hK.symm ▸ (ho'.symm ▸ hn c.toLocalScene : Abode c.toLocalScene _ ε
    ((z c).finalKit b) (-(z j).offset))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
