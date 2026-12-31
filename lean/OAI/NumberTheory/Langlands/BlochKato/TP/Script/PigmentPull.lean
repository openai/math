module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Restricting to a wire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED
open scoped Scalar

variable {V : Type}
variable {C : Ac.{0}} [Abel C] {X Y : C}

namespace Pigment

variable (γ : Pigment V Y)

/-- Restrict columns along a wire inclusion. -/
def pull (f : Mor X Y) : Pigment V X :=
  fun l => (bipro.map (fun _ => f)).pull (γ l)

theorem pull_col (f : Mor X Y) (l : Lens V) (x : l.Index → El X) :
    (γ.pull f).col l x ↔ γ.col l (fun i => f (x i)) := by
  rw [col, pull, Mor.mem_pull, bipro.map_tuple]
  rfl

theorem push_pull (f : Mor X Y) (l : Lens V) :
    (bipro.map (fun _ => f)).push (γ.pull f l) = γ.clip l f.range := by
  rw [pull, Mor.push_pull, bipro.range_map, clip]

variable {f : Mor X Y}

theorem sb_pull [Measured C] (hf : f.Monic) (l : Lens V) :
    (len C).sb (γ.pull f l) = γ.cost l f.range := by
  rw [cost, ← γ.push_pull]
  exact ((len C).sb_push_monic ((bipro.monic_map_iff _).mpr (fun _ => hf)) _).symm

variable {γ} {l : Lens V}

theorem Trace.pull (h : γ.Trace l f.range) (hf : f.Monic) :
    l.shadow (γ.pull f l) = ⊤ := by
  apply hf.push_injective
  rw [Mor.push_top, ← h, ← γ.push_pull, Lens.shadow, Lens.shadow, Mor.push_sup]
  simp only [← Mor.seq_push, bipro.map_proj]

theorem Detect.pull (h : γ.Detect l) (hf : f.Monic) :
    (γ.pull f).Detect l := by
  intro x hx hb
  rw [pull_col] at hx
  have z := h _ hx (by simp [hb])
  funext i
  apply hf
  simpa using congrFun z i

end Pigment

variable [Scalar C] {f : Mor X Y} {γ : Pigment V Y} {ι : Type} [Fintype ι] [DecidableEq ι]
  {ls : ι → Lens V} {l : Lens V}
variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]

theorem VanishLaw.pull (h : VanishLaw γ.col ls) (hf : f.Monic) :
    VanishLaw (γ.pull f).col ls := by
  intro c hc u hu
  apply hf
  simp only [Mor.map_sum, Scalar.act_smul, Mor.map_zero]
  exact h c hc (fun s => f (u s)) (fun i s => (γ.pull_col ..).mp (hu i s))

theorem HitLaw.pull (h : HitLaw γ.col ls l) (f : Mor X Y) :
    HitLaw (γ.pull f).col ls l := by
  intro c hc u hu
  rw [γ.pull_col]
  simp only [Mor.map_sum, Scalar.act_smul]
  exact h c hc (fun s => f (u s)) (fun i s => (γ.pull_col ..).mp (hu i s))

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
