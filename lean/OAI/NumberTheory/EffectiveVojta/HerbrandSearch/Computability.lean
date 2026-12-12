module

public import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Validity
public import Mathlib.Computability.Partrec
import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Completeness
import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Soundness
import OAI.NumberTheory.Transcendence.Effective.StandardCode

/-!
# Correctness and computability of the validity test

For fixed theory, query and clock the test is computable uniformly in the
numeric parameters and the stage cutoff.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch

open OAI.NumberTheory.Transcendence.Effective
open Herbrand

public theorem exists_check (c : Clock) (φ ψ : Fm) (p : ℕ × ℕ) :
    (∃ n, check c φ ψ p n = true) ↔ Valid c φ ψ p :=
  ⟨fun ⟨_, h⟩ => sound h, complete⟩

/-! ## Effective operations on tests -/

noncomputable local instance : ERep Test where
  task t := getE t.support ∧ₑ getE t.eval

@[local effect] theorem eff_support : Eff Test.support := by
  eff_intro (t, h)
  eff_rep at h
  eff

@[local effect] theorem eff_eval : Eff Test.eval := by
  eff_intro (t, h)
  eff_rep at h
  eff

@[local effect] theorem eff_lit : Eff Test.lit := by
  eff_intro b i
  unfold Test.lit
  eff_rep
  eff

@[local effect] theorem eff_lift : Eff Test.lift := by
  eff_intro f p q
  unfold Test.lift
  eff_rep
  eff

@[local effect] theorem eff_top : Eff Test.top := by
  unfold Test.top
  eff_rep
  eff

@[local effect] theorem eff_and : Eff Test.and := by unfold Test.and; eff
@[local effect] theorem eff_or : Eff Test.or := by unfold Test.or; eff
@[local effect] theorem eff_imp : Eff Test.imp := by unfold Test.imp; eff
@[local effect] theorem eff_meet : Eff Test.meet := by unfold Test.meet; eff
@[local effect] theorem eff_setBit : Eff Test.setBit := by unfold Test.setBit; eff
@[local effect] theorem eff_options : Eff Test.options := by unfold Test.options; eff
@[local effect] theorem eff_feasible : Eff Test.feasible := by unfold Test.feasible; eff

/-! ## Computing ground terms -/

@[local effect] theorem eff_pack : Eff pack := by unfold pack; eff
@[local effect] theorem eff_term : Eff term := by unfold term; eff
@[local effect] theorem eff_witness : Eff witness := by unfold witness; eff

@[local effect] theorem eff_con : Eff ground.con := by simp only [ground]; eff
@[local effect] theorem eff_un : Eff ground.un := by simp only [ground]; eff
@[local effect] theorem eff_bin : Eff ground.bin := by simp only [ground]; eff

@[local effect] theorem eff_term_eval (t : Tm) : Eff (t.eval ground) := by
  induction t <;>
    eff_intro e <;>
    rw [Tm.eval] <;>
    eff

@[local effect] theorem eff_num (c : Clock) : Eff (c.num ground) := by
  eff_rec ih on n => n
  eff_destruct! n with [] [m]
  · rw [Clock.num]
    eff
  · rw [Clock.num]
    eff_have := ih m (Nat.lt_succ_self m)
    · eff
    · eff

/-! ## Game and goals -/

@[local effect] theorem eff_game (φ : Fm) : Eff (fun n => game n φ) := by
  induction φ <;>
    eff_intro n b path e <;>
    rw [game] <;>
    eff

@[local effect] theorem eff_eqTest : Eff eqTest := by unfold eqTest; eff
@[local effect] theorem eff_truthTest : Eff truthTest := by unfold truthTest; eff
@[local effect] theorem eff_laws : Eff laws := by unfold laws; eff
@[local effect] theorem eff_congrTest : Eff congrTest := by unfold congrTest; eff

@[local effect] theorem eff_goal (c : Clock) (φ ψ : Fm) : Eff (goal c φ ψ) := by
  unfold goal
  eff

public theorem computable_check (c : Clock) (φ ψ : Fm) : Computable₂ (check c φ ψ) := by
  apply eff_iff_computable.mp
  unfold check
  eff

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
