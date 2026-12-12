module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Question
public import Mathlib.Computability.Partrec
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.CoherentLogic
import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.EffectiveSyntax
import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Chase
import OAI.NumberTheory.Transcendence.Eff.StandardCode
import OAI.NumberTheory.Transcendence.Eff.Nonuniform

/-!
# Refutation search on numeral inputs

Via `Tableau.can_empty` (OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Chase.Search).

-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace Raw

open OAI.NumberTheory.Transcendence.Effective

namespace InLogic

open OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic

@[local effect] lemma data : Can L.data := by
  eff_change (enumerate Unit ∧ₑ decEqE Unit ∧ₑ
    (INPUT (_ : List Unit) (_ : Unit), enumerate ℕ ∧ₑ semiEqE ℕ))
  eff

lemma can_refute :
    Can (INPUT ls : List (Law L), semi (∀ M : Str L, ¬ M.Models (mem ls))) := by
  eff_intro ls
  eff_apply Tableau.can_empty
  · eff
  · eff_intro l
    unfold mem
    eff

lemma laws (ls : List (Law L)) : Eff ls := Can.of_enumerate (by eff) ls

@[local effect] lemma eff_i : Eff i := by
  eff_change getE ()
  eff

@[local effect] lemma eff_z : Eff z := by
  eff_change getE (0 : ℕ)
  eff

@[local effect] lemma eff_p : Eff p := by
  eff_change getE (0 : ℕ)
  eff

@[local effect] lemma eff_a (n : ℕ) : Eff (a n) := by
  eff_change getE (n+2)
  eff

@[local effect] lemma eff_Γ : Eff Γ := by
  eff_change getE [i,i]
  eff

variable (q : Question ℕ)

@[local effect] lemma can_num :
    Can (INPUT n, getE (term (q.num n))) := by
  eff_apply can_nat_induction (fun n => getE (term (q.num n)))
  · rw [Question.num, term, term]
    eff
  · eff_intro n _
    rw [Question.num, term]
    eff

@[local effect] lemma can_deny :
    Can (INPUT n k, getE (law (q.deny n k))) := by
  eff_intro n k
  simp only [Question.deny, Question.term, law, List.map_cons, List.map_nil, atom, term]
  eff

lemma can_yes (cs : List (Clause ℕ)) :
    Can (INPUT n k, semi (q.Yes cs n k)) := by
  have := laws (cs.map law)
  eff_intro n k
  rw [Question.Yes, inconsistent, List.map_cons]
  eff_apply can_refute
  eff

end InLogic

lemma mask (P : ℕ → ℕ → Prop) (h : Can (INPUT n k, semi (P n k))) :
    ∃ f : ℕ → Part ℕ, Partrec f ∧
      (∀ n k, k ∈ f n → P n k) ∧
      ∀ n, (∃ k, P n k) → (f n).Dom := by
  have s : Can (INPUT n, semi (∃ k, P n k)) := by eff
  obtain ⟨d,hd,hds⟩ := (can_input_iff _).mp s
  have e : Can (INPUT n, ALL _ : ∃ k, P n k, FIND k, P n k) := by
    eff_intro n hex
    eff_apply can_search _ _ hex <;> eff
  obtain ⟨g,hg,hgs⟩ := can_iff_partrec.mp e
  refine ⟨fun n => (d n).bind fun _ => g n, hd.bind (hg.comp .fst).to₂, ?_, ?_⟩
  · rintro n k ⟨⟨hdn,_⟩,he⟩
    obtain ⟨_,hk,hp⟩ := hgs n ((hds n).mp hdn)
    exact Part.mem_unique hk ⟨_,he⟩ ▸ hp
  · intro n hn
    obtain ⟨_,⟨hgn,_⟩,_⟩ := hgs n hn
    exact ⟨(hds n).mpr hn, hgn⟩

public theorem Question.search {S : Type*} (q : Question S) (cs : List (Clause S)) :
    ∃ f : ℕ → Part ℕ, Partrec f ∧
      (∀ n k, k ∈ f n → q.Yes cs n k) ∧
      ∀ n, (∃ k, q.Yes cs n k) → (f n).Dom := by
  obtain ⟨q',cs',e⟩ := q.relabel cs
  rw [← e]
  exact mask _ (InLogic.can_yes q' cs')

end Raw
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
