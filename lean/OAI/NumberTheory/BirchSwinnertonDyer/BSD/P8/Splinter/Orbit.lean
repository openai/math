module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Splinter.Stencil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Strong

/-!
# The arithmetic formula for orbit products
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Splinter

open Common CategoryTheory
open scoped TensorProduct

open P5.Joint.Channels
open scoped ComplexOrder

private structure Played (v : Ink) (c : ℂ) : Prop where
  good : v.1.Good (-1/2)
  lead : HasLead v.1.L v.2.toAdd c

private lemma Played.one : Played 1 1 :=
  ⟨.one, (HasLead.const one_ne_zero).congr (fun z _ => (Euler.L_one z).symm)⟩

private lemma Played.mul {v w : Ink} {a b : ℂ} (h : Played v a) (k : Played w b) :
    Played (v*w) (a*b) := by
  refine ⟨h.good.mul k.good, ?_⟩
  change HasLead (v.1*w.1).L ((v.2.toAdd+w.2.toAdd : ℕ) : ℤ) (a*b)
  rw [Nat.cast_add]
  exact (h.lead.mul k.lead).congr fun _ hz => (h.good.L_mul k.good (by linarith)).symm

private lemma Played.prod {ι : Type*} (s : Finset ι) {v : ι → Ink} {c : ι → ℂ}
    (h : ∀ i, Played (v i) (c i)) : Played (∏ i ∈ s, v i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Played.one
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi]; exact (h i).mul ih

private lemma Played.pow {v : Ink} {a : ℂ} (h : Played v a) (n : ℕ) :
    Played (v^n) (a^n) := by
  induction n with
  | zero => simpa using Played.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

variable {A : AV ℚ}

private lemma rich (e : EndC A) (he : IsIdempotentElem e) : ∃ c, Played (voice A e) c := by
  have h : ∃ c, HasLead (A.projEuler e).L (A.projRank e) c := by
    exact (P8.projected A e he).1
  exact h.imp fun _ hc => ⟨A.eulerCompatible.proj_good he, hc⟩

private lemma tuned (A : AV ℚ) : Played (voice A 1) A.B := by
  obtain ⟨c, h⟩ := rich (A := A) 1 .one
  have k : HasLead (voice A 1).1.L A.rank A.B := by
    change HasLead (A.projEuler 1).L _ _
    rw [A.eulerCompatible.proj_one]
    exact P7.strong_bsd A
  rwa [← (h.lead.unique k).2]

variable {T : Type*} [Fintype T] (e : T → EndC A) (he : ∀ t, IsIdempotentElem (e t))
    (stable : Stable e)

include he stable

private lemma pos {c : T → ℂ} (h : ∀ t, Played (voice A (e t)) (c t)) :
    0 < ∏ t, c t := by
  have real : (∏ t, voice A (e t)).1.IsReal := by
    let g := Complex.conjAe.restrictScalars ℚ
    obtain ⟨π, hπ⟩ := stable g
    intro v
    rw [Prod.fst_prod, Finset.prod_apply, Polynomial.map_prod]
    refine Fintype.prod_equiv π _ _ fun t => ?_
    rw [← voice_conj ((he t).map _) (he _) (hπ t)]
    exact A.eulerCompatible.proj_map (he t) v _
  have p := Played.prod Finset.univ h
  exact p.lead.pos fun _ hx => p.good.L_pos real (by linarith)

theorem orbit :
    ∃ c : T → ℂ,
      (∀ t, HasLead (A.projEuler (e t)).L (A.projRank (e t)) (c t)) ∧
      (0 < ∏ t, c t) ∧
      ∀ (P : Palette (EndQ A)) (m : Masks P) n q, Cover P e n q →
        (∏ t, c t)^n = ∏ j, ((m j).obj.B : ℂ) ^ q j := by
  choose c h using fun t => rich _ (he t)
  refine ⟨c, fun t => (h t).lead, pos e he stable h, ?_⟩
  intro P m n q cover
  have played := (Played.prod Finset.univ h).pow n
  rw [voice_power P e he m cover] at played
  exact (played.lead.unique (Played.prod Finset.univ fun j => (tuned _).pow (q j)).lead).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Splinter
