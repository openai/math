module
public import OAI.NumberTheory.EllipticRank.Particle.Response

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open Finset
open scoped Classical

namespace Desk

variable {X : Type} {D : Desk X} {L : Ledger X}

theorem tree [Nonempty X] {c : Clock} (ok : c.OK)
    {Base : Ledger X} (b : Base ⊆ L)
    (reserve k : ℕ) (v : D.Viable L (c.span (reserve+k))) :
    ∃ f : List (Query X) → Ledger X,
      (∀ l, L ⊆ f l) ∧
      (∀ a b, a <+: b → f a ⊆ f b) ∧
      ∀ l, l.length ≤ k →
        D.Viable (f l) 3 ∧
        ∀ q ∈ l, q.Below c.N → D.Response c Base (f l) reserve q := by
  induction k generalizing L with
  | zero =>
    refine ⟨fun _ => L,by simp,by simp,?_⟩
    simp only [nonpos_iff_eq_zero, List.length_eq_zero_iff]
    rintro _ rfl
    exact ⟨v.weaken (ok.2.1.trans (ok.room _)),by simp⟩
  | succ k ih =>
    have step (q : Query X) :
        ∃ Z, L ⊆ Z ∧ D.Viable Z (c.span (reserve+k)) ∧
          (q.Below c.N → D.Response c Base Z (reserve+k) q) := by
      by_cases h : q.Below c.N
      · obtain ⟨_,l,g,r⟩ := respond (n := reserve+k) ok b v h
        exact ⟨_,l,g,fun _ => r⟩
      exact ⟨_,by rfl,v.weaken (ok.span_mono (by omega)), fun e => (h e).elim⟩
    choose Z s vi r using step
    choose f g m h using fun q => ih (b.trans (s q)) (vi q)

    let F : List (Query X) → Ledger X
      | [] => L
      | q :: l => f q l
    have low : ∀ l, L ⊆ F l
      | [] => by simp [F]
      | q :: l => (s q).trans (g q l)
    refine ⟨F,low,?_,?_⟩
    · rintro (_|⟨q,l⟩) _ ⟨w,rfl⟩
      · exact low _
      · exact m q l (l ++ w) ⟨w,rfl⟩
    · rintro (_|⟨q,l⟩) len
      · exact ⟨v.weaken (ok.2.1.trans (ok.room _)),by simp⟩
      · obtain ⟨vx,rs⟩ := h q l (Nat.le_of_succ_le_succ len)
        refine ⟨vx,fun j hj e => ?_⟩
        rcases List.mem_cons.mp hj with rfl|hj
        · exact (r j e).lift ok (g j l) (Nat.le_add_right _ _) le_rfl
        · exact rs j hj e
