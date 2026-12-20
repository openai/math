module
public import OAI.NumberTheory.EllipticRank.Particle.Bill
public import OAI.NumberTheory.EllipticRank.Particle.Thin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Game

variable (g : Game)

def Cert (B : ℝ) (N : ℕ) (y : g.Tape) :=
  (∀ t, t < g.R → ∀ i, (y t i).supp.card ≤ N) ∧
  ∃ docket : Finset g.Row, docket.card ≤ N ∧
    ∀ w, g.Box w → (∀ a ∈ docket, g.Claim w a) → g.bill y w ≤ g.R*B

def Can (B : ℝ) (H : ℕ) :=
  ∀ {K : Type} [Fintype K] (f : K → ℕ → g.I → g.C → ℝ),
    ∃ y : g.Tape,
      g.Cert B ((Fintype.card K + 1)*H) y ∧
      ∀ t, t < g.R → ∀ i k, (y t i).eval (f k t i) = (g.x t i).eval (f k t i)

theorem can_zero : g.Can (g.M + 1/2) g.R := by
  intro K _ f
  choose y _ h e using fun t i => thin (g.x t i)
    (fun k : Option K => k.elim (g.q t i) (fun j => f j t i))
  refine ⟨y,⟨?_,∅,by simp, fun w hw _ => ?_⟩, fun t _ i k => e _ _ (some k)⟩
  · intro t _ i
    refine (h t i).trans ?_
    rw [Fintype.card_option]
    nlinarith [g.ok.two]
  · rw [← g.bill_flat (fun t _ i => e t i none)]
    exact g.bill_mono _ fun i c => (hw i c).2.trans (le_add_of_nonneg_right (by norm_num))

theorem finish {B H} (can : g.Can B H) (lt : B < 1) :
    ∃ docket : Finset g.Row, docket.card ≤ 2*H ∧
      ∀ w, g.Box w → (∀ a ∈ docket, g.Claim w a) → False := by
  obtain ⟨y,⟨-,d,h,c⟩,e⟩ := can (fun _ : Unit => g.q)
  refine ⟨d,h,fun w hw hd => ?_⟩
  have h₁ := g.bill_mono y (w := fun _ _ => 1) fun i u => (hw i u).1
  rw [g.bill_flat (fun t ht i => e _ ht _ ())] at h₁
  exact lt.not_ge ((le_of_mul_le_mul_left (h₁.trans (c w hw hd)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))))
