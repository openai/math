module
public import OAI.NumberTheory.EllipticRank.Particle.Game

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Game

variable (g : Game)

def arrivals (D : g.Plan) i := D.toFMeasure.bind fun a => g.challenge a i

/-- Generic inventory update with given reference x and presented row law D. -/
def rise (x : g.Lots) (D : g.Plan) (i : g.I) (μ : FMeasure g.C) : FMeasure g.C :=
  let keep := μ.density (fun c => 1 - g.Q x i c) (fun _ _ => sub_nonneg.mpr (g.Q_le ..))
  -- sum as bind (also cf MeasureOps)
  (FMeasure.count univ).bind fun b : Bool => if b then keep else g.arrivals D i

theorem eval_rise x D i μ f :
    (g.rise x D i μ).eval f =
      μ.eval (fun c => (1-g.Q x i c)*f c) + (g.arrivals D i).eval f := by
  simp [rise]

def advance (x : g.Lots) : g.Lots := fun i =>
  ⟨g.rise x (joint x) i (x i).toFMeasure, by
    rw [FMeasure.mass, g.eval_rise]
    simp only [mul_one, FMeasure.eval_sub, FProb.eval_const,g.eval_Q]
    exact sub_add_cancel _ _⟩

def seed : FProb g.C := .dirac Classical.ofNonempty

/-- Reference flow. -/
def x : g.Tape
  | 0 => fun _ => g.seed
  | t+1 => g.advance (x t)

abbrev q t := g.Q (g.x t)
abbrev dense t := joint (g.x t)

/-- Flow using presentations D. A priori masses can drift. -/
def float (D : ℕ → g.Plan) : ℕ → g.I → FMeasure g.C
  | 0 => fun _ => g.seed.toFMeasure
  | t+1 => fun i => g.rise (g.x t) (D t) i (float D t i)

theorem card_rise x D i μ :
    (g.rise x D i μ).supp.card ≤ μ.supp.card + D.supp.card*g.R := by
  have h : ∀ c ∈ (g.rise x D i μ).supp, c ∈ μ.supp ∪ (g.arrivals D i).supp := by
    refine on_supp _ fun f hf => ?_
    rw [eval_rise]
    exact add_eq_zero_iff_eq_neg.mpr (by
      rw [show (g.arrivals D i).eval f = 0 from ((g.arrivals D i).congr
        (fun _ h => hf _ (mem_union_right _ h))).trans (FMeasure.eval_zero _), neg_zero]
      refine (μ.congr ?_).trans μ.eval_zero
      intro c hc; rw [hf c (mem_union_left _ hc),mul_zero])
  exact (card_le_card (fun c => h c)).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_bind (fun a => g.sparse a i)) _))

theorem card_float (D : ℕ → g.Plan) (d : ℕ)
    (h : ∀ t, t < g.R → (D t).supp.card ≤ d)
    (t) (ht : t ≤ g.R) (i) :
    (g.float D t i).supp.card ≤ 1+t*(d*g.R) := by
  induction t with
  | zero =>
    have : g.seed.supp = {Classical.ofNonempty} := by
      ext; simp [FMeasure.mem_supp_iff,seed,FProb.dirac,FMeasure.weight]
    rw [float,this]; simp
  | succ t ih =>
    rw [float,Nat.succ_mul,← add_assoc]

    exact (g.card_rise ..).trans (Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_right _ (h t ht)))

/-- Time-wise tests on presentations to ensure a given inventory integral. -/
theorem due (t : ℕ) (i) (f : g.C → ℝ) :
    ∃ F : ℕ → g.Row → ℝ, ∀ D : ℕ → g.Plan,
      (∀ s, s < t → (D s).eval (F s) = (g.dense s).eval (F s)) →
      (g.float D t i).eval f = (g.x t i).eval f := by
  induction t generalizing f with
  | zero => exact ⟨0,fun _ _ => by rw [float,x]⟩
  | succ t ih =>
    obtain ⟨F,h⟩ := ih (fun c => (1-g.q t i c)*f c)
    refine ⟨fun s => if s = t then (fun a => (g.challenge a i).eval f) else F s,fun D hD => ?_⟩
    rw [float,x]
    change _ = (g.rise _ _ _ _).eval f
    rw [eval_rise,eval_rise]
    refine congrArg₂ (·+·) (h D (fun s hs => ?_)) ?_
    · simpa only [ite_eq_right hs.ne] using hD s (by omega)
    · have := hD t (by omega)
      simp at this; exact this
