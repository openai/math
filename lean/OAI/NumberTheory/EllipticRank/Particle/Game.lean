module
public import OAI.NumberTheory.EllipticRank.Particle.Joint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

structure Budget (e M : ℝ) (n R : ℕ) : Prop where
  pos : 0 < e
  small : e ≤ 1
  one : 1 ≤ M
  two : 2 ≤ R
  many : n ≤ R
  detail : 16*n*M ≤ e*R

structure Game where
  I : Type
  C : Type
  [finite : Fintype I]
  [species : Nonempty I]
  [choices : Nonempty C]
  R : ℕ
  e : ℝ
  M : ℝ
  ok : Budget e M (Fintype.card I) R
  challenge : (I → C) → I → FMeasure C
  sparse a i : (challenge a i).supp.card ≤ R
  one a : ∑ i, (challenge a i).mass = 1

attribute [instance] Game.finite Game.species Game.choices

namespace Game

variable (g : Game)

abbrev n := Fintype.card g.I
abbrev Row := g.I → g.C
abbrev Cost := g.I → g.C → ℝ
abbrev Plan := FProb g.Row
abbrev Lots := g.I → FProb g.C
abbrev Tape := ℕ → g.Lots

theorem Mpos : 0 < g.M := lt_of_lt_of_le zero_lt_one g.ok.one

instance : NeZero g.R := ⟨(show 0 < g.R from lt_of_lt_of_le (by decide) g.ok.two).ne'⟩

def Box (w : g.Cost) := ∀ i c, w i c ∈ Set.Icc 1 g.M

def hit (i : g.I) (a : g.Row) := (g.challenge a i).mass

theorem hit_nonneg i a : 0 ≤ g.hit i a := (g.challenge ..).mass_nonneg

theorem hit_le i a : g.hit i a ≤ 1 :=
  (single_le_sum (fun j _ => g.hit_nonneg j a) (mem_univ i)).trans_eq (g.one a)

/-- Incurred cost. -/
def incur (w : g.Cost) (a : g.Row) := ∑ i, g.hit i a * w i (a i)

/-- Rival cost. -/
def rival (w : g.Cost) (a : g.Row) := ∑ i, (g.challenge a i).eval (w i)

def Claim (w : g.Cost) (a : g.Row) :=
  (1+g.e) * g.rival w a ≤ g.incur w a

/-- Conditional probability. -/
def Q (y : g.Lots) (i : g.I) (c : g.C) :=
  (joint y).eval fun a => g.hit i (Function.update a i c)

theorem Q_nonneg y i c : 0 ≤ g.Q y i c :=
  (joint y).nonneg (fun _ => g.hit_nonneg _ _)

theorem Q_le y i c : g.Q y i c ≤ 1 := eval_le _ fun _ => g.hit_le _ _

theorem eval_Q (y : g.Lots) i : (y i).eval (g.Q y i) = (joint y).eval (g.hit i) :=
  (resample y y i (fun _ _ => rfl) _).symm

theorem eq_Q (x y : g.Lots) (i) (h : ∀ j, j ≠ i → x j = y j) : g.Q x i = g.Q y i := by
  funext c
  unfold Q
  rw [resample x y i h]
  simp

theorem incur_joint (y : g.Lots) (w : g.Cost) :
    (joint y).eval (g.incur w) = ∑ i, (y i).eval (fun c => g.Q y i c * w i c) := by
  unfold incur
  rw [FMeasure.eval_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [resample y y i (fun _ _ => rfl)]
  simp only [Function.update_self, eval_mul_right]
  rfl
