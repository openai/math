module

public import OAI.Geometry.Langlands.EF.Shrink.Bank
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Deck
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Render
public import OAI.Geometry.Langlands.EF.Shrink.Estimate.Warm

/-!
# EF Shrink: split between stage semantics and planner realization

A `Kit` describes the main transition semantically, given a shear and marks.
Its free row choices produce small statistics; a cutoff on their totals and the
current exponent determines whether to contribute, and the totals determine
the placement. The new rack comes from patch stroke data; the new fine label
at a cell simply records all gathered data at this transition.

`Toolbox` asserts that every such transition can be realized by a Planner script,
including an implicit first step to select a good shear and marks.
No input about shapes, energy estimates or the replacement algebra here.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

open Page Planner

variable {s : Scale}

/-- Five statistics fed to the planner. -/
inductive Stat where
  | plus
  | minus
  | digit
  | energy (b : Bool)
deriving DecidableEq

instance : Fintype Stat where
  elems := {.plus, .minus, .digit, .energy false, .energy true}
  complete := by rintro (_|_|_|⟨_|_⟩) <;> simp

abbrev Tally := Stat → ℕ

namespace Tally

def place (t : Tally) : Bool :=
  decide (t (.energy true) ≤ t (.energy false))

def Accept (t : Tally) (B : ℕ) (j : ℤ) : Prop :=
  j.natAbs ≤ 2 * B ∧ t .plus ≤ 3 * B ∧ t .minus ≤ 8 * B ∧ t .digit ≤ B

/-- Exponent update (meaning as intended on accepted terms). -/
def adjust (t : Tally) (j : s.Cost) : s.Cost :=
  BitVec.ofNat _ (j.toNat + t .plus + t .digit - t .minus)

theorem exp_adjust {t : Tally} {B : ℕ} {j : s.Cost}
    (hh : 0 < s.h^2) (hB : 10 * B < 2^(s.h^2-1))
    (h : t.Accept B (s.exp j)) :
    s.exp (t.adjust j) = s.exp j + t .plus - t .minus + t .digit := by
  have eqn : 2^(s.h^2) = 2^(s.h^2-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel hh]
  have cast : (2 : ℤ)^(s.h^2-1) = ((2^(s.h^2-1) : ℕ) : ℤ) := by simp
  unfold Accept Scale.exp at h
  rw [cast] at h
  unfold Scale.exp adjust
  rw [cast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

end Tally

/-- Gathered metadata for a cell, recovered from its patch and the fine
state and choices at its gather slots. -/
abbrev Memo (d k r : ℕ) (X C : Type) :=
  Patch d k r × (Probe d k r → X × C)

variable {u k p d r : ℕ} {P : Type} {f : Fibration s (u+k)}

def Scene.memo {X C : Type} (M : Scene f p d P) (r)
    (x : Cell s → X) (c : Cell s → C) (v : Cell s) : Memo d k r X C :=
  (M.patch r v.1, fun i =>
    let w := ((M.gather r).src (v, i)).1
    (x w, c w))

-- Nested finite types of symbols.
set_option synthInstance.maxSize 512

open scoped Classical

variable {d' : ℕ} {A C : Type}

def Scene.render (M : Scene f p d P) (ink : Patch d k r → Stroke (Probe d k r) d' A) :
    Canvas s (Probe d k r) d' A :=
  ⟨M.gather r, fun n => ink (M.patch r n)⟩

/-- Semantic transition kit. The `legal` and `stat` fields are arbitrary
lookup rules, with bounded output statistics as a realization hypothesis. -/
structure Kit (S : Schema s d (u+k)) (p r d' : ℕ) (A C : Type) where
  paint : Bool → Patch d k r → Stroke (Probe d k r) d' A
  valid (b) (M : Scene S.fib p d S.P) : (M.render (paint b)).Valid (cut S.fib)
  legal : Memo d k r S.X C → Prop
  stat : Memo d k r S.X C → Tally
  width : Bool × Memo d k r S.X C → Fin d' → ℕ
  table : Bool × Memo d k r S.X C → (A × S.P → Wire) → Table d'
  ternary (y z o i) : |table y z o i| ≤ 1

variable {S : Schema s d (u+k)}

namespace Kit

variable [Fintype A] [Fintype C] (K : Kit S p r d' A C)

abbrev target : Schema s d' u where
  fib := cut S.fib
  P := A × S.P
  X := Bool × Memo d k r S.X C
  width := K.width
  table := K.table
  small := K.ternary

def floor (M : Scene S.fib p d S.P) (b : Bool) : K.target.Floor p :=
  Canvas.rack (K.valid b M) M.rack.pins

variable (M : Scene S.fib p d S.P) (x : Cell s → S.X) (c : Cell s → C)

def total : Tally :=
  fun i => ∑ v, K.stat (M.memo r x c v) i

def Pass (B : ℕ) (j : s.Cost) : Prop :=
  (∀ v, K.legal (M.memo r x c v)) ∧ (K.total M x c).Accept B (s.exp j)

def next (j : s.Cost) : K.target.State p :=
  let t := K.total M x c
  ((t.adjust j, K.floor M t.place), fun v => (t.place, M.memo r x c v))

def act (B : ℕ) (j : s.Cost) (F : K.target.State p → ℚ) : ℚ :=
  ∑ c, if K.Pass M x c B j then F (K.next M x c j) else 0

end Kit

/-- Enough spread by shear and correct marking. -/
def Warm (S : Schema s d (u+k)) (h : ℝ) (M : Scene S.fib p d S.P) (x : Cell s → S.X) : Prop :=
  Estimate.Warm h (fun v : M.V => M.mark v.1.1)
    (fun v i a => S.width (x (M.loc (v, a))) i)

variable [Fintype A] [Fintype C]

def Kit.Realized (K : Kit S p r d' A C) (B : ℕ) (h : ℝ) : Prop :=
  ∃ op, Script (S.bank p) (K.target.bank p) 2 op ∧
    ∀ (j : s.Cost) (floor : S.Floor p) x, ∃ mark shear,
      let M := Scene.mk floor mark shear
      Warm S h M x ∧ ∀ F, op F ((j, floor), x) = K.act M x B j F

/-- Planner realization principle at one scale. Constants frozen:
degree `d`, copied bits `k`, radius `r`, degree `d'`, pin-slot prefices `A`. -/
def ToolboxAt (s : Scale) (d k r d' : ℕ) (A : Type) [Fintype A] : Prop :=
  ∀ {u p : ℕ} {C : Type} [Fintype C] {S : Schema s d (u+k)}
    (K : Kit S p r d' A C) (B : ℕ) (h : ℝ),
    u ≤ s.b → S.Fits (s.b^2) → K.target.Fits (s.b^2) →
    Fintype.card C ≤ 2^(s.b^2) → (∀ m i, K.stat m i ≤ s.b^100) →
    B ≤ s.e^3 → K.Realized B h

open Filter

/-- Planner realization principle. -/
def Toolbox : Prop :=
  ∀ (d k r d' : ℕ) (A : Type) [Fintype A] (L : ℕ), 100 ≤ L →
    ∀ᶠ n in atTop, ToolboxAt ⟨L, n⟩ d k r d' A

end Motion

end OAI.Geometry.Langlands.EF.Shrink
