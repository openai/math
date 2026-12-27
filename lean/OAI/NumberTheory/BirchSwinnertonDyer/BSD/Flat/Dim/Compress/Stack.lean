module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Plan

/-!
# Stacks of devices: the semantic step

Bundle a family of devices with powers, histories, log etc. in
a stack. Its value is the power-weighted sum at an input index.
No assumptions on the log here; the algebraic transitions do not care.

We prove the precision effects of trimming the stack at a given power,
and of rewriting according to a plan. The number of histories
will be kept ≤ `2^(c*E)` at this level. The script will use many
steps, but even after precision loss in composing it will have
the precision needed at the output.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical
open Rows RowAPI

/-- The precision unit. -/
def tick (p : Params) : ℕ := p.c * p.E

structure Stack (p : Params) (P : Type) where
  shape : Shape p.rLo
  Z : Type
  [fz : Finite Z]
  code : ISA shape.Slot Z
  Ω : Type
  [fin : Fintype Ω]
  j : Ω → p.InExp
  n : Ω → Device shape P code
  e : Ω → ℤ
  log : Log p Ω

attribute [instance] Stack.fz Stack.fin

namespace Stack
variable {p : Params} {P : Type}
variable (s : Stack p P)

def Plays (b : Board) (c : ℕ) := s.log.Plays b c s.j s.n s.e

def value (i : p.InExp) (pins : P × p.Low → Msg) : ℚ :=
  ∑ ω, if s.j ω = i then 2^(s.e ω) * (s.n ω).eval pins else 0

def Near (z : ℤ) (t : Stack p P) :=
  ∀ i pins, Through z (s.value i pins) (t.value i pins)

def Few := Fintype.card s.Ω ≤ 2 ^ tick p

variable {s} {z : ℤ} {t u : Stack p P}

lemma Near.trans (h : s.Near z t) (g : t.Near z u) : s.Near (z-1) u :=
  fun _ _ => (h ..).trans (g ..)

lemma Near.mono (h : s.Near z t) {y} (le : y ≤ z) : s.Near y t :=
  fun _ _ => (h ..).mono le

lemma Near.refl (s : Stack p P) (z : ℤ) : s.Near z s := fun _ _ => .refl _

variable (s)

/-! ## Power trimming -/

@[instance_reducible] def trim (r : ℕ) : Stack p P where
  shape := s.shape
  Z := s.Z
  code := s.code
  Ω := {ω // (s.e ω).natAbs ≤ r}
  j := s.j ∘ Subtype.val
  n := s.n ∘ Subtype.val
  e := s.e ∘ Subtype.val
  log := s.log.pull Subtype.val

lemma trim_power (r) (ω : (s.trim r).Ω) : ((s.trim r).e ω).natAbs ≤ r := ω.prop

lemma trim_keys (r) : Device.keys (s.trim r).n ⊆ Device.keys s.n :=
  fun _ ⟨ω,v,h⟩ => ⟨ω.val,v,h⟩

variable {s} {r : ℕ}

lemma Plays.trim {b c} (h : s.Plays b c)
    (bound : ∀ ω, (s.e ω).natAbs < b.cap 10) (hr : r < 2^b.H) :
    (s.trim r).Plays b (c+b.tier 4) :=
  Log.Plays.clip h bound hr

lemma Few.trim (h : s.Few) : (s.trim r).Few :=
  (Fintype.card_subtype_le _).trans h

lemma sweep {Ω : Type} [Fintype Ω] (q : Ω → Prop) [DecidablePred q]
    (x : Ω → ℚ) :
    ∑ v : Subtype q, x v = ∑ ω, if q ω then x ω else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) x).symm

lemma Few.near_trim (h : s.Few)
    (vol : ∀ ω, (s.n ω).volume + 8 * tick p ≤ r) :
    s.Near (7*tick p) (s.trim r) := by
  intro i pins
  have cut : (s.trim r).value i pins = _ :=
    sweep (fun ω => (s.e ω).natAbs ≤ r)
      (fun ω => if s.j ω = i then 2^(s.e ω) * (s.n ω).eval pins else 0)
  rw [cut,show (7*tick p : ℤ) = 8*tick p - tick p by omega]
  refine Through.sum h fun ω => ?_
  by_cases he : s.j ω = i
  · simp only [_root_.ite_eq_left he]
    have iff : (s.e ω).natAbs ≤ r ↔ |s.e ω| ≤ (r:ℤ) := by rw [abs_le]; omega
    simp only [iff]
    specialize vol ω
    exact Through.clip (by omega) ((s.n ω).eval_int _) (((s.n ω).eval_pow _).mono (by omega))
      (fun _ => .refl _)
  · simp [he]

end Stack


/-! ## The plan as a stack transition -/

variable {p : Params} {m : Motif} {S : Shape p.rLo} {f : Frame m S} {P Z : Type}
variable {a : ISA S.Slot Z} {k : Book m}
variable {b : Board} {Ω : Type}

namespace Plan
set_option synthInstance.maxSize 300
variable [Fintype Ω]
variable (r : Plan Ω f P a k) (j : Ω → p.InExp)

section
variable [Finite Z]

@[instance_reducible] def before (l : Log p Ω) : Stack p P where
  shape := S
  Z := Z
  code := a
  Ω := Ω
  j := j
  n := r.n
  e := r.e
  log := l

@[instance_reducible] def after (l' : Log p r.Next) : Stack p P where
  shape := f.dst
  Z := f.Seat × Z
  code := f.code a k r.h
  Ω := r.Next
  j v := j v.1.1.1
  n := r.out
  e := r.total
  log := l'

end

variable (i : p.InExp) (pins : P × p.Low → Msg)

def contribution (t : r.Offer) :=
  if j t.1 = i then 2 ^ r.e t.1 * (r.bid t).term pins r.h else 0

omit [Fintype Ω] in
lemma contribution_eq (t : r.Chosen) :
    (∑ d, if j t.1.1 = i then 2 ^ r.total ⟨t,d⟩ * (r.out ⟨t,d⟩).eval pins else 0) =
      r.contribution j i pins t.1 := by
  by_cases h : j t.1.1 = i
  · simp only [contribution, h, ↓reduceIte, Bid.term, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [total, zpow_add₀ (by decide),mul_assoc]
    rfl
  · simp [contribution,h]

variable [Finite Z]

lemma after_value (l' : Log p r.Next) :
    (r.after j l').value i pins =
      ∑ ω, if j ω = i then 2 ^ r.e ω * (r.job ω).expansion pins k r.h r.B r.X else 0 := by
  change (∑ v : r.Next,
    if j v.1.1.1 = i then 2 ^ r.total v * (r.out v).eval pins else 0) = _
  rw [Fintype.sum_sigma]
  simp_rw [contribution_eq]
  rw [Stack.sweep r.OK, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : j ω = i
  · rw [_root_.ite_eq_left h, Job.expansion, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [contribution, _root_.ite_eq_left h, mul_ite, mul_zero]
    rfl
  · simp [contribution,h]

theorem near (l : Log p Ω) (l' : Log p r.Next)
    (few : (r.before j l).Few)
    {A d R : ℕ} (rate : Expansion.rate A d r.B ≤ R)
    (valid : k.Valid R)
    (mass : ∀ ω, (r.job ω).mass k ≤ A * r.X)
    (merge : ∀ t : r.Offer, (r.bid t).CanMerge r.h)
    (budget : ∀ ω, 8 * tick p + 3 * (r.n ω).volume + (r.e ω).natAbs ≤ d * r.X) :
    (r.before j l).Near (7 * tick p) (r.after j l') := by
  intro i pins
  rw [after_value, show (7*tick p : ℤ) = 8*tick p - tick p by omega]
  change Through _ (∑ ω, if j ω = i then 2 ^ r.e ω * (r.n ω).eval pins else 0) _
  refine Through.sum (ι := Ω) few fun ω => ?_
  split
  · have h := (r.job ω).rewrite pins r.h rate valid (mass ω) (fun t _ => merge ⟨ω,t⟩)
    refine (h.mul_left (l:=((r.e ω).natAbs : ℤ))
      (High.two_zpow.mono (by omega)) (PowBd.two_zpow.mono (by omega))).mono ?_
    specialize budget ω
    unfold Plan.n at budget
    zify at budget
    rw [← Int.natCast_natAbs] at budget
    omega
  · exact .refl _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Plan
