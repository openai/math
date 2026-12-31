module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Connection

/-!
# Port restrictions for sensor comparison

Background entries can be changed by generic restrictions at ports.
We allow port restriction gates with small tags, for split shifts.
`restrict` is the bound needed to apply sensor comparison.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac NNReal

variable {C : Ac.{0}} [Tensor C] {H : Type} [Zero H] {good : C → Prop}
variable {A B D E : Ports C} {L : Type}

/-- A restriction from one list of ports to another. -/
structure Gate (p : Scene C H good) (A B : Ports C) where
  toll : ℝ
  I : Type
  [finite : Finite I]
  F : Tensor.Format (H × ℝ) I
  score : I → ℝ
  f : I → Mor A.obj B.obj
  ok : Allowed good A B F score f
  bound : p.val A B F score f ≤ ↑toll

attribute [instance] Gate.finite

namespace Gate

open Analysis.Langlands

variable {p : Scene C H good}

def one (p : Scene C H good) : Gate p .one .one :=
  ⟨0,Unit,.triv,0,fun _ => aid _,
    ⟨fun i => i.elim,fun i => i.elim,.const _,fun _ => .forward fun i => i.elim⟩,
    p.law.unit.trans_le (by simp)⟩

def tensor (a : Gate p A B) (b : Gate p D E) : Gate p (A ⊗ₚ D) (B ⊗ₚ E) :=
  ⟨a.toll + b.toll, a.I × b.I, a.F.prod b.F,
    fun i => a.score i.1 + b.score i.2, fun i => a.f i.1 ⊗ₐ b.f i.2,
    ⟨fun i => by cases i with
        | inl i => exact a.ok.source i
        | inr i => exact b.ok.source i,
      fun i => by cases i with
        | inl i => exact a.ok.target i
        | inr i => exact b.ok.target i,
      a.ok.scores.prod b.ok.scores, fun i => (a.ok.runs i.1).tensor (b.ok.runs i.2)⟩,
    by rw [p.law.tensor a.ok b.ok, WithBot.coe_add]; exact add_le_add a.bound b.bound⟩

/-- An instantaneous gate with scored tag, paying at most the
maximum scored log singular number. -/
def instant (p : Scene C H good) {t : ℝ} {c d : ℝ≥0} {I : Type} [Finite I]
    (h : A.Good good) (k : B.Good good) (ha : A.At t c) (hb : B.At t d)
    (s : I → ℝ) (f : I → Mor A.obj B.obj) (toll : ℝ)
    (hf : ∀ i, p.size c d (f i) + ↑(s i) ≤ ↑toll) :
    Gate p A B :=
  ⟨toll,I,.single (0,t),s,f,
    ⟨h,k,.single ..,fun _ => .forward fun i j => (ha i).1.trans_le (hb j).1.ge⟩,
    by rw [p.law.instant s f h k ha hb]; exact ciSup_le' hf⟩

lemma legal (g : Gate p A B) :
    Legal good A B g.F g.score (fun _ : L => g.f) :=
  ⟨g.ok.source,g.ok.target,g.ok.scores,fun _ => g.ok.runs⟩

lemma le [Finite L] (g : Gate p A B) :
    p.token A B g.F g.score (fun _ : L => g.f) ≤ Probe.scalar (↑g.toll) := by
  rw [← p.pull_token (g.legal (L := Unit)) (fun _ => ()), Probe.pull_const,
    p.point_token (g.legal (L := Unit))]
  exact Probe.scalar_mono ((wExtend_mono g.bound).trans (wExtend_coe _).le)

end Gate

/--
Obtain `x` from `y` by generic restrictions, paying at most `c`.

The input/output gates are tag-retaining families common across labels,
not necessarily individual pre/post matrices. `read` is a deterministic tag
rule (at most one output tag per input triple). It must be implementable by
local operations in the usual sense: dropping a triple is a union of local
conditions, and if it survives, each local tag value depends on local
information only. Only needed on live triples. Entries add when forgetting
tags. The toll plus remaining positive or negative score difference must fit
in `c`.
-/
structure Restriction (p : Scene C H good) (x y : Trial H good L) (c : ℝ) where
  a : Gate p x.A y.A
  b : Gate p y.B x.B
  read : a.I × y.I × b.I → Option x.I
  erase : Erasure (a.F.prod (y.F.prod b.F)) x.F
    (fun i => ∃ l, a.f i.1 ≫ₐ y.f l i.2.1 ≫ₐ b.f i.2.2 ≠ 0) read
  entries : x.f = fun l => eraseSum read
    (fun i => a.f i.1 ≫ₐ y.f l i.2.1 ≫ₐ b.f i.2.2)
  pays (i j k) : (∃ l, a.f i ≫ₐ y.f l j ≫ₐ b.f k ≠ 0) →
    ∀ m, read (i,j,k) = some m →
    x.s m ≤ a.score i + y.s j + b.score k + c - a.toll - b.toll

theorem restrict [Finite L] {p : Scene C H good} {x y : Trial H good L} {c : ℝ}
    (r : Restriction p x y c) :
    p.ofTrial x ≤ (p.ofTrial y).shift c := by
  have k := y.legal.seq r.b.legal
  let d := c - r.a.toll - r.b.toll
  have e := p.token_erase_cost (r.a.legal.seq k) r.read r.erase x.legal.scores d (by
    rintro l ⟨i,j,k⟩ hn m hr
    exact (r.pays i j k ⟨l,hn⟩ m hr).trans (by dsimp [d]; exact le_of_eq (by ring)))
  have h₁ := p.token_seq r.a.legal k
  have h₂ := p.token_seq y.legal r.b.legal
  have h := h₁.trans (mul_le_mul' r.a.le
    (h₂.trans (mul_le_mul' le_rfl r.b.le)))
  rw [mul_left_comm, ← Probe.scalar_add, ← Probe.shift_eq] at h
  rw [Scene.ofTrial_eq, Scene.ofTrial_eq, r.entries]
  refine (e.trans (Probe.shift_mono h le_rfl)).trans ?_
  rw [Probe.shift_shift, ← EReal.coe_add, ← EReal.coe_add,
    show r.a.toll + r.b.toll + d = c from by dsimp [d]; ring]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
