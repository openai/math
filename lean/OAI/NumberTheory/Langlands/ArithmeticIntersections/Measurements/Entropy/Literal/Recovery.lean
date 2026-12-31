module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Delivery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Bundle.Shadow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Marks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Basic

/-!
# What promotion must achieve
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


variable {P : File V → Prop}

/-- Tickets have individual ready representatives among outputs/ports,
with result-Φ bounded by k. -/
def Step.Represents {I J : Type} [Finite I] [Finite J] {u : I → Bundle V}
    (s : Step u) (rigid : Bool) (t : J → Lot) (k : ℝ) : Prop :=
  s.file.phi ≤ k ∧
  ∃ p : J → s.file.Point,
    File.rods p ≤ s.stage ∧
    (∀ j, (p j).bundle.Ready rigid (t j).o (t j).energy) ∧
    ∀ j, ∃ y : s.file.L → (t j).X,
      info y = (p j).rod.code ∧
      ∀ ρ, s.frame.Realizes ρ → (t j).Marks ((p j).bundle.page ρ) y

variable [SaveAPI]

lemma shadow_reflects : Reflects V := by
  intro a b r n reg f _ sh eq
  obtain ⟨y,joint,w⟩ := reg
  refine ⟨fun i => y i ∘ f, ?_, ?_⟩
  · rw [← eq,joint,code_pull_iSup]; rfl
  · intro ρ hr i
    obtain ⟨r,real,ret⟩ := sh.retains hr
    have le : info (y i) ≤ a.port.code := joint.symm ▸ le_iSup (fun j => info (y j)) i
    refine ret.writes ?_ le (w _ real i)
    intro v
    rw [eq]
    exact v.free (b.page_axis ρ)


open scoped Classical
variable [StripLaw V P]

/-- Replication of an individual representative fills the ticket,
including preserving the individual send bound on each lane. -/
lemma Replica.fill {t : Lot} {a b : Bundle V} {n : ℕ} {rigid : Bool}
    (rep : Replica P rigid a b t.o t.energy n)
    (ga : Generated P a.file)
    (ready : a.Ready rigid t.o t.energy)
    (m : ∃ y : a.file.L → t.X,
      info y = a.port.code ∧ ∀ ρ, a.file.A.Realizes ρ → t.Marks (a.page ρ) y) :
    ∃ z : Fill P rigid t, z.n = n ∧ z.u = b := by
  obtain ⟨y,eq,marks⟩ := m
  obtain ⟨pos,gb,rb,p,surj,shadow,port,sends⟩ := rep
  let f i x := p x i
  have send : a.file.Sends a.port.y a.port.code t.o t.energy :=
    (StripLaw.edged ga).sends ready.resp ready.back tsub_le_self
  refine ⟨⟨n,b,(fun i => y ∘ f i),pos,gb,rb,?_,?_,?_⟩,rfl,rfl⟩
  · rw [port,← eq]; rfl
  · intro ρ hr i
    have onto : Function.Surjective (f i) := by
      intro z
      obtain ⟨x,e⟩ := surj (fun _ => z)
      exact ⟨x,congrFun e i⟩
    obtain ⟨r,real,mir⟩ := (shadow i).reflection hr
    have le : info (y ∘ f i) ≤ b.port.code := by
      change (info y).pull _ ≤ _
      rw [eq]; exact (shadow i).1
    exact mir.marks onto (marks _ real) (.of_forall fun σ =>
      (record_mono _ le).trans (b.page_axis _ σ))
  · intro i
    change b.CopyBound ((info y).pull (f i)) _ _
    rw [eq]; exact sends i _ _ le_rfl send

variable [BudgetPrinciple P]

/-- Once tickets have been given representatives we can split. -/
lemma Step.Represents.pay {I J : Type} [Fintype I] [Fintype J] {u : I → Bundle V}
    {s : Step u} {t : J → Lot} {k : ℝ}
    (l : Law P) {h} (hh : l.MinimalHeight h)
    (legal : ∀ i, Generated P (u i).file)
    (rep : s.Represents l.rigid t k) {ε : ℝ} (he : 0 < ε) :
    ∃ a : ∀ j, Fill P l.rigid (t j),
      ∑ j, h (a j).u / (a j).n ≤ k + (∑ i, (h (u i) - (u i).file.phi)) + ε := by
  obtain ⟨price,p,hp,r,m⟩ := rep
  have pool : File.rods p ≤ (l.ticketBare s legal).pool := by
    unfold Law.Ticket.pool
    rw [Law.rods_batchEmpty, tsub_zero]
    exact hp
  obtain ⟨n,b,rep,_,hs⟩ := BudgetPrinciple.split l hh (l.ticketBare s legal) p pool _ _
    r none ε he
  choose a an ab using fun j => (rep j).fill (.step u s legal) (r j) (m j)
  refine ⟨a, ?_⟩
  simp only [an,ab]
  rw [Law.budget_ticketBare,expense,finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype] at hs
  rw [Finset.sum_sub_distrib]
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
