module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Warrant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ordinary.Diagram.Admission

/-!
# Ready literal selections as actors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Literal

variable {lens : Unit} [Observer lens]

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

open scoped Classical

variable [VerticalSystem] {V : Venue} {I : Type}

structure CastList (F : File V) (I : Type) [Finite I] where
  rod : I → Rod V F.A.C F.L
  o : I → Pole
  e : I → ℝ
  core : Quiver V F.A.C F.L
  eq : core + roll rod = F.q
  response (i) : F.Response (rod i) (o i) (e i)
  back (i) : F.Back false core (rod i) (o i)

omit [VerticalSystem] in
private lemma split {X : Type*} [CompleteLattice X] (f : I → X) (i : I) :
    (⨆ j, f j) = (⨆ j : {j // j ≠ i}, f j) ⊔ f i := by
  rw [iSup_subtype]
  simpa using iSup_split f (· ≠ i)

namespace CastList
variable [Finite I] {F : File V} (x : CastList F I)

lemma sep (h : F.q.Separates) : x.core.Separates := by
  intro a b k
  apply h
  rw [← x.eq]
  intro r m
  rcases Multiset.mem_add.mp m with l|l
  · exact k r l
  obtain ⟨i,rfl⟩ := (mem_roll ..).mp l
  obtain ⟨_,hh,_⟩ := (x.back i).1 _ F.A.realizes_pick
  exact hh _ _ fun r m _ _ => k r m


variable (ρ : F.A.C → ℕ)

def actor (i : I) : Actor F.L :=
  ⟨⟨Dial.clock ρ (x.rod i).y, x.o i⟩,(x.rod i).code,x.e i⟩

private def sent (σ : Scale) (i) :=
  (x.actor ρ i).b.send (V := V) (x.actor ρ i).x σ

private lemma sent_eq (σ i d) :
    x.sent ρ σ i d = axis (x.rod i).code ((x.rod i).y (σ ∘ ρ)+d*(x.o i).sign) := by
  rw [mul_comm]; rfl

private lemma sent_zero (σ i) :
    x.sent ρ σ i 0 = (x.rod i).board (σ ∘ ρ) := by
  rw [sent_eq,Rod.board_axis _ (x.response i).axial (x.response i).free,zero_mul,add_zero]

private def play (σ : Scale) (t : I → ℝ) : Pad V F.L :=
  x.core.board (σ ∘ ρ) ⊔ ⨆ i, x.sent ρ σ i (t i)

private lemma play_zero (σ) : x.play ρ σ 0 = F.pad ρ σ := by
  rw [File.pad,← x.eq]
  simp [play,sent_zero,← roll_singletons,Quiver.board_finsum]


private lemma play_one (i) (t : I → ℝ) (one : ∀ j, j ≠ i → t j = 0) (σ) :
    x.play ρ σ t = F.q.moved (x.rod i) (σ ∘ ρ) (t i * (x.o i).sign) := by
  rw [play,split _ i,← sup_assoc,sent_eq,Quiver.moved]
  have e : F.q - {x.rod i} = x.core + ∑ᶠ j : {j // j ≠ i}, ({x.rod j} : Quiver V _ _) := by
    rw [← x.eq,← roll_singletons,finsum_split _ i]
    simp
  rw [e]
  simp only [fun j : {j // j ≠ i} => one _ j.2, sent_zero,
    Quiver.board_add,Quiver.board_finsum,Quiver.board_singleton]

variable {ρ} {U : Stack V F.L} (c : Cover F.q ρ U)

include c in
lemma inner : Cover x.core ρ U where
  stable := c.stable
  slots := c.slots
  zero σ := by
    rw [c.zero, ← x.eq,← roll_singletons]
    simp [Quiver.half_finsum,Rod.half,fun i => Rod.bare_lid _ (x.response i).free]

private lemma home_eq :
    home (shell x.core ρ U) (roll (x.actor ρ)) = shell F.q ρ U := by
  funext σ d
  rw [← x.eq,← roll_singletons x.rod, shell,Quiver.half_add,
    Quiver.half_finsum,sup_right_comm,home,map_roll]

  simp [shell,Rod.half,fun i => Rod.axial _ (x.response i).axial]

  congr 1
  apply eq_of_forall_ge_iff
  intro
  simp [actor,Post.send]

include c

theorem armed [SaveAPI] (sep : F.q.Separates) (hr : F.A.Realizes ρ) :
    Ready (shell F.q ρ U) (roll (x.actor ρ)) := by
  cases nonempty_fintype I
  have cs := x.sep sep
  obtain ⟨g,e⟩ := cs.printed ρ
  let d : Ordinary.Diagram V F.L I := ⟨g,x.actor ρ⟩
  have move σ t : d.moved σ t = x.play ρ σ t := by
    simp only [Ordinary.Diagram.moved,d,e]
    rfl
  rw [← x.home_eq]
  refine d.ready_at ((x.inner c).sound cs) (fun σ => ((x.inner c).home σ).trans
    (congrFun e σ).symm) ?_ ?_
  · intro i t h
    simp only [Ordinary.Diagram.bump,move,x.play_zero,x.play_one ρ i t h]
    exact (x.response i).tends ρ hr _
  · intro i
    obtain ⟨y,k,b⟩ := (x.back i).1 ρ hr
    refine ⟨_,b,fun σ => ?_⟩
    change x.sent ρ σ i _ ≤ g.board _
    rw [sent_eq,e]
    convert k.axis_le _ using 2
    cases x.o i <;> simp [Pole.sign]


omit c

theorem ready [SaveAPI] (w : Warrant F ρ) (hr : F.A.Realizes ρ) :
    Ready w.stack (roll (x.actor ρ)) :=
  x.armed w.cover w.sep hr

theorem standby [SaveAPI] (sep : F.q.Separates) (hr : F.A.Realizes ρ) :
    Ready (fun σ _ => F.pad ρ σ) (roll (x.actor ρ)) := by
  have c : Cover F.q ρ (fun σ _ => F.q.half .lid (σ ∘ ρ)) :=
    ⟨F.q.fair_lid.stable ρ, fun e => by simp only [e], fun _ => rfl⟩
  convert! x.armed c sep hr using 1
  funext σ d
  simp [File.pad,F.q.split,shell]

end CastList

variable {F : File V}

lemma Warrant.phi (w : Warrant F F.A.pick) :
    F.phi = Ordinary.potential w.stack F.cap := by
  simp [File.phi,File.deficit,File.pad,Ordinary.potential,Ordinary.deficit,stack,w.cover.home]

lemma Funded.nonneg (h : Funded F) : 0 ≤ F.phi := by
  obtain ⟨w⟩ := h _ F.A.realizes_pick
  rw [w.phi]
  exact Ordinary.potential_nonneg w.badge

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
