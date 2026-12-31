module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Claims
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Contest.Feasible

/-!
# A block of terminals: paid movements via jobs for the individual lanes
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

variable [VerticalSystem] {V : Venue} {E : Finset Nat.Primes}
  {I : Type} {r : I → Request} {L : Type} [Finite L] [Nonempty L]
  {A : Stack V L}

def work (b : Tasks r) := Horiz.task (r b.1) b.2

structure Block (A : Stack V L) (E : Finset Nat.Primes) (r : I → Request) where
  a : Bid V E r
  e : a.Member → ℝ
  c : Clock
  y (t : a.Member) : Fin (a.lanes t.1) → L → 𝓞 (work t.1).P.F
  writes (t i) : (work t.1).Writes (focus A c) (y t i)

namespace Block
variable (d : Block A E r)

def actor (t : d.a.Member) : Actor L :=
  ⟨⟨d.c,(work t.1).o⟩,⨆ i, info (d.y t i),d.e t⟩

def code (j : Fin d.a.width) (b : Tasks r) : L → 𝓞 (work b).P.F :=
  d.y (d.a.terminal j b) (d.a.line b j).2

def job (j : Fin d.a.width) : Job r L :=
  ⟨d.c,fun i k => d.code j ⟨i,k⟩,fun i k => d.a.energy d.e j ⟨i,k⟩⟩

lemma met (j) : (d.job j).Met A := by
  intro w i
  have hw k := d.writes (d.a.terminal j ⟨i,k⟩) (d.a.line ⟨i,k⟩ j).2
  exact ⟨fun k => (hw k).box, fun k => (hw k).typed w,
    fun k => (hw k).tag w⟩

lemma records (j b)
    (h : ∀ t, Pin A (d.actor t).b (d.actor t).x) :
    Pin A ((d.job j).act b).b ((d.job j).act b).x :=
  (h (d.a.terminal j b)).mono (le_iSup (fun i => info (d.y _ i)) _)

lemma paidStreams {s : Raster V L} (w : Tasks r → ℝ)
    (h : ∀ j b, stream ((d.job j).act b).b ((d.job j).act b).x (w b) ≤ s)
    (t : d.a.Member) :
    stream (d.actor t).b (d.actor t).x (w t.1) ≤ s := by
  obtain ⟨b,l⟩ := t
  intro σ
  let p := (d.actor ⟨b,l⟩).b
  refine join_all (P := fun x => p.send x σ (w b) ≤ s σ)
    (by simp) (by simp +contextual) ?_
  intro i
  have k := h ((d.a.line b).symm (l,i)) b σ
  change p.send (info (d.code _ _)) σ _ ≤ _ at k
  unfold code Bid.terminal at k
  rw [Equiv.apply_symm_apply] at k; exact k

variable [Fintype I]

lemma slope (w : Tasks r → ℝ) :
    (∑ᶠ t, w t.1 * (d.actor t).e) =
      ∑ j : Fin d.a.width, ∑ᶠ b, w b * ((d.job j).act b).e := by
  rw [d.a.charge]
  simp [actor,Bid.terminal,Job.act,job,Bid.energy,mul_div_assoc]

lemma quote (j) :
    (∑ᶠ i, (r i).charge E.card (d.a.sheet d.e j i)) =
      E.card * (excess r - (d.job j).lower) := by
  unfold excess Job.lower
  simp only [finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [(d.a.contest.valid i).charge_eq]
  simp [Bid.sheet, job, fun (c : Cone) x => div_mul_cancel₀ x c.arch_pos.ne']

lemma reward : d.a.reward d.e =
    ∑ j, (d.a.contest.stake - E.card * (excess r - (d.job j).lower)) := by
  simp only [Bid.reward, d.quote]

variable {G : Type} [Fintype G]
variable (D : G → Block A E r)
  (ready : Ready A (roll fun t : Σ g, (D g).a.Member => (D t.1).actor t.2))

include ready

lemma mobilized : Mobilized A
    (fun j : Σ g, Fin (D g).a.width => (D j.1).job j.2) where
  pin j b := (D j.1).records _ _ (fun t => ready.pin_of_mem (by
    exact on_roll (fun t : Σ g, (D g).a.Member => (D t.1).actor t.2) ⟨j.1,t⟩))
  motions z := by
    refine ⟨roll fun t : Σ g, (D g).a.Member =>
        ((D t.1).actor t.2, speed z t.2.1), ?_, ?_, ?_⟩
    · rwa [Drift.cast_roll]
    · let : ∀ g, Fintype (D g).a.Member := fun _ => Fintype.ofFinite _
      rw [Drift.slope_roll,finsum_eq_sum_of_fintype,Fintype.sum_sigma,Fintype.sum_sigma]
      refine Fintype.sum_congr _ _ fun g => ?_
      rw [← finsum_eq_sum_of_fintype]
      exact (D g).slope (speed z)
    · intro s h a x k
      obtain ⟨⟨g,t⟩,q⟩ := (mem_roll ..).mp k
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
      exact (D g).paidStreams _ (fun j => h ⟨g,j⟩) t

lemma afford [SaveAPI] {k} (h : Budget A k) :
    ∑ g, (D g).a.reward (D g).e ≤ k := by
  cases isEmpty_or_nonempty G
  · simpa using h.nonneg
  obtain ⟨g₀, _, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun g => (D g).a.contest.stake) Finset.univ_nonempty
  let y : Yard V r (Σ g, Fin (D g).a.width) L :=
    ⟨A, _, fun j => (D j.1).met _, mobilized D ready⟩
  refine le_trans ?_ ((D g₀).a.contest.feasible y h)
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun g m => ?_
  rw [(D g).reward]
  exact Finset.sum_le_sum fun _ _ => sub_le_sub_right (hi g m) _

end Block

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
