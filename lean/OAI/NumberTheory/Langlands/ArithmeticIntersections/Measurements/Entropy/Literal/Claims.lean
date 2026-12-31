module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.PanesLaw

/-!
# Feasible heights for the auction cover the full packet estimate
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
  {I : Type} [Finite I] {r : I → Request}
  {P : File V → Prop} {rigid : Bool}

lemma Bid.charge (a : Bid V E r) (f : a.Member → ℝ) :
    (∑ᶠ t, f t) =
      ∑ j : Fin a.width, ∑ᶠ b, f (a.terminal j b) / a.lanes b := by
  let := Fintype.ofFinite (Tasks r)
  simp only [Bid.Member, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun b => ?_
  rw [← Equiv.sum_comp (a.line b).symm, Fintype.sum_prod_type]
  simp only [Bid.terminal, Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have := a.pos b
  simp [mul_div_cancel₀, Nat.ne_of_gt this]

private lemma exists_bid (c : Contest V E r) (n : Tasks r → ℕ) (pos : ∀ b, 0 < n b) :
    ∃ a : Bid V E r, a.contest = c ∧ a.lanes = n := by
  let := Fintype.ofFinite (Tasks r)
  let w := ∏ b, n b
  exact ⟨⟨c,w,Finset.prod_pos (fun _ _ => pos _),fun b => w / n b,n,pos,
    fun b => (finCongr (Nat.div_mul_cancel (Finset.dvd_prod_of_mem n (Finset.mem_univ b))).symm).trans
      finProdFinEquiv.symm⟩,rfl,rfl⟩

lemma answers_of_feasible (hr : ∀ i, (r i).Valid E)
    [BudgetPrinciple P] {ok : Reflects V} {h : Bundle V → ℝ}
    (hh : (auction ok E r P rigid).Feasible h) :
    Answers E r P rigid h := by
  intro x X _ _ y P₀ Q Δ fee tol lk f hb hf p hp z hz τ m
  obtain ⟨a,eq,len⟩ := exists_bid
    (V := V) ⟨hr,X,y,P₀,Q,Δ,fee,tol,lk,f,hb,hf,p,hp,z,hz,τ,m⟩
    (fun b => (x b.1 b.2).n) (fun _ => Packet.pos _)
  let ports (t : a.Member) := x t.1.1 t.1.2
  let e (t) := (ports t).e
  have k := BudgetPrinciple.covers _ hh (r := a.slice ok e) ⟨a,e,rfl⟩
    (fun t => (ports t).u) (fun _ => Packet.legal _)
    (fun t => ⟨(ports t).resp, (ports t).back⟩)

  specialize k (fun t => by
    change (ports t).u.Registers _ (a.lanes _)
    rw [len]; exact (ports t).registers)
  change a.reward e ≤ ∑ᶠ t, h (ports t).u at k
  rw [a.charge, Bid.reward] at k
  have : NeZero a.width := ⟨a.wide.ne'⟩
  obtain ⟨j,_,le⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty k
  rw [eq, Contest.stake, sub_le_iff_le_add] at le
  suffices
      (∑ᶠ b, h (ports (a.terminal j b)).u / a.lanes b) +
        ∑ᶠ i, (r i).charge E.card (a.sheet e j i) =
        ∑ᶠ i, (r i).charge E.card (showings (x i) h) by
    rw [this, sub_sub, sub_le_iff_le_add'] at le
    exact le
  let := Fintype.ofFinite I
  let : ∀ i, Fintype (r i).idx := fun _ => Fintype.ofFinite _
  simp only [Tasks, finsum_eq_sum_of_fintype, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [Request.charge, Request.charge, ← add_assoc, add_left_inj]
  simp only [finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun b => ?_
  simp only [Bid.sheet, Bid.energy, Bid.terminal, e, ports, showings, Packet.report,
    Horiz.task, len]
  have := ((r i).bin b).c.arch_pos
  have := (x i b).pos
  field_simp
  ring

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
