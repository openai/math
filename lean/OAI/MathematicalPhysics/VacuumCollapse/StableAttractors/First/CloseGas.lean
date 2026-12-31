module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseInlet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionWheel
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Here
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePacket
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Gas estimates for the statistical argument

In the residual we can truncate the input of the linearized gas at
any lower positive frequency exponent without worsening the budget.
Indeed the input packet price already pays for losing a full derivative
and we actually lose .99 derivatives, so the omission passes directly.
The retained gas is itself a packet up to the truncation frequency
(rough derivative count suffices for this).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance StableAttractors.Price

attribute [local instance] Run.curr

open Red

variable [Cut] [Run] {u : ℋ (X 4)} {p : ℋ Inlet} {τ : ℝ}

-- begin internal

open Close
open scoped FastGear
open DSS (level)

private abbrev part (p : Inlet) (j : ℕ) : Cell :=
  (∑ k ∈ Finset.range (j+1), p.piece k, p.launch, 0, 0)

variable {j : ℋ ℕ}

private lemma Feeds.total (hp : Feeds (wheel u).g p)
    {s : ℋ (Finset ℕ)} (hs : Ev (s ⊆ Finset.range (Ktop+1)))
    {t c : ℝ} (hc : ∀ (k : ℋ ℕ) (i : ℝ), Ev (k ∈ s) →
      N.Mag i (level k) → 0 ≤ i → i ≤ Uexp → (t-1.505)*i ≤ c) :
    H t (∑ k ∈ s, p.piece k) (powN (radExp+c)) := by
  refine (H.sum (w := fun _ => powN (radExp+c)) ?_).mono ?_
  · intro k hk
    have hk' : Ev (k ≤ Ktop) := by
      evt [hs, hk]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hs hk))
    obtain ⟨i, hi, hi', h⟩ := Scale.dyadic_le U_mag hk'
    have hh := hp.size hk' h
    refine ⟨hh.packet.zero.and (hh.packet.has t), ?_⟩
    exact ((hh.toSlab.sob t).mono (by price [hc k i hk h hi hi'])).dom
  · simp only [Finset.sum_const, nsmul_eq_mul]
    have : Ev ((s.card : ℝ) ≤ Ktop + 1) := by
      evt [hs]
      exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_range _).le
    have small : N.Bd 0 (Nat.cast (R := ℝ) Ktop) :=
      (N.dyadic_index (by price [beta_info])).2
    dominance! only [this, small, Ev.all (Nat.cast_nonneg (α := ℝ) s.card)]

private lemma part_subset (hj : Ev (j ≤ Ktop)) :
    Ev (Finset.range (j+1) ⊆ Finset.range (Ktop+1)) :=
  hj.mono fun hj => Finset.range_mono (Nat.succ_le_succ hj)

private lemma Feeds.part_H (hp : Feeds (wheel u).g p)
    (hj : Ev (j ≤ Ktop)) (hτ : N.Mag τ (level j))
    (t : ℝ) (ht : 0 ≤ t) :
    H (t+1) (part p j) (powN (radExp + t*τ)) := by
  have hτ' : 0 ≤ τ := by dominance [Ev.all (DSS.level_one j)]
  refine H.prod (hp.total (part_subset hj) ?_) (.prod ?_ (.prod .zero .zero))
  · intro k i hk hi hi' _
    have h : Ev (level k ≤ level j) :=
      hk.mono fun hk => DSS.level_mono.monotone
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have : i ≤ τ := by dominance only [h, hi, hτ, Ev.all (DSS.level_one k)]
    price
  · obtain ⟨hr, hm⟩ := hp.launch (t+1)
    exact ⟨hr, (hm.mono (by price)).dom⟩

private lemma Feeds.part_has (hp : Feeds (wheel u).g p)
    (hj : Ev (j ≤ Ktop)) (hτ : N.Mag τ (level j)) (t : ℝ) :
    Ev (Gear.Has per t (part p j)) :=
  ((hp.part_H hj hτ (max t 0) (by price)).lower (by price)).has

/-- All frequencies in the tail have exponent between τ and Uexp,
so we can estimate at any t for the worst of the two endpoints. -/
private lemma Feeds.tail (hp : Feeds (wheel u).g p) (hu : Here u)
    (hj : Ev (j ≤ Ktop)) (hτ : N.Mag τ (level j))
    {t c : ℝ} (ht : 0.01 ≤ t)
    (hc : ∀ i, τ ≤ i → i ≤ Uexp → (t-0.515)*i ≤ c) :
    H t (dG (wheel u) p.cell - dG (wheel u) (part p j)) (powN (radExp+c)) := by
  have hr (s : ℝ) := hp.part_has hj hτ s
  have hr' (s : ℝ) : Ev (Gear.Has per s p.cell) :=
    hp.part_has (.all le_rfl) U_mag s
  let q : ℋ Cell := p.cell - part p j
  have reg (s : ℝ) : Ev (Gear.Has per s q) := by
    evt [hr' s, hr s] with h h'
    exact h.sub h'
  have hβ : Ev (q.β = 0) := Ev.all (sub_self p.launch)
  have hg : H (t-0.01+1) q.g (powN (radExp+c)) := by
    let s : ℋ (Finset ℕ) := Finset.range (Ktop+1) \ Finset.range (j+1)
    have hs : Ev (s ⊆ Finset.range (Ktop+1)) := Ev.all (by intro; exact Finset.sdiff_subset)
    refine (hp.total hs ?_).congr ?_
    · intro k i hk hi _ hi''
      have h : Ev (level j ≤ level k) := by
        evt [hk]
        have := mt Finset.mem_range.mpr (Finset.mem_sdiff.mp hk).2
        exact DSS.level_mono.monotone (by omega)
      have hb : τ ≤ i := by dominance only [h, hi, hτ, Ev.all (DSS.level_one j)]
      price only [hc i hb hi'']
    · exact (part_subset hj).mono fun hs => Finset.sum_sdiff_eq_sub hs
  rw [show t = t-0.01+0.01 by ring]
  refine (hu.gas_bound (by price) (hβ.mono fun h => .inl h) (reg _) (reg _) hg
    (H.zero.congr (hβ.mono fun h => h.symm))).congr ?_
  evt [hu.gasLaw, hr' 30, hr 30] with h h₁ h₂
  exact h.sub h₁ h₂

-- end internal

/-- Gas at low insertions up to one cutoff is a packet. -/
public theorem Feeds.gas_packet (hp : Feeds (wheel u).g p) (hu : Ev (u ∈ cube))
    (j : ℋ ℕ) (hj : Ev (j ≤ Ktop)) (hτ : N.Mag τ (DSS.level j)) :
    Packet 0 τ (G (wheel u) +
      dG (wheel u) (∑ k ∈ Finset.range (j+1), p.piece k, p.launch, 0, 0)) := /-impl-/ by
  change Here u at hu
  have hτ' : 0 ≤ τ := by dominance [Ev.all (DSS.level_one j)]
  have h (t : ℝ) (ht : 0 ≤ t) :
      H t (G (wheel u) + dG (wheel u) (part p j)) (powN (τ + t*τ)) := by
    have reg := hp.part_has hj hτ
    have hb := hp.part_H hj hτ ⌈t⌉₊ (by positivity)
    have hg := hu.gas_bound (by positivity) (.all (.inr ⟨_, rfl⟩))
      (reg _) (reg _) hb.fst (hb.snd.fst.lower (by price))
    refine ((hu.G.slow t).mono ?_).add (hg.weaken ?_ ?_)
    · change N.g.Dom 1 (N.val ^ (τ + t*τ))
      dominance
    · price [Nat.le_ceil t]
    · exact powN_dom (by price [Nat.ceil_lt_add_one ht, rad_eq])
  refine .of_sob_upper hτ' ((h 0 le_rfl).has.mono fun h => h.1) τ (fun t ht => ?_)
  exact ⟨(h t ht).has.mono fun h => h.2, .of_dom (h t ht).norm⟩

/-- Omitting all insertions at higher frequencies passes. -/
public theorem Feeds.gas_cut (hp : Feeds (wheel u).g p) (hu : Ev (u ∈ cube))
    (j : ℋ ℕ) (hj : Ev (j ≤ Ktop)) (hτ : N.Mag τ (DSS.level j)) (hpos : 0 < τ) :
    Pass (wheel u).g (dG (wheel u) p.cell -
      dG (wheel u) (∑ k ∈ Finset.range (j+1), p.piece k, p.launch, 0, 0)) := /-impl-/ by
  let c := -0.005 * τ
  have h : F m 0 (dG (wheel u) p.cell - dG (wheel u) (part p j)) (powN (radExp+c)) := by
    refine ⟨hp.tail hu hj hτ (by price) (by intros; price!), ?_⟩
    rw [add_zero]
    refine (hp.tail hu hj hτ (c := c + (m-0.505)) (by price [m_big]) ?_).mono ?_
    · intro i lo hi
      price! only [lo, hi, beta_info, m_big]
    · change N.g.Dom (N.val ^ _) (N.val ^ (radExp+c) * N.val ^ _)
      dominance only
  obtain ⟨_, he, hf⟩ := Early.of_onBudget (.all cone_FBall) (by price!) h.budget
  exact Pass.of_FBall _ he hf

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
