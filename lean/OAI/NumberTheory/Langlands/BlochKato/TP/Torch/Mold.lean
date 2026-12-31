module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bath.Smelt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ready

/-!
# Rank and gap through smelting

At each level, assume an eventual upper rank bound, sharp except
possibly at jumps. We obtain scores with closed-level ranks as prescribed.
To keep both lower and upper bounds on the gap from an anchored cut,
split rank as (gap) plus (rank of intersection). Both are monotone.
Thus one just needs upper bounds on each.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticIntersections Mixed Filter OrderDual Topology
open scoped RankMetric

variable {I : Type} {U : UFrame I} {R : Arith} [R.Coherent] {ι : I → Type}
    {μ : Type} (A : Agg U (fun _ => R) R ι)
    (X : Mixed.Grid (fun _ => R) ι)
    (y : ∀ i j, Cartridge μ (X i j).Cutᵒᵈ)
    (r : Dial μ → ℝ → ℝ)

/-- Level at t before left-continuization. -/
def raw (d : Dial μ) (t : ℝ) : (A.bundle X).Cutᵒᵈ :=
  toDual (A.cut X fun i j => ofDual (((y i j).eval d).ge t))

structure Mold : Prop where
  laws : A.Laws
  good : X.Good U
  clear_level d t : ∀ᶠ i in U.f, ∀ j, (X i j).d (ofDual (((y i j).eval d).ge t)) = 0
  high d : ∃ t, r d t = 0
  low d : ∃ t, rk (⊤ : (A.bundle X).Cutᵒᵈ) ≤ r d t
  left d t : Tendsto (r d) (𝓝[<] t) (𝓝 (r d t))
  upper d t : ∀ᶠ i in U.f, ∀ j, rk (((y i j).eval d).ge t) ≤ r d t
  lower d {s t ε} : s < t → 0 < ε →
    ∀ᶠ i in U.f, ∀ j, r d t - ε ≤ rk (((y i j).eval d).ge s)

namespace Mold

variable {A X y r} (h : Mold A X y r)
include h

lemma cut_clear (d t) :
    A.Cut X (fun i j => ofDual (((y i j).eval d).ge t)) (ofDual (raw A X y d t)) ∧
      (A.bundle X).d (ofDual (raw A X y d t)) = 0 := by
  obtain ⟨p, q⟩ := h.laws.lower h.good _ (r := 0)
    ((h.clear_level d t).mono (fun _ f j => by rw [f j, EReal.coe_zero]))
  exact ⟨p, ((h.laws.neutral h.good).nonpos _).antisymm (by simpa using! q)⟩

private lemma image {Z : ∀ i j, (X i j).Cutᵒᵈ} {z : (A.bundle X).Cutᵒᵈ}
    (hz : A.Cut X (fun i j => ofDual (Z i j)) (ofDual z)) :
    Tendsto (fun i => avgReal (fun j => rk (Z i j))) U.f (𝓝 (rk z)) := by
  have := A.finite
  have rule (B : R.Bundle) (x : B.Cutᵒᵈ) :
      rk x = rk (⊤ : B.Cut) - rk (ofDual x) := by
    simpa only [Ranked.dualOffset_eq, rk_bot, zero_add] using! rk_toDual (ofDual x)
  simp only [rule, avgReal.sub]
  exact (h.laws.rank (h.laws.top h.good)).sub (h.laws.rank hz)

lemma raw_le (d t) : rk (raw A X y d t) ≤ r d t := by
  have := A.finite
  have := A.nonempty
  exact le_of_tendsto (h.image (h.cut_clear d t).1)
    ((h.upper d t).mono fun _ f => avgReal.le f)

lemma le_raw (d) {s t} (hst : s < t) : r d t ≤ rk (raw A X y d s) := by
  have := A.finite
  have := A.nonempty
  refine le_of_forall_pos_le_add fun ε he => sub_le_iff_le_add.mp ?_
  exact ge_of_tendsto (h.image (h.cut_clear d s).1)
    ((h.lower d hst he).mono fun _ f => avgReal.ge f)

lemma bath : Bath A X y (raw A X y) where
  laws := h.laws
  cut d t := (h.cut_clear d t).1
  high d := by
    obtain ⟨t, ht⟩ := h.high d
    refine ⟨t, (h.upper d t).mono fun _ f j => (eq_of_le_of_rk_ge bot_le ?_).symm⟩
    simpa [ht] using f j
  low d := by
    obtain ⟨t, ht⟩ := h.low d
    obtain ⟨s, hst⟩ := exists_lt t
    exact ⟨s, eq_of_le_of_rk_ge le_top (ht.trans (h.le_raw d hst))⟩

end Mold

def Smelted (c : Cartridge μ (A.bundle X).Cutᵒᵈ) : Prop :=
  ∀ d t, (c.eval d).ge t = ⨅ s < t, raw A X y d s

namespace Mold

variable {A X y r} (h : Mold A X y r)
include h

lemma smelt : ∃ c, Smelted A X y c := h.bath.smelt

variable {c : Cartridge μ (A.bundle X).Cutᵒᵈ} (hc : Smelted A X y c)
include hc

lemma limits (d t) :
    Tendsto (raw A X y d) (𝓝[<] t) (𝓝 ((c.eval d).ge t)) := by
  rw [hc]
  exact Score.tendsto_nhdsLT_iInf (h.bath.anti d) t

lemma clear (d t) : (A.bundle X).d (ofDual ((c.eval d).ge t)) = 0 := by
  have n := h.laws.neutral h.good
  have top := (A.bundle X).deg_le_d_top
  rw [n.deg, EReal.coe_zero] at top
  have zt := (n.nonpos _).antisymm top
  rw [hc]
  change (A.bundle X).degree (⨆ s < t, ofDual (raw A X y d s)) = 0
  exact zero_iSup n.nonpos zt fun _ => zero_iSup n.nonpos zt fun _ => (h.cut_clear ..).2

lemma rank (d t) : rk ((c.eval d).ge t) = r d t := by
  have lim : Tendsto (fun s => rk (raw A X y d s)) _ _ :=
    continuous_rk.continuousAt.tendsto.comp (h.limits hc d t)
  refine (le_of_tendsto_of_tendsto' lim (h.left d t) (h.raw_le d)).antisymm ?_
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun _ => h.le_raw d)

lemma barriers {K : ∀ i j, (X i j).Cutᵒᵈ} {k : (A.bundle X).Cutᵒᵈ}
    (cut : A.Cut X (fun i j => ofDual (K i j)) (ofDual k))
    {d t} {a b : ℝ → ℝ}
    (left_a : Tendsto a (𝓝[<] t) (𝓝 (a t)))
    (left_b : Tendsto b (𝓝[<] t) (𝓝 (b t)))
    (bound : ∀ s < t, ∀ᶠ i in U.f, ∀ j,
      rk (((y i j).eval d).ge s ⊓ K i j) ≤ r d s - a s ∧
      gap (((y i j).eval d).ge s) (K i j) ≤ b s) :
    a t ≤ gap ((c.eval d).ge t) k ∧ gap ((c.eval d).ge t) k ≤ b t := by
  have := A.finite
  have := A.nonempty
  have both (s : ℝ) (hs : s < t) :
      rk (raw A X y d s ⊓ k) ≤ r d s - a s ∧ gap (raw A X y d s) k ≤ b s := by
    have l : Tendsto (fun i => avgReal (fun j => rk (((y i j).eval d).ge s ⊓ K i j))) U.f
        (𝓝 (rk (raw A X y d s ⊓ k))) :=
      h.image (h.laws.sup (h.cut_clear d s).1 cut)
    constructor
    · exact le_of_tendsto l ((bound s hs).mono fun _ f => avgReal.le fun j => (f j).1)
    · refine le_of_tendsto ((h.image (h.cut_clear d s).1).sub l)
        ((bound s hs).mono fun i f => ?_)
      rw [← avgReal.sub]
      exact avgReal.le fun j => (f j).2
  have p := (h.limits hc d t).prodMk_nhds (tendsto_const_nhds (x := k))
  constructor
  · have cont : Continuous (fun z : (A.bundle X).Cutᵒᵈ × (A.bundle X).Cutᵒᵈ => rk (z.1 ⊓ z.2)) :=
      continuous_rk.comp (continuous_fst.inf continuous_snd)
    unfold gap
    rw [h.rank hc, le_sub_comm]
    exact le_of_tendsto_of_tendsto (cont.continuousAt.tendsto.comp p)
      ((h.left d t).sub left_a) (eventually_mem_nhdsWithin.mono fun s hs => (both s hs).1)
  · exact le_of_tendsto_of_tendsto (continuous_gap.continuousAt.tendsto.comp p) left_b
      (eventually_mem_nhdsWithin.mono fun s hs => (both s hs).2)

end Mold

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
