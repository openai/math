module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Arcs
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Benchmark
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Growth of raw solutions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Arcs

open Module CMP Duality _root_.Matrix Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

private lemma log_growth {s : ℕ → ℕ} {d : ℕ} (h : Growth p s d) :
    Tendsto (fun n => Real.log (s n) / (n * Real.log p)) atTop (𝓝 (d : ℝ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.step
  let C := Real.log (s N) - N * Real.log p * d
  have pp := (Fact.out : p.Prime)
  have f (n : ℕ) (hn : N ≤ n) : Real.log (s n) = n * Real.log p * d + C := by
    induction n,hn using Nat.le_induction with
    | base => dsimp [C]; ring
    | succ n hn ih =>
      have := h.pos n
      have := pp.pos
      rw [hN n hn, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        Nat.cast_pow, Real.log_pow, ih, Nat.cast_succ]
      ring
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast pp.one_lt)
  have g : Tendsto (fun n : ℕ => C / (n * Real.log p)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
  replace g := g.const_add (d:ℝ)
  rw [add_zero] at g
  refine g.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn0
  rw [f n hn]
  field_simp

abbrev coeff (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (n : ℕ) :=
  Coef.of (I → ZMod (p^n))

theorem card_coeff (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (n : ℕ) :
    Nat.card (coeff p I n) = (p ^ n) ^ Fintype.card I := by
  classical
  change Nat.card (I → ZMod (p^n)) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  (s : Arcs p I J) {S : Finset VPlace}

def tips (S : Finset VPlace) (n : ℕ) : LocalMaps S (coeff p J n) (coeff p I n) :=
  fun v g => {
    toFun := mulVec ((s.δ v g).map (PadicInt.toZModPow n))
    map_zero' := mulVec_zero _
    map_add' := mulVec_add _
  }

def Hands (n : ℕ) (a : Dye (coeff p I n)) : Prop :=
  ∀ g x, a g x = ((s.ρ g).map (PadicInt.toZModPow n)) *ᵥ x

private def solutionsEquiv {n} {a} (h : s.Hands n a) :
    Solutions S a (s.tips S n) ≃ (s.triple S).space (PadicInt.toZModPow n) := by
  apply Equiv.subtypeEquivRight
  intro x
  rw [Triple.mem_space, IsLocallyConstant.iff_continuous]
  simp_rw [h _ _]
  exact ⟨fun ⟨c,z,d⟩ => ⟨c,z,d⟩, fun w => ⟨w.cont,w.cocycle,w.primitive⟩⟩

theorem slope [PeriodRings] (hs : s.On) (hp : (pSpot p).toPlace ∈ S) (ha : archSpot ∈ S)
    {a : ∀ n, Dye (coeff p I n)} (h : ∀ n, s.Hands n (a n))
    (fin : ∀ n, Finite (Solutions S (a n) (s.tips S n))) :
    ∃ r : ℝ, r ≤ s.height + (s.plus : ℝ) ∧
      Tendsto (fun n => (logCard (Solutions S (a n) (s.tips S n)) -
        logCard (coeff p I n)) / (n * Real.log p)) atTop (𝓝 r) := by
  refine ⟨(finrank ℚ_[p] (s.space S) : ℝ) - Fintype.card I, ?_, ?_⟩
  · rw [sub_le_iff_le_add, add_assoc, add_comm (s.plus : ℝ)]
    exact_mod_cast s.bound hs hp ha
  simp_rw [sub_div, logCard, Nat.card_congr (s.solutionsEquiv (h _))]
  apply Tendsto.sub (log_growth ((s.triple S).slope
    (fun n => Finite.of_equiv _ (s.solutionsEquiv (h n)))).2)
  rw [← Nat.card_eq_fintype_card]
  apply log_growth
  exact Growth.red p I

omit [Fintype J] in
theorem split (hc : Continuous s.ρ) :
    ∃ N : CMP.Level, ∀ n a, s.Hands n a → a.SplitMod p N := by
  have pp := (Fact.out : p.Prime).pos
  have h : ∀ᶠ g in 𝓝 (1 : AbsGal ℚ), ∀ i j, (p : ℤ_[p]) ∣ (s.ρ g - 1) i j := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hc' : Continuous (fun g => ‖(s.ρ g - 1) i j‖) :=
      ((hc.sub continuous_const).matrix_elem i j).norm
    have hr : ‖(s.ρ 1 - 1) i j‖ < (p:ℝ) ^ (-(1:ℕ) : ℤ) := by
      rw [map_one, sub_self, Matrix.zero_apply, norm_zero]
      positivity
    filter_upwards [hc'.continuousAt.eventually (gt_mem_nhds hr)] with g hg
    have h := (PadicInt.norm_le_pow_iff_mem_span_pow ((s.ρ g - 1) i j) 1).mp (le_of_lt hg)
    rwa [pow_one, Ideal.mem_span_singleton] at h
  obtain ⟨U,hu,op,h1⟩ := mem_nhds_iff.mp h
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op h1
  refine ⟨N, fun n a ha => ⟨fun x => ⟨n, ?_⟩, fun g hg x => ?_⟩⟩
  · change _ = (0 : I → ZMod (p^n))
    funext i
    simp [Pi.smul_apply, nsmul_eq_mul]
  · obtain ⟨M,hM⟩ : ∃ M : Matrix I I ℤ_[p], s.ρ g - 1 = p • M := by
      choose M e using (fun i j => hu (hN hg) i j)
      refine ⟨.of M, Matrix.ext fun i j => ?_⟩
      rw [Matrix.smul_apply, nsmul_eq_mul]
      exact e i j
    let f := (PadicInt.toZModPow (p := p) n).mapMatrix (m := I)
    rw [ha]
    refine ⟨f M *ᵥ x, ?_⟩
    change p • (f M *ᵥ x) = f (s.ρ g) *ᵥ x - x
    rw [← smul_mulVec, ← map_nsmul, ← hM, map_sub, map_one, sub_mulVec, one_mulVec]

end OAI.NumberTheory.Langlands.BlochKato.TP.Arcs
