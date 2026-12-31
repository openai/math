module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Replay.Near

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Passing BoxEnergy through a replay

The proof uses countable incompleteness (available for the applications)
for slack and perturbation of vertices onto simple flags.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Replay
open Filter
open scoped Topology

variable {I X H : Type} {Y : I → Type}
  [PseudoMetricSpace X] [∀ i, PseudoMetricSpace (Y i)]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : UFrame I} [U.CI] {D : DegreePair X} {F : ∀ i, DegreePair (Y i)}

/-- Abstract hypotheses at one time. Only distances play from replay.
Fees `f,F` are starting-surplus budgets scaled as intercepts (such that
fee times squared distance scales as squared reading). -/
structure Carries (R : Replay U D F) (w : X → H) (f : X → ℝ)
    (W : ∀ i, Y i → H) (g : ∀ i, Y i → ℝ) (s : ∀ i, Set (Y i)) : Prop where
  dense : ∀ i, Dense (s i)
  energy : ∀ᶠ i in U.f, BoxEnergy (s i) (W i) (fun x e => g i x ≤ e)
  small {x a} : R.Near x a → ∀ e, f x < e →
    ∀ᶠ i in U.f, g i (a i) ≤ e * R.r i ^ 2
  sees {x y a b} : R.Near x a → R.Near y b → ∀ L : H →ₗ[ℝ] ℝ,
    (∀ z, |L z| ≤ ‖z‖) →
    Tendsto (fun i => L (W i (a i) - W i (b i)) / R.r i ^ 2)
      U.f (𝓝 (L (w x - w y)))


variable {n : ℕ} {v : Box n X} {V : ∀ i, Box n (Y i)}
  {R : Replay U D F}
  {w : X → H} {W : ∀ i, Y i → H} {f : X → ℝ} {g : ∀ i, Y i → ℝ}
  {s : ∀ i, Set (Y i)}

private lemma infinitesimal (U : UFrame I) [U.CI] :
    ∃ z : I → ℝ, (∀ i, 0 < z i) ∧ Tendsto z U.f (𝓝 0) := by
  obtain ⟨m,hm⟩ := UFrame.CI.exists_tendsto U
  exact ⟨fun i => 1/((m i:ℝ)+1), fun i => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm⟩

lemma exists_match (v : Box n X) (R : Replay U D F)
    (hs : ∀ i, Dense (s i)) :
    ∃ V, R.Match v V ∧ ∀ i a, V i a ∈ s i := by
  obtain ⟨z,hp,ht⟩ := infinitesimal U
  have h i a : ∃ y ∈ s i, R.d i y (R.play i (v a)) ≤ z i := by
    obtain ⟨y,hy,hm⟩ := Metric.dense_iff.mp (hs i) (R.play i (v a))
      _ (mul_pos (hp i) (R.pos i))
    exact ⟨y,hm,(div_le_iff₀ (R.pos i)).mpr (Metric.mem_ball.mp hy).le⟩
  choose V hm hb using h
  exact ⟨V,fun a => squeeze_zero (fun _ => R.d_nonneg ..) (fun i => hb i a) ht, hm⟩

omit [U.CI] in
lemma Match.edges (h : R.Match v V) {r r' : ℝ} (hr : r < r') (hv : v.Edges r) :
    ∀ᶠ i in U.f, (V i).Edges (r' * R.r i) := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun j => ?_
  have ht := (h (Function.update a j false)).sep (h (Function.update a j true))
  exact (ht.eventually (gt_mem_nhds ((hv a j).trans_lt hr))).mono
    fun i hi => (div_le_iff₀ (R.pos i)).mp (le_of_lt hi)

omit [U.CI] in
private lemma imp {p q : I → Prop}
    (h : (∀ᶠ i in U.f, p i) → ∀ᶠ i in U.f, q i) :
    ∀ᶠ i in U.f, p i → q i := by
  by_cases hp : ∀ᶠ i in U.f, p i
  · exact (h hp).mono fun _ hi _ => hi
  · exact (Ultrafilter.eventually_not.mpr hp).mono fun _ hi hi' => (hi hi').elim

omit [U.CI] in
private lemma cube {p : I → Fin n → ℝ} (hp : ∀ᶠ i in U.f, InCube (p i)) :
    ∃ q, InCube q ∧ Tendsto p U.f (𝓝 q) := by
  obtain ⟨q,hc,hq⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.ultra.map p)
    (hp.mono fun i => (inCube_iff_mem_Icc (p i)).mp)
  exact ⟨q,(inCube_iff_mem_Icc _).mpr hc,hq⟩

namespace Carries

variable [CAT0 X] [∀ i, CAT0 (Y i)]
variable (h : R.Carries w f W g s)

include h

lemma tubes (m : R.Match v V) {e e'} (he : e < e') (hv : ∀ q, InCube q → f (v.eval q) ≤ e) :
    ∀ᶠ i in U.f, ∃ ε > 0, ∀ p, InCube p → ∀ y, dist y ((V i).eval p) < ε →
      g i y ≤ e' * R.r i ^ 2 := by
  obtain ⟨z,hz,ht⟩ := infinitesimal U
  suffices H : ∀ᶠ i in U.f, ∀ p, InCube p → ∀ y, dist y ((V i).eval p) < z i * R.r i →
      g i y ≤ e' * R.r i ^ 2 from H.mono fun i hi => ⟨_,mul_pos (hz i) (R.pos i),hi⟩
  have : ∀ i, Nonempty (Y i) := fun i => ⟨V i (fun _ => false)⟩
  refine U.eventually_forall.mpr fun p => imp fun hp =>
    U.eventually_forall.mpr fun y => imp fun hy => ?_
  obtain ⟨q,hc,hq⟩ := cube hp
  refine h.small ((m.eval hq hp).further ?_) _ ((hv q hc).trans_lt he)
  exact squeeze_zero' (Eventually.of_forall fun _ => R.d_nonneg ..)
    (hy.mono fun i hi => (div_le_iff₀ (R.pos i)).mpr hi.le) ht

omit [U.CI] in
lemma faces (m : R.Match v V) (j : Fin n) {L : H →ₗ[ℝ] ℝ}
    (hL : ∀ z, |L z| ≤ ‖z‖) {a a' : ℝ} (ha : a' < a)
    (hv : ∀ q, InCube q →
      a ≤ L (w (v.eval (Function.update q j 1)) - w (v.eval (Function.update q j 0)))) :
    ∀ᶠ i in U.f, ∀ p, InCube p →
      a' * R.r i ^ 2 ≤ L (W i ((V i).eval (Function.update p j 1)) -
                           W i ((V i).eval (Function.update p j 0))) := by
  refine U.eventually_forall.mpr fun p => imp fun hp => ?_
  obtain ⟨q,hc,hq⟩ := cube hp
  have hq' t : Tendsto (fun i => Function.update (p i) j t) U.f
      (𝓝 (Function.update q j t)) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    by_cases hk : k = j
    · simp only [hk, Function.update_self]; exact tendsto_const_nhds
    · simp only [Function.update_of_ne hk]; exact tendsto_pi_nhds.mp hq k
  have hx := m.eval (hq' 1) (hp.mono fun _ hi => hi.update _ ⟨zero_le_one, le_rfl⟩)
  have hy := m.eval (hq' 0) (hp.mono fun _ hi => hi.update _ ⟨le_rfl, zero_le_one⟩)
  exact ((h.sees hx hy L hL).eventually (lt_mem_nhds (ha.trans_le (hv q hc)))).mono
    fun i hi => (le_div_iff₀ (pow_pos (R.pos i) 2)).mp (le_of_lt hi)

lemma box : BoxEnergy Set.univ w (fun x e => f x ≤ e) := by
  intro n v L r e c _ hL hr hv hfee hc hf
  have ht : Tendsto (fun t => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hrt := ht.const_add r
  have het := ht.const_add e
  rw [add_zero] at hrt het
  let b (t) (j) := max (c j - t) 0
  have hb (j) : Tendsto (fun t => b t j) (𝓝[>] (0 : ℝ)) (𝓝 (c j)) := by
    simpa [hc] using ((ht.const_sub (c j)).max (tendsto_const_nhds (x := (0:ℝ))))
  obtain ⟨V,m,hV⟩ := exists_match v R h.dense
  obtain ⟨ε,hε,hfee⟩ := hfee
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun j _ => (hb j).pow 2) ((hrt.pow 2).mul (het.const_mul 2)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (hpos : 0 < t)
  have hfaces : ∀ᶠ i in U.f, ∀ j, b t j ≠ 0 → ∀ p, InCube p →
      b t j * R.r i ^ 2 ≤ L (W i ((V i).eval (Function.update p j 1)) -
                                W i ((V i).eval (Function.update p j 0))) j := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : b t j = 0
    · exact Eventually.of_forall fun i hne => (hne hj).elim
    have ha : b t j < c j := by
      rw [show b t j = _ from (max_choice _ _).resolve_right hj]
      exact sub_lt_self _ hpos
    have hcj : 0 < c j := (show 0 ≤ b t j from le_max_right _ _).trans_lt ha
    let Lj := (LinearMap.proj j).comp L
    have hLj (z) : |Lj z| ≤ ‖z‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [sq_abs]
      exact (Finset.single_le_sum (f := fun k => L z k ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (hL z)
    exact (h.faces m j hLj ha (hf j hcj.ne')).mono fun _ hi _ => hi
  have he := h.tubes m (lt_add_of_pos_right e hpos) fun q hq =>
    hfee q hq _ (by simpa using hε)
  obtain ⟨i,hi,hf',he',hr'⟩ := (h.energy.and (hfaces.and
    (he.and (m.edges (lt_add_of_pos_right r hpos) hv)))).exists

  have hy := hi (V i) L _ _ (fun j => b t j * R.r i ^ 2) (hV i) hL
    (mul_nonneg (add_nonneg hr hpos.le) (R.pos i).le) hr' he'
    (fun _ => mul_nonneg (le_max_right ..) (sq_nonneg _))
    (fun j hj => hf' j (left_ne_zero_of_mul hj))
  simp only [mul_pow,← Finset.sum_mul] at hy
  refine le_of_mul_le_mul_right ?_ (pow_pos (pow_pos (R.pos i) 2) 2)
  exact hy.trans (le_of_eq (by ring))

end Carries
end OAI.NumberTheory.Langlands.BlochKato.HS.Replay
