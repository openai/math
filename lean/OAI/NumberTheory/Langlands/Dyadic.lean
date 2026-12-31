module

public import OAI.NumberTheory.Langlands.SampleSet
public import Mathlib.Analysis.Asymptotics.Lemmas
import OAI.NumberTheory.Langlands.PNT.Intervals

/-!
# Sampling from logarithmic-density windows

If a set of degree-one primes has only o(T) missing mass on each large
logarithmic window [T,2T], we can select centers with o(1) missing mass
on each fixed width. We also ensure neighboring centers satisfy the
subquadratic gap condition, by selecting one center per dyadic window.

Used at the regular-character masking step (Z:mask).
-/

open Filter Set Topology

namespace OAI.NumberTheory.Langlands

/-- Elementary diagonal choice: from existence eventually at each fixed
precision, obtain (admissible) choices with precision tending to infinity. -/
private lemma diag {α : Type} (s : ℕ → Set α) (hs : ∀ k, (s k).Nonempty)
    (p : ℕ → α → Prop) (hp : ∀ n, ∀ᶠ k in atTop, ∃ u ∈ s k, p n u) :
    ∃ u : ℕ → α, (∀ k, u k ∈ s k) ∧ ∀ n, ∀ᶠ k in atTop, ∃ m ≥ n, p m (u k) := by
  classical
  let m k := Nat.findGreatest (fun n => ∃ u ∈ s k, p n u) k
  have h k : ∃ u ∈ s k, (∃ v ∈ s k, p (m k) v) → p (m k) u := by
    by_cases he : ∃ v ∈ s k, p (m k) v
    · obtain ⟨u,hu,hp'⟩ := he
      exact ⟨u,hu,fun _ => hp'⟩
    · exact (hs k).imp fun _ hu => ⟨hu, fun h => (he h).elim⟩
  choose u hu husing using h
  refine ⟨u,hu,fun n => ?_⟩
  filter_upwards [eventually_ge_atTop n, hp n] with k hk he
  exact ⟨m k, Nat.le_findGreatest hk he, husing k (Nat.findGreatest_spec (P := fun m => ∃ v ∈ s k, p m v) hk he)⟩

namespace PNT.Size

variable {ι : Type} (S : PNT.Size ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)

include hw in
private lemma nonneg (s) : 0 ≤ S.mass w s :=
  Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (S.L_pos i).le (S.pos i).le) (hw i)

include hw in
private lemma mono {s t} (h : s ⊆ t) (ht : BddAbove t) :
    S.mass w s ≤ S.mass w t := by
  simpa only [mass_sdiff _ _ h ht, sub_nonneg] using nonneg S w hw (t \ s)

/-- Find a subinterval of length 2^n with no greater density. -/
private lemma subinterval (n : ℕ) (d : ℝ) {k : ℕ} (hk : n ≤ k) (x : ℝ)
    (h : S.mass w (Ioc x (x + 2^k)) ≤ d * 2^k) :
    ∃ y, x ≤ y ∧ y + 2^n ≤ x + 2^k ∧ S.mass w (Ioc y (y + 2^n)) ≤ d * 2^n := by
  induction k, hk using Nat.le_induction generalizing x with
  | base => exact ⟨x, le_rfl, le_rfl, h⟩
  | succ k _ ih =>
    rw [pow_succ, mul_two, ← add_assoc] at h ⊢
    have hp : 0 ≤ (2:ℝ)^k := by positivity
    by_cases hl : S.mass w (Ioc x (x + 2^k)) ≤ d * 2^k
    · obtain ⟨y,a,b,c⟩ := ih x hl
      exact ⟨y,a,b.trans (le_add_of_nonneg_right hp),c⟩
    · have hd : Ioc (x + 2^k) (x + 2^k + 2^k) =
          Ioc x (x + 2^k + 2^k) \ Ioc x (x + 2^k) := by
        ext; simp only [mem_Ioc, Set.mem_sdiff]; grind
      have hr : S.mass w (Ioc (x + 2^k) (x + 2^k + 2^k)) ≤ d * 2^k := by
        rw [hd, mass_sdiff _ _
          (Ioc_subset_Ioc_right (le_add_of_nonneg_right hp)) bddAbove_Ioc]
        linarith
      obtain ⟨y,a,b,c⟩ := ih _ hr
      exact ⟨y,(le_add_of_nonneg_right hp).trans a,b,c⟩

include hw in
private lemma centers (h : Tendsto (fun t : ℝ => S.mass w (Icc t (2*t)) / t) atTop (𝓝 0)) :
    ∃ u : ℕ → ℝ, (∀ k, u k ∈ Icc (2^k) (2 * 2^k)) ∧
      ∀ r, Tendsto (fun k => S.mass w (Icc (u k - r) (u k + r))) atTop (𝓝 0) := by
  let p (n : ℕ) (u : ℝ) := S.mass w (Icc (u - 2^n/4) (u + 2^n/4)) ≤ (2^n)⁻¹
  let s (k : ℕ) : Set ℝ := Icc (2^k) (2 * 2^k)
  have ht : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hs k : (s k).Nonempty :=
    nonempty_Icc.mpr (le_mul_of_one_le_left (by positivity) one_le_two)
  have hp (n : ℕ) : ∀ᶠ k in atTop, ∃ u ∈ s k, p n u := by
    let d := ((2:ℝ)^n)⁻¹ / 2^n
    have hd : 0 < d := by unfold d; positivity
    filter_upwards [eventually_ge_atTop n, (h.comp ht).eventually (gt_mem_nhds hd)] with k hk h
    have h' := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).mp h.le
    rw [two_mul] at h'
    obtain ⟨y,a,b,c⟩ := subinterval S w n d hk _ <|
      (mono S w hw Ioc_subset_Icc_self bddAbove_Icc).trans h'
    have hpos : 0 < (2:ℝ)^n := by positivity
    refine ⟨y + 2^n/2, ⟨by linarith, by linarith⟩, ?_⟩
    unfold d at c
    rw [div_mul_cancel₀ _ hpos.ne'] at c
    refine (mono S w hw ?_ bddAbove_Ioc).trans c
    intro z hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨u,hu,hu'⟩ := diag s hs p hp
  refine ⟨u,hu,fun r => tendsto_order.2
    ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (nonneg S w hw _),
      fun ε hε => ?_⟩⟩
  obtain ⟨n,hr,h0⟩ := ((ht.eventually (eventually_ge_atTop (r*4))).and
    (ht.inv_tendsto_atTop.eventually (gt_mem_nhds hε))).exists
  filter_upwards [hu' n] with k hk
  obtain ⟨m,hm,hp⟩ := hk
  have hnm : (2:ℝ)^n ≤ 2^m := pow_le_pow_right₀ one_le_two hm
  have h' : r ≤ (2:ℝ)^m / 4 := (le_div_iff₀ (by norm_num)).mpr (hr.trans hnm)
  exact ((mono S w hw
      (Icc_subset_Icc (sub_le_sub_left h' _) (by gcongr)) bddAbove_Icc).trans hp).trans_lt
        ((inv_anti₀ (by positivity) hnm).trans_lt h0)

end PNT.Size

open Classical Asymptotics in
public theorem SampleSet.exists_dyadic {F : Type} [Field F] [NumberField F]
    (S : Set (FinPlace F)) (hdeg : ∀ v ∈ S, v.q = v.p.val)
    (h : Tendsto (fun t : ℝ => (PNT.ideals F).mass
      (fun v => if v.q = v.p.val ∧ v ∉ S then (1 : ℝ) else 0) (Icc t (2*t)) / t)
      atTop (𝓝 0)) :
    ∃ u, SampleSet S u ∧ Monotone u ∧
      (fun j => u (j + 1)) =o[atTop] (fun j => u j ^ 2) := by
  obtain ⟨u,hu,hu'⟩ := PNT.Size.centers _ _ (fun _ => by split <;> simp) h
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono (fun j => (hu j).1)
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine ⟨u, ⟨hdeg, ht, fun r _ => hu' r⟩, monotone_nat_of_le_succ fun j => ?_, ?_⟩
  · apply (hu j).2.trans
    simpa only [pow_succ'] using (hu (j+1)).1
  · refine isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (4/c))] with j hj
    rw [Real.norm_of_nonneg ((show (0:ℝ) ≤ 2^(j+1) by positivity).trans (hu _).1),
      Real.norm_of_nonneg (sq_nonneg _)]
    apply (hu _).2.trans
    rw [pow_succ]
    nlinarith [(hu j).1, (div_le_iff₀ hc).mp hj, pow_pos (show (0:ℝ)<2 by norm_num) j]

end OAI.NumberTheory.Langlands
