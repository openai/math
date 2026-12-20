module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Basic

/-! # TPM disintegrated clouds -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

variable {K : Type} [Field K]

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Deck E}

variable [NumberField K] {B : Board D K} {u : Ultrafilter ℕ+} {v : Flavor K}

section
variable {X : Type} [Finite X]

lemma Board.gap_le (B : Board D K) (t : ℕ+) (L : Layout D.S.Site X)
    (T : X → K) (hT : ∀ x, IsIntegral ℤ (T x))
    (fee : Flavor K → ℝ) (hc : fee .cold ≤ 0) (hf : ∀ q, fee (.fin q) ≤ 0)
    (ha : ∀ σ, ∀ p : B.Panel (.arch σ) t, p.cost L T ≤ B.cost L T + fee (.arch σ))
    (v : Flavor K) :
    B.cost L T + fee v - (B.μ v t).avg (fun p => p.cost L T) ≤
      ∑ σ, fee (.arch σ) := by
  let d w := (B.μ w t).avg (fun p => p.cost L T) - B.cost L T
  have a σ : d (.arch σ) ≤ fee (.arch σ) :=
    sub_le_iff_le_add'.mpr ((B.μ _ _).le_const (B.bounded_cost ..) (ha σ))
  have h : 0 ≤ ∑ σ, d (.arch σ) := by simpa [d] using B.pf t ∅ L T hT
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => a σ)
  cases v with
  | cold =>
    simp only [TPM.Panel.cold_cost, Mean.const, add_sub_cancel_left]
    exact hc.trans (h.trans hle)
  | fin q =>
    refine le_trans (sub_le_sub (add_le_of_nonpos_right (hf q)) le_rfl) (le_trans ?_ hle)
    simpa [d] using B.pf t {q} L T hT
  | arch σ =>
    have i := Finset.single_le_sum
      (f := fun τ => fee (.arch τ) - d (.arch τ))
      (fun τ _ => sub_nonneg.mpr (a τ)) (Finset.mem_univ σ)
    rw [Finset.sum_sub_distrib, show fee (.arch σ) - d (.arch σ) =
      B.cost L T + fee (.arch σ) - (B.μ (.arch σ) t).avg (fun p => p.cost L T)
      by unfold d; abel] at i
    exact i.trans (sub_le_self _ h)

/-- Concentration rate for any fixed integral tensor. -/
lemma Typical.rate (s : Typical u (B.μ v)) (r : ℕ+ → ℝ) (hr : ∀ t, 0 ≤ r t)
    (hu : Tendsto (fun t => r t / t) u (𝓝 (0:ℝ)))
    (L : Layout D.S.Site X) (T : X → K) (hT : ∀ x, IsIntegral ℤ (T x)) :
    Tendsto (fun i : B.Packet v => r i.1 * (i.2.cost L T - B.cost L T)) s.f (𝓝 0) := by
  let fee (t : ℕ+) (w : Flavor K) := w.k / (t : ℝ) * w.mass (w.emb B.σ₀ ∘ T)
  have tend (w) : Tendsto (fun t => r t * fee t w) u (𝓝 0) := by
    convert ((hu.mul_const w.k).mul_const (w.mass (w.emb B.σ₀ ∘ T))) using 1
    · funext; unfold fee; ring
    · simp
  let g (i : B.Packet v) := r i.1 * (B.cost L T + fee i.1 v - i.2.cost L T)
  suffices hz : Tendsto g s.f (𝓝 0) by
    have z := ((tend v).comp s.tendsto_u).sub hz
    rw [sub_zero] at z
    exact z.congr fun i => by rw [Function.comp_apply]; unfold g; ring
  have b t : Mean.Bounded (fun p => g ⟨t,p⟩) :=
    ((Mean.Bounded.const (B.cost L T + fee t v)).sub (B.bounded_cost v t L T)).const_mul (r t)
  have n t p : 0 ≤ g ⟨t,p⟩ :=
    mul_nonneg (hr t) (sub_nonneg.mpr (p.cost_dom L T))
  refine s.tendsto_zero (.of_forall b) (.of_forall n)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun t => ∑ σ, r t * fee t (.arch σ)) ?_ (fun t => (B.μ _ _).ge_const (b t) (n t)) ?_)
  · simpa using tendsto_finsetSum Finset.univ (fun σ _ => tend (.arch σ))
  · intro t
    dsimp only [g]
    rw [Mean.const_mul, Mean.sub, Mean.const, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (B.gap_le t L T hT _ ?_ ?_
      (fun _ p => p.cost_dom _ _) v) (hr t)
    · unfold fee; rw [Flavor.cold_k, zero_div, zero_mul]
    · exact fun q => mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one (by positivity))
        (Flavor.fin_mass_nonpos q hT)
end

omit [NumberField K] in
lemma real_wire {L S : Type} [Field L] {av : AbsoluteValue L ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S av na k) (e : K →+* L) (x y : S) :
    p.real (Layout.wire x y Bool) (e ∘ wire Bool K) = p.dist x y * Real.log 2 := by
  have hw : e ∘ wire Bool K = wire Bool L := by
    ext z
    simp [wire]
  rw [hw, QPrice.real, QPrice.val_wire]
  simp

lemma cofinal_nat (hu : u.toFilter ≤ atTop) :
    Tendsto (fun t : ℕ+ => (t : ℕ)) u atTop := by
  refine Tendsto.mono_left (tendsto_atTop.2 fun n => ?_) hu
  filter_upwards [eventually_ge_atTop (⟨n+1, by omega⟩ : ℕ+)] with t ht
  exact Nat.le_of_succ_le ht

lemma cofinal_real (hu : u.toFilter ≤ atTop) :
    Tendsto (fun t : ℕ+ => (t : ℝ)) u atTop :=
  tendsto_natCast_atTop_atTop.comp (cofinal_nat hu)

lemma log_div_zero (hu : u.toFilter ≤ atTop) :
    Tendsto (fun t : ℕ+ => Real.log t / t) u (𝓝 (0:ℝ)) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (cofinal_real hu)

namespace Typical
variable (s : Typical u (B.μ v))

lemma rate_step (r : ℕ+ → ℝ) (hr : ∀ t, 0 ≤ r t)
    (hu : Tendsto (fun t => r t / t) u (𝓝 (0:ℝ)))
    {x y : D.S.Site} {d} (h : Scene.Step x y d) :
    Tendsto (fun i : B.Packet v => (i.2.price.dist x y - d) * r i.1) s.f (𝓝 0) := by
  have hz := (s.rate r hr hu (Layout.wire x y Bool) (wire Bool K)
    (by intro z; simp only [wire]; split_ifs; exact isIntegral_one; exact isIntegral_zero)).div_const
        (Real.log 2)
  rw [zero_div] at hz
  refine hz.congr fun i => ?_
  rw [Panel.cost, Primer.cost, real_wire, real_wire, B.step h, ← sub_mul,
    ← mul_assoc, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne', mul_comm]

def sample (hu : u.toFilter ≤ atTop) : Sample B u v where
  f := s.f
  fst := s.fst
  nonnull := s.nonnull
  step := by
    intro x y d h
    have ht := s.rate_step (fun t => Real.sqrt t) (fun _ => Real.sqrt_nonneg _)
      (by
        simp only [Real.sqrt_div_self]
        exact (Real.tendsto_sqrt_atTop.comp (cofinal_real hu)).inv_tendsto_atTop) h
    filter_upwards [ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))] with i hi
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, le_div_iff₀ (by positivity)]
    simpa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using (le_of_lt hi)
  good := by
    constructor
    · exact tendsto_map'_iff.mpr ((cofinal_nat hu).comp s.tendsto_u)
    · intro x y d h
      refine tendsto_map'_iff.mpr ?_
      have z := s.rate_step (fun _ => 1) (fun _ => zero_le_one)
        (tendsto_const_nhds.div_atTop (cofinal_real hu)) h
      simp only [mul_one] at z
      change Tendsto (fun i : B.Packet v => i.2.price.dist x y) s.f _
      simpa using z.add_const d
    · intro hn R
      refine eventually_map.mpr (.of_forall fun i x _ y _ => ?_)
      exact (i.2.core_dist x y).trans (by rw [ite_eq_left hn, add_zero])
    · intro x y
      exact tendsto_map'_iff.mpr (s.rate_step _ (fun t => Real.log_nonneg
        (by exact_mod_cast t.2)) (log_div_zero hu) (.core x y))
end Typical

theorem cloud_exists (B : Board D K) (hu : u.toFilter ≤ atTop) :
    Nonempty (Cloud B u) := by
  choose m hm using fun v => Typical.disintegration u (B.μ v)
  exact ⟨{
    cofinal := hu
    mean := fun v => (m v).map (fun s => s.sample hu)
    disintegrate := hm }⟩

namespace Cloud
variable (C : Cloud B u)

lemma nonnull (s : Sample B u v) (A : Set (B.Packet v)) (hA : A ∈ s.f) :
    0 < (C.mean v).avg (({s | A ∈ s.f} : Set (Sample B u v)).indicator (fun _ => 1)) := by
  let U := ({s | A ∈ s.f} : Set (Sample B u v))
  rw [← (C.tendsto_mean (v := v) (g := A.indicator (fun _ => 1)) ?_
    (h := U.indicator (fun _ => 1)) ?_).limUnder_eq]
  · exact s.nonnull A hA
  · refine ⟨1, .of_forall fun t p => ?_⟩
    by_cases hi : (⟨t,p⟩ : B.Packet v) ∈ A <;> simp [hi]
  · intro y
    refine tendsto_const_nhds.congr' ?_
    by_cases h : y ∈ U
    · rw [Set.indicator_of_mem h]
      exact (show ∀ᶠ i in y.f.toFilter, i ∈ A from h).mono fun i hi => by simp [hi]
    · rw [Set.indicator_of_notMem h]
      exact (show ∀ᶠ i in y.f.toFilter, i ∉ A from
        Ultrafilter.compl_mem_iff_notMem.mpr h).mono fun i hi => by simp [hi]

lemma pos_of_pos (g : Sample B u v → ℝ) (hb : Mean.Bounded g) (hn : ∀ s, 0 ≤ g s)
    (s : Sample B u v) (A : Set (B.Packet v)) (hA : A ∈ s.f) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ y : Sample B u v, A ∈ y.f → ε ≤ g y) :
    0 < (C.mean v).avg g := by
  let U := ({y | A ∈ y.f} : Set (Sample B u v))
  have b : Mean.Bounded (U.indicator (fun _ => (1:ℝ))) :=
    ⟨1, fun y => by by_cases hy : y ∈ U <;> simp [hy]⟩
  refine (mul_pos hε (C.nonnull s A hA)).trans_le ?_
  rw [← Mean.const_mul]
  refine (C.mean v).mono (b.const_mul ε) hb fun y => ?_
  change ε * U.indicator (fun _ => (1:ℝ)) y ≤ _
  by_cases hy : y ∈ U
  · simpa [Set.indicator_of_mem hy] using h y hy
  · simpa [Set.indicator_of_notMem hy] using hn y

end Cloud
end OAI.NumberTheory.BSD.RADCOM.TPM
