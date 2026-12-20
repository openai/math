module

public import OAI.NumberTheory.BSD.C08.RotGerm
import OAI.NumberTheory.BSD.C08.Core.Red
import OAI.NumberTheory.BSD.C08.Core.Fair
import Mathlib.Analysis.Normed.Group.Tannery

public section
noncomputable section

open Filter Topology MeasureTheory

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {G : PhaseGroup}

namespace Rot.Germ

variable {R : Rot V G} (g : R.Germ)

theorem tends_log :
    Tendsto (fun s : V.Sample => logp s.p - s.n) g.u (𝓝 g.θ.t) :=
  Z.continuous_t.continuousAt.tendsto.comp g.tends

theorem half_le_log :
    ∀ᶠ (s : V.Sample) in g.u, s.n / 2 ≤ logp s.p := by
  filter_upwards [
    g.tends_log.eventually (le_mem_nhds (sub_lt_self g.θ.t zero_lt_one)),
    g.tendsto_n_atTop.eventually (eventually_ge_atTop (2 * (1 - g.θ.t)))] with s hs hs'
  linarith only [show _ ≤ _ from hs, hs']

theorem tendsto_logp :
    Tendsto (fun s : V.Sample => logp s.p) g.u atTop :=
  tendsto_atTop_mono' _ g.half_le_log (g.tendsto_n_atTop.atTop_div_const zero_lt_two)

/-- A fixed nonnegative observable with summable costs vanishes along
any germ: restrict to the moving prime tail. -/
theorem good_fixed (F : (p : pr) → (V.place p).Eval → ℝ) (hn : ∀ p e, 0 ≤ F p e)
    (ht : V.Tame (fun s => F s.p s.e) 0) :
    Tendsto (fun s : V.Sample => F s.p s.e) g.u (𝓝 0) := by
  let f (s : V.Sample) := F s.p s.e
  let H (s : V.Sample) := if s.n / 2 ≤ logp s.p then f s else 0
  have hnH (s) : 0 ≤ H s := by unfold H; split; exact hn ..; exact le_rfl
  have h_share (n p) : V.share H n p =
      if n / 2 ≤ logp p then V.share f 0 p else 0 := by
    by_cases h : n / 2 ≤ logp p
    · simp only [PlaceEnv.share, H, ite_eq_left h]; rfl
    · simp only [PlaceEnv.share, H, ite_eq_right h, integral_zero, mul_zero]
  have hb (n p) : ‖V.share H n p‖ ≤ ‖V.share f 0 p‖ := by
    rw [h_share]; split <;> simp
  have htH (n) : V.Tame H n := by
    refine ⟨fun p => ?_, ht.summable.norm.of_norm_bounded (hb n)⟩
    by_cases h : n / 2 ≤ logp p
    · simp only [H, ite_eq_left h]; exact ht.int p
    · simp only [H, ite_eq_right h]; exact integrable_zero ..
  have hp (p : pr) : Tendsto (fun n => V.share H n p) Rot.up (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Rot.up_le (eventually_gt_atTop (2 * logp p))] with n hn'
    rw [h_share, ite_eq_right (by linarith only [show 2 * logp p < n from hn'])]
  have htotal : Tendsto (V.total H) Rot.up (𝓝 0) := by
    unfold PlaceEnv.total
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence ht.summable.norm hp (.of_forall hb)
  apply (g.good H hnH (.of_forall htH) htotal).congr'
  filter_upwards [g.half_le_log] with s hs using ite_eq_left hs

end Rot.Germ

namespace Rot

variable (R : Rot V G)

theorem tame_comp {f : Z G → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (n) :
    V.Tame (fun s => f (R.θ s.n s.p s.e)) n := by
  constructor
  · obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
    exact fun p => Integrable.of_bound
      (hf.measurable.comp (R.measurable_θ n p)).aestronglyMeasurable C
      (.of_forall fun _ => hC _)
  · obtain ⟨M, hM⟩ := IsCompact.bddAbove_image hc Z.continuous_t.continuousOn
    apply summable_of_hasFiniteSupport
    apply ((primesLE (M+n)).finite_toSet.preimage Subtype.val_injective.injOn).subset
    intro p hp
    apply mem_primesLE.mpr
    by_contra h
    have hf0 (e) : f (R.θ n p e) = 0 := by
      by_contra hne
      apply h
      rw [← sub_le_iff_le_add]
      exact hM ⟨R.θ n p e, subset_tsupport f hne, rfl⟩
    apply hp
    simp only [PlaceEnv.share, hf0, integral_zero, mul_zero]

open C08

private def cost (V : PlaceEnv A pr) : SliceCost V.Sample where
  param := PlaceEnv.Sample.n
  up := Rot.up
  Tame := V.Tame
  total := V.total
  tame_zero := V.tame_zero
  total_zero := V.total_zero
  add h k := ⟨h.add k, h.total_add k⟩
  smul h c := ⟨h.smul c, PlaceEnv.total_smul ..⟩
  mono h k := h.total_mono k

private def mkGerm (u : Ultrafilter V.Sample) (hu : u.toFilter ≤ (cost V).fair)
    (z : Z G) (ht : Tendsto (fun s => R.θ s.n s.p s.e) u.toFilter (𝓝 z)) :
    R.Germ where
  u := u
  θ := z
  pu := SliceCost.map_param hu
  tends := ht
  good F hn hF hz :=
    (show (cost V).Null F from ⟨hn, hF, hz⟩).tendsto_fair.mono_left hu

variable [R.EqDist]

private theorem cost_hasLaw :
    (cost V).HasLaw (fun s => R.θ s.n s.p s.e) (κ G) :=
  fun f hf hc => ⟨.of_forall (R.tame_comp hf hc), (R.tendsto_sum f hf hc).mono_left Rot.up_le⟩

theorem exists_germ (z : Z G) : ∃ g : R.Germ, g.θ = z := by
  obtain ⟨u, hu, ht⟩ := (cost_hasLaw R).exists_ultrafilter z
  exact ⟨mkGerm R u hu z ht, rfl⟩

theorem integral_le_of_germ {f : Z G → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {F : V.Sample → ℝ} (hF : ∀ s, 0 ≤ F s) (ht : ∀ᶠ n in Rot.up, V.Tame F n)
    (h : ∀ g : R.Germ, ∀ δ > 0, ∀ᶠ s in g.u, f g.θ ≤ F s + δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Rot.up, (∫ z, f z ∂κ G) ≤ V.total F n + ε :=
  (cost_hasLaw R).lower_bound hf hc hF ht (fun u hu z ht => h (mkGerm R u hu z ht)) hε

end Rot
end OAI.NumberTheory.BSD
