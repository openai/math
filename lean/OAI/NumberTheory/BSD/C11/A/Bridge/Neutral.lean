module

public import OAI.NumberTheory.BSD.C11.A.Bridge.Basic
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.Prob.Law.Weak

/-! Collapse of the bundle law when centered Bridge energy tends to zero. -/

public section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

namespace OAI.NumberTheory.BSD
variable {ι : Type*} {l : Filter ι} [l.NeBot] {m : ℝ}

lemma Law.tendsto_amp_one {a : ι → Law}
    (hm : Tendsto (fun i => (a i).mass) l (𝓝 m))
    (ha : Tendsto (fun i => (a i).absMean) l (𝓝 0)) :
    Tendsto a l (𝓝 ((1 : Law).amp m)) := by
  have h : 0 ≤ m := ge_of_tendsto hm (.of_forall fun i => (a i).mass_nonneg)
  rw [Law.tendsto_iff, Law.mass_amp _ h, Law.mean_amp _ h, Law.mass_one, Law.mean_one,
    mul_zero, mul_one]
  refine ⟨hm, squeeze_zero_norm (fun i => (a i).abs_mean_le) ha, fun s => ?_⟩
  rw [Law.call_amp _ h, Law.call_one]
  have hz : Tendsto (fun i => (a i).call s - (a i).mass * max (-s) 0) l (𝓝 0) :=
    squeeze_zero_norm (fun i => (a i).call_approx s) ha
  simpa using hz.add (hm.mul_const (max (-s) 0))

lemma Degree.tendsto_law_amp_one {K : ι → Type*} [∀ i, RankLat (K i)]
    {D : ∀ i, Degree (K i)} (hf : ∀ i, (D i).Finite)
    (hm : Tendsto (fun i => total (K i)) l (𝓝 m))
    (he : Tendsto (fun i => (D i).energy) l (𝓝 0)) :
    Tendsto (fun i => (D i).law) l (𝓝 ((1 : Law).amp m)) := by
  refine Law.tendsto_amp_one (by simpa only [(hf _).mass_law]) ?_
  have t := (hm.mul (he.const_mul 2)).sqrt
  rw [mul_zero, mul_zero, Real.sqrt_zero] at t
  refine squeeze_zero (fun i => (D i).law.absMean_nonneg) (fun i => Real.le_sqrt_of_sq_le ?_) t
  simpa only [(hf i).mass_law, (hf i).second_law] using Law.absMean_sq_le_second (hf i).sq_law

lemma C11.Bridge.tendsto {β : ℝ} (hβ : 0 < β)
    {L M : ι → Type*} [∀ i, RankLat (L i)] [∀ i, RankLat (M i)]
    {D : ∀ i, Degree (L i)} {H : ∀ i, Degree (M i)}
    {f : ∀ i, L i → M i} {c : ι → ℝ}
    (hb : ∀ i, Bridge (f i) (D i).reg (D i) (H i) β (c i))
    (hf : ∀ i, Embed 1 (f i)) (hd : ∀ i, (D i).Finite)
    (hm : Tendsto (fun i => total (L i)) l (𝓝 m))
    (hc : Tendsto c l (𝓝 0)) (he : Tendsto (fun i => (D i).energy) l (𝓝 0)) :
    Tendsto (fun i => (H i).law) l (𝓝 ((1 : Law).amp m)) := by
  have b i := (hb i).energy (hf i) hβ (hd i)
  refine Degree.tendsto_law_amp_one (fun i => (b i).1) (hm.congr fun i => ?_) ?_
  · simpa only [(hf i).top, one_mul, total] using ((hf i).len_eq ⊤).symm
  · have t := ((he.const_mul 2).sub hc).div_const (2 * β)
    rw [mul_zero, sub_zero, zero_div] at t
    refine squeeze_zero (fun i => (b i).1.energy_nonneg) (fun i => ?_) t
    refine (le_div_iff₀ (by positivity)).mpr ?_
    linarith only [(b i).2]

end OAI.NumberTheory.BSD
