module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairStable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairTest.Split.PairBins
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairLower

/-!
# Dissociation

Conclude stable recovery. Put the old relaxed test into the junction
decomposition; take a discard exponent large enough in terms of that
test's congestion (slack minus right rate). A fixed bin then peaks
macroscopically along the observation ultrafilter. It gives a stable test
with this gain (no need to alter the strike) and a lower bound on right rate.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open _root_.MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

namespace PairTest.Split

open Real Dress Pricing Pricing.Duel

variable {k : Kit C} {s : Scroll C} {c e : ℝ≥0}

variable {I : Type} {t : Timer I} {o : Observation I C} {A B : I → C} {U V : Duo I C}
  {D : Label I}

variable {P : Plan A B} {ρ d σ : ℝ}

private theorem uniform (hp : P.Valid t k o ρ d) :
    ∃ K, 0 < K ∧ ∀ᶠ i in t.fl, ∀ b,
      (test (P.bin b) i).source k / volume k P i ≤ K := by
  choose a u h using fun b => size_ratio (sourced (hp.valid b)) (vol_size hp)
  obtain ⟨K,hK⟩ := (Set.finite_range u).bddAbove
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), eventually_all.mpr fun b => ?_⟩
  filter_upwards [(h b).2] with i hi
  exact hi.2.trans ((hK (Set.mem_range_self b)).trans (le_max_left ..))

variable {T : ∀ i, PairTest (A i) (B i)} {f : Arr A B} {β ε u : ℝ}


private theorem norm_gain (ho : o.Law t k) (g : RelaxBound t k T β ε) :
    Gain t k o c e f T u ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in o.fl,
      let i := o.proj j
      δ ≤ normCall (T i) (o.read j) k c e (f i) (t.N i * u) (t.N i) := by
  refine exists_congr fun δ => and_congr_right fun _ => eventually_congr ?_
  filter_upwards [ho.tendsto.eventually g.good] with j h
  dsimp only [normCall]
  rw [mul_assoc, le_div_iff₀ (mul_pos (t.N_pos _) h.source_pos)]

private theorem ratio_upper (g : RelaxBound t k T β ε) :
    ∃ R, 0 < R ∧ ∀ᶠ i in t.fl, (T i).ratio k ≤ R := by
  obtain ⟨a,R,ha,h⟩ := g.ratio
  obtain ⟨_,v⟩ := h.exists
  exact ⟨R,ha.trans_le (v.1.trans v.2),h.mono fun _ hi => hi.2⟩

private theorem win (ho : o.Law t k) (g : RelaxBound t k T β ε)
    (gain : Gain t k o c e f T u)
    (hp : P.Valid t k o ρ d) (hs : ρ < σ) (hd : ε - β < d)
    {H : ℝ} (hH : 0 < H)
    (cap : ∀ᶠ j in o.fl,
      let i := o.proj j
      Probe (o.read j) k c e (f i) (t.N i * u) (t.N i * H)) :
    ∃ S α, StableBound t k S α σ ∧ Gain t k o c e f S u ∧ β - ε - σ ≤ α := by
  let := Fintype.ofFinite P.bins
  let S (b) := test (P.bin b)
  choose α v using fun b => stable (hp.valid b) (hp.slack.mono hs.le)
  obtain ⟨δ,hδ,gain⟩ := (norm_gain ho g).mp gain
  let η : ℝ := (1/4 * δ) / (Fintype.card P.bins + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,size⟩ := uniform hp
  obtain ⟨R,hR,ratio⟩ := ratio_upper g
  let δA := η / (K * (1+R))
  let δB := η / (K * (R*H))
  let W (b) (j : o.J) : Prop :=
    let i := o.proj j
    δA ≤ normCall (S b i) (o.read j) k c e (f i) (t.N i * u) (t.N i) ∧
    δB ≤ jam k (T i) * exp (t.N i * σ) * (S b i).right k
  suffices ∀ᶠ j in o.fl, ∃ b, W b j by
    obtain ⟨b,hb⟩ := Ultrafilter.eventually_exists_iff.mp this
    exact ⟨S b, α b, v b,
      (norm_gain ho (v b).toRelaxBound).mpr
        ⟨δA, by unfold δA; positivity, hb.mono fun _ h => h.1⟩,
      rate_transfer ho g (v b).toRelaxBound (by unfold δB; positivity)
        (hb.mono fun _ h => h.2)⟩
  have tnd := ho.tendsto
  filter_upwards [gain, cap, estimate ho hp hs c e, tnd.eventually g.good,
    tnd.eventually (vol_size hp).pos, tnd.eventually ratio, tnd.eventually size,
    tnd.eventually (eventually_all.mpr (fun b => (v b).good)),
    tnd.eventually (tiny g hd (R*H) hη)]
    with j gain p est gt he rat sz vv err
  refine peak (t.N_pos _) he (exp_pos _).le hH (fun _ => (exp_pos _).le)
    gt vv sz rat err ?_ (est gt p)
  unfold η
  rw [div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left gain (by norm_num)

section Powers

variable {A B : C} {p : I → Shape}

private theorem ports (hp : ∀ i, Fintype.card (p i).pos = t.n i)
    (ha : k.good A) (pa : 0 < k.rank A) :
    PortBounds t k (powers p A) where
  stable := by
    obtain ⟨r,hr⟩ := ha
    exact ⟨r,Eventually.of_forall fun i => by
      rw [mul_comm, Timer.N, ← hp]; exact hr.pow _⟩
  logs := by
    refine ⟨|Real.log (k.rank A)|, Eventually.of_forall fun i => ?_⟩
    rw [rank_eq hp pa, log_exp, abs_mul, abs_of_pos (t.N_pos _)]
    exact ⟨exp_pos _, (mul_comm ..).le⟩

private theorem cap (ho : o.Law t k) (hp : ∀ i, Fintype.card (p i).pos = t.n i)
    (ha : k.good A) (hb : k.good B) (c e) (f : Mor A B) (u : ℝ) :
    ∃ H, 0 < H ∧ ∀ᶠ j in o.fl,
      let i := o.proj j
      Probe (o.read j) k c e (powersMap p f i) (t.N i * u) (t.N i * H) := by
  obtain ⟨z,hz⟩ := Scroll.common_cap (valid_leaf ha c) (valid_leaf hb e) f
  obtain ⟨H,h⟩ := exists_gt (max 0 (z-u))
  rw [max_lt_iff, sub_lt_iff_lt_add'] at h
  refine ⟨H, h.1, Eventually.of_forall fun j =>
    ⟨ha.pow _, hb.pow _, mul_nonneg (t.N_nonneg _) h.1.le, ?_⟩⟩
  let i := o.proj j
  have hs := ho.reads j
  have b := hs.power_cap ha hb (p i) (hz _ hs)
  rw [hp] at b
  apply (hs.power_capped ha hb (p i) c e f).call_eq_zero.mpr
  rw [← mul_add]
  exact measure_mono_null (Set.Ioi_subset_Ioi
    (mul_le_mul_of_nonneg_left h.2.le (t.N_nonneg _))) b

end Powers

private theorem weaken {S : ∀ i, PairTest (A i) (B i)}
    (v : StableBound t k S β ε) (h : ε ≤ σ) : StableBound t k S β σ :=
  { v with slack := fun η r => v.slack η (h.trans_lt r) }

end PairTest.Split

open PairTest PairTest.Split Dress

public theorem stablePriceTheorem : StablePriceTheorem := by
  intro C _ I t k o ho du p hp c e A B ha hb f d z ε hd hz hε
  have a := valid_leaf ha c
  have b := valid_leaf hb e
  have m := mass_pos (ho.base.capped a b f) hd hz
  have pa := ports hp ha (m.trans_le (ho.base.mass_src a b f))
  have pb := ports hp hb (m.trans_le (ho.base.mass_tgt a b f))
  obtain ⟨T,u,β,τ,_,g,gain,high⟩ :=
    (rowPriceTheorem ho hp c e ha hb f hd).lower z hz
  obtain ⟨σ,hσ,small,safe⟩ :
      ∃ σ, 0 < σ ∧ σ < ε ∧ z < u + d * (β - τ - σ) := by
    have h : ContinuousWithinAt (fun σ => u + d * (β - τ - σ)) (Set.Ioi 0) 0 := by fun_prop
    apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
    exact Eventually.and self_mem_nhdsWithin (Eventually.and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε))
      (h.eventually (lt_mem_nhds (by simpa using high))))
  obtain ⟨D,hD⟩ := exists_gt (max 0 (τ-β))
  rw [max_lt_iff] at hD
  obtain ⟨P,hP⟩ := du pa pb (half_pos hσ) hD.1
  obtain ⟨H,hH,hc⟩ := cap ho hp ha hb c e f u
  obtain ⟨S,α,v,sg,bound⟩ := win ho g gain hP (half_lt_self hσ) hD.2 hH hc
  exact ⟨S,u,α,weaken v small.le,sg,safe.trans_le (by gcongr)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
