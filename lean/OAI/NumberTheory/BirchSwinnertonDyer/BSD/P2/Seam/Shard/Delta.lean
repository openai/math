module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Potential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BasicImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Similarity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Seam.Shard

open Guard Rx Filter Set _root_.MeasureTheory MeasureTheory Topology
open scoped ENNReal Classical

variable {F : Level} {p s : Profile} {K : Set F.Time} {d η : ℝ}

/-- δ = d². A shard in K of one color with height and diameter ≤ δ. -/
structure Tiny (K : Set F.Time) (d : ℝ) (p : Profile) : Prop where
  nonneg : 0 ≤ p
  height (x) : p.down F x ≤ d^2
  sub : tsupport (p.down F) ⊆ K
  small {x y} : x ∈ tsupport (p.down F) → y ∈ tsupport (p.down F) →
    x.g = y.g ∧ |x.t - y.t| ≤ d^2

private lemma sq_lim : Tendsto (fun d : ℝ => d^2) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).pow 2

private lemma clopen (F : Level) :
    IsClopen {z : F.Time × F.Time | z.1.g = z.2.g} :=
  (isClopen_discrete {p : F.G × F.G | p.1 = p.2}).preimage
    ((TimeType.continuous_g.comp' continuous_fst).prodMk
      (TimeType.continuous_g.comp' continuous_snd))

/-- Uniform continuity: within each color take the time distance.
Use compactness on the set of pairs of the same color. -/
private lemma osc {f : F.Time → ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hη : 0 < η) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ y ∈ K, x.g = y.g → |x.t-y.t| ≤ d^2 →
      f x ≤ f y + η := by
  let S := {z : F.Time × F.Time | z.1.g = z.2.g}
  have hs : IsClosed S := (clopen F).isClosed
  have lo : ∃ c > 0, ∀ z ∈ K ×ˢ K ∩ S, c ≤ max |z.1.t-z.2.t| (f z.2 + η - f z.1) := by
    refine ((hK.prod hK).inter_right hs).exists_forall_le' ?_ ?_
    · refine ContinuousOn.sup ?_ ?_
      · exact ((TimeType.continuous_t.comp' continuous_fst).sub
          (TimeType.continuous_t.comp' continuous_snd)).abs.continuousOn
      exact ((hf.comp continuousOn_snd (fun _ h => h.1.2)).add continuousOn_const).sub
        (hf.comp continuousOn_fst (fun _ h => h.1.1))
    · intro z hz
      by_cases e : z.1.t = z.2.t
      · rw [TimeType.ext e hz.2]; simpa
      exact lt_max_of_lt_left (abs_pos.mpr (sub_ne_zero.mpr e))
  obtain ⟨c,hc,h⟩ := lo
  filter_upwards [sq_lim.eventually (gt_mem_nhds hc)] with d hd x hx y hy e ds
  exact sub_nonneg.mp (hc.le.trans ((le_max_iff.mp (h (x,y) ⟨⟨hx,hy⟩,e⟩)).resolve_left
    (ds.trans_lt hd).not_ge))

/-- Cost bound at a fixed place. For all sufficiently small d, for
all tiny shards, **any** upper bound A on the potential on the
shard gives a cost bound A+η. -/
private def GoodAt (K : Set F.Time) (s : Profile) (w : Place F) (η : ℝ) : Prop :=
  ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ p, Tiny K d p →
    ∀ A, (∀ x ∈ tsupport (p.down F), potential F w s x ≤ A) →
      cost F w (ofSeam p) (ofSeam s) ≤ ENNReal.ofReal (A+η)

section Finite

private lemma M_bound (hK : IsCompact K) (v : FPlace F) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x ∈ K, ∀ y, x ≠ y → M v (some x) (some y) ≤ C := by
  obtain ⟨B,hB⟩ := hK.bddAbove_image (f := fun x => Real.exp x.t) (by fun_prop)
  refine ⟨ENNReal.ofReal (period v) * ENNReal.ofReal B *
    ((index v : ℝ≥0∞)⁻¹ + ENNReal.ofReal (v.breakBound ℚ)), ?_, fun x hx y h => ?_⟩
  · have : (index v : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (index_pos' v).ne'
    finiteness
  rw [M]
  refine mul_le_mul' (mul_le_mul_right ((min_le_left ..).trans
    (ENNReal.ofReal_le_ofReal (hB ⟨x,hx,rfl⟩))) _) (add_le_add_right ?_ _)
  refine (lintegral_mono_set (indices_subset_bound v (by simpa))).trans ?_
  refine (lintegral_mono (density_le_one v)).trans ?_
  simp

/-- Just the one active term can contribute in the orbit. -/
private lemma tiny_sum (v : FPlace F) (w : Place F) (hp : Tiny K d p) (hd : d^2 < period v)
    {x : F.Time} (hx : x ∈ tsupport (p.down F)) (y : F.Time) :
    finiteSum v w (orbit v x) (ofSeam p) (some x) (some y) ≤
      ENNReal.ofReal (d^2) * M v (some x) (some y) := by
  rw [finiteSum_eq]
  simp [cap]
  rw [tsum_eq_single (⟨x,self_mem_orbit v x⟩ : orbit v x)]
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hp.height x)) (min_le_left ..)
  rintro ⟨z,hz⟩ ne
  have h : p.down F z = 0 := by
    by_contra h
    obtain ⟨g,t⟩ := hp.small (subset_tsupport _ h) hx
    exact ne (Subtype.ext (TimeType.ext (SameOrbit.t_eq hz (t.trans_lt hd)).symm g))
  simp [h]

private lemma good_fin (hK : IsCompact K)
    (hs : 0 ≤ s) (ks : s.Compact) (dis : Disjoint K (tsupport (s.down F)))
    (v : FPlace F) (hη : 0 < η) : GoodAt K s (.finite v) η := by
  obtain ⟨C,hC,h⟩ := M_bound hK v
  have t := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal sq_lim) (.inr hC)
  rw [ENNReal.ofReal_zero,zero_mul] at t
  filter_upwards [sq_lim.eventually (gt_mem_nhds (period_pos v)),
      t.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hη))] with d hd err p hp A hA
  refine cost_fin_seams_le v (fun x y _ hx hy => ?_)
  have hx' := subset_tsupport _ hx.ne'
  have sx : s.down F x = 0 :=
    image_eq_zero_of_notMem_tsupport (dis.notMem_of_mem_left (hp.sub hx'))
  have ne : x ≠ y := by rintro rfl; exact hy.ne' sx
  rw [finiteSum_add _ _ _ ((ofSeam_nonneg _).mpr hp.nonneg) ((ofSeam_nonneg _).mpr hs)]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (add_le_add_left (hA x hx') η))
  rw [add_comm _ η, ENNReal.ofReal_add hη.le (potential_nonneg hs _ x)]
  refine add_le_add ?_ ?_
  · exact (tiny_sum _ _ hp hd hx' y).trans
      ((mul_le_mul_right (h _ (hp.sub hx') _ ne) _).trans err)
  · -- remove the cap
    rw [ofReal_potential_finite v hs ks sx, finiteSum_eq]
    simp
    exact ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (min_le_right ..) _

end Finite

section Arch

open Real

private lemma clearance {L : Set F.Time} (hK : IsCompact K) (hL : IsCompact L)
    (dis : Disjoint K L) :
    ∃ G > 0, ∀ x ∈ K, ∀ y ∈ L, G ≤ |coord x.g (some y) - exp (-x.t)| := by
  let f (z : F.Time × F.Time) := coord z.1.g (some z.2)
  have hf : Continuous f := by
    have c : IsClopen {z : F.Time × F.Time | z.2.g = z.1.g} :=
      (clopen F).preimage continuous_swap
    have e : Continuous (fun z : F.Time × F.Time => exp (-z.2.t)) :=
      (TimeType.continuous_t.comp' continuous_snd).neg.rexp
    unfold f coord
    exact continuous_if (by simp [c.frontier_eq]) e.continuousOn e.neg.continuousOn
  have pos : ∀ z ∈ K ×ˢ L, 0 < |f z - exp (-z.1.t)| := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    refine abs_pos.mpr (sub_ne_zero.mpr ?_)
    simp only [f,coord]
    split
    · rename_i h
      intro e
      exact dis.ne_of_mem hx hy (TimeType.ext (neg_inj.mp (exp_injective e)) h).symm
    exact ((neg_neg_of_pos (exp_pos _)).trans (exp_pos _)).ne
  obtain ⟨G,hG,h⟩ := (hK.prod hL).exists_forall_le'
    ((hf.sub (TimeType.continuous_t.comp' continuous_fst).neg.rexp).abs.continuousOn) pos
  exact ⟨G,hG,fun x hx y hy => h (x,y) ⟨hx,hy⟩⟩

/-- Relative perturbation estimate for archimedean test.
Can also interchange z,z' when both have clearance b. -/
private lemma perturb (v : IPlace F) (g : F.G) {b z z' : ℝ} (hb : 0 < b)
    (clear : ∀ y ∈ tsupport (s.down F), b ≤ |coord g (some y) - z|)
    (hz : |z-z'| ≤ d) :
    archEval v g (ofSeam s) z ≤ ENNReal.ofReal (1+d/b) * archEval v g (ofSeam s) z' := by
  have hd := (abs_nonneg _).trans hz
  have onRay (a a' : ℝ) (g : F.G) (ha : |a-a'| ≤ d)
      (h : ∀ t, (⟨t,g⟩ : F.Time) ∈ tsupport (s.down F) → b ≤ |exp (-t)-a|) :
      (∫⁻ t, ray g (ofSeam s) a t) ≤
        ENNReal.ofReal (1+d/b) * ∫⁻ t, ray g (ofSeam s) a' t := by
    rw [← lintegral_const_mul _ (measurable_ray ..)]
    refine lintegral_mono (fun t => ?_)
    by_cases ht : s.down F ⟨t,g⟩ = 0
    · simp [ray, ht]
    have err : d ≤ d/b * |exp (-t)-a| := by
      calc
        d = d/b * b := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (h t (subset_tsupport _ ht)) (by positivity)
    have rat := (abs_sub_le (exp (-t)) a a').trans (add_le_add_right (ha.trans err) _)
    rw [ray, ray, ← mul_div_assoc, ← ENNReal.mul_div_mul_left _ _
      (by positivity : ENNReal.ofReal (1+d/b) ≠ 0) ENNReal.ofReal_ne_top]
    refine ENNReal.div_le_div_left ?_ _
    rw [← ENNReal.ofReal_mul (by positivity),add_mul,one_mul]
    exact ENNReal.ofReal_le_ofReal rat
  simp [archEval]
  rw [← mul_div_assoc,mul_add]
  refine ENNReal.div_le_div_right (add_le_add
    (onRay z z' g hz (fun _ h => by simpa using clear _ h))
    (onRay (-z) (-z') _ (by rwa [neg_sub_neg,abs_sub_comm]) (fun t h => ?_))) _
  have := clear _ h
  rwa [coord_some_conj, ← neg_sub_neg,neg_neg,abs_sub_comm] at this

private lemma coord_osc (hK : IsCompact K) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ y ∈ K, |x.t-y.t| ≤ d^2 →
      |exp (-x.t) - exp (-y.t)| ≤ d/2 := by
  obtain ⟨B,hB⟩ := hK.bddAbove_image (f := fun x => exp (-x.t)) (by fun_prop)
  have h : ∀ᶠ d in 𝓝[>] (0:ℝ), B*d < 1/2 :=
    (by fun_prop : Continuous (fun d => B*d)).continuousWithinAt
      (gt_mem_nhds (show B*0 < 1/2 by norm_num))
  filter_upwards [self_mem_nhdsWithin,h] with d (hd : 0 < d) hb
  have one (x y : F.Time) (hx : x ∈ K) (h : y.t-x.t ≤ d^2) :
      exp (-x.t) - exp (-y.t) ≤ d/2 := by
    calc
      _ = exp (-x.t) * (1 - exp (x.t-y.t)) := by
        rw [mul_sub,mul_one,← exp_add]
        ring_nf
      _ ≤ exp (-x.t) * d^2 :=
        mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (x.t-y.t)]) (by positivity)
      _ ≤ B * d^2 := mul_le_mul_of_nonneg_right (hB ⟨x,hx,rfl⟩) (by positivity)
      _ ≤ d/2 := by linarith only [mul_le_mul_of_nonneg_right hb.le hd.le]
  intro x hx y hy h
  exact abs_sub_le_iff.mpr ⟨one x y hx (abs_sub_le_iff.mp h).2,
    one y x hy (abs_sub_le_iff.mp h).1⟩

private lemma tiny_arch (hK : IsCompact K) (v : IPlace F) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ p, Tiny K d p → ∀ x ∈ tsupport (p.down F), ∀ z, |z-exp (-x.t)| = d →
      archEval v x.g (ofSeam p) z ≤ ENNReal.ofReal (4*d^3) := by
  filter_upwards [self_mem_nhdsWithin,coord_osc hK] with d (hd : 0 < d) osc p hp x hx z hz
  -- The opposite ray contributes nothing: conjugation changes color.
  have other (t) : ray (x.g * v.conjOver ℚ) (ofSeam p) (-z) t = 0 := by
    have : p.down F ⟨t,x.g * v.conjOver ℚ⟩ = 0 := by
      by_contra h
      exact mul_conj_ne v x.g (hp.small (subset_tsupport _ h) hx).1
    simp [ray,this]
  rw [show archEval v x.g (ofSeam p) z = (∫⁻ t, ray x.g (ofSeam p) z t) / 2 by
    simp [archEval, other]]
  -- Height d² over interval of length 2d²; denominator ≥ d/2 there
  -- when the numerator is nonzero.
  have cost (t) : ray x.g (ofSeam p) z t ≤
      (Icc (x.t-d^2) (x.t+d^2)).indicator (fun _ => ENNReal.ofReal (2*d)) t := by
    by_cases ht : p.down F ⟨t,x.g⟩ = 0
    · simp [ray, ht]
    have hy := subset_tsupport _ ht
    have dist : |t - x.t| ≤ d^2 := (hp.small hy hx).2
    have mem : t ∈ Icc (x.t-d^2) (x.t+d^2) := by
      constructor <;> linarith only [abs_le.mp dist]
    rw [indicator_of_mem mem]
    have h : d/2 ≤ |exp (-t) - z| := by
      have u : |exp (-t) - exp (-x.t)| ≤ d/2 := osc _ (hp.sub hy) _ (hp.sub hx) dist
      rw [abs_sub_comm]
      linarith only [u,hz,abs_sub_le z (exp (-t)) (exp (-x.t))]
    rw [show (2*d) = d^2/(d/2) by field_simp, ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.div_le_div
      (ENNReal.ofReal_le_ofReal (hp.height _)) (ENNReal.ofReal_le_ofReal h)
  refine ENNReal.half_le_self.trans ?_
  refine (lintegral_mono cost).trans ?_
  rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,volume_Icc,
      ← ENNReal.ofReal_mul (by positivity)]
  ring_nf
  exact le_rfl

/-- Choose separator d units from first point towards second. -/
private lemma separator {a b : ℝ} (hd : 0 < d) (h : d < |b-a|) :
    ∃ z ∈ uIoo a b, |z-a| = d := by
  rcases lt_abs.mp h with h|h
  · refine ⟨a+d, ?_, by simp [abs_of_pos hd]⟩
    rw [uIoo_of_lt (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨a-d, ?_, by simp [abs_of_pos hd]⟩
    rw [uIoo_comm, uIoo_of_lt (by linarith)]
    exact ⟨by linarith, by linarith⟩

private lemma arch_potential (v : IPlace F) (hs : 0 ≤ s) (ks : s.Compact)
    {x : F.Time} (hx : x ∉ tsupport (s.down F)) :
    archEval v x.g (ofSeam s) (exp (-x.t)) =
      ENNReal.ofReal (potential F (.infinite v) s x) := by
  rw [ofReal_potential_infinite v hs (integrable_potential_inner _ ks hx)]
  simp [archEval, ray]

private lemma good_arch (hK : IsCompact K) (hs : 0 ≤ s) (ks : s.Compact)
    (dis : Disjoint K (tsupport (s.down F))) (v : IPlace F)
    (cont : ContinuousOn (potential F (.infinite v) s) K)
    (hη : 0 < η) : GoodAt K s (.infinite v) η := by
  obtain ⟨G,hG,clear⟩ := clearance hK (ks.hasCompactSupport_down F) dis
  obtain ⟨B,hB⟩ := hK.bddAbove_image cont
  have b : 0 < G/2 := by positivity
  -- Budget for shard plus perturbation loss; both uniform.
  have err : ∀ᶠ d in 𝓝[>] (0:ℝ), 4*d^3 + d/(G/2)*B ≤ η :=
    (by fun_prop : Continuous (fun d => 4*d^3 + d/(G/2)*B)).continuousWithinAt
      (ge_mem_nhds (by simpa))
  filter_upwards [Ioo_mem_nhdsGT b, tiny_arch hK v, err]
    with d hd' tiny err p hp A hA
  obtain ⟨hd,hd'⟩ := hd'
  apply cost_arch_seams_le
  intro x y _ hx hy
  have xt := subset_tsupport _ hx.ne'
  have cx := clear _ (hp.sub xt)
  obtain ⟨z,hz,e⟩ := separator hd
    (lt_of_lt_of_le (by linarith) (cx y (subset_tsupport _ hy.ne')))
  refine archTest_le _ _ (z := z) (by simpa [coord]) ?_
  have cz (u) (hu : u ∈ tsupport (s.down F)) : G/2 ≤ |coord x.g (some u) - z| := by
    linarith only [hd',e,cx u hu,abs_sub_le (coord x.g (some u)) z (exp (-x.t))]
  rw [archEval_add _ _ ((ofSeam_nonneg _).mpr hp.nonneg) ((ofSeam_nonneg _).mpr hs)]
  refine (add_le_add (tiny _ hp _ xt _ e) (perturb v x.g b cz e.le)).trans ?_
  have pv := potential_nonneg hs (.infinite v) x
  rw [arch_potential v hs ks (dis.notMem_of_mem_left (hp.sub xt)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : potential F (.infinite v) s x ≤ B := hB ⟨x,hp.sub xt,rfl⟩
  linarith only [err,hA _ xt,
    mul_le_mul_of_nonneg_left h (show 0 ≤ d/(G/2) by positivity)]

end Arch

/-- Duration bound for small shards, at one place. -/
lemma duration_bound (hK : IsCompact K) (hs : 0 ≤ s) (ks : s.Compact)
    (cs : Continuous s) (dis : Disjoint K (tsupport (s.down F)))
    (w : Place F) (hη : 0 < η) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ p, Tiny K d p → ∀ y ∈ tsupport (p.down F),
      cost F w (ofSeam p) (ofSeam s) ≤ ENNReal.ofReal (potential F w s y + η) := by
  have c : ContinuousOn (potential F w s) K := fun _ hx =>
    (continuousAt_potential w ks cs (dis.notMem_of_mem_left hx)).continuousWithinAt
  have g : GoodAt K s w (η/2) := by
    cases w with
    | finite v => exact good_fin hK hs ks dis v (by positivity)
    | infinite v => exact good_arch hK hs ks dis v c (by positivity)
  -- If y in support, take A = potential(y) + η/2.
  filter_upwards [g, osc hK c (half_pos hη)] with d g osc p hp y hy
  rw [← add_halves η, ← add_assoc]
  apply g _ hp
  intro x hx
  exact osc _ (hp.sub hx) _ (hp.sub hy) (hp.small hx hy).1 (hp.small hx hy).2

end Seam.Shard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
