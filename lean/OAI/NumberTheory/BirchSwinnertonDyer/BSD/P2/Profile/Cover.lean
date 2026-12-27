module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lsc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory Set

namespace BSD.P2.Profile

private lemma lipbv {f : ℝ → ℝ} {K : NNReal} (lip : LipschitzWith K f)
    {B : ℝ} (h : ∀ x, f x ≠ 0 → |x| ≤ B) :
    BoundedVariationOn f univ := by
  have b : BoundedVariationOn f (Icc (-B) B) :=
    lip.comp_boundedVariationOn (g := id) (monotone_id.monotoneOn _ |>.boundedVariationOn
      (fun _ e => abs_le.mpr e))
  rw [← Set.indicator_eq_self.mpr (show Function.support f ⊆ Icc (-B) B from
    fun x e => abs_le.mp (h x e))]
  exact b.indicator ordConnected_Icc

theorem Phase.majorize {p : Profile} {F} (hp : p.Phase F) :
    ∃ q : ℕ → Profile, (∀ n, p.StrictlyInside (q n) ∧ (q n).Phase F ∧ (q n).Lsc) ∧
      Tendsto (fun n => (q n).mu) atTop (𝓝 p.mu) ∧
      Tendsto (fun n => (q n).nu) atTop (𝓝 p.nu) := by
  obtain ⟨L,l⟩ := hp.compact
  obtain ⟨M,hm⟩ := p.bounded
  have m z := (le_abs_self _).trans (hm z)
  have m0 : 0 ≤ M := (hp.nonneg 1).trans (m _)
  let j (n : ℕ) := (n:ℝ)+1
  have jb n : 1 ≤ j n := by simp [j]
  have jp n : 0 < j n := one_pos.trans_le (jb n)
  let K := L + M + 1
  let bump t := max 0 (min 1 (L+1-|t|))
  have b t : bump t ∈ Icc 0 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have blow (z : TimeAxis) (h : 0 < p z) : bump z.t = 1 := by
    unfold bump
    rw [min_eq_left (by linarith only [l z h.ne']),max_eq_right zero_le_one]
  have bs t u : bump t - bump u ≤ |t-u| := by
    unfold bump
    rw [sub_le_iff_le_add',← max_add_add_right,← min_add_add_right]
    have a := abs_sub_le u t 0
    rw [sub_zero,sub_zero,abs_sub_comm] at a
    exact max_le_max (le_add_of_nonneg_right (abs_nonneg _))
      (min_le_min (le_add_of_nonneg_right (abs_nonneg _)) (by linarith only [a]))
  let cone n (z : TimeAxis) t := p ⟨t,z.g⟩ - j n * |z.t-t|
  let c n z := ⨆ t, cone n z t
  have cone_le n z t : cone n z t ≤ M :=
    le_trans (sub_le_self _ (mul_nonneg (jp n).le (abs_nonneg _))) (m _)
  have cone_push n z t : cone n z t ≤ c n z :=
    le_ciSup ⟨M,forall_mem_range.mpr (cone_le n z)⟩ t
  have pc n z : p z ≤ c n z := by simpa [cone] using cone_push n z z.t
  let Q n (z : TimeAxis) := c n z + bump z.t / j n
  have qp n z : p z ≤ Q n z :=
    (pc n z).trans (le_add_of_nonneg_right (div_nonneg (b _).1 (jp n).le))
  have q0 n z : 0 ≤ Q n z := (hp.nonneg z).trans (qp n z)
  have bd n z : |Q n z| ≤ M+1 :=
    (abs_of_nonneg (q0 n z)).trans_le (add_le_add (ciSup_le (cone_le n z))
      ((div_le_one (jp n)).mpr ((b _).2.trans (jb n))))
  have supp n z (h : Q n z ≠ 0) : |z.t| ≤ K := by
    by_contra! k
    have r : bump z.t = 0 :=
      max_eq_left ((min_le_right ..).trans (by unfold K at k; linarith only [k,m0]))
    apply lt_irrefl (0:ℝ)
    apply lt_of_lt_of_le (lt_of_le_of_ne (q0 n z) (Ne.symm h))
    unfold Q
    rw [r,zero_div,add_zero]
    apply ciSup_le; intro t
    unfold cone
    rw [sub_nonpos]
    by_cases e : p ⟨t,z.g⟩ = 0
    · exact e.trans_le (mul_nonneg (jp n).le (abs_nonneg _))
    have u : |t| ≤ L := l _ e
    have d : |z.t| ≤ |z.t-t| + |t| := by simpa using abs_add_le (z.t-t) t
    exact (m _).trans ((show M ≤ |z.t-t| by
      unfold K at k; linarith only [k,u,d]).trans
        (le_mul_of_one_le_left (abs_nonneg _) (jb n)))
  have lip n (z y : TimeAxis) (h : F.res z.g = F.res y.g) :
      Q n z ≤ Q n y + (j n + 1)*|z.t-y.t| := by
    have s : c n z ≤ c n y + j n * |z.t-y.t| := by
      refine ciSup_le fun t => ?_
      have pzy : p ⟨t,z.g⟩ = p ⟨t,y.g⟩ := hp.level (TimeType.ext rfl h)
      have d := abs_sub_le y.t z.t t
      rw [abs_sub_comm y.t z.t] at d
      have u := cone_push n y t
      unfold cone at u ⊢
      have := jp n
      linear_combination pzy + u + j n*d
    have d : (bump z.t - bump y.t)/j n ≤ |z.t-y.t| :=
      (div_le_iff₀ (jp n)).mpr ((bs ..).trans (le_mul_of_one_le_right (abs_nonneg _) (jb n)))
    unfold Q; linear_combination s + d
  have same (z : TimeAxis) : ∀ᶠ y : TimeAxis in 𝓝 z, F.res y.g = F.res z.g :=
    (F.continuous_res.comp TimeType.continuous_g).continuousAt.eventually
      ((isOpen_discrete {F.res z.g}).mem_nhds rfl)
  have level n : Function.FactorsThrough (Q n) F.resTime := by
    intro z y e
    have a : z.t = y.t := by simpa using congrArg TimeType.t e
    have h : F.res z.g = F.res y.g := by simpa using congrArg TimeType.g e
    apply le_antisymm
    · simpa [a] using lip n z y h
    · simpa [a] using lip n y z h.symm
  have lips n g : LipschitzWith ⟨j n + 1, by linarith only [jp n]⟩ (fun t => Q n ⟨t,g⟩) :=
    LipschitzWith.of_le_add_mul _ (fun t u => lip n _ _ rfl)
  have lsc n : LowerSemicontinuous (Q n) := by
    intro z a h
    have t := ((lips n z.g).continuous.tendsto z.t).comp (TimeType.continuous_t.tendsto z)
    filter_upwards [same z,t.eventually (lt_mem_nhds h)] with y e hy
    rw [level n (show F.resTime y = F.resTime ⟨y.t,z.g⟩ from TimeType.ext rfl e)]
    exact hy
  let q n : Profile :=
    { toFun := Q n
      level' := ⟨_,level n⟩
      meas := fun g => (lips n g).continuous.measurable
      tail := Tail.of_compact ⟨K,supp n⟩ ⟨_,bd n⟩ }
  refine ⟨q,fun n => ?_, ?_⟩
  · have comp : (q n).Compact := ⟨K,supp n⟩
    refine ⟨?_, ⟨q0 n,comp,level n,comp.bv_iff.mpr fun g =>
      lipbv (lips n g) (fun _ e => supp n _ e)⟩,⟨⟨q0 n,comp⟩,lsc n⟩⟩
    have e := half_pos (one_div_pos.mpr (jp n))
    refine ⟨_,e,?_⟩
    have t : Tendsto (fun u : TimeAxis => (j n+1)*|u.t|) (𝓝 1) (𝓝 0) := by
      simpa using (TimeType.continuous_t.abs.tendsto (1 : TimeAxis)).const_mul (j n+1)
    filter_upwards [same 1,t.eventually (ge_mem_nhds e)] with u h t z hz
    have g := lip n z (z*u) (by simp [h])
    rw [TimeType.mul_t,sub_add_cancel_left,abs_neg] at g
    have v : p z + 1 / j n ≤ Q n z :=
      add_le_add (pc n z) (by rw [blow z hz])
    change _ ≤ Q n (z*u)
    linarith only [v,t,g]
  have ja : Tendsto j atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hae : ∀ᵐ z, Tendsto (fun n => q n z) atTop (𝓝 (p z)) := by
    filter_upwards [hp.bv.ae_continuousAt] with z hz
    suffices hc : Tendsto (fun n => c n z) atTop (𝓝 (p z)) by
      have h := hc.add ((tendsto_const_nhds (x := bump z.t)).div_atTop ja)
      rw [add_zero] at h
      exact h
    refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun n => h.trans_le (pc n z),
      fun a ha => ?_⟩
    obtain ⟨b,hb,d⟩ := exists_between ha
    have t : Tendsto (fun t => p ⟨t,z.g⟩) (𝓝 z.t) (𝓝 (p z)) :=
      hz.tendsto.comp ((TimeType.continuous_mk continuous_id' continuous_const).tendsto _)
    obtain ⟨r,hr,g⟩ := Metric.mem_nhds_iff.mp (t.eventually (ge_mem_nhds hb))
    filter_upwards [ja.eventually (eventually_ge_atTop ((M-b)/r))] with n hn
    refine lt_of_le_of_lt (ciSup_le fun t => ?_) d
    rcases lt_or_ge |z.t-t| r with h|h
    · exact (sub_le_self _ (mul_nonneg (jp n).le (abs_nonneg _))).trans
        (@g t (by rwa [Metric.mem_ball,dist_comm,Real.dist_eq]))
    · dsimp [cone]
      exact sub_le_iff_le_add.mpr ((m _).trans (sub_le_iff_le_add'.mp
        (((div_le_iff₀ hr).mp hn).trans (mul_le_mul_of_nonneg_left h (jp n).le))))
  classical
  let K : Set TimeAxis := TimeType.t ⁻¹' Icc (-K) K
  have hK : IsCompact K := TimeType.isCompact_preimage_t isCompact_Icc
  let g := K.indicator (fun _ => M + 1)
  have bd (n z) : ‖q n z‖ ≤ g z := by
    by_cases he : q n z = 0
    · rw [he,norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
    have hz : z ∈ K := abs_le.mp (supp n z he)
    rw [show g z = M+1 by exact indicator_of_mem hz _]
    exact bd n z
  refine ⟨tendsto_integral_of_dominated_convergence g
    (fun n => (q n).integrable.aestronglyMeasurable) ?_
    (fun n => Eventually.of_forall (bd n)) hae,?_⟩
  · exact (continuousOn_const.integrableOn_compact hK).integrable_indicator hK.measurableSet
  refine tendsto_integral_of_dominated_convergence (fun z => z.R * g z)
    (fun n => (q n).integrable_R.aestronglyMeasurable) ?_ ?_ (hae.mono fun _ h => h.const_mul _)
  · rw [show (fun z : TimeAxis => z.R * g z) = K.indicator (fun z => z.R*(M+1)) by
      ext z; by_cases hz : z ∈ K <;> simp [g,hz]]
    exact (integrable_indicator_iff hK.measurableSet).mpr
      (ContinuousOn.integrableOn_compact hK (by fun_prop))
  · intro n
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_of_nonneg z.R_pos.le]
    exact mul_le_mul_of_nonneg_left (bd n z) z.R_pos.le

end BSD.P2.Profile

end OAI.NumberTheory.BirchSwinnertonDyer
