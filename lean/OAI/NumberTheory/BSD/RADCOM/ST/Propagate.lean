module
public import OAI.NumberTheory.BSD.RADCOM.ST.ExcessDefs
public import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Statement
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Topology
import OAI.NumberTheory.BSD.RADCOM.ST.Sigma
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

noncomputable section
set_option autoImplicit false
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM


namespace Rotation
variable {B : EvalBase} {G : QGroup} (R : Rotation B G)

open scoped Quaternion in
public theorem generates (density : ST.Density) {a} (tr : R.Trace a)
    (minimal : ∀ F : QGroup, (∀ p ω, (R.h p ω : ℍ) ∈ F) → G ≤ F)
    (coset : ∀ U : Ultrafilter ℝ, U.toFilter ≤ atTop → ∀ H : Subgroup (Z G),
      IsClosed (H : Set (Z G)) → (R.σ U).support ⊆ H → ∀ x, R.α x ∈ H) :
    R.Generates := by
  intro U hU H hH hsub
  have disp := coset U hU H hH hsub
  apply density hH
  · intro t
    obtain ⟨z,hz,rfl⟩ := ST.Coset.support_time (R.σ_time hU) t
    exact ⟨z, hsub hz, rfl⟩
  · exact fun F hF ↦ minimal F fun p ω ↦ hF _ (disp ⟨p, ω⟩)
  · refine mem_of_superset (show B.good ∈ cofinite from B.cofinite) fun p hp ↦ ?_
    let q : B.good := ⟨p, hp⟩
    obtain ⟨ω⟩ : Nonempty (B.Ω q) := (B.μ q).nonempty_of_neZero
    exact ⟨_, disp ⟨q, ω⟩, rfl, a p, tr q ω⟩

namespace Propagate

variable {U : Ultrafilter ℝ}

/-- Iterate `U`, taking `n - m` for inner variable `n` and outer variable `m`. -/
def diff (U : Ultrafilter ℝ) := U.bind fun m ↦ U.map (· - m)

lemma diff_le (hU : U.toFilter ≤ atTop) : (diff U).toFilter ≤ atTop := by
  intro s hs
  change ∀ᶠ m in U.toFilter, ∀ᶠ n in U.toFilter, n - m ∈ s
  simp only [sub_eq_add_neg]
  exact .of_forall fun m ↦ tendsto_atTop_add_const_right _ (-m) (show Tendsto id _ _ from hU) hs

lemma vague_diff (hU : U.toFilter ≤ atTop) :
    VagueTendsto (fun m ↦ Measure.map (Z.tau m * ·) (R.σ U)) U (R.σ (diff U)) := by
  intro f hc hk s hs
  obtain ⟨t,ht,htc,hts⟩ := exists_mem_nhds_isClosed_subset hs
  have hh : ∀ᶠ m in U.toFilter, ∀ᶠ n in U.toFilter, ∫ x, f x ∂(R.window (n-m)) ∈ t :=
    (R.vague_σ (diff_le hU) f hc hk) ht
  refine hh.mono fun m hm ↦ hts (htc.mem_of_tendsto
    ((R.vague_σ hU).map (Homeomorph.mulLeft (Z.tau m)).isProperMap f hc hk) ?_)
  refine hm.mono fun n hn ↦ ?_
  dsimp only
  rwa [show Measure.map (Homeomorph.mulLeft (Z.tau m)) (R.window n) = _
    from (R.preserve_mul_window m n).map_eq]

lemma monoid_inv (M : Submonoid (Z G)) (hc : IsClosed (M : Set (Z G)))
    (ht : ∀ t, ∃ s ∈ M, Z.t s = t) {x} (hx : x ∈ M) : x⁻¹ ∈ M := by
  obtain ⟨s,hs,hst⟩ := ht (-x.t)
  suffices (x * s)⁻¹ ∈ M by simpa using M.mul_mem hs this
  let e : G →* Z G :=
    { toFun := Z.mk 0
      map_one' := rfl
      map_mul' := fun _ _ ↦ Z.ext (zero_add _).symm rfl }
  have ce := hc.preimage (show Continuous e from Z.continuous_mk continuous_const continuous_id)
  let g := (x*s).g
  have he : e g = x*s := Z.ext (by simp [e, hst]) rfl
  rw [← he, ← map_inv]
  refine closure_minimal (s := range (g ^ · : ℕ → G)) ?_ ce ?_
  · rintro _ ⟨n,rfl⟩
    rw [mem_preimage, map_pow, he]
    exact M.pow_mem (M.mul_mem hx hs) n
  · rw [← closure_range_zpow_eq_pow]
    exact subset_closure ⟨-1, zpow_neg_one g⟩

lemma saturated (gen : R.Generates) (hU : U.toFilter ≤ atTop)
    {O : Set (Z G)} (hop : IsOpen O) (hne : O.Nonempty)
    (step : ∀ s ∈ (R.σ U).support, ∀ x ∈ O, x * s ∈ O) (y) : y ∈ O := by
  let M : Submonoid (Z G) :=
    { carrier := {s | ∀ x ∈ O, x * s ∈ O}
      one_mem' := fun _ hx ↦ by rwa [mul_one]
      mul_mem' := fun ha hb x hx ↦ by rw [← mul_assoc]; exact hb _ (ha x hx) }
  have hc : IsClosed (M : Set (Z G)) := by
    refine isClosed_iff_forall_filter.mpr ?_
    intro s f _ hfM hf x hx
    have hM : ∀ᶠ t in f, t ∈ M := le_principal_iff.mp hfM
    have ht : Tendsto (fun t ↦ x * s / t) f (𝓝 x) := by
      simpa using tendsto_const_nhds (x := x * s) |>.div' (show Tendsto id f (𝓝 s) from hf)
    obtain ⟨t,htM,hxt⟩ := (hM.and (ht.eventually (hop.mem_nhds hx))).exists
    simpa using htM _ hxt
  let H : Subgroup (Z G) :=
    { M with
      inv_mem' := monoid_inv M hc fun t ↦ by
        obtain ⟨s,hs,rfl⟩ := ST.Coset.support_time (R.σ_time hU) t
        exact ⟨s, step s hs, rfl⟩ }
  have eq := gen U hU H hc fun _ ↦ step _
  obtain ⟨x,hx⟩ := hne
  have hm : x⁻¹ * y ∈ H := by rw [eq]; trivial
  simpa using (show x⁻¹ * y ∈ M from hm) x hx

lemma gain (hU : U.toFilter ≤ atTop) {x s : Z G}
    (hs : s ∈ (R.σ (diff U)).support) {b : Profile G}
    (hb : ∀ᶠ z in 𝓝 x, b z = 1) :
    ∃ W ∈ 𝓝 (x*s), ∃ c : ℝ, 0 < c ∧
      ∀ᶠ m in U.toFilter, ∀ z ∈ W, c ≤ ∫ y, (b.rt (Z.tau m)) (z/y) ∂(R.σ U) := by
  have ht : Tendsto (fun p : Z G × Z G ↦ p.1 / p.2) (𝓝 (x*s,s)) (𝓝 x) := by
    simpa using! (continuous_fst.div' continuous_snd).tendsto (x*s,s)
  obtain ⟨W,hW,D,hD,he⟩ := mem_nhds_prod_iff.mp (ht.eventually hb)
  obtain ⟨K,hK,hKs,hKD⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hD)
  obtain ⟨c,hc,h⟩ := (vague_diff R hU).near_support hs (mem_interior_iff_mem_nhds.mp hKs)
  refine ⟨W,hW,c,hc,h.mono fun m hm z hz ↦ ?_⟩
  let e := Homeomorph.mulLeft (G := Z G) (Z.tau m)
  have hcpt := e.isCompact_preimage.mpr hK
  change _ ≤ Measure.map e (R.σ U) K at hm
  rw [Measure.map_apply e.continuous.measurable hK.measurableSet] at hm
  have ho : EqOn (fun y ↦ (b.rt (Z.tau m)) (z/y)) (fun _ ↦ 1) (e ⁻¹' K) := by
    intro y hy
    have hz' : b (z / (Z.tau m * y)) = 1 :=
      he (show (z,e y) ∈ W ×ˢ D from ⟨hz, interior_subset (hKD hy)⟩)
    simpa only [Profile.rt_apply, div_eq_mul_inv, mul_inv_rev, mul_assoc] using hz'
  refine le_trans ?_ (setIntegral_le_integral (s := e ⁻¹' K)
    (R.integrable_div ..) (.of_forall fun _ ↦ b.nonneg _))
  rw [setIntegral_congr_fun hcpt.measurableSet ho, setIntegral_const, smul_eq_mul, mul_one]
  exact (ENNReal.ofReal_le_iff_le_toReal hcpt.measure_lt_top.ne).mp hm

lemma sup_add (S b : Profile G) (h : ℝ) :
    ∀ᶠ m in atTop,
      S ⊔ (b.rt (Z.tau m)).scale h = S + (b.rt (Z.tau m)).scale h := by
  obtain ⟨L,hL⟩ := S.hasCompactSupport.bddAbove_image Z.continuous_t.continuousOn
  obtain ⟨l,hl⟩ := b.hasCompactSupport.bddBelow_image Z.continuous_t.continuousOn
  filter_upwards [eventually_gt_atTop (L-l)] with m hm
  ext z
  rw [Profile.sup_apply, Profile.add_apply]
  by_cases hz : S z = 0
  · rw [hz, zero_add, sup_of_le_right (Profile.nonneg ..)]
  have hb : b (z * (Z.tau m)⁻¹) = 0 := by
    by_contra h'
    have hzL : z.t ≤ L := hL ⟨_, subset_closure hz, rfl⟩
    have hz' : l ≤ (z * (Z.tau m)⁻¹).t := hl ⟨_, subset_closure h', rfl⟩
    simp only [Z.t_mul, Z.t_inv, Z.tau_t] at hz'
    exact hm.not_ge (by linarith)
  rw [Profile.scale_apply, Profile.rt_apply, hb, mul_zero, add_zero,
    sup_of_le_left (S.nonneg _)]

def Subadd (r : Profile G → ℝ) : Prop :=
  ∀ P Q S, P ≤ Q → P ≤ S →
    r P - r (Q ⊔ S) ≤ (r P - r Q) + (r P - r S)

def Reach (U : Ultrafilter ℝ) (w : ℝ) (r : Profile G → ℝ) (P : Profile G) (W : Set (Z G)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q, P ≤ Q ∧ Continuous Q.toFun ∧
    r P - r Q ≤ ε ∧ W ⊆ R.Excess U w Q

variable {r : Profile G → ℝ} {w : ℝ} {P : Profile G}

variable {R} in
lemma Reach.union {W W'} (h : Reach R U w r P W) (h' : Reach R U w r P W')
    (subadd : Subadd r) : Reach R U w r P (W ∪ W') := by
  intro ε hε
  obtain ⟨Q,hQ,cQ,lQ,sQ⟩ := h _ (half_pos hε)
  obtain ⟨S,hS,cS,lS,sS⟩ := h' _ (half_pos hε)
  exact ⟨Q ⊔ S, le_sup_of_le_left hQ, cQ.sup cS,
    (subadd P Q S hQ hS).trans ((add_le_add lQ lS).trans_eq (add_halves ε)),
    union_subset (sQ.trans <| R.excess_mono le_sup_left) (sS.trans <| R.excess_mono le_sup_right)⟩

lemma iterate (hU : U.toFilter ≤ atTop) (subadd : Subadd r)
    (Q b : Profile G) (cQ : Continuous Q) (cb : Continuous b)
    {h d c : ℝ} (hh : 0 < h) (W : Set (Z G))
    (loss : ∀ᶠ m in U.toFilter, r Q - r (Q ⊔ (b.rt (Z.tau m)).scale h) ≤ d*h)
    (inc : ∀ᶠ m in U.toFilter, ∀ z ∈ W, c ≤ ∫ y, (b.rt (Z.tau m)) (z/y) ∂(R.σ U))
    (k : ℕ) :
    ∃ S, Q ≤ S ∧ Continuous S.toFun ∧ r Q - r S ≤ d*(k*h) ∧
      ∀ z ∈ W, k*h*c ≤ ∫ y, S (z/y) ∂(R.σ U) := by
  induction k with
  | zero =>
    refine ⟨Q, le_rfl, cQ, by simp, fun z _ ↦ ?_⟩
    rw [Nat.cast_zero, zero_mul, zero_mul]
    exact integral_nonneg fun _ ↦ Q.nonneg _
  | succ k ih =>
    obtain ⟨S,hS,cS,lS,iS⟩ := ih
    obtain ⟨m,⟨lm,im⟩,hm⟩ := ((loss.and inc).and ((sup_add S b h).filter_mono hU)).exists
    let t := (b.rt (Z.tau m)).scale h
    rw [Nat.cast_succ, add_mul, one_mul]
    refine ⟨S ⊔ t, le_sup_of_le_left hS,
      cS.sup (continuous_const.mul (cb.comp (continuous_id.mul continuous_const))), ?_, ?_⟩
    · have h := subadd Q S (Q ⊔ t) hS le_sup_left
      rw [← sup_assoc, sup_of_le_left hS] at h
      rw [mul_add]
      exact h.trans (add_le_add lS lm)
    · intro z hz
      change S ⊔ t = S + t at hm
      simp only [hm, Profile.add_apply]
      rw [add_mul, integral_add (R.integrable_div ..) (R.integrable_div ..)]
      simp only [t, Profile.scale_apply_of_nonneg _ hh.le, integral_const_mul]
      exact add_le_add (iS z hz) (mul_le_mul_of_nonneg_left (im z hz) hh.le)

lemma step (hU : U.toFilter ≤ atTop) (hw : 0 < w) (subadd : Subadd r)
    (cheap : R.Cheap U w r)
    {x s : Z G} (hs : s ∈ (R.σ (diff U)).support)
    {W} (hx : W ∈ 𝓝 x) (hr : Reach R U w r P W) :
    ∃ W' ∈ 𝓝 (x * s), Reach R U w r P W' := by
  obtain ⟨K,hK,hx,hKW⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hx)
  obtain ⟨f,hf,hfc,hfw,hfr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hK isOpen_interior hKW
  let b : Profile G := ⟨f, fun z ↦ (hfr z).1, f.continuous.measurable,
    Profile.bddAbove_of_le 1 (fun z ↦ (hfr z).2), hfc⟩
  have hb : ∀ᶠ z in 𝓝 x, b z = 1 :=
    mem_of_superset (mem_interior_iff_mem_nhds.mp hx) fun _ hz ↦ hf hz
  obtain ⟨W',hx',c,hc,inc⟩ := gain R hU hs hb
  refine ⟨W', hx', fun ε hε ↦ ?_⟩
  obtain ⟨Q,hQ,cQ,lQ,sQ⟩ := hr _ (half_pos hε)
  obtain ⟨M,hM⟩ := exists_gt (w/c)
  have Mpos := lt_trans (div_pos hw hc) hM
  have loss := cheap Q cQ b (fun z ↦ (hfr z).2)
    (hfw.trans (interior_subset.trans sQ)) _ (div_pos (half_pos hε) Mpos)
  have kpos : ∀ᶠ k : ℕ in atTop, (0:ℝ) < k :=
    (eventually_gt_atTop 0).mono fun _ ↦ Nat.cast_pos.mpr
  have ht : Tendsto (fun k : ℕ ↦ M/k) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_div_atTop_nhds_zero_nat M, kpos.mono fun _ ↦ div_pos Mpos⟩
  obtain ⟨k,hk,lossk⟩ := (kpos.and (ht.eventually loss)).exists
  obtain ⟨S,hS,cS,lS,iS⟩ := iterate R hU subadd Q b cQ f.continuous (div_pos Mpos hk) W'
    lossk inc k
  rw [mul_div_cancel₀ _ hk.ne'] at lS iS
  rw [div_mul_cancel₀ _ Mpos.ne'] at lS
  exact ⟨S, hQ.trans hS, cS, by linarith only [lQ, lS],
    fun z hz ↦ lt_of_lt_of_le ((div_lt_iff₀ hc).mp hM) (iS z hz)⟩

end Propagate

open Propagate

/-- Propagate excess from one patch, forcing rank zero.

The double-limit argument needs support-generation for *all* ultralimits;
from a given `U` it uses this at the iterated difference ultrafilter.
Cheapness and full-band killing are only needed for `U` itself. -/
public theorem propagate (gen : R.Generates) {U : Ultrafilter ℝ}
    (hU : U.toFilter ≤ atTop) {w} (hw : 0 < w)
    {r : Profile G → ℝ} (nonneg : ∀ P, 0 ≤ r P)
    (subadd : ∀ P Q S, P ≤ Q → P ≤ S →
      r P - r (Q ⊔ S) ≤ (r P - r Q) + (r P - r S))
    (cheap : R.Cheap U w r) (kill : R.BandKill U w r) :
    R.ExcessKill U w r := by
  intro P hc hne
  let O := {z | ∃ W ∈ 𝓝 z, Reach R U w r P W}
  have base (W) (hW : W ⊆ R.Excess U w P) : Reach R U w r P W :=
    fun _ hε ↦ ⟨P, le_rfl, hc, (sub_self _).trans_le hε.le, hW⟩
  have all (z) : z ∈ O := by
    refine saturated R gen (diff_le hU) ?_ ?_ ?_ z
    · refine isOpen_iff_mem_nhds.mpr ?_
      rintro x ⟨W,hx,hr⟩
      exact mem_of_superset (eventually_eventually_nhds.mpr hx) fun _ hy ↦ ⟨W, hy, hr⟩
    · obtain ⟨x,hx⟩ := hne
      exact ⟨x, _, (R.isOpen_excess _ _ hc).mem_nhds hx, base _ Subset.rfl⟩
    · rintro s hs x ⟨W,hx,hr⟩
      exact step R hU hw subadd cheap hs hx hr
  have band : Reach R U w r P (Z.t ⁻¹' Icc 0 1) := by
    have hband : IsCompact (Z.t ⁻¹' Icc 0 1 : Set (Z G)) := Z.isCompact_t isCompact_Icc
    refine hband.induction_on ?_ ?_ ?_ ?_
    · exact base _ (empty_subset _)
    · intro W W' h hr ε hε
      obtain ⟨Q,hQ,cQ,lQ,sQ⟩ := hr ε hε
      exact ⟨Q, hQ, cQ, lQ, h.trans sQ⟩
    · exact fun _ _ h h' ↦ h.union h' subadd
    · intro x _
      obtain ⟨W,hx,hr⟩ := all x
      exact ⟨W, mem_nhdsWithin_of_mem_nhds hx, hr⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) (nonneg P)
  obtain ⟨Q,_,cQ,lQ,sQ⟩ := band ε hε
  rwa [kill Q cQ sQ, sub_zero] at lQ

end Rotation
end OAI.NumberTheory.BSD.RADCOM
