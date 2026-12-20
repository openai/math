module

public import OAI.NumberTheory.BSD.C10.Variation.Flux
public import OAI.NumberTheory.BSD.C10.Variation.Dual
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

public section
noncomputable section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10.Var

open QHerm SmoothCov DualVariation

variable {ι : Type} [Fintype ι]

local notation "ζ" => Sampler.dilate (base ι)

@[expose]
def ray (a : ℝ) (Y : QHerm ι) (v : QCol ι) : Point ι :=
  (Y, drift a Y v)

@[expose]
def tube (s : Set (QHerm ι)) : Set (Point ι) :=
  Prod.fst ⁻¹' s

/-- `Δ`: pressure increment. `r`: weighted rank of the lower label.
`R`: reward term plus free rank term (the non-secant terms are
`R - ⟪G,Y⟫ Δ`). `k`: overall cost. -/
@[expose]
def StepSecant (a : ℝ) (G Y : QHerm ι) (Δ R : Point ι → ℝ)
    (r : QHerm ι → ℝ) (k : ℝ) (s : Set (QHerm ι)) : Prop :=
  ∀ (v : QCol ι) (p : Point ι) (h : ℝ), 0 < h →
    let q := fun t : ℝ => p + t • ray a Y v
    (∀ t ∈ Icc 0 h, (q t).1 ∈ s) →
    ∀ c, (∀ t ∈ Icc 0 h, c ≤ R (q t) - ⟪G,Y⟫ * Δ (q t)) →
      (Δ (q h) + r (q h).1 - (Δ p + r p.1)) / h ≤ k - c

/-- Width Lipschitz control. -/
@[expose]
def LipWidth (Δ : Point ι → ℝ) (s : Set (QHerm ι)) : Prop :=
  ∃ C : ℝ, ∀ Z ∈ s, ∀ x t u, Δ (Z,x,t) - Δ (Z,x,u) ≤ C * |t - u|

variable {s : Set (QHerm ι)}

omit [Fintype ι] in
theorem LipWidth.sub {Δ₁ Δ₂ : Point ι → ℝ}
    (h₁ : LipWidth Δ₁ s) (h₂ : LipWidth Δ₂ s) :
    LipWidth (fun p => Δ₁ p - Δ₂ p) s := by
  obtain ⟨C,hC⟩ := h₁
  obtain ⟨D,hD⟩ := h₂
  refine ⟨C+D, fun Z hZ x t u => ?_⟩
  rw [add_mul, sub_sub_sub_comm, sub_sub_eq_add_sub, add_sub_assoc]
  have h := hD Z hZ x u t
  rw [abs_sub_comm] at h
  exact add_le_add (hC Z hZ x t u) h

theorem interior_near_pd (hs : s ∈ 𝓝[pdCone] 0) : interior s ∈ 𝓝[pdCone] 0 := by
  obtain ⟨u,hu,h0,h⟩ := mem_nhdsWithin.mp hs
  exact mem_nhdsWithin.mpr ⟨u,hu,h0, interior_maximal h (hu.inter isOpen_pd)⟩

variable (G : QHerm ι) (b : ℝ) (μ : Sampler (Probe ι))

private theorem collapse (T : SFunc (Probe ι)) (ht : T.Bound μ.supp)
    (hs : s ∈ 𝓝[≥] 0) {Δ : Point ι → ℝ} (hc : ContinuousOn Δ (tube s)) :
    Tendsto (fun t => (ζ t).mean fun Z => T fun w => Δ (origin G b (Z,w))) limit
      (𝓝 (T fun w => Δ (origin G b (0,w)))) := by
  have h : ContinuousOn (fun Z => T fun w => Δ (origin G b (Z,w))) s := by
    refine ht.continuousOn μ.compact ?_
    exact hc.comp (continuous_origin G b).continuousOn (fun _ hp => hp.1)
  have h0 : (0 : QHerm ι) ∈ s := mem_of_mem_nhdsWithin le_rfl hs
  exact tendsto_mean_pd ((h 0 h0).tendsto.mono_left
    (le_inf_iff.mpr ⟨nhdsWithin_le_nhds, le_principal_iff.mpr (pd_nhds_le hs)⟩))

private def front (d : Probe ι) (h : ℝ) (p : Point ι) : Point ι :=
  origin G b (p + h • (0,d))

private theorem front_fst (d : Probe ι) (h : ℝ) (p : Point ι) :
    (front G b d h p).1 = p.1 := by simp [front, origin]

private theorem tendsto_front (hs : s ∈ 𝓝[≥] 0)
    {Δ : Point ι → ℝ} (hc : ContinuousOn Δ (tube s))
    {d : Probe ι} (hd : μ.Derivable d) :
    Tendsto (fun j => ((ζ j.1).prod μ).mean fun p =>
        (Δ (front G b d j.2 p) - Δ (origin G b p)) / j.2)
      limTH (𝓝 (μ.D d fun w => Δ (origin G b (0,w)))) := by
  apply tendsto_curry (collapse G b μ _ (μ.bound_D d) hs hc)
  filter_upwards [eventually_near_pd (interior_near_pd (pd_nhds_le hs))] with t ht
  refine (hd.hasD.prod_right (ζ t)).tendsto_near (f := Δ ∘ origin G b) ?_
  refine mem_nhdsSet_iff_exists.2 ⟨tube (interior s),
    isOpen_interior.preimage continuous_fst, fun p hp => ht.self_of_nhdsSet _ hp.1, ?_⟩
  intro p hp
  exact (hc.continuousAt ((continuous_fst.tendsto (origin G b p))
    (mem_interior_iff_mem_nhds.mp hp))).comp (continuous_origin G b).continuousAt

section Meet

variable (a : ℝ) (G Y : QHerm ι) (b : ℝ) (v : QCol ι)

private def shotV (p : Point ι) : QCol ι :=
  v + a⁻¹ • (G.m * p.2.1)

private def path (h t : ℝ) (p : Point ι) : Point ι :=
  back a G Y b h p + t • ray a Y (shotV a G v p)

private theorem path_end (ha : a ≠ 0) (h : ℝ) (p : Point ι) :
    path a G Y b v h h p =
      (p.1, (front G b (drift a Y v) h p).2.1,
        (front G b (drift a Y v) h p).2.2 + h^2 * G.eval (Y.m * v)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [path, back, ray]
  · simp [path, back, ray, shotV, behind, tilt, drift, front, origin, raw,
      Matrix.mul_add, Matrix.mul_smul, smul_add]
  · simp only [path, back, ray, shotV, behind, sigma, drift, front, origin, raw,
      Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    simp only [eval_add_vec, eval_smul_vec, Matrix.mul_smul, real_inner_smul_right]
    rw [inner_mul Y, inner_mul G, real_inner_comm]
    field_simp
    ring

private theorem path_near {K : Set (Point ι)} (hK : IsCompact K)
    (hs : K ⊆ tube (interior s))
    {f : Point ι → ℝ} (hf : ContinuousOn f (tube s)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] 0, ∀ p ∈ K, ∀ t ∈ Icc 0 h,
      path a G Y b v h t p ∈ tube s ∧
      f (origin G b p) - ε ≤ f (path a G Y b v h t p) := by
  let P (q : (ℝ × ℝ) × Point ι) := path a G Y b v q.1.1 q.1.2 q.2
  have hc : Continuous P :=
    ((continuous_back a G Y b).comp (continuous_fst.fst.prodMk continuous_snd)).add
      (by unfold ray drift shotV; fun_prop)
  have h : ∀ᶠ ht : ℝ × ℝ in 𝓝 (0,0), ∀ p ∈ K, P (ht,p) ∈ tube s ∧
      f (origin G b p) - ε ≤ f (P (ht,p)) := by
    apply hK.eventually_forall_of_forall_eventually
    intro p hp
    have h1 : Tendsto P (𝓝 ((0,0),p)) (𝓝 (origin G b p)) := by
      simpa [P, path] using hc.tendsto ((0,0),p)
    have hu : tube s ∈ 𝓝 (origin G b p) :=
      (continuous_fst.tendsto _) (mem_interior_iff_mem_nhds.mp (@hs p hp))
    have hf' := (hf.continuousAt hu).tendsto
    exact Eventually.and (h1 hu) ((Tendsto.eventually_lt
      ((hf'.comp (((continuous_origin G b).comp continuous_snd).tendsto _)).sub_const ε)
      (hf'.comp h1) (sub_lt_self _ he)).mono fun _ hlt => hlt.le)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hr] with h' hh p hp t ht
  exact h (y := (h',t)) (by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hh.1,
      abs_of_nonneg ht.1, max_eq_left ht.2]; exact hh.2) p hp

end Meet

variable {a : ℝ} {G Y : QHerm ι} {b : ℝ} {μ : Sampler (Probe ι)}
    {Δ R : Point ι → ℝ} {r : QHerm ι → ℝ} {k : ℝ}

private theorem combined (ha : a ≠ 0) (hs : s ∈ 𝓝[pdCone] 0)
    (hΔ : ContinuousOn Δ (tube s)) (hR : ContinuousOn R (tube s))
    (hr : ContinuousOn r s) (hl : LipWidth Δ s)
    (hc : StepSecant a G Y Δ R r k s)
    (b : ℝ) (μ : Sampler (Probe ι)) (v : QCol ι) :
    AtMost (fun j => ((ζ j.1).prod μ).mean fun p =>
      let F := front G b (drift a Y v) j.2 p
      let B := back a G Y b j.2 p
      (Δ F + r F.1 - (Δ B + r B.1)) / j.2 +
        (R (origin G b p) - ⟪G,Y⟫ * Δ (origin G b p))) limTH k := by
  let f (p : Point ι) := R p - ⟪G,Y⟫ * Δ p
  let q (p : Point ι) := Δ p + r p.1
  have hf : ContinuousOn f (tube s) := hR.sub (continuousOn_const.mul hΔ)
  have hq : ContinuousOn q (tube s) := hΔ.add (hr.comp continuousOn_fst (fun _ h => h))
  obtain ⟨C,hC⟩ := hl
  let L := C * |G.eval (Y.m * v)|
  apply AtMost.of_eps
  intro ε he
  have hL := tendsto_const_nhds (x := k + ε) |>.add
    ((tendsto_snd_TH.mono_right nhdsWithin_le_nhds).const_mul L)
  rw [mul_zero, add_zero] at hL
  refine (AtMost.of_tendsto hL).mono_left (eventually_curry_iff.mpr ?_)
  filter_upwards [eventually_near_pd (interior_near_pd hs)] with t ht
  let ν := (ζ t).prod μ
  have hK : ν.supp ⊆ tube (interior s) := fun _ hp => ht.self_of_nhdsSet _ hp.1
  have hZ (p : Point ι) (hp : p ∈ ν.supp) : p.1 ∈ s := interior_subset (hK hp)
  filter_upwards [self_mem_nhdsWithin, path_near a G Y b v ν.compact hK hf ε he]
    with h hh hpath
  change 0 < h at hh
  let F := front G b (drift a Y v) h
  let B := back a G Y b h
  let cost (p : Point ι) := (q (F p) - q (B p))/h + f (origin G b p)
  change ν.mean cost ≤ k + ε + L * h
  rw [← ν.mean_const (k + ε + L * h)]
  refine ν.mean_mono ?_ continuousOn_const ?_
  · have cf : Continuous F :=
      (continuous_origin G b).comp (continuous_id'.add continuous_const)
    have cb : Continuous B :=
      (continuous_back a G Y b).comp (continuous_const.prodMk continuous_id')
    refine (((hq.comp cf.continuousOn ?_).sub (hq.comp cb.continuousOn ?_)).div_const h).add
      (hf.comp (continuous_origin G b).continuousOn (fun p hp => hZ p hp))
    · exact fun p hp => show (F p).1 ∈ s by simpa only [F, front_fst] using hZ p hp
    · intro p hp
      simpa [path] using (hpath p hp 0 (left_mem_Icc.mpr hh.le)).1
  · intro p hp
    let Q := path a G Y b v h h p
    have h1 : (q Q - q (B p)) / h ≤ k - (f (origin G b p) - ε) :=
      hc (shotV a G v p) (B p) h hh (fun t ht => (hpath p hp t ht).1) _
        (fun t ht => (hpath p hp t ht).2)
    have eF : (F p).1 = p.1 := front_fst ..
    have h2 : (q (F p) - q Q)/h ≤ L * h := by
      rw [div_le_iff₀ hh]
      have eQ : Q = ((F p).1, (F p).2.1, (F p).2.2 + h ^ 2 * G.eval (Y.m * v)) := by
        rw [eF]
        exact path_end a G Y b v ha h p
      rw [eQ]
      unfold q
      rw [add_sub_add_right_eq_sub]
      apply (hC (F p).1 (eF.symm ▸ hZ p hp) (F p).2.1 (F p).2.2 _).trans
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
      unfold L
      exact le_of_eq (by ring)
    unfold cost
    rw [← sub_add_sub_cancel (q (F p)) (q Q) (q (B p)), add_div]
    exact (add_le_add_left (add_le_add h2 h1) _).trans_eq (by ring)

/-- Secant-cost inequality ⇒ backward flux bound.
`s` is the covariance domain (within PSD is enough); `u` is the domain
where the secant inequality holds (within PD suffices). -/
theorem StepSecant.flux_bound (ha : a ≠ 0)
    (hs : s ∈ 𝓝[≥] 0) (hΔ : ContinuousOn Δ (tube s)) (hR : ContinuousOn R (tube s))
    (hr : ContinuousOn r s) (hl : LipWidth Δ s)
    {u : Set (QHerm ι)} (hu : u ∈ 𝓝[pdCone] 0) (hc : StepSecant a G Y Δ R r k u)
    {d : ℝ} (hd : Tendsto (fun t => (ζ t).D Y r) limit (𝓝 d))
    (b : ℝ) {v : QCol ι} (hv : μ.Derivable (drift a Y v)) :
    AtMost (flux a G Y b μ Δ) limTH
      (k - d - μ.mean (fun w => R (origin G b (0,w))) -
        μ.D (drift a Y v) (fun w => Δ (origin G b (0,w)))) := by
  have hs' : s ∈ 𝓝[pdCone] 0 := pd_nhds_le hs
  have hs'' : tube (s ∩ u) ⊆ tube s := fun _ hp => hp.1
  have hc' : StepSecant a G Y Δ R r k (s ∩ u) :=
    fun v p h hh seg => hc v p h hh (fun t ht => (seg t ht).2)
  obtain ⟨C,hC⟩ := hl
  have h0 := combined ha (inter_mem hs' hu) (hΔ.mono hs'') (hR.mono hs'')
    (hr.mono inter_subset_left) ⟨C, fun Z hZ => hC Z hZ.1⟩ hc' b μ v
  have h1 : Tendsto (fun j => ((ζ j.1).prod μ).mean fun p =>
      (r p.1 - r (back a G Y b j.2 p).1) / j.2) limTH (𝓝 d) := by
    simp only [Sampler.prod_mean, back, Sampler.mean_const]
    refine tendsto_bsec Y ?_ hd
    filter_upwards [interior_near_pd hs'] with Z hZ
    exact hr.continuousAt (mem_interior_iff_mem_nhds.mp hZ)
  have h2 : Tendsto (fun j => ((ζ j.1).prod μ).mean fun p => R (origin G b p))
      limTH (𝓝 (μ.mean (fun w => R (origin G b (0,w))))) :=
    (collapse G b μ _ μ.bound hs hR).comp tendsto_fst_TH
  have h3 := tendsto_front G b μ hs hΔ hv
  refine (((h0.sub h1).sub h2).sub h3).congr (Eventually.of_forall fun j => ?_)
  dsimp only [flux]
  rw [← SFunc.sub, ← SFunc.sub, ← SFunc.sub]
  apply SFunc.congr
  intro p
  rw [front_fst]
  ring

/-! ## Obtaining step secant hypotheses -/

theorem StepSecant.ofDini (hΔ : ContinuousOn Δ (tube s)) (hr : ContinuousOn r s)
    (hd : ∀ (p : Point ι), p.1 ∈ s → ∀ v, AtMost (fun t =>
        (Δ (p + t • ray a Y v) + r (p + t • ray a Y v).1 - (Δ p + r p.1)) / t)
      (𝓝[>] 0) (k - (R p - ⟪G,Y⟫ * Δ p))) :
    StepSecant a G Y Δ R r k s := by
  intro v p h hh q seg c hc
  refine secant_le (F := fun p => Δ p + r p.1) hh ?_ ?_
  · exact (hΔ.add (hr.comp continuousOn_fst (fun _ hp => hp))).comp
      (continuousOn_const.add (continuousOn_id.smul continuousOn_const)) seg
  · exact fun t ht => (hd (q t) (seg t ht) v).mono (sub_le_sub_left (hc t ht) k)

theorem StepSecant.limit {I : Type*} {l : Filter I} [NeBot l]
    {Δ' R' : I → Point ι → ℝ}
    (hΔ : ∀ p ∈ tube s, Tendsto (fun q => Δ' q.1 q.2) (l ×ˢ 𝓝[tube s] p) (𝓝 (Δ p)))
    (hR : ∀ p ∈ tube s, Tendsto (fun q => R' q.1 q.2) (l ×ˢ 𝓝[tube s] p) (𝓝 (R p)))
    (hc : ∀ᶠ i in l, StepSecant a G Y (Δ' i) (R' i) r k s) :
    StepSecant a G Y Δ R r k s := by
  intro v p h hh q seg c w
  have hpt (p : Point ι) (hp : p.1 ∈ s) : Tendsto (fun i => Δ' i p) l (𝓝 (Δ p)) :=
    (hΔ p hp).comp (tendsto_id.prodMk (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hp⟩))
  have hp : p.1 ∈ s := by simpa [q] using seg 0 (left_mem_Icc.mpr hh.le)
  apply le_of_forall_gt
  intro b hb
  obtain ⟨c',hc',hc''⟩ := exists_between (sub_lt_comm.mp hb)
  refine lt_of_le_of_lt ?_ (sub_lt_comm.mp hc')
  apply le_of_tendsto ((((hpt _ (seg h (right_mem_Icc.mpr hh.le))).add_const _).sub
    ((hpt p hp).add_const _)).div_const h)
  suffices u : ∀ᶠ i in l, ∀ t ∈ Icc 0 h, c' ≤ R' i (q t) - ⟪G,Y⟫ * Δ' i (q t) from
    (hc.and u).mono fun i hi => hi.1 v p h hh seg c' hi.2
  refine SFunc.patch isCompact_Icc fun t ht => ?_
  have htq : Tendsto q (𝓝[Icc 0 h] t) (𝓝[tube s] (q t)) :=
    (show Continuous q by unfold q; fun_prop).continuousWithinAt.tendsto_nhdsWithin
      (fun x hx => seg x hx)
  exact (((hR _ (seg t ht)).sub ((hΔ _ (seg t ht)).const_mul _)).comp
    (tendsto_fst.prodMk (htq.comp tendsto_snd))).eventually
      (le_mem_nhds (hc''.trans_le (w t ht)))

/-! ## Pure covariance derivatives in the step inequality -/

@[expose]
def RadLip (r : QHerm ι → ℝ) : Prop :=
  ∃ C, ∃ s ∈ 𝓝[≥] 0, LipschitzOnWith C r s

def effective (r : QHerm ι → ℝ) (Y : QHerm ι) : ℝ :=
  limUnder limit fun t => (ζ t).D Y r

theorem effective_congr {r' : QHerm ι → ℝ}
    (h : r =ᶠ[𝓝[pdCone] 0] r') (Y : QHerm ι) :
    effective r Y = effective r' Y := by
  unfold effective limUnder
  congr 1
  apply Filter.map_congr
  filter_upwards [eventually_near_pd h] with t ht
  exact ((ζ t).bound_D Y).congr ht.self_of_nhdsSet

theorem RadLip.tendsto (h : RadLip r) (Y : QHerm ι) :
    Tendsto (fun t => (ζ t).D Y r) limit (𝓝 (effective r Y)) := by
  obtain ⟨C,s,hs,hC⟩ := h
  apply tendsto_of_bounded (C * ‖Y‖)
  filter_upwards [eventually_near_pd (pd_nhds_le hs), pos] with t hs' ht
  exact ((der Y).dilate ht.ne').abs_D_le hs' hC

theorem RadLip.cont (h : RadLip r) :
    ∀ᶠ Z in 𝓝[pdCone] 0, ContinuousAt r Z := by
  obtain ⟨C,s,hs,hC⟩ := h
  filter_upwards [interior_near_pd (pd_nhds_le hs)] with Z hZ
  exact hC.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp hZ)

set_option backward.isDefEq.respectTransparency false in
theorem RadLip.effective_le (h : RadLip r)
    (hd : ∀ᶠ Z in 𝓝[pdCone] 0,
      AtMost (fun t => (r (Z + t • Y) - r Z)/t) (𝓝[>] 0) k) :
    effective r Y ≤ k := by
  obtain ⟨C,s,hs,hC⟩ := id h
  let f : Point ι → ℝ := fun _ => 0
  let u := s ∩ {Z | AtMost (fun t => (r (Z + t • Y) - r Z)/t) (𝓝[>] 0) k}
  have hu : u ∈ 𝓝[pdCone] 0 := inter_mem (pd_nhds_le hs) hd
  have hc : StepSecant 1 0 Y f f r k u := by
    refine .ofDini continuousOn_const (hC.continuousOn.mono inter_subset_left)
      (fun p hp v => ?_)
    simpa [f, ray] using hp.2
  let ν : Sampler (Probe ι) := Sampler.dirac 0
  have hd : ν.Derivable (drift 1 Y 0) := by simpa [drift] using! ν.derivable_zero
  have hf := hc.flux_bound one_ne_zero hs continuousOn_const continuousOn_const
    hC.continuousOn ⟨0, by simp⟩ hu (h.tendsto Y) 0 hd
  unfold flux at hf
  simp at hf
  exact sub_nonneg.mp (hf.le tendsto_const_nhds)

theorem RadLip.effective_eq (h : RadLip r) (L : QHerm ι →L[ℝ] ℝ)
    (hd : ∀ X : QHerm ι, 0 ≤ X →
      Tendsto (fun t : ℝ => (r (t • X) - r 0)/t) (𝓝[>] 0) (𝓝 (L X)))
    (Y : QHerm ι) :
    effective r Y = L Y := by
  let g (t : ℝ) (X : QHerm ι) := (r (t • X) - r 0)/t
  let K := (base ι).supp
  obtain ⟨C,s,hs,hC⟩ := id h
  have hu : TendstoUniformlyOn g L limit K := by
    refine SFunc.uniform (base ι).compact L.continuous.continuousOn fun X hX => ?_
    apply (((hd X (PD.nonneg (pd hX))).mono_left limit_le).comp tendsto_fst).congr_dist
    have hl : Tendsto (fun q => (C:ℝ) * dist X q.2) (limit ×ˢ 𝓝[K] X) (𝓝 0) := by
      have h2 : Tendsto Prod.snd (limit ×ˢ 𝓝[K] X) (𝓝 X) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.dist h2 (a := X)).const_mul (C:ℝ)
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hl
    filter_upwards [tendsto_fst.eventually pos,
      tendsto_fst.eventually (eventually_near_pd (pd_nhds_le hs)),
      tendsto_snd.eventually eventually_mem_nhdsWithin] with ⟨t,Z⟩ ht hs hZ
    change dist ((r (t • X)-r 0)/t) ((r (t • Z)-r 0)/t) ≤ C * dist X Z
    rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos ht,
      ← Real.dist_eq, div_le_iff₀ ht]
    have := hC.dist_le_mul (t • X) (hs.self_of_nhdsSet _ ⟨X,hX,rfl⟩)
      (t • Z) (hs.self_of_nhdsSet _ ⟨Z,hZ,rfl⟩)
    rwa [dist_smul₀, Real.norm_of_nonneg ht.le, mul_comm t, ← mul_assoc] at this
  have he : (base ι).D Y L = L Y := by
    refine ((der Y).D_eq_mean_of_continuous L.continuous continuous_const (fun Z => ?_)).trans
      ((base ι).mean_const (L Y))
    exact L.hasFDerivAt.hasLineDerivAt Y
  rw [← he]
  apply tendsto_nhds_unique_of_eventuallyEq (h.tendsto Y) (((base ι).bound_D Y).tendsto hu)
  filter_upwards [pos, eventually_near_pd h.cont] with t ht hc
  rw [(der Y).dilate_D ht.ne' (fun _ hz => (hc.self_of_nhdsSet _ hz).continuousWithinAt)]
  simp only [g, SFunc.const_mul, SFunc.sub, Sampler.D_const, sub_zero, div_eq_inv_mul]

theorem effective_pair {r₁ r₂ s₁ s₂ : QHerm ι → ℝ}
    (h₁ : RadLip r₁) (h₂ : RadLip r₂)
    (k₁ : RadLip s₁) (k₂ : RadLip s₂)
    (he : ∀ᶠ Z in 𝓝[pdCone] 0, r₁ Z + r₂ Z = s₁ Z + s₂ Z)
    (Y : QHerm ι) :
    effective r₁ Y + effective r₂ Y = effective s₁ Y + effective s₂ Y := by
  apply tendsto_nhds_unique_of_eventuallyEq ((h₁.tendsto Y).add (h₂.tendsto Y))
    ((k₁.tendsto Y).add (k₂.tendsto Y))
  filter_upwards [eventually_near_pd he] with t ht
  rw [← SFunc.add, ← SFunc.add]
  exact ((ζ t).bound_D Y).congr ht.self_of_nhdsSet

end OAI.NumberTheory.BSD.C10.Var
