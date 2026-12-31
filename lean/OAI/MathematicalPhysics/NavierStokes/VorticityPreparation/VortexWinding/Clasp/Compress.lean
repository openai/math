module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Clasp.Packing
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.TubeAmbient


open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Clasp

open Set Filter
open scoped Real Topology

open Ambient

/-! ## Straightening the axis crossings -/

section

variable {p q : R3} {f g : R3 → R3} {U V K : Set R3}
variable {Y : Type*} {r : R3 → Y}

theorem Patch.good (h : Patch U r f) (hU : ∀ p ∈ rail, p ∉ U) : Good f :=
  Good.fixed h.toIsDiff fun _ hp => h.eq (hU _ hp)

/-- Run finitely many isotopies, each in its own thin slab. -/
theorem slabs {S : Set R3} {K : R3 → Set R3} {H : R3 → ℝ → R3 → R3}
    (hf : S.Finite) (hU : IsOpen U)
    (z c : R3 → ℝ) (d : ℝ) (hz : Continuous z)
    (hd : S.Pairwise fun i j => d ≤ |c i - c j|)
    (hK : ∀ i, IsCompact (K i)) (hg : ∀ i, LocallyGevrey (Function.uncurry (H i)))
    (h : ∀ i ∈ S, ∀ t ∈ Icc 0 1, (∀ p ∈ K i, 0 < detD (H i t) p) ∧ InjOn (H i t) (K i) ∧
      MapsTo (H i t) (K i) (U ∩ {p | |z p - c i| < d / 2}))
    (hr : ∀ i s t p, r (H i s p) = r (H i t p)) :
    ∃ D, Patch U r D ∧ ∀ i ∈ S, ∀ p ∈ K i, D ∘ H i 0 =ᶠ[𝓝 p] H i 1 := by
  let V i := U ∩ {p | |z p - c i| < d / 2}
  have hopen i : IsOpen (V i) := hU.inter (isOpen_lt (by fun_prop) continuous_const)
  have reg i (hi : i ∈ S) t (ht : t ∈ Icc 0 1) : Regular (K i) (V i) (H i t) := by
    obtain ⟨hp, hi', hm⟩ := h i hi t ht
    exact ⟨fun _ _ => (gevreyAt_const.prodMk gevreyAt_id).post (hg i _), hp, hi', hm⟩
  have mem i (hi : i ∈ S) {p} (hp : p ∈ K i) {t} (ht : t ∈ Icc 0 1) :
      ∀ᶠ q in 𝓝 p, H i t q ∈ V i :=
    ((reg i hi t ht).gev _ hp).continuousAt.eventually
      ((hopen i).eventually_mem ((reg i hi t ht).maps hp))
  suffices h : ∀ T ⊆ S, T.Finite → ∃ D, Patch (⋃ i ∈ T, V i) r D ∧
      ∀ i ∈ T, ∀ p ∈ K i, D ∘ H i 0 =ᶠ[𝓝 p] H i 1 by
    obtain ⟨D, hD, he⟩ := h S Subset.rfl hf
    exact ⟨D, hD.mono (iUnion₂_subset fun _ _ => inter_subset_left), he⟩
  intro T hs hT
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨id, ⟨.refl, fun _ _ => .refl .., fun _ => rfl⟩, by simp⟩
  | @insert i T hnot _ ih =>
    obtain ⟨hi, hT⟩ := insert_subset_iff.mp hs
    obtain ⟨D, hD, hD'⟩ := ih hT
    obtain ⟨E, hE, hE'⟩ := make_patch (hK i) (hopen i) (fun _ _ => hg i _) (reg i hi)
      (.of_forall fun p s _ t _ => hr i s t p)
    have dj {j} (hj : j ∈ T) : Disjoint (V i) (V j) := by
      apply disjoint_left.mpr
      intro p hpi hpj
      have := abs_sub_le (c i) (z p) (c j)
      rw [abs_sub_comm (c i) (z p)] at this
      refine (hd hi (hT hj) (by rintro rfl; contradiction)).not_gt (this.trans_lt ?_)
      exact (add_lt_add hpi.2 hpj.2).trans_eq (add_halves d)
    rw [biUnion_insert]
    refine ⟨_, (hD.mono subset_union_right).comp (hE.mono subset_union_left), ?_⟩
    rintro j (rfl | hj) p hp
    · filter_upwards [hE' p hp, mem _ hi hp (right_mem_Icc.mpr zero_le_one)] with q he hq
      refine (congrArg D he).trans (hD.eq ?_)
      rintro hn
      obtain ⟨k, hk, hqk⟩ := mem_iUnion₂.mp hn
      exact disjoint_left.mp (dj hk) hq hqk
    · filter_upwards [hD' j hj p hp, mem _ (hT hj) hp (left_mem_Icc.mpr zero_le_one)]
        with q he hq using (congrArg D (hE.eq (disjoint_right.mp (dj hj) hq))).trans he

/-- Singleton version, retaining a reference placement at the finite set. -/
theorem seats {S : Set R3} (hf : S.Finite) (hU : IsOpen U)
    (H : R3 → ℝ → R3 → R3) (g : R3 → R3) (h0 : ∀ i, H i 0 = g)
    (z : R3 → ℝ) {d : ℝ} (hz : Continuous z) (hd : 0 < d)
    (hs : S.Pairwise fun i j => d ≤ |z (g i) - z (g j)|)
    (hg : ∀ i, LocallyGevrey (Function.uncurry (H i)))
    (h : ∀ i ∈ S, ∀ t ∈ Icc 0 1, 0 < detD (H i t) i ∧ H i t i = g i ∧ g i ∈ U)
    (hr : ∀ i s t p, r (H i s p) = r (H i t p)) :
    ∃ D, Patch U r D ∧ ∀ i ∈ S, D ∘ g =ᶠ[𝓝 i] H i 1 := by
  obtain ⟨D, hD, hD'⟩ := slabs (K := fun i => {i}) hf hU z (fun i => z (g i)) d hz hs
    (fun _ => isCompact_singleton) hg (by
      intro i hi t ht
      obtain ⟨hj, he, hm⟩ := h i hi t ht
      simpa [mapsTo_singleton, he, hd] using And.intro hj hm) hr
  simp only [h0, mem_singleton_iff, forall_eq] at hD'
  exact ⟨D, hD, hD'⟩

def axial (p : R3) : ℝ := p 0
def planar (p : R3) : ℝ × ℝ := (p 1, p 2)

theorem Patch.ax_eq (h : Patch U axial f) (p) : f p 0 = p 0 :=
  h.fiber p

theorem Patch.plane_eq (h : Patch U planar f) (p) : f p 1 = p 1 ∧ f p 2 = p 2 :=
  Prod.mk.inj (h.fiber p)

theorem Patch.rho_eq (h : Patch U planar f) (p) : rho (f p) = rho p := by
  rw [rho, (h.plane_eq p).1, (h.plane_eq p).2]; rfl

variable {t δ : ℝ}

-- In source slit coordinates:
-- deform the plane coordinates of id towards those of f (up to translation).
-- In target slab coordinates:
-- deform f's height towards the input height (up to translation).
-- Then, near crossings, the maps agree up to translation.
section Normalize

private def front (f : R3 → R3) (p : R3) (t : ℝ) (q : R3) :=
  vec (q 0) (mix t (q 1) (p 1 + f q 1)) (mix t (q 2) (p 2 + f q 2))

private def back (f : R3 → R3) (p : R3) (t : ℝ) (q : R3) :=
  vec (mix t (f q 0) (f p 0 + q 0)) (f q 1) (f q 2)

private theorem front_center (h : p ∈ hits f) (t) : front f p t p = p := by
  obtain ⟨h₁, h₂⟩ := h.2
  apply vec_ext <;> simp [front, h₁, h₂]

private theorem back_center (h : p ∈ hits f) (t) : back f p t p = f p := by
  apply vec_ext <;> simp [back, h.1.1]

private theorem front_jac (hf : GevreyAt f p) (hj : PlaneJet f p) (ht : t ∈ Icc 0 1)
    (hg : GevreyAt (front f p t) p) : 0 < detD (front f p t) p := by
  have key (d) : fderiv ℝ (front f p t) p d =
      vec (d 0) (mix t (d 1) (fderiv ℝ f p d 1)) (mix t (d 2) (fderiv ℝ f p d 2)) := by
    apply (hasDerivAt_col hg d).unique
    exact hasDerivAt_vec (hasDerivAt_proj ..)
      (hasDerivAt_mix (hasDerivAt_proj ..) ((hasDerivAt_entry hf d 1).const_add _) _)
      (hasDerivAt_mix (hasDerivAt_proj ..) ((hasDerivAt_entry hf d 2).const_add _) _)
  refine PlaneJet.jac_pos ⟨?_, ?_, ?_⟩ (by simp [key]) <;> simp [key, hj.zero]
  · exact mix_pos ht one_pos hj.pos_u
  · exact mix_pos ht one_pos hj.pos_v

private theorem back_jac (hf : GevreyAt f p) (hm : 0 < detD f p) (hj : PlaneJet f p)
    (ht : t ∈ Icc 0 1) (hg : GevreyAt (back f p t) p) : 0 < detD (back f p t) p := by
  have key (d) : fderiv ℝ (back f p t) p d =
      vec (mix t (fderiv ℝ f p d 0) (d 0)) (fderiv ℝ f p d 1) (fderiv ℝ f p d 2) := by
    apply (hasDerivAt_col hg d).unique
    exact hasDerivAt_vec
      (hasDerivAt_mix (hasDerivAt_entry hf d 0) ((hasDerivAt_proj ..).const_add _) _)
      (hasDerivAt_entry hf d 1) (hasDerivAt_entry hf d 2)
  refine (mix_pos ht hm (mul_pos hj.pos_u hj.pos_v)).trans_eq ?_
  simp [detD, det_cols, vol, key, ax, mix, hj.zero]
  ring

private def frontU : Set R3 := {p | rho p < 1}
private def backU : Set R3 := {p | |p 0| < 1 / 2} ∩ {p | rho p < 0.05 ^ 2}

private theorem normalize_front (h : Span f δ) (hj : Transverse f) :
    ∃ D, Patch frontU axial D ∧ ∀ p ∈ hits f, D =ᶠ[𝓝 p] front f p 1 := by
  have hg := h.gev
  refine seats h.finite (isOpen_lt continuous_rho continuous_const) (front f) id
    (by intro p; ext1 q; simp [front]) (fun p => p 2) (by fun_prop) h.δ_pos
    (fun _ hi _ hj ne => (h.sep hi hj ne).1)
    (by intro p x; unfold Function.uncurry front; fun_prop) ?_ (fun _ _ _ _ => rfl)
  exact fun _ hp t ht => ⟨front_jac (hg _) (hj _ hp) ht (by unfold front; fun_prop),
    front_center hp t, (h.inside _ hp).trans_lt (by norm_num)⟩

private theorem normalize_back (h : Span f δ) (hj : Transverse f) :
    ∃ D, Patch backU planar D ∧ ∀ p ∈ hits f, D ∘ f =ᶠ[𝓝 p] back f p 1 := by
  have hg := h.gev
  have hu : IsOpen backU := (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt continuous_rho continuous_const)
  refine seats h.finite hu (back f) f
    (by intro p; ext1 q; simp [back]) (fun p => p 0) (by fun_prop) h.δ_pos
    (fun _ hi _ hj ne => (h.sep hi hj ne).2)
    (by intro p x; unfold Function.uncurry back; fun_prop) ?_ (fun _ _ _ _ => rfl)
  exact fun _ hp t ht => ⟨back_jac (hg _) (h.pos _) (hj _ hp) ht (by unfold back; fun_prop),
    back_center hp t, (h.bounds _ hp.1).1, (rho_zero.mpr hp.2).trans_lt (by norm_num)⟩

/-- Straighten to translation germs at the crossings without changing the core germ. -/
theorem Span.straighten (h : Span f δ) (hj : Transverse f) :
    ∃ g, Span g δ ∧ Straight g ∧ ∀ z, g =ᶠ[𝓝 (v z)] f := by
  obtain ⟨D, hD, hD'⟩ := normalize_front h hj
  obtain ⟨E, hE, hE'⟩ := normalize_back h hj
  let A := Function.invFun D
  have hA : Patch frontU axial A := hD.inv
  have hAflat : MapsTo A flat flat := by
    intro p hp
    refine ⟨(hA.ax_eq p).trans hp.1, ?_⟩
    by_cases hn : p ∈ frontU
    · exact le_of_lt (hA.maps hn)
    · rw [hA.eq hn]; exact hp.2
  let g := E ∘ f ∘ A
  have core (z) : g =ᶠ[𝓝 (v z)] f := by
    have hn : v z ∉ frontU := (rho_v z).ge.not_gt
    refine ((hA.fix hn).fun_comp (E ∘ f)).trans ?_
    exact (hE.fix (fun ha => (h.core_away z).not_gt ha.2)).comp_tendsto
      (h.gev _).continuousAt
  have hit {p} (hp : p ∈ hits g) : A p = p ∧ p ∈ hits f ∧ g p = f p := by
    have hs : A p ∈ hits f :=
      ⟨hAflat hp.1, rho_zero.mp ((hE.rho_eq _).symm.trans (rho_zero.mpr hp.2))⟩
    have hAp : A p = p :=
      ((front_center hs 1).symm.trans (hD' _ hs).self_of_nhds.symm).trans (hD.right p)
    rw [hAp] at hs
    refine ⟨hAp, hs, ?_⟩
    simp only [g, Function.comp_apply, hAp]
    exact (hE' _ hs).self_of_nhds.trans (back_center hs 1)
  refine ⟨g, ⟨?_, ?_, ?_, fun _ hp => h.inside _ (hit hp).2.1, h.δ_pos, ?_⟩, ?_, core⟩
  · exact (hE.good fun _ hp hs =>
        (rho_rail hp).ge.not_gt (lt_trans hs.2 (by norm_num))).comp
      (h.toGood.comp (hA.good fun _ hp => (rho_rail hp).ge.not_gt))
  · intro z
    rw [(core z).self_of_nhds]
    exact h.core_away z
  · intro p hp
    obtain ⟨h₁, h₂⟩ := h.bounds _ (hAflat hp)
    simp only [g, Function.comp_apply, hE.rho_eq]
    refine ⟨?_, h₂⟩
    by_cases hn : f (A p) ∈ backU
    · exact (hE.maps hn).1
    · rwa [hE.eq hn]
  · intro p hp q hq hn
    rw [(hit hp).2.2, (hit hq).2.2]
    exact h.sep (hit hp).2.1 (hit hq).2.1 hn
  · intro p hp
    obtain ⟨ha, hs, he⟩ := hit hp
    have ht : Tendsto A (𝓝 p) (𝓝 p) := by simpa [ha] using (hA.gev p).continuousAt.tendsto
    filter_upwards [ht.eventually (hD' _ hs), ht.eventually (hE' _ hs)] with q hq hq'
    rw [he, show g q = _ from hq']
    conv_rhs => rw [show q = _ from (hD.right q).symm.trans hq]
    apply vec_ext <;> simp [back, front, hs.1.1, hs.2.1, hs.2.2]
    exact add_comm ..

end Normalize

end

/-! ## Radial compression -/

namespace Compression

variable {a b c t s : ℝ} {p q : R3}

/-- Stretch near zero by factor `a`, beyond a collar affine
in squared radius with slope `b`. -/
structure Params (a b : ℝ) : Prop where
  large : 2 ≤ a
  small : b ≤ 0.005
  pos : 0 < b

theorem Params.a_pos (h : Params a b) : 0 < a := by linarith [h.large]
theorem Params.large_sq (h : Params a b) : 4 ≤ a ^ 2 := by nlinarith [h.large]

def cut (a t : ℝ) := step (0.98 ^ 2) (0.99 ^ 2) (a ^ 2 * t)
def factor (a b t : ℝ) := √(mix (cut a t) (a ^ 2) (b + (1 - b) / t))
def warp (a b t : ℝ) := factor a b t ^ 2 * t

def compress (a b c : ℝ) (p : R3) :=
  vec (c * p 0) (factor a b (rho p) * p 1) (factor a b (rho p) * p 2)

theorem cut_zero (ht : a ^ 2 * t ≤ 0.98 ^ 2) : cut a t = 0 :=
  step_zero (by norm_num) ht

theorem cut_one (ht : 0.99 ^ 2 ≤ a ^ 2 * t) : cut a t = 1 :=
  step_one (by norm_num) ht

theorem cut_mem : cut a t ∈ Icc 0 1 := step_mem

theorem cut_mono (a) : Monotone (cut a) := fun _ _ h =>
  step_mono (by norm_num) (mul_le_mul_of_nonneg_left h (sq_nonneg _))

theorem rho_compress : rho (compress a b c p) = warp a b (rho p) := by
  simp [compress, warp, rho, mul_pow, ← mul_add]

namespace Params

theorem factor_near (h : Params a b) (ht : a ^ 2 * t ≤ 0.98 ^ 2) : factor a b t = a := by
  rw [factor, cut_zero ht, mix_zero, Real.sqrt_sq h.a_pos.le]

theorem mix_pos' (h : Params a b) (t) : 0 < mix (cut a t) (a ^ 2) (b + (1 - b) / t) := by
  have ha := pow_pos h.a_pos 2
  rcases le_or_gt t 0 with ht|ht
  · rwa [cut_zero (le_trans (mul_nonpos_of_nonneg_of_nonpos ha.le ht)
      (by norm_num)), mix_zero]
  exact mix_pos cut_mem ha (add_pos h.pos (div_pos (by linarith [h.small]) ht))

theorem factor_pos (h : Params a b) (t) : 0 < factor a b t :=
  Real.sqrt_pos.mpr (h.mix_pos' t)

theorem warp_near (h : Params a b) (ht : a ^ 2 * t ≤ 0.98 ^ 2) : warp a b t = a ^ 2 * t := by
  rw [warp, h.factor_near ht]

theorem warp_eq (h : Params a b) (t) :
    warp a b t = mix (cut a t) (a ^ 2 * t) (1 + b * (t - 1)) := by
  by_cases ht : t = 0
  · simp [ht, warp, cut_zero (t := 0) (by norm_num)]
  rw [warp, factor, Real.sq_sqrt (h.mix_pos' t).le, mix, mix]
  field_simp
  ring

theorem warp_far (h : Params a b) (ht : 0.99 ^ 2 ≤ a ^ 2 * t) :
    warp a b t = 1 + b * (t - 1) := by rw [h.warp_eq, cut_one ht, mix_one]

theorem warp_one (h : Params a b) : warp a b 1 = 1 := by
  rw [h.warp_far (by linarith [h.large_sq])]
  ring

theorem factor_one (h : Params a b) : factor a b 1 = 1 := by
  apply (sq_eq_sq₀ (h.factor_pos 1).le zero_le_one).mp
  simpa [warp] using h.warp_one

theorem rising (h : Params a b) : UniformRise b (warp a b) := by
  refine ⟨h.pos, ?_⟩
  intro s t hst
  dsimp
  by_cases hs : 0.99 ^ 2 ≤ a ^ 2 * s
  · rw [h.warp_far hs, h.warp_far (hs.trans
      (mul_le_mul_of_nonneg_left hst (sq_nonneg _)))]
    linarith
  have hd : 0 ≤ a ^ 2 - b := by linarith [h.large_sq, h.small]
  have hd' : 0 ≤ 1 - b - (a ^ 2 - b) * s := by
    rcases le_total s 0 with hs'|hs'
    · linarith [mul_nonpos_of_nonneg_of_nonpos hd hs', h.small]
    · linarith [mul_nonneg h.pos.le hs', h.small]
  rw [h.warp_eq, h.warp_eq, mix, mix]
  linear_combination
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (cut_mem (a := a) (t := t)).2) hd) (sub_nonneg.mpr hst)
    + mul_nonneg (sub_nonneg.mpr (cut_mono a hst)) hd'

theorem near_of_small (h : Params a b) (ht : warp a b t ≤ 0.98 ^ 2) :
    a ^ 2 * t ≤ 0.98 ^ 2 := by
  have hu : a ^ 2 * (0.98 ^ 2 / a ^ 2) = 0.98 ^ 2 :=
    mul_div_cancel₀ _ (pow_pos h.a_pos 2).ne'
  rw [← hu]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← h.rising.strictMono.le_iff_le, h.warp_near hu.le, hu]
  exact ht

theorem injective (h : Params a b) (hc : 0 < c) :
    Function.Injective (compress a b c) := by
  intro p q he
  have hr : rho p = rho q := h.rising.strictMono.injective (by
    simpa only [rho_compress] using congrArg rho he)
  have hne := (h.factor_pos (rho q)).ne'
  rw [compress, compress, hr] at he
  exact vec_ext (mul_left_cancel₀ hc.ne' (congrArg (fun v : R3 => v 0) he))
    (mul_left_cancel₀ hne (congrArg (fun v : R3 => v 1) he))
    (mul_left_cancel₀ hne (congrArg (fun v : R3 => v 2) he))

theorem compress_pole (h : Params a b) (x) :
    compress a b c (pole x) = pole (c * x) := by
  simp [pole, compress, rho, h.factor_one]

theorem gev_factor (h : Params a b) : LocallyGevrey (factor a b) := by
  intro t
  by_cases ht : t = 0
  · subst t
    apply gevreyAt_const.congr
    filter_upwards [(continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (show a ^ 2 * 0 < 0.98 ^ 2 by norm_num)] with s hs using h.factor_near hs.le
  exact GevreyAt.sqrt (by unfold cut; fun_prop (disch := assumption)) (h.mix_pos' t).ne'

theorem surjective (h : Params a b) (hc : 0 < c) :
    Function.Surjective (compress a b c) := by
  intro q
  have hw : Continuous (warp a b) := (h.gev_factor.continuous.pow 2).mul continuous_id'
  obtain ⟨t, ht⟩ := h.rising.surj hw (rho q)
  let p := vec (q 0 / c) (q 1 / factor a b t) (q 2 / factor a b t)
  have hf := (h.factor_pos t).ne'
  have hr : rho p = t := by
    simp [p, rho, div_pow, ← add_div]
    rw [div_eq_iff (pow_ne_zero _ hf), mul_comm t]; exact ht.symm
  exact ⟨p, by rw [compress, hr]; simp [p, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hf]⟩

theorem gev (h : Params a b) : LocallyGevrey (compress a b c) := by
  have := h.gev_factor
  intro p; unfold compress; fun_prop

theorem positive (h : Params a b) (t) :
    0 < 2 * factor a b t * deriv (factor a b) t * t + factor a b t ^ 2 := by
  have hw : HasDerivAt (warp a b) _ t :=
    ((h.gev_factor t).differentiableAt.hasDerivAt.pow 2).mul (hasDerivAt_id' t)
  simpa using h.pos.trans_le (h.rising.le hw)

theorem jac_pos (h : Params a b) (hc : 0 < c) (p) :
    0 < detD (compress a b c) p := by
  let f := factor a b (rho p)
  let g := deriv (factor a b) (rho p)
  let m (d : R3) := 2 * p 1 * d 1 + 2 * p 2 * d 2
  have key (d) : fderiv ℝ (compress a b c) p d =
      vec (c * d 0) (g * m d * p 1 + f * d 1) (g * m d * p 2 + f * d 2) := by
    have hr : HasDerivAt (fun t : ℝ => rho (p + t • d)) (m d) 0 := by
      simpa [m, rho] using! ((hasDerivAt_proj p d 1).pow 2).add
        ((hasDerivAt_proj p d 2).pow 2)
    have hf : HasDerivAt (fun t : ℝ => factor a b (rho (p + t • d))) (g * m d) 0 :=
      (h.gev_factor _).differentiableAt.hasDerivAt.comp_of_eq _ hr (by simp)
    apply (hasDerivAt_col (h.gev p) d).unique
    exact hasDerivAt_vec ((hasDerivAt_proj ..).const_mul _)
      (by simpa using! hf.mul (hasDerivAt_proj p d 1))
      (by simpa using! hf.mul (hasDerivAt_proj p d 2))
  have : 0 < c * (2 * f * g * (p 1 ^ 2 + p 2 ^ 2) + f ^ 2) :=
    mul_pos hc (h.positive (rho p))
  apply this.trans_eq
  simp [detD, det_cols, key, m, ax, vol]
  left; ring

theorem good (h : Params a b) (hc : 0 < c) : Good (compress a b c) := by
  refine ⟨⟨h.gev, h.jac_pos hc, h.injective hc, h.surjective hc⟩, ?_⟩
  intro p
  constructor
  · intro hp
    have he : p = pole (p 0) :=
      h.injective hc ((eq_pole hp).trans (h.compress_pole _).symm)
    rw [he]
    exact pole_rail _
  · intro hp
    rw [eq_pole hp, h.compress_pole]
    exact pole_rail _

end Params
end Compression

open Compression

variable {p q : R3} {a b c ε : ℝ}

theorem compress_volumeCoordinates (h : Params a b) (hy : -π < p 1)
    (hr : 0.99 ^ 2 ≤ a ^ 2 * radius (p 1) ^ 2) :
    compress a b c (volumeCoordinates p) = volumeCoordinates (vec (c * p 0) (b * p 1) (p 2)) := by
  have he : rho (volumeCoordinates p) = radius (p 1) ^ 2 := by
    rw [rho, volumeCoordinates_snd, volumeCoordinates_thd,
      mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have hrad : factor a b (rho (volumeCoordinates p)) * radius (p 1) = radius (b * p 1) := by
    rw [he, eq_comm, radius]
    refine Eq.trans ?_ (Real.sqrt_sq (mul_pos (h.factor_pos _) (radius_pos hy)).le)
    rw [mul_pow, ← warp, h.warp_far hr, radius_sq hy]
    congr 1; ring
  apply vec_ext <;> simp [compress, volumeCoordinates_snd, volumeCoordinates_thd, ← mul_assoc, hrad]

def narrow (ε : ℝ) := compress 2 ε ε
def widen (ε : ℝ) := compress ε⁻¹ 0.005 1

def Tiny (ε : ℝ) : Prop := ε ∈ Ioc 0 0.005

theorem eventually_tiny : ∀ᶠ ε in 𝓝[>] 0, Tiny ε :=
  Ioc_mem_nhdsGT (by norm_num)

namespace Tiny

theorem narrow_params (h : Tiny ε) : Params 2 ε := ⟨le_rfl, h.2, h.1⟩

theorem inv_ge (h : Tiny ε) : 200 ≤ ε⁻¹ :=
  (le_inv_comm₀ (by norm_num) h.1).mpr (h.2.trans (by norm_num))

theorem widen_params (h : Tiny ε) : Params ε⁻¹ 0.005 :=
  ⟨(by norm_num : (2 : ℝ) ≤ 200).trans h.inv_ge, le_rfl, by norm_num⟩

theorem narrow_good (h : Tiny ε) : Good (narrow ε) := h.narrow_params.good h.1

theorem widen_good (h : Tiny ε) : Good (widen ε) := h.widen_params.good one_pos

theorem narrow_volumeCoordinates (h : Tiny ε) (hy : -1 ≤ p 1) :
    narrow ε (volumeCoordinates p) = volumeCoordinates (vec (ε * p 0) (ε * p 1) (p 2)) := by
  have hy' : -π < p 1 := by linarith [Real.two_le_pi]
  apply compress_volumeCoordinates h.narrow_params hy'
  rw [radius_sq hy']
  have : -1 / 2 ≤ p 1 / π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi])
  linarith

theorem narrow_v (h : Tiny ε) (z) : narrow ε (v z) = v z := by
  simpa [volumeCoordinates_repr] using h.narrow_volumeCoordinates (p := vec 0 0 z) (by simp)

theorem widen_far (h : Tiny ε) (ha : 0.01 ^ 2 ≤ a) : 0.99 ^ 2 ≤ ε⁻¹ ^ 2 * a :=
  calc
    _ ≤ (200 : ℝ) ^ 2 * 0.01 ^ 2 := by norm_num
    _ ≤ _ := by gcongr; exact h.inv_ge

theorem widen_volumeCoordinates (h : Tiny ε) (hy : -π < p 1) (hr : 0.01 ≤ radius (p 1)) :
    widen ε (volumeCoordinates p) = volumeCoordinates (vec (p 0) (0.005 * p 1) (p 2)) := by
  simpa [widen] using compress_volumeCoordinates (c := 1) h.widen_params hy (h.widen_far (by gcongr))

theorem narrow_disk (h : Tiny ε) (hp : p ∈ disk) : narrow ε p ∈ box ε (1 + ε) := by
  have hr : rho p ≤ 2 := by
    have : rho p - 1 ≤ 1 := (mul_le_mul_iff_right₀ Real.pi_pos).mp
      (hp.2.trans (by linarith [Real.two_le_pi]))
    linarith
  constructor
  · change |ε * p 0| ≤ ε
    rw [abs_mul, abs_of_pos h.1]
    exact mul_le_of_le_one_right h.1.le hp.1
  rw [narrow, rho_compress]
  apply (h.narrow_params.rising.strictMono.monotone hr).trans
  rw [h.narrow_params.warp_far (by norm_num)]
  linarith

theorem narrow_room (h : Tiny ε) (hp : p ∈ room) : 1 - ε ≤ rho (narrow ε p) := by
  have hr : 1 / 2 ≤ rho p := by
    have : -1 / 2 ≤ rho p - 1 := (mul_le_mul_iff_right₀ Real.pi_pos).mp
      (le_trans (by linarith [Real.two_le_pi]) (abs_le.mp hp.2).1)
    linarith
  rw [narrow, rho_compress]
  refine le_trans ?_ (h.narrow_params.rising.strictMono.monotone hr)
  rw [h.narrow_params.warp_far (by norm_num)]
  linarith [h.1]

theorem widen_upper (h : Tiny ε) (hp : rho p < 25) :
    level (widen ε p) < 1 := by
  have hr : rho (widen ε p) ≤ 1.12 := by
    rw [widen, rho_compress]
    apply (h.widen_params.rising.strictMono.monotone hp.le).trans
    rw [h.widen_params.warp_far (h.widen_far (by norm_num))]
    norm_num
  rw [level_eq]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hr 1) Real.pi_pos.le).trans_lt
    (by linarith [Real.pi_le_four])

theorem widen_lower (h : Tiny ε) (hp : 0.01 ^ 2 ≤ rho p) :
    -1 < level (widen ε p) := by
  rw [level_eq, widen, rho_compress, h.widen_params.warp_far (h.widen_far hp)]
  linarith [Real.pi_le_four, mul_nonneg Real.pi_pos.le (rho_nonneg p)]

theorem narrow_eq (h : Tiny ε) (hp : rho (narrow ε p) ≤ 0.98 ^ 2) :
    narrow ε p = vec (ε * p 0) (2 * p 1) (2 * p 2) := by
  rw [narrow, rho_compress] at hp
  rw [narrow, compress, h.narrow_params.factor_near (h.narrow_params.near_of_small hp)]

theorem widen_eq (h : Tiny ε) (hp : rho (widen ε p) ≤ 0.98 ^ 2) :
    rho p ≤ ε ^ 2 ∧ widen ε p = vec (p 0) (ε⁻¹ * p 1) (ε⁻¹ * p 2) := by
  rw [widen, rho_compress] at hp
  have hr := h.widen_params.near_of_small hp
  refine ⟨?_, by rw [widen, compress, h.widen_params.factor_near hr, one_mul]⟩
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos h.1 _)] at hr
  linarith [sq_nonneg ε]

end Tiny

/-- Open room. -/
def chamber : Set R3 := {p | |p 0| < 1} ∩ {p | |level p| < 1}

theorem isOpen_chamber : IsOpen chamber :=
  (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt continuous_level.abs continuous_const)

theorem chamber_lies : chamber ⊆ {p : R3 | |p 0| < 1 ∧ level p < 1} :=
  fun _ hp => ⟨hp.1, (abs_lt.mp hp.2).2⟩

theorem Patch.cavity {D : R3 → R3} {Y : Type*} {r : R3 → Y}
    (h : Patch chamber r D) (hc : level (D p) ≤ -1) :
    level p ≤ -1 ∧ D =ᶠ[𝓝 p] id :=
  let hn : p ∉ chamber := fun hm => hc.not_gt (abs_lt.mp (h.maps hm).2).1
  ⟨h.eq hn ▸ hc, h.fix hn⟩

/-- Embeds disk strictly into disk and room strictly into room. -/
structure Shell (f : R3 → R3) : Prop extends Good f where
  maps : ∀ p ∈ disk, |f p 0| < 1 ∧ level (f p) < 1
  torus : MapsTo f room chamber

/-- Before resizing, the bars are extremely thin (target x and source u,v). -/
structure Thin (g : R3 → R3) (ε : ℝ) (f : R3 → R3) : Prop extends Shell f where
  bar : ∀ p ∈ disk, level (f p) ≤ -1 → ∃ i ∈ hits g, ∀ᶠ q in 𝓝 p,
    f q 0 = g i 0 + ε * q 0 ∧
    q 1 = i 1 / 2 + (ε / 2) * f q 1 ∧
    q 2 = i 2 / 2 + (ε / 2) * f q 2

def sandwich (g : R3 → R3) (ε : ℝ) := widen ε ∘ g ∘ narrow ε

variable {f g : R3 → R3} {δ : ℝ}

theorem cavity_bound (hp : level p ≤ -1) : rho p < 0.98 ^ 2 := by
  have : rho p - 1 ≤ -(1 / 4) := (mul_le_mul_iff_right₀ Real.pi_pos).mp
    (hp.trans (by linarith [Real.pi_le_four]))
  linarith

private theorem flat_core (hp : p ∈ flat) (hr : 1 ≤ rho p) : ∃ z, p = v z := by
  have : level p = 0 := by rw [level_eq, hp.2.antisymm hr]; simp
  obtain ⟨q, hq, rfl⟩ := exists_volumeCoordinates p
  have he : q = core (q 2) := vec_ext hp.1 (hq.trans this) rfl
  exact ⟨q 2, (congrArg volumeCoordinates he).trans (volumeCoordinates_core _)⟩

private theorem box_eventually (S : Set (ℝ × R3)) (hs : IsClosed S) {P : R3 → Prop}
    (h : ∀ p ∈ flat, (0, p) ∈ S → ∀ᶠ q in 𝓝 p, P q) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ p ∈ box ε (1 + ε), (ε, p) ∈ S → P p := by
  let T := ({x : ℝ × R3 | |x.2 0| ≤ x.1} ∩ {x | rho x.2 ≤ 1 + x.1}) ∩ S
  have hT : IsClosed T :=
    ((isClosed_le (by fun_prop) continuous_fst).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter hs
  have he : ∀ᶠ ε in 𝓝 0, ∀ p ∈ box 1 2, (ε, p) ∈ T → P p := by
    apply isCompact_box.eventually_forall_of_forall_eventually
    intro p _
    by_cases hp : (0, p) ∈ T
    · have hf : p ∈ flat := by simpa [flat] using hp.1
      filter_upwards [continuousAt_snd.eventually (h p hf hp.2)] with x hx _ using hx
    filter_upwards [hT.isOpen_compl.mem_nhds hp] with x hx hs' using (hx hs').elim
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, eventually_tiny]
    with ε he hε p hp hp'
  exact he p ⟨hp.1.trans (by linarith [hε.2]), hp.2.trans (by linarith [hε.2])⟩ ⟨hp, hp'⟩

theorem Span.shell (h : Span g δ) :
    ∀ᶠ ε in 𝓝[>] 0, Shell (sandwich g ε) := by
  have hg := h.gev.continuous
  have hb := box_eventually univ isClosed_univ (P := fun p => |g p 0| < 1 ∧ rho (g p) < 25)
    (fun p hp _ => by
      have ho : IsOpen ({p | |g p 0| < 1} ∩ {p | rho (g p) < 25}) :=
        (isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_lt (by fun_prop) continuous_const)
      exact ho.mem_nhds ⟨(h.bounds p hp).1.trans (by norm_num), (h.bounds p hp).2⟩)
  have hh := box_eventually {x | 1 - x.1 ≤ rho x.2}
    (isClosed_le (by fun_prop) (by fun_prop)) (P := fun p => 0.01 ^ 2 < rho (g p))
    (fun p hp hp' => by
      obtain ⟨z, rfl⟩ := flat_core hp (by simpa using hp')
      exact (continuous_rho.comp hg).continuousAt.eventually
        (lt_mem_nhds (lt_of_lt_of_le (by norm_num : (0.01 : ℝ) ^ 2 < _) (h.core_away z))))
  filter_upwards [eventually_tiny, hb, hh] with ε hε hb hh
  have maps (p) (hp : p ∈ disk) :
      |sandwich g ε p 0| < 1 ∧ level (sandwich g ε p) < 1 := by
    obtain ⟨hx, hy⟩ := hb _ (hε.narrow_disk hp) (mem_univ _)
    exact ⟨by simpa [sandwich, widen, compress], hε.widen_upper hy⟩
  refine ⟨hε.widen_good.comp (h.toGood.comp hε.narrow_good), maps, ?_⟩
  intro p hp
  have hd := room_subset_disk hp
  have hr := hh _ (hε.narrow_disk hd) (hε.narrow_room hp)
  exact ⟨(maps p hd).1, abs_lt.mpr ⟨hε.widen_lower hr.le, (maps p hd).2⟩⟩

/-- The thin map has only standard returns to the cavity. -/
theorem Span.thin (h : Span g δ) (hs : Straight g) :
    ∀ᶠ ε in 𝓝[>] 0, Thin g ε (sandwich g ε) := by
  have hg := h.gev.continuous
  have hloc := box_eventually {x | rho (g x.2) ≤ x.1 ^ 2}
    (isClosed_le (by fun_prop) (by fun_prop))
    (P := fun p => ∃ i ∈ hits g, ∀ᶠ q in 𝓝 p, g q = q - i + g i ∧ rho q ≤ 0.98 ^ 2)
    (fun p hp hp' => by
      have hr : rho (g p) ≤ 0 := by simpa using hp'
      have hi : p ∈ hits g := ⟨hp, rho_zero.mp (hr.antisymm (rho_nonneg _))⟩
      have hb : ∀ᶠ q in 𝓝 p, rho q ≤ 0.98 ^ 2 :=
        continuous_rho.continuousAt.eventually
          (ge_mem_nhds ((h.inside p hi).trans_lt (by norm_num)))
      exact ((hs p hi).and hb).eventually_nhds.mono fun _ hq => ⟨p, hi, hq⟩)
  filter_upwards [eventually_tiny, h.shell, hloc] with ε hε hf hl
  refine ⟨hf, fun p hp hc => ?_⟩
  have hr := cavity_bound hc
  obtain ⟨i, hi, he⟩ := hl _ (hε.narrow_disk hp) (hε.widen_eq hr.le).1
  refine ⟨i, hi, ?_⟩
  have hs' : ∀ᶠ q in 𝓝 p, rho (sandwich g ε q) ≤ 0.98 ^ 2 :=
    (continuous_rho.comp hf.gev.continuous).continuousAt.eventually (ge_mem_nhds hr)
  filter_upwards [(hε.narrow_good.gev p).continuousAt.eventually he, hs'] with q hq hq'
  rw [show sandwich g ε q = _ from (hε.widen_eq hq').2, Function.comp_apply,
    hq.1, hε.narrow_eq hq.2]
  simp [hi.1.1, hi.2.1, hi.2.2]
  have := hε.1
  exact ⟨add_comm .., by field_simp; ring, by field_simp; ring⟩

def access (p : R3) : Prop := p ∈ rail

theorem Thin.post (h : Thin g ε f) {D} (hD : Patch chamber access D) :
    Thin g ε (D ∘ f) := by
  have hd : Good D := ⟨hD.toIsDiff, fun p => (hD.fiber p).to_iff⟩
  refine ⟨⟨hd.comp h.toGood, ?_, hD.maps.comp h.torus⟩, ?_⟩
  · exact fun p hp => (hD.mono chamber_lies).maps (h.maps p hp)
  · intro p hp hc
    obtain ⟨hc, heD⟩ := hD.cavity hc
    obtain ⟨i, hi, he⟩ := h.bar p hp hc
    refine ⟨i, hi, ?_⟩
    filter_upwards [(h.gev p).continuousAt.eventually heD, he] with q hq hq'
    rw [Function.comp_apply, hq]
    exact hq'

end VorticityPreparation.VortexWinding.Clasp

end

end OAI.MathematicalPhysics.NavierStokes
