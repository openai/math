module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.ApproxDefs
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Isotopy
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Patches
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import Mathlib.Algebra.Module.Submodule.Union

noncomputable section

open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed Topology

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

namespace Join

open Set Filter Function Metric
open AffineMap (lineMap)
open scoped ContDiff

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Bil E} {σ : Lin E E} {ρ : ι → ι}

section

theorem center_witness (ho : IsSymp Ω) (hσ : Preserves Ω Ω σ) (hi : Involutive σ)
    {a : ι → E} (ha : ∀ i, a (ρ i) = σ (a i))
    {i j : ι} (hne : a i ≠ a j) :
    ∃ m : ι → E, (∀ k, m (ρ k) = σ (m k)) ∧ Ω (a i - a j) (m i - m j) ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, Ω (a i - a j) v ≠ 0 := by
    by_contra! h
    exact hne (sub_eq_zero.mp (ho.eq_zero h))
  refine ⟨fun k => Ω (a k) v • v + Ω (a k) (σ v) • σ v, fun k => ?_, ?_⟩
  · dsimp only
    rw [ha, hσ.involutive_pair hi, hσ, map_add, map_smul, map_smul, hi, add_comm]
  · rw [add_sub_add_comm, ← sub_smul, ← sub_smul, ← sub_apply, ← sub_apply, ← map_sub,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact (add_pos_of_pos_of_nonneg (mul_self_pos.mpr hv) (mul_self_nonneg _)).ne'

theorem map_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Lin E F) (c x : E) (r : ℝ) :
    L (lineMap c x r) = lineMap (L c) (L x) r :=
  L.toLinearMap.toAffineMap.apply_lineMap ..

theorem line_inj (ho : IsSymp Ω) {a m : ι → E} (ha : Injective a)
    (h : ∀ i j, i ≠ j → Ω (a i - a j) (m i - m j) ≠ 0) (t : ℝ) :
    Injective fun i => lineMap (a i) (m i) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa only [AffineMap.lineMap_apply_zero] using ha
  intro i j he
  have hz : lineMap (a i - a j) (m i - m j) t = 0 :=
    (AffineMap.lineMap_vsub_lineMap (a i) (m i) (a j) (m j) t).symm.trans (sub_eq_zero.mpr he)
  have h' := congrArg (Ω (a i - a j)) hz
  rw [map_line, ho.self, map_zero, AffineMap.lineMap_eq_left_iff] at h'
  exact by_contra fun hij => h i j hij (h'.resolve_right ht).symm

/-- Generic intermediate configuration `m`, allowing straight paths from
each given configuration to `m` without coincidences. Avoid finitely many
hyperplanes, requiring nonzero pairings of corresponding difference vectors.
The functionals are nonzero even on equivariant configurations, by a sum
of squares. -/
theorem exists_common_center [Finite ι] {J : Type} [Finite J] (ho : IsSymp Ω)
    (hσ : Preserves Ω Ω σ) (hi : Involutive σ)
    (a : J → ι → E) (ha : ∀ u i, a u (ρ i) = σ (a u i)) (hne : ∀ u, Injective (a u)) :
    ∃ m : ι → E, (∀ k, m (ρ k) = σ (m k)) ∧
      ∀ u (t : ℝ), Injective fun i => lineMap (a u i) (m i) t := by
  let M : Submodule ℝ (ι → E) := {
    carrier := {m | ∀ k, m (ρ k) = σ (m k)}
    zero_mem' _ := (map_zero σ).symm
    add_mem' h g k := by rw [Pi.add_apply, Pi.add_apply, h k, g k, map_add]
    smul_mem' r _ h k := by rw [Pi.smul_apply, Pi.smul_apply, h k, map_smul]
  }
  let f (j : J × {p : ι × ι // p.1 ≠ p.2}) : (ι → E) →ₗ[ℝ] ℝ :=
    (Ω (a j.1 j.2.val.1 - a j.1 j.2.val.2)).toLinearMap.comp
      ((LinearMap.proj j.2.val.1 : (ι → E) →ₗ[ℝ] E) - LinearMap.proj j.2.val.2)
  obtain ⟨m, hm, hf⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists M f
    (fun j => center_witness ho hσ hi (ha j.1) ((hne j.1).ne j.2.property))
  exact ⟨m, hm, fun u => line_inj ho (hne u) (fun i j hij => hf (u, ⟨(i, j), hij⟩))⟩

/-! ### Choosing equivariant families -/

theorem involution_choice {X : Type} (hρ : Involutive ρ) {τ : X → X} (hτ : Involutive τ)
    (P : ι → X → Prop) (hp : ∀ i x, P i x → P (ρ i) (τ x))
    (he : ∀ i, ∃ x, P i x ∧ (ρ i = i → τ x = x)) :
    ∃ f : ι → X, (∀ i, P i (f i)) ∧ ∀ i, f (ρ i) = τ (f i) := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  choose f hf hs using he
  refine ⟨fun i => if i ≤ ρ i then f i else τ (f (ρ i)), fun i => ?_, fun i => ?_⟩
  · dsimp only
    split
    · exact hf i
    · have h := hp (ρ i) _ (hf (ρ i))
      rw [hρ] at h
      exact h
  · dsimp only
    rw [hρ]
    rcases lt_trichotomy i (ρ i) with h|h|h
    · rw [ite_eq_left h.le, ite_eq_right h.not_ge]
    · rw [← h, ite_eq_left le_rfl, hs i h.symm]
    · rw [ite_eq_left h.le, ite_eq_right h.not_ge, hτ]

variable [FiniteDimensional ℝ E]

theorem equiv_paths (ho : IsSymp Ω) (hσ : Preserves Ω Ω σ)
    (hi : Involutive σ) (hρ : Involutive ρ)
    {A : ι → Lin E E} (ha : ∀ i, Preserves Ω Ω (A i))
    (he : ∀ i x, A (ρ i) (σ x) = σ (A i x)) :
    ∃ L : ι → ℝ → Lin E E,
      (∀ i, ContDiff ℝ ∞ (L i)) ∧ (∀ i t, Preserves Ω Ω (L i t)) ∧
      (∀ i, L i 0 = 1) ∧ (∀ i, L i 1 = A i) ∧
      ∀ i t x, L (ρ i) t (σ x) = σ (L i t x) := by
  let τ (p : ℝ → Lin E E) t := σ ∘L p t ∘L σ
  have ht : Involutive τ := by
    intro p
    funext t
    refine ContinuousLinearMap.ext fun x => ?_
    change σ (σ (p t (σ (σ x)))) = _
    rw [hi, hi]
  let P i (p : ℝ → Lin E E) :=
    ContDiff ℝ ω p ∧ p 0 = 1 ∧ p 1 = A i ∧ ∀ t, Preserves Ω Ω (p t)
  have hp i p (h : P i p) : P (ρ i) (τ p) := by
    obtain ⟨hc, h0, h1, hs⟩ := h
    refine ⟨contDiff_const.clm_comp (hc.clm_comp contDiff_const),
      ContinuousLinearMap.ext (fun x => ?_), ContinuousLinearMap.ext (fun x => ?_),
      fun t => hσ.comp ((hs t).comp hσ)⟩
    · change σ (p 0 (σ x)) = x
      rw [h0]
      exact hi x
    · change σ (p 1 (σ x)) = _
      rw [h1, ← he, hi]
  have hex i : ∃ p, P i p ∧ (ρ i = i → τ p = p) := by
    by_cases h : ρ i = i
    · have hc x : σ (A i x) = A i (σ x) := by rw [← he, h]
      obtain ⟨p, hp', h0, h1, hs⟩ := (ha i).path_of_commute ho hσ hi hc
      refine ⟨p, ⟨hp', h0, h1, fun t => (hs t).1⟩, fun _ => ?_⟩
      funext t
      refine ContinuousLinearMap.ext fun x => ?_
      change σ (p t (σ x)) = _
      rw [(hs t).2, hi]
    · obtain ⟨p, hp'⟩ := (ha i).path ho
      exact ⟨p, hp', fun h' => (h h').elim⟩
  obtain ⟨L, hL, heL⟩ := involution_choice hρ ht P hp hex
  refine ⟨L, fun i => (hL i).1.of_le le_top, fun i => (hL i).2.2.2,
    fun i => (hL i).2.1, fun i => (hL i).2.2.1, fun i t x => ?_⟩
  rw [heL]
  change σ (L i t (σ (σ x))) = _
  rw [hi]

end

/-! ### Dilation -/

/-- Blow-up at `c`. -/
def zoom (f : E → E) (c : E) (r : ℝ) (x : E) :=
  if r = 0 then fderiv ℝ f c (x - c)
  else r⁻¹ • (f (lineMap c x r) - f c)

section
variable {f : E → E} {c x : E} {r : ℝ}

theorem zoom_zero : zoom f c 0 x = fderiv ℝ f c (x - c) := ite_eq_left rfl

theorem zoom_ne (hr : r ≠ 0) :
    zoom f c r x = r⁻¹ • (f (lineMap c x r) - f c) := ite_eq_right hr

theorem zoom_shift (hr : r ≠ 0) :
    r⁻¹ • f c + zoom f c r x = r⁻¹ • f (lineMap c x r) := by
  rw [zoom_ne hr, ← smul_add, add_sub_cancel]

theorem line_cd (c : E) :
    ContDiff ℝ ∞ (fun z : ℝ × E => lineMap c z.2 z.1) :=
  (contDiff_fst.smul (contDiff_snd.sub contDiff_const)).add contDiff_const

theorem zoom_cd_zero [FiniteDimensional ℝ E] (hf : ContDiffAt ℝ ∞ f c) :
    ContDiffAt ℝ ∞ (uncurry (zoom f c)) (0, x) := by
  let p (z : ℝ × E) := (c, lineMap c z.2 z.1)
  have hp : ContDiffAt ℝ ∞ p (0, x) := contDiffAt_const.prodMk (line_cd c).contDiffAt
  have he : p (0, x) = (c, c) := Prod.ext rfl (AffineMap.lineMap_apply_zero c x)
  have hs := ContDiffAt.secantL (m := ∞) hf (by simp)
  rw [← he] at hs
  refine ((hs.comp _ hp).clm_apply
    (contDiffAt_snd.sub (contDiffAt_const (c := c)))).congr_of_eventuallyEq ?_
  have ht := hp.continuousAt.tendsto
  rw [he] at ht
  filter_upwards [ht.eventually (ContDiffAt.eventually_secantL_apply hf (by simp))] with ⟨r, y⟩ h
  change zoom f c r y = secantL f c (lineMap c y r) (y - c)
  rcases eq_or_ne r 0 with rfl | hr
  · rw [zoom_zero, AffineMap.lineMap_apply_zero, secantL_self]
  · change secantL f c (lineMap c y r) (lineMap c y r - c) = _ at h
    change _ = f (lineMap c y r) - f c at h
    rw [zoom_ne hr, ← h, AffineMap.lineMap_apply_module', add_sub_cancel_right, map_smul,
        inv_smul_smul₀ hr]

theorem zoom_cd [FiniteDimensional ℝ E] (hf : ContDiffAt ℝ ∞ f (lineMap c x r)) :
    ContDiffAt ℝ ∞ (uncurry (zoom f c)) (r, x) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [AffineMap.lineMap_apply_zero] at hf
    exact zoom_cd_zero hf
  · have hf' := hf.comp (f := fun z : ℝ × E => lineMap c z.2 z.1) (r, x) (line_cd c).contDiffAt
    refine ((contDiffAt_fst.inv (by exact hr)).smul (hf'.sub
      (contDiffAt_const (c := f c)))).congr_of_eventuallyEq ?_
    exact (continuousAt_fst.eventually_ne hr).mono fun _ hr' => zoom_ne hr'

theorem zoom_fderiv (hf : DifferentiableAt ℝ f (lineMap c x r)) :
    fderiv ℝ (zoom f c r) x = fderiv ℝ f (lineMap c x r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [AffineMap.lineMap_apply_zero, show zoom f c 0 = _ from funext (fun _ => zoom_zero)]
    have h := (fderiv ℝ f c).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
    exact h.fderiv
  · have hl : HasFDerivAt (fun y => lineMap c y r) (r • .id ℝ E) x :=
      (((hasFDerivAt_id x).sub_const c).const_smul r).add_const c
    rw [show zoom f c r = _ from funext (fun _ => zoom_ne hr)]
    have h := ((hf.hasFDerivAt.comp x hl).sub_const (f c)).const_smul r⁻¹
    refine h.fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    rw [smul_apply, ContinuousLinearMap.comp_apply, smul_apply, id_apply, map_smul, inv_smul_smul₀ hr]

theorem zoom_injOn {A : Set E} (hf : PatchEmb Ω A f)
    (ho : IsSymp Ω) (hc : c ∈ A) (hr : r ∈ Icc (0 : ℝ) 1) :
    InjOn (zoom f c r) A := by
  intro x hx y hy he
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [zoom_zero, zoom_zero] at he
    exact sub_left_inj.mp ((hf.preserves_at hc).injective ho he)
  · rw [zoom_ne hr0, zoom_ne hr0] at he
    have he := hf.injOn (hf.convex.lineMap_mem hc hx hr) (hf.convex.lineMap_mem hc hy hr)
      (sub_left_inj.mp (smul_right_injective _ (inv_ne_zero hr0) he))
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module'] at he
    exact sub_left_inj.mp (smul_right_injective _ hr0 (add_right_cancel he))

end

/-- Equivariantly centered list of patches. -/
structure Chart (Ω : Bil E) (σ : Lin E E) (ρ : ι → ι) (K : ι → Set E)
    (f : ι → E → E) (c : ι → E) : Prop where
  patches : Patches Ω K f
  sym : PatchesSym σ ρ K f
  mem (i) : c i ∈ K i
  mirror (i) : c (ρ i) = σ (c i)

variable {K : ι → Set E} {f g : ι → E → E} {c : ι → E}

/-- General shape of the isotopies used below. -/
def deform (f : ι → E → E) (c : ι → E)
    (s : ℝ → ℝ) (b : ι → ℝ → E) (L : ι → ℝ → Lin E E)
    (i : ι) (t : ℝ) (x : E) :=
  b i t + L i t (zoom (f i) (c i) (s t) x)

namespace Chart

variable (hf : Chart Ω σ ρ K f c)
include hf

theorem center_eq (i) : f (ρ i) (c (ρ i)) = σ (f i (c i)) := by
  rw [hf.mirror]
  exact (hf.sym.equivariant i).self_of_nhdsSet _ (hf.mem i)

theorem distinct : Injective fun i => f i (c i) := fun i j he =>
  by_contra fun h =>
    disjoint_left.mp (hf.patches.disjoint h)
      (mem_image_of_mem _ (hf.mem i)) ⟨_, hf.mem j, he.symm⟩

theorem center_deriv (i) (v) :
    fderiv ℝ (f (ρ i)) (c (ρ i)) (σ v) = σ (fderiv ℝ (f i) (c i) v) := by
  have he : f (ρ i) ∘ σ =ᶠ[𝓝 (c i)] σ ∘ f i :=
    (hf.sym.equivariant i).filter_mono (nhds_le_nhdsSet (hf.mem i))
  have hd i := ((hf.patches.patch i).contDiffAt (hf.mem i)).differentiableAt (by simp)
  have hd' := hd (ρ i)
  rw [hf.mirror] at hd' ⊢
  have he := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hd' σ.differentiableAt, fderiv_comp _ σ.differentiableAt (hd i),
      σ.fderiv, σ.fderiv] at he
  exact DFunLike.congr_fun he v

theorem zoom_sym {i} {x : E} {r : ℝ}
    (h : f (ρ i) (σ (lineMap (c i) x r)) = σ (f i (lineMap (c i) x r))) :
    zoom (f (ρ i)) (c (ρ i)) r (σ x) = σ (zoom (f i) (c i) r x) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [zoom_zero, zoom_zero, ← hf.center_deriv, map_sub σ, hf.mirror]
  · rw [zoom_ne hr, zoom_ne hr, hf.center_eq, hf.mirror, ← map_line, h, map_smul, map_sub]

variable [FiniteDimensional ℝ E]

theorem isotopy (ho : IsSymp Ω)
    {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (hm : MapsTo s (Icc 0 1) (Icc 0 1))
    {b : ι → ℝ → E} (hb : ∀ i, ∀ᶠ t in 𝓝ˢ (Icc 0 1), ContDiffAt ℝ ∞ (b i) t)
    (hbσ : ∀ i t, b (ρ i) t = σ (b i t))
    {L : ι → ℝ → Lin E E} (hL : ∀ i, ContDiff ℝ ∞ (L i))
    (hLp : ∀ i t, Preserves Ω Ω (L i t)) (hLσ : ∀ i t x, L (ρ i) t (σ x) = σ (L i t x))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, Pairwise fun i j =>
      Disjoint (deform f c s b L i t '' K i) (deform f c s b L j t '' K j)) :
    PatchIsotopy Ω σ ρ K (deform f c s b L) where
  compact i := (hf.patches.patch i).compact
  convex i := (hf.patches.patch i).convex
  mapsTo := hf.sym.mapsTo
  injOn {t} ht i _ hx _ hy he :=
    zoom_injOn (hf.patches.patch i) ho (hf.mem i) (hm ht) hx hy
      ((hLp i t).injective ho (add_left_cancel he))
  disjoint ht := hd _ ht
  nice i := by
    have hp := hf.patches.patch i
    let q (z : ℝ × E) := (s z.1, z.2)
    have hq : ContDiff ℝ ∞ q := (hs.comp contDiff_fst).prodMk contDiff_snd
    let l := 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ K i)
    have ht : Tendsto (fun z => lineMap (c i) z.2 (s z.1)) l (𝓝ˢ (K i)) :=
      ((line_cd (c i)).comp hq).continuous.tendsto_nhdsSet
        (fun _ hz => hp.convex.lineMap_mem (hf.mem i) hz.2 (hm hz.1))
    have ht' : Tendsto Prod.fst l (𝓝ˢ (Icc 0 1)) :=
      continuous_fst.tendsto_nhdsSet (fun _ hz => hz.1)
    filter_upwards [ht.eventually hp.smooth, ht.eventually hp.preserves,
      ht.eventually (hf.sym.equivariant i), ht'.eventually (hb i)] with ⟨t, x⟩ h hp' he hb
    have hz := zoom_cd h
    refine ⟨(hb.comp (t, x) contDiffAt_fst).add
      (((hL i).comp contDiff_fst).contDiffAt.clm_apply
        (hz.comp (f := q) (t, x) hq.contDiffAt)), ?_, ?_⟩
    · have hd := (slice_cd hz).differentiableAt (by simp)
      have hfd := (((L i t).hasFDerivAt.comp x hd.hasFDerivAt).const_add (b i t)).fderiv
      change fderiv ℝ (deform f c s b L i t) x = _ at hfd
      rw [hfd, zoom_fderiv (h.differentiableAt (by simp))]
      exact (hLp i t).comp hp'
    · rw [deform, deform, hf.zoom_sym he, hLσ, hbσ, map_add]

end Chart

/-! ### First leg -/

def dilated (f : ι → E → E) (c : ι → E) (r : ℝ) (i) (x) :=
  r⁻¹ • f i (c i) + zoom (f i) (c i) r x

/-- Dilate out to far-separated patches via the path
`s⁻¹ • f(c + s • (x - c))`, from `s = 1` to small `s = r > 0`. -/
theorem Chart.dilate [FiniteDimensional ℝ E] (hf : Chart Ω σ ρ K f c)
    (ho : IsSymp Ω) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    Joined Ω σ ρ K f (dilated f c r) := by
  let s (t : ℝ) := lineMap 1 r t
  have hs : ContDiff ℝ ∞ s :=
    (contDiff_id.smul contDiff_const).add contDiff_const
  have hm : MapsTo s (Icc 0 1) (Ioc 0 1) :=
    (convex_Ioc _ _).mapsTo_lineMap ⟨zero_lt_one, le_rfl⟩ hr
  have hm' : MapsTo s (Icc 0 1) (Icc 0 1) := fun _ ht => Ioc_subset_Icc_self (hm ht)
  let b i t := (s t)⁻¹ • f i (c i)
  have hb i : ∀ᶠ t in 𝓝ˢ (Icc 0 1), ContDiffAt ℝ ∞ (b i) t :=
    eventually_nhdsSet_iff_forall.mpr fun _ ht =>
      (hs.continuous.continuousAt.eventually_ne (hm ht).1.ne').mono fun _ ht =>
        (hs.contDiffAt.inv ht).smul contDiffAt_const
  have hbσ i t : b (ρ i) t = σ (b i t) := by unfold b; rw [hf.center_eq, map_smul]
  have hp : PatchIsotopy Ω σ ρ K (fun i t => dilated f c (s t) i) := by
    refine hf.isotopy ho hs hm' hb hbσ (L := fun _ _ => 1)
      (fun _ => contDiff_const) (fun _ _ => preserves_one _) (fun _ _ _ => rfl)
      (fun t ht i j hij => disjoint_left.mpr ?_)
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    change dilated f c (s t) j y = dilated f c (s t) i x at he
    have h0 := (hm ht).1.ne'
    rw [dilated, dilated, zoom_shift h0, zoom_shift h0] at he
    exact disjoint_left.mp (hf.patches.disjoint hij)
      (mem_image_of_mem _ ((hf.patches.patch i).convex.lineMap_mem (hf.mem i) hx (hm' ht)))
      ⟨_, (hf.patches.patch j).convex.lineMap_mem (hf.mem j) hy (hm' ht),
        smul_right_injective _ (inv_ne_zero h0) he⟩
  have h0 : s 0 = 1 := AffineMap.lineMap_apply_zero ..
  have h1 : s 1 = r := AffineMap.lineMap_apply_one ..
  refine hp.joined (fun i => ?_) (fun i => by rw [h1])
  funext x
  rw [h0, dilated, zoom_shift one_ne_zero, AffineMap.lineMap_apply_one, inv_one, one_smul]

/-! ### Transport -/

theorem eventual_separation [Finite ι] (hc : ∀ i, IsCompact (K i))
    (b : ι → ℝ → E) (hb : ∀ i, Continuous (b i)) (hne : ∀ t, Injective fun i => b i t)
    (g : ι → ℝ → ℝ → E → E)
    (hg : ∀ i t x, ContinuousAt (fun z : ℝ × ℝ × E => g i z.1 z.2.1 z.2.2) (0, t, x)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, Pairwise fun i j =>
      Disjoint ((fun x => r⁻¹ • b i t + g i r t x) '' K i)
        ((fun x => r⁻¹ • b j t + g j r t x) '' K j) := by
  let F i r t x := b i t + r • g i r t x
  have hF i t x : ContinuousAt (fun z : ℝ × ℝ × E => F i z.1 z.2.1 z.2.2) (0, t, x) :=
    (((hb i).comp (continuous_fst.comp continuous_snd)).continuousAt).add
      (continuousAt_fst.smul (hg i t x))
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i j, i ≠ j →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ K i ×ˢ K j, F i r z.1 z.2.1 ≠ F j r z.1 z.2.2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun hij =>
        (isCompact_Icc.prod ((hc i).prod (hc j))).eventually_forall_of_forall_eventually ?_
    rintro ⟨t, x, y⟩ -
    have hl := (hF i t x).comp (x := (0, t, x, y))
      (continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk continuousAt_snd.snd.fst))
    have hr := (hF j t y).comp (x := (0, t, x, y))
      (continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk continuousAt_snd.snd.snd))
    exact (hl.prodMk hr).eventually (isOpen_ne_fun continuous_fst continuous_snd |>.eventually_mem
      (show F i 0 t x ≠ F j 0 t y by
        simpa only [F, zero_smul, add_zero] using (hne t).ne hij))
  filter_upwards [eventually_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds]
    with r hr h t ht i j hij
  refine disjoint_left.mpr ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have he := congrArg (r • ·) he.symm
  have h0 := (show 0 < r from hr).ne'
  simp only [smul_add, smul_inv_smul₀ h0] at he
  exact h i j hij (t, x, y) ⟨ht, hx, hy⟩ he

variable [FiniteDimensional ℝ E] [Finite ι]

/-- From the dilated patches, move centers via the straight paths
from `f(c)` to `m` scaled by `r⁻¹`. Concurrently run the zoom parameter
from `r` to zero (linearization), and undo the linear parts.
By compactness the patches stay apart, provided `r` was small enough. -/
theorem Chart.transport (hf : Chart Ω σ ρ K f c)
    (ho : IsSymp Ω) (hσ : Preserves Ω Ω σ)
    (hi : Involutive σ) (hρ : Involutive ρ)
    {m : ι → E} (hm : ∀ i, m (ρ i) = σ (m i))
    (hne : ∀ t : ℝ, Injective fun i => lineMap (f i (c i)) (m i) t) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Joined Ω σ ρ K f (fun i x => r⁻¹ • m i + (x - c i)) := by
  -- Paths to undo the linear parts.
  let A i := fderiv ℝ (f i) (c i)
  have ha i : Preserves Ω Ω (A i) := (hf.patches.patch i).preserves_at (hf.mem i)
  have hv i := (ha i).isInvertible ho
  have he i x : (A (ρ i)).inverse (σ x) = σ ((A i).inverse x) := by
    have he y : A (ρ i) (σ y) = σ (A i y) := hf.center_deriv i y
    apply (hv (ρ i)).injective
    rw [(hv _).self_apply_inverse, he, (hv _).self_apply_inverse]
  obtain ⟨L, hL, hLp, hL0, hL1, hLσ⟩ :=
    equiv_paths ho hσ hi hρ (fun i => (ha i).inverse (hv i)) he
  -- Blow-up parameter `s`, undilated center `b`.
  let s (r t : ℝ) := (1 - t) * r
  have hs r : ContDiff ℝ ∞ (s r) :=
    (contDiff_const.sub contDiff_id).mul contDiff_const
  let b i (t : ℝ) := lineMap (f i (c i)) (m i) t
  have hb i : ContDiff ℝ ∞ (b i) :=
    (contDiff_id.smul contDiff_const).add contDiff_const
  have hbσ i t : b (ρ i) t = σ (b i t) := by
    unfold b
    rw [map_line, hm, hf.center_eq]
  let g i r t x := L i t (zoom (f i) (c i) (s r t) x)
  have hg i t x :
      ContinuousAt (fun z : ℝ × ℝ × E => g i z.1 z.2.1 z.2.2) (0, t, x) := by
    have hz : ContinuousAt (uncurry (zoom (f i) (c i))) (s 0 t, x) := by
      rw [show s 0 t = 0 from mul_zero _]
      exact (zoom_cd_zero ((hf.patches.patch i).contDiffAt (hf.mem i))).continuousAt
    have hq : ContinuousAt (fun z : ℝ × ℝ × E => (s z.1 z.2.1, z.2.2)) (0, t, x) :=
      ((continuousAt_const.sub continuousAt_snd.fst).mul continuousAt_fst).prodMk
        continuousAt_snd.snd
    exact ((hL i).continuous.continuousAt.comp continuousAt_snd.fst).clm_apply
      (hz.comp (x := (0, t, x)) (f := fun z : ℝ × ℝ × E => (s z.1 z.2.1, z.2.2)) hq)
  have hd := eventual_separation (fun i => (hf.patches.patch i).compact)
    b (fun i => (hb i).continuous) hne g hg
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one), hd] with r hr hd
  have hsm : MapsTo (s r) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨mul_nonneg (sub_nonneg.mpr ht.2) hr.1.le,
      (mul_le_of_le_one_left hr.1.le (sub_le_self 1 ht.1)).trans hr.2⟩
  have hp := hf.isotopy ho (hs r) hsm (b := fun i t => r⁻¹ • b i t)
    (fun i => Eventually.of_forall fun _ => contDiffAt_const.smul (hb i).contDiffAt)
    (fun i t => by rw [map_smul, hbσ]) hL hLp hLσ hd
  refine (hf.dilate ho hr).trans (hp.joined (fun i => ?_) (fun i => ?_))
  · funext x
    simp only [deform, hL0, b, s, AffineMap.lineMap_apply_zero, sub_zero, one_mul]
    rfl
  · funext x
    simp only [deform, hL1, b, s, AffineMap.lineMap_apply_one,
      sub_self, zero_mul, zoom_zero]
    rw [show fderiv ℝ (f i) (c i) = A i from rfl, (hv i).inverse_apply_self]

theorem join_charts
    (hf : Chart Ω σ ρ K f c) (hg : Chart Ω σ ρ K g c)
    (ho : IsSymp Ω) (hσ : Preserves Ω Ω σ)
    (hi : Involutive σ) (hρ : Involutive ρ) :
    Joined Ω σ ρ K f g := by
  obtain ⟨m, hm, h⟩ := exists_common_center ho hσ hi
    (fun u : Bool => if u then fun i => g i (c i) else fun i => f i (c i))
    (ρ := ρ)
    (by rintro (_|_); exact hf.center_eq; exact hg.center_eq)
    (by rintro (_|_); exact hf.distinct; exact hg.distinct)
  obtain ⟨_, hf, hg⟩ := ((hf.transport ho hσ hi hρ hm (h false)).and
    (hg.transport ho hσ hi hρ hm (h true))).exists
  exact hf.trans hg.symm

theorem join_nonempty
    (ho : IsSymp Ω) (hσ : Preserves Ω Ω σ)
    (hi : Involutive σ) (hρ : Involutive ρ)
    (hne : ∀ i, (K i).Nonempty)
    (hf : Patches Ω K f) (hg : Patches Ω K g)
    (hfσ : PatchesSym σ ρ K f) (hgσ : PatchesSym σ ρ K g) :
    Joined Ω σ ρ K f g := by
  choose y hy using hne
  let c i := (1 / 2 : ℝ) • y i + (1 / 2 : ℝ) • σ (y (ρ i))
  have hc i : c i ∈ K i := by
    have h := hfσ.mapsTo (ρ i) (hy (ρ i))
    rw [hρ] at h
    exact (hf.patch i).convex (hy i) h (by norm_num) (by norm_num) (by norm_num)
  have he i : c (ρ i) = σ (c i) := by
    unfold c
    rw [hρ, map_add, map_smul, map_smul, hi, add_comm]
  exact join_charts ⟨hf, hfσ, hc, he⟩ ⟨hg, hgσ, hc, he⟩ ho hσ hi hρ

/-! ### Conclusion -/

variable {S : Set (E → E)}

/-- Restrict the joining theorem to the nonempty patches. -/
theorem approx_interior
    (ca : ApproxContext Ω S σ ρ)
    (hf : Patches Ω K f) (hg : Patches Ω K g)
    (hfσ : PatchesSym σ ρ K f) (hgσ : PatchesSym σ ρ K g) :
    ∃ W : ℕ → E → E, (∀ n, W n ∈ S) ∧
      ∀ i, CConvOn ∞ atTop (interior (K i)) (fun n => W n ∘ f i) (g i) := by
  let J := {i // (K i).Nonempty}
  let r (j : J) : J := ⟨ρ j.val, j.property.elim (fun _ hy => ⟨_, hfσ.mapsTo _ hy⟩)⟩
  have ca' : ApproxContext Ω S σ r :=
    ⟨ca.symp, ca.preserves, ca.involutive, fun j => Subtype.ext (ca.involutive' j.val),
      ca.closed, ca.one, ca.generates⟩
  have h : Joined Ω σ r (fun j => K j.val) (fun j => f j.val) (fun j => g j.val) :=
    join_nonempty ca.symp ca.preserves ca.involutive ca'.involutive' (fun j => j.property)
      ⟨fun _ => hf.patch _, fun _ _ h => hf.disjoint (Subtype.val_injective.ne h)⟩
      ⟨fun _ => hg.patch _, fun _ _ h => hg.disjoint (Subtype.val_injective.ne h)⟩
      ⟨fun _ => hfσ.mapsTo _, fun _ => hfσ.equivariant _⟩
      ⟨fun _ => hgσ.mapsTo _, fun _ => hgσ.equivariant _⟩
  obtain ⟨W, hw, h⟩ := h.approx ca'
  exact ⟨W, hw, fun i x hx => h ⟨i, x, interior_subset hx⟩ x hx⟩

theorem approx
    (ca : ApproxContext Ω S σ ρ)
    (hf : Patches Ω K f) (hg : Patches Ω K g)
    (hfσ : PatchesSym σ ρ K f) (hgσ : PatchesSym σ ρ K g) :
    ∃ W : ℕ → E → E, (∀ n, W n ∈ S) ∧
      ∀ i, CConvOn ∞ atTop (K i) (fun n => W n ∘ f i) (g i) := by
  have hc i := (hf.patch i).compact
  let L δ := symThickening σ ρ δ K
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), Patches Ω (L δ) f ∧ Patches Ω (L δ) g ∧
      PatchesSym σ ρ (L δ) f ∧ PatchesSym σ ρ (L δ) g :=
    (hf.eventually_symThickening ca.symp σ ρ).and
      ((hg.eventually_symThickening ca.symp σ ρ).and
        ((hfσ.eventually_symThickening ca.involutive ca.involutive' hc).and
          (hgσ.eventually_symThickening ca.involutive ca.involutive' hc)))
  obtain ⟨δ, hδ, h₁, h₂, h₃, h₄⟩ :=
    ((eventually_mem_nhdsWithin (s := Ioi 0)).and (he.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨W, hw, h⟩ := approx_interior ca h₁ h₂ h₃ h₄
  exact ⟨W, hw, fun i => (h i).mono (subset_interior_iff_mem_nhdsSet.mpr
    (symThickening_mem_nhdsSet hfσ.mapsTo hδ i))⟩

end Join

/-- Equivariant patch approximation (see `ApproxDefs`). -/
public theorem equivApprox : EquivApprox where
  approx hΩ hσ hi hρ hS hid hgen := Join.approx ⟨hΩ, hσ, hi, hρ, hS, hid, hgen⟩

end OAI.MathematicalPhysics.NewtonianGravity.Symp
