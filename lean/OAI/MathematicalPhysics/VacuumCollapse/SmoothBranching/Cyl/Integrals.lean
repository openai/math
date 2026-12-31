module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Cylinder integration and periodization

`cInt` uses the invariant measure `|x|⁻ⁿ dx`. `pInt` collects the first
period of spotted integrals. We give their basic algebra, integration by
parts, and especially the pairing for twisted fields: periodizing one
factor corresponds to switching from `cInt` to `pInt`. Periodization
(`twistSum`) intertwines local linear operators commuting with the
translation (translation=dilation here). This supports duality and
density arguments on exact periods; see the C-method cylinder tools
in manuscript Zb.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set MeasureTheory
open scoped Topology _root_.ContDiff FastInstances

variable {n : ℕ} {x : V n} {E F G : Type*} {k : ℕ∞ω} {p : ℕ} {z : Circle} {ι : Type*}

/-! ## Admissible integrands -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : V n → E} {v : V n → F} {a : V n → ℝ}

/-- Continuous compactly supported cylinder field. -/
structure CCpt (f : V n → E) : Prop where
  annular : Annular f
  isCd : IsCd 0 f

theorem IsCd.down (hf : IsCd k f) : IsCd 0 f := hf.of_le (by simp)

theorem Annular.ccpt (hf : Annular f) (h : IsCd k f) : CCpt f :=
  ⟨hf, h.down⟩

theorem Mask.ccpt (ha : Mask a) : CCpt a :=
  ha.annular.ccpt ha.isCd

protected theorem IsCd.norm (hf : IsCd k f) : IsCd 0 (fun x => ‖f x‖) :=
  isCd_zero_iff.mpr ⟨by rw [hf.at_zero, norm_zero], fun _ hx => (hf.continuousAt hx).norm⟩

theorem IsCd.off_smul (hf : IsCd k f) (ha : ∀ x, x ≠ 0 → ContDiffAt ℝ k a x) :
    IsCd k (a • f) :=
  ⟨show a 0 • f 0 = 0 by rw [hf.at_zero, smul_zero],
    fun hx => (ha _ hx).smul (hf.contDiffAt hx)⟩

theorem Annular.smul_right (hf : Annular f) (b : V n → ℝ) : Annular (b • f) :=
  hf.of_vanish fun x hx => show b x • f x = 0 by rw [hx, smul_zero]

theorem Annular.bilin_left (B : E →L[ℝ] F →L[ℝ] G) (hf : Annular f) (v : V n → F) :
    Annular (fun x => B (f x) (v x)) :=
  hf.of_vanish fun _ hx => by rw [hx, map_zero]; rfl

theorem Annular.bilin_right (B : E →L[ℝ] F →L[ℝ] G) (f : V n → E) (hv : Annular v) :
    Annular (fun x => B (f x) (v x)) :=
  hv.of_vanish fun _ hx => by rw [hx, map_zero]

namespace CCpt

theorem continuous (hf : CCpt f) : Continuous f :=
  (hf.annular.contDiff hf.isCd).continuous

theorem integrable (hf : CCpt f) : Integrable f :=
  hf.continuous.integrable_of_hasCompactSupport hf.annular.compact

protected theorem zero : CCpt (0 : V n → E) := ⟨.zero, .zero⟩

protected theorem add (hf : CCpt f) (hg : CCpt g) : CCpt (f + g) :=
  ⟨hf.annular.add hg.annular, hf.isCd.add hg.isCd⟩

protected theorem sum {u : ι → V n → E} {t : Finset ι}
    (h : ∀ i ∈ t, CCpt (u i)) : CCpt (∑ i ∈ t, u i) :=
  Finset.sum_induction _ _ (fun _ _ => CCpt.add) .zero h

protected theorem recenter (hf : CCpt f) (j : ℤ) : CCpt (recenter j f) :=
  ⟨hf.annular.recenter _, hf.isCd.recenter _⟩

protected theorem norm (hf : CCpt f) : CCpt (fun x => ‖f x‖) :=
  ⟨hf.annular.of_vanish (by intro x hx; rw [hx, norm_zero]), hf.isCd.norm⟩

theorem bilin_left (B : E →L[ℝ] F →L[ℝ] G) (hf : CCpt f) (hv : IsCd k v) :
    CCpt (fun x => B (f x) (v x)) :=
  ⟨hf.annular.bilin_left B v, hf.isCd.bilinear B hv.down⟩

theorem bilin_right (B : E →L[ℝ] F →L[ℝ] G) (hf : IsCd k f) (hv : CCpt v) :
    CCpt (fun x => B (f x) (v x)) :=
  ⟨hv.annular.bilin_right B f, hf.down.bilinear B hv.isCd⟩

protected theorem smul (ha : CCpt a) (hf : IsCd k f) : CCpt (a • f) :=
  ⟨ha.annular.smul_left _, ha.isCd.smul hf.down⟩

theorem off_smul (hf : CCpt f) (ha : ∀ x, x ≠ 0 → ContDiffAt ℝ 0 a x) :
    CCpt (a • f) :=
  ⟨hf.annular.smul_right _, hf.isCd.off_smul ha⟩

theorem dens (hf : CCpt f) : CCpt (fun x => cylDens x • f x) :=
  hf.off_smul fun _ => contDiffAt_cylDens

end CCpt

/-! ## Full integration -/

theorem cylDens_nonneg (x : V n) : 0 ≤ cylDens x :=
  inv_nonneg.mpr (pow_nonneg (rad_nonneg x) _)

theorem cInt_zero : cInt (0 : V n → E) = 0 := by simp [cInt]

theorem cInt_add (hf : CCpt f) (hg : CCpt g) : cInt (f + g) = cInt f + cInt g := by
  simp only [cInt, Pi.add_apply, smul_add]
  exact integral_add hf.dens.integrable hg.dens.integrable

theorem cInt_sub (hf : CCpt f) (hg : CCpt g) : cInt (f - g) = cInt f - cInt g := by
  simp only [cInt, Pi.sub_apply, smul_sub]
  exact integral_sub hf.dens.integrable hg.dens.integrable

theorem cInt_sum {u : ι → V n → E} {t : Finset ι}
    (h : ∀ i ∈ t, CCpt (u i)) :
    cInt (∑ i ∈ t, u i) = ∑ i ∈ t, cInt (u i) := by
  simp only [cInt, Finset.sum_apply, Finset.smul_sum]
  exact integral_finsetSum _ fun i hi => (h i hi).dens.integrable

theorem cInt_smul (r : ℝ) (f : V n → E) : cInt (r • f) = r • cInt f := by
  simp only [cInt, Pi.smul_apply, smul_comm (cylDens _) r, integral_smul]

theorem cInt_neg (f : V n → E) : cInt (-f) = -cInt f := by simpa using cInt_smul (-1) f

theorem cInt_map [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F) (hf : CCpt f) :
    cInt (L ∘ f) = L (cInt f) := by
  simpa only [cInt, Function.comp_apply, map_smul] using L.integral_comp_comm hf.dens.integrable

theorem cInt_nonneg (h : 0 ≤ a) : 0 ≤ cInt a :=
  integral_nonneg fun x => mul_nonneg (cylDens_nonneg x) (h x)

theorem cInt_pos (ha : CCpt a) (h : 0 ≤ a) (hx : a x ≠ 0) : 0 < cInt a := by
  have h₀ : x ≠ 0 := by rintro rfl; exact hx ha.isCd.at_zero
  exact integral_pos_of_integrable_nonneg_nonzero ha.dens.continuous ha.dens.integrable
    (fun y => mul_nonneg (cylDens_nonneg y) (h y))
    (mul_ne_zero (cylDens_pos h₀).ne' hx)

theorem cInt_mono {b : V n → ℝ} (ha : CCpt a) (hb : CCpt b) (h : a ≤ b) :
    cInt a ≤ cInt b :=
  integral_mono ha.dens.integrable hb.dens.integrable fun x =>
    mul_le_mul_of_nonneg_left (h x) (cylDens_nonneg x)

theorem norm_cInt_le (f : V n → E) : ‖cInt f‖ ≤ cInt (fun x => ‖f x‖) := by
  unfold cInt
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  exact .of_forall fun x => by
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cylDens_nonneg _), smul_eq_mul]

theorem cInt_dilate {r : ℝ} (hr : 0 < r) (f : V n → E) :
    cInt (fun x => f (r • x)) = cInt f := by
  have hh := Measure.integral_comp_smul_of_nonneg volume
    (fun x => cylDens x • f x) r (hR := hr.le)
  have hn : Module.finrank ℝ (V n) = n := by simp [V]
  have h (x : V n) : cylDens (r • x) = (r ^ n)⁻¹ * cylDens x := by
    rw [cylDens, cylDens, rad_smul, abs_of_pos hr, mul_pow, mul_inv]
  simp only [h, mul_smul, integral_smul, hn] at hh
  exact smul_right_injective E (inv_ne_zero (pow_ne_zero _ hr.ne')) hh

theorem cInt_recenter (j : ℤ) (f : V n → E) : cInt (recenter j f) = cInt f :=
  cInt_dilate (show 0 < (2 : ℝ)^j by positivity) f

end

/-! ## Period partition -/

def spotSq (j : ℤ) (x : V n) : ℝ := spotMask (dy (-j) x) ^ 2

/-- Taking the first `p` tiles gives an annular partition mask for period `p`. -/
def periodTile (p : ℕ) : V n → ℝ :=
  ∑ j ∈ Finset.Ico (0 : ℤ) p, spotSq j

theorem spotSq_def (j : ℤ) :
    spotSq (n := n) j = recenter (-j) (spotMask (n := n) • spotMask (n := n)) :=
  funext fun _ => sq _

theorem annular_spotSq (j : ℤ) : Annular (spotSq (n := n) j) := by
  rw [spotSq_def]
  exact (mask_spotMask.annular.smul_left _).recenter _

theorem isCd_spotSq (j : ℤ) : IsCd ∞ (spotSq (n := n) j) := by
  rw [spotSq_def]
  exact (mask_spotMask.isCd.smul mask_spotMask.isCd).recenter _

theorem ccpt_spotSq (j : ℤ) : CCpt (spotSq (n := n) j) :=
  (annular_spotSq j).ccpt (isCd_spotSq j)

theorem annular_periodTile (p : ℕ) : Annular (periodTile (n := n) p) :=
  Annular.sum fun j _ => annular_spotSq j

theorem isCd_periodTile (p : ℕ) : IsCd ∞ (periodTile (n := n) p) :=
  IsCd.sum fun j _ => isCd_spotSq j

theorem ccpt_periodTile (p : ℕ) : CCpt (periodTile (n := n) p) :=
  (annular_periodTile p).ccpt (isCd_periodTile p)

theorem periodTile_nonneg (p : ℕ) (x : V n) : 0 ≤ periodTile p x := by
  rw [periodTile, Finset.sum_apply]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private def blocks {d : ℤ} (hd : 0 < d) : (ℤ × Finset.Ico 0 d) ≃ ℤ where
  toFun a := a.2 + a.1 * d
  invFun j :=
    (j / d, ⟨j % d, Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩⟩)
  left_inv := by
    rintro ⟨m, j, hj⟩
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
    apply Prod.ext
    · exact (Int.add_mul_ediv_right j m hd.ne').trans
        (by rw [Int.ediv_eq_zero_of_lt hj₁ hj₂, zero_add])
    · exact Subtype.ext ((Int.add_mul_emod_self_right j m d).trans (Int.emod_eq_of_lt hj₁ hj₂))
  right_inv j := show j % d + j / d * d = _ by rw [mul_comm, Int.emod_add_mul_ediv]

private theorem step_inj (hp : 0 < p) : Function.Injective (fun m : ℤ => m * p) :=
  fun _ _ => mul_right_cancel₀ (Int.natCast_pos.mpr hp).ne'

theorem Annular.finite_p [Zero E] {f : V n → E} (hf : Annular f)
    (hp : 0 < p) (x : V n) :
    {m : ℤ | f (dy (-(m*p)) x) ≠ 0}.Finite :=
  (hf.finite x).preimage (step_inj hp).injOn

/-- Group the spot partition by periods. -/
theorem periodTile_partition (hp : 0 < p) (hx : x ≠ 0) :
    ∑ᶠ m : ℤ, periodTile p (dy (-(m*p)) x) = 1 := by
  let u := fun j : ℤ => spotMask (dy (-j) x) ^ 2
  let s := Finset.Ico (0 : ℤ) p
  let e := blocks (Int.natCast_pos.mpr hp)
  have hu : Function.HasFiniteSupport u :=
    (mask_spotMask.annular.finite x).subset fun _ hj he =>
      hj (by simp only [u, he, sq, zero_mul])
  have hs : Summable (u ∘ e) := e.summable_iff.mpr (summable_of_hasFiniteSupport hu)
  have ht : Function.HasFiniteSupport (fun m : ℤ => periodTile p (dy (-(m*p)) x)) :=
    (annular_periodTile p).finite_p hp x
  calc
    _ = ∑' m : ℤ, periodTile p (dy (-(m*p)) x) := (tsum_eq_finsum ht).symm
    _ = ∑' m : ℤ, ∑' j : s, u (e (m, j)) := by
      refine tsum_congr fun m => ?_
      rw [periodTile, Finset.sum_apply, ← Finset.sum_attach, tsum_fintype]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [spotSq, ← dy_add, ← neg_add]
      rfl
    _ = ∑' a, u (e a) := hs.tsum_prod.symm
    _ = ∑' j, u j := e.tsum_eq u
    _ = 1 := (tsum_eq_finsum hu).trans (spot_partition hx)

theorem periodTile_partition' (hp : 0 < p) (hx : x ≠ 0) :
    ∑ᶠ m : ℤ, periodTile p (dy (m*p) x) = 1 := by
  rw [← finsum_comp_equiv (Equiv.neg ℤ)]
  change ∑ᶠ m : ℤ, periodTile p (dy (-m*p) x) = 1
  simp only [neg_mul]
  exact periodTile_partition hp hx

/-! ## Per-period integration -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : V n → E} {a : V n → ℝ}

theorem pInt_def (p : ℕ) (f : V n → E) :
    pInt p f = ∑ j ∈ Finset.Ico (0 : ℤ) p, cInt (spotSq (n := n) j • f) := rfl

theorem pInt_tile (p : ℕ) (hf : IsCd k f) :
    pInt p f = cInt (periodTile (n := n) p • f) := by
  rw [pInt_def, periodTile, Finset.sum_smul, cInt_sum]
  exact fun j _ => (ccpt_spotSq j).smul hf

theorem pInt_zero (p : ℕ) : pInt p (0 : V n → E) = 0 := by
  simp [pInt_def, cInt_zero]

theorem pInt_add (p : ℕ) (hf : IsCd 0 f) (hg : IsCd 0 g) :
    pInt p (f + g) = pInt p f + pInt p g := by
  rw [pInt_tile p (hf.add hg), pInt_tile p hf, pInt_tile p hg, smul_add]
  exact cInt_add ((ccpt_periodTile p).smul hf) ((ccpt_periodTile p).smul hg)

theorem pInt_sum (p : ℕ) {u : ι → V n → E} {t : Finset ι}
    (h : ∀ i ∈ t, IsCd 0 (u i)) :
    pInt p (∑ i ∈ t, u i) = ∑ i ∈ t, pInt p (u i) := by
  rw [pInt_tile p (IsCd.sum h), Finset.smul_sum,
    cInt_sum (fun i hi => (ccpt_periodTile p).smul (h i hi))]
  exact Finset.sum_congr rfl fun i hi => (pInt_tile p (h i hi)).symm

theorem pInt_smul (p : ℕ) (r : ℝ) (f : V n → E) :
    pInt p (r • f) = r • pInt p f := by
  rw [pInt_def, pInt_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_comm _ r, cInt_smul]

theorem pInt_neg (p : ℕ) (f : V n → E) :
    pInt p (-f) = -pInt p f := by simpa using pInt_smul p (-1) f

theorem pInt_map [CompleteSpace E] [CompleteSpace F] (p : ℕ)
    (L : E →L[ℝ] F) (hf : IsCd k f) :
    pInt p (L ∘ f) = L (pInt p f) := by
  rw [pInt_tile _ (hf.clm_comp L), pInt_tile _ hf, ← cInt_map L ((ccpt_periodTile p).smul hf)]
  exact congrArg cInt (funext fun _ => (map_smul _ _ _).symm)

theorem pInt_nonneg (p : ℕ) (h : 0 ≤ a) : 0 ≤ pInt p a :=
  Finset.sum_nonneg fun _ _ => cInt_nonneg fun x => mul_nonneg (sq_nonneg _) (h x)

theorem pInt_pos (hp : 0 < p) (he : Echo p a)
    (ha : IsCd k a) (h : 0 ≤ a) (hx : a x ≠ 0) :
    0 < pInt p a := by
  have hx₀ : x ≠ 0 := by rintro rfl; exact hx ha.at_zero
  obtain ⟨m, hm⟩ : ∃ m : ℤ, periodTile p (dy (m*p) x) ≠ 0 := by
    by_contra! hh
    have h' := periodTile_partition' hp hx₀
    simp [hh] at h'
  have hy : a (dy (m*p) x) ≠ 0 := by rwa [he.int_mul]
  rw [pInt_tile p ha]
  exact cInt_pos ((ccpt_periodTile p).smul ha)
    (fun y => mul_nonneg (periodTile_nonneg ..) (h y)) (mul_ne_zero hm hy)

theorem pInt_mono {b : V n → ℝ} (p : ℕ) (ha : IsCd 0 a) (hb : IsCd 0 b) (h : a ≤ b) :
    pInt p a ≤ pInt p b := by
  rw [pInt_tile p ha, pInt_tile p hb]
  exact cInt_mono ((ccpt_periodTile p).smul ha) ((ccpt_periodTile p).smul hb)
    fun x => mul_le_mul_of_nonneg_left (h x) (periodTile_nonneg ..)

/-- Unfold the integral of a periodized function by moving the period partition. -/
theorem pInt_unfold (hp : 0 < p) (hf : CCpt f) (hg : IsCd k g)
    (he : ∀ y : V n, g y = ∑ᶠ m : ℤ, f (dy (-(m*p)) y)) :
    pInt p g = cInt f := by
  let b := periodTile (n := n) p
  have hb : CCpt b := ccpt_periodTile p
  obtain ⟨s, hs⟩ := hf.annular.overlaps hb.annular.compact hb.annular.off_zero
  let t := s.preimage (fun m : ℤ => m * p) (step_inj hp).injOn
  have ht (m : ℤ) (y : V n) (hy : b y ≠ 0) (hf' : f (dy (-(m*p)) y) ≠ 0) : m ∈ t :=
    Finset.mem_preimage.mpr (hs _ _ (subset_tsupport b hy) hf')
  -- Localized pieces common to the two decompositions. The finite set of possible
  -- indices `t` comes from overlap of the tile with translated support.
  let w (m : ℤ) := b • recenter (-(m*p)) f
  have hw (m) : CCpt (w m) := hb.smul (hf.isCd.recenter _)
  have hleft : b • g = ∑ m ∈ t, w m := by
    funext y
    rw [Finset.sum_apply]
    change b y • g y = ∑ m ∈ t, b y • f (dy (-(m*p)) y)
    rw [← Finset.smul_sum, he]
    by_cases hy : b y = 0
    · rw [hy, zero_smul, zero_smul]
    rw [finsum_eq_sum_of_support_subset _ (fun m => ht m y hy)]
  have hright : f = ∑ m ∈ t, recenter (m*p) (w m) := by
    funext y
    rw [Finset.sum_apply]
    change f y = ∑ m ∈ t, b (dy (m*p) y) • f (dy (-(m*p)) (dy (m*p) y))
    simp only [dy_neg_dy, ← Finset.sum_smul]
    by_cases hy : f y = 0
    · rw [hy, smul_zero]
    have hy₀ : y ≠ 0 := by rintro rfl; exact hy hf.isCd.at_zero
    have hs' : Function.support (fun m : ℤ => b (dy (m*p) y)) ⊆ ↑t :=
      fun m hm => ht m _ hm (by rwa [dy_neg_dy])
    rw [← finsum_eq_sum_of_support_subset _ hs', periodTile_partition' hp hy₀, one_smul]
  rw [pInt_tile _ hg, hleft, hright,
    cInt_sum (fun m _ => hw m), cInt_sum (fun m _ => (hw m).recenter _)]
  exact Finset.sum_congr rfl fun _ _ => (cInt_recenter ..).symm

end

/-! ## Twisted periodization -/

section

variable [AddCommGroup E] [Module ℝ E]

/-- Arbitrary algebraic summation extending `finsum` on finite support. -/
theorem exists_linFinsum :
    ∃ L : (ι → E) →ₗ[ℝ] E, ∀ u : ι → E, Function.HasFiniteSupport u → L u = ∑ᶠ i, u i := by
  let J : (ι →₀ E) →ₗ[ℝ] (ι → E) := Finsupp.lcoeFun
  obtain ⟨P, hP⟩ := J.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ h => Finsupp.ext (congrFun h)))
  let S : (ι →₀ E) →ₗ[ℝ] E := Finsupp.lsum ℝ (fun _ => LinearMap.id)
  refine ⟨S.comp P, fun u hu => ?_⟩
  let w := Finsupp.ofSupportFinite u hu
  have hw : P u = w := LinearMap.congr_fun hP w
  rw [LinearMap.comp_apply, hw]
  change (Finsupp.lsum ℝ (fun _ => LinearMap.id) : (ι →₀ E) →ₗ[ℝ] E) w = _
  rw [Finsupp.lsum_apply]
  exact (finsum_eq_sum_of_support_subset u
    (fun i hi => show i ∈ w.support from Finsupp.mem_support_iff.mpr hi)).symm

def linFinsum : (ι → E) →ₗ[ℝ] E :=
  exists_linFinsum.choose

theorem linFinsum_eq {u : ι → E} (hu : Function.HasFiniteSupport u) :
    linFinsum u = ∑ᶠ i, u i :=
  exists_linFinsum.choose_spec u hu

theorem linFinsum_on {u : ι → E} {t : Finset ι} (h : Function.support u ⊆ ↑t) :
    linFinsum u = ∑ i ∈ t, u i := by
  rw [linFinsum_eq (t.finite_toSet.subset h), finsum_eq_sum_of_support_subset _ h]

/-- Translate by `m` periods and turn the two sheets. -/
def twShift (p : ℕ) (z : Circle) (m : ℤ) :
    (Fin 2 → V n → E) →ₗ[ℝ] (Fin 2 → V n → E) where
  toFun u i := recenter (-(m*p)) (cscale (z ^ m : Circle) u i)
  map_add' _ _ := by funext; simp only [map_add, Pi.add_apply]
  map_smul' _ _ := by funext; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

/-- Twisted periodization, arbitrarily extended as a linear map by algebraic
summation. Used when the pointwise sums are finite, especially on annular
input with `p>0`. -/
def twistSum (p : ℕ) (z : Circle) :
    (Fin 2 → V n → E) →ₗ[ℝ] (Fin 2 → V n → E) where
  toFun u i x := linFinsum (fun m : ℤ => twShift p z m u i x)
  map_add' _ _ := by
    funext
    simp only [map_add, Pi.add_apply]
    exact map_add linFinsum _ _
  map_smul' _ _ := by
    funext
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    exact map_smul linFinsum _ _

variable {u : Fin 2 → V n → E}

theorem twShift_def (p : ℕ) (z : Circle) (m : ℤ) (u : Fin 2 → V n → E) (i : Fin 2) :
    twShift p z m u i = recenter (-(m*p)) (cscale (z ^ m : Circle) u i) := rfl

theorem twistSum_def (p : ℕ) (z : Circle) (u : Fin 2 → V n → E) (i : Fin 2) (x : V n) :
    twistSum p z u i x = linFinsum (fun m => twShift p z m u i x) := rfl

attribute [irreducible] twShift twistSum

theorem twShift_eval (p : ℕ) (z : Circle) (m : ℤ) (u : Fin 2 → V n → E) (x : V n) :
    (fun i => twShift p z m u i x) =
      cscale (z ^ m : Circle) (fun i => u i (dy (-(m*p)) x)) :=
  funext fun i => by rw [twShift_def, recenter_apply, cscale_eval]

theorem twShift_cscale (p : ℕ) (z : Circle) (m : ℤ) (a : ℂ) (u : Fin 2 → V n → E) :
    twShift p z m (cscale a u) = cscale a (twShift p z m u) := by
  funext i
  rw [twShift_def, ← cscale_mul, mul_comm _ a, cscale_mul, map_cscale]
  simp only [← twShift_def]

theorem twShift_recenter (p : ℕ) (z : Circle) (m j : ℤ) (u : Fin 2 → V n → E) (i : Fin 2) :
    twShift p z m (fun i => recenter j (u i)) i = recenter j (twShift p z m u i) := by
  rw [twShift_def, ← map_cscale, twShift_def, ← recenter_add, ← recenter_add, add_comm]

theorem twShift_add (p : ℕ) (z : Circle) (a b : ℤ) (u : Fin 2 → V n → E) :
    twShift p z (a + b) u = twShift p z a (twShift p z b u) := by
  funext i
  rw [twShift_def, twShift_def, ← twShift_cscale, twShift_def, add_mul,
    neg_add, zpow_add, mul_comm (z ^ a), Circle.coe_mul, cscale_mul, recenter_add]

theorem Twists.fixed (h : Twists p z u) (m : ℤ) : twShift p z m u = u :=
  funext fun i => by rw [twShift_def, ← h.int_mul m i, recenter_neg_recenter]

theorem twists_iff_fixed : Twists p z u ↔ twShift p z 1 u = u := by
  refine ⟨fun h => h.fixed _, fun he i => ?_⟩
  have hi := congrFun he.symm i
  rw [twShift_def, one_mul, zpow_one] at hi
  rw [hi, recenter_recenter_neg]

theorem twistSum_recenter (p : ℕ) (z : Circle) (j : ℤ) (u : Fin 2 → V n → E) (i : Fin 2) :
    twistSum p z (fun i => recenter j (u i)) i = recenter j (twistSum p z u i) := by
  funext x
  simp only [recenter_apply, twistSum_def, twShift_recenter]

theorem twistSum_cscale (p : ℕ) (z : Circle) (a : ℂ) (u : Fin 2 → V n → E) :
    twistSum p z (cscale a u) = cscale a (twistSum p z u) := by
  funext i x
  let v (j : Fin 2) (m : ℤ) := twShift p z m u j x
  have h (m : ℤ) : twShift p z m (cscale a u) i x = cscale a v i m := by
    rw [twShift_cscale, cscale_eval, cscale_eval]
  rw [cscale_eval]
  simp only [twistSum_def, h]
  exact map_cscale linFinsum a v i

theorem twShift_twistSum (p : ℕ) (z : Circle) (a : ℤ) (u : Fin 2 → V n → E) :
    twShift p z a (twistSum p z u) = twistSum p z (twShift p z a u) := by
  funext i
  rw [twShift_def, ← twistSum_cscale, ← twistSum_recenter]
  simp only [← twShift_def]

private theorem twShift_vanish (z : Circle) {m : ℤ}
    (h : ∀ i, u i (dy (-(m*p)) x) = 0) (i : Fin 2) :
    twShift p z m u i x = 0 := by
  rw [twShift_def, recenter_apply, cscale_eval,
    show (fun i => u i (dy (-(m*p)) x)) = 0 from funext h, map_zero]
  rfl

theorem twistSum_on (z : Circle) {t : Finset ℤ}
    (h : ∀ m : ℤ, ∀ i, u i (dy (-(m*p)) x) ≠ 0 → m ∈ t) (i : Fin 2) :
    twistSum p z u i x = ∑ m ∈ t, twShift p z m u i x := by
  rw [twistSum_def]
  refine linFinsum_on (fun m hm => ?_)
  by_contra h'
  exact hm (twShift_vanish z (fun j => of_not_not fun hj => h' (h m j hj)) i)

theorem twistSum_vanish (z : Circle)
    (h : ∀ m : ℤ, ∀ i, u i (dy (-(m*p)) x) = 0) (i : Fin 2) :
    twistSum p z u i x = 0 := by
  rw [twistSum_on (t := ∅) z (fun m j hj => (hj (h m j)).elim), Finset.sum_empty]

theorem twistSum_at_zero (p : ℕ) (z : Circle) (h : ∀ i, u i 0 = 0) (i : Fin 2) :
    twistSum p z u i 0 = 0 :=
  twistSum_vanish z (fun _ j => by rw [dy_of_zero, h]) i

end

theorem common_tile [Finite ι] [Zero E] {f : ι → V n → E} (h : ∀ i, Annular (f i)) :
    ∃ K : Set (V n), IsCompact K ∧ (0 : V n) ∉ K ∧ ∀ i, Function.support (f i) ⊆ K :=
  ⟨⋃ i, tsupport (f i), isCompact_iUnion fun i => (h i).compact,
    fun h' => (mem_iUnion.mp h').elim fun i => (h i).off_zero,
    fun i => (subset_tsupport _).trans (subset_iUnion (fun i => tsupport (f i)) i)⟩

theorem annular_pi [Finite ι] [Zero E] {f : V n → ι → E} :
    Annular f ↔ ∀ i, Annular (fun x => f x i) := by
  refine ⟨fun h i => h.of_vanish fun _ hx => congrFun hx i, fun h => ?_⟩
  obtain ⟨K, hc, h₀, hs⟩ := common_tile h
  refine ⟨K, hc, h₀, fun x hx => ?_⟩
  by_contra h'
  exact hx (funext fun i => of_not_not fun hi => h' (hs i hi))

section

variable [AddCommGroup E] [Module ℝ E] {u : Fin 2 → V n → E}

theorem annular_cscale (ha : ∀ i, Annular (u i)) (a : ℂ) (i : Fin 2) :
    Annular (cscale a u i) := by
  rw [cscale_apply]
  refine Annular.sum fun j _ => (ha j).of_vanish fun x hx => ?_
  rw [Pi.smul_apply, hx, smul_zero]

theorem annular_twShift (ha : ∀ i, Annular (u i)) (p : ℕ) (z : Circle) (m : ℤ) (i : Fin 2) :
    Annular (twShift p z m u i) := by
  rw [twShift_def]
  exact (annular_cscale ha _ _).recenter _

theorem finite_twShift (hp : 0 < p) (z : Circle) (ha : ∀ i, Annular (u i)) (x : V n) :
    Function.HasFiniteSupport (fun m : ℤ => fun i => twShift p z m u i x) := by
  have ha' : Annular (fun x i => u i x) := annular_pi.mpr ha
  exact (ha'.finite_p hp x).subset fun m hm he =>
    hm (funext fun i => twShift_vanish z (congrFun he) i)

theorem twistSum_finsum (hp : 0 < p) (z : Circle) (ha : ∀ i, Annular (u i))
    (i : Fin 2) (x : V n) :
    twistSum p z u i x = ∑ᶠ m, twShift p z m u i x := by
  rw [twistSum_def]
  exact linFinsum_eq ((finite_twShift hp z ha x).subset fun _ hm he => hm (congrFun he i))

theorem twistSum_vec (hp : 0 < p) (z : Circle) (ha : ∀ i, Annular (u i)) (x : V n) :
    (fun i => twistSum p z u i x) = ∑ᶠ m, fun i => twShift p z m u i x := by
  funext i
  rw [twistSum_finsum hp z ha]
  exact (map_finsum (LinearMap.proj i : (Fin 2 → E) →ₗ[ℝ] E) (finite_twShift hp z ha x)).symm

theorem twistSum_twShift (hp : 0 < p) (z : Circle) (ha : ∀ i, Annular (u i)) (a : ℤ) :
    twistSum p z (twShift p z a u) = twistSum p z u := by
  funext i x
  rw [twistSum_finsum hp z (annular_twShift ha p z a), twistSum_finsum hp z ha]
  simp only [← twShift_add]
  exact finsum_comp_equiv (Equiv.addRight a) (f := fun m => twShift p z m u i x)

theorem twists_twistSum (hp : 0 < p) (z : Circle) (ha : ∀ i, Annular (u i)) :
    Twists p z (twistSum p z u) := by
  rw [twists_iff_fixed, twShift_twistSum, twistSum_twShift hp z ha]

theorem twShift_smul (p : ℕ) (z : Circle) (m : ℤ) (a : V n → ℝ)
    (u : Fin 2 → V n → E) (i : Fin 2) (x : V n) :
    twShift p z m (fun j => a • u j) i x = a (dy (-(m*p)) x) • twShift p z m u i x := by
  rw [twShift_def, recenter_apply, cscale_eval, twShift_def, recenter_apply, cscale_eval]
  exact congrFun (map_smul (cscale (z ^ m : Circle)) (a (dy (-(m*p)) x))
    (fun j => u j (dy (-(m*p)) x))) i

/-- An arbitrary twisted field is the periodization of a tile. -/
theorem Twists.twistSum_tile (h : Twists p z u) (hp : 0 < p) (h₀ : ∀ i, u i 0 = 0) :
    twistSum p z (fun i => periodTile (n := n) p • u i) = u := by
  funext i x
  rw [twistSum_finsum hp z (fun i => (annular_periodTile p).smul_left (u i))]
  simp only [twShift_smul, h.fixed, ← finsum_smul]
  by_cases hx : x = 0
  · rw [hx, h₀, smul_zero]
  rw [periodTile_partition hp hx, one_smul]

end

/-! ## Local finiteness -/

variable {K L : Set (V n)}

theorem tile_overlap_count (hK : IsCompact K) (hK₀ : 0 ∉ K)
    (hL : IsCompact L) (hL₀ : 0 ∉ L) :
    ∃ N, ∀ p : ℕ, 0 < p → ∀ j : ℤ, ∃ t : Finset ℤ, t.card ≤ N ∧
      ∀ y ∈ L, ∀ m : ℤ, dy (-(m*p)) (dy j y) ∈ K → m ∈ t := by
  obtain ⟨s, hs⟩ := tile_overlaps hL hL₀ hK hK₀
  refine ⟨s.card, fun p hp j => ?_⟩
  let r := fun m : ℤ => m * p - j
  have hr : Function.Injective r := fun _ _ h => step_inj hp (sub_left_inj.mp h)
  refine ⟨s.preimage r hr.injOn, Finset.card_le_card_of_injOn r
    (fun _ => Finset.mem_preimage.mp) hr.injOn, fun y hy m hm => ?_⟩
  refine Finset.mem_preimage.mpr (hs (m*p-j) y hy ?_)
  rw [sub_eq_add_neg, neg_add, neg_neg, dy_add]
  exact hm

theorem tile_overlap_p (hp : 0 < p) (hK : IsCompact K) (hK₀ : 0 ∉ K)
    (hL : IsCompact L) (hL₀ : 0 ∉ L) :
    ∃ t : Finset ℤ, ∀ y ∈ L, ∀ m : ℤ, dy (-(m*p)) y ∈ K → m ∈ t := by
  obtain ⟨_, h⟩ := tile_overlap_count hK hK₀ hL hL₀
  obtain ⟨t, -, ht⟩ := h p hp 0
  simp only [dy_zero] at ht
  exact ⟨t, ht⟩

section

variable [AddCommGroup E] [Module ℝ E] {u : Fin 2 → V n → E}

theorem twistSum_local (hp : 0 < p) (z : Circle) (ha : ∀ i, Annular (u i)) (hx : x ≠ 0) :
    ∃ t : Finset ℤ, ∀ i, twistSum p z u i =ᶠ[𝓝 x] ∑ m ∈ t, twShift p z m u i := by
  obtain ⟨K, hK, hK₀, hs⟩ := common_tile ha
  obtain ⟨L, hn, hL, hL₀⟩ := tile_nhds hx
  obtain ⟨t, ht⟩ := tile_overlap_p hp hK hK₀ hL hL₀
  refine ⟨t, fun i => ?_⟩
  filter_upwards [hn] with y hy
  rw [Finset.sum_apply]
  exact twistSum_on z (fun m j hj => ht y hy m (hs j hj)) i

theorem look_twShift (p : ℕ) (z : Circle) (m : ℤ) (u : Fin 2 → V n → E)
    (j : ℤ) (η : V n → ℝ) (i : Fin 2) :
    look j η (twShift p z m u i) =
      cscale (z ^ m : Circle) (fun i => look (j - m*p) η (u i)) i := by
  rw [twShift_def, look_recenter, map_cscale, sub_eq_add_neg]

/-- On an annular mask only boundedly many shifts matter. -/
theorem look_twistSum (hK : IsCompact K) (hK₀ : 0 ∉ K) {η : V n → ℝ} (hη : Annular η) :
    ∃ N, ∀ p : ℕ, 0 < p → ∀ j : ℤ, ∃ t : Finset ℤ, t.card ≤ N ∧
      ∀ (z : Circle) (u : Fin 2 → V n → E), (∀ i, Function.support (u i) ⊆ K) →
        ∀ i, look j η (twistSum p z u i) = ∑ m ∈ t, look j η (twShift p z m u i) := by
  obtain ⟨N, h⟩ := tile_overlap_count hK hK₀ hη.compact hη.off_zero
  refine ⟨N, fun p hp j => ?_⟩
  obtain ⟨t, hn, ht⟩ := h p hp j
  refine ⟨t, hn, fun z u hs i => ?_⟩
  rw [← map_sum]
  refine look_congr j (fun y hy => ?_)
  rw [Finset.sum_apply]
  exact twistSum_on z (fun m l hl => ht y (subset_tsupport η hy) m (hs l hl)) i

end

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Fin 2 → V n → E}

theorem isCd_twShift (p : ℕ) (z : Circle) (m : ℤ) (hu : ∀ i, IsCd k (u i)) (i : Fin 2) :
    IsCd k (twShift p z m u i) := by
  rw [twShift_def]
  exact (isCd_cscale hu _ i).recenter _

theorem isCd_twistSum (hp : 0 < p) (z : Circle) (ha : ∀ i, Annular (u i))
    (hu : ∀ i, IsCd k (u i)) (i : Fin 2) :
    IsCd k (twistSum p z u i) := by
  refine ⟨twistSum_at_zero p z (fun j => (hu j).at_zero) i, fun {x} hx => ?_⟩
  obtain ⟨t, ht⟩ := twistSum_local hp z ha hx
  exact ((IsCd.sum fun m _ => isCd_twShift p z m hu i).contDiffAt hx).congr_of_eventuallyEq (ht i)

theorem cdBall_twShift (p : ℕ) (z : Circle) (m : ℤ) {l : ℕ} {r : ℝ}
    (hu : ∀ i, CdBall l (u i) r) (i : Fin 2) :
    CdBall l (twShift p z m u i) (2 * r) := by
  rw [twShift_def]
  have h := cscale_ball (cdGauge_valid l) hu (z ^ m : Circle) i
  rw [Circle.norm_coe, mul_one] at h
  exact h.recenter _

/-- Uniformly in period and twist. -/
theorem cdBall_twistSum (hK : IsCompact K) (hK₀ : 0 ∉ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, 0 < p → ∀ (z : Circle) (l : ℕ) (u : Fin 2 → V n → E) r,
      (∀ i, Function.support (u i) ⊆ K) → (∀ i, CdBall l (u i) r) →
        ∀ i, CdBall l (twistSum p z u i) (C * r) := by
  obtain ⟨L, hL, hn, hL₀⟩ := exists_compact_between
    (isCompact_band (n := n) 0 (0 + shift 1)) isClosed_singleton.isOpen_compl
      (fun _ hx => show _ ≠ (0 : V n) from hx.1)
  obtain ⟨N, h⟩ := tile_overlap_count hK hK₀ hL (fun h => hL₀ h rfl)
  have hN : (0 : ℝ) ≤ N * 2 := by positivity
  refine ⟨_, hN, fun p hp z l u r hs hu i => ?_⟩
  have hd := isCd_twistSum hp z (fun j => ⟨K, hK, hK₀, hs j⟩) (fun j => (hu j).isCd) i
  have hr := (hu i).nonneg
  refine cdBall_of_band (a := 0) one_pos hd.at_zero (mul_nonneg hN hr) (fun j x hx => ?_)
  rw [mul_one]
  obtain ⟨t, ht, ht'⟩ := h p hp j
  have he : recenter j (twistSum p z u i) =ᶠ[𝓝 x] recenter j (∑ m ∈ t, twShift p z m u i) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp (hn hx)] with y hy
    rw [recenter_apply, recenter_apply, Finset.sum_apply]
    exact twistSum_on z (fun m k hk => ht' y hy m (hs k hk)) i
  rw [cnorm_congr he]
  refine ⟨(hd.recenter j).contDiffAt hx.1, (CdBall.bound (r := ∑ _m ∈ t, 2 * r) ?_ hx.1).trans ?_⟩
  · exact CdBall.recenter ((cdGauge_valid l).sum (fun m _ => cdBall_twShift p z m hu i)) j
  · rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)

end

/-! ## Local linear period operators -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A local linear field operator on cylinders, equivariant with respect to a period.
Input restricted to `IsCd k`. This is convenient e.g. for differential operators. -/
structure PeriodOp (k : ℕ∞ω) (p : ℕ) (D : (V n → E) → (V n → F)) : Prop where
  at_zero {f} : IsCd k f → D f 0 = 0
  congr {f g x} : IsCd k f → IsCd k g → x ≠ 0 → f =ᶠ[𝓝 x] g → D f x = D g x
  map_add {f g} : IsCd k f → IsCd k g → D (f + g) = D f + D g
  map_smul {f} (a : ℝ) : IsCd k f → D (a • f) = a • D f
  comm {f} : IsCd k f → D (recenter p f) = recenter p (D f)

namespace PeriodOp

variable {D D' : (V n → E) → (V n → F)} {l : ℕ∞ω} {f : V n → E}
  {u : Fin 2 → V n → E}

theorem of_ge (h : PeriodOp k p D) (hle : k ≤ l) : PeriodOp l p D where
  at_zero hf := h.at_zero (hf.of_le hle)
  congr hf hg := h.congr (hf.of_le hle) (hg.of_le hle)
  map_add hf hg := h.map_add (hf.of_le hle) (hg.of_le hle)
  map_smul a hf := h.map_smul a (hf.of_le hle)
  comm hf := h.comm (hf.of_le hle)

theorem map_zero (h : PeriodOp k p D) : D 0 = 0 := by
  simpa only [zero_smul] using h.map_smul 0 .zero

theorem map_sum (h : PeriodOp k p D) {v : ι → V n → E} {t : Finset ι}
    (hv : ∀ i ∈ t, IsCd k (v i)) :
    D (∑ i ∈ t, v i) = ∑ i ∈ t, D (v i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h.map_zero
  | @insert i s hi ih =>
    have hs (j) (hj : j ∈ s) := hv j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      h.map_add (hv i (Finset.mem_insert_self ..)) (IsCd.sum hs), ih hs]

theorem map_cscale (h : PeriodOp k p D) (hu : ∀ i, IsCd k (u i)) (a : ℂ) (i : Fin 2) :
    D (cscale a u i) = cscale a (fun i => D (u i)) i := by
  rw [cscale_apply, cscale_apply, h.map_sum (fun j _ => (hu j).const_smul _)]
  exact Finset.sum_congr rfl fun j _ => h.map_smul _ (hu j)

theorem support (h : PeriodOp k p D) (hf : IsCd k f) :
    Function.support (D f) ⊆ tsupport f := by
  intro x hx
  by_contra h'
  have h₀ : x ≠ 0 := by rintro rfl; exact hx (h.at_zero hf)
  exact hx ((h.congr hf .zero h₀ (notMem_tsupport_iff_eventuallyEq.mp h')).trans
    (congrFun h.map_zero x))

theorem annular (h : PeriodOp k p D) (hf : IsCd k f) (ha : Annular f) :
    Annular (D f) :=
  ⟨_, ha.compact, ha.off_zero, h.support hf⟩

theorem comm_mul (h : PeriodOp k p D) (hf : IsCd k f) (m : ℤ) :
    D (recenter (m*p) f) = recenter (m*p) (D f) := by
  induction m using Int.induction_on with
  | zero => rw [zero_mul, recenter_zero, recenter_zero]
  | succ i ih =>
    rw [add_mul, one_mul, add_comm, recenter_add,
      h.comm (hf.recenter _), ih, ← recenter_add]
  | pred i ih =>
    rw [sub_mul, one_mul]
    have he := congrArg (recenter (-↑p)) (h.comm (hf.recenter (-(i:ℤ)*p-p)))
    rw [← recenter_add, add_sub_cancel, recenter_neg_recenter, ih, ← recenter_add] at he
    simpa only [sub_eq_add_neg, add_comm] using he.symm

theorem map_twShift (h : PeriodOp k p D) (hu : ∀ i, IsCd k (u i))
    (z : Circle) (m : ℤ) (i : Fin 2) :
    D (twShift p z m u i) = twShift p z m (fun i => D (u i)) i := by
  rw [twShift_def, twShift_def, ← neg_mul, h.comm_mul (isCd_cscale hu _ _), h.map_cscale hu]

theorem twists (h : PeriodOp k p D) (hu : ∀ i, IsCd k (u i)) (ht : Twists p z u) :
    Twists p z (fun i => D (u i)) :=
  fun i => by rw [← h.comm (hu i), ht i, h.map_cscale hu]

/-- Local finiteness and equivariance give intertwining on periodization. -/
theorem map_twistSum (h : PeriodOp k p D) (hp : 0 < p) (z : Circle)
    (ha : ∀ i, Annular (u i)) (hu : ∀ i, IsCd k (u i)) (i : Fin 2) :
    D (twistSum p z u i) = twistSum p z (fun i => D (u i)) i := by
  have hd := isCd_twistSum hp z ha hu i
  funext x
  by_cases hx : x = 0
  · rw [hx, h.at_zero hd, twistSum_at_zero p z (fun j => h.at_zero (hu j))]
  obtain ⟨K, hK, hK₀, hs⟩ := common_tile ha
  obtain ⟨L, hn, hL, hL₀⟩ := tile_nhds hx
  obtain ⟨t, ht⟩ := tile_overlap_p hp hK hK₀ hL hL₀
  have he : twistSum p z u i =ᶠ[𝓝 x] ∑ m ∈ t, twShift p z m u i := by
    filter_upwards [hn] with y hy
    rw [Finset.sum_apply]
    exact twistSum_on z (fun m j hj => ht y hy m (hs j hj)) i
  have hv := fun m (_ : m ∈ t) => isCd_twShift p z m hu i
  have hs' (j) : Function.support (D (u j)) ⊆ K :=
    (h.support (hu j)).trans (closure_minimal (hs j) hK.isClosed)
  rw [h.congr hd (IsCd.sum hv) hx he, h.map_sum hv, Finset.sum_apply,
    twistSum_on z (fun m j hj => ht x (mem_of_mem_nhds hn) m (hs' j hj))]
  exact Finset.sum_congr rfl fun m _ => congrFun (h.map_twShift hu z m i) x

theorem andThen (h : PeriodOp k p D) (hd : ∀ {f}, IsCd k f → IsCd l (D f))
    {D₂ : (V n → F) → (V n → G)} (h₂ : PeriodOp l p D₂) :
    PeriodOp k p (fun f => D₂ (D f)) where
  at_zero hf := h₂.at_zero (hd hf)
  congr hf hg hx he := by
    refine h₂.congr (hd hf) (hd hg) hx ?_
    filter_upwards [eventually_ne_nhds hx, eventually_eventually_nhds.mpr he] with y hy he'
    exact h.congr hf hg hy he'
  map_add hf hg := by rw [h.map_add hf hg, h₂.map_add (hd hf) (hd hg)]
  map_smul a hf := by rw [h.map_smul a hf, h₂.map_smul a (hd hf)]
  comm hf := by rw [h.comm hf, h₂.comm (hd hf)]

protected theorem add (h : PeriodOp k p D) (h' : PeriodOp k p D') :
    PeriodOp k p (fun f => D f + D' f) where
  at_zero hf := by rw [Pi.add_apply, h.at_zero hf, h'.at_zero hf, add_zero]
  congr hf hg hx he := congrArg₂ _ (h.congr hf hg hx he) (h'.congr hf hg hx he)
  map_add hf hg := by rw [h.map_add hf hg, h'.map_add hf hg, add_add_add_comm]
  map_smul a hf := by rw [h.map_smul a hf, h'.map_smul a hf, smul_add]
  comm hf := by rw [h.comm hf, h'.comm hf, _root_.map_add]

end PeriodOp

theorem periodOp_rpd (p : ℕ) (i : Fin n) : PeriodOp 1 p (rpd (E := E) i) where
  at_zero _ := rpd_at_zero ..
  congr _ _ _ := rpd_congr i
  map_add := rpd_add i
  map_smul _ _ := rpd_const_smul ..
  comm _ := rpd_recenter ..

theorem periodOp_pointwise {L : V n → E →ₗ[ℝ] F} (hL : Echo p L) (k : ℕ∞ω) :
    PeriodOp k p (fun f x => L x (f x)) where
  at_zero hf := by rw [hf.at_zero, map_zero]
  congr _ _ _ he := by rw [he.eq_of_nhds]
  map_add _ _ := funext fun _ => map_add _ _ _
  map_smul _ _ := funext fun _ => map_smul _ _ _
  comm _ := funext fun _ => by rw [recenter_apply, recenter_apply, hL]

theorem rpd_twistSum (i : Fin n) (hp : 0 < p) (z : Circle) {u : Fin 2 → V n → E}
    (ha : ∀ j, Annular (u j)) (hu : ∀ j, IsCd 1 (u j)) (j : Fin 2) :
    rpd i (twistSum p z u j) = twistSum p z (fun j => rpd i (u j)) j :=
  (periodOp_rpd p i).map_twistSum hp z ha hu j

end

/-! ## Pairing and transposition -/

section

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
  {u : Fin 2 → V n → E} {v : Fin 2 → V n → F}

theorem twShift_pair (p : ℕ) (z : Circle) (m : ℤ) (B : E →ₗ[ℝ] F →ₗ[ℝ] G)
    (u : Fin 2 → V n → E) (v : Fin 2 → V n → F) (x : V n) :
    ∑ i, B (twShift p z m u i x) (twShift p z m v i x) =
      ∑ i, B (u i (dy (-(m*p)) x)) (v i (dy (-(m*p)) x)) := by
  simp only [twShift_def, recenter_apply, cscale_eval]
  exact pair_cscale ..

theorem twistSum_pair (hp : 0 < p) (B : E →ₗ[ℝ] F →ₗ[ℝ] G)
    (ht : Twists p z u) (ha : ∀ i, Annular (v i)) (x : V n) :
    ∑ i, B (u i x) (twistSum p z v i x) =
      ∑ᶠ m : ℤ, ∑ i, B (u i (dy (-(m*p)) x)) (v i (dy (-(m*p)) x)) := by
  let L : (Fin 2 → F) →ₗ[ℝ] G := {
    toFun := fun a => ∑ i, B (u i x) (a i)
    map_add' := by intros; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
    map_smul' := by intros; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  change L (fun i => twistSum p z v i x) = _
  rw [twistSum_vec hp z ha, map_finsum L (finite_twShift hp z ha x)]
  refine finsum_congr fun m => ?_
  rw [← twShift_pair p z, ht.fixed]
  rfl

end

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : Fin 2 → V n → E} {v : Fin 2 → V n → F}

/-- Pair the twisted field with an annular test. -/
theorem pInt_pair_twistSum (hp : 0 < p) (B : E →L[ℝ] F →L[ℝ] G)
    (ht : Twists p z u) (hu : ∀ i, IsCd 0 (u i))
    (ha : ∀ i, Annular (v i)) (hv : ∀ i, IsCd 0 (v i)) :
    pInt p (fun x => ∑ i, B (u i x) (twistSum p z v i x)) =
      cInt (fun x => ∑ i, B (u i x) (v i x)) := by
  let b := (ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap
  refine pInt_unfold (k := 0) hp ?_ ?_ (twistSum_pair hp b ht ha)
  · rw [← Finset.sum_fn]
    exact .sum fun i _ => CCpt.bilin_right B (hu i) ⟨ha i, hv i⟩
  · rw [← Finset.sum_fn]
    exact .sum fun i _ => (hu i).bilinear B (isCd_twistSum hp z ha hv i)

theorem sum_pInt_pair_twistSum (hp : 0 < p) (B : E →L[ℝ] F →L[ℝ] G)
    (ht : Twists p z u) (hu : ∀ i, IsCd 0 (u i))
    (ha : ∀ i, Annular (v i)) (hv : ∀ i, IsCd 0 (v i)) :
    ∑ i, pInt p (fun x => B (u i x) (twistSum p z v i x)) =
      ∑ i, cInt (fun x => B (u i x) (v i x)) := by
  rw [← pInt_sum p (fun i _ => (hu i).bilinear B (isCd_twistSum hp z ha hv i)),
    ← cInt_sum (fun i _ => CCpt.bilin_right B (hu i) ⟨ha i, hv i⟩),
    Finset.sum_fn, Finset.sum_fn]
  exact pInt_pair_twistSum hp B ht hu ha hv

end

/-! ## Integration by parts -/

def rDivCoeff (i : Fin n) (x : V n) : ℝ := (1 - (n : ℝ)) * dir x i

theorem isCd_rDivCoeff (i : Fin n) : IsCd k (rDivCoeff i) :=
  ⟨by simp [rDivCoeff], fun hx =>
    contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_dir hx) i)⟩

theorem cyl_pd_rad_zpow (hx : x ≠ 0) (i : Fin n) (a : ℤ) :
    pd i (fun y => rad y ^ a) x = a * rad x ^ (a - 1) * dir x i := by
  have h := ((hasDerivAt_zpow a _ (.inl (rad_eq_zero.not.mpr hx))).comp_hasFDerivAt x
    (differentiableAt_rad hx).hasFDerivAt).pd (i := i)
  simpa only [smul_apply, fderiv_rad hx, dotProduct_single_one, smul_eq_mul] using! h

private theorem pd_dens_rad (hx : x ≠ 0) (i : Fin n) :
    pd i (cylDens * rad) x = cylDens x * rDivCoeff i x := by
  have he : cylDens * rad =ᶠ[𝓝 x] fun y => rad y ^ (1 - (n : ℤ)) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [Pi.mul_apply, cylDens, sub_eq_add_neg, zpow_add₀ (rad_eq_zero.not.mpr hy),
      zpow_one, zpow_neg, zpow_natCast, mul_comm]
  rw [he.pd_eq, cyl_pd_rad_zpow hx, cylDens, rDivCoeff,
    show 1 - (n : ℤ) - 1 = -n by omega, zpow_neg, zpow_natCast,
    Int.cast_sub, Int.cast_one, Int.cast_natCast, mul_comm (1 - (n : ℝ)), mul_assoc]

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  (i : Fin n) {f : V n → E} {g : V n → F}

/-- Divergence of the radial-weighted coordinate vector times a field;
negative formal adjoint of `rpd`. -/
def rDiv (f : V n → E) : V n → E :=
  rpd i f + rDivCoeff i • f

theorem rDiv_eval (f : V n → E) (x : V n) :
    rDiv i f x = rpd i f x + rDivCoeff i x • f x := rfl

theorem rDiv_at_zero (f : V n → E) : rDiv i f 0 = 0 := by
  simp [rDiv_eval, rDivCoeff]

protected theorem IsCd.rDiv {l : ℕ∞ω} (hf : IsCd k f) (h : l + 1 ≤ k) :
    IsCd l (rDiv i f) :=
  (hf.rpd i h).add ((isCd_rDivCoeff i).smul (hf.of_le (le_self_add.trans h)))

protected theorem Annular.rDiv (hf : Annular f) : Annular (rDiv i f) :=
  (hf.rpd i).add (hf.smul_right _)

theorem periodOp_rDiv (p : ℕ) : PeriodOp 1 p (rDiv (E := E) i) := by
  let L : V n → E →ₗ[ℝ] E := fun x => rDivCoeff i x • LinearMap.id
  have he : Echo p L := fun x => by simp only [L, rDivCoeff, dir_dy]
  exact (periodOp_rpd p i).add (periodOp_pointwise he 1)

theorem cyl_integral_pd (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ x, pd i f x = 0 := by
  have hi : Integrable (pd i f) :=
    (hf.pd i (m := 0) (by simp)).continuous.integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (v := Pi.single i 1) (f := fun _ => (1 : ℝ)) (g := f)
    (by simp) (by simpa only [one_smul] using! hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa [pd] using h

private theorem dens_rad_c (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (cylDens * rad) x :=
  (contDiffAt_cylDens hx).mul (contDiffAt_rad hx)

theorem cylDens_rDiv (hx : x ≠ 0) (hf : IsCd 1 f) :
    cylDens x • rDiv i f x = pd i ((cylDens (n := n) * rad) • f) x := by
  rw [rDiv_eval, add_comm, smul_add, rpd,
    pd_smul ((dens_rad_c hx).differentiableAt one_ne_zero) (hf.differentiableAt hx one_ne_zero),
    pd_dens_rad hx, Pi.mul_apply, mul_smul, mul_smul]

theorem cInt_rDiv (ha : Annular f) (hf : IsCd 1 f) : cInt (rDiv i f) = 0 := by
  have ha' := ha.smul_right (cylDens * rad)
  have h (x : V n) : cylDens x • rDiv i f x = pd i ((cylDens (n := n) * rad) • f) x := by
    by_cases hx : x = 0
    · rw [hx, rDiv_at_zero, smul_zero, ha'.ev_zero.pd_eq, pd_zero]
    exact cylDens_rDiv i hx hf
  simp only [cInt, h]
  exact cyl_integral_pd i (ha'.contDiff (hf.off_smul fun _ => dens_rad_c)) ha'.compact

theorem rpd_bilinear (B : E →L[ℝ] F →L[ℝ] G) (hf : IsCd 1 f) (hg : IsCd 1 g)
    (x : V n) :
    rpd i (fun y => B (f y) (g y)) x =
      B (rpd i f x) (g x) + B (f x) (rpd i g x) := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [rpd, pd_bilinear B (hf.differentiableAt hx one_ne_zero)
    (hg.differentiableAt hx one_ne_zero), smul_add, map_smul, smul_apply]

theorem rDiv_bilinear (B : E →L[ℝ] F →L[ℝ] G) (hf : IsCd 1 f) (hg : IsCd 1 g) :
    rDiv i (fun x => B (f x) (g x)) =
      (fun x => B (rpd i f x) (g x)) + (fun x => B (f x) (rDiv i g x)) := by
  funext x
  rw [rDiv_eval, Pi.add_apply, rpd_bilinear i B hf hg, add_assoc, rDiv_eval, map_add, map_smul]

theorem cInt_ibp (B : E →L[ℝ] F →L[ℝ] G) (hf : IsCd 1 f) (hg : IsCd 1 g)
    (ha : Annular f ∨ Annular g) :
    cInt (fun x => B (rpd i f x) (g x)) =
      -cInt (fun x => B (f x) (rDiv i g x)) := by
  have ha' : Annular (fun x => B (f x) (g x)) :=
    ha.elim (fun h => h.bilin_left B _) (fun h => h.bilin_right B _)
  have h₁ : CCpt (fun x => B (rpd i f x) (g x)) :=
    ⟨ha.elim (fun h => (h.rpd i).bilin_left B _) (fun h => h.bilin_right B _),
      (hf.rpd i (by simp)).bilinear B hg.down⟩
  have h₂ : CCpt (fun x => B (f x) (rDiv i g x)) :=
    ⟨ha.elim (fun h => h.bilin_left B _) (fun h => (h.rDiv i).bilin_right B _),
      hf.down.bilinear B (hg.rDiv i (by simp))⟩
  rw [eq_neg_iff_add_eq_zero, ← cInt_add h₁ h₂, ← rDiv_bilinear i B hf hg]
  exact cInt_rDiv i ha' (hf.bilinear B hg)

end

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : V n → E}

theorem pInt_twistSum_one (hp : 0 < p) {u : Fin 2 → V n → E}
    (ha : ∀ j, Annular (u j)) (hu : ∀ j, IsCd 0 (u j)) (j : Fin 2) :
    pInt p (twistSum p 1 u j) = cInt (u j) := by
  refine pInt_unfold hp ⟨ha j, hu j⟩ (isCd_twistSum hp 1 ha hu j) fun x => ?_
  rw [twistSum_finsum hp 1 ha]
  simp only [twShift_def, one_zpow, Circle.coe_one, cscale_one, recenter_apply]

/-- The period integral of the operator's output can be computed by applying the operator
to one period's tile before integration. -/
theorem PeriodOp.pInt_eq (hp : 0 < p)
    {D : (V n → E) → (V n → F)} (h : PeriodOp k p D) (hk : k ≤ ∞)
    (hd : ∀ {g}, IsCd k g → IsCd 0 (D g))
    (he : Echo p f) (hf : IsCd k f) :
    pInt p (D f) = cInt (D (periodTile (n := n) p • f)) := by
  let u : Fin 2 → V n → E := fun _ => periodTile (n := n) p • f
  have ha (j) : Annular (u j) := (annular_periodTile p).smul_left _
  have hu (j) : IsCd k (u j) := ((isCd_periodTile p).of_le hk).smul hf
  have ht : Twists p 1 (fun _ => f) := twists_one_iff.mpr fun _ => he
  have hf' : twistSum p 1 u 0 = f := congrFun (ht.twistSum_tile hp fun _ => hf.at_zero) 0
  rw [← congrArg D hf', h.map_twistSum hp 1 ha hu]
  exact pInt_twistSum_one hp (fun j => h.annular (hu j) (ha j)) (fun j => hd (hu j)) 0

theorem pInt_rDiv (i : Fin n) (hp : 0 < p) (he : Echo p f) (hf : IsCd 1 f) :
    pInt p (rDiv i f) = 0 := by
  rw [(periodOp_rDiv i p).pInt_eq hp (by simp) (fun hg => hg.rDiv i (by simp)) he hf]
  exact cInt_rDiv i ((annular_periodTile p).smul_left _)
    (((isCd_periodTile p).of_le (by simp)).smul hf)

theorem sum_pInt_ibp (i : Fin n) (hp : 0 < p) (B : E →L[ℝ] F →L[ℝ] G)
    {u : Fin 2 → V n → E} {v : Fin 2 → V n → F}
    (hu : ∀ j, IsCd 1 (u j)) (hv : ∀ j, IsCd 1 (v j))
    (ht : Twists p z u) (ht' : Twists p z v) :
    ∑ j, pInt p (fun x => B (rpd i (u j) x) (v j x)) =
      -∑ j, pInt p (fun x => B (u j x) (rDiv i (v j) x)) := by
  have h₁ (j) : IsCd 0 (fun x => B (rpd i (u j) x) (v j x)) :=
    ((hu j).rpd i (by simp)).bilinear B (hv j).down
  have h₂ (j) : IsCd 0 (fun x => B (u j x) (rDiv i (v j) x)) :=
    (hu j).down.bilinear B ((hv j).rDiv i (by simp))
  have he : Echo p (∑ j, fun x => B (u j x) (v j x)) := by
    rw [Finset.sum_fn]
    exact ht.pair ht' ((ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap)
  have h (j) := (hu j).bilinear B (hv j)
  have hc := pInt_rDiv i hp he (.sum fun j _ => h j)
  rw [(periodOp_rDiv i p).map_sum (fun j _ => h j),
    pInt_sum p (fun j _ => (h j).rDiv i (by simp))] at hc
  rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, ← hc]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← pInt_add p (h₁ j) (h₂ j), rDiv_bilinear i B (hu j) (hv j)]

end

/-! ## Invariances -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V n → E}

theorem pInt_partition (hp : 0 < p) (he : Echo p f) (hf : IsCd k f)
    {a : V n → ℝ} (ha : CCpt a)
    (h : ∀ x : V n, x ≠ 0 → ∑ᶠ m : ℤ, a (dy (-(m*p)) x) = 1) :
    pInt p f = cInt (a • f) := by
  refine pInt_unfold hp (ha.smul hf) hf (fun x => ?_)
  have he' (m : ℤ) : f (dy (-(m*p)) x) = f x := by rw [← neg_mul, he.int_mul]
  change f x = ∑ᶠ m : ℤ, a (dy (-(m*p)) x) • f (dy (-(m*p)) x)
  simp only [he', ← finsum_smul]
  by_cases hx : x = 0
  · rw [hx, hf.at_zero, smul_zero]
  rw [h x hx, one_smul]

theorem cInt_spotSq_recenter (i j : ℤ) (f : V n → E) :
    cInt (spotSq (n := n) i • recenter j f) = cInt (spotSq (n := n) (i + j) • f) := by
  rw [← cInt_recenter (-j)]
  refine congrArg cInt (funext fun x => ?_)
  change spotSq i (dy (-j) x) • f (dy j (dy (-j) x)) = spotSq (i + j) x • f x
  rw [dy_dy_neg, spotSq, spotSq, neg_add, dy_add]

theorem pInt_add_period (p q : ℕ) (f : V n → E) :
    pInt (p + q) f = pInt p f + pInt q (recenter p f) := by
  simp only [pInt_def, cInt_spotSq_recenter]
  rw [Finset.sum_Ico_add' (fun j => cInt (spotSq (n := n) j • f)) 0 q p, zero_add,
    ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive ..),
    Finset.Ico_union_Ico_eq_Ico (by omega) (by omega), Nat.cast_add, add_comm]

theorem pInt_mul_period (he : Echo p f) (m : ℕ) :
    pInt (m * p) f = m • pInt p f := by
  induction m with
  | zero => simp [pInt_def]
  | succ m ih =>
    rw [Nat.succ_mul, pInt_add_period, ih, (echo_iff_recenter ..).mp (he.mul m), succ_nsmul]

theorem pInt_recenter (he : Echo p f) (j : ℤ) :
    pInt p (recenter j f) = pInt p f := by
  have h (g : V n → E) (hg : Echo p g) (m : ℕ) : pInt p (recenter m g) = pInt p g := by
    have h' := pInt_add_period m p g
    rw [add_comm m, pInt_add_period, (echo_iff_recenter ..).mp hg, add_comm] at h'
    exact add_left_cancel h'.symm
  have hg : Echo p (recenter j f) := fun x => by
    rw [recenter_apply, ← dy_add, add_comm, dy_add, he, recenter_apply]
  rw [← h _ hg (-j).toNat, ← recenter_add, show ((-j).toNat : ℤ) + j = j.toNat by omega, h f he]

end

/-! ## Full decomposition -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : V n → E}

theorem spotSq_smul (j : ℤ) (f : V n → E) :
    spotSq (n := n) j • f = putSpot j (spot j f) :=
  funext fun _ => (putSpot_spot ..).symm

theorem sum_spotSq_smul (h₀ : f 0 = 0) {t : Finset ℤ}
    (h : Function.support (fun j => spot j f) ⊆ ↑t) :
    ∑ j ∈ t, spotSq (n := n) j • f = f := by
  simp only [spotSq_smul]
  exact (patchSum_of_support_subset mask_spotOut.annular h).symm.trans (putSpots_spot h₀)

theorem cInt_sum_spot (hf : IsCd k f) {t : Finset ℤ}
    (h : Function.support (fun j => spot j f) ⊆ ↑t) :
    cInt f = ∑ j ∈ t, cInt (spotSq (n := n) j • f) := by
  rw [← cInt_sum (fun j _ => (ccpt_spotSq j).smul hf), sum_spotSq_smul hf.at_zero h]

theorem cInt_finsum_spot (hf : CCpt f) :
    cInt f = ∑ᶠ j : ℤ, cInt (spotSq (n := n) j • f) := by
  let hs := (annular_iff_spot.mp hf.annular).2
  have ht : Function.support (fun j => spot j f) ⊆ (hs.toFinset : Set ℤ) := by
    rw [Set.Finite.coe_toFinset]
  rw [cInt_sum_spot hf.isCd ht]
  symm
  refine finsum_eq_sum_of_support_subset _ (fun _ hj => ht ?_)
  intro he
  apply hj
  dsimp only at he ⊢
  rw [spotSq_smul, he, map_zero, cInt_zero]

theorem cInt_putSpot (j : ℤ) (v : V n → E) :
    cInt (putSpot j v) = ∫ y, spotIn y • v y := by
  rw [putSpot, patch_eq, cInt_recenter, cInt]
  change ∫ y, cylDens y • spotOut y • v y = _
  simp only [smul_smul, cylDens_mul_spotOut]

theorem cInt_pair_putSpot (j : ℤ) (B : E →L[ℝ] F →L[ℝ] G)
    (f : V n → E) (v : V n → F) :
    cInt (fun x => B (f x) (putSpot j v x)) =
      ∫ y, B (spotIn y • f (dy j y)) (v y) := by
  rw [← cInt_recenter j]
  simp only [cInt, recenter_apply, putSpot, patch_apply, dy_neg_dy, map_smul, smul_apply,
    smul_smul, cylDens_mul_spotOut]

theorem pair_spotSq (j : ℤ) (B : E →L[ℝ] F →L[ℝ] G)
    (f : V n → E) (g : V n → F) :
    spotSq (n := n) j • (fun x => B (f x) (g x)) =
      (fun x => B (f x) (putSpot j (spot j g) x)) := by
  funext x
  rw [putSpot_spot, map_smul]
  rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
