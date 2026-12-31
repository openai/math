module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalAtlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonReflection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Geometry of the stereographic localizations

Chart calculus and quantitative covering, volume transport, and the
nonstandard coefficient and bump conditions. Each `Patch` actually uses
unwrapped time; `focus` is the version of `loc` for periodic localization.
We work in coordinate cubes. Even on a slightly enlarged cube (of radius
`25/64`, for instance), the time diameter is less than one period.
The two spatial patches (`SPatch`) are treated in parallel.

Main contract: `[LocalGeoAPI]`. Names grouped below, many exported to
`Patch` and `SPatch` (`pt_loc`, `dist_pt`, `integral_pt`, etc.).
For nonstandard arguments like `Patch.jet_half s`, use the namespace
like this (field notation `s.jet_half` needlessly supplies an index).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Micro MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

class GeoMetric : Prop where
  cdist_self [Period] (p) : cdist p p = 0
  cdist_comm [Period] (p q) : cdist p q = cdist q p
  cdist_nonneg [Period] (p q) : 0 ≤ cdist p q
  cdist_triangle [Period] (p q r) : cdist p r ≤ cdist p q + cdist q r
  cdist_le_dist [Period] (p q) : cdist p q ≤ dist p q
  continuous_cdist [Period] : Continuous (fun x : ESU × ESU => cdist x.1 x.2)
  per_cdist [Period] (p) : Per (cdist p)
  cdist_zero_iff [Period] {p q} : cdist p q = 0 ↔ cylWrap p = cylWrap q

  dense_nonwall : Dense {q | ESU.z q ≠ 0}

export GeoMetric (cdist_self cdist_comm cdist_nonneg cdist_triangle cdist_le_dist
  continuous_cdist per_cdist cdist_zero_iff dense_nonwall)

class GeoSPatch : Prop where
  -- Charts, metric geometry, and quantitative coverage.
  valid_pt (s : SPatch) (x) : s.valid (s.pt x)
  loc_pt (s : SPatch) (x) : s.loc (s.pt x) = x
  pt_loc (s : SPatch) {p} (hp : s.valid p) : s.pt (s.loc p) = p
  cd_pt (s : SPatch) : Cd (flat 3) S3 ∞ s.pt
  cdAt_loc (s : SPatch) {p} (hp : s.valid p) : CdAt S3 (flat 3) ∞ s.loc p
  isOpen_valid (s : SPatch) : IsOpen {p | s.valid p}
  z_pt (s : SPatch) (x) :
    S3.z (s.pt x) = sph.factor ((16 : ℝ) • x) * (16 * x 2)
  measurable_loc (s : SPatch) : Measurable s.loc
  valid_of_facing (s : SPatch) (p : S3) (hp : 0 ≤ sph.sign s.plus * p.1 2) :
    s.valid p ∧ ‖s.loc p‖ ≤ 1/16
  near_facing (s : SPatch) (p : S3) (hp : 0 ≤ sph.sign s.plus * p.1 2)
    (q : S3) (hq : dist p q ≤ 1/100) : s.valid q ∧ ‖s.loc q‖ ≤ 1/10

  dist_pt : ∃ C : ℝ, 0 < C ∧ ∀ (s : SPatch) (x y : V 3),
    ‖x‖ ≤ 25/64 → ‖y‖ ≤ 25/64 →
      dist (s.pt x) (s.pt y) ≤ C * ‖x - y‖ ∧ ‖x - y‖ ≤ C * dist (s.pt x) (s.pt y)
  near_pt {a b : ℝ} (ha : a ≤ 25/64) (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (s : SPatch) x, ‖x‖ ≤ a →
      ∀ q, dist (s.pt x) q ≤ ε → s.valid q ∧ ‖s.loc q‖ < b
  cover (p : S3) : ∃ (s : SPatch) (x : V 3), ‖x‖ ≤ 1/16 ∧ s.pt x = p
  cover_mesh (p : S3) :
    ∃ i, (spChart i).valid p ∧ ‖(spChart i).loc p‖ ≤ 1/16

  -- Density and integration (also for integrands not known to be integrable).
  vol_le : ∃ C : ℝ, ∀ (p : S3) (r : ℝ), 0 ≤ r →
    area3.real {q | dist p q ≤ r} ≤ C * r ^ 3
  integral_pt (s : SPatch) {K : Set (V 3)} (hm : MeasurableSet K)
    (hK : ∀ x ∈ K, ‖x‖ ≤ 25/64) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : S3 → E) :
    ∫ p in {q | s.valid q ∧ s.loc q ∈ K}, f p ∂area3 =
      ∫ x in K, (s.half x ^ 2) • f (s.pt x)
  integrableOn_pt (s : SPatch) {K : Set (V 3)} (hm : MeasurableSet K)
    (hK : ∀ x ∈ K, ‖x‖ ≤ 25/64) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : S3 → E) :
    IntegrableOn f {q | s.valid q ∧ s.loc q ∈ K} area3 ↔
      IntegrableOn (fun x => (s.half x ^ 2) • f (s.pt x)) K

namespace SPatch
export GeoSPatch (valid_pt loc_pt pt_loc cd_pt cdAt_loc isOpen_valid z_pt measurable_loc
  valid_of_facing near_facing dist_pt near_pt cover cover_mesh vol_le integral_pt integrableOn_pt)
end SPatch

class GeoPatch : Prop where
  -- Charts, metric geometry, and quantitative coverage.
  valid_pt (s : Patch) (x) : s.valid (s.pt x)
  loc_pt (s : Patch) (x) : s.loc (s.pt x) = x
  pt_loc (s : Patch) {p} (hp : s.valid p) : s.pt (s.loc p) = p
  cd_pt (s : Patch) : Cd (flat 4) ESU ∞ s.pt
  cdAt_loc (s : Patch) {p} (hp : s.valid p) : CdAt ESU (flat 4) ∞ s.loc p
  isOpen_valid (s : Patch) : IsOpen {p | s.valid p}
  z_pt (s : Patch) (x) :
    ESU.z (s.pt x) = sph.factor ((16 : ℝ) • space x) * (16 * x 3)
  measurable_focus [Period] (s : Patch) : Measurable s.focus
  per_valid [Period] (s : Patch) : Per s.valid
  per_focus [Period] (s : Patch) : Per s.focus
  focus_pt [Period] (s : Patch) {x} (hx : ‖x‖ ≤ 25/64) : s.focus (s.pt x) = x
  pt_focus [Period] (s : Patch) {p} (hp : s.valid p) : cdist (s.pt (s.focus p)) p = 0
  cdAt_focus [Period] (s : Patch) {p} (hp : s.valid p) (hx : ‖s.focus p‖ ≤ 25/64) :
    CdAt ESU (flat 4) ∞ s.focus p

  dist_pt : ∃ C : ℝ, 0 < C ∧ ∀ [Period] (s : Patch) (x y : V 4),
    ‖x‖ ≤ 25/64 → ‖y‖ ≤ 25/64 →
      cdist (s.pt x) (s.pt y) ≤ C * ‖x - y‖ ∧ ‖x - y‖ ≤ C * cdist (s.pt x) (s.pt y)
  near_pt {a b : ℝ} (ha : a ≤ 25/64) (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ [Period] (s : Patch) x, ‖x‖ ≤ a →
      ∀ q, cdist (s.pt x) q ≤ ε → s.valid q ∧ ‖s.focus q‖ < b
  cover (p : ESU) : ∃ (s : Patch) (x : V 4), ‖x‖ ≤ 1/16 ∧ s.pt x = p
  cover_mesh [Period] (p : ESU) :
    ∃ i, (meshChart i).valid p ∧ ‖(meshChart i).focus p‖ ≤ 1/16

  -- Density and integration (also for integrands not known to be integrable).
  vol_le : ∃ C : ℝ, ∀ [Period] (p : ESU) (r : ℝ), 0 ≤ r →
    cylVol.real {q | cdist p q ≤ r} ≤ C * r ^ 4
  integral_pt [Period] (s : Patch) {K : Set (V 4)} (hm : MeasurableSet K)
    (hK : ∀ x ∈ K, ‖x‖ ≤ 25/64) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ESU → E) :
    ∫ p in {q | s.valid q ∧ s.focus q ∈ K}, f p ∂cylVol =
      ∫ x in K, (s.half x ^ 2) • f (cylWrap (s.pt x))
  integrableOn_pt [Period] (s : Patch) {K : Set (V 4)} (hm : MeasurableSet K)
    (hK : ∀ x ∈ K, ‖x‖ ≤ 25/64) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ESU → E) :
    IntegrableOn f {q | s.valid q ∧ s.focus q ∈ K} cylVol ↔
      IntegrableOn (fun x => (s.half x ^ 2) • f (cylWrap (s.pt x))) K

namespace Patch
export GeoPatch (valid_pt loc_pt pt_loc cd_pt cdAt_loc isOpen_valid z_pt measurable_focus
  per_valid per_focus focus_pt pt_focus cdAt_focus dist_pt near_pt cover cover_mesh vol_le
  integral_pt integrableOn_pt)
end Patch

/-- A difference across points can be written as ambient coordinate differences
with separable coefficients. -/
def SPatch.Separates (s : SPatch) (f : V 3 → ℝ) : Prop :=
  ∃ (n : ℕ) (u v : Fin n → V 3 → ℝ) (a : Fin n → Fin 4),
    (∀ i, ContDiff ℝ ∞ (u i) ∧ ContDiff ℝ ∞ (v i)) ∧
    ∀ x y, f x - f y = ∑ i, u i x * v i y * ((s.pt x).1 (a i) - (s.pt y).1 (a i))

class GeoDiffSPatch : Prop where
  -- Chart differential, frame conversion.
  half_pos (s : SPatch) (x) : 0 < s.half x
  jac_pt (s : SPatch) (x) :
    S3.coframe (s.pt x) * jac (flat 3) S3 s.pt x = (s.cot x)ᵀ
  freq_cot (s : SPatch) (x) : s.freq x * s.cot x = 1
  cot_freq (s : SPatch) (x) : s.cot x * s.freq x = 1
  det_cot (s : SPatch) (x) : |(s.cot x).det| = s.half x ^ 2
  cmAt_pt (s : SPatch) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : S3 → E}
    {n : ℕ∞ω} (hn : n ≤ ∞) {x} :
    CmAt S3 n f (s.pt x) ↔ ContDiffAt ℝ n (fun y => f (s.pt y)) x
  deriv_loc (s : SPatch) (x) (i j) :
    Qderiv i (fun p => s.loc p j) (s.pt x) = s.freq x i j
  deriv_pt (s : SPatch) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : S3 → E}
    {x} (hf : CmAt S3 1 f (s.pt x)) (i) :
    Qderiv i f (s.pt x) =
      ∑ j, s.freq x i j • fderiv ℝ (fun y => f (s.pt y)) x (Pi.single j 1)
  fderiv_pt (s : SPatch) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : S3 → E}
    {x} (hf : CmAt S3 1 f (s.pt x)) (j) :
    fderiv ℝ (fun y => f (s.pt y)) x (Pi.single j 1) =
      ∑ i, s.cot x j i • Qderiv i f (s.pt x)
  -- Jet comparability.
  jnorm_pt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ∃ C : ℝ, ∀ (s : SPatch) (x : V 3), ‖x‖ ≤ 25/64 →
      ∀ f : S3 → E, CmAt S3 k f (s.pt x) →
      (∀ A, (∀ l : List (Fin 3), l.length ≤ k → ‖Qderivs l f (s.pt x)‖ ≤ A) →
        jnorm k (fun y => f (s.pt y)) x ≤ C * A) ∧
      (∀ l : List (Fin 3), l.length ≤ k →
        ‖Qderivs l f (s.pt x)‖ ≤ C * jnorm k (fun y => f (s.pt y)) x)

  contDiff_half (s : SPatch) : ContDiff ℝ ∞ s.half
  contDiff_cot (s : SPatch) : ContDiff ℝ ∞ s.cot
  contDiff_freq (s : SPatch) : ContDiff ℝ ∞ s.freq
  jet_half (s : Hy SPatch) (b : Budget) {x : Hy (V 3)} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b 1 s.half x
  jet_cot (s : Hy SPatch) (b : Budget) {x : Hy (V 3)} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b 1 s.cot x
  jet_freq (s : Hy SPatch) (b : Budget) {x : Hy (V 3)} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b 1 s.freq x
  jet_half_inv (s : Hy SPatch) (b : Budget) {x : Hy (V 3)} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b 1 (fun y => (s.half y)⁻¹) x

  jac_transition (s t : SPatch) {x} (hv : t.valid (s.pt x))
    (ht : ‖t.loc (s.pt x)‖ ≤ 25/64) :
    (t.cot (t.loc (s.pt x)))ᵀ *
      jac (flat 3) (flat 3) (fun y => t.loc (s.pt y)) x = (s.cot x)ᵀ
  jet_transition (s t : Hy SPatch) (b : Budget) {x : Hy (V 3)}
    (hx : Ev (‖x‖ ≤ 25/64)) (hv : Ev (t.valid (s.pt x)))
    (ht : Ev (‖t.loc (s.pt x)‖ ≤ 25/64)) :
    AllJetAt b 1 (fun y => t.loc (s.pt y)) x

  -- Finite divided differences.
  coord_diff (s : SPatch) (i : Fin 3) :
    s.Separates (fun x => x i)
  freq_diff (s : SPatch) (i j) :
    s.Separates (fun x => s.freq x i j)

  -- First-order approximation for a group displacement.
  loc_mul : ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ (s : SPatch) (x : V 3), ‖x‖ ≤ 25/64 →
    ∀ q : S3, dist q 1 ≤ ε →
      s.valid (q * s.pt x) ∧
      ‖(s.cot x)ᵀ *ᵥ (s.loc (q * s.pt x) - x) - imQ q.1‖ ≤ C * dist q 1 ^ 2

namespace SPatch
export GeoDiffSPatch (half_pos jac_pt freq_cot cot_freq det_cot cmAt_pt deriv_pt fderiv_pt
  deriv_loc jnorm_pt contDiff_half contDiff_cot contDiff_freq jet_half jet_cot jet_freq
  jet_half_inv jac_transition jet_transition coord_diff freq_diff loc_mul)
end SPatch

class GeoDiffPatch : Prop where
  -- Chart differential, frame conversion.
  half_pos (s : Patch) (x) : 0 < s.half x
  jac_pt (s : Patch) (x) :
    ESU.coframe (s.pt x) * jac (flat 4) ESU s.pt x = (s.cot x)ᵀ
  freq_cot (s : Patch) (x) : s.freq x * s.cot x = 1
  cot_freq (s : Patch) (x) : s.cot x * s.freq x = 1
  det_cot (s : Patch) (x) : |(s.cot x).det| = s.half x ^ 2
  cmAt_pt (s : Patch) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
    {n : ℕ∞ω} (hn : n ≤ ∞) {x} :
    CmAt ESU n f (s.pt x) ↔ ContDiffAt ℝ n (fun y => f (s.pt y)) x
  deriv_loc (s : Patch) (x) (i j) :
    Ederiv i (fun p => s.loc p j) (s.pt x) = s.freq x i j
  deriv_pt (s : Patch) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
    {x} (hf : CmAt ESU 1 f (s.pt x)) (i) :
    Ederiv i f (s.pt x) =
      ∑ j, s.freq x i j • fderiv ℝ (fun y => f (s.pt y)) x (Pi.single j 1)
  fderiv_pt (s : Patch) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
    {x} (hf : CmAt ESU 1 f (s.pt x)) (j) :
    fderiv ℝ (fun y => f (s.pt y)) x (Pi.single j 1) =
      ∑ i, s.cot x j i • Ederiv i f (s.pt x)
  -- Jet comparability.
  jnorm_pt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ∃ C : ℝ, ∀ (s : Patch) (x : V 4), ‖x‖ ≤ 25/64 →
      ∀ f : ESU → E, CmAt ESU k f (s.pt x) →
      (∀ A, (∀ l : List (Fin 4), l.length ≤ k → ‖Ederivs l f (s.pt x)‖ ≤ A) →
        jnorm k (fun y => f (s.pt y)) x ≤ C * A) ∧
      (∀ l : List (Fin 4), l.length ≤ k →
        ‖Ederivs l f (s.pt x)‖ ≤ C * jnorm k (fun y => f (s.pt y)) x)

  contDiff_half (s : Patch) : ContDiff ℝ ∞ s.half
  contDiff_cot (s : Patch) : ContDiff ℝ ∞ s.cot
  contDiff_freq (s : Patch) : ContDiff ℝ ∞ s.freq
  jet_half (s : Hy Patch) (b : Budget) {x : Hy (V 4)} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b 1 s.half x
  jet_cot (s : Hy Patch) (b : Budget) {x : Hy (V 4)} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b 1 s.cot x
  jet_freq (s : Hy Patch) (b : Budget) {x : Hy (V 4)} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b 1 s.freq x
  jet_half_inv (s : Hy Patch) (b : Budget) {x : Hy (V 4)} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b 1 (fun y => (s.half y)⁻¹) x

  jac_transition [Period] (s t : Patch) {x} (hv : t.valid (s.pt x))
    (ht : ‖t.focus (s.pt x)‖ ≤ 25/64) :
    (t.cot (t.focus (s.pt x)))ᵀ *
      jac (flat 4) (flat 4) (fun y => t.focus (s.pt y)) x = (s.cot x)ᵀ
  jet_transition [HPeriod] (s t : Hy Patch) (b : Budget) {x : Hy (V 4)}
    (hx : Ev (‖x‖ ≤ 25/64)) (hv : Ev (t.valid (s.pt x)))
    (ht : Ev (‖t.focus (s.pt x)‖ ≤ 25/64)) :
    AllJetAt b 1 (fun y => t.focus (s.pt y)) x

namespace Patch
export GeoDiffPatch (half_pos jac_pt freq_cot cot_freq det_cot cmAt_pt deriv_pt fderiv_pt
  deriv_loc jnorm_pt contDiff_half contDiff_cot contDiff_freq jet_half jet_cot jet_freq
  jet_half_inv jac_transition jet_transition)
end Patch

/-! ## Bumps and cutoffs -/

/-- A smooth bump in the local cube, in the nonstandard sense. -/
structure Bump {n : ℕ} (b : Budget) (A : Hy ℝ) (d : Hy (V n → ℝ)) : Prop where
  supp : ∃ r < (25/64 : ℝ), Ev (∀ x, r < ‖x‖ → d x = 0)
  jet (x : Hy (V n)) : AllJetAt b A d x

/-- Supported in the top cube. -/
def InCube {n : ℕ} (d : V n → ℝ) : Prop := ∀ x, 25/64 < ‖x‖ → d x = 0

namespace Bump

variable {n : ℕ} {b : Budget} {A : Hy ℝ} {d : Hy (V n → ℝ)}

theorem mono (hd : Bump b A d) {B : Hy ℝ} (h : A ≲[b] B) : Bump b B d :=
  ⟨hd.supp, fun x k => (hd.jet x k).mono h⟩

theorem mono_budget (hd : Bump b A d) {c : Budget} (h : b ≤ c) : Bump c A d :=
  ⟨hd.supp, fun x k => (hd.jet x k).mono_budget h⟩

theorem inCube (hd : Bump b A d) : Ev (InCube d) := by
  obtain ⟨_, hr, he⟩ := hd.supp
  filter_upwards [he] with i hi x hx
  exact hi x (hr.trans hx)

theorem cd (hd : Bump b A d) (k : ℕ) : Ev (ContDiff ℝ k d) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun x => (hd.jet x k).cd

end Bump

class GeoPhysSPatch : Prop where
  -- Extension by zero across the cube.
  not_mem_cube (s : SPatch) {p} (hp : ¬ (s.valid p ∧ ‖s.loc p‖ ≤ 25/64)) :
    ∀ᶠ q in 𝓝 p, ¬ (s.valid q ∧ ‖s.loc q‖ ≤ 25/64)
  cm_weight (s : SPatch) {d : V 3 → ℝ} (hs : InCube d)
    {k : ℕ∞ω} (hk : k ≤ ∞) (hd : ContDiff ℝ k d) :
    Cm S3 k (s.weight d)
  cm_pushFn (s : SPatch) {d : V 3 → ℝ} (hs : InCube d)
    {k : ℕ∞ω} (hk : k ≤ ∞) (hd : ContDiff ℝ k d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : V 3 → E}
    (hg : ∀ x : V 3, ‖x‖ ≤ 25/64 → ContDiffAt ℝ k g x) :
    Cm S3 k (s.pushFn d g)
  tper_pullFn (s : SPatch) (d : V 3 → ℝ)
    {E : Type} [SMul ℝ E] (f : S3 → E) :
    TPer (s.pullFn d f)
  contDiff_pullFn (s : SPatch) {d : V 3 → ℝ} (hs : InCube d)
    {k : ℕ∞ω} (hk : k ≤ ∞) (hd : ContDiff ℝ k d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : S3 → E}
    (hf : ∀ x : V 3, ‖x‖ ≤ 25/64 → CmAt S3 k f (s.pt x)) :
    ContDiff ℝ k (s.pullFn d f)

namespace SPatch
export GeoPhysSPatch (not_mem_cube cm_weight cm_pushFn tper_pullFn contDiff_pullFn)
end SPatch

class GeoPhysPatch : Prop where
  -- Extension by zero across the cube.
  not_mem_cube [Period] (s : Patch) {p} (hp : ¬ (s.valid p ∧ ‖s.focus p‖ ≤ 25/64)) :
    ∀ᶠ q in 𝓝 p, ¬ (s.valid q ∧ ‖s.focus q‖ ≤ 25/64)
  cm_weight [Period] (s : Patch) {d : V 4 → ℝ} (hs : InCube d)
    {k : ℕ∞ω} (hk : k ≤ ∞) (hd : ContDiff ℝ k d) :
    Cm ESU k (s.weight d)
  cm_pushFn [Period] (s : Patch) {d : V 4 → ℝ} (hs : InCube d)
    {k : ℕ∞ω} (hk : k ≤ ∞) (hd : ContDiff ℝ k d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : V 4 → E}
    (hg : ∀ x : V 4, ‖x‖ ≤ 25/64 → ContDiffAt ℝ k g x) :
    Cm ESU k (s.pushFn d g)
  tper_pullFn (s : Patch) (d : V 4 → ℝ)
    {E : Type} [SMul ℝ E] (f : ESU → E) :
    TPer (s.pullFn d f)
  contDiff_pullFn (s : Patch) {d : V 4 → ℝ} (hs : InCube d)
    {k : ℕ∞ω} (hk : k ≤ ∞) (hd : ContDiff ℝ k d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
    (hf : ∀ x : V 4, ‖x‖ ≤ 25/64 → CmAt ESU k f (s.pt x)) :
    ContDiff ℝ k (s.pullFn d f)
  per_weight [Period] (s : Patch) (d : V 4 → ℝ) : Per (s.weight d)
  per_pushFn [Period] (s : Patch) (d : V 4 → ℝ)
    {E : Type} [Zero E] [SMul ℝ E] (g : V 4 → E) : Per (s.pushFn d g)
  jet_of_coeff [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Hy Patch) {b : Budget} {A : Hy ℝ} {f : Hy (ESU → E)}
    (hf : Coeff b A f) {x : Hy (V 4)} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b A (fun z => f (s.pt z)) x

namespace Patch
export GeoPhysPatch (not_mem_cube cm_weight cm_pushFn tper_pullFn contDiff_pullFn per_weight
  per_pushFn jet_of_coeff)
end Patch

class GeoBump : Prop where
  product {n : ℕ} {b : Budget} {A B : Hy ℝ} {d f : Hy (V n → ℝ)}
    (hd : Bump b A d)
    (hf : ∀ x : Hy (V n), Ev (‖x‖ ≤ 25/64) → AllJetAt b B f x) :
    Bump b (A * B) (fun x => d x * f x)
  of_standard {n : ℕ} (b : Budget) {d : V n → ℝ} (hd : ContDiff ℝ ∞ d)
    {r : ℝ} (hr : r < 25/64) (hs : ∀ x, r < ‖x‖ → d x = 0) :
    Bump b 1 d
  /-- A family of bumps admits one cube, still strictly inside. -/
  uniform_supp {n : ℕ} {b : Budget} {A : Hy ℝ}
    {ι : Hy Type} [∀ [UIdx], Nonempty ι] {d : [UIdx] → ι → V n → ℝ}
    (hd : ∀ i : [UIdx] → ι, Bump b A (d i)) :
    ∃ r < (25/64 : ℝ), Ev (∀ i x, r < ‖x‖ → d i x = 0)
  coeff_weight [HPeriod] {b : Budget} {A : Hy ℝ} {d : Hy (V 4 → ℝ)}
    (hd : Bump b A d) (s : Hy Patch) : Coeff b A (s.weight d)
  coeff_pushFn [HPeriod] {b : Budget} {A B : Hy ℝ} {d : Hy (V 4 → ℝ)}
    (hd : Bump b A d) (s : Hy Patch)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 4 → E)}
    (hf : ∀ x : Hy (V 4), Ev (‖x‖ ≤ 25/64) → AllJetAt b B f x) :
    Coeff b (A * B) (s.pushFn d f)

namespace Bump
export GeoBump (product of_standard uniform_supp coeff_weight coeff_pushFn)
end Bump

class GeoCube : Prop where
  intoCube_add {n : ℕ} (x : V n) (k : Λ n) : intoCube (x + grid k) = intoCube x
  intoCube_shift {n : ℕ} (x : V n) : ∃ k : Λ n, intoCube x = x + grid k
  norm_intoCube {n : ℕ} (x : V n) : ‖intoCube x‖ ≤ 1/2
  intoCube_eq {n : ℕ} {x : V n} (hx : ‖x‖ < 1/2) : intoCube x = x
  eventually_intoCube {n : ℕ} {x : V n} (hx : ‖intoCube x‖ < 1/2) :
    ∀ᶠ y in 𝓝 x, intoCube y = y - x + intoCube x
  continuous_norm_intoCube {n : ℕ} :
    Continuous (fun x : V n => ‖intoCube x‖)

  exists_cube_cap {n : ℕ} {r R : ℝ} (h : r < R) :
    ∃ d : V n → ℝ, ContDiff ℝ ∞ d ∧ (∀ x, ‖x‖ ≤ r → d x = 1) ∧
      ∀ x, R ≤ ‖x‖ → d x = 0
  contDiff_meshCap {n : ℕ} : ContDiff ℝ ∞ (meshCap (n := n))
  meshCap_eq_one {n : ℕ} {x : V n} (hx : ‖x‖ ≤ 1/6) : meshCap x = 1
  meshCap_eq_zero {n : ℕ} {x : V n} (hx : 1/4 ≤ ‖x‖) : meshCap x = 0
  bump_meshCap {n : ℕ} (b : Budget) : Bump b 1 (meshCap (n := n))

  coeff_iff_patch [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {A : Hy ℝ} {f : Hy (ESU → E)} :
    Coeff b A f ↔ Ev (Per f) ∧ ∀ (s : Hy Patch) (x : Hy (V 4)),
      Ev (‖x‖ ≤ 1/4) → AllJetAt b A (fun z => f (s.pt z)) x

  contDiff_spMesh : ContDiff ℝ ∞ spMesh
  spMesh_eq_zero {x : V 3} (hx : 1/8 ≤ ‖x‖) : spMesh x = 0
  bump_spMesh (b : Budget) : Bump b 1 spMesh
  sum_spMesh (p : S3) : ∑ i, (spChart i).weight spMesh p ^ 2 = 1

  contDiff_mesh [Period] : ContDiff ℝ ∞ mesh
  mesh_eq_zero [Period] {x : V 4} (hx : 1/8 ≤ ‖x‖) : mesh x = 0
  bump_mesh [HPeriod] (b : Budget) : Bump b 1 mesh
  sum_mesh [Period] (p : ESU) : ∑ i, (meshChart i).weight mesh p ^ 2 = 1
  weight_mesh [Period] (s : Patch) (p : ESU) :
    s.weight mesh p =
      s.sp.weight spMesh p.2 * gridBump (fold (p.1 - s.t) / paneStep)
  arc_of_focus [Period] (s : Patch) {p : ESU} (hp : ‖s.focus p‖ ≤ 25/64) : arc p.1 s.t ≤ 4

export GeoCube (intoCube_add intoCube_shift norm_intoCube intoCube_eq eventually_intoCube
  continuous_norm_intoCube exists_cube_cap contDiff_meshCap meshCap_eq_one meshCap_eq_zero
  bump_meshCap coeff_iff_patch contDiff_spMesh spMesh_eq_zero bump_spMesh sum_spMesh
  contDiff_mesh mesh_eq_zero bump_mesh sum_mesh weight_mesh arc_of_focus)

/-! ## Reflections -/

def flipPole (r : Reflection) (b : Bool) : Bool :=
  match r with
  | .wall => b
  | .inversion => !b

def SPatch.flip (s : SPatch) (r : Reflection) : SPatch :=
  ⟨flipPole r s.plus⟩

def Patch.flip (s : Patch) (r : Reflection) : Patch :=
  ⟨s.sp.flip r, s.t⟩

/-- Coordinate change under reflection, also acting on coordinate frequency. -/
def SPatch.flipMat : Reflection → Mat 3 3
  | .wall => Matrix.diagonal (arr3 1 1 (-1))
  | .inversion => Matrix.diagonal (arr3 (-1) (-1) 1)

def Patch.flipMat (r : Reflection) : Mat 4 4 :=
  block 1 (SPatch.flipMat r)

class GeoFlipSPatch : Prop where
  flip_flip (s : SPatch) (r) : (s.flip r).flip r = s
  flipMat_sq (r) : SPatch.flipMat r * SPatch.flipMat r = 1
  transpose_flipMat (r) : (SPatch.flipMat r)ᵀ = SPatch.flipMat r
  norm_flipMat (r) (x) : ‖SPatch.flipMat r *ᵥ x‖ = ‖x‖
  flip_pt (s : SPatch) (r) (x) :
    (s.flip r).pt (SPatch.flipMat r *ᵥ x) = r.space (s.pt x)
  flip_half (s : SPatch) (r) (x) :
    (s.flip r).half (SPatch.flipMat r *ᵥ x) = s.half x
  flip_valid (s : SPatch) (r) (p) :
    (s.flip r).valid (r.space p) ↔ s.valid p
  flip_loc (s : SPatch) (r) {p} (hp : s.valid p) :
    (s.flip r).loc (r.space p) = SPatch.flipMat r *ᵥ s.loc p
  flip_freq (s : SPatch) (r) (x) :
    (s.flip r).freq (SPatch.flipMat r *ᵥ x) * SPatch.flipMat r =
      Reflection.rot (s.pt x) * s.freq x
  flip_mesh (r) (x) : spMesh (SPatch.flipMat r *ᵥ x) = spMesh x
  flip_meshCap (r) (x) : meshCap (SPatch.flipMat r *ᵥ x) = meshCap x

namespace SPatch
export GeoFlipSPatch (flip_flip flipMat_sq transpose_flipMat norm_flipMat flip_pt flip_half
  flip_valid flip_loc flip_freq flip_mesh flip_meshCap)
end SPatch

class GeoFlipPatch : Prop where
  flip_flip (s : Patch) (r) : (s.flip r).flip r = s
  flipMat_sq (r) : Patch.flipMat r * Patch.flipMat r = 1
  transpose_flipMat (r) : (Patch.flipMat r)ᵀ = Patch.flipMat r
  norm_flipMat (r) (x) : ‖Patch.flipMat r *ᵥ x‖ = ‖x‖
  flip_pt (s : Patch) (r) (x) :
    (s.flip r).pt (Patch.flipMat r *ᵥ x) = r.map (s.pt x)
  flip_half (s : Patch) (r) (x) :
    (s.flip r).half (Patch.flipMat r *ᵥ x) = s.half x
  flip_valid (s : Patch) (r) (p) :
    (s.flip r).valid (r.map p) ↔ s.valid p
  flip_focus [Period] (s : Patch) (r) {p} (hp : s.valid p) :
    (s.flip r).focus (r.map p) = Patch.flipMat r *ᵥ s.focus p
  flip_freq (s : Patch) (r) (x) :
    (s.flip r).freq (Patch.flipMat r *ᵥ x) * Patch.flipMat r =
      Reflection.rot4 (s.pt x).2 * s.freq x
  flip_mesh [Period] (r) (x) : mesh (Patch.flipMat r *ᵥ x) = mesh x
  flip_meshCap (r) (x) : meshCap (Patch.flipMat r *ᵥ x) = meshCap x

namespace Patch
export GeoFlipPatch (flip_flip flipMat_sq transpose_flipMat norm_flipMat flip_pt flip_half
  flip_valid flip_focus flip_freq flip_mesh flip_meshCap)
end Patch

/-- Local geometry of patches and coordinate bumps. -/
class LocalGeoAPI : Prop where
  toGeoMetric : GeoMetric
  toGeoSPatch : GeoSPatch
  toGeoPatch : GeoPatch
  toGeoDiffSPatch : GeoDiffSPatch
  toGeoDiffPatch : GeoDiffPatch
  toGeoPhysSPatch : GeoPhysSPatch
  toGeoPhysPatch : GeoPhysPatch
  toGeoBump : GeoBump
  toGeoCube : GeoCube
  toGeoFlipSPatch : GeoFlipSPatch
  toGeoFlipPatch : GeoFlipPatch

attribute [instance]
  LocalGeoAPI.toGeoMetric
  LocalGeoAPI.toGeoSPatch
  LocalGeoAPI.toGeoPatch
  LocalGeoAPI.toGeoDiffSPatch
  LocalGeoAPI.toGeoDiffPatch
  LocalGeoAPI.toGeoPhysSPatch
  LocalGeoAPI.toGeoPhysPatch
  LocalGeoAPI.toGeoBump
  LocalGeoAPI.toGeoCube
  LocalGeoAPI.toGeoFlipSPatch
  LocalGeoAPI.toGeoFlipPatch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
