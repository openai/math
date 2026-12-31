module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Statement
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.NormEstimates.Absorption
import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity

/-!
# Window geometry, interpolation and least squares for aperture recovery

Localized stages work about centers on the aperture plane, in windows
of two different sizes (the coarse and fine passes). Good windows have
the rank-comparison property of `Window.Good`: rows there can be
reproduced from far rows by bounded linear functionals.

Local systems will admit analytic bounds on discs slightly larger
than a testing box; this allows sharp transfer of smallness from grids.
We only need analyticity on lines. Here we set up this interpolation,
also globally: if windows sufficiently densely cover the plane and we
once more have analytic bounds, we get transfer from testing boxes
to a global aperture core. We also give the analytic linear algebra
behind the local and global measurement systems.

* `Window.Good`, `Window.Fine`.
* `dense_bound`: interpolating under an abstract grid-density condition.
* `Window.test_bound`: interpolating from one depth band through the testing box.
* `Aperture.cover_bound`: global interpolation.
* `Gauge`: analytic least squares for a family of measurement problems.
* Also `Drift` and some matrix-valued operations for testing on lines.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.MaterialKernel

open Analysis.AsymptoticField Set
open Real (exp)
open scoped FastCol Fast Matrix Matrix.Norms.Elementwise

/-! ## Good windows -/

variable [Scale]

def Aperture.plane (A : Aperture) : Set AsymptoticVector3 :=
  {x | ‖x‖ < exp (-A.w) ∧ x 1 = 0}

/-- Window of probe radius `exp l`. -/
structure Window (A : Aperture) where
  z : AsymptoticVector3
  center : z ∈ A.plane
  l : ℝ
  lower : -A.q - 40 * A.β ≤ l
  upper : l ≤ -A.q - 10 * A.β

namespace Window
variable {A : Aperture} (w : Window A)

/-- Exponent for the smaller testing radius. -/
def s := w.l - 10 * A.β

def near : Set AsymptoticVector3 := {x | ‖x - w.z‖ ≤ exp w.l}

def test : Set AsymptoticVector3 := {x | x - w.z ∈ box w.s (w.s + A.ω)}

omit [Scale] in
lemma coarse_fine_le (A : Aperture) : -A.q - 40 * A.β ≤ -A.q - 10 * A.β :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right (by norm_num) A.β_pos.le) _

def coarse (z : A.plane) : Window A :=
  ⟨z, z.prop, _, coarse_fine_le _, le_rfl⟩

def fine (z : A.plane) : Window A :=
  ⟨z, z.prop, _, le_rfl, coarse_fine_le _⟩

variable (R S : Grid) (M : AsymptoticVector3 → AsymptoticVector3 → AsymptoticMatrix3)

/-- `allowed` will be all sites on the coarse pass, or the union
of coarse testing boxes (good coarse windows) on the fine pass.
`probe` says whether we require a lower bound on the normal depth. -/
def far (allowed : Set AsymptoticVector3) (probe : Bool) : Set AsymptoticVector3 :=
  {x | x ∈ R.sites ∧ x ∈ allowed ∧
    exp (-0.5 * A.q) ≤ ‖x 2 - w.z 2‖ ∧
    (probe = true → exp (w.l - A.β) ≤ ‖x 1‖)}

/-- The comparison property: every receiver near the center is
controlled by allowed far receivers. Probe points can moreover be
controlled by far receivers satisfying an extra depth bound. -/
def Good (allowed : Set AsymptoticVector3) : Prop :=
  ∀ x ∈ R.sites, x ∈ w.near →
  ∀ probe : Bool, (probe = true → exp w.l ≤ ‖x 1‖) →
    ∃ L : ((w.far R allowed probe) → AsymptoticMatrix3) →ₗ[𝓡] AsymptoticMatrix3,
      (∀ y ∈ S.sites, L (fun x' => M x' y) = M x y) ∧
      ∀ f r, 0 ≤ r → (∀ i, ‖f i‖ ≤ r) → ‖L f‖ ≤ exp (0.03 * A.q) * r

def Coarse (z : A.plane) : Prop :=
  (coarse z).Good R S M univ

def recovered (A : Aperture) : Set AsymptoticVector3 :=
  {x | ∃ z : A.plane, Coarse R S M z ∧ x ∈ (coarse z).test}

/-- Center good for both passes; even the far rows for fine comparisons
must belong to the region recovered on the coarse pass. -/
def Fine (z : A.plane) : Prop :=
  Coarse R S M z ∧ (fine z).Good R S M (recovered R S M A)

end Window

/-! ## Patches and bands -/

section
variable {A : Aperture}

namespace Window
variable (w : Window A)

/-- Slight enlargement for analytic bounds. -/
def patch : Set AsymptoticVector3 := {x | ‖x - w.z‖ ≤ exp (w.s + A.β)}
def steps : Set AsymptoticVector3 := {v | ‖v‖ ≤ exp (w.s + A.β)}

/-- Band at testing depth. -/
def band (σ : 𝓡) : Set AsymptoticVector3 :=
  {x | x ∈ w.test ∧ ‖x 1‖ = exp w.s ∧ 0 < σ * x 1}

def smallSteps : Set AsymptoticVector3 := {v | ‖v‖ ≤ exp (w.s - A.β)}

lemma scale :
    exp (-A.q - 40 * A.β) ≤ exp w.l ∧
    exp w.l ≤ exp (-A.q - 10 * A.β) ∧
    exp w.s = exp (w.l - 10 * A.β) :=
  ⟨Real.exp_le_exp.mpr w.lower, Real.exp_le_exp.mpr w.upper, rfl⟩

lemma test_patch : w.test ⊆ w.patch :=
  fun _ hx => hx.1.trans (by trop [A.budget])

lemma patch_near : w.patch ⊆ w.near :=
  fun _ hx => le_trans hx (show exp (w.s + A.β) ≤ exp w.l by trop [A.budget, w.scale])

lemma test_near : w.test ⊆ w.near :=
  w.test_patch.trans w.patch_near

variable {x v : AsymptoticVector3}

lemma near_width (hx : x ∈ w.near) : ‖x‖ < exp (-A.w) := by
  change ‖x - w.z‖ ≤ exp w.l at hx
  trop [A.budget, w.scale, w.center.1, hx]

lemma depth_le : ‖x 1‖ ≤ ‖x - w.z‖ := by
  have := norm_le_pi_norm (x - w.z) 1
  rwa [Pi.sub_apply, w.center.2, sub_zero] at this

lemma near_domain : w.near ⊆ A.domain :=
  fun _ hx => ⟨(w.near_width hx).le, (w.depth_le.trans hx).trans (by trop [A.budget, w.scale])⟩

lemma test_depth (hx : x ∈ w.test) : ‖x 1‖ ≤ exp w.s := by
  simpa only [Pi.sub_apply, w.center.2, sub_zero] using hx.2

lemma test_add (hx : x ∈ w.test) (hv : v ∈ box w.s (w.s + A.ω)) :
    x + v ∈ w.test := by
  unfold test
  rw [mem_ofPred, add_sub_right_comm]
  exact add_mem_box hx hv

lemma test_add_small (hx : x ∈ w.test) (hv : ‖v‖ ≤ exp w.s) : x + v ∈ w.test :=
  w.test_add hx ⟨hv.trans (by trop [A.budget]), (norm_le_pi_norm v 1).trans hv⟩

lemma z_test : w.z ∈ w.test := by simp [test]

lemma fine_in_coarse (z : A.plane)
    (h : ‖x - z.val‖ ≤ exp (-A.q - 40 * A.β + A.β)) :
    x ∈ (coarse z).test := by
  rw [← add_sub_cancel z.val x]
  apply (coarse z).test_add_small (coarse z).z_test
  apply h.trans
  change _ ≤ exp (-A.q - 10 * A.β - 10 * A.β)
  trop [A.budget]

lemma finer (z : A.plane) : (fine z).near ⊆ (coarse z).test :=
  fun x hx => fine_in_coarse z <| (show ‖x - z.val‖ ≤ exp (-A.q - 40 * A.β) from hx).trans
    (by trop [A.budget])

lemma region : DiscRegion 𝓡 w.patch w.steps where
  nhds := um_box_mem_nhds (Real.exp_pos _)
  add_smul {x v} hx hv {t} ht := by
    change ‖x + t • v - w.z‖ ≤ _
    rw [add_sub_right_comm]
    exact um_add hx (um_smul_left ht.le hv)

variable {σ : 𝓡}

lemma band_add (hx : x ∈ w.band σ) (hv : v ∈ w.smallSteps) : x + v ∈ w.band σ := by
  obtain ⟨ht, hn, hpos⟩ := hx
  have h : ‖v‖ < exp w.s := lt_of_le_of_lt (show ‖v‖ ≤ exp (w.s - A.β) from hv)
    (by trop [A.budget])
  have h1 := (norm_le_pi_norm _ 1).trans_lt h
  refine ⟨w.test_add_small ht h.le, ?_, ?_⟩
  · exact (um_add_eq_left (h1.trans_eq hn.symm)).trans hn
  · rw [Pi.add_apply, mul_add, ← neg_lt_iff_pos_add]
    apply col_lt hpos.le
    trop [h1, hn, norm_pos_iff.mpr hpos.ne']

lemma band_region (σ) : DiscRegion 𝓡 (w.band σ) w.smallSteps where
  nhds := um_box_mem_nhds (Real.exp_pos _)
  add_smul {_ _} hx hv {_} ht :=
    w.band_add hx (um_smul_left ht.le hv)

lemma band_dense {G : Grid} (hg : G.Valid A σ) (hx : x ∈ w.band σ) :
    ∃ v ∈ w.smallSteps, x + cpowN (-A.β) • v ∈ G.sites := by
  obtain ⟨ht, hn, hpos⟩ := hx
  obtain ⟨y, hy, hy'⟩ := hg.dense x (w.near_width (w.test_near ht)) hpos
    (by trop [A.budget, w.scale, hn]) (by trop [A.budget, w.scale, hn])
  refine ⟨(cpowN (-A.β))⁻¹ • (y - x), ?_, ?_⟩
  · change ‖(cpowN (-A.β))⁻¹ • (y - x)‖ ≤ _
    trop [hy', A.budget, w.scale]
  · rwa [smul_inv_smul₀ (cpowN_pos _).ne', add_sub_cancel]

end Window

/-! ## Interpolation -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [IsUltrametricDist E] [CompleteSpace E]
variable {f : AsymptoticVector3 → E} {U P S : Set AsymptoticVector3}
  {x v : AsymptoticVector3} {B b : ℝ}

/-- Propagate smallness from a grid: from each point the grid is
accessible on the specified line discs, even shrunk by `t`. -/
lemma dense_bound (hu : DiscRegion 𝓡 U P) (hf : DiscMap 𝓡 U P f B)
    {t : 𝓡} (ht : ‖t‖ < 1) (hd : ∀ x ∈ U, ∃ v ∈ P, x + t • v ∈ S)
    (hb : ∀ x ∈ U, x ∈ S → ‖f x‖ ≤ b)
    (hx : x ∈ U) : ‖f x‖ ≤ b := by
  -- Bootstrap the sup bound: it controls displacement costs and hence absorbs them.
  obtain ⟨v, hv, hs⟩ := hd x hx
  have h0 := (norm_nonneg _).trans (hb _ (hu.add_smul hx hv ht) hs)
  refine (AbsorptionTest.boundsOn (fun x => ‖f x‖) U).absorb_max h0 ht
    ⟨B, fun _ => hf.norm_le hu⟩ ?_ x hx
  intro r _ hr y hy
  obtain ⟨v, hv, hs⟩ := hd y hy
  have he := (hf.rebind hu hr hy hv).norm_sub_le ht (by simp : ‖(0 : 𝓡)‖ < 1)
  rw [zero_smul, add_zero, sub_zero] at he
  trop [he, hb _ (hu.add_smul hy hv ht) hs]

omit [CompleteSpace E] [IsUltrametricDist E] in
lemma tate_line (hf : DiscMap 𝓡 U P f B) (hx : x ∈ U)
    {r : ℝ} (hr : 0 < r) (hv : cpowN r • v ∈ P) :
    IsTate (fun t : 𝓡 => f (x + t • v)) := by
  have h : ‖(cpowN r)⁻¹‖ < 1 := by trop [lin% hr]
  refine ((hf hx hv).tate h).congr fun t _ => ?_
  rw [mul_comm, mul_smul, inv_smul_smul₀ (cpowN_pos _).ne']

lemma fd_map (hu : DiscRegion 𝓡 U P) (hf : DiscMap 𝓡 U P f B)
    {r : ℝ} (hv : cpowN r • v ∈ P) :
    DiscMap 𝓡 U P (fun x => fderiv 𝓡 f x v) (exp (-r) * B) := by
  intro x hx y hy
  rw [← norm_cpowN, cpowN_neg]
  refine (((hf.fderiv_apply hu hv) hx hy).const_smul _).congr fun _ _ => ?_
  dsimp only
  rw [map_smul, inv_smul_smul₀ (cpowN_pos _).ne']

lemma move_normal (x : AsymptoticVector3) (t : 𝓡) :
    (x + t • asymptoticUnitVec 1 : AsymptoticVector3) 1 = x 1 + t := by simp [asymptoticUnitVec]

lemma nodes_pos : UnitNodes (fun i : ℕ => ((i + 1 : ℕ) : 𝓡)) :=
  unitNodes_natCast.comp (v := fun i => i + 1) (fun _ _ h => Nat.succ.inj h)

lemma nodes_norm (i : ℕ) : ‖((i + 1 : ℕ) : 𝓡)‖ = 1 :=
  norm_natCast_col (Nat.succ_ne_zero _)

/-- Normal projection to the aperture plane. -/
def foot (x : AsymptoticVector3) := x - x 1 • asymptoticUnitVec 1
lemma foot_normal (x) : foot x 1 = 0 := by simp [foot, asymptoticUnitVec]
lemma from_foot (x) : foot x + x 1 • asymptoticUnitVec 1 = x := sub_add_cancel ..

namespace Window
variable (w : Window A)

/-- Analytic bound on the enlarged patch. -/
abbrev Local (f : AsymptoticVector3 → E) (B : ℝ) :=
  DiscMap 𝓡 w.patch w.steps f B

omit [CompleteSpace E] [IsUltrametricDist E] in
lemma line_test (hf : w.Local f B) (hx : x ∈ w.test)
    (hv : ‖v‖ ≤ exp (w.s + A.ω)) :
    IsTate (fun t : 𝓡 => f (x + t • v)) := by
  apply tate_line hf (w.test_patch hx) A.ω_pos
  change ‖cpowN A.ω • v‖ ≤ _
  trop [A.budget, hv]

lemma band_bound {G : Grid} {σ : 𝓡} (hg : G.Valid A σ)
    (hf : DiscMap 𝓡 (w.band σ) w.smallSteps f B)
    (hb : ∀ x ∈ w.band σ, x ∈ G.sites → ‖f x‖ ≤ b)
    (hx : x ∈ w.band σ) : ‖f x‖ ≤ b :=
  dense_bound (w.band_region σ) hf (by trop [A.budget])
    (fun _ => w.band_dense hg) hb hx

lemma foot_test (hx : x ∈ w.test) : foot x ∈ w.test := by
  rw [foot, sub_eq_add_neg]
  apply w.test_add_small hx
  rw [norm_neg, norm_smul, norm_asymptoticUnitVec, mul_one]
  exact w.test_depth hx

/-- Extend receiver-grid estimates to the testing box. -/
lemma test_bound {G : Grid} (hg : G.Valid A 1) (hf : w.Local f B)
    (hb : ∀ x ∈ w.test, x ∈ G.sites → ‖f x‖ ≤ b)
    (hx : x ∈ w.test) : ‖f x‖ ≤ b := by
  have hband : DiscMap 𝓡 (w.band 1) w.smallSteps f B :=
    fun _ hz _ hv => hf (w.test_patch hz.1) <| show _ ≤ exp (w.s + A.β) from
      le_trans hv (by trop [A.budget])
  have ht := w.line_test hf (w.foot_test hx) (v := cpowN w.s • asymptoticUnitVec 1)
    (by trop [norm_asymptoticUnitVec (1 : Fin 3), A.budget])
  -- Test on the normal line: `x` is in its unit disc, and we have bounds
  -- at the positive integer nodes by the band interpolation already done.
  have he : x = foot x + (x 1 / cpowN w.s) • cpowN w.s • asymptoticUnitVec 1 := by
    rw [← mul_smul, div_mul_cancel₀ _ (cpowN_pos _).ne', from_foot]
  rw [he]
  refine ht.norm_le nodes_pos (fun i => ?_) (by trop [w.test_depth hx])
  apply w.band_bound hg hband (fun _ hy => hb _ hy.1)
  rw [← mul_smul]
  refine ⟨w.test_add_small (w.foot_test hx)
    (by trop [norm_asymptoticUnitVec (1 : Fin 3), nodes_norm i]), ?_, ?_⟩
  · rw [move_normal, foot_normal, zero_add, norm_mul, nodes_norm, norm_cpowN, one_mul]
  · rw [move_normal, foot_normal, zero_add, one_mul]
    exact mul_pos (by positivity) (cpowN_pos _)

lemma test_region : DiscRegion 𝓡 w.test (box w.s (w.s + A.ω)) where
  nhds := (isOpen_box ..).mem_nhds zero_mem_box
  add_smul {_ _} hx hv {_} ht := w.test_add hx (smul_mem_box hv ht.le)

lemma test_fd (hf : w.Local f B)
    (hb : ∀ x ∈ w.test, ‖f x‖ ≤ b)
    (hx : x ∈ w.test) (hv : ‖v‖ ≤ 1) : ‖fderiv 𝓡 f x v‖ ≤ exp (-w.s) * b := by
  have h : DiscMap 𝓡 w.test (box w.s (w.s + A.ω)) f B :=
    fun _ hx _ hv => hf (w.test_patch hx) (hv.1.trans (by trop [A.budget]))
  have hs : ‖cpowN w.s • v‖ ≤ exp w.s := by trop [hv]
  have hp : cpowN w.s • v ∈ box w.s (w.s + A.ω) :=
    ⟨hs.trans (by trop [A.budget]), (norm_le_pi_norm _ _).trans hs⟩
  exact (fd_map w.test_region (h.rebind w.test_region hb) hp).norm_le w.test_region hx

lemma local_fd (hf : w.Local f B) (hv : ‖v‖ ≤ 1) :
    w.Local (fun x => fderiv 𝓡 f x v) (exp (-w.s) * B) :=
  fd_map w.region hf (by change ‖cpowN w.s • v‖ ≤ _; trop [A.budget, hv])

end Window

namespace Aperture
variable (A)

def wide : Set AsymptoticVector3 := box (-A.q - 2 * A.β) (-2 * A.β)

def coreSteps : Set AsymptoticVector3 := box (-1000 * A.q) (-2 * A.β)

/-- Analytic on the aperture, at the scale used for our reader. -/
abbrev Wide (f : AsymptoticVector3 → E) (B : ℝ) :=
  DiscMap 𝓡 A.domain A.wide f B

lemma core_wide : A.coreSteps ⊆ A.wide :=
  fun _ hx => ⟨hx.1, hx.2.trans (by trop [A.budget])⟩

lemma wide_domain : A.wide ⊆ A.domain :=
  fun _ hx => ⟨hx.1.trans (by trop [A.budget]), hx.2.trans (by trop [A.budget])⟩

lemma region : DiscRegion 𝓡 A.domain A.wide where
  nhds := (isOpen_box ..).mem_nhds zero_mem_box
  add_smul {_ _} hx hv {_} ht := add_mem_box hx (smul_mem_box (A.wide_domain hv) ht.le)

lemma core_region : DiscRegion 𝓡 A.core A.coreSteps where
  nhds := (isOpen_box ..).mem_nhds zero_mem_box
  add_smul {x v} hx hv {t} ht := by
    constructor
    · trop [hx.1, hv.1, ht, A.budget]
    · rw [Pi.add_apply, Pi.smul_apply]
      trop [hx.2, hv.2, ht]

lemma step_core (hv : ‖v‖ ≤ exp (-1000 * A.q)) : v ∈ A.coreSteps :=
  ⟨hv.trans (by trop [A.budget]), (norm_le_pi_norm _ _).trans hv⟩

lemma foot_plane (hx : x ∈ A.core) : foot x ∈ A.plane := by
  refine ⟨?_, foot_normal _⟩
  unfold foot
  trop [hx.1, hx.2, norm_asymptoticUnitVec (1 : Fin 3), A.budget]

omit [CompleteSpace E] [IsUltrametricDist E] in
lemma wide_local (hf : A.Wide f B) (w : Window A) : w.Local f B := by
  intro x hx v hv
  change ‖v‖ ≤ _ at hv
  exact hf (w.near_domain (w.patch_near hx)) (show v ∈ A.wide from
    ⟨hv.trans (by trop [A.budget, w.scale]),
      (norm_le_pi_norm v 1).trans (by trop [A.budget, w.scale, hv])⟩)

omit [CompleteSpace E] [IsUltrametricDist E] in
lemma wide_core (hf : A.Wide f B) : DiscMap 𝓡 A.core A.coreSteps f B :=
  fun _ hx _ hv => hf (A.core_subset_domain hx) (A.core_wide hv)

/-- Coverage in the third direction as provided by pivoting. -/
def Cover (P : Window A → Prop) : Prop :=
  ∀ z ∈ A.plane, ∃ w, P w ∧ ∃ t : 𝓡, ‖t‖ ≤ exp (-0.3 * A.q) ∧ w.z = z + t • asymptoticUnitVec 2

/-- Global interpolation from receiver grids in good windows. -/
lemma cover_bound {G : Grid} (hg : G.Valid A 1)
    {P : Window A → Prop} (hc : A.Cover P) (hf : A.Wide f B)
    (hb : ∀ w, P w → ∀ x ∈ w.test, x ∈ G.sites → ‖f x‖ ≤ b)
    (hx : x ∈ A.core) : ‖f x‖ ≤ b := by
  -- Access a testing box by a very small displacement in the third direction:
  -- choose box near the foot, translate, then restore the normal component,
  -- which is much smaller than the testing radius.
  let t := cpowN (-A.β)
  have ht : ‖t‖ < 1 := by unfold t; trop [A.budget]
  let S := {y | ∃ w, P w ∧ y ∈ w.test}
  refine dense_bound A.core_region (A.wide_core hf) ht (S := S) ?_ ?_ hx
  · intro y hy
    obtain ⟨w, hw, r, hr, hz⟩ := hc _ (A.foot_plane hy)
    refine ⟨t⁻¹ • r • asymptoticUnitVec 2, ⟨?_, ?_⟩, w, hw, ?_⟩
    · unfold t
      trop [hr, norm_asymptoticUnitVec (2 : Fin 3), A.budget]
    · simp [asymptoticUnitVec, Real.exp_nonneg]
    · rw [smul_inv_smul₀ (cpowN_pos _).ne', ← from_foot y, add_right_comm, ← hz]
      exact w.test_add_small w.z_test
        (by trop [hy.2, norm_asymptoticUnitVec (1 : Fin 3), A.budget, w.scale])
  · rintro y _ ⟨w, hw, hy⟩
    exact w.test_bound hg (A.wide_local hf _) (hb w hw) hy

end Aperture
end

section

/-! ## Tools for testing on lines -/

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Affine path of specified direction. -/
def Drift (x : 𝓡 → X) (v : X) : Prop :=
  ∃ p, x = fun t => p + t • v

theorem Drift.line (p v : X) : Drift (fun t => p + t • v) v := ⟨p, rfl⟩

theorem Drift.const (p : X) : Drift (fun _ => p) 0 := ⟨p, by simp⟩

theorem Drift.pair {x : 𝓡 → X} {y : 𝓡 → Y} {v w}
    (hx : Drift x v) (hy : Drift y w) : Drift (fun t => (x t, y t)) (v, w) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  exact ⟨(p, q), rfl⟩

variable {A B : ℝ}

/-- Analytic-disc bound from jets; only needed on the line. -/
theorem Drift.disc {X₀ Y₀ : ℕ → Type} [Model X X₀]
    [ModelVectorSpace X X₀] [Model Y Y₀] [ModelVectorSpace Y Y₀]
    {x : 𝓡 → X} {v : X} {P U} {f : X → Y} (hx : Drift x v)
    (hu : IsOpen U) (hf : RegularOn f U) (hm : ∀ t, ‖t‖ < 1 → x t ∈ U)
    (hj : ∀ t, ‖t‖ < 1 → JetBound P f (x t) A) (hv : v ∈ P) :
    BDisc (fun t => f (x t)) A := by
  obtain ⟨x, rfl⟩ := hx
  exact BDisc.of_cjet_line' hu hf hv hm hj

theorem Drift.bound [IsUltrametricDist X]
    {x : 𝓡 → X} {v} (hx : Drift x v) (h : ∀ t, ‖t‖ < 1 → ‖x t‖ ≤ A) :
    BDisc x A := by
  obtain ⟨p, rfl⟩ := hx
  exact (Disc.line p v).bdisc h

variable {F G : 𝓡 → AsymptoticMatrix3} {g : 𝓡 → AsymptoticVector3}

theorem disc_trans (h : BDisc F A) : BDisc (fun t => (F t)ᵀ) A :=
  .of_entry h.nonneg fun i j => h.entry j i

theorem disc_mm (h : BDisc F A) (k : BDisc G B) :
    BDisc (fun t => F t * G t) (A * B) :=
  (h.disc.matMul k.disc).bdisc fun _ ht => norm_matMul_le_of_le (h.norm_le ht) (k.norm_le ht)

theorem disc_mv (h : BDisc F A) (k : BDisc g B) :
    BDisc (fun t => F t *ᵥ g t) (A * B) :=
  (h.disc.mulVec k.disc).bdisc fun _ ht => norm_mulVec_le_of_le (h.norm_le ht) (k.norm_le ht)

end

/-!
## Least squares with matrix measurements

A common wrapper for two uses of least squares in recovery:
regularizing the source coefficients by probes, and reading the
final conormal system.

In each, an unknown in a submodule should solve an overdetermined
system with small residual. The system is finite, has coercive response,
and depends analytically on the site (whereas we may have no analytic
information about the unknown we are looking for).

We obtain a least squares estimate: it must be close to *any* good
approximate solution there, and we have analytic bounds on the estimate
throughout the domain.
-/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- We measure `response + datum` and want it to vanish. -/
structure Gauge (W : Submodule 𝓡 X) (ι : Type) where
  response : AsymptoticVector3 → ι → X →ₗ[𝓡] AsymptoticMatrix3
  datum : AsymptoticVector3 → ι → AsymptoticMatrix3

namespace Gauge
open LeastSquares

variable {W : Submodule 𝓡 X} {ι : Type} (g : Gauge W ι)

/-- Response is coercive with constant 1 on the submodule of unknowns. -/
def Detects (x : AsymptoticVector3) : Prop :=
  ∀ z ∈ W, ∀ ε, 0 ≤ ε → (∀ i, ‖g.response x i z‖ ≤ ε) → ‖z‖ ≤ ε

/-- Flatten for least squares on the submodule. -/
def flat (x : AsymptoticVector3) : W →ₗ[𝓡] (ι × Fin 3 × Fin 3 → 𝓡) where
  toFun z ij := g.response x ij.1 z ij.2.1 ij.2.2
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

def rhs (x : AsymptoticVector3) (ij : ι × Fin 3 × Fin 3) : 𝓡 :=
  -g.datum x ij.1 ij.2.1 ij.2.2

variable [Fintype ι] {x : AsymptoticVector3}

theorem coercive (h : g.Detects x) : Coercive (g.flat x) :=
  fun z => h z z.2 _ (norm_nonneg _) fun i =>
    (Matrix.norm_le_iff (norm_nonneg _)).mpr fun j k =>
      norm_le_pi_norm (g.flat x z) (i, j, k)

variable [FiniteDimensional 𝓡 X]

/-- Least squares estimate at each location. -/
def estimate (x : AsymptoticVector3) : X := (solve (g.flat x) (g.rhs x)).1

theorem estimate_mem : g.estimate x ∈ W :=
  (solve (g.flat x) (g.rhs x)).2

theorem close (h : g.Detects x) {z} (hz : z ∈ W) {ε} (he : 0 ≤ ε)
    (he' : ∀ i, ‖g.datum x i + g.response x i z‖ ≤ ε) :
    ‖g.estimate x - z‖ ≤ ε := by
  refine (error (g.coercive h) (g.rhs x) ⟨z, hz⟩).trans ?_
  rw [pi_norm_le_iff_of_nonneg he]
  rintro ⟨i, j, k⟩
  change ‖-g.datum x i j k - g.response x i z j k‖ ≤ ε
  rw [← neg_add', norm_neg]
  exact (Matrix.norm_le_iff he).mp (he' i) j k

variable {U P Q : Set AsymptoticVector3}

theorem ni {X₀ : ℕ → Type} [Model X X₀] [ModelVectorSpace X X₀]
    (h : ∀ x ∈ U, g.Detects x)
    (hr : ∀ z i, NearlyInternalOn (fun x => g.response x i z) U)
    (hd : ∀ i, NearlyInternalOn (fun x => g.datum x i) U) :
    NearlyInternalOn g.estimate U :=
  ni_solve (f := g.rhs) (fun x hx => g.coercive (h x hx))
    (fun z ij => (hr z ij.1).entry ij.2.1 ij.2.2)
    (fun ij => ((hd ij.1).entry ij.2.1 ij.2.2).neg) W.subtype

/-- Shrink directions to account for the possible size of the response.
The larger measured-data bound does not affect the shrink factor. -/
theorem disc [IsUltrametricDist X] {a B : ℝ}
    (h : ∀ x ∈ U, g.Detects x) (ha : 1 ≤ exp a) (hb : 0 ≤ B)
    (hr : ∀ z, ‖z‖ ≤ 1 → ∀ i, DiscMap 𝓡 U P (fun x => g.response x i z) (exp a))
    (hd : ∀ i, DiscMap 𝓡 U P (fun x => g.datum x i) B)
    (hq : ∀ v ∈ Q, cpowN a • v ∈ P) :
    DiscMap 𝓡 U Q g.estimate B := by
  intro x hx v hv
  -- Work first with the larger direction, then shrink the parameter in bdisc_solve.
  let s := (cpowN a)⁻¹
  let y (t : 𝓡) := x + t • (cpowN a • v)
  have h0 : Coercive (g.flat (y 0)) := by
    simpa [y] using g.coercive (h x hx)
  have hs : ‖s‖ * exp a ≤ 1 := by unfold s; trop
  have hw := hq v hv
  have hz := bdisc_solve (F := fun t => g.flat (y t)) (f := fun t => g.rhs (y t)) ha hb hs h0
    (fun z hz ij => (hr z hz ij.1 hx hw).entry ij.2.1 ij.2.2)
    (fun ij => ((hd ij.1 hx hw).entry ij.2.1 ij.2.2).neg)
  have he (t) : y (s * t) = x + t • v := by
    unfold y s
    rw [smul_smul, mul_comm _ t, inv_mul_cancel_right₀ ((cpowN_pos _).ne')]
  simp only [he] at hz
  exact hz.contract W.subtype fun _ => le_rfl

end Gauge
end

end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes
