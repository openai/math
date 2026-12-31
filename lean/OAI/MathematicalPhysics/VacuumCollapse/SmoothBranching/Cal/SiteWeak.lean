module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleTransfer

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Weak transfer of headers

The placement and beaming steps use weaker comparisons than classical
smooth perturbation theory:

* basic support, periodicity and regularity, C⁰ metric convergence;
* damping, which among other ways can be ensured via `Lite`;
* W^{1,4} difference control for Killing witnesses;
* corrected `Weak` comparison **on the fake**, and `Plus` near the
  pin trajectory.

We encode this as fixed-period transfer at a tangency, with associated
tracking conclusions. We do not need, e.g., a `Lite` comparison everywhere
on actual rays. Cf. M, Xl–Xm, Ho of Smooth branching.

We also state an I chamber tracking criterion that works in the presence
of repetitions with unbounded period, given that we already have headers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Geometry Bichar Cyl Ultra
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-! ## Input conditions -/

/-- Weak shell comparison (not including damping, witness or pin tests). -/
structure WeakShell (φ : Farm) (r : ℝ) (s : Hy Shell) (c : Hy Corr) (s₀ : Shell) :
    Prop where
  same : Ev (s.p = s₀.p)
  coated : Ev (Coated φ s)
  tends : TendsCOn 0 uf (fun _ => s.g) s₀.g X
  tends_f : TendsCOn 0 uf (fun _ => s.f) s₀.f X
  corr_echo : Ev (Echo s₀.p c.fwd ∧ Echo s₀.p c.bwd)
  corr_regular : Ev (∀ z ∈ Sector.stage r, c.Regular (φ.θ.G + 5 : ℕ) z)
  weak_f : ∃ U, Sector.stage r ⊆ U ∧ Weak uf (fun _ => met s.f) @c (met s₀.f) U

/-- Testing region for the Killing witnesses. -/
def wardRegion : Set (V 4) := ofI '' {z | 0.098 < rad (sp z)}

/-- Derivative test. -/
def W14 (g : Hy Fabric) (g₀ : Fabric) : Prop :=
  ∀ K, IsCompact K → K ⊆ wardRegion →
    Near (𝓝 0) (∫ x in K, ‖fderiv ℝ g x - fderiv ℝ g₀ x‖ ^ 4)

lemma wardRegion_subset : wardRegion ⊆ X := by
  rintro _ ⟨z, -, rfl⟩
  exact ofI_ne z

open MeasureTheory in
lemma W14.of_tends {g : Hy Fabric} {g₀ : Fabric}
    (h : TendsCOn 1 uf @g g₀ wardRegion) :
    W14 g g₀ := by
  intro K hK hsub
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε / (volume.real K + 1)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hlt : c * volume.real K < ε := by
    rw [show ε = c * (volume.real K + 1) from
      (div_mul_cancel₀ ε (by positivity)).symm]
    gcongr
    exact lt_add_one _
  have he : Ev (∀ x ∈ K, ‖‖fderiv ℝ g x - fderiv ℝ g₀ x‖ ^ 4‖ ≤ c) := by
    apply hK.eventually_forall_within
    intro x hx
    apply Eventually.filter_mono (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
    have d := (h x (hsub hx)).fderiv_right (m := 0) (by decide)
    exact (((d.tendsto.sub (d.contDiffAt.continuousAt.tendsto.comp tendsto_snd)).norm.pow 4).norm)
      (ge_mem_nhds (by simpa using hc))
  filter_upwards [he] with i hi
  rw [dist_zero_right]
  exact lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hi) hlt

/-- Full corrected comparison near a pin orbit. -/
def PinPlusX (s : Hy Shell) (c : Hy Corr) (s₀ : Shell) (e₀ : Phase) : Prop :=
  ∃ U, (∀ t, ofE (tx t (ray s₀.e 0 e₀ t).1) ∈ U) ∧
    Plus uf (fun _ => met s.f) @c (met s₀.f) U

namespace WeakShell

variable {φ : Farm} {r : ℝ} {s : Hy Shell} {c : Hy Corr} {s₀ : Shell}
    (h : WeakShell φ r s c s₀)
include h

lemma same_P : Ev (s.P = s₀.P) :=
  h.same.mono fun hp => by rw [Shell.P, hp]

lemma chamber_i : TendsCOn 0 uf (fun _ => s.i) s₀.i univ :=
  tendsCOn_back (by decide) h.tends .i

lemma chamber_fi : TendsCOn 0 uf (fun _ => s.fi) s₀.fi univ :=
  tendsCOn_back (by decide) h.tends_f .i

lemma chamber_e : TendsCOn 0 uf (fun _ => s.e) s₀.e univ :=
  tendsCOn_back (by decide) h.tends .e

end WeakShell

/-! ## Tracking in I -/

/-- Chamber hypothesis allowing unbounded integer multiples of a seed period.
Test `Weak` on recentering at those seed seams. Here `c` is a **chamber**
correction. The `r` in `Header` is separate from this shell radius `R`. -/
structure ICycle (s : Hy Shell) (c : Hy Corr) (s₀ : Shell) (R : ℝ) : Prop where
  lo : 0.112 ≤ R
  hi : R ≤ Sector.R
  multiple : Ev (∃ n : ℕ, n * s₀.P = s.P)
  periodic : Ev (c.shift s.P = c)
  regular : Ev (∀ z ∈ shell 0 R, c.Regular 5 z)
  seam (n : Hy ℤ) : ∃ U, shell 0 R ⊆ U ∧
    Weak uf (fun _ => Bichar.shift (n * s₀.P) s.fi)
      (fun _ => c.shift (n * s₀.P)) s₀.fi U

/-- Tracking a reference geometry around a time shift. -/
structure ISeam (s : Hy Shell) (c : Hy Corr) (τ : Hy ℝ) (s₀ : Shell) (R : ℝ) :
    Prop extends Sheet.ArenaWindow R s.sheet s.fi c τ s₀.sheet s₀.fi where
  ordinary : Sheet.Tracks 0 s.sheet τ s₀.sheet
  src : Sheet.Follows s.src τ s₀.src
  sink : Sheet.Follows s.sink τ s₀.sink
  red : Sheet.Follows s.red τ s₀.red

/-- Uniform tracking and north-south behavior. -/
structure ITracks (s : Hy Shell) (c : Hy Corr) (s₀ : Shell) (R : ℝ) : Prop where
  cycle : ICycle s c s₀ R
  seam (n : Hy ℤ) : ISeam s c (n * s₀.P) s₀ R
  rolls : Sheet.Rolls R s.sheet s.fi c
  wedge : ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ Ev (Sheet.Wedge s.fi c s.sheet (-1) 1 T ε)
  backward {t t' : Hy ℝ} {x : Hy (V 3)} : Near atBot (t' - t) → Ev (rad x = 1) →
    ¬ Near (𝓝 0) (dist x (s.sink t)) →
    Near (𝓝 0) (dist (s.sheet.step s.fi t x t') (s.src t'))
  forward {t t' : Hy ℝ} {x : Hy (V 3)} : Near atTop (t' - t) → Ev (rad x = 1) →
    ¬ Near (𝓝 0) (dist x (s.src t)) →
    Near (𝓝 0) (dist (s.sheet.step s.fi t x t') (s.sink t'))

lemma ITracks.zero {s : Hy Shell} {c : Hy Corr} {s₀ : Shell} {R : ℝ}
    (h : ITracks s c s₀ R) : ISeam s c 0 s₀ R := by
  simpa only [Int.cast_zero, zero_mul] using h.seam 0

class ICycleAPI [SiteCore] : Prop where
  transfer {s : Hy Shell} {c : Hy Corr} {s₀ : Shell} {R : ℝ} {φ : Farm} {r₀ : ℝ} :
    ICycle s c s₀ R → Header φ r₀ s₀ → Ev (∃ φ' r, Header φ' r s) →
    ITracks s c s₀ R

namespace ICycle
export ICycleAPI (transfer)
end ICycle

/-! ## Fixed period transfer -/

/-- Correction for weak transfer in chamber I. -/
def iCorr (s : Shell) (c : Corr) (s₀ : Shell) : Corr :=
  backCorr .i s₀.f s.f c

/-- Correction in E, used only away from the dirt. -/
def eCorr (s : Shell) (c : Corr) (s₀ : Shell) : Corr :=
  backCorr .e s₀.f s.f c

variable [SiteCore]

/-- Tracking data typically arising *after* a transfer of the header itself.
Corrections are specified separately for physical, I and E charts (compare
`iCorr` and the simpler strong case where we use identity corrections). -/
structure HeaderLimit (φ : Farm) (r : ℝ) (s : Hy Shell) (c ci ce : Hy Corr) (s₀ : Shell) :
    Prop extends WeakShell φ r s c s₀ where
  seed : Header φ r s₀
  header : Ev (Header φ r s)
  weak_fi : Weak uf (fun _ => s.fi) @ci s₀.fi {z | rad (sp z) < 0.14}
  weak_i : Weak uf (fun _ => s.i) @ci s₀.i {z | rad (sp z) ∈ Ioo φ.rho 0.14}
  weak_e : Weak uf (fun _ => s.e) @ce s₀.e {z | rad (sp z) ∈ Ioo 0.112 r}
  inside : Ev (∀ z ∈ Cyl.inside,
    ci.fwd z = c.fwd (ofI z) ∧ ci.bwd z = c.bwd (ofI z))
  tracking : ITracks s ci s₀ Sector.R
  red : TendsCOn 0 uf (fun _ => s.red) s₀.red univ
  near_κ : Near (𝓝 s₀.κ) s.κ
  near_k : Near (𝓝 s₀.k) s.k
  near_b : Near (𝓝 (s₀.rates φ.θ.a).b) (s.rates φ.θ.a).b
  edgeRepeat : EdgeRepeat s.e s₀.P ce s₀.e s₀.P World.rim World.stop φ.θ.G
  spread {δ : ℝ} : 0 ≤ δ → Sector.Spread φ.rho φ.ok s₀.sheet s₀.fi δ →
    Ev (Sector.Spread φ.rho φ.ok s.sheet s.fi δ)

class HeaderWeak : Prop where
  weakLimit {φ : Farm} {r : ℝ} {s : Hy Shell} {s₀ : Shell} {c : Hy Corr} {e₀ : Phase} :
    Header φ r s₀ → (φ.pinned = true → Pin.Tangency s₀.e s₀.P φ.K e₀) →
    WeakShell φ r s c s₀ → (φ.pinned = true → PinPlusX s c s₀ e₀) →
    Ev (Damping.Ma (1.01 / φ.θ.S) s.g) →
    W14 s.g s₀.g →
    HeaderLimit φ r s c (iCorr s c s₀) (eCorr s c s₀) s₀ ∧
    (φ.pinned = true → PinPlus s.e (eCorr s c s₀) s₀.e s₀.P e₀)
  strongLimit {φ : Farm} {r : ℝ} {s : Hy Shell} {s₀ : Shell} :
    Header φ r s₀ → StrongShell φ uf (@s) s₀ →
    HeaderLimit φ r s Corr.unit Corr.unit Corr.unit s₀

namespace Header
export HeaderWeak (weakLimit strongLimit)
end Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
