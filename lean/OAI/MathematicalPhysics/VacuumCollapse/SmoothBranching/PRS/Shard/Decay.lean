module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Tube
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Optical tests: Fourier decay

Ordinary finite-reserve Fourier estimates (PRS III.D kernel design).
After definitions, the first part of the file leads to `plain_estimate`,
for tester data with no singular source at launch:

* The elliptic test parametrix, by simple iteration (`Division.solve`).
* Paying for smooth parameter derivatives by interpolating between
  value estimates and crude (localized) tester derivative bounds.
* The estimates themselves. In exiting caps we use `Tube.rapid`.

For the proof we work with ultrapower data of limited costs; the ordinary
results follow by uniformizing (`rate_uniform`).

The rest leads to `contact_estimate`, where there is a straightened, axial
source:

* Preparations for varying the frequency in a short line.
  `Shift.expansion`: parametrix with joint estimates in scaled frequency
  and original parameters. `Dither.Fine`: how to gain from frequency
  differences.
* Plane kernel. We cut off the log, write it as a scale average of smooth
  bumps, and compute its Fourier normalization without distribution theory.
* Axial Fourier bounds, used for the terms coming from the source and also
  for the model being subtracted.
* Pricing the difference after model subtraction.
  In elliptic caps: exact cancellation (`Mark.error_formula`) between the
  leading parametrix term and the model, up to small errors. Spatial symbol
  behavior for the surviving lower order parametrix term (`Mark.fine`).
  In exiting caps: rapid decay, including for the model.
  Thus, after spatial frequency differences of order `l`, we get a decay
  power `3+l`, with additional axial decay, even for parameter derivatives.

Both estimates are uniform in terms of the frame (plus, at contact, the
window and the differencing step), orders, ambient dimensions/types and
cost bounds, independently of the particular realizations of the optical
caps. `Synthesis` uses them for reconstruction
by Fourier series.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Set Filter WJ Ultra Metric MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed FastComplex

sb_fix_matrix

/-! ## Definitions for `plain_estimate` and `contact_estimate` -/

@[expose] public section

section
variable {E : Type} [NormedAddCommGroup E]

/-- Uniformly positive frequency gauge. -/
def bracket (q : E) : ℝ := 1 + ‖q‖

theorem bracket_one (q : E) : 1 ≤ bracket q := le_add_of_nonneg_right (norm_nonneg _)

theorem bracket_pos (q : E) : 0 < bracket q := zero_lt_one.trans_le (bracket_one q)

end

variable {Θ I : Type} [Fintype I] {n : ℕ}

abbrev Screen (Θ I : Type) := Θ × V 4 → I → ℂ

/-- Tester pairing with one plane wave in label space. -/
def Data.tone (s : Data Θ I n) (q : V n) (θ : Θ) : ℂ :=
  s.w θ (sectionAt θ (twist 1 (s.phase q) s.χ))

/-- Constant step, iterated. -/
def diff (v : V n) (f : V n → Θ → ℂ) : ℕ → V n → Θ → ℂ
  | 0 => f
  | l+1 => fun q => diff v f l (q+v) - diff v f l q

namespace Plane

local notation "τ" => (2 * Real.pi)

def bump : ContDiffBump (0 : ℝ) := ⟨1/20, 1/10, by norm_num, by norm_num⟩

/-- Compact plane singularity. -/
def kernel (x : V 2) : ℝ := -bump (rad x) * (Real.log (rad x) / τ)

/-- Its Fourier transform, plus sign. -/
def hat (q : V 2) : ℂ := ∫ x, cis 1 (q ⬝ᵥ x) * kernel x

end Plane

/-- Fourier transform (plus sign) in the axial coordinate. -/
def axial (c : Θ × ℝ → ℂ) (η : ℝ) (θ : Θ) : ℂ :=
  ∫ r, cis η r * c (θ, r)

/-- Pair the amplitude with the source density along the source, on its
localized contact interval. -/
def Window.reading (w : Window) (edge : Θ × ℝ → V 4) (b : Θ × ℝ → I → ℂ)
    (a : Screen Θ I) (z : Θ × ℝ) : ℂ :=
  w.J.indicator (fun r => b (z.1, r) ⬝ᵥ a (z.1, edge (z.1, r))) z.2

/-- Contact coefficient, zero-extended. -/
def Mark.axis (s : Mark Θ I) (w : Window) :=
  w.reading s.edge s.b s.χ

/-- Model spectrum for the plane log times a contact coefficient. -/
def modelTone (c : Θ × ℝ → ℂ) (q : V 3) (θ : Θ) :=
  Plane.hat (sp q) * axial c (q 0) θ

/-- Residual spectrum: tester reading minus the model. -/
def Mark.remainder (s : Mark Θ I) (w : Window) (q : V 3) :=
  s.tone q - modelTone (s.axis w) q

/-- Decay weight for the residual after `l` frequency differences in
a spatial direction. -/
def tariff (l : ℕ) (q : V 3) :=
  (bracket q ^ (l+3))⁻¹ * (bracket (q 0) ^ 2)⁻¹

lemma tariff_pos (l q) : 0 < tariff l q :=
  mul_pos (inv_pos.mpr (pow_pos (bracket_pos _) _))
    (inv_pos.mpr (pow_pos (bracket_pos _) _))

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Smoothness to a specified order with bound. -/
structure RateAt (k : ℕ) (R : ℝ) (f : Θ → ℂ) (x : Θ) : Prop where
  cd : ContDiffAt ℝ k f x
  bound : jnorm k f x ≤ R

/-- Desired power of decay on all caps away from contact. -/
def power (k : ℕ) : ℕ := k + 8

/-- Rapid decay bounds for plain Fourier synthesis. -/
def Rapid (k : ℕ) (B : Set Θ) (L : ℝ) (f : V n → Θ → ℂ) : Prop :=
  ∀ q, ∀ θ ∈ B, RateAt k (L * (bracket q ^ power k)⁻¹) (f q) θ

/-- Decay with axial improvement at an indicated spatial difference order. -/
def DiffRate (k : ℕ) (B : Set Θ) (l : ℕ) (v : V 3) (L : ℝ) (f : V 3 → Θ → ℂ) : Prop :=
  ∀ q, ∀ θ ∈ B, RateAt k (L * tariff l q) (diff v f l q) θ

end

section

variable {I Θ : Type} [Fintype I] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-! ## Amplitude families -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth amplitude family of limited cost. Use with `P` open and `U` compact. -/
structure Thin (m : ℕ) (P : Hy (Set Θ)) (U : Set E)
    (a : Hy (Θ × E → F)) : Prop where
  off : Ev (∀ θ ∈ P, ∀ x ∉ U, a (θ, x) = 0)
  tame : Tame m (P ×ˢ U) a

variable {m : ℕ} {P : Hy (Set Θ)} {U : Set E} {a b : Hy (Θ × E → F)}

namespace Thin

theorem mono {j} (ha : Thin m P U a) (hj : j ≤ m) : Thin j P U a :=
  ⟨ha.off, ha.tame.mono hj⟩

theorem zero : Thin (F := F) m P U 0 := by
  constructor
  · exact .of_forall fun _ _ _ _ => rfl
  · exact tame_iff.mpr fun _ _ => Fee.std 0

theorem add (ha : Thin m P U a) (hb : Thin m P U b) : Thin m P U (a + b) := by
  constructor
  · filter_upwards [ha.off, hb.off] with _ h g
    intro θ ht x hx
    rw [Pi.add_apply, h θ ht x hx, g θ ht x hx, add_zero]
  · exact tame_iff.mpr fun _ hz => (ha.tame.at_fee hz).add (hb.tame.at_fee hz)

theorem smul {c : Hy ℝ} (ha : Thin m P U a) (hc : c ≲ 1) : Thin m P U (c • a) := by
  constructor
  · filter_upwards [ha.off] with _ h
    intro θ ht x hx
    rw [Pi.smul_apply, h θ ht x hx, smul_zero]
  · have h : ‖c‖ ≲ 1 := by simpa only [Real.norm_eq_abs] using hc.abs
    exact tame_iff.mpr fun _ hz => (Fee.const h).smul (ha.tame.at_fee hz)

theorem tests (ha : Thin m P U a) (hU : IsCompact U) :
    Ev (∀ θ ∈ P, Test U (sectionAt θ a)) := by
  filter_upwards [ha.off, ha.tame.cd] with _ off cd
  intro θ ht
  exact test_of_compact hU
    (fun x hx => cd_section (cd (θ, x) ⟨ht, hx⟩))
    (fun x hx => by_contra fun h => hx (off θ ht x h))

theorem near_off (ha : Thin m P U a) (hU : IsClosed U) (hP : Ev (IsOpen P)) :
    Ev (∀ z : Θ × E, z.1 ∈ P → z.2 ∉ U → a =ᶠ[𝓝 z] 0) := by
  filter_upwards [ha.off, hP] with _ off hp
  intro z ht hx
  exact ((hp.prod hU.isOpen_compl).eventually_mem (show z ∈ _ from ⟨ht, hx⟩)).mono
    fun _ hz => off _ hz.1 _ hz.2

theorem full (ha : Thin m P U a) (hU : IsClosed U) (hP : Ev (IsOpen P)) :
    Tame m (P ×ˢ univ) a := by
  refine tame_iff.mpr fun z hz => ?_
  have hp : Ev (z.1 ∈ P) := hz.mono (·.1)
  by_cases h : Ev (z.2 ∈ U)
  · exact ha.tame.at_fee (hp.and h)
  · apply Fee.of_zero
    filter_upwards [ha.near_off hU hP, hp, ev_not.mpr h] with _ off p h using off z p h

end Thin

end

variable {m : ℕ} {P : Hy (Set Θ)} {U : Set (V 4)} {a b : Hy (Screen Θ I)}
  {θ : Hy Θ}

theorem Thin.probe (ha : Thin m P U a) (hU : IsCompact U) (ht : Ev (θ ∈ P)) :
    Probe m U (sectionAt θ a) :=
  ⟨ht.mp ((ha.tests hU).mono fun h => h θ),
    fun x hx => (ha.tame.at_fee (x := (θ, x)) (ht.and hx)).slice⟩

/-! ## Elliptic test parametrix -/

namespace Division

section Step

variable (p : Coeff I) (φ : V 4 → ℝ)

def sym (x : V 4) := symbol (p x) (grad φ x)
def divide (a : Field I) (x : V 4) := (sym p φ x)⁻¹ • a x
def tail (N : ℝ) (b : Field I) (x : V 4) :=
  - (N⁻¹ • act p b x + Complex.I • transport p φ b x)

/-- Elliptic decomposition through order `j`. -/
def Step (N : ℝ) (j : ℕ) (a b r : Field I) : Prop :=
  twist N φ a = (N^2)⁻¹ • act p (twist N φ b) + (N^j)⁻¹ • twist N φ r

theorem tail_off (N : ℝ) {b : Field I} {x : V 4} (h : b =ᶠ[𝓝 x] 0) :
    tail p φ N b x = 0 := by
  rw [tail, act_off p h, transport_off p φ h, smul_zero, smul_zero, add_zero, neg_zero]

variable {p φ} {N : ℝ} {a b r : Field I}

theorem step_zero : Step p φ N 0 a 0 a := by
  rw [Step, show twist N φ (0 : Field I) = 0 from
    funext fun x => smul_zero (cis N (φ x)), act_zero, smul_zero,
    zero_add, pow_zero, inv_one, one_smul]

theorem step_one (hN : 1 ≤ N)
    (hb : Test U b) (hφ : ∀ x ∈ U, ContDiffAt ℝ ∞ φ x)
    (he : ∀ x, sym p φ x • b x = a x) :
    Step p φ N 1 a b (tail p φ N b) := by
  have hn := (lt_of_lt_of_le zero_lt_one hN).ne'
  unfold Step
  funext x
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, pow_one]
  by_cases hx : x ∈ U
  · rw [act_twist N p ((hφ x hx).of_le (by decide)) (hb.cd.contDiffAt.of_le (by decide))]
    rw [twist, twist, smul_comm (N^2)⁻¹ (cis N _), smul_comm N⁻¹ (cis N _), ← smul_add]
    have e (v : I → ℂ) : osc N • v = N • Complex.I • v := by
      rw [osc, mul_comm, mul_smul, Complex.coe_smul]
    congr 1
    rw [← he x, tail, e, smul_add, smul_add,
      inv_smul_smul₀ (pow_ne_zero 2 hn), smul_neg, smul_add]
    rw [sq, mul_inv, mul_smul, mul_smul, inv_smul_smul₀ hn]
    unfold sym
    abel
  · have z := hb.vanishes hx
    have zt := (hb.twist N hφ).vanishes hx
    rw [act_off p zt, twist, twist, tail_off p φ N z, ← he x, hb.off hx]
    simp

theorem step_trans {g s : Field I} {j}
    (h : Step p φ N 1 a b r) (h' : Step p φ N j r g s)
    (hb : Test U b) (hg : Test U g)
    (hφ : ∀ x ∈ U, ContDiffAt ℝ ∞ φ x) :
    Step p φ N (j+1) a (b + N⁻¹ • g) s := by
  have e : twist N φ (b + N⁻¹ • g) = twist N φ b + N⁻¹ • twist N φ g := by
    funext x
    simp only [twist, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [smul_comm _ N⁻¹]
  have l := hb.twist N hφ
  have q := (hg.twist N hφ).smul N⁻¹
  have ae : act p (twist N φ b + N⁻¹ • twist N φ g) =
      act p (twist N φ b) + act p (N⁻¹ • twist N φ g) :=
    funext fun _ => act_add p
      (l.cd.contDiffAt.of_le (by decide)) (q.cd.contDiffAt.of_le (by decide))
  unfold Step at *
  rw [h, h', e, ae, ← Complex.coe_smul N⁻¹ (twist N φ g), act_smul, Complex.coe_smul,
    pow_one, smul_add, smul_add, smul_comm (N^2)⁻¹ N⁻¹, add_assoc,
    pow_succ' N j, mul_inv, mul_smul]

theorem Step.eval {w : Functional I} {j}
    (h : Step p φ N j a b r) (hw : LinearOn U w)
    (hb : Test U b) (hr : Test U r)
    (hp : ∀ x ∈ U, ContDiffAt ℝ ∞ p x)
    (hφ : ∀ x ∈ U, ContDiffAt ℝ ∞ φ x) :
    w (twist N φ a) =
      (N^2)⁻¹ • source p w (twist N φ b) + (N^j)⁻¹ • w (twist N φ r) := by
  unfold Step at h
  have f := (hb.twist N hφ).act hp
  have g := hr.twist N hφ
  rw [h, hw.add (f.smul _) (g.smul _), hw.real_smul f, hw.real_smul g]
  rfl

end Step

/-- Conditions to solve elliptically in a compact launch set. -/
structure Elliptic (m : ℕ) (P : Hy (Set Θ)) (U : Set (V 4))
    (p : Hy (Θ × V 4 → LC I ℂ)) (φ : Hy (Θ × V 4 → ℝ)) : Prop where
  compact : IsCompact U
  coef : Tame m (P ×ˢ U) p
  phase : Tame m (P ×ˢ U) φ
  sym : ∀ z : Hy (Θ × V 4), Ev (z ∈ P ×ˢ U) →
    1 ≲ sym (sectionAt z.1 p) (sectionAt z.1 φ) z.2

def plan (p : Θ × V 4 → LC I ℂ) (φ : Θ × V 4 → ℝ) (a : Screen Θ I) : Screen Θ I :=
  fun z => divide (sectionAt z.1 p) (sectionAt z.1 φ) (sectionAt z.1 a) z.2

variable {p : Hy (Θ × V 4 → LC I ℂ)} {φ : Hy (Θ × V 4 → ℝ)}
  {N : Hy ℝ} {k : ℕ}

theorem Elliptic.cd (h : Elliptic m P U p φ) :
    Ev (∀ θ ∈ P, ∀ x ∈ U, ContDiffAt ℝ ∞ (sectionAt θ φ) x) :=
  h.phase.cd.mono fun h θ ht x hx =>
    cd_section (h (θ, x) ⟨ht, hx⟩)

theorem thin_plan (h : Elliptic m P U p φ) (hk : k+1 ≤ m)
    (ha : Thin k P U a) :
    Thin k P U (plan p φ a) := by
  constructor
  · filter_upwards [ha.off] with _ h
    intro θ ht x hx
    simp only [plan, divide, sectionAt, h θ ht x hx, smul_zero]
  · refine tame_iff.mpr fun z hz => ?_
    have s := ((h.coef.at_fee hz).mono (Nat.le_of_succ_le hk)).symbol
      ((h.phase.at_fee hz).mono hk).section_grad
    exact (s.inv (h.sym z hz)).smul (ha.tame.at_fee hz)

def rest (p : Θ × V 4 → LC I ℂ) (φ : Θ × V 4 → ℝ) (N : ℝ)
    (b : Screen Θ I) : Screen Θ I :=
  fun z => tail (sectionAt z.1 p) (sectionAt z.1 φ) N (sectionAt z.1 b) z.2

theorem thin_rest (h : Elliptic m P U p φ) (hk : k+2 ≤ m) (hN : Ev (1 ≤ N))
    (hb : Thin (k+2) P U b) :
    Thin k P U (rest p φ N b) := by
  constructor
  · filter_upwards [hb.tests h.compact] with _ h
    intro θ ht x hx
    exact tail_off _ _ _ ((h θ ht).vanishes hx)
  · refine tame_iff.mpr fun z hz => ?_
    have pp := (h.coef.at_fee hz).mono (by omega : k ≤ m)
    have f := hb.tame.at_fee hz
    have g := pp.section_transport ((h.phase.at_fee hz).mono hk) (f.mono (by omega))
    have hn : ‖N⁻¹‖ ≲ 1 := by simp only [Real.norm_eq_abs]; ugrow [hN]
    exact .neg (.add ((Fee.const hn).smul (pp.section_act f)) ((Fee.std Complex.I).smul g))

def Solution (P : Set Θ) (p : Θ × V 4 → LC I ℂ) (φ : Θ × V 4 → ℝ)
    (N : ℝ) (j : ℕ) (a b r : Screen Θ I) : Prop :=
  ∀ θ ∈ P, Step (sectionAt θ p) (sectionAt θ φ) N j
    (sectionAt θ a) (sectionAt θ b) (sectionAt θ r)

theorem initial (h : Elliptic m P U p φ) (hk : k+1 ≤ m) (hN : Ev (1 ≤ N))
    (ha : Thin k P U a) :
    Ev (Solution P p φ N 1 a (plan p φ a) (rest p φ N (plan p φ a))) := by
  have hs : Ev (∀ z ∈ P ×ˢ U, sym (sectionAt z.1 p) (sectionAt z.1 φ) z.2 ≠ 0) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h.sym z hz).nz (.of_forall one_ne_zero)
  filter_upwards [hN, (thin_plan h hk ha).tests h.compact, ha.tests h.compact, h.cd, hs]
    with _ hN tb ta cd hs
  intro θ ht
  refine step_one hN (tb θ ht) (cd θ ht) (fun x => ?_)
  by_cases hx : x ∈ U
  · exact smul_inv_smul₀ (hs (θ, x) ⟨ht, hx⟩) _
  · rw [(tb θ ht).off hx, (ta θ ht).off hx, smul_zero]

/-- Elliptic decomposition. With `j > 0`, the source amplitude is elementary
division plus a controlled correction of order `1/N`. -/
theorem solve (h : Elliptic m P U p φ) (hN : Ev (1 ≤ N))
    (j : ℕ) (hk : k + 2*j + 1 ≤ m) (ha : Thin (k + 2*j) P U a) :
    ∃ b r : Hy (Screen Θ I), Thin k P U b ∧ Thin k P U r ∧
      Ev (Solution P p φ N j a b r) ∧
      (0 < j → ∃ g : Hy (Screen Θ I), Thin k P U g ∧
        Ev (b = plan p φ a + N⁻¹ • g)) := by
  induction j generalizing a with
  | zero =>
    exact ⟨0, a, .zero, ha, .of_forall (fun _ _ => step_zero), by simp⟩
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hk ha
    have hb := thin_plan h hk ha
    obtain ⟨g, r, hg, hr, e, -⟩ := ih (by omega) (thin_rest h (by omega) hN hb)
    refine ⟨_, r, (hb.mono (by omega)).add (hg.smul (by ugrow [hN] : N⁻¹ ≲ 1)),
      hr, ?_, fun _ => ⟨g, hg, .of_forall rfl⟩⟩
    filter_upwards [initial h hk hN ha, e, hb.tests h.compact, hg.tests h.compact, h.cd]
      with _ init e tb tg cd
    intro θ ht
    exact step_trans (init θ ht) (e θ ht) (tb θ ht) (tg θ ht) (cd θ ht)

end Division

/-! ## Localized crude estimates -/

theorem cutoff [FiniteDimensional ℝ Θ] {x : Θ} {S : Set Θ} (h : S ∈ 𝓝 x) :
    ∃ b : Θ → ℝ, Test S b ∧ b =ᶠ[𝓝 x] 1 := by
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp h
  let f : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨f, ⟨f.contDiff, f.hasCompactSupport, f.tsupport_eq.subset.trans hs⟩, f.eventuallyEq_one⟩

/-- Infinitely close to the active region, with a collar for interpolation. -/
def Frame.Inner (fr : Frame Θ) (θ : Hy Θ) : Prop := ∃ x ∈ fr.P, Near (𝓝 x) θ

variable {fr : Frame Θ}

omit [NormedSpace ℝ Θ] in
theorem Frame.inner (h : Ev (θ ∈ fr.B)) : fr.Inner θ := by
  obtain ⟨x, hx, hh⟩ := near_of_isCompact fr.compact (h.mono fun hx => subset_closure hx)
  exact ⟨x, fr.BP hx, hh⟩

namespace Frame.Inner

omit [NormedSpace ℝ Θ] in
theorem mem (h : fr.Inner θ) : Ev (θ ∈ fr.P) := by
  obtain ⟨x, hx, hh⟩ := h
  exact hh.ev (fr.open_P.eventually_mem hx)

omit [NormedSpace ℝ Θ] in
theorem shift (h : fr.Inner θ) {z : Hy Θ} (hz : ‖z - θ‖ ≺ 1) : fr.Inner z := by
  obtain ⟨x, hx, hh⟩ := h
  rw [near_nhds_iff] at hh
  simp only [← dist_eq_norm] at hz
  exact ⟨x, hx, near_nhds_iff.mpr
    ((Bound.of_le (.of_forall dist_nonneg) (.of_forall (dist_triangle ..))).trans_strict
      (hz.add hh))⟩

end Frame.Inner

variable {k d n : ℕ} {C Cg : ℝ} {N : Hy ℝ} {s : Hy (Data Θ I n)}

namespace Data

/-- General pairing in parameter space. -/
def paired (s : Data Θ I n) (N : ℝ) (φ : Θ × V 4 → ℝ)
    (a : Screen Θ I) (θ : Θ) : ℂ :=
  s.w θ (sectionAt θ (twist N φ a))

/-- Ultrapower data for proving the Fourier estimates. -/
def Armed (s : Hy (Data Θ I n)) (fr : Frame Θ) (k d : ℕ) (C : ℝ) : Prop :=
  Ev (s.Ready fr k d C)

namespace Armed

theorem ready (hs : Armed s fr k d C) : Ev (s.Ready fr k d C) := hs

theorem label (hs : Armed s fr k d C) :
    Tame (depth k d) (fr.P ×ˢ fr.U) s.label :=
  tame_paid (hs.ready.mono Ready.label)

theorem phase (hs : Armed s fr k d C) {ξ : Hy (V n)} (hx : ‖ξ‖ ≲ 1) :
    Tame (depth k d) (fr.P ×ˢ fr.U) (s.phase ξ) :=
  tame_iff.mpr fun _ hz => (Fee.const hx).dot (hs.label.at_fee hz)

theorem coef (hs : Armed s fr k d C) :
    Tame (depth k d) (fr.P ×ˢ fr.U) s.p :=
  tame_iff.mpr fun _ hz => fee_paid (hs.ready.mono Ready.coef)
    (hz.mono fun h => ⟨h.1, fr.UK h.2⟩)

theorem thin (hs : Armed s fr k d C) : Thin (depth k d) fr.P fr.U s.χ := by
  constructor
  · filter_upwards [hs.ready] with _ h
    exact fun θ ht x hx => show sectionAt θ s.χ x = 0 from
      image_eq_zero_of_notMem_tsupport (mt (@h.supp θ ht x) hx)
  · exact tame_paid (hs.ready.mono Ready.cutoff)

theorem crude (hs : Armed s fr k d C) (ht : Ev (θ ∈ fr.P)) :
    Ev (Crude d C fr.K (s.w θ)) := by
  filter_upwards [hs.ready, ht] with _ h ht
  exact h.estimate.crude fr.work (fr.PA ht) (h.linear _ (fr.PA ht))

theorem raw (hs : Armed s fr k d C) {R : Hy ℝ} (hr : Ev (0 < R))
    (hc : Ev (∀ z, ContDiffAt ℝ ∞ a z))
    (hb : ∀ z : Hy (Θ × V 4), jnorm d a z ≲ R)
    (hsupp : Ev (∀ θ, tsupport (sectionAt θ a) ⊆ fr.K))
    (ht : Ev (θ ∈ fr.A)) :
    JetAt .base (k+1) R (fun θ => s.w θ (sectionAt θ a)) θ := by
  obtain ⟨L, hL, h⟩ := uniformizeBound (fun _ => True) (jnorm d a) (fun _ => R)
    fun z _ => hb z
  apply JetAt.of_bound (B := L * R * C) (by ugrow [])
  filter_upwards [hs.ready, hc, h, hsupp, ht, hr] with _ hs hc h hsupp ht hr
  rw [abs_of_pos hr] at h
  exact hs.estimate.scale fr.open_A fr.work hs.linear (fun z _ => hc z) (fun t _ => hsupp t)
    (mul_pos hL hr) (fun z _ => le_of_abs_le (h z trivial)) _ ht

variable [FiniteDimensional ℝ Θ]

theorem paired_cost (hs : Armed s fr k d C) (hN : Ev (1 ≤ N))
    {φ : Hy (Θ × V 4 → ℝ)} (hp : Tame d (fr.P ×ˢ fr.U) φ)
    (ha : Thin d fr.P fr.U a) (ht : fr.Inner θ) :
    JetAt .base (k+1) (N^d) (s.paired N φ a) θ := by
  obtain ⟨t, htt, hn⟩ := ht
  obtain ⟨c, hc, one⟩ := cutoff (fr.open_P.mem_nhds htt)
  let b : Hy (Screen Θ I) := fun z => c z.1 • a z
  let g : Hy (Screen Θ I) := twist N φ b
  have off : Ev (∀ z ∉ tsupport c ×ˢ fr.U, g =ᶠ[𝓝 z] 0) := by
    filter_upwards [ha.off] with _ h
    intro z hz
    filter_upwards [((isClosed_tsupport c).prod fr.launch.isClosed).isOpen_compl.mem_nhds hz]
      with q hq
    have h0 : b q = 0 := by
      by_cases h' : q.1 ∈ tsupport c
      · have e : a q = 0 := h _ (hc.supp h') _ (fun hm => hq ⟨h', hm⟩)
        rw [show b q = c q.1 • a q from rfl, e, smul_zero]
      · rw [show b q = c q.1 • a q from rfl, image_eq_zero_of_notMem_tsupport h', zero_smul]
    change cis _ _ • b q = 0
    rw [h0, smul_zero]
  have cost (z : Hy (Θ × V 4)) : Ev (ContDiffAt ℝ ∞ g z) ∧ jnorm d g z ≲ N^d := by
    by_cases hz : Ev (z ∈ tsupport c ×ˢ fr.U)
    · have hx : Ev (z ∈ fr.P ×ˢ fr.U) := hz.mono fun h => ⟨hc.supp h.1, h.2⟩
      have cb : Fee d b z := (Fee.of_compact hc.compact (fun _ _ => hc.cd.contDiffAt)
        (x := z.1) (hz.mono fun h => h.1)).left.smul (ha.tame.at_fee hx)
      have pp := hp.at_fee hx
      exact ⟨(pp.cd.and cb.cd).mono (fun ⟨p, f⟩ => twist_cd N p f), twist_bound hN pp cb⟩
    · have h := (off.and (ev_not.mpr hz)).mono fun ⟨h, g⟩ => h z g
      exact ⟨(Fee.of_zero (m := d) h).cd,
        .trans (.of_ev_eq (h.mono fun h => (jnorm_congr h).trans jnorm_zero_fun)) .zero⟩
  have supp : Ev (∀ θ, tsupport (sectionAt θ g) ⊆ fr.K) := by
    filter_upwards [off] with _ h
    intro y
    refine (closure_minimal (fun x hx => ?_) fr.launch.isClosed).trans fr.UK
    exact by_contra fun hu => hx (h (y, x) (fun hp => hu hp.2)).eq_of_nhds
  have hA := hn.ev (fr.open_A.eventually_mem (fr.PA htt))
  apply (hs.raw (hN.mono fun h => pow_pos (lt_of_lt_of_le zero_lt_one h) d)
    (ev_forall.mpr fun z => (cost z).1) (fun z => (cost z).2) supp hA).congr
  filter_upwards [hn.ev one.eventuallyEq_nhds] with _ hc'
  filter_upwards [hc'] with y hy
  refine congrArg (s.w y) (funext fun x => ?_)
  simp only [sectionAt, g, twist, b, hy, Pi.one_apply, one_smul]

end Armed

end Data

/-! ## Interpolation -/

/-- Overpowered value estimate to handle the crude interpolation. -/
def boost (k d : ℕ) : ℕ := (k+1) * (d + power k)

theorem room (k d : ℕ) : 10 * (boost k d + k + d + 10) ≤ depth k d := by
  unfold boost power depth
  ring_nf
  omega

theorem interpolate (hN : Ev (1 ≤ N)) {f : Hy (Θ → ℂ)}
    (hc : ∀ θ : Hy Θ, fr.Inner θ → JetAt .base (k+1) (N^d) f θ)
    (hv : ∀ θ : Hy Θ, fr.Inner θ → ‖f θ‖ ≲ (N^(boost k d))⁻¹)
    (ht : fr.Inner θ) :
    JetAt .base k ((N^(power k))⁻¹) f θ := by
  refine JetAt.of_iter ((hc θ ht).of_le (.of_forall k.le_succ)).cd fun j hj => ?_
  let D : Hy ℝ := (N^(d + power k))⁻¹
  have pos : Ev (0 < D) :=
    hN.mono fun h => inv_pos.mpr (pow_pos (lt_of_lt_of_le zero_lt_one h) _)
  have small : Ev (D ≤ 1) := hN.mono fun h => inv_le_one_of_one_le₀ (one_le_pow₀ h)
  let A : Hy ℝ := N^d * D^(k+1)
  have lo : (N^(boost k d))⁻¹ ≲ A := by
    refine .of_le (hN.mono fun h =>
      inv_nonneg.mpr (pow_nonneg (zero_le_one.trans h) _)) ?_
    filter_upwards [hN, pos] with _ h p
    have e : D^(k+1) = (N^(boost k d))⁻¹ := by
      unfold D boost
      rw [inv_pow, ← pow_mul, Nat.mul_comm]
    rw [← e]
    exact le_mul_of_one_le_left (pow_nonneg p.le _) (one_le_pow₀ h)
  have hi : ‖iteratedFDeriv ℝ j f θ‖ * D^j ≲[Budget.base] A :=
    iteratedFDeriv_interp (.const (k+1))
      (fun z hz => Budget.bound_base.mpr ((hv z (ht.shift hz.strict)).trans lo))
      (fun z hz => hc z (ht.shift hz.strict)) (by ugrow [pos, small]) .rfl
      (hj.mono fun h => Nat.le_succ_of_le h)
  have aa : Ev (A = (N^(power k))⁻¹ * D^k) := by
    filter_upwards [hN] with _ h
    have hn := lt_of_lt_of_le zero_lt_one h
    unfold A
    rw [pow_succ', ← mul_assoc]
    congr 1
    unfold D
    rw [pow_add]
    field_simp
  have dj : Ev (0 < D^k ∧ D^k ≤ D^j) := by
    filter_upwards [hj, pos, small] with _ h p s
    exact ⟨pow_pos p _, pow_le_pow_of_le_one p.le s h⟩
  ugrow [hi, aa, dj.left, dj.right]

/-! ## Through a tube cap -/

variable {ξ : Hy (V n)}

namespace Data

namespace Armed

theorem exit [FiniteDimensional ℝ Θ] (hs : Armed s fr k d C) (hg : 0 < Cg)
    (hx : ‖ξ‖ ≲ 1) (hN : Ev (1 ≤ N))
    (he : Ev (s.Exits (depth k d) Cg fr.P fr.U fr.K fr.T ξ))
    (ha : Thin (depth k d) fr.P fr.U a)
    (ht : fr.Inner θ) :
    JetAt .base k ((N^(power k))⁻¹) (s.paired N (s.phase ξ) a) θ := by
  have h := room k d
  have hd : d ≤ depth k d := by omega
  refine interpolate hN
    (fun _ ht => hs.paired_cost hN ((hs.phase hx).mono hd) (ha.mono hd) ht)
    (fun θ ht => ?_) ht
  have hp : Tame (depth k d) fr.K (sectionAt θ s.p) :=
    tame_iff.mpr fun x hx' =>
      (fee_paid (hs.ready.mono Ready.coef) (x := (θ, x)) (ht.mem.and hx')).slice
  exact Tube.rapid (by omega) hg
    (ht.mem.mp (he.mono fun h => h θ)) hp (hs.crude ht.mem)
    (ht.mem.mp (hs.ready.mono fun h => h.terminal θ))
    (ht.mem.mp (hs.ready.mono fun h => h.source θ))
    hN ((ha.probe fr.launch ht.mem).mono (by omega))

/-! ## Elliptic caps -/

theorem ellipticity (hs : Armed s fr k d C) (hg : 0 < Cg)
    (hx : ‖ξ‖ ≲ 1) (he : Ev (s.Elliptic Cg fr.P fr.U ξ)) :
    Division.Elliptic (depth k d) fr.P fr.U s.p (s.phase ξ) := by
  refine ⟨fr.launch, hs.coef, hs.phase hx, fun z hz => ?_⟩
  have h : Ev (Cg⁻¹ ≤ |Division.sym (sectionAt z.1 s.p) (sectionAt z.1 (s.phase ξ)) z.2|) :=
    (he.and hz).mono fun ⟨h, hz⟩ => (h z.1 hz.1 z.2 hz.2).2
  ugrow [h, hg]

theorem eval (hs : Armed s fr k d C)
    (hp : Tame m (fr.P ×ˢ fr.U) (s.phase ξ))
    {r : Hy (Screen Θ I)} {j}
    (hb : Thin m fr.P fr.U b) (hr : Thin m fr.P fr.U r)
    (he : Ev (Division.Solution fr.P s.p (s.phase ξ) N j a b r)) :
    Ev (∀ θ ∈ fr.P, s.paired N (s.phase ξ) a θ =
      (N^2)⁻¹ • s.H θ (sectionAt θ (twist N (s.phase ξ) b)) +
        (N^j)⁻¹ • s.paired N (s.phase ξ) r θ) := by
  filter_upwards [hs.ready, hs.coef.cd, hp.cd, hb.tests fr.launch, hr.tests fr.launch, he]
    with _ h cp cd tb tr sol
  intro θ ht
  have l : LinearOn fr.U (s.w θ) := fun f g tf tg =>
    h.linear θ (fr.PA ht) f g (tf.mono fr.UK) (tg.mono fr.UK)
  exact (sol θ ht).eval l (tb θ ht) (tr θ ht)
    (fun x hx => cd_section (cp (θ, x) ⟨ht, hx⟩))
    (fun x hx => cd_section (cd (θ, x) ⟨ht, hx⟩))

theorem two_terms {x y z : Hy ℂ} {m : ℕ} (hN : Ev (1 ≤ N))
    (he : Ev (x = (N^2)⁻¹ • y + (N^(d+m))⁻¹ • z))
    (hy : ‖y‖ ≲ (N^m)⁻¹) (hz : ‖z‖ ≲ N^d) :
    ‖x‖ ≲ (N^m)⁻¹ := by
  have b : Ev (‖x‖ ≤ ‖y‖ + ((N^d)*(N^m))⁻¹ * ‖z‖) := by
    filter_upwards [hN, he] with _ hN he
    have hn := lt_of_lt_of_le zero_lt_one hN
    rw [he, pow_add]
    apply (norm_add_le ..).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hN))) le_rfl
  have pos (n : ℕ) : Ev (0 < N ^ n) := hN.mono fun h => pow_pos (lt_of_lt_of_le zero_lt_one h) _
  ugrow [b, hy, hz, pos d, pos m]

theorem clear [FiniteDimensional ℝ Θ] (hs : Armed s fr k d C) (hg : 0 < Cg)
    (hv : Ev (∀ θ ∈ fr.P, VolumeSource (depth k d) C fr.U (s.H θ)))
    (hx : ‖ξ‖ ≲ 1) (hN : Ev (1 ≤ N)) (he : Ev (s.Elliptic Cg fr.P fr.U ξ))
    (ha : Thin (depth k d) fr.P fr.U a)
    (ht : fr.Inner θ) :
    JetAt .base k ((N^(power k))⁻¹) (s.paired N (s.phase ξ) a) θ := by
  let l := d + boost k d
  have h := room k d
  have hd : d ≤ depth k d := by omega
  have hp := hs.phase hx
  refine interpolate hN
    (fun _ ht => hs.paired_cost hN (hp.mono hd) (ha.mono hd) ht)
    (fun θ ht => ?_) ht
  obtain ⟨b, r, hb, hr, eqn, -⟩ := Division.solve (hs.ellipticity hg hx he) hN l
    (k := l) (by omega) (ha.mono (by omega))
  have e := ht.mem.mp ((hs.eval (hp.mono (by omega)) hb hr eqn).mono fun h => h θ)
  refine two_terms hN e ?_ (Budget.bound_base.mp
    (hs.paired_cost hN (hp.mono hd) (hr.mono (by omega)) ht).val)
  have tn : Tame (boost k d + 1) fr.U (sectionAt θ (s.phase ξ)) :=
    tame_iff.mpr fun x h =>
      ((hp.at_fee (x := (θ, x)) (ht.mem.and h)).slice).mono (by omega)
  refine volume_decay fr.launch (ev_const.mpr Subset.rfl) (ht.mem.mp (hv.mono fun h => h θ))
    (by omega) tn ?_ ((hb.probe fr.launch ht.mem).mono (by omega)) hN
  intro x hx
  have g : Ev (Cg⁻¹ ≤ ‖grad (sectionAt θ (s.phase ξ)) x‖) := by
    filter_upwards [he, ht.mem, hx] with _ e t y using (e θ t x y).1
  ugrow [g, hg]

end Armed
end Data

/-! ## Returning to tone frequencies -/

theorem bracket_small {q : Hy (V n)} (h : ‖q‖ ≲ 1) (j : ℕ) :
    1 ≲ (bracket q ^ j)⁻¹ := by
  have b : bracket q ≲ 1 := Bound.add .rfl h
  ugrow [b.pow j, show Ev (0 < bracket q ^ j) from .of_forall (pow_pos (bracket_pos _) _),
    show (1:ℝ)^j = 1 from one_pow j]

def direction {n : ℕ} (q : V n) : V n := ‖q‖⁻¹ • q

variable {q : Hy (V n)}

theorem freq_high (h : 1 ≺ ‖q‖) :
    Ev (1 ≤ ‖q‖) ∧ Ev (‖direction q‖ = 1) ∧ Ev (q = ‖q‖ • direction q) := by
  have hp : Ev (0 < ‖q‖) := by ugrow [h]
  refine ⟨by ugrow [h], ?_, hp.mono fun p => (smul_inv_smul₀ p.ne' _).symm⟩
  filter_upwards [hp] with _ p
  rw [direction, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.le), inv_mul_cancel₀ p.ne']

theorem bracket_high (h : 1 ≺ ‖q‖) (j : ℕ) :
    (‖q‖ ^ j)⁻¹ ≲ (bracket q ^ j)⁻¹ :=
  ((Bound.add h.bound .rfl).pow j).inv_rev
    (.of_forall (pow_ne_zero _ (bracket_pos _).ne'))

public theorem cis_scale (N r : ℝ) : cis 1 (N*r) = cis N r := by
  simp [cis, osc, mul_assoc]

namespace Data

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype I] in
theorem tone_scale (s : Data Θ I n) (N : ℝ) (ξ : V n) :
    s.tone (N • ξ) = s.paired N (s.phase ξ) s.χ := by
  funext θ
  refine congrArg (s.w θ) (funext fun x => ?_)
  simp only [sectionAt, twist, Optics.phase, smul_dotProduct, smul_eq_mul, cis_scale]

theorem Armed.low [FiniteDimensional ℝ Θ] (hs : Armed s fr k d C) (hq : ‖q‖ ≲ 1) (ht : fr.Inner θ) :
    JetAt .base k 1 (s.tone q) θ := by
  have h := room k d
  have j := hs.paired_cost (N := fun [UIdx] => 1) (.of_forall le_rfl)
    ((hs.phase hq).mono (by omega)) (hs.thin.mono (by omega)) ht
  rw [one_pow] at j
  exact j.of_le (.of_forall k.le_succ)

theorem plain_rate [FiniteDimensional ℝ Θ] (h : Ev (s.Plain fr k d C Cg)) (hg : 0 < Cg)
    (ht : fr.Inner θ) :
    JetAt .base k ((bracket q ^ power k)⁻¹) (s.tone q) θ := by
  have hs : Armed s fr k d C := h.mono Plain.toReady
  by_cases hq : ‖q‖ ≲ 1
  · exact (hs.low hq ht).mono (Budget.bound_base.mpr (bracket_small hq _))
  obtain ⟨hN, hx, he⟩ := freq_high hq
  have hxt : ‖direction q‖ ≲ 1 := .of_ev_eq hx
  have eq : Ev (s.tone q = s.paired ‖q‖ (s.phase (direction q)) s.χ) := by
    filter_upwards [he] with _ e
    rw [← tone_scale, ← e]
  refine JetAt.mono (JetAt.congr ?_ (eq.mono fun e => e.eventuallyEq))
    (Budget.bound_base.mpr (bracket_high hq _))
  rcases ev_or.mp (hx.mp (h.mono fun h => h.caps (direction q))) with ell|ex
  · exact hs.clear hg (h.mono Plain.clear) hxt hN ell.right hs.thin ht
  · exact hs.exit hg hxt hN ex.right hs.thin ht

end Data

theorem rate_uniform {α : Type} (P : α → Prop) (R : α → ℝ)
    (f : α → Θ → ℂ) (x : α → Θ) (hR : ∀ z, P z → 0 ≤ R z)
    (h : ∀ z : Hy α, Ev (P z) → JetAt .base k (R z) (f z) (x z)) :
    ∃ L : ℝ, 0 < L ∧ ∀ z, P z → RateAt k (L * R z) (f z) (x z) := by
  obtain ⟨L, hL, b⟩ := uniformizeBound P (fun z => jnorm k (f z) (x z)) R
    fun z hz => Budget.bound_base.mp (h z hz).bound
  refine ⟨L, hL, fun z hz => ⟨ev_const.mp (h z (ev_const.mpr hz)).cd, ?_⟩⟩
  exact le_of_abs_le (by simpa only [abs_of_nonneg (hR z hz)] using ev_const.mp b z hz)

/-- The ordinary estimate for optical caps without contact. -/
public theorem plain_estimate [FiniteDimensional ℝ Θ]
    (fr : Frame Θ) (k d : ℕ) (C Cg : ℝ) (hg : 0 < Cg) :
    ∃ L, 0 < L ∧ ∀ s : Data Θ I n, s.Plain fr k d C Cg → Rapid k fr.B L s.tone := by
  obtain ⟨L, hL, b⟩ := rate_uniform (k := k)
    (fun z : Data Θ I n × V n × Θ => z.1.Plain fr k d C Cg ∧ z.2.2 ∈ fr.B)
    (fun z => (bracket z.2.1 ^ power k)⁻¹)
    (fun z => z.1.tone z.2.1) (fun z => z.2.2)
    (fun _ _ => inv_nonneg.mpr (pow_nonneg (bracket_pos _).le _))
    (fun _ h => Data.plain_rate h.left hg (Frame.inner h.right))
  exact ⟨L, hL, fun s hs q θ ht => b (s, q, θ) ⟨hs, ht⟩⟩

/-! ## Preparations for contact: small changes of frequency -/

section Difference

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

public theorem step_jet {X : Hy ℝ} {f : Hy (E → F)} {S : Hy (Set E)} {x h : Hy E}
    (hc : Ev (Convex ℝ S)) (hx : Ev (x ∈ S)) (hy : Ev (h+x ∈ S))
    (hb : ∀ z : Hy E, Ev (z ∈ S) → JetAt .base (k+1) X f z) :
    JetAt .base k (X * ‖h‖) (fun y => f (h+y) - f y) x := by
  obtain ⟨L, hL, _, b⟩ := jetAt_uniform .base (· ∈ S) (fun _ => k+1)
    (fun _ => X) (fun _ => f) id hb
  apply JetAt.of_bound (B := L * |X| * ‖h‖) (by ugrow [hL])
  filter_upwards [b, hc, hx, hy] with _ b cv hx hy
  have le : (k : ℕ∞ω) ≤ ((k+1 : ℕ) : ℕ∞ω) := by exact_mod_cast k.le_succ
  have d := (b (h+x) hy).1.of_le le
  have dh := d.fun_comp x (contDiffAt_const.add contDiffAt_id)
  have dx := (b x hx).1.of_le le
  refine ⟨dh.sub dx, jnorm_le_iff.mpr fun i hi => ?_⟩
  change ‖iteratedFDeriv ℝ i ((fun y => f (h+y)) - f) x‖ ≤ _
  have li : (i : ℕ∞ω) ≤ k := by exact_mod_cast hi
  rw [iteratedFDeriv_sub_apply (dh.of_le li) (dx.of_le li), iteratedFDeriv_comp_add_left]
  apply (cv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (b z hz).1.differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_of_le hi))
    (fun z hz => (norm_fderiv_iteratedFDeriv.trans_le
      (iteratedFDeriv_le_jnorm (Nat.succ_le_succ hi))).trans (b z hz).2)
    hx hy).trans
  rw [add_sub_cancel_right]

theorem fee_increment {f : Hy (E → F)} {S : Hy (Set E)} {x y : Hy E}
    (hc : Ev (Convex ℝ S)) (hx : Ev (x ∈ S)) (hy : Ev (y ∈ S))
    (hb : ∀ z : Hy E, Ev (z ∈ S) → Fee 1 f z) :
    ‖f y - f x‖ ≲ ‖y - x‖ := by
  have j := step_jet (k := 0) (h := y - x) hc hx
    (by simpa only [sub_add_cancel] using hy) fun z hz => (hb z hz).jet
  simpa only [sub_add_cancel, one_mul] using Budget.bound_base.mp j.val

end Difference

/-- A small parameter interval. -/
structure Tiny (T : Hy (Set ℝ)) : Prop where
  zero : Ev ((0:ℝ) ∈ T)
  open_p : Ev (IsOpen T)
  convex : Ev (Convex ℝ T)
  small : ∀ t : Hy ℝ, Ev (t ∈ T) → t ≺ 1

namespace Shift

section Maps

variable {E F G : Type}

/-- Add a parameter before the first group. -/
abbrev pad (f : E × F → G) (z : (ℝ × E) × F) : G := f (z.1.2, z.2)

/-- Restrict the extra parameter. -/
abbrev cut (t : ℝ) (f : (ℝ × E) × F → G) (z : E × F) : G := f ((t, z.1), z.2)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem fee_pad {z : Hy ((ℝ × E) × F)} {f : Hy (E × F → G)}
    (h : Fee k f (z.1.2, z.2)) : Fee k (pad f) z := by
  let L := (ContinuousLinearEquiv.prodAssoc ℝ ℝ E F).toContinuousLinearMap
  exact h.pull ((ContinuousLinearMap.snd ..).comp L)

theorem fee_cut {x : Hy (E × F)} {t : Hy ℝ} {f : Hy ((ℝ × E) × F → G)}
    (h : Fee k f ((t, x.1), x.2)) : Fee k (cut t f) x := by
  let L := (ContinuousLinearEquiv.prodAssoc ℝ ℝ E F).symm.toContinuousLinearMap
  exact (h.pull (x := (t, x)) L).slice

theorem fee_extra {x : Hy E} {y : Hy F} {t : Hy ℝ} {f : Hy ((ℝ × E) × F → G)}
    (h : Fee k f ((t, x), y)) : Fee k (fun a => f ((a, x), y)) t := by
  let L := (ContinuousLinearEquiv.prodComm ℝ (E × F) ℝ).trans
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ E F).symm
  exact (h.pull (x := ((x, y), t)) L.toContinuousLinearMap).slice

end Maps

variable {T : Hy (Set ℝ)}

theorem thin_pad (ha : Thin m P U a) : Thin m (T ×ˢ P) U (pad a) where
  off := ha.off.mono fun h _ ht => h _ ht.2
  tame := tame_iff.mpr fun _ hz =>
    fee_pad (ha.tame.at_fee (hz.mono fun h => ⟨h.1.2, h.2⟩))

theorem thin_cut {a : Hy (Screen (ℝ × Θ) I)} (ha : Thin m (T ×ˢ P) U a)
    {t : Hy ℝ} (ht : Ev (t ∈ T)) :
    Thin m P U (cut t a) where
  off := (ha.off.and ht).mono fun ⟨h, ht⟩ θ hθ => h (t, θ) ⟨ht, hθ⟩
  tame := tame_iff.mpr fun _ hz => fee_cut
    (ha.tame.at_fee ((ht.and hz).mono fun ⟨h, z⟩ => ⟨⟨h, z.1⟩, z.2⟩))

/-- Move the (normalized) frequency a tiny amount. -/
abbrev move (ξ v : V n) (t : ℝ) := ξ + t • v

abbrev phase (s : Data Θ I n) (ξ v : V n) (z : (ℝ × Θ) × V 4) :=
  s.phase (move ξ v z.1.1) (z.1.2, z.2)

theorem shift_elliptic (hs : Data.Armed s fr k d C) (hg : 0 < Cg)
    (hx : ‖ξ‖ ≲ 1) (he : Ev (s.Elliptic Cg fr.P fr.U ξ)) (ht : Tiny T) (v : V n) :
    Division.Elliptic (depth k d) (T ×ˢ fr.P) fr.U (pad s.p) (phase s ξ v) := by
  have e := hs.ellipticity hg hx he
  let S : Hy (Set ((ℝ × Θ) × V 4)) := (T ×ˢ fr.P) ×ˢ fr.U
  have cp : Tame (depth k d) S (pad s.p) :=
    tame_iff.mpr fun _ hz =>
      fee_pad (e.coef.at_fee (hz.mono fun h => ⟨h.1.2, h.2⟩))
  have ph : Tame (depth k d) S (phase s ξ v) := by
    refine tame_iff.mpr fun z hz => ?_
    have l := hs.label.at_fee (x := (z.1.2, z.2)) (hz.mono fun h => ⟨h.1.2, h.2⟩)
    have q := ht.small z.1.1 (hz.mono fun h => h.1.1)
    have q' : ‖z.1.1‖ ≲ 1 := q.bound.abs
    have u : Fee (depth k d) (fun z => z.1.1) z :=
      (Fee.id q').left.left
    exact ((Fee.const hx).add (u.smul (Fee.std v))).dot (fee_pad l)
  refine ⟨e.compact, cp, ph, fun z hz => ?_⟩
  let sym : Hy ((ℝ × Θ) × V 4 → ℝ) := fun z =>
    Division.sym (sectionAt z.1 (pad s.p)) (sectionAt z.1 (phase s ξ v)) z.2
  let f : Hy (ℝ → ℝ) := fun a => sym ((a, z.1.2), z.2)
  have bw : 1 ≲ f 0 := by
    change 1 ≲ Division.sym (sectionAt z.1.2 s.p)
      (sectionAt z.1.2 (s.phase (ξ + (0 : ℝ) • v))) z.2
    simp only [zero_smul, add_zero]
    exact e.sym (z.1.2, z.2) (hz.mono fun h => ⟨h.1.2, h.2⟩)
  have mem : Ev (z.1.1 ∈ T) := hz.mono fun h => h.1.1
  have b : ‖f z.1.1 - f 0‖ ≲ ‖z.1.1 - 0‖ := by
    refine fee_increment ht.convex ht.zero mem fun a ha => ?_
    have h : Ev (((a, z.1.2), z.2) ∈ S) :=
      (ha.and hz).mono fun ⟨ha, hz⟩ => ⟨⟨ha, hz.1.2⟩, hz.2⟩
    have l := room k d
    exact fee_extra (f := sym) (((cp.at_fee h).mono (by omega)).symbol
      (((ph.at_fee h).mono (by omega : 1 + 1 ≤ depth k d)).section_grad))
  simp only [Real.norm_eq_abs, sub_zero] at b
  change 1 ≲ f z.1.1
  ugrow [bw, b, ht.small z.1.1 mem]

theorem move_limited (ht : Tiny T) (hx : ‖ξ‖ ≲ 1) {t : Hy ℝ} (h : Ev (t ∈ T))
    (v : V n) : ‖move ξ v t‖ ≲ 1 := by
  apply Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [hx, ht.small t h]

/-- The (frequency-shifted) source term of the parametrix. -/
def sourceTerm (s : Data Θ I n) (N : ℝ) (ξ v : V n) (b : Screen (ℝ × Θ) I)
    (t : ℝ) (θ : Θ) : ℂ :=
  (N^2)⁻¹ • s.H θ (sectionAt (t, θ) (twist N (phase s ξ v) b))

/-- Parametrix over a small frequency line. Up to affordable error on the
original parameters, the pairing is given by the source, testing on `b`
(division to leading order), jointly controlled though we varied the
phase. -/
theorem expansion [FiniteDimensional ℝ Θ] (hs : Data.Armed s fr k d C) (hg : 0 < Cg)
    (hx : ‖ξ‖ ≲ 1) (he : Ev (s.Elliptic Cg fr.P fr.U ξ))
    (hN : Ev (1 ≤ N)) (hT : Tiny T) (v : V n) :
    ∃ b g : Hy (Screen (ℝ × Θ) I),
      Thin (2*k+2) (T ×ˢ fr.P) fr.U b ∧ Thin (2*k+2) (T ×ˢ fr.P) fr.U g ∧
      Ev (b = Division.plan (pad s.p) (phase s ξ v) (pad s.χ) + N⁻¹ • g) ∧
      ∀ (t : Hy ℝ), Ev (t ∈ T) → ∀ (θ : Hy Θ), fr.Inner θ →
        JetAt .base k ((N^(power k))⁻¹)
          (s.tone (N • move ξ v t) - sourceTerm s N ξ v b t) θ := by
  let j := d + power k
  let m := d + 2*k + 2
  have jp : 0 < j := by dsimp [j, power]; omega
  have room' : m + 2*j + 1 ≤ depth k d := by
    have := room k d
    dsimp [m, j, power]
    omega
  obtain ⟨b, r, hb, hr, sol, hh⟩ := Division.solve (shift_elliptic hs hg hx he hT v)
    hN j room' (thin_pad (hs.thin.mono (by omega)))
  obtain ⟨g, hg, e⟩ := hh jp
  refine ⟨b, g, hb.mono (by omega), hg.mono (by omega), e, fun t ht θ hθ => ?_⟩
  let ζ : Hy (V n) := move ξ v t
  have sol' : Ev (Division.Solution fr.P s.p (s.phase ζ) N j s.χ (cut t b) (cut t r)) :=
    (sol.and ht).mono fun ⟨h, ht⟩ y hy => h (t, y) ⟨ht, hy⟩
  have ph := hs.phase (move_limited hT hx ht v)
  have eqn := hs.eval (ph.mono (by omega)) (thin_cut hb ht) (thin_cut hr ht) sol'
  have res := hs.paired_cost hN (ph.mono (by omega)) ((thin_cut hr ht).mono (by omega)) hθ
  have scale : Ev ((N^j)⁻¹ * N^d = (N^(power k))⁻¹) := by
    filter_upwards [hN] with _ hN
    have := lt_of_lt_of_le zero_lt_one hN
    rw [pow_add]
    field_simp
  have low := ((res.of_le (.of_forall k.le_succ)).const_smul
    (c := (N^j)⁻¹) .rfl).mono (.of_ev_eq scale)
  apply low.congr
  filter_upwards [eqn, hθ.mem] with _ eqn hθ
  rw [Data.tone_scale]
  filter_upwards [fr.open_P.mem_nhds hθ] with y hy
  rw [Pi.sub_apply, eqn y hy]
  exact add_sub_cancel_left _ _

/-- Finite frequency changes in an exit cap just modify the amplitude. -/
theorem exit_rate [FiniteDimensional ℝ Θ] (hs : Data.Armed s fr k d C) (hg : 0 < Cg)
    (hx : ‖ξ‖ ≲ 1) (he : Ev (s.Exits (depth k d) Cg fr.P fr.U fr.K fr.T ξ))
    (hN : Ev (1 ≤ N)) {v : Hy (V n)} (hv : ‖v‖ ≲ 1)
    (ht : fr.Inner θ) :
    JetAt .base k ((N^(power k))⁻¹) (s.tone (N • ξ + v)) θ := by
  let b : Hy (Screen Θ I) := twist 1 (s.phase v) s.χ
  have hb : Thin (depth k d) fr.P fr.U b := by
    constructor
    · filter_upwards [hs.thin.off] with _ h
      intro θ ht x hx
      rw [show b = twist 1 (s.phase v) s.χ from rfl, twist, h θ ht x hx, smul_zero]
    · exact tame_iff.mpr fun _ hz => (((hs.phase hv).at_fee hz).smooth
        (cis 1) (cis_cd 1)).smul (hs.thin.tame.at_fee hz)
  apply (hs.exit hg hx hN he hb ht).congr
  apply Ev.of_forall
  intro
  apply Eventually.of_forall
  intro y
  refine congrArg (s.w y) (funext fun x => ?_)
  simp only [sectionAt, twist, b, Optics.phase, add_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_smul]
  congr 1
  simp [cis, osc, mul_add, mul_assoc, Complex.exp_add]

end Shift

end

/-! ## Finite differences in frequency -/

section

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  {k n : ℕ} {θ : Hy Θ} {N X Y : Hy ℝ} {ξ : Hy (V n)} {f : Hy (V n → Θ → ℂ)}

theorem diff_bound (q : Hy (V n)) (v : V n) (l : ℕ)
    (h : ∀ j : ℕ, JetAt .base k X (f (q + j • v)) θ) :
    JetAt .base k X (diff v f l q) θ := by
  induction l generalizing q with
  | zero =>
    simpa only [diff, zero_smul, add_zero] using h 0
  | succ l ih =>
    simp only [diff]
    exact (ih (q+v) (fun j => by
      simpa only [succ_nsmul', add_assoc] using h (j+1))).sub (ih q h)

namespace Dither

/-- Frequencies along the shifted line `ξ + t v`, at scale `N`. -/
abbrev freq (N : ℝ) (ξ v : V n) (t : ℝ) := N • Shift.move ξ v t

theorem increment (hN : Ev (0 < N)) {g : Hy (ℝ × Θ → ℂ)}
    (hj : ∀ t : Hy ℝ, t ≲ N⁻¹ → JetAt .base (k+1) X g (t, θ))
    (t : Hy ℝ) (ht : t ≲ N⁻¹) :
    JetAt .base k (X * N⁻¹) (fun z => g ((N⁻¹, 0) + z) - g z) (t, θ) := by
  let S : Hy (Set (ℝ × Θ)) := Icc t (N⁻¹ + t) ×ˢ {θ}
  have le : Ev (t ≤ N⁻¹ + t) :=
    hN.mono fun h => le_add_of_nonneg_left (inv_nonneg.mpr h.le)
  have h : ∀ y : Hy (ℝ × Θ), Ev (y ∈ S) → JetAt .base (k+1) X g y := by
    intro y hy
    change Ev ((t ≤ y.1 ∧ y.1 ≤ N⁻¹ + t) ∧ y.2 = θ) at hy
    exact (hj y.1 (by ugrow [ht, hy.left.left, hy.left.right])).congr_point
      (hy.right.mono fun e => Prod.ext rfl e.symm)
  refine (step_jet (S := S) (x := (t, θ)) (h := (N⁻¹, 0)) (.of_forall
    (fun [UIdx] => (convex_Icc ..).prod (convex_singleton _)))
    (le.mono fun h => ⟨⟨le_rfl, h⟩, rfl⟩) ?_ h).mono (.of_ev_eq ?_)
  · filter_upwards [le] with _ h
    simp [S, h]
  · filter_upwards [hN] with _ hN
    simp [Prod.norm_mk, abs_of_pos hN, hN.le]

/-- On a small frequency line: an approximation that gains under
differencing, plus an error which we can already afford. -/
def Fine (θ : Hy Θ) (k m : ℕ) (N : Hy ℝ) (ξ : Hy (V n)) (v : V n)
    (X Y : Hy ℝ) (f : Hy (V n → Θ → ℂ)) : Prop :=
  ∃ g : Hy (ℝ × Θ → ℂ), ∀ t : Hy ℝ, t ≲ N⁻¹ →
    JetAt .base (k+m) X g (t, θ) ∧
    JetAt .base k Y (f (freq N ξ v t) - sectionAt t g) θ

variable {m : ℕ} {v : V n}

theorem less (hN : Ev (0 < N)) (h : Fine θ k (m+1) N ξ v X Y f) :
    Fine θ k m N ξ v (X * N⁻¹) Y (fun q => f (q+v) - f q) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨_, fun t ht => ⟨increment hN (fun z hz => (hg z hz).1) t ht, ?_⟩⟩
  apply ((hg (N⁻¹ + t) (Bound.add .rfl ht)).2.sub (hg t ht).2).congr
  filter_upwards [hN] with _ hN
  have e : freq N ξ v (N⁻¹ + t) = freq N ξ v t + v := by
    simp only [freq, Shift.move, add_smul, smul_add, smul_inv_smul₀ hN.ne']
    abel
  apply Eventually.of_forall
  intro y
  simp only [Pi.sub_apply, sectionAt, Prod.mk_add_mk, zero_add, e]
  abel

theorem gain (hN : Ev (0 < N)) (l : ℕ) (h : Fine θ k (m+l) N ξ v X Y f) :
    Fine θ k m N ξ v (X * (N^l)⁻¹) Y (diff v f l) := by
  induction l generalizing m with
  | zero => simpa only [diff, pow_zero, inv_one, mul_one, Nat.add_zero] using h
  | succ l ih =>
    rw [Nat.add_comm l 1, ← Nat.add_assoc] at h
    simp only [pow_succ, mul_inv, ← mul_assoc, diff]
    exact less hN (ih h)

theorem jet_slice
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hy (E × F → G)} {t : Hy E} {y : Hy F}
    (h : JetAt .base k X f (t, y)) :
    JetAt .base k X (sectionAt t f) y :=
  JetAt.of_bound h.bound (h.cd.mono fun h =>
    ⟨cd_section h, jnorm_sectionAt h⟩)

/-- Difference gain up to the budget of the affordable error. -/
theorem Fine.estimate {l : ℕ} {v : V n} {Z : Hy ℝ}
    (h : Fine θ k l N ξ v X Y f)
    (hN : Ev (0 < N)) (hx : X * (N^l)⁻¹ ≲ Z) (hy : Y ≲ Z) :
    JetAt .base k Z (diff v f l (N • ξ)) θ := by
  obtain ⟨g, hg⟩ := gain hN (m := 0) l (by simpa only [Nat.zero_add] using h)
  obtain ⟨j, e⟩ := hg 0 .zero
  have p := (e.mono (Budget.bound_base.mpr hy)).add
    ((jet_slice j).mono (Budget.bound_base.mpr hx))
  simpa only [Pi.sub_apply, sub_add_cancel, freq, Shift.move, zero_smul, add_zero] using p

theorem tiny (h : 1 ≺ N) :
    ∃ T : Hy (Set ℝ), Tiny T ∧ ∀ t : Hy ℝ, t ≲ N⁻¹ → Ev (t ∈ T) := by
  let r : Hy ℝ := Real.sqrt (|N|⁻¹)
  have sm : r ≺ 1 := by unfold r; ugrow [h]
  have wide : N⁻¹ ≺ r := by unfold r; ugrow [h]
  refine ⟨ball 0 r, ⟨?_, .of_forall isOpen_ball, .of_forall (fun [UIdx] => convex_ball ..),
    fun t ht => ?_⟩, fun t ht => ?_⟩
  · simp only [mem_ball, dist_self]
    unfold r; ugrow [h]
  · simp only [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    ugrow [sm, ht]
  · simp only [mem_ball, dist_zero_right, Real.norm_eq_abs]
    have : Ev (0 ≤ r) := .of_forall (Real.sqrt_nonneg _)
    ugrow [this, wide, ht]

end Dither

end

/-! ## Plane kernel

Write it as a scale integral of the radial function `R`, the logarithmic
scale derivative (with a constant factor). The scale integral converges
in L¹. Define a smooth radial function `S` of mass `2π` by the identity
`grad R = -x S`. This will let us compute Fourier normalization: integrating
the derivative of the Fourier transform of `S` along a radial segment gives
our scale integral on the Fourier side.
-/

namespace Plane

local notation "τ" => (2 * Real.pi)

lemma pos_τ : 0 < τ := by positivity

lemma cd_log {x : V 2} (h : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => Real.log (rad y) / τ) x :=
  ((contDiffAt_rad h).log (rad_pos_iff.mpr h).ne').div_const _

public lemma kernel_cd {x} (h : x ≠ 0) : ContDiffAt ℝ ∞ kernel x :=
  ((bump.contDiff.contDiffAt.fun_comp x (contDiffAt_rad h)).neg).mul (cd_log h)

public lemma regular : ContDiff ℝ ∞ (fun y => kernel y + Real.log (rad y) / τ) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases eq_or_ne x 0 with rfl|hx
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    have h : Tendsto (rad (n := 2)) (𝓝 0) (𝓝 0) := by
      simpa using continuous_rad.tendsto (0 : V 2)
    filter_upwards [h.eventually bump.eventuallyEq_one] with y hy
    simp [kernel, hy]
  · exact (kernel_cd hx).add (cd_log hx)

lemma bump_out {r} (h : 1/10 ≤ r) : bump r = 0 :=
  bump.zero_of_le_dist (by rw [dist_zero_right]; exact h.trans (le_abs_self _))

public lemma kernel_off {x} (h : 1/10 ≤ ‖x‖) : kernel x = 0 := by
  rw [kernel, bump_out (h.trans (norm_le_rad _)), neg_zero, zero_mul]

/-- Scale derivative of the cut-off log. -/
def ρ (r : ℝ) := bump r + r * Real.log r * deriv bump r

def σ (r : ℝ) := -deriv ρ r / r

lemma ρ_local {r c : ℝ} (h : (bump : ℝ → ℝ) =ᶠ[𝓝 r] fun _ => c) :
    ρ =ᶠ[𝓝 r] fun _ => c := by
  filter_upwards [h, h.deriv] with s hs d
  simp [ρ, hs, d]

lemma σ_local {r c : ℝ} (h : ρ =ᶠ[𝓝 r] fun _ => c) : σ =ᶠ[𝓝 r] 0 := by
  filter_upwards [h.deriv] with s d
  simp [σ, d]

lemma ρ0 : ρ =ᶠ[𝓝 0] fun _ => 1 :=
  ρ_local bump.eventuallyEq_one

lemma ρ_off {r : ℝ} (h : 1/10 < r) : ρ =ᶠ[𝓝 r] fun _ => 0 := by
  apply ρ_local
  filter_upwards [lt_mem_nhds h] with s hs using bump_out hs.le

lemma ρ_cd : ContDiff ℝ ∞ ρ := by
  refine contDiff_iff_contDiffAt.mpr fun r => ?_
  rcases eq_or_ne r 0 with rfl|hr
  · exact contDiffAt_const.congr_of_eventuallyEq ρ0
  · exact bump.contDiff.contDiffAt.add ((contDiffAt_id.mul
      (Real.contDiffAt_log.mpr hr)).mul
      (show ContDiff ℝ ∞ (deriv bump) from ContDiff.deriv' (by
        simpa using bump.contDiff (n := ⊤))).contDiffAt)

lemma σ_cd : ContDiff ℝ ∞ σ := by
  refine contDiff_iff_contDiffAt.mpr fun r => ?_
  rcases eq_or_ne r 0 with rfl|hr
  · exact contDiffAt_const.congr_of_eventuallyEq (σ_local ρ0)
  · exact (show ContDiff ℝ ∞ (deriv ρ) from
      ContDiff.deriv' (by simpa using ρ_cd)).contDiffAt.neg.div contDiffAt_id hr

def R (x : V 2) := ρ (rad x)
def S (x : V 2) := σ (rad x)

lemma rad0 : Tendsto (rad (n := 2)) (𝓝 0) (𝓝 0) := by
  simpa using continuous_rad.tendsto (0 : V 2)

lemma radial_cd {f : ℝ → ℝ} {c} (hf : ContDiff ℝ ∞ f) (h : f =ᶠ[𝓝 0] fun _ => c) :
    ContDiff ℝ ∞ (fun x : V 2 => f (rad x)) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases eq_or_ne x 0 with rfl|hx
  · exact contDiffAt_const.congr_of_eventuallyEq (h.comp_tendsto rad0)
  · exact hf.contDiffAt.fun_comp x (contDiffAt_rad hx)

lemma R_cd : ContDiff ℝ ∞ R := radial_cd ρ_cd ρ0
lemma S_cd : ContDiff ℝ ∞ S := radial_cd σ_cd (σ_local ρ0)

lemma R_cpt : HasCompactSupport R := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_rad_le (1/10))
  exact fun x hx => le_of_not_gt fun g => hx (ρ_off g).eq_of_nhds

lemma S_cpt : HasCompactSupport S := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_rad_le (1/10))
  exact fun x hx => le_of_not_gt fun g => hx (σ_local (ρ_off g)).eq_of_nhds

lemma R_int : Integrable R := R_cd.continuous.integrable_of_hasCompactSupport R_cpt
lemma S_int : Integrable S := S_cd.continuous.integrable_of_hasCompactSupport S_cpt

lemma diff_ρ (r) : HasDerivAt ρ (deriv ρ r) r :=
  (ρ_cd.differentiable (by simp) r).hasDerivAt

lemma gradient (x q : V 2) : fderiv ℝ R x q = -(q ⬝ᵥ x) * S x := by
  rcases eq_or_ne x 0 with rfl|hx
  · have h : R =ᶠ[𝓝 0] fun _ => 1 := ρ0.comp_tendsto rad0
    simp [h.fderiv_eq]
  · change fderiv ℝ (ρ ∘ rad) x q = _
    rw [((diff_ρ _).comp_hasFDerivAt x (differentiableAt_rad hx).hasFDerivAt).fderiv,
      smul_apply, smul_eq_mul, fderiv_rad hx, dir, smul_dotProduct,
      smul_eq_mul, dotProduct_comm x q, S, σ]
    ring

lemma mass : ∫ x, S x = τ := by
  have one : 1 / 10 < (1 : ℝ) := by norm_num
  have ft : ∫ r in Ioi (0 : ℝ), deriv ρ r = -1 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 1) measurableSet_Ioi
          Ioc_subset_Ioi_self,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => diff_ρ x)
          ((ρ_cd.continuous_deriv (by simp)).intervalIntegrable _ _),
        (ρ_off one).eq_of_nhds, ρ0.eq_of_nhds, zero_sub]
    intro r hr
    have p : 1 < r := not_le.mp fun le => hr.2 ⟨hr.1, le⟩
    rw [(ρ_off (one.trans p)).deriv_eq]
    simp
  rw [Round.integral_polar S_int]
  trans ∫ r in Ioi (0 : ℝ), (-τ) * deriv ρ r
  · refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    have ae : (fun x => S (r • x)) =ᵐ[roundArea 2] fun _ => σ r := by
      filter_upwards [Round.ae_unit] with x hx
      rw [S, rad_smul, hx, mul_one, abs_of_pos hr]
    rw [integral_congr_ae ae, integral_const, Round.area_two_real, smul_eq_mul,
      smul_eq_mul, σ, show 2 - 1 = (1 : ℕ) from rfl, pow_one]
    field_simp
  · rw [integral_const_mul, ft, neg_mul_neg, mul_one]

/-! ## Scale integral -/

def layer (t : ℝ) (x : V 2) := t⁻¹ * R (t⁻¹ • x)

local notation "μ" => volume.restrict (Ioc (0 : ℝ) 1)

lemma scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (f : V 2 → E) :
    (∫ x, f (t⁻¹ • x)) = t ^ 2 • ∫ x, f x := by
  rw [Measure.integral_comp_smul, inv_pow, inv_inv,
    show Module.finrank ℝ (V 2) = 2 by simp [V], abs_of_nonneg (sq_nonneg _)]

lemma layer_int : Integrable (Function.uncurry layer) ((μ).prod volume) := by
  have pos : ∀ᵐ t ∂μ, 0 < t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1
  refine (integrable_prod_iff ?_).mpr ⟨?_, ?_⟩
  · exact (measurable_fst.inv.mul (R_cd.continuous.measurable.comp
      (measurable_fst.inv.smul measurable_snd))).aestronglyMeasurable
  · exact pos.mono fun t h => (R_int.comp_smul (inv_ne_zero h.ne')).const_mul t⁻¹
  · refine (show Integrable (fun t => t * ∫ x, ‖R x‖) (μ) from
      ((continuous_id.mul continuous_const).integrableOn_Icc
        (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self).congr ?_
    filter_upwards [pos] with t ht
    simp only [Function.uncurry, layer, norm_mul]
    rw [integral_const_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      scale t (fun x => ‖R x‖), smul_eq_mul]
    field_simp

lemma layer_formula :
    ∀ᵐ x ∂volume, (∫ t, layer t x ∂μ) = τ * kernel x := by
  have ae : ∀ᵐ x : V 2 ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [layer_int.prod_left_ae, ae] with x hi hx
  let r := rad x
  have hr : 0 < r := rad_pos_iff.mpr hx
  let F (t : ℝ) := -bump (r / |t|) * Real.log (r / |t|)
  have h (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (layer t x) t := by
    rcases ht.eq_or_lt with rfl|ht
    · rw [layer, inv_zero, zero_mul]
      refine (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
      rcases eq_or_ne t 0 with rfl|ne
      · simp [F]
      · have le : 1 ≤ r / |t| :=
          (one_le_div (abs_pos.mpr ne)).mpr (le_of_lt (by simpa [Metric.mem_ball] using ht))
        simp [F, bump_out ((show (1 : ℝ)/10 ≤ 1 by norm_num).trans le)]
    rw [layer, R, rad_smul, abs_of_pos (inv_pos.mpr ht), mul_comm t⁻¹ (rad x),
      ← div_eq_mul_inv]
    have d := (((bump.contDiff (n := ⊤)).differentiable (by simp)
      (r/t)).hasDerivAt.neg.mul (Real.hasDerivAt_log (div_pos hr ht).ne')).comp t
        ((hasDerivAt_const t r).div (hasDerivAt_id' t) ht.ne')
    change HasDerivAt F (t⁻¹ * ρ (r/t)) t
    apply HasDerivAt.congr_of_eventuallyEq (f := fun s => -bump (r/s) * Real.log (r/s))
    · convert! d using 1
      dsimp [ρ]
      field_simp
      ring
    · filter_upwards [lt_mem_nhds ht] with s hs
      simp [F, abs_of_pos hs]
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => h t ((uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht : t ∈ Icc 0 1).1))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi)]
  simp [F, kernel, r]
  field_simp

public lemma kernel_int : Integrable kernel := by
  refine (layer_int.integral_prod_right.const_mul τ⁻¹).congr ?_
  filter_upwards [layer_formula] with x hx
  exact (congrArg (τ⁻¹ * ·) hx).trans (inv_mul_cancel_left₀ pos_τ.ne' _)

/-! ## Fourier normalization -/

def wave (q : V 2) (t : ℝ) (x : V 2) := cis t (q ⬝ᵥ x)

def A (q : V 2) (t : ℝ) : ℂ := ∫ x, R x • wave q t x
def B (q : V 2) (t : ℝ) : ℂ := ∫ x, S x • wave q t x

lemma wave_cd (q t) : ContDiff ℝ ∞ (wave q t) :=
  (cis_cd t).comp (dotProductB q).contDiff

lemma wave_norm (q t x) : ‖wave q t x‖ = 1 := norm_cis _ _

lemma layer_transform (q : V 2) {t} (h : t ≠ 0) :
    (∫ x, wave q 1 x * layer t x) = t * A q t := by
  trans (t⁻¹ : ℝ) • (∫ x, R (t⁻¹ • x) • wave q t (t⁻¹ • x))
  · rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [wave, wave, dotProduct_smul, smul_eq_mul, ← cis_scale t,
      mul_inv_cancel_left₀ h, ← smul_assoc, smul_eq_mul, layer, Complex.real_smul,
      mul_comm]
  · rw [scale t (fun x => R x • wave q t x), ← smul_assoc, smul_eq_mul, sq,
      inv_mul_cancel_left₀ h, Complex.real_smul, A]

lemma hat_scale (q : V 2) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) * A q t) volume 0 1 ∧
    (∫ t : ℝ in 0..1, (t : ℂ) * A q t) = (τ : ℝ) * hat q := by
  have h : Integrable (Function.uncurry fun t x => wave q 1 x * layer t x)
      ((μ).prod volume) :=
    (layer_int.ofReal (𝕜 := ℂ)).bdd_mul
      (((wave_cd q 1).continuous.comp continuous_snd).aestronglyMeasurable)
      (.of_forall fun _ => (wave_norm ..).le)
  have ae : ∀ᵐ t ∂μ, (∫ x, wave q 1 x * layer t x) = t * A q t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => layer_transform q ht.1.ne'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine ⟨h.integral_prod_left.congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_integral_swap h, hat, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [layer_formula] with x hx
  rw [integral_const_mul, integral_complex_ofReal, hx, Complex.ofReal_mul, wave,
    mul_left_comm]

lemma wave_gradient (q t x) :
    fderiv ℝ (wave q t) x q = (q ⬝ᵥ q) • (wave q t x * osc t) := by
  change fderiv ℝ (cis t ∘ dotProductB q) x q = _
  rw [((hasDeriv_cis t _).hasFDerivAt.comp x (dotProductB q).hasFDerivAt).fderiv]
  rfl

lemma wave_dt (q t x) :
    HasDerivAt (fun s => S x • wave q s x)
      (-Complex.I * (fderiv ℝ R x q • wave q t x)) t := by
  have d := ((hasDeriv_cis 1 _).scomp t
    ((hasDerivAt_id' t).mul_const (q ⬝ᵥ x))).const_smul (S x)
  simp only [Function.comp_def, cis_scale, one_mul] at d
  convert! d using 1
  rw [gradient, wave]
  simp only [osc, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
  ring

lemma flux_cont (q) : Continuous (fun x => fderiv ℝ R x q) :=
  (R_cd.continuous_fderiv (by simp)).clm_apply continuous_const

lemma ibp (q t) : (∫ x, R x • fderiv ℝ (wave q t) x q) =
    -∫ x, fderiv ℝ R x q • wave q t x := by
  have h := wave_cd q t
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · exact ((flux_cont q).smul h.continuous).integrable_of_hasCompactSupport
      ((R_cpt.fderiv_apply ℝ q).smul_right (f' := wave q t))
  · exact (R_cd.continuous.smul
      ((h.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (R_cpt.smul_right (f' := fun x => fderiv ℝ (wave q t) x q))
  · exact (R_cd.continuous.smul h.continuous).integrable_of_hasCompactSupport
      (R_cpt.smul_right (f' := wave q t))
  · exact fun x _ => R_cd.differentiable (by simp) x
  · exact fun x _ => h.differentiable (by simp) x

lemma evolution (q t) :
    HasDerivAt (B q) (-((q ⬝ᵥ q : ℝ) : ℂ) * (t * A q t)) t := by
  have step : HasDerivAt (B q)
      (∫ x, -Complex.I * (fderiv ℝ R x q • wave q t x)) t := by
    have c s := S_cd.continuous.smul (wave_cd q s).continuous
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
      (.of_forall fun s => (c s).aestronglyMeasurable)
      ((c t).integrable_of_hasCompactSupport (S_cpt.smul_right (f' := wave q t)))
      ?_ ?_
      ((flux_cont q).integrable_of_hasCompactSupport (R_cpt.fderiv_apply ℝ q)).norm
      (.of_forall fun x s _ => wave_dt q s x)).2
    · exact (continuous_const.mul
        ((flux_cont q).smul (wave_cd q t).continuous)).aestronglyMeasurable
    · exact .of_forall fun x s _ => by simp [wave_norm]
  rw [integral_const_mul, neg_mul, ← mul_neg, ← ibp] at step
  convert! step using 1
  rw [A, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [wave_gradient, osc, Complex.real_smul]
  linear_combination
    - ((q ⬝ᵥ q : ℝ) : ℂ) * t * R x * wave q t x * Complex.I_mul_I

lemma normalization (q : V 2) :
    (q ⬝ᵥ q : ℝ) * hat q = 1 - B q 1 / (τ : ℝ) := by
  obtain ⟨hi, value⟩ := hat_scale q
  have initial : B q 0 = (τ : ℝ) := by
    simp [B, wave, cis, osc, Complex.real_smul, integral_complex_ofReal, mass]
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => evolution q t) (hi.const_mul _)
  rw [intervalIntegral.integral_const_mul, value, initial] at ft
  have p : ((τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pos_τ.ne'
  field_simp
  linear_combination -ft

public lemma hat_limited (q : Hy (V 2)) : ‖hat q‖ ≲ 1 := by
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (.const (∫ x, ‖kernel x‖))
  exact .of_forall (by
    unfold hat
    refine (norm_integral_le_integral_norm _).trans ?_
    simp [norm_cis])

variable {ξ : Hy (V 2)} {N : Hy ℝ}

lemma lower (h : 1 ≲ ‖ξ‖) : 1 ≲ ξ ⬝ᵥ ξ := by
  have hr : ‖ξ‖ ≲ rad ξ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_rad _))
  simp only [← rad_sq]
  ugrow [h, hr]

lemma B_rapid (hl : 1 ≲ ‖ξ‖) (hu : ‖ξ‖ ≲ 1) (hN : Ev (1 ≤ N)) (m : ℕ) :
    ‖B (N • ξ) 1‖ ≲ (N ^ m)⁻¹ := by
  let f x : ℂ := S x
  have hc : HasCompactSupport f :=
    HasCompactSupport.comp_left (g := Complex.ofReal) S_cpt Complex.ofReal_zero
  have e : Ev (B (N • ξ) 1 = ∫ x, twist N (fun y => ξ ⬝ᵥ y) f x) := by
    refine .of_forall ?_
    intro _
    unfold B
    apply integral_congr_ae
    filter_upwards with x
    rw [wave, smul_dotProduct, smul_eq_mul, cis_scale, Complex.real_smul,
      mul_comm, twist, smul_eq_mul]
  have g : ‖∫ x, twist N (fun y => ξ ⬝ᵥ y) f x‖ ≲ (N^m)⁻¹ := by
    refine twist_decay volume (f := f) (φ := fun y => ξ ⬝ᵥ y) hN hc
      (.of_forall fun h => subset_tsupport f h) ?_
    intro x hx
    have h := norm_limited hc hx
    refine ⟨((Fee.const hu).map dotProductB).clm (Fee.id h), ?_,
      (Fee.of_std S_cd h).map Complex.ofRealCLM⟩
    change 1 ≲ ‖fderiv ℝ (dotProductB ξ) x‖
    simp only [ContinuousLinearMap.fderiv]
    have ev : Ev (|ξ ⬝ᵥ ξ| ≤ ‖dotProductB ξ‖ * ‖ξ‖) :=
      .of_forall ((dotProductB ξ).le_opNorm ξ)
    ugrow [lower hl, hu, ev]
  exact g.congr (e.mono fun h => congrArg norm h.symm) (.of_forall rfl)

/-- High-frequency Fourier approximation by the inverse Laplacian symbol. -/
public lemma hat_correction (hl : 1 ≲ ‖ξ‖) (hu : ‖ξ‖ ≲ 1)
    (hN : Ev (1 ≤ N)) (m : ℕ) :
    ‖(((N^2)⁻¹ * (ξ ⬝ᵥ ξ)⁻¹ : ℝ) : ℂ) - hat (N • ξ)‖ ≲ (N ^ m)⁻¹ := by
  let X : Hy ℝ := N^2 * (ξ ⬝ᵥ ξ)
  have h : 1 ≲ X := by unfold X; ugrow [lower hl, hN]
  have nz := h.nz (.of_forall one_ne_zero)
  simp only [← mul_inv]
  have e : Ev (|X| * ‖((X⁻¹ : ℝ) : ℂ) - hat (N • ξ)‖ =
      ‖B (N • ξ) 1‖ / |τ|) := by
    filter_upwards [nz] with _ n
    have hs : (N • ξ) ⬝ᵥ (N • ξ) = X := by
      unfold X
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]
    have g := normalization (N • ξ)
    rw [hs] at g
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, mul_sub, g, Complex.ofReal_inv,
      mul_inv_cancel₀ (by exact_mod_cast n), sub_sub_cancel, norm_div, Complex.norm_real,
      Real.norm_eq_abs]
  change ‖((X⁻¹ : ℝ) : ℂ) - hat (N • ξ)‖ ≲ (N ^ m)⁻¹
  have pos : 1 ≲ τ := .of_le (.of_forall zero_le_one)
    (.of_forall (show 1 ≤ τ by linarith [Real.two_le_pi]))
  ugrow [e, h, pos, B_rapid hl hu hN m]

end Plane

/-! ## Axial Fourier transforms -/

lemma axial_integrable {f : ℝ → ℂ} (η : ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) : Integrable (fun r => cis η r * f r) :=
  ((cis_cd _).continuous.mul hf).integrable_of_hasCompactSupport
    (hc.mul_left (f := cis η))

lemma axial_ibp {f : ℝ → ℂ} {η : ℝ} (hη : η ≠ 0)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ r, cis η r * f r) = -(osc η)⁻¹ * ∫ r, cis η r * fderiv ℝ f r 1 := by
  have g := cis_cd η
  have hd : Continuous (fun x => fderiv ℝ (cis η) x 1) :=
    (g.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hd.mul hf.continuous).integrable_of_hasCompactSupport
      (hc.mul_left (f := fun x => fderiv ℝ (cis η) x 1)))
    (axial_integrable η ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ 1))
    (axial_integrable η hf.continuous hc)
    (fun x _ => g.differentiable (by simp) x)
    (fun x _ => hf.differentiable (by simp) x),
    neg_mul_neg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  rw [show fderiv ℝ (cis η) r 1 = _ from (hasDeriv_cis η r).deriv,
    mul_comm _ (osc η), mul_assoc, inv_mul_cancel_left₀ (by simp [osc, hη])]

section

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

lemma jet_times {θ : Hy Θ} {m : ℕ} {X Y Z : Hy ℝ}
    {a : Hy ℂ} {f : Hy (Θ → ℂ)} (ha : ‖a‖ ≲ X) (hf : JetAt .base m Y f θ)
    (h : X * Y ≲ Z) :
    JetAt .base m Z (fun x => a * f x) θ :=
  ((JetAt.const (Budget.bound_base.mpr ha)).mul hf (.const m)).mono
    (Budget.bound_base.mpr h)

namespace Thin

def side (c : Θ × ℝ → ℂ) (z : Θ × ℝ) : ℂ := fderiv ℝ c z (0, 1)

lemma slice_ibp {j : Set ℝ} {η : ℝ} (hη : η ≠ 0)
    {c : Θ × ℝ → ℂ} {θ} (h : ∀ r, ContDiffAt ℝ ∞ c (θ, r))
    (hs : Test j (fun r => c (θ, r))) :
    axial c η θ = -(osc η)⁻¹ * axial (side c) η θ := by
  have e (r : ℝ) : fderiv ℝ (fun s => c (θ, s)) r 1 = side c (θ, r) := by
    change fderiv ℝ (c ∘ fun s => (θ, s)) r 1 = _
    rw [(((h r).differentiableAt (by simp)).hasFDerivAt.comp r
      ((hasFDerivAt_const θ r).prodMk (hasFDerivAt_id r))).fderiv]
    rfl
  simpa only [axial, e] using axial_ibp hη hs.cd hs.compact

variable {m : ℕ} {P : Hy (Set Θ)} {j : Set ℝ} {c : Hy (Θ × ℝ → ℂ)}
  {θ : Hy Θ}

lemma crude (hc : Thin m P j c) (ho : Ev (IsOpen P)) (hj : IsCompact j)
    (η : Hy ℝ) (ht : Ev (θ ∈ P)) :
    JetAt .base m 1 (axial c η) θ := by
  have cost (r : Hy ℝ) : Fee m c (θ, r) :=
    (hc.full hj.isClosed ho).at_fee (ht.mono fun h => ⟨h, trivial⟩)
  have h : JetAt .base m (1 * volume.real j)
      (fun t => ∫ r in j, cis η r * c (t, r)) θ := by
    refine JetAt.setIntegral_compact' (f := fun t r => cis η r * c (t, r))
      (ev_const.mpr hj) (fun r _ => ?_) (fun r _ => ?_)
    · exact (cost r).cd.mono fun h =>
        (((cis_cd _).comp contDiff_snd).contDiffAt.mul h).of_le (finite_le m)
    · exact jet_times (X := 1) (by simp only [norm_cis]; exact .rfl)
        (cost r).jet.partial_left (by simp only [one_mul]; exact .rfl)
  apply (h.mono (Budget.bound_base.mpr (.const (1 * volume.real j)))).congr
  filter_upwards [ho, ht, hc.off] with _ ho ht hc
  filter_upwards [ho.mem_nhds ht] with t h
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by
    rw [hc t h r hr, mul_zero]

lemma take (hc : Thin (m+1) P j c) (ho : Ev (IsOpen P)) (hj : IsCompact j) :
    Thin m P j (side c) := by
  constructor
  · filter_upwards [hc.near_off hj.isClosed ho] with _ hs
    intro t ht r hr
    simp [side, (hs (t, r) ht hr).fderiv_eq]
  · exact tame_iff.mpr fun _ hz => (hc.tame.at_fee hz).fderiv.clm (Fee.std (0, 1))

/-- Joint axial Fourier estimate by integration by parts. -/
theorem rapid {l} (hc : Thin (m+l) P j c) (ho : Ev (IsOpen P)) (hj : IsCompact j)
    (η : Hy ℝ) (ht : Ev (θ ∈ P)) :
    JetAt .base m (bracket η ^ l)⁻¹ (axial c η) θ := by
  induction l generalizing c with
  | zero =>
    simp only [pow_zero, inv_one]
    exact hc.crude ho hj η ht
  | succ l ih =>
    rw [show (fun [UIdx] => (bracket η ^ (l+1))⁻¹) =
        (fun [UIdx] => (bracket η)⁻¹ * (bracket η ^ l)⁻¹) from
        funext fun _ => by rw [pow_succ', mul_inv]]
    have pos : Ev (0 < bracket η) := .of_forall (bracket_pos _)
    by_cases small : η ≲ 1
    · refine (ih (hc.mono (by omega))).mono (Budget.bound_base.mpr ?_)
      have h : bracket η ≲ 1 := Bound.add .rfl small.abs
      ugrow [h, pos]
    have big : 1 ≺ η := by ugrow [small]
    have n : Ev (η ≠ 0) := by ugrow [big]
    have cost : ‖-(osc η)⁻¹‖ ≲ (bracket η)⁻¹ := by
      have h : bracket η ≲ η := Bound.add big.bound (by change |η| ≲ η; ugrow [])
      simp only [norm_neg, norm_inv, norm_osc]
      ugrow [h, pos]
    apply (jet_times cost (ih (hc.take ho hj)) .rfl).congr
    filter_upwards [ho, ht, n, hc.tests hj, (hc.full hj.isClosed ho).cd] with _ ho ht n test cd
    filter_upwards [ho.mem_nhds ht] with t h
    exact slice_ibp n (fun r => cd (t, r) ⟨h, trivial⟩) (test t h)

lemma integrable (hc : Thin m P j c) (hj : IsCompact j) :
    Ev (∀ θ ∈ P, ∀ η, Integrable (fun r => cis η r * c (θ, r))) :=
  (hc.tests hj).mono fun test θ ht η =>
    axial_integrable η (test θ ht).cd.continuous (test θ ht).compact

end Thin

end

/-! ## Axial amplitude from the source -/

variable {Θ I : Type} [Fintype I] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  {m k d : ℕ} {w : Window} {fr : Frame Θ} {C Cg : ℝ}

lemma reading_thin {P : Hy (Set Θ)} (ho : Ev (IsOpen P))
    (hP : ∀ t : Hy Θ, Ev (t ∈ P) → ‖t‖ ≲ 1)
    {edge : Hy (Θ × ℝ → V 4)} {b : Hy (Θ × ℝ → I → ℂ)}
    (he : Tame m (P ×ˢ w.j) edge) (hb : Tame m (P ×ˢ w.j) b)
    {a : Hy (Screen Θ I)} {U : Set (V 4)} (ha : Thin m P U a) (hu : IsClosed U)
    (hl : Ev (∀ t ∈ P, ∀ r ∈ w.J, edge (t, r) ∈ U → r ∈ w.j)) :
    Thin m P w.j (w.reading edge b a) := by
  have off : Ev (∀ t ∈ P, ∀ r ∉ w.j, w.reading edge b a (t, r) = 0) := by
    filter_upwards [hl, ha.off] with _ hl ha
    intro t ht r hr
    by_cases h : r ∈ w.J
    · have n : edge (t, r) ∉ U := mt (hl t ht r h) hr
      rw [Window.reading, indicator_of_mem h, ha t ht _ n, dotProduct_zero]
    · exact indicator_of_notMem h _
  refine ⟨off, tame_iff.mpr fun z hz => ?_⟩
  have ht : Ev (z.1 ∈ P) := hz.mono (·.1)
  have af : Fee m a (z.1, edge z) :=
    (ha.full hu ho).at_fee (ht.mono fun h => ⟨h, trivial⟩)
  refine ((hb.at_fee hz).dot (Fee.comp (f := fun y => (y.1, edge y)) af
    ((Fee.id (hP z.1 ht)).left.prod (he.at_fee hz)))).congr ?_
  filter_upwards [hz] with _ hz
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (w.open_J.mem_nhds (w.subset hz.2))] with y hy
  exact indicator_of_mem (show y.2 ∈ w.J from hy) _

namespace Mark

variable {s : Hy (Mark Θ I)}

lemma armed (hs : Ev (s.Touch fr w k d C Cg)) :
    Data.Armed s.toData fr k d C := hs.mono Touch.toReady

lemma axis_thin (hs : Ev (s.Touch fr w k d C Cg)) :
    Thin (depth k d) fr.P w.j (s.axis w) := by
  apply reading_thin (ev_const.mpr fr.open_P)
    (fun t ht => norm_limited fr.cpt (ht.mono fun h => subset_closure h))
    (tame_paid (hs.mono Touch.edge)) (tame_paid (hs.mono Touch.b))
    (armed hs).thin fr.launch.isClosed
  exact hs.mono fun h t ht r hr hx => (h.straight t ht r hr hx).1

/-- Costs of the contact coefficient used to subtract the log. -/
public theorem axis_data (hs : Ev (s.Touch fr w k d C Cg)) :
    Tame k (fr.B ×ˢ univ) (s.axis w) ∧
      Ev (∀ θ ∈ fr.B, Test w.j (sectionAt θ (s.axis w))) := by
  have le : k ≤ depth k d := by have := room k d; omega
  have sub : fr.B ⊆ fr.P := subset_closure.trans fr.BP
  have thin := (axis_thin hs).mono le
  have reg := thin.full w.compact.isClosed (ev_const.mpr fr.open_P)
  exact ⟨tame_iff.mpr fun _ h => reg.at_fee (h.mono fun h => ⟨sub h.1, trivial⟩),
    (thin.tests w.compact).mono fun test θ ht => test θ (sub ht)⟩

open Shift

def correction (s : Mark Θ I) (w : Window) (a : Screen (ℝ × Θ) I) :=
  w.reading (pad s.edge) (pad s.b) a

variable {T : Hy (Set ℝ)}

lemma correction_thin (hs : Ev (s.Touch fr w k d C Cg))
    (hT : Tiny T)
    {g : Hy (Screen (ℝ × Θ) I)} (hg : Thin (2*k+2) (T ×ˢ fr.P) fr.U g) :
    Thin (2*k+2) (T ×ˢ fr.P) w.j (s.correction w g) := by
  have le : 2*k+2 ≤ depth k d := by have := room k d; omega
  refine reading_thin (hT.open_p.mono fun h => h.prod fr.open_P) ?_ ?_ ?_ hg
    fr.launch.isClosed ?_
  · intro t ht
    have h := hT.small t.1 (ht.mono fun h => h.1)
    have h' := norm_limited fr.cpt (x := t.2) (ht.mono fun h => subset_closure h.2)
    simp only [Prod.norm_def, Real.norm_eq_abs]
    exact Budget.bound_base.mp
      (.max (Budget.bound_base.mpr h.bound.abs) (Budget.bound_base.mpr h'))
  · exact tame_iff.mpr fun _ h => fee_pad ((fee_paid (hs.mono Touch.edge)
      (h.mono fun h => ⟨h.1.2, h.2⟩)).mono le)
  · exact tame_iff.mpr fun _ h => fee_pad ((fee_paid (hs.mono Touch.b)
      (h.mono fun h => ⟨h.1.2, h.2⟩)).mono le)
  · exact hs.mono fun h t ht r hr hx => (h.straight t.2 ht.2 r hr hx).1

/-! ## The source term in elliptic caps -/

def factor (ζ : V 3) : ℝ := (sp ζ ⬝ᵥ sp ζ)⁻¹

section
open SmoothBranching.Extensions

variable {s : Mark Θ I} {N : ℝ} {ξ v : V 3} {t : ℝ}
  {b g : Screen (ℝ × Θ) I} {θ : Θ}

lemma head_cis (hv : v 0 = 0) (r : ℝ) :
    cis N (move ξ v t ⬝ᵥ tx r 0) = cis (N * ξ 0) r := by
  rw [tx_single_zero, dotProduct_single]
  simp [move, hv, cis, osc, mul_assoc]

lemma payload (hs : s.Touch fr w k d C Cg) (hv : v 0 = 0)
    (hb : b = Division.plan (pad s.p) (Shift.phase s.toData ξ v)
      (pad s.χ) + N⁻¹ • g)
    (ht : θ ∈ fr.P) (hg : ∀ x ∉ fr.U, g ((t, θ), x) = 0) (r : ℝ) :
    w.J.indicator (fun y => s.b (θ, y) ⬝ᵥ
      twist N (Shift.phase s.toData ξ v) b ((t, θ), s.edge (θ, y))) r =
      factor (move ξ v t) • (cis (N * ξ 0) r * s.axis w (θ, r)) +
      N⁻¹ • (cis (N * ξ 0) r * s.correction w g ((t, θ), r)) := by
  let x := s.edge (θ, r)
  let ζ := move ξ v t
  by_cases h : r ∈ w.J
  swap
  · simp [axis, correction, Window.reading, h]
  simp only [axis, correction, Window.reading, indicator_of_mem h, twist, hb,
    Pi.add_apply, Pi.smul_apply]
  change s.b (θ, r) ⬝ᵥ cis N (ζ ⬝ᵥ s.label (θ, x)) •
      ((symbol (s.p (θ, x)) (grad (sectionAt θ (s.phase ζ)) x))⁻¹ • s.χ (θ, x) +
      N⁻¹ • g ((t, θ), x)) =
    factor ζ • (cis (N * ξ 0) r * (s.b (θ, r) ⬝ᵥ s.χ (θ, x))) +
      N⁻¹ • (cis (N * ξ 0) r * (s.b (θ, r) ⬝ᵥ g ((t, θ), x)))
  by_cases hx : x ∈ fr.U
  · obtain ⟨-, e, gram⟩ := hs.straight θ ht r h hx
    rw [gram ζ, e, head_cis hv, dotProduct_smul, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_add, smul_comm (cis ..),
      smul_comm (cis ..) N⁻¹]
    rfl
  · have z : s.χ (θ, x) = 0 :=
      by_contra fun hz => hx (hs.supp θ ht (subset_tsupport (sectionAt θ s.χ) hz))
    simp [z, hg x hx]

/-- The remaining symbol after model subtraction. -/
def symbolGap (N : ℝ) (ζ : V 3) : ℂ :=
  (((N^2)⁻¹ * factor ζ : ℝ) : ℂ) - Plane.hat (sp (N • ζ))

lemma error_formula (hs : s.Touch fr w k d C Cg) (hv : v 0 = 0)
    (hb : b = Division.plan (pad s.p) (Shift.phase s.toData ξ v)
      (pad s.χ) + N⁻¹ • g)
    (ht : θ ∈ fr.P) (hg : ∀ x ∉ fr.U, g ((t, θ), x) = 0)
    (hf : Test fr.U (sectionAt (t, θ) b))
    (hi : Integrable (fun r => cis (N * ξ 0) r * s.axis w (θ, r)))
    (hj : Integrable (fun r => cis (N * ξ 0) r * s.correction w g ((t, θ), r))) :
    s.remainder w (N • move ξ v t) θ -
        (N^3)⁻¹ • axial (s.correction w g) (N * ξ 0) (t, θ) =
      (s.tone (N • move ξ v t) θ - sourceTerm s.toData N ξ v b t θ) +
        symbolGap N (move ξ v t) * axial (s.axis w) (N * ξ 0) θ := by
  have htst : Test fr.U (sectionAt (t, θ) (twist N (Shift.phase s.toData ξ v) b)) :=
    hf.twist N (φ := fun x => move ξ v t ⬝ᵥ s.label (θ, x)) fun x hx =>
      contDiffAt_const.dotProduct (cd_section (hs.label.cd (θ, x) ⟨ht, hx⟩))
  have head : (N • move ξ v t) 0 = N * ξ 0 := by simp [move, hv]
  rw [remainder, Pi.sub_apply, modelTone, head, sourceTerm, hs.eqn θ ht _ htst,
    ← integral_indicator w.open_J.measurableSet]
  unfold sectionAt
  simp_rw [payload hs hv hb ht hg]
  rw [integral_add, integral_smul, integral_smul,
    smul_add (N^2)⁻¹, smul_smul, smul_smul, ← mul_inv, ← pow_succ]
  · unfold axial symbolGap
    simp only [Complex.real_smul]
    ring
  · exact hi.smul (factor (move ξ v t))
  · exact hj.smul N⁻¹

end

end Mark

namespace Mark

open Shift

variable {ξ : Hy (V 3)} {N : Hy ℝ}

/-- Cancellation with the plane log leaves a rapid symbol error. -/
lemma gap_small (hN : Ev (1 ≤ N)) (hx : ‖ξ‖ ≲ 1) (hl : 1 ≲ ‖sp ξ‖)
    {t : Hy ℝ} (ht : t ≺ 1) (v : V 3) (p : ℕ) :
    ‖symbolGap N (move ξ v t)‖ ≲ (N ^ p)⁻¹ := by
  have u : ‖sp ξ‖ ≲ 1 := .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sp_le _))) hx
  have shift : Ev (|‖sp (move ξ v t)‖ - ‖sp ξ‖| ≤ |t| * ‖sp v‖) :=
    .of_forall (by
      refine (abs_norm_sub_norm_le ..).trans ?_
      rw [move, sp_add, add_sub_cancel_left, sp_smul, norm_smul, Real.norm_eq_abs])
  exact Plane.hat_correction (ξ := sp (move ξ v t)) (by ugrow [shift, ht, hl])
    (by ugrow [shift, ht, u]) hN p

variable [FiniteDimensional ℝ Θ] {s : Hy (Mark Θ I)} {θ : Hy Θ}
  {v : V 3} {l : ℕ}

/-- In an elliptic cap, the remainder admits a smooth approximation
on each short frequency line. Movement along this line tests symbol
regularity with **no** change of frequency on the straightened source. -/
lemma fine (hs : Ev (s.Touch fr w k d C Cg))
    (hg : 0 < Cg) (hb : 1 ≺ N) (hN : Ev (1 ≤ N))
    (hx : ‖ξ‖ ≲ 1) (hf : 1 ≲ ‖sp ξ‖) (he : Ev (s.Elliptic Cg fr.P fr.U ξ))
    (hv : v 0 = 0) (hl : l ≤ k) (ht : fr.Inner θ) :
    Dither.Fine θ k l N ξ v
      ((N^3)⁻¹ * (bracket (N * ξ 0) ^ 2)⁻¹) (N ^ power k)⁻¹ (s.remainder w) := by
  obtain ⟨T, hT, tiny⟩ := Dither.tiny hb
  obtain ⟨b, g, ib, ig, plan, err⟩ := expansion (armed hs) hg hx he hN hT v
  have cg := correction_thin hs hT ig
  let η : Hy ℝ := N * ξ 0
  refine ⟨fun z => (N^3)⁻¹ • axial (s.correction w g) η z, fun t tsmall => ?_⟩
  have tm := tiny t tsmall
  have mem := ht.mem
  constructor
  · -- joint estimate on the surviving term
    have le : k + l + 2 ≤ 2*k+2 := by omega
    exact ((cg.mono le).rapid (hT.open_p.mono fun h => h.prod fr.open_P)
      w.compact η (tm.and mem)).const_smul .rfl
  · -- the parametrix and symbol errors are affordable even without t-derivatives
    have axis := axis_thin hs
    have le : k ≤ depth k d := by have := room k d; omega
    have crud := (axis.mono le).crude (ev_const.mpr fr.open_P) w.compact η mem
    have gap := gap_small hN hx hf (hT.small t tm) v (power k)
    apply ((err t tm θ ht).add (jet_times gap crud (by simp only [mul_one]; exact .rfl))).congr
    filter_upwards [hs, plan, ib.tests fr.launch, ig.off, axis.integrable w.compact,
      cg.integrable w.compact, tm, mem] with _ hs plan test off fi fj tm mem
    filter_upwards [fr.open_P.mem_nhds mem] with θ h
    exact error_formula hs hv plan h (off (t, θ) ⟨tm, h⟩)
      (test (t, θ) ⟨tm, h⟩) (fi θ h η) (fj (t, θ) ⟨tm, h⟩ η)

/-! ## All directions -/

/-- In an exiting cap, both the data and the model are already
small enough (also after limited spatial frequency changes). -/
lemma through (hs : Ev (s.Touch fr w k d C Cg))
    (hg : 0 < Cg) (hN : Ev (1 ≤ N)) (hx : ‖ξ‖ ≲ 1)
    (hf : 1 ≲ |ξ 0|) (he : Ev (s.Exits (depth k d) Cg fr.P fr.U fr.K fr.T ξ))
    (hv : v 0 = 0) (l : ℕ) (ht : fr.Inner θ) :
    JetAt .base k (N ^ power k)⁻¹ (diff v (s.remainder w) l (N • ξ)) θ := by
  have le : k + power k ≤ depth k d := by have := room k d; unfold power; omega
  refine diff_bound _ _ _ fun i => (exit_rate (armed hs) hg hx he hN
    (Bound.const ‖i • v‖) ht).sub (g := modelTone (s.axis w) (N • ξ + i • v)) ?_
  let q : Hy (V 3) := N • ξ + i • v
  apply jet_times (Plane.hat_limited (sp q))
    (((axis_thin hs).mono le).rapid (ev_const.mpr fr.open_P) w.compact (q 0) ht.mem)
  have h : N ≲ bracket (q 0) := by
    have g : Ev (|N * ξ 0| ≤ bracket (q 0)) :=
      .of_forall (by
        intro
        rw [bracket, show q 0 = N * ξ 0 by simp [q, hv]]
        exact le_add_of_nonneg_left zero_le_one)
    ugrow [g, hf]
  simp only [one_mul]
  exact (h.pow _).inv_rev (hN.mono fun h =>
    pow_ne_zero _ (ne_of_gt (zero_lt_one.trans_le h)))

variable {q : Hy (V 3)}

lemma low (hs : Ev (s.Touch fr w k d C Cg))
    (hq : ‖q‖ ≲ 1) (ht : fr.Inner θ) :
    JetAt .base k 1 (s.remainder w q) θ := by
  have le : k ≤ depth k d := by have := room k d; omega
  exact ((armed hs).low hq ht).sub (jet_times (Plane.hat_limited (sp q))
    (((axis_thin hs).mono le).crude (ev_const.mpr fr.open_P) w.compact (q 0) ht.mem)
    (by simp only [one_mul]; exact .rfl))

lemma weight_bound (q : Hy (V 3)) : bracket (q 0) ≲ bracket q :=
  .of_le (.of_forall (bracket_pos _).le) (.of_forall (add_le_add le_rfl (norm_le_pi_norm q 0)))

lemma tariff_small (hq : ‖q‖ ≲ 1) (l : ℕ) : 1 ≲ tariff l q := by
  have bw := (weight_bound q).trans (Bound.add .rfl hq)
  have p : Ev (0 < bracket (q 0)) := .of_forall (bracket_pos _)
  unfold tariff
  ugrow [bracket_small hq (l+3), bw, p]

lemma tariff_floor (hl : l ≤ k) (q : V 3) :
    (bracket q ^ power k)⁻¹ ≤ tariff l q := by
  rw [tariff, ← mul_inv]
  apply inv_anti₀ (mul_pos (pow_pos (bracket_pos _) _) (pow_pos (bracket_pos _) _))
  have h : bracket (q 0) ≤ bracket q := add_le_add le_rfl (norm_le_pi_norm q 0)
  calc
    _ ≤ bracket q ^ (l+3) * bracket q ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (bracket_pos _).le h _) (pow_nonneg (bracket_pos _).le _)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (bracket_one _) (by unfold power; omega)

lemma rate (hs : Ev (s.Touch fr w k d C Cg))
    (hg : 0 < Cg) (hv : v 0 = 0) (hl : l ≤ k) (ht : fr.Inner θ) :
    JetAt .base k (tariff l q) (diff v (s.remainder w) l q) θ := by
  by_cases hq : ‖q‖ ≲ 1
  · refine diff_bound q v l fun i =>
      (low hs ?_ ht).mono (Budget.bound_base.mpr (tariff_small hq _))
    exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
      (Bound.add hq (.const ‖i • v‖))
  change 1 ≺ ‖q‖ at hq
  let x : Hy (V 3) := direction q
  obtain ⟨hN, hx, he⟩ := freq_high hq
  have lim : ‖x‖ ≲ 1 := .of_ev_eq hx
  have budget : (‖q‖ ^ power k)⁻¹ ≲ tariff l q :=
    (bracket_high hq _).trans (.of_le (.of_forall
      (inv_nonneg.mpr (pow_nonneg (bracket_pos _).le _))) (.of_forall (tariff_floor hl q)))
  refine JetAt.congr (f := diff v (s.remainder w) l (‖q‖ • x)) ?_ (he.mono fun h =>
    (congrArg (diff v (s.remainder w) l) h).eventuallyEq)
  rcases ev_or.mp (hx.mp (hs.mono fun h => h.caps x)) with ell|ex
  · have hf : 1 ≲ ‖sp x‖ := by ugrow [ell.left, hg]
    refine (fine hs hg hq hN lim hf ell.right hv hl ht).estimate
      (hN.mono fun h => zero_lt_one.trans_le h) ?_ budget
    have h := (bracket_high hq (l+3)).mul (Bound.rfl (x := (bracket (q 0) ^ 2)⁻¹))
    apply h.congr _ (.of_forall rfl)
    filter_upwards [he] with _ e
    have eh : q 0 = ‖q‖ * x 0 := congrFun e 0
    rw [eh, pow_add, mul_inv, mul_assoc, mul_comm (‖q‖ ^ l)⁻¹]
  · have hf : 1 ≲ |x 0| := by ugrow [ex.left, hg]
    exact (through hs hg hN lim hf ex.right hv l ht).mono
      (Budget.bound_base.mpr budget)

end Mark

/-- The ordinary estimate for the contact case. -/
public theorem contact_estimate [FiniteDimensional ℝ Θ]
    (fr : Frame Θ) (w : Window)
    (k d : ℕ) (C Cg : ℝ) (hg : 0 < Cg)
    (l : ℕ) (hl : l ≤ k) (v : V 3) (hv : v 0 = 0) :
    ∃ L, 0 < L ∧ ∀ s : Mark Θ I, s.Touch fr w k d C Cg →
      DiffRate k fr.B l v L (s.remainder w) := by
  obtain ⟨L, hL, b⟩ := rate_uniform (k := k)
    (fun z : Mark Θ I × V 3 × Θ => z.1.Touch fr w k d C Cg ∧ z.2.2 ∈ fr.B)
    (fun z => tariff l z.2.1) (fun z => diff v (z.1.remainder w) l z.2.1) (fun z => z.2.2)
    (fun _ _ => (tariff_pos ..).le)
    (fun _ h => Mark.rate h.left hg hv hl (Frame.inner h.right))
  exact ⟨L, hL, fun s hs q θ ht => b (s, q, θ) ⟨hs, ht⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard
