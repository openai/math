module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.SoftInterpolationAndIntegration
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Entry.EntrySpectrum
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Berth
public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Cube
import OAI.Analysis.Calculus.JetBounds.Mollify
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.Fourier.RectangularTorus.Lattice

/-!
# Numerical registration: setting, shutters, interpolation and trims

Most of the registration construction works at ordinary scales (`Book`
contains one such setting); we keep numerical estimates on rapid errors
as well as on the exponentially small errors. Here we also give some
conveniences for jets and fees.

To prepare a physical field we work with a **trim**: smooth, compact,
matching the physical field times an outer shutter up to exponential
errors. For the solenoidal fields going to the launches we use the
Bog operator; for plain trims, mollification.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Entry

open LayerGeneration VortexLayer Set Function Filter
open scoped ContDiff Topology FastNormed FastVector FastPacket

/-! ## Setting -/

/-- One visit at one ordinary scale. -/
structure Book (p : ChamberPackets.CostBounds) where
  c : Camera p
  bank : LayerGeneration.TierBudgets
  P : Plan
  Λ : VortexLayer.Carriers
  k : ℕ
  W : ℝ
  ε : ℝ
  l : Lens
  η : R3 → R3
  s : Scan
  s' : Scan
  ex : Exhibit

variable {p : ChamberPackets.CostBounds}

namespace Book

variable (b : Book p)

abbrev w := b.c.wall
abbrev D := b.w.D
abbrev box := cube 0 b.P.L
abbrev core := b.c.C 130
abbrev active := Cargo.cabins b.c

/- Wall physical coordinates at launch throughout:
* `Γ` and `Γe` the two relabelings of the spectrum ledger (viscous and Euler).
* `φ` and `π` the corresponding potentials, `Z` Euler variation relabeling.
* `Ω`, `ω`: base vorticities. `δ`, `δ₂`: viscous derivatives.
-/
abbrev Γ := b.ex.l.Γ
abbrev Γe := b.ex.l.Γe
abbrev φ := b.ex.l.π
abbrev Z := b.ex.l.Z
abbrev T := b.P.T.F b.P.f
/-- From camera label to split labels by spectral sampling, and then to wall
physical position via the reference chart, **before** either ledger relabeling. -/
abbrev sample := b.T ∘ b.l.sample
abbrev «ω» := b.ex.E.ω b.P.f
abbrev π := b.ex.E.π b.P.f
abbrev Ω := b.ex.C.base b.P.f
abbrev δ := b.ex.C.δ b.P.f
abbrev δ₂ := b.ex.C.δ₂ b.P.f

/-- Licensing a higher precision of comparison with the model. -/
structure High (R : ℝ) : Prop where
  range : p.big 950 ≤ R ∧ R ≤ p.x 0.001
  chart (x) : x ∈ b.c.C 200 → dist (b.Γe (b.sample x)) (b.c.e x) ≤ (R ^ 100)⁻¹

/-- Setting for the numerical registration construction. -/
class Ok : Prop where
  color : Color p b.bank
  plan : b.P.OK b.bank
  depth : 500 ≤ b.k
  lands : MapsTo b.l.sample (b.c.C 200) b.P.core
  frame : Framed b.c b.bank b.P b.Λ b.l b.η
  guest : Guest b.c b.bank b.P b.Λ b.k b.W b.ε b.s b.s' b.ex
  high : b.High (p.big 950)
  comparison (y) : y ∈ b.box → dist (b.η y) (b.ω y) ≤ (p.big 950)⁻¹
  bog : Bog.totalCost ≤ p.S

export Ok (color plan depth lands frame guest high comparison bog)

variable [b.Ok]

lemma cam : b.c.Ok := b.frame.stage.ok
lemma jac : b.c.Jac := b.frame.stage.jac

lemma sampling : Sampling b.c b.bank b.P b.Λ b.k b.l :=
  ⟨b.color, b.plan, b.depth, b.cam, b.frame.frame, b.frame.coated, b.frame.aim, b.lands⟩

lemma end_deep : b.P.f ∈ b.P.deep := right_mem_Icc.mpr b.plan.timeline.2.2.1

lemma ledger : b.ex.l.Good b.bank b.P b.Λ b.k b.ε b.ex.C b.ex.E :=
  b.guest.goods.ledger

lemma count {k} (h : k ≤ 500) : k ≤ b.k := h.trans b.depth

lemma fee : b.ε ≤ (b.W ^ (10 ^ 20 : ℕ))⁻¹ := b.guest.fee.fee

@[trop_rule pay]
lemma W_bounds [p.Ready] : Tropical.Trop.Trigger b.W (p.a 920 ≤ b.W ∧ b.W ≤ p.V) := by
  constructor <;> spend [b.fee, b.guest.fee.low, b.guest.echo.min, b.color.Rs]

end Book

/-! ## Prices

Bring the packet and jet calculus in with conventions:

* `J`: physical-space jets, on viscous radius.
* `Hard`, `Soft`: packet price, two tiers of probe weights etc. Use
  interpolation in the passage Hard → Soft to convert sup-norm
  smallness into packet smallness; our version of `lem:RN.margin`
  at needed prices. We specialize for:

  * pre-V expenditure (up to `[919]`): through-value `supRate` ⇒ price `packetRate`;
  * polynomial expenditure (up to `p.big 932`): through-value `(p.big 934)⁻¹` ⇒ price `(p.big 933)⁻¹`.

  Thus in the former case we don't need through-value smallness on or under
  the viscous length. This goes together with compiling matched ledgers
  under a relabeling, not just separately for each registration attached
  to a common physical point.

Order guide here and below:

* price jets order 400; trim errors and sampling packets 390;
  can afford one derivative on the former errors, use 380 in the compiler;
* compile order 370 (Euler), 360 (viscous); budget each registration's
  displacement and differential one order above;
* release at order 350.

Each step has room to spend a few orders.
-/

section

variable {E : Type} [NormedAddCommGroup E]

/-- Global physical jets on the viscous length. -/
abbrev J (p : ChamberPackets.CostBounds) (n : ℕ) [NormedSpace ℝ E] (f : R3 → E) (A : ℝ) :=
  JetBoundOn n 1 p.V⁻¹ f univ A

namespace J

variable [NormedSpace ℝ E] {f g : R3 → E} {n : ℕ} {A B : ℝ}

lemma value (h : J p n f A) (x) : ‖f x‖ ≤ A := (h.everywhere x).norm_le

lemma dist_le (h : J p n (f - g) A) (x) : dist (f x) (g x) ≤ A :=
  (dist_eq_norm ..).trans_le (value h x)

lemma add_back (h : J p n (f - g) A) (hg : J p n g B) :
    J p n f (A + B) :=
  (sub_add_cancel f g) ▸ (show J p n (f - g + g) (A + B) from h.add hg)

lemma diff (h : J p (n + 1) f A) : Differentiable ℝ f :=
  h.contDiff.differentiable (by simp)

variable [p.Ready]

lemma lip (h : J p (n + 1) f A) (x y) :
    dist (f x) (f y) ≤ (A * p.V) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← div_inv_eq_mul A]
  exact h.norm_sub_le (by spend []) (Nat.succ_pos n) (convex_univ ..) trivial trivial

lemma derivative (h : J p (n + 1) f A) (hn : n ≤ 500) :
    J p n (fderiv ℝ f) (p.V ^ 2 * A) :=
  (h.fderiv (by spend [])).weaken (by
    have : (n : ℝ) ≤ 500 := by exact_mod_cast hn
    rw [max_self, Real.rpow_one]
    spend [this, h.nonneg univ_nonempty])

lemma sharp (h : J p (n + 1) f A) (hn : n ≤ 500) :
    ChamberPackets.Sharp p n f (1000 * A) :=
  (h.holder convex_univ (by constructor <;> norm_num) (by spend [])).weaken (by
    have : (n : ℝ) ≤ 500 := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) (h.nonneg univ_nonempty))

lemma unit (h : J p n f A) : JetBoundOn n 1 1 f univ (p.V ^ n * A) := by
  simpa [p.V_pos.ne'] using h.scale (show 1 ≤ p.V by spend [])

/-- Interpolating tiny errors known already to be polynomially controlled. -/
lemma focus {m} (h : J p m f A) (ha : A ≤ p.big 930)
    (hm : n + 2 ≤ m) (hn : n + 2 ≤ 500)
    (hb : ∀ x, ‖f x‖ ≤ B) :
    J p n f (p.big 931 * B ^ (0.0005 : ℝ)) :=
  ((Sharp.interp (sharp ((h.order hm).weaken ha) (by omega)) (by omega) hb).jetOn).weaken
    (by spend [(norm_nonneg _).trans (hb 0)])

end J

variable [NormedSpace ℝ E]

namespace Book

variable (b : Book p)

/-- Static Ball, at solver order `k`, strict tier. -/
abbrev Hard (k : ℕ) (f : R3 → E) (A : ℝ) :=
  Ball b.c k 0 (fun _ => f) A

/-- Ball after interpolation. -/
abbrev Soft (k : ℕ) (f : R3 → E) (A : ℝ) :=
  Ball b.c k slot (fun _ => f) A

/-- Smallness conventions for suppressing residuals. -/
abbrev supRate := (b.W ^ (10 ^ 17 : ℕ))⁻¹
abbrev packetRate := (b.W ^ (10 ^ 6 : ℕ))⁻¹

lemma soft_slot : slot.Ok := by
  constructor <;> norm_num [slot]

variable {b} [b.Ok] {k m : ℕ} {f : R3 → E} {A : ℝ}

lemma Hard.soft [p.Ready] (hf : b.Hard k f A) (hk : 350 ≤ k := by decide) :
    b.Soft 350 f A :=
  (hf.order hk).slot b.cam soft_slot.zero_le

variable [CompleteSpace E]

lemma Hard.smooth (hf : b.Hard k f A) : ContDiff ℝ ∞ f :=
  (hf.good b.cam).smooth 0

variable [p.Ready]

lemma Hard.jet (hf : b.Hard k f A) (hk : k ≤ 400) :
    J p k f (p.a 880.11 * A) :=
  ((hf.strong b.cam Slot.ok_zero hk).sharp 0).jetOn

private lemma soften {a τ} (hf : b.Hard m f A)
    (hk : k + 1 ≤ m) (hm : k + 1 ≤ 400) (ha : A ≤ a) (ha' : 1 ≤ a)
    (hl : (p.x 0.001)⁻¹ ≤ τ) (hu : τ ≤ 1) (h : ∀ x, ‖f x‖ ≤ τ) :
    b.Soft k f (p.a 880.5 * a * τ ^ (0.00000002 : ℝ)) :=
  ((hf.order hk).weaken ha).interp b.cam Slot.ok_zero soft_slot hm (by decide)
    (by change _ ≤ 0.01 - 0; rw [sub_zero]; spend []) hl hu
    (fun _ x => by spend [h x, ha'])

lemma Hard.suppress (hf : b.Hard m f A) (hk : k + 1 ≤ m) (hm : k + 1 ≤ 400)
    (ha : A ≤ p.a 919) (h : ∀ x, ‖f x‖ ≤ b.supRate) :
    b.Soft k f b.packetRate :=
  (soften hf hk hm ha (by spend []) (by spend []) (by spend []) h).weaken (by spend [])

lemma Hard.fast (hf : b.Hard m f A) (hk : k + 1 ≤ m) (hm : k + 1 ≤ 400)
    (ha : A ≤ p.big 932) (h : ∀ x, ‖f x‖ ≤ (p.big 934)⁻¹) :
    b.Soft k f (p.big 933)⁻¹ :=
  (soften hf hk hm ha (by spend []) (by spend []) (by spend []) h).weaken (by spend [])

end Book
end

/-! ## Geometry -/

namespace Book
variable (b : Book p) [b.Ok]

lemma radius : 1 ≤ b.D := b.cam.radius.1

lemma pos : 0 < b.D := b.cam.wall_pos

lemma large : 100 * b.D ≤ b.P.L := b.frame.room.2

lemma period_pos : 0 < b.P.L := by linarith only [b.large, b.pos]

lemma core_sub : b.core ⊆ b.c.C 200 := b.cam.C.mono (by norm_num)

lemma inside {x} (h : x ∈ b.c.C 200) : ‖b.c.e x‖ ≤ 1.4 * b.D :=
  b.cam.inside (b.cam.C.mono (by norm_num) h)

lemma seat : 6 * b.bank.seat < 0.1 * b.D := by
  have h : 100 * b.bank.seat ≤ b.D := b.frame.room.1
  linarith only [h, b.pos]

lemma active_sub {u} (h : u ≤ 1000) : b.active u ⊆ b.core :=
  b.cam.cabins_inside h (by norm_num)

lemma model : b.Hard 380 b.η (p.a 899) := b.frame.model.ball.ball

lemma kept {f : R3 → R3} (h : support f ⊆ b.c.e '' b.c.C 200) :
    b.w.In 0 (fun _ => f) := by
  intro _ y hy
  by_contra hn
  obtain ⟨x, hx, rfl⟩ := h hn
  exact hy.not_ge ((b.inside hx).trans
    (mul_le_mul_of_nonneg_right (by norm_num [Wall.rim]) b.pos.le))

lemma in_box {x} (h : ‖x‖ ≤ 2 * b.D) : x ∈ b.box :=
  mem_cube_of_norm (by rw [sub_zero]; linarith only [b.large, b.pos, h])

lemma fixed {x} (hx : x ∈ b.box) (h : 0.1 * b.D ≤ ‖x‖) :
    b.Γ x = x ∧ b.Γe x = x :=
  ⟨b.ledger.γ.supp _ hx (b.seat.trans_le h), b.ledger.γe.supp _ hx (b.seat.trans_le h)⟩

lemma exterior {x} (hx : x ∈ b.box) (h : 0.1 * b.D ≤ ‖x‖) :
    b.π =ᶠ[𝓝 x] 0 ∧ b.ω =ᶠ[𝓝 x] 0 := by
  have e : 6 * b.bank.seat < perDist b.P.L 0 x := by
    rw [perDist_comm, perDist_of_coord (mem_cube_iff.mp hx), dist_zero_right]
    exact b.seat.trans_le h
  have hs := ((continuous_perDist _ _).continuousAt.eventually (lt_mem_nhds e)).mono
    fun y hy => b.guest.goods.euler.support _ b.end_deep y (by
      rintro ⟨z, _, hz, k, rfl⟩
      rw [perDist_shift_right] at hy
      exact hy.not_ge ((perDist_le ..).trans
        ((dist_zero_left _).trans_le (b.plan.size _ b.end_deep _ hz))))
  refine ⟨hs.mono fun _ h => h.2, ?_⟩
  have hm : b.ex.E.m b.P.f =ᶠ[𝓝 x] 0 := hs.mono fun _ h => h.1
  filter_upwards [hm.eventually_nhds] with y hy
  exact (curl_op.congr hy).trans (congrFun curl_op.zero y)

/-! ### Outer shutter -/

def χ := b.w.shutter 1.665 1.67 0

omit [b.Ok] in
lemma χ_le (x) : ‖b.χ x‖ ≤ 1 :=
  let h := b.w.shutter_bounds 1.665 1.67 0 x
  (Real.norm_of_nonneg h.1).trans_le h.2

lemma χ_around {x} (h : ‖x‖ < 1.665 * b.D) : b.χ =ᶠ[𝓝 x] 1 :=
  Wall.shutter_around b.pos (by norm_num) _ h

lemma χ_one {x} (h : ‖x‖ ≤ 1.665 * b.D) : b.χ x = 1 :=
  Wall.shutter_one b.pos (by norm_num) _ h

lemma χ_kept : b.w.Kept 1.67 (fun _ => b.χ) :=
  (Wall.shutter_kept (q := 1.665) b.pos (by norm_num) (by norm_num)).time (fun _ => 0)

lemma χ_box {x} (h : b.χ x ≠ 0) : x ∈ b.box :=
  b.in_box (le_of_not_gt fun hn => h (b.χ_kept 0 _ (by linarith only [hn, b.pos])))

lemma χ_front {x} (h : fderiv ℝ b.χ x ≠ 0) : x ∈ b.box ∧ 0.1 * b.D ≤ ‖x‖ :=
  ⟨b.in_box (le_of_not_gt fun hn => h (b.χ_kept.fderiv 0 _ (by linarith only [hn, b.pos]))),
   le_of_not_gt fun hn => h ((b.χ_around (by linarith only [hn, b.pos])).fderiv_eq.trans
     (by simp))⟩

lemma χ_jet [p.Ready] : J p 400 b.χ p.L :=
  ((Wall.shutter_strong p b.radius (by norm_num) (by norm_num) (by decide)).sharp 0).jetOn

lemma euler_box {x} (hx : x ∈ b.box) :
    b.χ • b.π =ᶠ[𝓝 x] b.π ∧ b.χ • b.ω =ᶠ[𝓝 x] b.ω := by
  rcases lt_or_ge ‖x‖ (0.1 * b.D) with h | h
  · have e := b.χ_around (x := x) (by linarith only [h, b.pos])
    constructor <;> filter_upwards [e] with _ hy <;> rw [Pi.smul_apply', hy, Pi.one_apply, one_smul]
  · obtain ⟨e, e'⟩ := b.exterior hx h
    constructor <;>
      filter_upwards [e, e'] with _ hy hy' <;>
      simp only [Pi.smul_apply', hy, hy', Pi.zero_apply, smul_zero]

end Book

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Trims -/

open Metric

/-- Smooth stand-in with exponentially accurate imprint. -/
structure Imprint (p : ChamberPackets.CostBounds) (f y : R3 → E) : Prop where
  smooth : ContDiff ℝ ∞ y
  error : J p 380 (y - f) (p.x 1.16)⁻¹

namespace Book

variable (b : Book p)

/-- Smooth compact stand-in, imprinting after application of the
outer shutter. -/
structure Trim (f y : R3 → E) : Prop where
  smooth : ContDiff ℝ ∞ y
  kept : b.w.In 0 (fun _ => y)
  error : J p 390 (y - b.χ • f) (p.x 1.17)⁻¹

variable {b} {f y : R3 → E}

lemma Trim.imprint [p.Ready] (h : b.Trim f y) : Imprint p (b.χ • f) y :=
  ⟨h.smooth, (h.error.order (by decide)).weaken (by spend [])⟩

variable [CompleteSpace E]

private lemma keep_mollify {u v δ : ℝ}
    (h : b.w.Kept u (fun _ => f)) (hδ : 0 < δ) (hv : u * b.D + δ ≤ v * b.D) :
    b.w.Kept v (fun _ => mollify δ f) := by
  intro t x hx
  refine (mollify_congr hδ.le ?_).trans (congrFun (mollify_const δ 0) x)
  intro y hy
  exact h t y (by
    have he := (norm_sub_norm_le x y).trans ((dist_eq_norm ..).symm.trans_le
      ((dist_comm ..).trans_le hy))
    linarith only [he, hx, hv])

variable [p.Ready] (b) [b.Ok]

/-- Crude physical admissibility (also for Basic lines). -/
abbrev Crude (_b : Book p) (f : R3 → E) :=
  J p 400 f (p.big 928.1)

lemma trim (hf : b.Crude f) : ∃ y, b.Trim f y := by
  have h := b.χ_jet.smul hf
  obtain ⟨δ, hδ, he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT
      (show (0 : ℝ) < 0.001 by norm_num))).and
    ((h.order (by decide)).eventually_mollify_error (k := 390)
      (by spend []) (show 0 < (p.x 1.17)⁻¹ by spend []))).exists
  exact ⟨_, contDiff_mollify hδ.1 h.contDiff.continuous.locallyIntegrable,
    keep_mollify (b.χ_kept.smul _) hδ.1 (by unfold Wall.rim; linarith only [hδ.2, b.radius]), he⟩

/-! ### Trimming divergence-free -/

variable {u : R3 → R3}

private lemma seal_candidate (hj : b.Crude u) (ht : Tiniest b.c b.P u) :
    ∃ g, Seal b.c g ∧ (b.w.Kept 1.665 (fun _ => g)) ∧ J p 400 g (p.big 929) ∧
    ∀ x ∈ b.box, dist (u x) (g x) ≤ (p.x 1.19)⁻¹ := by
  let r := 1.66 * b.D
  let s := 1.665 * b.D
  have hd := b.pos
  have hr : 0 < r := by unfold r; positivity
  have hs : r < s := by unfold r s; linarith only [hd]
  let g := Analysis.DifferentialForms.SolenoidalCutoff.trim 0 r s u
  have hw : s - r = 0.005 * b.D := by unfold s r; ring
  have hc : Bog.trimCost Bog.totalCost r s ≤ p.V := by
    rw [Bog.trimCost, hw]
    unfold s
    spend [hd, Bog.one_le_totalCost, b.bog]
  have hg : b.w.Kept 1.665 (fun _ => g) :=
    fun _ _ hx => by_contra fun hn =>
      hx.not_ge (mem_closedBall_zero_iff.mp (Bog.trim_support hr hs hn))
  have hcost : J p 400 g (p.big 929) := by
    have hz := (Bog.trim_full ℝ 0 hr hs).jetOn le_rfl (by spend [])
      (by spend [hw, b.radius, Bog.one_le_totalCost, b.bog])
      ((hj.subset (subset_univ _)).mono le_rfl (by norm_num) le_rfl)
    exact ((((hz.lower 1).scale (show 1 ≤ p.S by spend [])).shrink
      (by push_cast; spend [])).weaken (by spend [hc]))
  refine ⟨g, ⟨?_, ?_, contDiff_iff_contDiffAt.mpr fun x =>
    (Bog.trim_full ℝ 0 hr hs).smooth le_rfl (fun _ _ => ht.smooth.smooth.contDiffAt) x trivial⟩,
    hg, hcost, fun x hx => ?_⟩
  · exact hg.weaken hd (by norm_num [Wall.rim])
  · exact Bog.trim_solution hr hs (fun _ _ => (hj.contDiff.of_le (by norm_num)).contDiffAt)
      (fun _ _ => congrFun ht.div _)
  · rcases le_or_gt ‖x‖ r with h | h
    · have : g x = u x := Bog.trim_inside hr hs (mem_closedBall_zero_iff.mpr h)
      rw [this, dist_self]; spend []
    · have hz : ‖g x‖ ≤ _ :=
        (Bog.trim_tail ℝ 0 hr hs).norm_le ht.smooth.smooth.continuous.continuousOn
          (fun z hz => ht.small z (b.in_box ((mem_closedBall_zero_iff.mp hz.1).trans
            (by unfold s; linarith only [hd]))) (not_lt.mp (mt mem_ball_zero_iff.mpr hz.2)))
          x (mt mem_ball_zero_iff.mp h.not_gt)
      exact (dist_le_norm_add_norm ..).trans (by spend [hz, hc, ht.small x hx h.le])

structure Sealed (u v : R3 → R3) : Prop extends b.Trim u v where
  div : coordDivergence v = 0
  matched : JetBoundOn 200 1 1 (u - periodize b.P.L v) univ (p.x 1.14)⁻¹

omit [p.Ready] [b.Ok] in
section
variable {b} {v : R3 → R3}

lemma Sealed.toSeal (h : b.Sealed u v) : Seal b.c v := ⟨h.kept, h.div, h.smooth⟩

lemma Sealed.one (h : b.Sealed u v) (ht : Tiniest b.c b.P u) {X} :
    RN.Start.One b.P.L b.c X (pullTwo X v) u :=
  ⟨ht.div, ht.smooth, _, h.toSeal, rfl, h.matched⟩

end

lemma sealed (hj : b.Crude u) (ht : Tiniest b.c b.P u) :
    ∃ v, b.Sealed u v := by
  obtain ⟨g, hs, hk, h, he⟩ := b.seal_candidate hj ht
  have hd : Wall.rim 0 * b.D < b.P.L / 2 := by
    unfold Wall.rim; linarith only [b.pos, b.large]
  have eq (x) (hx : x ∈ b.box) : periodize b.P.L g x = g x :=
    (periodize_eventuallyEq_of_le b.period_pos hd (hs.compact.support 0)
      (by simpa using mem_cube_iff.mp hx)).eq_of_nhds
  have err : J p 390 (u - periodize b.P.L g) (p.x 1.18)⁻¹ := by
    apply JetBoundOn.weaken
      (J.focus (hj.sub (JetBoundOn.periodize (hj := h) b.period_pos hd (hs.compact.support 0)))
      (by spend []) (by decide) (by decide) (B := (p.x 1.19)⁻¹) ?_) (by spend [])
    intro x
    obtain ⟨k, hy⟩ := exists_shift_mem_perBox b.period_pos x
    have hz : x + perShift b.P.L k ∈ b.box := fun i => by
      simpa [neg_div] using Ico_subset_Icc_self (hy i)
    rw [← ht.smooth.per.perShift x k, ← periodize_perShift _ _ x k, eq _ hz, ← dist_eq_norm]
    exact he _ hz
  refine ⟨g, ⟨hs.smooth, hs.compact, ?_⟩, hs.div,
    (J.unit (err.order (by decide))).weaken (by spend [])⟩
  have ep : b.χ • periodize b.P.L g = g := by
    funext x
    rw [Pi.smul_apply']
    trans b.χ x • g x
    · by_cases hx : b.χ x = 0
      · simp [hx]
      · rw [eq _ (b.χ_box hx)]
    rcases le_or_gt ‖x‖ (1.665 * b.D) with hi | ho
    · rw [b.χ_one hi, one_smul]
    · rw [show g x = _ from hk 0 _ ho, smul_zero]
  rw [← ep, ← neg_sub, ← smul_sub]
  exact ((b.χ_jet.order (by decide)).smul err).neg.weaken (by spend [])

end Book
end PressureFeedback.ChamberPackets.Entry

end

end OAI.MathematicalPhysics.NavierStokes
