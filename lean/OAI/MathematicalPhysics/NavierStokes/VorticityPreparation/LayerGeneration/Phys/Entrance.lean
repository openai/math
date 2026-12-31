module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Analytic
public import OAI.Analysis.Fourier.RectangularTorus.Periodize

/-!
# Entrance histories for a licensed test

The `Tour` packages the data of such a test. Here we complexify the
entrance data and set up the impulse decomposition used on both
sides of the pilot separation time.

* Spectator assigned at the start; pilot assigned at the split.
  In each case we split **impulse** (by a smooth cutoff) and take curl.
* `pre`, `post`: same total vorticity throughout, because the same
  chamber with the same initial data; untouched spectator.
* `Ready`, `Clear`: uniform estimates reached during the pre-split
  stage, respectively after both stages through release.
  Here: basic checks, analytic dependence structurally, **not**
  yet the propagation of the estimates.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Filter
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys
open Bleaching Chamber Purify

section Blending
/-! ## Affine complexification from values at zero and one -/

variable {K : Type} [RCLike K]
  {n : ℕ} {d : Rigging} {A : ℝ}

/-- Blend two colors (values or fields below), complex affinely in `z`. -/
def blend (z : K) (a b : R3) : V 3 K :=
  (1 - z) • ofRealVec K a + z • ofRealVec K b

def tint (z : K) (f g : R3 → R3) : R3 → V 3 K :=
  fun x => blend z (f x) (g x)

lemma blend_cast (u : ℝ) (a b : R3) :
    blend (u : ℂ) a b = ofRealVec ℂ (blend u a b) := by
  simp [blend, ← Complex.ofReal_sub, ← Complex.ofReal_one]

lemma blend_line (u : ℝ) (a b : R3) :
    blend u (a + (0 : ℝ) • b) (a + (1 : ℝ) • b) = a + u • b := by
  simp [blend, sub_smul, smul_add]
  abel

lemma blend_hol (a b : R3) : Differentiable ℂ (fun z : ℂ => blend z a b) := by
  unfold blend
  fun_prop

lemma blend_add (z : K) (a b c d : R3) :
    blend z (a + c) (b + d) = blend z a b + blend z c d := by
  simp only [blend, map_add, smul_add]
  abel

variable {z : K}

lemma tint_cost (hz : ‖z‖ ≤ 1) (ha : 0 ≤ A) :
    ‖1 - z‖ * A + ‖z‖ * A ≤ 3 * A := by
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ ha
  linarith [norm_sub_le (1 : K) z, norm_one (α := K)]

lemma blend_norm (hz : ‖z‖ ≤ 1) {a b : R3} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) :
    ‖blend z a b‖ ≤ 3 * A := by
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, norm_ofRealVec, norm_ofRealVec]
  exact le_trans (by gcongr) (tint_cost hz ((norm_nonneg _).trans ha))

lemma Band.tint {c L I} {f g : R3 → R3} (hf : Band c L I n (fun _ => f) A)
    (hg : Band c L I n (fun _ => g) A) (hz : ‖z‖ ≤ 1) (ha : 0 ≤ A) :
    Band c L I n (fun _ => tint z f g) (3 * A) :=
  (((hf.complex K).scale (1 - z)).add ((hg.complex K).scale z)).trim (tint_cost hz ha)

lemma Draft.tint {I f g} (hf : Draft d I n f A) (hg : Draft d I n g A)
    (hz : ‖z‖ ≤ 1) (ha : 0 ≤ A) :
    Draft d I n (fun t => tint z (f t) (g t)) (3 * A) :=
  (((hf.complex K).scale (1 - z)).add ((hg.complex K).scale z)).weaken (tint_cost hz ha)

lemma curl_tint (z : K) {f g : R3 → R3} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    curl (tint z f g) = tint z (curl f) (curl g) := by
  have h1 : Differentiable ℝ (fun x => (1 - z) • ofRealVec K (f x)) := by fun_prop
  have h2 : Differentiable ℝ (fun x => z • ofRealVec K (g x)) := by fun_prop
  funext x
  refine (curl_op.add (h1 x) (h2 x)).trans ?_
  rw [curl_op.const_smul, curl_op.const_smul, curl_ofRealVec, curl_ofRealVec]
  rfl

end Blending

section Entry
/-! ## Complex entrance data -/

/-- A licensed test and uniform rank/estimator guarantees. -/
structure Tour (d : Rigging) (k : ℕ) where
  r : Ripple
  K : Set R3
  z : Setting d.p
  Λ : VortexLayer.Carriers
  D : Design
  s : Scan
  ok : d.OK
  license : License d r K z Λ k D s
  weight : Weight d.p (high k)
  real : Bleaching.RealLaw d.p

/-- Needed for purification on the chosen field. -/
class Stock (p : TierBudgets) (k : ℕ) (K : Type) [RCLike K] : Prop where
  oven : Oven p K (high k)
  law : Bleaching.Law p K

lemma before : start ≤ release := by norm_num [start, release]

namespace Tour
variable {d : Rigging} {k : ℕ} (w : Tour d k)
  {K : Type} [RCLike K] {z : K} {u : ℝ}

/-- Real incident beyond `H`. -/
def ext (u : ℝ) := (w.s.pt u).w + (w.s.pt u).e

/-- Its complex extension, constructed from admissible samples (zero and one). -/
def fog (z : K) : VF K := fun t => tint z (w.ext 0 t) (w.ext 1 t)

/-- Viscosity uncertainty, extended in the same way. -/
def err (z : K) : K := (1 - z) * ↑(w.s.pt 0).ζ + z * ↑(w.s.pt 1).ζ

/-- Single feed for the chamber, through release. -/
def feed (z : K) : Feed K d.L start where
  seed := tint z (w.s.pt 0).m (w.s.pt 1).m
  q := wind d (w.fog z)
  ν := (↑(d.p.V⁻¹ ^ 2 : ℝ) : K) * (1 + w.err z)

lemma seed_real (u : ℝ) : (w.feed u).seed = (w.s.pt u).m :=
  funext fun _ => blend_line ..

lemma fog_real (u : ℝ) : w.fog u = w.ext u := funext fun _ => funext fun _ =>
  (blend_add ..).trans (congrArg₂ (· + ·) (blend_line ..) (blend_line ..))

lemma q_real (u : ℝ) : (w.feed u).q = Pool.inc d w.s u := by
  change _ + w.fog u = (d.H + _) + _
  rw [fog_real, add_assoc]
  simp [Function.comp_def, ext]

lemma err_real (u : ℝ) : w.err u = (w.s.pt u).ζ := by
  simp [err, Scan.pt]
  ring

lemma ν_real (u : ℝ) : (w.feed u).ν = (w.s.pt u).ν d.p := by
  simp [feed, err_real, Input.ν, Real.rpow_neg (show 0 ≤ d.p.V by pay []), inv_pow]

lemma match_feed (u : ℝ) (b) : (w.feed u).Match (w.feed (u : ℂ)) b where
  ν := by simp [feed, err]
  seed := funext fun _ => blend_cast ..
  q t _ := by
    funext x
    simp [feed, fog, wind, tint, blend_cast, Chamber.complexify]

lemma holo_feed (D b) : Feed.Holo w.feed D b where
  seed _ := (blend_hol _ _).differentiableOn
  q _ _ _ := (differentiableOn_const _).add (blend_hol _ _).differentiableOn
  ν := by simp only [feed, err]; fun_prop

lemma input (hu : |u| ≤ 1) : (w.s.pt u).OK d.p d.plan w.Λ k w.D :=
  w.license.scan _ hu

include w
lemma err_bound (hz : ‖z‖ ≤ 1) : ‖w.err z‖ ≤ 3 * d.p.V ^ (-0.001 : ℝ) := by
  have h0 := (w.input (u := 0) (by norm_num)).ζ
  have h1 := (w.input (u := 1) (by norm_num)).ζ
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
  exact le_trans (by gcongr) (tint_cost hz (by payfund []))

lemma wet (hz : ‖z‖ ≤ 1) : Wet d.p (w.feed z).ν := by
  unfold Wet
  simp only [feed, mul_add, mul_one, add_sub_cancel_left, norm_mul, RCLike.norm_ofReal]
  payfund [w.err_bound hz]

lemma visc_real (hu : |u| ≤ 1) :
    |d.p.V ^ 2 * (w.feed u).ν - 1| ≤ d.p.V ^ (-0.001 : ℝ) := by
  simp [feed, err_real, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 2 (d.p.pos 250000).ne')]
  exact (w.input hu).ζ

lemma seed_real_band (hu : |u| ≤ 1) :
    Band true d.L univ (high k) (fun _ => (w.s.pt u).m) d.p.crude :=
  Band.still (w.weight.clip w.ok) (w.input hu).m_per (w.input hu).m_bound

lemma seed_band (hz : ‖z‖ ≤ 1) :
    Band true d.L univ (high k) (fun _ => (w.feed z).seed) (d.p.tierBudget 260200) :=
  ((w.seed_real_band (by norm_num)).tint (w.seed_real_band (by norm_num)) hz
    (by pay [])).weaken (by payfund [])

lemma ext_draft (hu : |u| ≤ 1) :
    Draft d d.plan.I (high k) (w.ext u) (d.p.tierBudget 170200) :=
  have r := w.input hu
  have times : ∀ t ∈ d.plan.I, t ≤ d.f := fun _ ht => ht.2
  ((Draft.data w.ok w.weight (by tierfee) times r.w_reg r.w_div
    (fun _ ht => r.w_jet _ ht _)).add
    (Draft.data w.ok w.weight (by tierfee) times r.e_reg r.e_div r.e_jet)).weaken (by payfund [])

lemma draft (hz : ‖z‖ ≤ 1) : Draft d d.plan.I (high k) (w.fog z) (d.p.tierBudget 170300) :=
  ((w.ext_draft (by norm_num)).tint (w.ext_draft (by norm_num)) hz
    (by pay [])).weaken (by payfund [])

lemma good (hz : ‖z‖ ≤ 1) {n} (hl : 6 ≤ n) (hn : n + 1 ≤ high k) :
    (w.feed z).Good d.p n release (d.p.tierBudget 260200) := by
  have hs : Icc start release ⊆ d.plan.I := Icc_subset_Icc_right w.ok.rf
  obtain ⟨air, dv⟩ := ((w.draft hz).mono hs).wind (by payfund []) w.weight isCompact_Icc
  exact ⟨before, hl, w.wet hz, (w.seed_band hz).down _ hn, air.trim (by payfund []), dv⟩

lemma overlay : Bleaching.overlay d (w.feed z).q = w.fog z :=
  funext fun _ => add_sub_cancel_left _ _

lemma mantle (hz : ‖z‖ ≤ 1) {I} (hs : I ⊆ Icc start release) :
    Mantle d I (Bleaching.overlay d (w.feed z).q) := by
  rw [overlay]
  have h := (w.draft hz).mono (hs.trans (Icc_subset_Icc_right w.ok.rf))
  refine ⟨h.reg.of_le (by tierfee), fun t ht =>
    (((h.jet t ht).order (by tierfee)).sup_le univ_nonempty).trans ?_⟩
  rw [fee_cold ((hs ht).2.trans w.ok.rg)]
  payfund []

lemma shine (hu : |u| ≤ 1) {I} (hs : I ⊆ Icc start release) :
    Shine d I (Bleaching.overlay d (w.feed u).q) := by
  rw [overlay, fog_real]
  have hj : I ⊆ d.plan.I := hs.trans (Icc_subset_Icc_right w.ok.rf)
  have h := w.input hu
  refine ⟨_, (h.w_reg.mono hj).of_le (by tierfee), fun t ht => ⟨fun n =>
    (h.w_jet t (hj ht) n).weaken ?_, ?_⟩⟩
  · rw [fee_cold ((hs ht).2.trans w.ok.rg)]
    payfund []
  · rw [ext, Pi.add_apply, add_sub_cancel_left]
    refine (h.e_local t (hj ht)).weaken ?_
    rw [frost, d.p.bond_eq, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]
    payfund []

end Tour
end Entry

/-!
## Two cutoffs

At the spectator separation, cut according to its emitter mask.
At the pilot separation, a ball cutoff in physical space.
-/

section
open Metric
open scoped Topology

/-- Range of the spectator winding throughout. -/
abbrev Winds (d : Rigging) (s : ℝ) : Prop := 1 ≤ d.W s ∧ d.W s ≤ d.p.geo * d.p.Rt₀

lemma winds {d : Rigging} (hd : d.OK) {s : ℝ} (hs : s ≤ d.f) : Winds d s := by
  refine ⟨?_, (hd.timing.cap_storage s).trans hd.timing.tune_storage.1⟩
  rcases le_total start s with h | h
  · exact hd.chartSpec.clock.one s ⟨h, hs⟩
  · rw [hd.timing.storage s (h.trans before)]
    exact hd.chartSpec.clock.one release ⟨before, hd.rf⟩

namespace Flap

variable {d : Rigging}

def ballCut (p : TierBudgets) :=
  cutBall p.pilot (p.tierBudget 31500) (2 * p.tierBudget 31500)

/-- Pilot separation cutoff. -/
def orb (d : Rigging) := periodize d.L (ballCut d.p)

/-- A second cutoff of the spectator fire mask at start, for assigning
impulse to the spectator passenger near the hottest labels. -/
def iris (d : Rigging) :=
  fun x => Real.smoothTransition (1000 * d.sfire start x - 995)

private lemma lo (p : TierBudgets) : p.tierBudget 31500 < 2 * p.tierBudget 31500 := by pay []

private lemma ball_support (p : TierBudgets) :
    Function.support (ballCut p) ⊆ closedBall 0 (p.tierBudget 36000) := by
  intro x hx
  have hx' : dist x p.pilot < 2 * p.tierBudget 31500 :=
    lt_of_not_ge fun h => hx (cutBall_zero (p.pos _).le (lo p) h)
  exact (dist_triangle x p.pilot 0).trans
    (by rw [dist_zero_right, TierBudgets.norm_pilot]; payfund [hx'])

variable {x : R3}

lemma orb_exact (hd : d.OK) (hx : x ∈ perBox d.L) :
    (x ∈ closedBall d.p.pilot (d.p.tierBudget 31400) → orb d =ᶠ[𝓝 x] 1) ∧
    (x ∉ closedBall d.p.pilot (d.p.tierBudget 31600) → orb d =ᶠ[𝓝 x] 0) := by
  have he : orb d =ᶠ[𝓝 x] ballCut d.p :=
    periodize_eventuallyEq hd.length_pos (by payfund [hd.length_lower]) (ball_support d.p) hx
  constructor
  · intro hy
    apply he.trans
    have h : x ∈ ball d.p.pilot (d.p.tierBudget 31500) :=
      mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (by payfund []))
    filter_upwards [closedBall_mem_nhds_of_mem h] with y hy'
    exact cutBall_one (lo d.p) hy'
  · intro hy
    apply he.trans
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with y hy'
    exact cutBall_zero (d.p.pos _).le (lo d.p) (le_trans (by payfund []) (le_of_not_ge hy'))

private lemma first (hd : d.OK) : start ∈ Icc start d.f := ⟨le_rfl, before.trans hd.rf⟩

lemma iris_exact (hd : d.OK) :
    (d.sfire start x ≤ 0.99 → iris d =ᶠ[𝓝 x] 0) ∧
    (0.9999 ≤ d.sfire start x → iris d =ᶠ[𝓝 x] 1) := by
  constructor
  · intro h
    exact hd.chartSpec.fire_cut_zero (first hd)
      (show 1000 * d.sfire start x < 995 by linarith only [h])
  · intro h
    exact hd.chartSpec.fire_cut_one (first hd)
      (show 995 + 1 < 1000 * d.sfire start x by linarith only [h])

variable {n : ℕ}

lemma orb_band (hd : d.OK) (w : Weight d.p n) :
    Band true d.L univ n (fun _ => orb d) (d.p.tierBudget 255000) := by
  refine Band.still (w.clip hd) (isPer_periodize _ _) ?_
  have j : JetBoundOn n 2 1 (orb d) univ 36 :=
    JetBoundOn.periodize hd.length_pos (by payfund [hd.length_lower]) (ball_support d.p)
      (fun _ _ => (jetAt_cutBall (d.p.pos _).le (lo d.p)).shrink (by
        rw [show 2 * d.p.tierBudget 31500 - d.p.tierBudget 31500 = d.p.tierBudget 31500 by ring]
        pay []))
  exact (w.unit j 1 3 (by pay []) (by norm_num)).weaken (by payfund [])

lemma iris_band (hd : d.OK) (w : Weight d.p n) :
    Band true d.L univ n (fun _ => iris d) (d.p.tierBudget 255000) := by
  have j := hd.chartSpec.fire_cut_jet (first hd) n (v := 1000) (u := 995) (by pay []) (by pay [])
  rw [hd.spec_base, show d.spec.R start = d.W start from rfl] at j
  have b := winds hd (first hd).2
  refine Band.still (w.clip hd)
    ((hd.chartSpec.fire_per (first hd)).comp (fun v => Real.smoothTransition (1000 * v - 995)))
    ((w.unit j 251000 252000 (by payfund [b]) (by payfund [b])).weaken (by payfund []))

end Flap

/-! ## At a split -/

variable {K : Type} [RCLike K] {d : Rigging} {L A B : ℝ}

lemma Band.diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} {n} (h : Band true L univ n (fun _ => f) A) (hn : 1 ≤ n := by tierfee) :
    Differentiable ℝ f :=
  ((h.down 1 hn).slice (mem_univ 0)).smooth.differentiable (by simp)

/-- A price on impulse and curl. -/
def Price (f : R3 → V 3 K) (x : R3) (A B : ℝ) : Prop :=
  ‖f x‖ ≤ A ∧ ‖curl f x‖ ≤ B

variable {f g : R3 → V 3 K} {x : R3}

lemma Price.relax (h : Price f x A B) {a b} (ha : A ≤ a) (hb : B ≤ b) : Price f x a b :=
  ⟨h.1.trans ha, h.2.trans hb⟩

lemma Price.congr (h : Price f x A B) (e : g =ᶠ[𝓝 x] f) : Price g x A B := by
  rw [Price, e.eq_of_nhds, curl_op.congr e]; exact h

lemma Price.zero : Price (0 : R3 → V 3 K) x 0 0 := by rw [Price, curl_op.zero]; simp

lemma Price.tint {f g : R3 → R3} {z : K} (hz : ‖z‖ ≤ 1) (hf : Price f x A B) (hg : Price g x A B)
    (h : Differentiable ℝ f) (h' : Differentiable ℝ g) :
    Price (tint z f g) x (3 * A) (3 * B) := by
  rw [Price, curl_tint z h h']
  exact ⟨blend_norm hz hf.1 hg.1, blend_norm hz hf.2 hg.2⟩

lemma Band.price {n C} (h : Band true L univ n (fun _ => f) C) (hn : 1 ≤ n)
    (hp : ∀ x ∈ perBox L, Price f x A B) (x) : Price f x A B := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox h.pos x
  rw [Price, ← (h.slice (mem_univ 0)).per.perShift x k,
    ← ((h.curl hn).slice (mem_univ 0)).per.perShift x k]
  exact hp _ hk

/-- At a split. `new` passenger takes the cutoff, `main` gets the rest. -/
structure Fork (K : Type) where
  f : R3 → V 3 K
  χ : R3 → ℝ

namespace Fork

variable (s : Fork K)

def new (x : R3) := s.χ x • s.f x
def main := s.f - s.new

lemma cut (h : s.χ =ᶠ[𝓝 x] 1) : s.new =ᶠ[𝓝 x] s.f ∧ s.main =ᶠ[𝓝 x] 0 := by
  refine ⟨?_, ?_⟩ <;> filter_upwards [h] with y hy <;> simp [main, new, hy]

lemma keep (h : s.χ =ᶠ[𝓝 x] 0) : s.new =ᶠ[𝓝 x] 0 ∧ s.main =ᶠ[𝓝 x] s.f := by
  refine ⟨?_, ?_⟩ <;> filter_upwards [h] with y hy <;> simp [main, new, hy]

structure Good (d : Rigging) (n : ℕ) (A : ℝ) : Prop where
  order : 1 ≤ n
  f : Band true d.L univ n (fun _ => s.f) A
  χ : Band true d.L univ n (fun _ => s.χ) (d.p.tierBudget 255000)

namespace Good

variable {n : ℕ} {s} (h : s.Good d n A)
include h

lemma new : Band true d.L univ n (fun _ => s.new) (d.p.tierBudget 255000 * A) :=
  (h.χ.smul h.f).down n

lemma main : Band true d.L univ n (fun _ => s.main) (A + d.p.tierBudget 255000 * A) :=
  (h.f.sub h.new).down n

lemma curls : curl s.main = curl s.f - curl s.new :=
  funext fun x => curl_op.sub (h.f.diff h.order x) (h.new.diff h.order x)

lemma formula (x : R3) :
    curl s.new x = cross (ofRealVec K (grad s.χ x)) (s.f x) + s.χ x • curl s.f x := by
  have hc := h.χ.diff h.order
  have hg : Differentiable ℝ (fun x => (s.χ x : K)) := RCLike.ofRealCLM.differentiable.comp hc
  have hf := h.f.diff h.order
  have e : s.new = fun y => (s.χ y : K) • s.f y :=
    funext fun y => (IsScalarTower.algebraMap_smul K (s.χ y) (s.f y)).symm
  rw [e, curl_smul (hg x) (hf x), grad_ofReal]
  exact congrArg (_ + ·) (IsScalarTower.algebraMap_smul K _ _)

/-- Negligible price remains negligible, even in the cutoff transition.
Essentially pointwise (we also use a global jet bound on the cutoff). -/
lemma small (hf : Price s.f x B B) :
    Price s.new x (d.p.tierBudget 256000 * B) (d.p.tierBudget 256000 * B) ∧
    Price s.main x (d.p.tierBudget 256000 * B) (d.p.tierBudget 256000 * B) := by
  have j := (h.χ.down 1 h.order).atX (mem_univ 0) x
  have gj := (j.grad zero_lt_one).norm_le
  simp only [pdCost_unit] at gj
  have hm : ‖s.new x‖ ≤ d.p.tierBudget 255100 * B := by
    change ‖s.χ x • s.f x‖ ≤ _
    rw [norm_smul]
    payfund [j.norm_le, hf.1]
  have hw : ‖curl s.new x‖ ≤ d.p.tierBudget 255100 * B := by
    rw [h.formula]
    apply ((norm_add_le ..).trans (add_le_add (norm_cross_le ..) le_rfl)).trans
    rw [norm_ofRealVec, norm_smul]
    payfund [j.norm_le, hf.1, hf.2, gj]
  rw [Price, Price, h.curls, Fork.main, Pi.sub_apply, Pi.sub_apply]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> payfund [hm, hw, hf.1, hf.2]

end Good
end Fork

lemma Fork.trace {f : Fork ℝ} {g : Fork ℂ} (hc : g.χ = f.χ) (h : g.f = Chamber.complexify f.f) :
    g.new = Chamber.complexify f.new ∧ g.main = Chamber.complexify f.main := by
  constructor <;> funext <;> simp [new, main, h, hc, Chamber.complexify]

lemma Fork.holo {s : ℂ → Fork ℂ} {D χ} (hc : ∀ z, (s z).χ = χ)
    (h : HP D (fun z => (s z).f)) :
    HP D (fun z => (s z).new) ∧ HP D (fun z => (s z).main) := by
  have hn : HP D (fun z => (s z).new) := by
    intro x
    simp only [new, hc]
    exact (h x).const_smul (χ x)
  exact ⟨hn, fun x => (h x).sub (hn x)⟩

end

/-!
## The two stages

One chamber, re-partitioned just once.
-/

open Purify.Executive

variable {p : TierBudgets} {K : Type} [RCLike K] {m n : ℕ}

lemma Oven.down (h : Oven p K n) (le : m ≤ n) : Oven p K m :=
  fun _ hlo hhi => h _ hlo (hhi.trans le)

namespace Tour

variable {d : Rigging} {k : ℕ} (w : Tour d k) {z : K}

/-- Spectator split at start. -/
def root (z : K) : Fork K := ⟨(w.feed z).seed, Flap.iris d⟩

/-- Old partition: spectator on, pilot zero. -/
def pre (z : K) : Gale K d.L start start :=
  ⟨w.feed z, (w.root z).new, 0, (w.root z).main⟩

/-- Pilot split from the old active impulse at separation time. -/
def fork (z : K) : Fork K := ⟨(w.pre z).A.m (split d.p), Flap.orb d⟩

/-- New partition (used with pilot and active impulses only from separation time). -/
def post (z : K) : Gale K d.L start (split d.p) :=
  ⟨w.feed z, (w.root z).new, (w.fork z).new, (w.fork z).main⟩

abbrev Ready (z : K) (b) := (w.pre z).Sharp d.p (tier k 290) 260400 b

abbrev Clear (z : K) := (w.post z).Sharp d.p (tier k 280) 260500 release

lemma root_good (hz : ‖z‖ ≤ 1) : (w.root z).Good d (high k) (d.p.tierBudget 260200) :=
  ⟨by tierfee, w.seed_band hz, Flap.iris_band w.ok w.weight⟩

lemma pre_anchor (hz : ‖z‖ ≤ 1) :
    (w.pre z).A.w start = curl (w.root z).main := by
  change (w.feed z).w start - (w.pre z).S.w start - (w.pre z).P.w start = _
  rw [Feed.init, Gale.wS, Gale.wP, (w.root_good hz).curls]
  rw [show (w.pre z).pilot = 0 from rfl, curl_op.zero, sub_zero]
  rfl

lemma pre_good [Stock d.p k K] (hz : ‖z‖ ≤ 1) :
    (w.pre z).Good d.p (tier k 290) 260400 release :=
  have h := w.root_good hz
  have n : tier k 290 ≤ high k := by tierfee
  { toFeed := w.good hz (by tierfee) (by tierfee)
    cut := ⟨le_rfl, before⟩
    spec := h.new.trim (by payfund []) n
    pilot := (Band.zero (h.f.clip.down n)).weaken (by pay [])
    act := h.main.trim (by payfund []) n
    anchor := w.pre_anchor hz
    index := by decide
    cost := w.ok.lengthShort.trans (by payfund [])
    oven := Stock.oven.down n }

lemma pre_trace (u : ℝ) (b) : (w.pre u).Match (w.pre (u : ℂ)) b :=
  have h := w.match_feed u b
  have hc := Fork.trace (f := w.root u) (g := w.root (u : ℂ)) rfl h.seed
  ⟨h, hc.1, funext fun _ => (map_zero _).symm, hc.2⟩

lemma pre_holo (D b) : Gale.Holo w.pre D b :=
  have h := w.holo_feed D b
  have hc := Fork.holo (s := w.root) (fun _ => rfl) h.seed
  ⟨h, hc.1, fun _ => differentiableOn_const _, hc.2⟩

variable {w} [KernelTheory] [Chamber.ViscousTheory]

lemma fork_good (h : w.Ready z (split d.p)) :
    (w.fork z).Good d (tier k 280) (d.p.tierBudget 260450) :=
  ⟨by tierfee, (h.ma.freeze ⟨h.le, le_rfl⟩).trim (by payfund []),
    Flap.orb_band w.ok (w.weight.down _)⟩

lemma post_anchor (h : w.Ready z (split d.p)) :
    (w.post z).A.w (split d.p) = curl (w.fork z).main := by
  let t := split d.p
  have ht : t ∈ Icc start (split d.p) := ⟨h.le, le_rfl⟩
  have eq : curl (w.fork z).f = (w.pre z).A.w t := h.actEq.1.curl_eq t ht
  rw [(fork_good h).curls, eq]
  change (w.feed z).w t - (w.pre z).S.w t - (w.post z).P.w (split d.p) =
    (w.feed z).w t - (w.pre z).S.w t - (w.pre z).P.w t - _
  rw [(h.pilotZero rfl ht).2, sub_zero, Gale.wP]; rfl

lemma post_good (hz : ‖z‖ ≤ 1) (ht : split d.p ≤ release)
    (h : w.Ready z (split d.p)) :
    (w.post z).Good d.p (tier k 280) 260500 release :=
  have j := fork_good h
  { toFeed := w.good hz (by tierfee) (by tierfee)
    cut := ⟨h.le, ht⟩
    spec := h.spec.trim (by payfund [])
    pilot := j.new.weaken (by payfund [])
    act := j.main.weaken (by payfund [])
    anchor := post_anchor h
    index := by decide
    cost := h.cost
    oven := h.oven.down (by tierfee) }

omit [KernelTheory] [Chamber.ViscousTheory] in
lemma post_prior (h : w.Ready z (split d.p)) (t) (ht : t ∈ Ico start (split d.p)) :
    (w.post z).Low t :=
  have l := h.low _ (Ico_subset_Icc_self ht)
  ⟨l.w, l.spec, fun ha => (ht.2.not_ge ha).elim⟩

variable [Chamber.HolTheory]

lemma post_trace {u : ℝ} (h : w.Ready u (split d.p)) :
    (w.post u).Match (w.post (u : ℂ)) release :=
  have m := (w.pre_trace u _).eq h.toOpen
  have hc := Fork.trace (f := w.fork u) (g := w.fork (u : ℂ)) rfl
    (m.1.m _ ⟨h.le, le_rfl⟩)
  have t := w.pre_trace u release
  ⟨t.toMatch, t.spec, hc.1, hc.2⟩

lemma post_holo {i}
    (h : ∀ z ∈ Taper.disk i, w.Ready z (split d.p)) :
    Gale.Holo w.post (Taper.disk i) release := by
  have m := (w.pre_holo _ _).out Taper.isOpen_disk Taper.nonempty h
  obtain ⟨z, hz⟩ := Taper.nonempty (i := i)
  have hc := Fork.holo (s := w.fork) (fun _ => rfl)
    (m.1.m _ ⟨(h z hz).le, le_rfl⟩)
  have t := w.pre_holo (Taper.disk i) release
  exact ⟨t.toHolo, t.spec, hc.1, hc.2⟩

end Tour
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
