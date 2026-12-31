module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker.Screen
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSteps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Ledger
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Echo profiles in comoving coordinates

Runs `Marker.Screen` on the leading profile. We don't need any PDE here.

In `Stamped`, a patch U has sampled echoes as the relative times
τ go to −∞. We assume the aligned metric and its variation present
there as the first jet of a family: joint regular remainder with
bounded derivatives through k+1, plus the exact aligned single-message
singular term `Encoder.echo` (including both metric extraction and
Jacobian). Joint smoothness at samples. Also assume axis
smoothness and compatibility (`Encoder.Encodes`).

`Stamped.signature` gives the pattern required by the obstruction
test. The proof:
* In zoom variables we have smooth dependence up to zero dilation,
  in finitely many parameters (`Spool`, `loom`). CvJet gives `Record`.
* Thus the required high derivative stamps are readable. To identify
  them, take all-fast spatial derivatives of the limiting expression
  (`film_cut`). The result, also with comoving time shift and variation,
  is just `Encoder.emit` with rotated and amplified pulse.
* `Marked` then ensures the samples needed for `Pattern`.

Finally we show how to plant such a `Patch` in a periodic message,
separated from other profiles, with U in any given neighborhood of
the negative vertical test point (`island`, `plant`, `Island.patch`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker

open scoped Accelerate

noncomputable section
open scoped Est

set_option autoImplicit false

section
open scoped PD

open Set Filter Topology Cyl

variable {c : Source.Config}

open Source ER
@[expose] public section

/-- Local vertical derivative of the profile, of order k plus the moment count. -/
def paint (c : Config) (v : Rates) (φ : Profile) : Profile :=
  pds (List.replicate (order v) 0) (data c φ 0)

/-- Geometric pattern at the derivative used to observe the
leading signal. Independent of phase θ. -/
structure Marked (c : Config) (v : Rates) (φ : Profile) (U : Set (X 3)) : Prop where
  valid : Valid φ
  dim (i : J) : Determines (depth c)
    {x ∈ U | paint c v φ x = 0 ∧ pd i (paint c v φ) x ≠ 0 ∧
      ∀ j : J, j ≠ i → pd j (paint c v φ) x = 0}
  bright : ∃ x ∈ U, paint c v φ x ≠ 0

/-- The metric-frame encoding along the ray, with a variation parameter. -/
structure Encoder (c : Config) where
  g : ℝ × ℝ → Ten ℝ
  s : ℝ × ℝ → Slots c
  j : ℝ × Pt → Mat 4

namespace Encoder
variable (E : Encoder c)

def jac (a r : ℝ) := E.j (a, pole r)
def carrier (a r : ℝ) := axis (E.g (a, r)) (E.jac a r)
def emit (a r : ℝ) := signal (E.g (a, r)) (E.s (a, r)) (E.jac a r)

/-- Axis compatibility: `Reads` (so density law holds) on a neighborhood in
parameter-time; tracking only needed right at the sample time and parameter zero. -/
structure Encodes (G H : Tensor) (t : ℝ) : Prop where
  metric : CAt ⊤ E.g (0, t)
  slots : CAt ⊤ E.s (0, t)
  jac (y) : CAt ⊤ E.j (0, y)
  reads : ∀ᶠ q in 𝓝 (0, t), Reads (E.g q) (E.s q) (E.jac q.1 q.2)
  tracks : Tracks (E.g (0, t)) (E.s (0, t)) (E.jac 0 t)
  base (r) : E.carrier 0 r = G (pole r)
  delta : HasDerivAt (fun a => E.carrier a t) (H (pole t)) 0

/-- Aligned singular part for a single message index, on the region
where other messages vanish. Marker amplitude absorbed into φ. -/
def echo (v : Rates) (n t τ : ℝ) (φ : Profile) : Reel :=
  fun (a, y) => (1+a*n) • axis
    (shell (E.g (a, y 0)) (E.s (a, y 0)) v φ (τ+(y 0-t)) (X.tail y)) (E.j (a, y))

end Encoder

/-- Local input at one base time t; no station or period dependence. -/
structure Stamped (E : Encoder c) (v : Rates) (G H : Tensor)
    (n t : ℝ) (τ : ℋ ℝ) (φ : Profile) (U : Set (X 3)) (B : Reel) : Prop where
  good : Source.Good c v
  early : Follows τ atBot
  marked : Marked c v φ U
  encodes : E.Encodes G H t
  regG : CAt 1 G (pole t)
  regH : ContinuousAt H (pole t)
  det : (G (pole t)).det ≠ 0
  fit (x) : x ∈ U → Fit v G H t τ x B (E.echo v n t τ φ)

end

variable {E : Encoder c} {v : Rates} {G H : Tensor} {n t : ℝ}
  {τ : ℋ ℝ} {φ : Profile} {U : Set (X 3)} {B : Reel} {x : X 3}

def phase (v : Rates) (s : ℝ) :=
  toIcoMod (by positivity : 0 < 2 * Real.pi) 0 (2 * v.ω * s)

lemma phase_cv (v : Rates) (τ : ℋ ℝ) : ∃ θ, Cv (phase v τ) θ := by
  have h : 0 < 2 * Real.pi := by positivity
  obtain ⟨_, _, cv⟩ := exists_cv_mem isCompact_Icc
    (x := phase v τ) (.all (Ico_subset_Icc_self (toIcoMod_mem_Ico h 0 _)))
  exact ⟨_, cv⟩

lemma rot_phase (v : Rates) (τ r : ℝ) (p : X 2) :
    rot (phase v τ + 2 * v.ω * r) p = rot (2*v.ω*(τ+r)) p := by
  rw [phase, toIcoMod, zsmul_eq_mul, sub_add_eq_add_sub, ← mul_add]
  simp [rot, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

public lemma dil_zoom (h : Source.Good c v) (s : ℝ) (x : X 3) :
    Wedge.dil v (Real.exp (v.κ*s)) x = zoom v s * x := by
  ext i
  have w : v.κ * Wedge.wt v i = rate v i := by
    cases i using Fin.cases with
    | zero => simp [Wedge.wt, rate]
    | succ j => simpa [Wedge.wt, rate] using! (h.b_eq j).symm
  simp [Wedge.dil, zoom, ← Real.exp_mul, mul_right_comm v.κ s, w]

lemma word_reg (h : Valid φ) (w : Word) (x : X 3) : CAt ⊤ (w.profile c φ) x :=
  (w.profile_reg (F := fun _ : ℝ => φ) (p := 0)
    (((h.smooth x trivial).lower le_top).comp _ contDiffAt_id.snd)).comp
      x (contDiffAt_const.prodMk contDiffAt_id)

def gain (v : Rates) (τ : ℝ) (i : Node c) :=
  Real.exp ((v.κ * i.word.gain v)*τ)

lemma gain_cv (h : Source.Good c v) (hτ : Follows τ atBot) :
    Cv (gain (c := c) v τ) (Pi.single (root c) 1) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  by_cases e : i = root c
  · subst i
    have z : (root c).word.gain v = 0 := rfl
    simp [gain, z]
  rw [Pi.single_eq_of_ne e]
  exact dissipate hτ (mul_pos h.pos (by linarith [Node.gain_pos h e, c.α_pos]))

/-- Zoomed pulse without node gain prefactor. -/
def chip (v : Rates) (t : ℝ) (φ : Profile) (θ : ℝ) (r : Band) (i : Node c) :=
  let δ := r.2 0 + r.1.2 - t
  Real.exp (v.κ*(m v + i.word.gain v)*δ) • rot (θ+2*v.ω*δ)
    (i.word.profile c φ (zoom v (t - r.2 0) * X.tail r.2))

/-- Factor out the vanishing parameter. The pulse time includes the shift
`r.1.2` and the spacetime offset `r.2 0 - t`. -/
lemma chip_eq (h : Source.Good c v) (s : ℝ) (r : Band) (i : Node c) :
    gain v s i • chip v t φ (phase v s) r i =
      Real.exp (-(tone v*s)) •
        pulse c v φ i.word (s + ((advance v s r).2 0 - t)) (X.tail (advance v s r).2) := by
  simp only [chip, gain, rot_phase, pulse, evolve, advance, samplePoint, spot,
    X.cons_zero, X.tail_cons, add_sub_cancel_left]
  rw [← Real.exp_neg, ← mul_neg v.κ, dil_zoom h, ← mul_assoc (zoom v _), ← zoom_add]
  have z (a b : ℝ) : -(s+(a+b-t))+(s+b) = t-a := by ring
  rw [z, ← Real.exp_mul, smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add, tone]
  congr 2
  ring

/-- Regularize the zoom at d=0 by taking independent limits of spatial scale,
phase, and node gains. -/
abbrev Spool (c : Config) := X 3 × ℝ × (Node c → ℝ)

def site (r : Band) : ℝ × ℝ := (r.1.1, r.2 0 + r.1.2)
def edge (v : Rates) (d : X 3) (r : Band) : ℝ × Pt :=
  ((site r).1, spot (site r).2 (d * zoom v r.1.2) (X.tail r.2))

def loom (E : Encoder c) (v : Rates) (n t : ℝ) (φ : Profile)
    (z : Spool c) (r : Band) : Mat 4 :=
  (1+r.1.1*n) • axis
    (∑ i : Node c, ∑ j, ((z.2.2 i • chip v t φ z.2.1 r i) j) •
      column (E.g (site r)) (E.s (site r)) i j)
    (E.j (edge v z.1 r))

lemma scan_echo (h : Source.Good c v) (s : ℝ) (r : Band) :
    scan v s (E.echo v n t s φ) r =
      loom E v n t φ (zoom v s, phase v s, gain v s) r := by
  have edge_eq : edge v (zoom v s) r = advance v s r := by
    simp [advance, edge, site, samplePoint, zoom_add]
  have site_eq : site r = ((advance v s r).1, (advance v s r).2 0) := by
    simp [advance, site, samplePoint, spot]
  simp only [loom, edge_eq, site_eq, chip_eq h]
  simp only [scan, Encoder.echo, shell, singular,
    Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  rw [axis_smul, smul_comm]; rfl

def image (E : Encoder c) (v : Rates) (n t : ℝ) (φ : Profile)
    (θ : ℝ) (r : Band) : Mat 4 :=
  E.emit (site r).1 (site r).2 ((1+r.1.1*n) • chip v t φ θ r (root c))

/-- Limit leaves only the root. -/
lemma blank (θ : ℝ) :
    loom E v n t φ (0, θ, Pi.single (root c) 1) = image E v n t φ θ := by
  funext r
  have e : edge v 0 r = ((site r).1, pole (site r).2) := by simp [edge, spot, pole]
  simp only [loom, image, e, Encoder.emit]
  rw [Finset.sum_eq_single (root c), Pi.single_eq_same, one_smul, (signal_linear ..).map_smul]
  · rfl
  · intro i _ hi; simp [hi]
  · simp

section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {p : D}

@[local est] lemma reg_rot {a : D → ℝ} {f : D → X 2}
    (ha : CAt ⊤ a p) (hf : CAt ⊤ f p) : CAt ⊤ (fun x => rot (a x) (f x)) p := by
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i <;>
    simp only [Fin.mk_one, Fin.zero_eta, rot, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    change CAt ⊤ _ p <;> est

public lemma reg_axis {f : D → Ten ℝ} {j : D → Mat 4}
    (hf : CAt ⊤ f p) (hj : CAt ⊤ j p) : CAt ⊤ (fun x => axis (f x) (j x)) p :=
  (RootCalc.un hf).pull hj

@[local est] lemma reg_zoom (u : ℝ) : CAt ⊤ (zoom v) u := by unfold zoom; est

lemma reg_chip {r : D → Band} {θ : D → ℝ} (i : Node c)
    (hφ : Valid φ) (hr : CAt ⊤ r p) (hθ : CAt ⊤ θ p) :
    CAt ⊤ (fun x => chip v t φ (θ x) (r x) i) p := by
  dsimp only [chip]
  est
  exact word_reg hφ _ _

lemma reg_cols {a : D → ℝ × ℝ} (h : E.Encodes G H t) (ha : CAt ⊤ a p) (he : a p = (0, t)) :
    CAt ⊤ (fun x => column (E.g (a x)) (E.s (a x))) p := by
  have hr := h.reads.self_of_nhds
  have hl := CAt.thenPost (h.metric.prodMk h.slots) (smooth_column hr.temporal hr.valid)
  rw [← he] at hl
  exact ha.thenPost hl

end

attribute [local est] reg_axis reg_chip reg_zoom

lemma site_center : site (center t x) = (0, t) := by simp [site, center]

lemma loom_reg (h : E.Encodes G H t) (hφ : Valid φ) (z : Spool c) (r : Band)
    (hr : site r = (0, t)) :
    CAt ⊤ (Function.uncurry (loom E v n t φ)) (z, r) := by
  have hc : CAt ⊤ (fun q => column (E.g (site q.2)) (E.s (site q.2))) (z, r) :=
    reg_cols h (by unfold site; est) hr
  have hj : CAt ⊤ E.j (edge v z.1 r) := by
    rw [edge, hr]
    exact h.jac _
  have he : CAt ⊤ (fun q => E.j (edge v q.1.1 q.2)) (z, r) :=
    (show CAt ⊤ (fun q => edge v q.1.1 q.2) (z, r) by unfold edge site spot; est).thenPost hj
  unfold Function.uncurry loom
  est

lemma reg_echo (h : E.Encodes G H t) (hφ : Valid φ) (hv : Source.Good c v) (s : ℝ)
    (y : Pt) (hy : y 0 = t) :
    CAt ⊤ (E.echo v n t s φ) (0, y) := by
  subst t
  have hc : CAt ⊤ (fun q => column (E.g (q.1, q.2 0)) (E.s (q.1, q.2 0))) (0, y) :=
    reg_cols h (by est) rfl
  have hp (w : Word) : CAt ⊤
      (fun q => pulse c v φ w (s+(q.2 0-y 0)) (X.tail q.2)) ((0 : ℝ), y) :=
    pulse_reg (φ := fun _ => φ) hv.pos.ne' contDiffAt_const (by est) (by est)
      (((hφ.smooth _ trivial).lower le_top).comp _ contDiffAt_id.snd)
  change CAt ⊤ (fun q => (1+q.1*n) • axis (shell _ _ _ _ _ _) (E.j q)) _
  unfold shell singular
  have := h.jac y
  est

variable {θ : ℝ}
namespace Stamped
variable (p : Stamped E v G H n t τ φ U B)
include p

lemma records (hθ : Cv (phase v τ) θ) (hx : x ∈ U) :
    Record c v G H t τ x B (E.echo v n t τ φ) (image E v n t φ θ) := by
  refine ⟨p.fit _ hx, p.good, p.early, p.regG.continuousAt, p.det,
    .all (reg_echo p.encodes p.marked.valid p.good _ _ (by simp [samplePoint, spot])), ?_⟩
  let spool := fun s => ((zoom v s, phase v s, gain v s) : Spool c)
  let blankSpool := ((0, θ, Pi.single (root c) 1) : Spool c)
  have pump : Cv (spool τ) blankSpool :=
    (cv_zoom p.good p.early).prodMk_nhds (hθ.prodMk_nhds (gain_cv p.good p.early))
  rw [← blank]
  simp only [show ∀ s : ℝ, scan v s (E.echo v n t s φ) = loom E v n t φ (spool s)
    from fun _ => funext (scan_echo p.good _)]
  exact ((CvJet.const pump).prodMk (CvJet.id (cv_const (a := center t x)))).smooth
    (g₀ := Function.uncurry (loom E v n t φ))
    (loom_reg p.encodes p.marked.valid _ _ site_center)

end Stamped

lemma rot_linear (r : ℝ) : IsLinearMap ℝ (rot r) := by
  constructor
  · intro _ _; ext i; fin_cases i <;> simp [rot] <;> ring
  · intro _ _; ext i; fin_cases i <;> simp [rot] <;> ring

def hue (v : Rates) (n θ a b : ℝ) (p : X 2) :=
  ((1+a*n)*Real.exp (tone v * b)) • rot (θ+2*v.ω*b) p

/-- Linear map to the displayed color: applying the leading-pulse map to the
argument after rotation/amplification (`hue`). -/
def tint (E : Encoder c) (v : Rates) (n t θ a b : ℝ) : X 2 →L[ℝ] Mat 4 :=
  let A : X 2 →L[ℝ] X 2 := ((1+a*n)*Real.exp (tone v * b)) •
    (IsLinearMap.mk' _ (rot_linear (θ+2*v.ω*b))).toContinuousLinearMap
  let B : X 2 →L[ℝ] Mat 4 :=
    (IsLinearMap.mk' (E.emit a (t+b)) (signal_linear _ _ _)).toContinuousLinearMap
  B.comp A

def cut (a b t : ℝ) (x : X 3) : Band :=
  ((a, b), X.cons t x)

lemma image_cut (a b : ℝ) :
    image E v n t φ θ (cut a b t x) = tint E v n t θ a b (data c φ 0 x) := by
  change _ = E.emit a (t+b) (hue v n θ a b _)
  simp [cut, image, site, hue, chip, zoom_zero,
    show (root c).word.gain v = 0 from rfl, tone, smul_smul]
  rfl

lemma data_reg (h : Valid φ) : CAt ⊤ (data c φ 0) x :=
  word_reg h (root c).word x

public lemma paint_reg (h : Valid φ) (c : Config) (v : Rates) (x : X 3) :
    CAt ⊤ (paint c v φ) x :=
  (data_reg h).pds _ le_top

lemma cut_pds (f : Band → Mat 4) (a b t : ℝ) (w : List J)
    (hf : CAt w.length f (cut a b t x)) :
    pds w (f ∘ cut a b t) x =
      pds (w.map fun i => Sum.inr i.succ) f (cut a b t x) := by
  have d x i : pd i (cut a b t) x = (1 : ℝ) • StableAttractors.axis Band (.inr i.succ) := by
    unfold cut; pdiff
    simp [cons_zero_axis]
  simpa [Function.comp_def] using! pds_steps _ (fun _ => 1) (by intro; unfold cut; fun_prop) d w hf

lemma film_cut (hφ : Valid φ) {a b : ℝ}
    (hr : CAt (order v) (image E v n t φ θ) (cut a b t x)) :
    film v (image E v n t φ θ) (cut a b t x) =
      tint E v n t θ a b (paint c v φ x) := by
  have h := cut_pds (image E v n t φ θ) a b t (List.replicate (order v) 0) (x := x) (by simpa)
  simp only [Function.comp_def, image_cut, List.map_replicate] at h
  exact h.symm.trans (pds_clm _ _ ((data_reg hφ).lower le_top))

lemma sq_rot (r : ℝ) (p : X 2) : sq (rot r p) = sq p := by
  simp [sq, rot]
  linear_combination ((p 0)^2+(p 1)^2) * Real.sin_sq_add_cos_sq r

lemma rot_ne {p : X 2} (hp : p ≠ 0) (r : ℝ) : rot r p ≠ 0 := by
  intro e
  have h := sq_pos hp
  rw [← sq_rot r, e] at h
  simp [sq] at h

lemma sq_smul (a : ℝ) (p : X 2) : sq (a • p) = a^2 * sq p := by
  simp [sq]; ring

lemma tint_a (a : ℝ) (p : X 2) :
    tint E v n t θ a 0 p = E.emit a t ((1+a*n) • rot θ p) := by
  change E.emit _ _ (hue _ _ _ _ _ _) = _
  simp [hue]

namespace Stamped
open StableAttractors.Extensions
variable (p : Stamped E v G H n t τ φ U B)
include p

local notation "color" => tint E v n t θ
local notation "u" => paint c v φ

/-- Evaluate the sample certificate. The signatures are exactly the tint of
the painted pulse, together with its two kinds of infinitesimal changes:
via the encoder and message amplitude; via comoving time. -/
lemma shot (hθ : Cv (phase v τ) θ) (hx : x ∈ U) :
    ∃ N Q, Sample v G H t τ x (color 0 0 (u x)) N Q (fun j => color 0 0 (pd j u x)) ∧
      HasDerivAt (fun a => color a 0 (u x)) N 0 ∧
      HasDerivAt (fun b => color 0 b (u x)) Q 0 := by
  let M := film v (image E v n t φ θ)
  have r := p.records hθ hx
  have hr := (r.limit.reg.lower (l := order v) le_top).ev_nat
  have e : ∀ᶠ q : ℝ × ℝ × X 3 in 𝓝 (0, 0, x),
      color q.1 q.2.1 (u q.2.2) = M (cut q.1 q.2.1 t q.2.2) := by
    have k : CAt ⊤ (fun q => cut q.1 q.2.1 t q.2.2) (0, 0, x) := by unfold cut; est
    exact (k.continuousAt.eventually hr).mono fun _ h => (film_cut p.marked.valid h).symm
  have h : CAt ⊤ M (center t x) := r.limit.reg.pds _ le_top
  have slot j : color 0 0 (pd j u x) = pd (.inr j.succ) M (center t x) := by
    have d : (fun y => color 0 0 (u y)) =ᶠ[𝓝 x] M ∘ cut 0 0 t :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually e
    exact (pds_clm _ [j] ((paint_reg p.marked.valid _ _ _).lower le_top)).symm.trans
      ((pds_congr _ d).trans (cut_pds M 0 0 t [j] (h.lower le_top)))
  rw [e.self_of_nhds, funext slot]
  refine ⟨_, _, r.givesSample,
    (Record.deriv_ia (h.diff le_top)).congr_of_eventuallyEq ?_,
    (Record.deriv_ib (h.diff le_top)).congr_of_eventuallyEq ?_⟩
  · exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually e
  · exact (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually e

lemma dim (hθ : Cv (phase v τ) θ) (hx : x ∈ U) (i : J) (he : u x = 0) (hi : pd i u x ≠ 0)
    (hz : ∀ j, j ≠ i → pd j u x = 0) :
    ∃ P, Sample v G H t τ x 0 0 0 P ∧ block (P i) ≠ 0 ∧ ∀ j, j ≠ i → P j = 0 := by
  obtain ⟨_, _, h, a, b⟩ := p.shot hθ hx
  simp only [he, map_zero] at h a b
  rw [a.unique (hasDerivAt_const _ _), b.unique (hasDerivAt_const _ _)] at h
  refine ⟨_, h, ?_, fun j hj => by rw [hz j hj, map_zero]⟩
  simpa [tint_a] using! p.encodes.reads.self_of_nhds.signal_block (rot_ne hi θ)

lemma vary {q : X 2} (hb : q ≠ 0) {N : Mat 4}
    (h : HasDerivAt (fun a => E.emit a t ((1+a*n) • q)) N 0) :
    Balance (G (pole t)) (E.emit 0 t q) (H (pole t)) N n := by
  have r : ∀ᶠ a in 𝓝 0, Reads (E.g (a, t)) (E.s (a, t)) (E.jac a t) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually p.encodes.reads
  have hp : (1+0*n) • q ≠ 0 := by simpa using hb
  have d : HasDerivAt (fun a => sq ((1+a*n) • q))
      (2*n*sq ((1+0*n) • q)) 0 := by
    simp only [sq_smul]
    simpa using! ((((hasDerivAt_id' (0 : ℝ)).mul_const n).const_add 1).pow 2).mul_const (sq q)
  rw [← p.encodes.base]
  simpa using! balance (p := fun a => (1+a*n) • q) r hp p.encodes.delta h d

lemma slope : HasDerivAt (fun b => E.carrier 0 (t+b)) (pd 0 G (pole t)) 0 := by
  simp only [p.encodes.base]
  exact p.regG.diff1.along_path
    (by rw [← X.cons_one_zero]
        exact ((hasDerivAt_id' _).const_add _).xcons (hasDerivAt_const _ focus))
    (by rw [add_zero])

lemma flow {r : X 2} (hb : r ≠ 0) {Q : Mat 4}
    (h : HasDerivAt (fun b => color 0 b r) Q 0) :
    Balance (G (pole t)) (E.emit 0 t (rot θ r)) (pd 0 G (pole t)) Q (tone v) := by
  let q := fun b => hue v n θ 0 b r
  have shift : Tendsto (fun b => t+b) (𝓝 0) (𝓝 t) := by
    simpa using (tendsto_id (x := (𝓝 (0 : ℝ)))).const_add t
  have zero : q 0 = rot θ r := by simp [q, hue]
  have hr : ∀ᶠ b in 𝓝 0, Reads (E.g (0, t+b)) (E.s (0, t+b)) (E.jac 0 (t+b)) :=
    (tendsto_const_nhds.prodMk_nhds shift).eventually p.encodes.reads
  have d : HasDerivAt (fun b => sq (q b)) (2*tone v*sq (q 0)) 0 := by
    simp only [q, hue, sq_smul, sq_rot, zero_mul, add_zero, one_mul]
    simpa using! ((((hasDerivAt_id' (0 : ℝ)).const_mul (tone v)).exp.pow 2).mul_const (sq r))
  rw [← p.encodes.base]
  have hp : q 0 ≠ 0 := zero.symm ▸ rot_ne hb _
  simpa only [zero, add_zero] using! balance hr hp p.slope h d

end Stamped

/-- Recover the marker readout pattern, with a record of the variation
of the active leading signal (for angle recovery). -/
public theorem Stamped.signature (p : Stamped E v G H n t τ φ U B) :
    ∃ q : X 2, ∃ N Q, Pattern c v G H n t τ U (E.emit 0 t q) N Q ∧ q ≠ 0 ∧
      HasDerivAt (fun a => E.emit a t ((1+a*n) • q)) N 0 := by
  obtain ⟨θ, hθ⟩ := phase_cv v τ
  obtain ⟨x, hx, h⟩ := p.marked.bright
  obtain ⟨N, Q, s, a, b⟩ := p.shot hθ hx
  simp only [tint_a] at a
  have ne := rot_ne h θ
  refine ⟨_, N, Q, ?_, ne, a⟩
  exact {
    good := p.good
    early := p.early
    dim i := fun _ h e => p.marked.dim i _ h (by
      rintro y ⟨hy, hu, hi, hz⟩
      exact e y ⟨hy, p.dim hθ hy i hu hi hz⟩)
    bright := ⟨x, hx, _, by
      rw [tint_a, zero_mul, add_zero, one_smul] at s
      exact s⟩
    regG := p.regG
    regH := p.regH
    symmG := by rw [← p.encodes.base]; exact axis_symm _ _
    symmM := signal_symm _ _ _ _
    timeG i := by
      rw [← p.encodes.base]
      exact p.encodes.reads.self_of_nhds.axis_time p.encodes.tracks i
    timeM i := p.encodes.reads.self_of_nhds.signal_time p.encodes.tracks i _
    flow := p.flow h b
    vary := p.vary ne a }

end

open Source Filter Set Topology Cyl
/-! ## Planting the pattern -/

variable {c : Config} {v : Rates} {U : Set (X 3)}

/-- Disjoint determining sets in U for each direction, avoiding also a bright point. -/
lemma dots (k : ℕ) (ho : IsOpen U) {x : X 3} (hx : x ∈ U) (s : Finset J) :
    ∃ d : Set (X 3), d.Finite ∧ d ⊆ U ∧ x ∈ d ∧
      ∃ color : X 3 → Option J, color x = none ∧
        ∀ i ∈ s, Determines k {y ∈ d | color y = some i} := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨{x}, finite_singleton _, singleton_subset_iff.mpr hx, rfl, fun _ => none, rfl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨d, fd, hd, xd, L, Lx, hL⟩ := ih
    obtain ⟨y, hy⟩ := ((infinite_of_mem_nhds x (ho.mem_nhds hx)).sdiff fd).nonempty
    obtain ⟨e, fe, he, h⟩ := determining k ((ho.sdiff fd.isClosed).mem_nhds hy)
    refine ⟨d ∪ e, fd.union fe, union_subset hd (he.trans sdiff_subset), Or.inl xd,
      (fun z => if z ∈ d then L z else some i), by simp [xd, Lx], ?_⟩
    intro j hj _ ht van
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h _ ht fun z hz => van z ⟨Or.inr hz, ite_eq_right (he hz).2⟩
    · exact hL j hj _ ht fun z hz => van z ⟨Or.inl hz.1, (ite_eq_left hz.1).trans hz.2⟩

lemma interpolate {k : ℕ} {d : Set (X 3)} (fd : d.Finite) (ho : IsOpen U) (hd : d ⊆ U)
    (t : X 3 → Tape J (X 2) k) (ht : ∀ x, (t x).Symm) :
    ∃ φ : Profile, (∀ x, CAt ⊤ φ x) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      ∀ x ∈ d, tape k φ x = t x := by
  induction d, fd using Set.Finite.induction_on generalizing U with
  | empty => exact ⟨0, fun _ => contDiffAt_const, HasCompactSupport.zero, by simp, by simp⟩
  | @insert x d hx fd ih =>
    rw [insert_subset_iff] at hd
    obtain ⟨φ, reg, cφ, hφ, eφ⟩ := ih (ho.sdiff (isClosed_singleton (x := x))) (fun y hy =>
      ⟨hd.2 hy, fun e => hx ((mem_singleton_iff.mp e) ▸ hy)⟩)
    obtain ⟨r, hr, b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((ho.sdiff fd.isClosed).mem_nhds (show x ∈ _ from ⟨hd.1, hx⟩))
    let χ : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
    let f : Profile := (χ : X 3 → ℝ) • (t x).evalAt x
    have sup : tsupport f ⊆ U \ d :=
      (tsupport_smul_subset_left (χ : X 3 → ℝ) ((t x).evalAt x)).trans
        (χ.tsupport_eq.trans_subset b)
    refine ⟨φ+f, fun y => (reg y).add (χ.contDiff.contDiffAt.smul ((t x).cAt_evalAt x y)),
      cφ.add χ.hasCompactSupport.smul_right, ?_, ?_⟩
    · exact (tsupport_add φ f).trans (union_subset (hφ.trans sdiff_subset) (sup.trans sdiff_subset))
    · rintro y (rfl | hy)
      · have e0 : φ =ᶠ[𝓝 y] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (fun h => (hφ h).2 rfl)
        refine Eq.trans (tape_congr ?_) (Tape.tape_evalAt (ht y) y)
        filter_upwards [e0, χ.eventuallyEq_one] with z e g
        simp [e, g, f]
      · have e0 : f =ᶠ[𝓝 y] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (fun h => (sup h).2 hy)
        rw [← eφ y hy]
        exact tape_congr (e0.mono fun z e => by simp [e])

def holes (c : Config) (v : Rates) : List J :=
  List.replicate (order v) 0 ++ List.replicate c.moments 0

lemma paint_eq (φ : Profile) : paint c v φ = pds (holes c v) φ := by
  simp only [paint, data, holes, pds_append]; simp

/-- Paint by jet interpolation on those determining sets and bright point. -/
public theorem plant (c : Config) (v : Rates) (ho : IsOpen U) (h : U.Nonempty)
    (hu : ∀ x ∈ U, X.tail x ≠ 0) :
    ∃ φ, Marked c v φ U ∧ tsupport φ ⊆ U := by
  classical
  obtain ⟨x, hx⟩ := h
  obtain ⟨d, fd, hd, xd, color, cx, det⟩ := dots (depth c) ho hx Finset.univ
  let w := holes c v
  let key := fun y => (color y).toList ++ w
  let mark : X 3 → Tape J (X 2) (w.length+1) := fun y j =>
    if j.val.Perm (key y) then 1 else 0
  obtain ⟨φ, reg, kφ, sup, jets⟩ := interpolate fd ho hd mark (by
    intro y i j h
    simp [mark, show i.val.Perm (key y) ↔ j.val.Perm (key y) from ⟨h.symm.trans, h.trans⟩])
  have val (y) (hy : y ∈ d) : paint c v φ y = if w.Perm (key y) then 1 else 0 := by
    rw [paint_eq]
    exact congrFun (jets y hy) ⟨w, by simp⟩
  refine ⟨φ, ⟨⟨fun y _ => reg y, kφ, fun y h => hu y (sup h)⟩, ?_, ?_⟩, sup⟩
  · intro i _ ht e
    apply det i (Finset.mem_univ i) _ ht
    rintro y ⟨hy, hi⟩
    have g : key y = [i] ++ w := by simp [key, hi]
    have ne : ¬ w.Perm (key y) := by intro p; simpa [g] using p.length_eq
    have a (j) : pd j (paint c v φ) y = if j = i then 1 else 0 := by
      rw [paint_eq]
      have h : pds ([j]++w) φ y = if ([j]++w).Perm (key y) then 1 else 0 :=
        congrFun (jets y hy) ⟨_, by simp⟩
      simp only [g, List.perm_append_right_iff] at h
      simpa using! h
    exact e y ⟨hd hy, (val y hy).trans (ite_eq_right ne), by simp [a], fun j hj => by simp [a, hj]⟩
  · exact ⟨x, hx, by simp [val x xd, key, cx]⟩

public lemma Marked.smul {φ : Profile} (h : Marked c v φ U) {a : ℝ} (ha : a ≠ 0) :
    Marked c v (a • φ) U := by
  let L := a • ContinuousLinearMap.id ℝ (X 2)
  have e : paint c v (a • φ) = fun x => L (paint c v φ x) := by
    funext x
    rw [paint_eq, paint_eq]
    exact pds_clm L _ ((h.valid.smooth x trivial).lower le_top)
  have d i x : pd i (paint c v (a • φ)) x = L (pd i (paint c v φ) x) := by
    rw [e]
    exact pds_clm L [i] ((paint_reg h.valid _ _ x).lower le_top)
  refine ⟨h.valid.smul a, fun i _ ht van => h.dim i _ ht ?_, ?_⟩
  · rintro x ⟨hx, b, g, q⟩
    exact van x ⟨hx, by simp [e, b], by simpa [d, L, ha] using g, fun j hj => by simp [d, q j hj]⟩
  · simpa [e, L, ha] using h.bright

@[expose] public def south : X 3 := X.cons (-1) 0

/-- Geometry for planting. The dilation orbits through U avoid K (support
of the non-marker profile), and different echoes of U itself can't collide. -/
public structure Island (v : Rates) (L : ℝ) (K U : Set (X 3)) : Prop where
  isOpen : IsOpen U
  nonempty : U.Nonempty
  off : ∀ x ∈ U, X.tail x ≠ 0
  avoids (x) : x ∈ U → ∀ s : ℝ, zoom v s * x ∉ K
  unique (x) : x ∈ U → ∀ n : ℤ, zoom v (n*L) * x ∈ U → n = 0

variable {K : Set (X 3)} {L : ℝ}

/-- Any finite limit coming from dilating points tending south forces the fast
dilation factor itself to converge. Thus said limit has no transverse coordinate;
also, no return to south unless this factor converges to one. -/
lemma tangent {x : ℋ (X 3)} (hx : Cv x south) {s : ℋ ℝ} {y : X 3}
    (hy : Cv (zoom v s * x) y) :
    Cv (zoom v s 0) (-y 0) := by
  have z : south 0 = -1 := rfl
  have ne : south 0 ≠ 0 := by simp [z]
  have a := tendsto_pi_nhds.mp hx 0
  have b := (tendsto_pi_nhds.mp hy 0).div a ne
  rw [z, div_neg, div_one] at b
  have n : Ev (x 0 ≠ 0) := a.eventually_ne ne
  exact Cv.congr_ev b (n.mono fun h => mul_div_cancel_right₀ _ h)

lemma avoids (h : Source.Good c v) (hK : IsCompact K) (off : ∀ x ∈ K, X.tail x ≠ 0) :
    ∀ᶠ x in 𝓝 south, ∀ s, zoom v s * x ∉ K := by
  apply eventually_of_follows
  intro x hx
  apply Ev.forall_iff.mpr
  intro s
  apply Ev.not_iff.mpr
  intro bad
  obtain ⟨y, yK, hy⟩ := exists_cv_mem hK bad
  apply off y yK
  funext i
  change y i.succ = 0
  have c := (tangent hx hy).post
    (continuousAt_id.rpow_const (.inr (h.α_range i).1.le))
  have a := c.mul (tendsto_pi_nhds.mp hx i.succ)
  simp only [south, X.cons_succ, Pi.zero_apply, id, zoom, rate, X.cons_zero,
    ← Real.exp_mul, mul_right_comm v.κ _ (v.α i), ← h.b_eq, mul_zero] at a
  have f : Cv (Real.exp (v.b i*s) * x i.succ) (y i.succ) := by
    simpa [zoom, rate] using! tendsto_pi_nhds.mp hy i.succ
  exact tendsto_nhds_unique f a

lemma mono_echo (h : Source.Good c v) (hL : 0 < L) :
    ∀ᶠ p in 𝓝 (south, south), ∀ n : ℤ, zoom v (n*L) * p.1 = p.2 → n = 0 := by
  apply eventually_of_follows
  intro p hp
  apply Ev.forall_iff.mpr
  intro n
  apply Ev.imp_iff.mpr
  intro e
  rw [nhds_prod_eq] at hp
  have t := tangent hp.fst (Cv.congr_ev hp.snd (e.mono fun h => h.symm))
  simp only [zoom, rate, south, X.cons_zero, neg_neg] at t
  have l := t.log one_ne_zero
  simp only [Real.log_exp, Real.log_one] at l
  have c : Cv n 0 := by
    apply Int.isClosedEmbedding_coe_real.tendsto_nhds_iff.mpr
    simpa [Function.comp_def, h.pos.ne', hL.ne'] using ((l.div_const v.κ).div_const L)
  exact c.eventually (show ∀ᶠ k : ℤ in 𝓝 0, k = 0 by simp)

public theorem island (h : Source.Good c v) (hL : 0 < L) (hK : IsCompact K)
    (off : ∀ x ∈ K, X.tail x ≠ 0) {U : Set (X 3)} (hU : U ∈ 𝓝 south) :
    ∃ V ⊆ U, Island v L K V := by
  obtain ⟨B, hB, D, hD, he⟩ := mem_nhds_prod_iff.mp (mono_echo h hL)
  obtain ⟨s, hs, o, hx⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hU (avoids h hK off)) (inter_mem hB hD))
  have ct : Continuous fun x : X 3 => X.tail x := by fun_prop
  refine ⟨s ∩ {x | X.tail x ≠ 0}, fun x h => (hs h.1).1.1,
    o.inter (isOpen_ne_fun ct continuous_const), ?_, fun _ h => h.2,
    fun _ h => (hs h.1).1.2, fun x h n h' => he (show (x, _) ∈ _ from
      ⟨(hs h.1).2.1, (hs h'.1).2.2⟩) n rfl⟩
  have cw : Continuous (X.cons (-1) : X 2 → X 3) := by fun_prop
  have ev := (cw.continuousAt (x := 0)).tendsto.eventually (o.eventually_mem hx)
  obtain ⟨y, hy, ne⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
    self_mem_nhdsWithin).exists
  exact ⟨_, hy, by simpa using ne⟩

/-- Pattern accessible in a station. The station's periodic message
agrees with an individual marked pulse near the indicated samples. -/
public structure Patch (c : Config) (v : Rates) (L : ℝ)
    (ψ φ : Profile) (U : Set (X 3)) : Prop where
  marked : Marked c v φ U
  off : ∀ x ∈ U, X.tail x ≠ 0
  near (t : ℝ) (m : ℤ) (x) : x ∈ U →
    ∀ᶠ y in 𝓝 (samplePoint v t (t-m*L) x), ∀ w,
      message c v L (fun _ => ψ) w (y 0) (X.tail y) =
        pulse c v φ w (y 0 - m*L) (X.tail y)

lemma locate_zoom (h : Source.Good c v) (r : ℝ) (y : X 3) :
    locate v r y = zoom v (-r)*(y-focus) := by
  rw [locate, ← Real.exp_neg, ← mul_neg, dil_zoom h]

lemma location (h : Source.Good c v) (t : ℝ) (m : ℤ) {x : X 3} (hx : x ∈ U) (ho : IsOpen U) :
    ∀ᶠ y in 𝓝 (samplePoint v t (t-m*L) x), locate v (y 0-m*L) (X.tail y) ∈ U := by
  simp only [locate_zoom h]
  let y := samplePoint v t (t-m*L) x
  let f := fun z : Pt => zoom v (-(z 0-m*L)) * (X.tail z-focus)
  have k : CAt ⊤ f y := by unfold f zoom; est
  have e : f y = x := by simp [f, y, samplePoint, spot, ← mul_assoc, ← zoom_add, zoom_zero]
  exact k.continuousAt.eventually (ho.eventually_mem (e.symm ▸ hx))

/-- Assume the profile and marker agree off K. Around each sample all non-marker
echoes stay silent; of the marker echoes only one can contribute. -/
public theorem Island.patch (e : Island v L K U) (h : Source.Good c v)
    {φ ψ : Profile} (hφ : Marked c v φ U) (sup : tsupport φ ⊆ U)
    (hψ : Valid ψ) (hk : tsupport (ψ-φ) ⊆ K) :
    Patch c v L ψ φ U := by
  refine ⟨hφ, e.off, ?_⟩
  intro t m x hx
  filter_upwards [location (L := L) h t m hx e.isOpen] with y hy w
  let z := locate v (y 0-m*L) (X.tail y)
  have shift (n : ℤ) :
      locate v (y 0-n*L) (X.tail y) = zoom v ((↑(n-m) : ℝ)*L)*z := by
    rw [locate_zoom h]
    unfold z
    rw [locate_zoom h, ← mul_assoc, ← zoom_add, Int.cast_sub,
      show ((n : ℝ)-m)*L + -(y 0-m*L) = -(y 0-n*L) by ring]
  have eq (n : ℤ) : pulse c v ψ w (y 0-n*L) (X.tail y) =
      pulse c v φ w (y 0-n*L) (X.tail y) := by
    rw [← sub_add_cancel ψ φ, pulse_add
      (fun x h => ((hψ.sub hφ.valid).smooth x h).lower le_top)
      (fun x h => (hφ.valid.smooth x h).lower le_top),
      pulse_eq_zero (φ := ψ-φ), zero_add]
    rw [shift]
    exact fun h => e.avoids z hy _ (hk h)
  rw [message, tsum_eq_single m, eq]
  intro n hn
  rw [eq]
  apply pulse_eq_zero
  rw [shift]
  exact fun h => hn (sub_eq_zero.mp (e.unique z hy _ (sup h)))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker
