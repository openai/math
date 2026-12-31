module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Shelf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSafe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismVision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Fiber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardHouseTiny
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI

/-!
# Concluding WKB on the assembled field

Proof for `ShelfAPI`.

* `recall`, `drecall`: pointwise WKB deletion and its variation
  (`QForm.del_eval` and its derivative).
* `Item.nl`, `Service.lin`: remembering deleted terms and the angular
  shift, get both acceleration tests to high accuracy.
* `Item.last`: return to stress residual, so can apply closure.
* `Service.strip_err`: similarly in linear variation.
* `dealt`: this gives both types of response.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

section

open WJ EAlg Bank Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "Cd" => ContDiffAt ℝ ∞

/-- Fields for the WKB identity, in chamber coordinates; parameter
is already evaluated at the base point. -/
structure Flash where
  g : V 4 → Ten ℝ
  φ : V 4 → ℝ
  v : V 4 × ℝ → Ten ℝ
  P : Param

namespace Flash

def arg (f : Flash) (p : ℝ) (x : V 4) (θ : ℝ) : QForm.Args Param SymIx :=
  ((p, f.P, j2 f.g x), jCov f.φ x, jFast f.v (x, θ))

def slice (f : Flash) (x : V 4) (θ : ℝ) := f.v (x, θ)

def vv (f : Flash) (x : V 4) := deriv (deriv (f.slice x))

def ang (f : Flash) (K : ℝ) (x : V 4) := K * f.φ x

def u (f : Flash) (K : ℝ) (x : V 4) := f.g x + K⁻¹ • f.slice x (f.ang K x)

def du (f h : Flash) (K : ℝ) (x : V 4) :=
  h.g x + K⁻¹ • h.slice x (f.ang K x) + h.φ x • deriv (f.slice x) (f.ang K x)

structure Smooth (f : Flash) (x : V 4) : Prop where
  g : Cd f.g x
  φ : Cd f.φ x
  v (θ : ℝ) : Cd f.v (x, θ)

variable {f h : Flash} {x : V 4} {K : ℝ}

theorem twice (hf : f.Smooth x) (θ : ℝ) :
    dTheta (dTheta f.v) (x, θ) = f.vv x θ := by
  have e : deriv (f.slice x) = fun t => dTheta f.v (x, t) :=
    funext fun _ => (dTheta_slice ((hf.v _).differentiableAt (by simp))).deriv
  rw [vv, e]
  have d := cd_dTheta (m := ∞) (hf.v θ) (by simp)
  exact (dTheta_slice (d.differentiableAt (by simp))).deriv.symm

/-- Nonlinear recovery equation. -/
theorem recall (hf : f.Smooth x) (hk : K ≠ 0) :
    qform.Del (f.arg K⁻¹ x (f.ang K x)) =
      form.resid (f.P, j2 (f.u K) x) + (K * Eik (f.arg K⁻¹ x 0)) • f.vv x (f.ang K x) := by
  have wa : WJ.angle f.φ K⁻¹ = fun y => (y, f.ang K y) :=
    funext fun y => by rw [WJ.angle, inv_inv]; rfl
  have w : ContDiffAt ℝ 2 f.v (WJ.angle f.φ K⁻¹ x) := by
    rw [wa]; exact (hf.v _).of_le (by decide)
  have a := qform.del_eval 1 (inv_ne_zero hk) f.P
    (hf.g.of_le (by decide)) (hf.φ.of_le (by decide)) w
  rw [wa, inv_inv, twice hf] at a
  exact a

/-! ## Differentiating the identity -/

section

variable {E F X : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem jetLine {op : (X → E) → X → F} (hop : ReadsJet op)
    {z : X} {v w : X → E} (hv : Cd v z) (hw : Cd w z) (t : ℝ) :
    op (v + t • w) z = op v z + t • op w z := by
  have hk : Cd (t • w) z := hw.const_smul t
  rw [hop.add (hv.of_le (by decide)) (hk.of_le (by decide)), hop.smul (hw.of_le (by decide))]

theorem diagonal {a b : ℝ → E} {r : ℝ → ℝ} {θ d : ℝ}
    (ha : DifferentiableAt ℝ a θ) (hb : DifferentiableAt ℝ b θ) (hr : Varies r θ d) :
    Varies (fun t => a (r t) + t • b (r t)) (a θ) (b θ + d • deriv a θ) := by
  have ht : Varies (fun t => t) (0 : ℝ) 1 := ⟨rfl, hasDerivAt_id _⟩
  have := (hr.map' ha.hasDerivAt.hasFDerivAt).add (ht.smul (hr.map hb))
  rw [add_comm (b θ)]
  simpa only [zero_smul, add_zero, one_smul] using! this

theorem diagonal_map {a b : ℝ → E} {r : ℝ → ℝ} {θ d : ℝ} {g : E → F}
    (ha : DifferentiableAt ℝ a θ) (hb : DifferentiableAt ℝ b θ) (hr : Varies r θ d)
    (hg : DifferentiableAt ℝ g (a θ)) :
    Varies (fun t => g (a (r t) + t • b (r t))) (g (a θ))
      (fderiv ℝ g (a θ) (b θ) + d • deriv (g ∘ a) θ) := by
  apply ((diagonal ha hb hr).map hg).change_deriv
  rw [map_add, map_smul, (hg.hasFDerivAt.comp_hasDerivAt θ ha.hasDerivAt).deriv]

end

def step (f h : Flash) (t : ℝ) : Flash where
  g := f.g + t • h.g
  φ := f.φ + t • h.φ
  v := f.v + t • h.v
  P := f.P + t • h.P

theorem step_zero (f h : Flash) : f.step h 0 = f := by simp [step]

theorem smooth_step (hf : f.Smooth x) (hh : h.Smooth x) (t : ℝ) :
    (f.step h t).Smooth x :=
  ⟨hf.g.add (hh.g.const_smul t), hf.φ.add (hh.φ.const_smul t),
    fun _ => (hf.v _).add ((hh.v _).const_smul t)⟩

theorem vary_ang (f h : Flash) (K : ℝ) (x : V 4) :
    Varies (fun t => (f.step h t).ang K x) (f.ang K x) (K * h.φ x) :=
  (Varies.line (f.φ x) (h.φ x)).const_mul _

theorem arg_step (hf : f.Smooth x) (hh : h.Smooth x) (p t θ : ℝ) :
    (f.step h t).arg p x θ = f.arg p x θ + t • h.arg 0 x θ :=
  Prod.ext
    (Prod.ext (by simp [arg])
      (Prod.ext rfl (jetLine reads_j2 hf.g hh.g _)))
    (Prod.ext (jetLine reads_jCov hf.φ hh.φ _)
      (jetLine reads_jFast (hf.v _) (hh.v _) _))

theorem diff_arg (hf : f.Smooth x) (p θ : ℝ) :
    DifferentiableAt ℝ (f.arg p x) θ := by
  have cd : Cd (jFast f.v) (x, θ) :=
    reads_jFast.cd ((hf.v θ).of_le (by decide))
  have d := (cd.differentiableAt (by simp)).comp θ
    ((differentiableAt_const x).prodMk differentiableAt_id)
  exact (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk d)

theorem vv_arg (hf : f.Smooth x) (p : ℝ) :
    f.vv x = fun θ => (f.arg p x θ).2.2.2.2 :=
  funext fun _ => (twice hf _).symm

theorem diff_vv (hf : f.Smooth x) (θ : ℝ) :
    DifferentiableAt ℝ (f.vv x) θ := by
  rw [vv_arg hf 0]
  exact (diff_arg hf 0 θ).snd.snd.snd.snd

theorem vv_step (hf : f.Smooth x) (hh : h.Smooth x) (t θ : ℝ) :
    (f.step h t).vv x θ = f.vv x θ + t • h.vv x θ := by
  rw [vv_arg (smooth_step hf hh t) 0, vv_arg hf 0, vv_arg hh 0]
  beta_reduce
  rw [arg_step hf hh]
  rfl

theorem vary_u (hk : K ≠ 0)
    (hf : DifferentiableAt ℝ (f.slice x) (f.ang K x))
    (hh : DifferentiableAt ℝ (h.slice x) (f.ang K x)) :
    Varies (fun t => (f.step h t).u K x) (f.u K x) (f.du h K x) := by
  apply ((Varies.line (f.g x) (h.g x)).add
    ((diagonal hf hh (vary_ang f h K x)).const_smul K⁻¹)).change_deriv
  rw [smul_add, mul_smul, inv_smul_smul₀ hk, du, add_assoc]

theorem cd_step (hf : f.Smooth x) (hh : h.Smooth x) (K : ℝ) :
    Cd (fun z : ℝ × V 4 => (f.step h z.1).u K z.2) (0, x) := by
  have hx : Cd Prod.snd ((0 : ℝ), x) := contDiffAt_snd
  let a (z : ℝ × V 4) := (f.step h z.1).ang K z.2
  have ha : Cd a (0, x) :=
    contDiffAt_const.mul
      ((hf.φ.comp _ hx).add (contDiffAt_fst.smul (hh.φ.comp _ hx)))
  have hz := hx.prodMk ha
  exact ((hf.g.comp _ hx).add (contDiffAt_fst.smul (hh.g.comp _ hx))).add
    ((((hf.v _).comp (0, x) hz).add
      (contDiffAt_fst.smul ((hh.v _).comp (0, x) hz))).const_smul K⁻¹)

theorem vary_j2 (hf : f.Smooth x) (hh : h.Smooth x) (hk : K ≠ 0) :
    Varies (fun t => j2 ((f.step h t).u K) x) (j2 (f.u K) x) (j2 (f.du h K) x) := by
  refine ⟨by rw [step_zero], reads_j2.variation
    ((cd_step hf hh K).of_le (by decide)) ?_⟩
  have ha : ContinuousAt (f.ang K) x := continuousAt_const.mul hf.φ.continuousAt
  have d (g : Flash) (hg : g.Smooth x) :
      ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (g.slice y) (f.ang K y) := by
    filter_upwards [(continuousAt_id.prodMk_nhds ha).eventually
      (((hg.v _).of_le (m := 1) (by decide)).eventually (by decide))] with y hy
    exact (hy.differentiableAt (by decide)).comp (f.ang K y)
      ((differentiableAt_const y).prodMk differentiableAt_id)
  filter_upwards [d f hf, d h hh] with y h1 h2
  exact (vary_u hk h1 h2).deriv

/-- Linear recovery equation. On the left the derivative is taken at
fixed background angle in `dDel`; thus we must also differentiate in
the angle itself. -/
theorem drecall [Bank.API] (hf : f.Smooth x) (hh : h.Smooth x)
    (hk : K ≠ 0) (s : Sound f.P (f.g x)) (r : Sound f.P (f.u K x)) :
    let θ := f.ang K x
    let d := K * h.φ x
    let A := f.arg K⁻¹ x
    let H := h.arg 0 x
    qform.dDel (A θ) (H θ) + d • deriv (qform.Del ∘ A) θ =
      fderiv ℝ form.resid (f.P, j2 (f.u K) x) (h.P, j2 (f.du h K) x) +
      ((K * dEik (A 0) (H 0)) • f.vv x θ +
        (K * Eik (A 0)) • (h.vv x θ + d • deriv (f.vv x) θ)) := by
  intro θ d A H
  have cd : Cd qform.Del (A θ) :=
    qform.cd_Del _ _ _ _ s.smooth r.smooth
  have ca : Cd Eik (A 0) := Eik_cd s.smooth
  have cr : Cd form.resid (f.P, j2 (f.u K) x) :=
    (r.smooth.form _).resid

  have ang := vary_ang f h K x
  have left := diagonal_map (diff_arg hf K⁻¹ θ) (diff_arg hh 0 θ)
    ang (cd.differentiableAt (by simp))

  have eik := ((Varies.line (A 0) (H 0)).map (ca.differentiableAt (by simp))).const_mul K
  have fast := diagonal (diff_vv hf θ) (diff_vv hh θ) ang
  have res := ((Varies.line f.P h.P).prodMk (vary_j2 hf hh hk)).map
    (cr.differentiableAt (by simp))

  refine left.unique ((res.add (eik.smul fast)).congr (.of_forall fun t => ?_))
  have eqn := recall (smooth_step hf hh t) hk
  rw [arg_step hf hh, arg_step hf hh, vv_step hf hh] at eqn
  exact eqn.symm

end Flash

/-! ## Estimates at evaluation -/

open Ultra Stab.Laser Beacon

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : Budget} {p θ : Hy ℝ}

theorem slice_diff {f : Hy (ℝ → E)} (hf : SmoothJetAt q p f θ) :
    SmoothJetAt q p (deriv f) θ :=
  hf.fderiv.map (ContinuousLinearMap.apply ℝ E 1)

theorem slice_jet {f : Hy (V 4 × ℝ → E)} {y : Hy (V 4)}
    (hf : SmoothJetAt q p f (y, θ)) :
    SmoothJetAt q p (fun t => f (y, t)) θ := by
  have h : SmoothJetAt q 1 (fun t => -θ + t) θ :=
    JAt.comp_add_left (-θ) (JAt.id (by simp; ugrow []))
  refine JAt.comp_centered (f := fun t => (y, t)) hf ?_
  simp only [Prod.mk_sub_mk, sub_self]
  exact JAt.zero.prodMk (by simpa only [sub_eq_add_neg, add_comm] using h)

end

/-- Upgrade all-orders evaluation accuracy. -/
theorem every_order {s : Scale} {x : Hy ℝ}
    (h : ∀ n : ℕ, x ≲[s.sub] s.a ^ n) : x ≺[s.poly] 1 := by
  refine s.negl_iff.mpr fun n => ?_
  have hn : x ≲[s.sub] (s.K ^ n)⁻¹ * s.a := by
    have e : Ev (s.a ^ (4 * n + 1) = (s.K ^ n)⁻¹ * s.a) :=
      s.a_pow.mono fun h => by rw [pow_succ, pow_mul, h, inv_pow]
    ugrow [e, h (4 * n + 1)]
  have hp : Ev (0 < s.K ^ n) := s.K_pos.mono fun p => pow_pos p _
  have t : s.K ^ n * |x| ≺[s.sub] 1 := by ugrow [hn, hp, s.a_sub]
  exact t.strict.lt.mono fun h => lt_of_le_of_lt (le_abs_self _) h

namespace Flash

variable (s : Scale) (y : Hy (V 4)) (lit : Prop) (f : Hy Flash)

structure Ready : Prop where
  smooth : Ev (f.Smooth y)
  jet (θ : Hy ℝ) : SmoothJetAt s.poly 1 (f.slice y) θ
  dark : ¬ lit → Ev (f.slice y = 0)

/-- Nonlinear equations through all orders survive at evaluation. -/
structure Accurate : Prop extends Ready s y lit f where
  wave (θ : Hy ℝ) (n : ℕ) : SmoothJetAt s.sub (s.a ^ n) (qform.Del ∘ f.arg (s.a ^ 4) y) θ
  phase : lit → Eik (f.arg (s.a ^ 4) y 0) ≺[s.poly] 1

variable {s y lit f} {h : Hy Flash}

theorem Ready.vv (hf : Ready s y lit f) (θ : Hy ℝ) :
    SmoothJetAt s.poly 1 (f.vv y) θ :=
  slice_diff (slice_diff (hf.jet θ))

theorem Ready.off (hf : Ready s y lit f) (hu : ¬ lit) :
    Ev (f.vv y = 0) :=
  (hf.dark hu).mono fun h => by simp [Flash.vv, h]

theorem dark_term (hf : Ready s y lit f) {p : Hy ℝ}
    (hp : lit → p ≺[s.poly] 1) (θ : Hy ℝ) :
    ‖(s.K * p) • f.vv y θ‖ ≺[s.poly] 1 := by
  simp only [norm_smul, Real.norm_eq_abs]
  by_cases hl : lit
  · ugrow [s.K_poly, hp hl, (hf.vv θ).val]
  · have z : Ev (‖f.vv y θ‖ = 0) := (hf.off hl).mono fun h => by simp [h]
    ugrow [z]

/-- Accuracy of the evaluated chamber nonlinear residual. -/
theorem Accurate.small (hf : Accurate s y lit f) {j : Hy (Jet2 (Ten ℝ))}
    (he : Ev (j = j2 (f.u s.K) y)) :
    ‖form.resid (f.P, j)‖ ≺[s.poly] 1 := by
  let θ : Hy ℝ := f.ang s.K y
  let A : Hy (ℝ → QForm.Args Param SymIx) := f.arg (s.a ^ 4) y
  have w : ‖qform.Del (A θ)‖ ≺[s.poly] 1 := every_order fun n => (hf.wave θ n).val
  have p : ‖(s.K * Eik (A 0)) • f.vv y θ‖ ≺[s.poly] 1 := dark_term hf.toReady hf.phase _
  refine strict_congr (strict_sub w p) ?_
  filter_upwards [hf.smooth, he, s.K_pos, s.a_pow] with _ h e k a
  dsimp only [θ, A]
  rw [a, recall h k.ne', e, add_sub_cancel_right]

structure Linear (s : Scale) (y : Hy (V 4)) (lit : Prop) (f h : Hy Flash)
    (τ : Hy (Ten ℝ)) : Prop extends Ready s y lit h where
  speed : h.φ y ≲[s.poly] 1
  wave (θ : Hy ℝ) : ‖qform.dDel (f.arg (s.a ^ 4) y θ) (h.arg 0 y θ) - τ‖ ≺[s.poly] 1
  phase : lit → dEik (f.arg (s.a ^ 4) y 0) (h.arg 0 y 0) ≺[s.poly] 1

theorem Linear.small [Bank.API] (hf : Accurate s y lit f) {τ : Hy (Ten ℝ)}
    (hh : Linear s y lit f h τ) {j k : Hy (Jet2 (Ten ℝ))}
    (hs : Ev (Sound f.P (f.g y))) (hr : Ev (Sound f.P j.1.1))
    (he : Ev (j = j2 (f.u s.K) y))
    (he' : Ev (k = j2 (f.du h s.K) y)) :
    ‖fderiv ℝ form.resid (f.P, j) (h.P, k) - τ‖ ≺[s.poly] 1 := by
  let θ : Hy ℝ := f.ang s.K y
  have speed : s.K * h.φ y ≲[s.poly] 1 := by ugrow [s.K_poly, hh.speed]
  have w : ‖deriv (qform.Del ∘ f.arg (s.a ^ 4) y) θ‖ ≺[s.poly] 1 :=
    every_order fun n => (slice_diff (hf.wave θ n)).val
  have dd : ‖(s.K * Eik (f.arg (s.a ^ 4) y 0)) •
      (s.K * h.φ y) • deriv (f.vv y) θ‖ ≺[s.poly] 1 := by
    by_cases hl : lit
    · simp only [norm_smul, Real.norm_eq_abs]
      ugrow [speed, s.K_poly, hf.phase hl, (slice_diff (hf.vv θ)).val]
    · exact strict_zero ((hf.off hl).mono fun h => by simp [h])

  refine strict_congr (strict_sub
    (strict_add (hh.wave θ) (strict_smul speed w))
    (strict_add (dark_term hf.toReady hh.phase θ)
      (strict_add (dark_term hh.toReady hf.phase θ) dd))) ?_
  filter_upwards [hf.smooth, hh.smooth, hs, hr, he, he', s.K_pos, s.a_pow]
    with _ hu hv g r e e' k a
  rw [e] at r
  dsimp only [θ]
  rw [a, e, e', sub_add_eq_add_sub, drecall hu hv k.ne' g r, smul_add,
    sub_right_comm, add_sub_cancel_right]

end Flash

/-! ## Application to both jobs -/

open Cyl Optic

/-- In either job, the fields for the pointwise identity are the
corresponding film, with phase and parameter assembled separately
(background case includes raw carrier and mint). -/
def frame (b : Bool) (x : Film) (φ : V 4 → ℝ) (P : Param) : Flash where
  g := x.g ∘ putAt b
  φ := φ ∘ putAt b
  v z := x.v (putAt b z.1, z.2)
  P := P

def main (s : Site) (b : Bool) (y : V 4) (x : Film) : Flash :=
  frame b x (s.carrier + x.p) (s.mint.param b x.β (-x.j) y)

def variation (b : Bool) (y : V 4) (x : Film) : Flash :=
  frame b x x.p (dp b x.β (-x.j) y)

/-- An exterior point in the initial strip. -/
structure View (w : Theater) (b : Bool) (y : Hy (V 4)) : Prop where
  strip : Ev (strip w.site y)
  ext : Ev (putAt b y ∈ w.site.exterior)
  sight : Ev w.site.Sighted

variable {w : Theater} {b : Bool} {y : Hy (V 4)}

local notation "z" => putAt b y
local notation "lit" => Ev (z ∈ w.site.aperture)

namespace View

variable (hy : View w b y)
include hy

theorem rad14 : Ev (rad (sp y) ≤ 0.14) :=
  hy.strip.mono fun h => h.1.trans (by norm_num)

theorem field : Ev (y ∈ Way.field) :=
  hy.strip.mono fun h => lt_of_le_of_lt h.1 (by norm_num)

theorem exterior : Ev (y ∈ w.site.way.exterior b) := by
  filter_upwards [hy.ext, hy.field, hy.sight] with _ e a s
  exact (s.exterior_iff a).mp e

theorem j2_eq {f g : Hy Fabric} (he : Ev (Set.EqOn f g w.site.exterior)) :
    Ev (j2 (f ∘ putAt b) y = j2 (g ∘ putAt b) y) := by
  filter_upwards [hy.ext, he, hy.sight] with _ e h s
  have eg : f =ᶠ[𝓝 z] g := (s.open_exterior.eventually_mem e).mono h
  exact j2_congr (eg.comp_tendsto (contDiff_putAt b).continuous.continuousAt)

variable {r : Ask}

theorem dark {v : Hy (Duo (V 4 × ℝ → Ten ℝ))} (h : Roll w r v)
    (i : Bool) (hne : ¬ lit) :
    Ev (∀ θ, v i (z, θ) = 0) := by
  filter_upwards [hy.ext, hy.sight, h.lane 10 (by norm_num), ev_not.mpr hne]
    with _ e s l he
  have h0 := l _ e (fun hx => he (s.beam_aperture le_rfl hx))
  exact h0.self_of_nhds i

variable [SightAPI] [FieldAPI] {d : Hy Games.Gain}
variable (hp : Proper w r d)
include hp

theorem weight : w.site.weight r.z z ≲[w.scale.sub] 1 :=
  (hp.wind.weight_tile (c := b) hy.rad14 (hy.strip.mono fun h => h.2)).1

theorem ready {v : Hy (Duo Film)} {Γ : Hy (V 4 × ℝ → Ten ℝ)} (h : Level w r Γ v)
    (i : Bool) {φ : Hy (V 4 → ℝ)} (hc : Ev (Cd φ z)) (P : Hy Param) :
    Flash.Ready w.scale y lit (frame b (v i) φ P) where
  smooth := by
    filter_upwards [hy.ext, hc, h.g.sm, h.roll.sm] with _ e c g a
    have ne := putAt_ne b y
    have cd := contDiff_putAt b
    have chart : ContDiff ℝ ∞ (fun t : V 4 × ℝ => (putAt b t.1, t.2)) :=
      (cd.comp contDiff_fst).prodMk contDiff_snd
    refine ⟨(g _ e ne i).comp y cd.contDiffAt, c.comp y cd.contDiffAt, ?_⟩
    intro θ
    exact (a _ e ne i θ).comp (y, θ) (g := (v i).v)
      (f := fun t : V 4 × ℝ => (putAt b t.1, t.2)) chart.contDiffAt
  jet θ := by
    have hj := h.roll.jets i z θ hy.ext
    have j := (cjfast_put (c := b) hy.rad14).mp hj
    exact (slice_jet (j.mono (hy.weight hp))).mono_budget w.scale.sub_le
  dark he := (hy.dark h.roll i he).mono fun h => funext h

theorem wave {a : Hy Film} {v : Hy (Duo Film)} (n : ℕ) (h : Rate w r d n a v)
    (i : Bool) (θ : Hy ℝ) :
    SmoothJetAt w.scale.sub (w.scale.a ^ n)
      (fun t => (head w r).wave b w.scale.a a v i (y, t)) θ :=
  (slice_jet (h.accuracy.wave b i y θ hy.exterior)).mono (by ugrow [hy.weight hp])

theorem phase {a : Hy Film} {v : Hy (Duo Film)} (h : ∀ n : ℕ, Rate w r d n a v)
    (i : Bool) (hl : lit) :
    (head w r).phase b w.scale.a a v i y ≺[w.scale.poly] 1 := by
  refine every_order fun n => ?_
  have t := ((h n).accuracy.phase b i y (hy.field.and hl)).val
  simp only [Real.norm_eq_abs] at t
  ugrow [t, hy.weight hp]

end View

variable [SightAPI] [FieldAPI]
variable {d : Hy Games.Gain} {x : Hy Film} {u : Hy Fabric}
  {j : Job} {v : Hy (Duo Film)} {h : Hy (Duo Fabric)}

local notation "F" => main w.site b y x

theorem Item.accurate (hc : Item w d x u) (hy : View w b y) :
    Flash.Accurate w.scale y lit F where
  toReady := by
    have h := (hc.rate 0).level
    refine hy.ready hc.proper h false (φ := w.site.carrier + x.p) ?_ _
    filter_upwards [h.p.sm, hy.ext, hy.sight] with _ p e s
    exact (s.carrier_cd e).add (p _ e (putAt_ne _ _) false)
  wave θ n := hy.wave hc.proper n (hc.rate n) false θ
  phase := hy.phase hc.proper hc.rate false

omit [SightAPI] [FieldAPI] in
theorem Service.proper (hs : Service w d x u j v h) (hc : Item w d x u) :
    Proper w (.reply j) d :=
  { hc.proper with
    valid := by rintro _ ⟨⟩; exact hs.valid }

variable (i : Bool)

local notation "H" => variation b y (v i)
local notation "τ" => (w.scale.a ^ 4 • j.f + w.site.post j.side j.z j.band (knob v)) i z

theorem Service.linear (hs : Service w d x u j v h) (hc : Item w d x u) (hy : View w b y) :
    Flash.Linear w.scale y lit F H τ := by
  have hp := hs.proper hc
  have l := (hs.rate 0).level
  have p := l.p.jets i z hy.ext
  exact {
    toReady := hy.ready hp l i (p.cd (.of_forall (putAt_ne _ _))) _
    speed := by
      have t := p.value.trans (hy.weight hp)
      simp only [Real.norm_eq_abs] at t
      change (v i).p z ≲[w.scale.poly] 1
      ugrow [t.mono w.scale.sub_le]
    wave := fun θ => every_order fun n => (hy.wave hp n (hs.rate n) i θ).val
    phase := hy.phase hp hs.rate i }

theorem Item.slow (hc : Item w d x u) (hy : View w b y) :
    ‖x.g z‖ ≺[w.scale.sub] 1 := by
  have t : ‖x.g z‖ ≲[w.scale.sub] w.scale.a ^ 2 * w.site.weight Ask.run.z z :=
    ((hc.rate 0).level.slow.g false z hy.ext).value
  ugrow [t, hy.weight hc.proper, w.scale.a_sub]

/-- Evaluated acceleration, anywhere in the strip. -/
theorem Item.nl (hc : Item w d x u) (sy : Ev (strip w.site y)) :
    ‖form.resid (stage w.site b y x u)‖ ≺[w.scale.poly] 1 := by
  by_cases he : Ev (z ∈ w.site.exterior)
  · have hy : View w b y := ⟨sy, he, hc.proper.online.sighted⟩
    exact (hc.accurate hy).small (hy.j2_eq hc.cam)
  · exact hc.interior b y (sy.and (ev_not.mpr he))

/-- Evaluated linear response, likewise. -/
theorem Service.lin [Bank.API] (hs : Service w d x u j v h)
    (hc : Item w d x u) (sy : Ev (strip w.site y)) (hp : j.pin → b = j.side)
    (margin : ∀ U : Hy (Ten ℝ), ‖U‖ ≺[w.scale.sub] 1 →
      Ev (Bank.Sound (w.site.mint.par b y) U)) :
    ‖fderiv ℝ form.resid (stage w.site b y x u) (dstage b y (v i) (h i)) -
      τ‖ ≺[w.scale.poly] 1 := by
  by_cases he : Ev (z ∈ w.site.exterior)
  · have hy : View w b y := ⟨sy, he, hc.proper.online.sighted⟩
    have s (U : Hy (Ten ℝ)) (hu : ‖U‖ ≺[w.scale.sub] 1) : Ev (Bank.Sound (F).P U) :=
      (margin U hu).mono fun h => (Mint.sound_param ..).mpr h
    refine (hs.linear i hc hy).small (hc.accurate hy)
      (s _ (hc.slow hy)) (s _ (hc.small z)) (hy.j2_eq hc.cam) ?_
    filter_upwards [hy.j2_eq (hs.cam i), hy.ext, hy.sight, (hc.rate 0).level.roll.sm]
      with _ e ext sight sm
    refine e.trans (j2_congr ?_)
    filter_upwards [(contDiff_putAt b).continuous.continuousAt.eventually
      (sight.open_exterior.eventually_mem ext)] with t ht
    have a := dTheta_slice ((sm _ ht (putAt_ne b t) false
      (Optic.angle w.site x (putAt b t))).differentiableAt (by simp))
    rw [Function.comp_apply, dcam, ← a.deriv]
    rfl
  · exact hs.interior i b y hp (sy.and (ev_not.mpr he))

end

/-! ## Return to stress variables -/

section

open Cyl Ultra Set Optic House
open Render (VField grav gravLin)
open scoped ContDiff Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise
open Beacon

sb_fix_matrix

/-! ## Extending residual estimates -/

theorem in_strip {s : Site} (hp : 0 < s.period) {x : V 4} (hx : x ≠ 0) :
    ∃ b y, ∃ m : ℤ, strip s y ∧ x = dy (m * s.ticks) (putAt b y) := by
  obtain ⟨b, z, hz, rfl⟩ := zone_cover hx
  obtain ⟨m, h⟩ := (existsUnique_sub_zsmul_mem_Ico hp (z 0) 0).exists
  rw [zsmul_eq_mul, zero_add] at h
  refine ⟨b, z - tx (m * s.period) 0, m, ⟨?_, ?_⟩, ?_⟩
  · rw [sp_sub, sp_tx, sub_zero]; exact hz
  · rw [Pi.sub_apply, tx_zero]; exact Ico_subset_Icc_self h
  · rw [← putAt_dy, shift_mul]
    exact (congrArg (putAt b) (sub_add_cancel ..)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a unitary multiplier, value estimates extend from the two strips.
No loss even an arbitrary number of periods out. -/
theorem strict_of_strip {s : Hy Site} (hp : Ev (0 < s.period))
    {z : Hy Circle} {f : Hy (Fin 2 → V 4 → E)} {B : Budget}
    (ht : Ev (Twists s.ticks z f))
    (h : ∀ i b, ∀ y : Hy (V 4), Ev (strip s y) → ‖f i (putAt b y)‖ ≺[B] 1)
    (i : Fin 2) (x : Hy (V 4)) (hx : Ev (x ≠ 0)) :
    ‖f i x‖ ≺[B] 1 := by
  have h0 := (hp.and hx).mono fun h => in_strip h.1 h.2
  obtain ⟨b, hy⟩ : ∃ b, Ev (∃ y m, strip s y ∧ x = dy (m * s.ticks) (putAt b y)) := by
    simpa only [Bool.exists_bool, ev_or] using h0
  obtain ⟨y, hm⟩ := ev_exists.mp hy
  obtain ⟨m, hm⟩ := ev_exists.mp hm
  have hc (j : Fin 2) : cscaleMat ↑(z ^ m : Circle) i j ≲[B] 1 :=
    .of_abs_le (.of_forall ((abs_cscaleMat_le ..).trans (by simp)))
  apply strict_congr (strict_add
    (strict_smul (hc 0) (h 0 b y hm.left)) (strict_smul (hc 1) (h 1 b y hm.left)))
  filter_upwards [ht, hm.right] with _ ht e
  have a := congrFun (ht.int_mul m i) (putAt b y)
  rw [e]
  exact a.trans (by rw [cscale_eval, cscale_apply, Fin.sum_univ_two])

/-! ## Paying for rescaling -/

variable {w : Theater}

local notation "K" => w.site.K
local notation "a4" => w.scale.a ^ 4

variable (w)

theorem cost_K : K ≲[w.scale.poly] 1 := w.scale.K_poly.1

theorem inv_K : Ev (K * a4 = 1) := by
  filter_upwards [w.scale.K_pos, w.scale.a_pow] with _ h e
  rw [e]
  exact mul_inv_cancel₀ h.ne'

theorem rim_pay {c : Hy VField} {b : Bool} {r : ℝ}
    (hc : ∀ k : ℕ, Ev (IsCd k c))
    (h : Brick.RimNegl K b r c) :
    Brick.RimNegl K b r (K • c) := by
  intro k x hx
  have he : Ev (cnorm k (K • c) x = |K| * cnorm k c x) := by
    filter_upwards [hc k, hx] with _ hc hx
    obtain ⟨y, -, e⟩ := hx
    rw [← e]
    exact cnorm_const_smul _ hc (putAt_ne _ _)
  have hp : cnorm k c x ≺₀[w.scale.poly] 1 := h k x hx
  change cnorm k (K • c) x ≺₀[w.scale.poly] 1
  ugrow [he, cost_K w, hp]

theorem gauge_pay {f : Hy (V 4 → E)} {R : Hy ℝ → Hy ℝ → Prop} [GRel R w.scale.poly] (k : ℕ)
    (h : GBound R (cdGauge k) f 1) :
    GBound R (cdGauge k) (K • f) 1 := by
  simpa using EvValid.smul (.of_forall (cdGauge_valid k)) (cost_K w) h

variable {w} {j : Job}

theorem winds_pay {f : Hy (Duo (V 4 → E))} (h : j.Winds w f) : j.Winds w (K • f) := by
  refine h.mono fun h x hx i => ?_
  change K • f i (dy _ _) = _
  beta_reduce at h
  rw [h _ hx, rotate, rotate, smul_sub, smul_comm K, smul_comm K]
  rfl

theorem peek_pay {f : Hy Fabric} {r : Hy ℝ}
    (h : j.band.peek f - a4 * r ≺[w.scale.poly] 1) :
    j.band.peek (K • f) - r ≺[w.scale.poly] 1 := by
  have he : Ev (j.band.peek (K • f) - r = K * (j.band.peek f - a4 * r)) := by
    filter_upwards [inv_K w] with _ he
    rw [map_smul, mul_sub, ← mul_assoc K a4, he, one_mul]
    rfl
  ugrow [he, h, cost_K w]

/-! ## Decoding variations, ordinary identity helpers -/

open Bank Matrix

section

variable {s : Site} {u : Fabric} {b : Bool}

theorem dMetric_zero {v : Fabric} {x : V 4} (h : v x = 0) :
    s.mint.dMetric u v x = 0 := by
  by_cases hx : x = 0
  · simp [hx, Mint.dMetric]
  · rw [Mint.dMetric, puncture_eq _ hx, h, mulVec_zero]

variable [Bank.API]

theorem echo_back (he : s.mint.Echo s.ticks) (hu : Echo s.ticks u) :
    Echo s.ticks (s.mint.back u) := by
  intro x
  by_cases hx : x = 0
  · simp [hx, dy]
  have hd : dy s.ticks x ≠ 0 := smul_ne_zero (by positivity) hx
  rw [Mint.back, puncture_eq _ hx, puncture_eq _ hd, he.echoes.cell x, hu x, charge_echo _ x]

theorem twist_dMetric (he : s.mint.Echo s.ticks) (hu : Echo s.ticks u)
    {z : ℂ} {v : Duo Fabric} (hv : Twist s z X v) :
    Twist s z X (fun i => s.mint.dMetric u (v i)) := by
  intro x hx i
  have hd : dy s.ticks x ≠ 0 := smul_ne_zero (by positivity) hx
  beta_reduce
  unfold Mint.dMetric
  rw [puncture_eq _ hd, he.echoes.cell x, hu x, hv x hx, rotate, rotate, mulVec_sub]
  simp only [puncture_eq _ hx, mulVec_smul]

/-- Reading a supported response in chamber variables reads exactly
its Bank core representation. Zeros elsewhere matter here for having
the same function under the integral. -/
theorem peek_dMetric {v : Fabric}
    (hv : ∀ x : V 4, x ∉ zone b 0.12 → v x = 0)
    (hs : ∀ y, rad (sp y) ≤ 0.121 →
      s.mint.Here b y ∧ Sound (s.mint.par b y) (u (putAt b y))) (r : ℝ) :
    (fun y => outL b (s.mint.metric u) y *ᵥ (r • s.mint.dMetric u v) (putAt b y)) =
      r • s.ch b v := by
  funext y
  rw [Pi.smul_apply, mulVec_smul, Pi.smul_apply, s.ch_apply]
  split
  · rename_i hy
    obtain ⟨hh, hs⟩ := hs y hy
    rw [hh.laws.coat hs, hh.laws.link_core hy]
  · rename_i hy
    rw [dMetric_zero (hv _ fun he => hy ((putAt_mem_zone.mp he).trans (by norm_num))),
      mulVec_zero]

end

/-! ## Jet estimates -/

local notation "Sq" => Mat 10 10

theorem cj_mv {M : Hy (V 4 → Sq)} {v : Hy Fabric} {x : Hy (V 4)}
    (hm : CJ w.scale.poly 1 M x) (hv : CJ w.scale.poly 1 v x) :
    CJ w.scale.poly 1 (fun y => M y *ᵥ v y) x := by
  simpa only [mulVecB_apply, one_mul] using hm.bilinear mulVecB hv

theorem cj_dMetric {m : Hy Mint} {u v : Hy Fabric} {x : Hy (V 4)}
    (hx : Ev (x ≠ 0))
    (hc : CJ w.scale.poly 1 m.cell x) (hu : CJ w.scale.poly 1 u x) (hv : CJ w.scale.poly 1 v x)
    (hg : SmoothJetAt w.scale.poly 1 (Function.uncurry gradDecode) (m.cell x, u x)) :
    CJ w.scale.poly 1 (K • m.dMetric u v) x := by
  have h : CJ w.scale.poly 1 (fun y => gradDecode (m.cell y) (u y)) x := by
    refine (hc.prodMk hu).comp_left (g := Function.uncurry gradDecode) ?_
    simpa only [rad_smul_dir] using hg
  have t := (cj_mv h hv).change (g := m.dMetric u v)
    (hx.mono fun hx => puncture_ev _ hx)
  have hs : ‖K‖ ≲[w.scale.poly] 1 := by
    simp only [Real.norm_eq_abs]
    ugrow [cost_K w]
  simpa only [one_mul] using! (JAt.const hs).smul t

section
variable {r : Ask} {f : Hy (Duo (V 4 → E))}

theorem cd_wide (h : Wide w r f) (i : Bool) : Ev (IsCd ∞ (f i)) :=
  (h.puncture.and h.sm).mono fun h => ⟨h.1 i, fun hx => h.2 _ hx hx i⟩

theorem cheap (h : Wide w r f) (hz : Ev (‖r.z‖ = 1)) (i : Bool) {x : Hy (V 4)}
    (hx : Ev (x ≠ 0)) : CJ w.scale.sub 1 (f i) x :=
  (h.jets i x hx).mono (by ugrow [hz.mono fun h => Site.weight_unit w.site h x])

theorem echo_wide (h : Wide w .run f) (i : Bool) : Ev (Echo w.site.ticks (f i)) := by
  obtain ⟨j, rfl⟩ := finTwoEquiv.surjective i
  exact (h.twist.and h.puncture).mono fun h =>
    twists_one_iff.mp (twists_of (z := 1) h.1 h.2) j

end

section
variable {f : Hy (V 4 → E)}

theorem cj_poly {b : Budget} (hd : Ev (IsCd ∞ f)) (h : CdAll b f)
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) : CJ b 1 f x :=
  (cj_iff hx).mpr ⟨(hd.and hx).mono (fun h => h.1.contDiffAt h.2),
    fun n => (h n).tiny_cnorm hx⟩

theorem finite_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

theorem poly_cj (h : Ev (IsCd ∞ f))
    (ht : ∀ x : Hy (V 4), Ev (x ≠ 0) → CJ w.scale.poly 1 f x) : CdPoly K f :=
  fun n => GBound.tiny_of_cnorm (h.mono fun h => h.of_le (finite_le_infty n))
    fun x hx => ((cj_iff hx).mp (ht x hx)).2 n

end

theorem poly_wide {r : Ask} {f : Hy (Duo (V 4 → E))}
    (h : Wide w r f) (hz : Ev (‖r.z‖ = 1)) (i : Bool) : CdPoly K (f i) :=
  poly_cj (cd_wide h i) fun _ hx => (cheap h hz i hx).mono_budget w.scale.sub_le

theorem negl_strip (hp : Ev (0 < w.site.period))
    {z : Hy Circle} {f : Hy (Fin 2 → V 4 → E)}
    (ht : Ev (Twists w.site.ticks z f))
    (h : ∀ i b, ∀ y : Hy (V 4), Ev (strip w.site y) → ‖f i (putAt b y)‖ ≺[w.scale.poly] 1)
    (i : Fin 2) (hb : CdPoly K (f i)) : CdNegl K (f i) := by
  refine hb.negl fun x => ?_
  by_cases hx : Ev (x = 0)
  · refine strict_zero ?_
    filter_upwards [hx, hb.isCd 0] with _ e h
    rw [e, h.at_zero]
  · exact strict_of_strip hp ht h i x (ev_not.mpr hx)

theorem mv_strict {b : Budget} {M : Hy Sq} {v : Hy (V 10)}
    (h : ‖M‖ ≲[b] 1) (hv : ‖v‖ ≺[b] 1) :
    ‖M *ᵥ v‖ ≺[b] 1 := by
  ugrow [h, hv, Ev.of_forall (norm_mulVec_le M v)]

theorem strip.view {y : Hy (V 4)} (sy : Ev (strip w.site y)) : Desk.fieldOfView y :=
  sy.mono fun h => h.1.trans (by norm_num)

/-! ## Nonlinear application

Notation from here:

* `K`: frequency. `a4` (a⁴) is its reciprocal.
* `G`: decoded metric (from Bank variable `u`).
* `M`: Bank's matrix from acceleration error to stress.
* `A`: gauge error. `R`: stress residual.

Linear case:

* `H` (from `h`), `C`, `L`: variation counterparts of `G`, `A`, `R`
  (in `L` coupling to gauge variation `C`, we don't vary the
  coupling itself, as if around `A` = 0; errors in the
  resulting restoration are negligible on the test strip).
* `τ`: acceleration forcing (job force with a⁴ scaling, and
  potentially the border term).
* `P` (control job): stress forcing after removing a⁴.
-/

open Rim

variable {d : Hy Games.Gain} {x : Hy Film} {u : Hy Fabric}
  {b : Bool} {y : Hy (V 4)}

local notation "G" => w.site.mint.metric u
local notation "M" => w.site.mint.back u
local notation "Xy" => putAt b y
local notation "A" => actual w.site G x
local notation "R" => grav G + cut w.site.T G A + x.j

namespace Item

variable (hc : Item w d x u)
include hc

theorem raw : w.desk.RawOK := hc.proper.online.cert.toRawOK

theorem pos : Ev (0 < w.site.period) :=
  hc.raw.two_le_p.mono fun h => by
    have ht : 0 < w.site.ticks := lt_of_lt_of_le (by decide) h
    exact mul_pos (by exact_mod_cast ht) (Real.log_pos (by norm_num))

theorem echo_metric : Ev (Echo w.site.ticks G) :=
  Exists.elim hc.weather fun _ h => h.2.2.echo

theorem film [WeatherAPI] : w.desk.Film w.scale.poly G :=
  Exists.elim hc.weather fun _ h => hc.raw.report.gust h.2.2

variable [SafeAPI]

theorem safe : Safe w.site.mint w.site.ticks := SafeAPI.safe hc.raw

theorem quote (b : Bool) (hy : Desk.fieldOfView y) : Quote w.site.mint b y := hc.safe.chamber b hy

omit [SafeAPI] in
theorem small' (z : Hy (V 4)) : ‖u z‖ ≺[Budget.level 1] 1 :=
  fun h => hc.small z (h.mono w.level_le_sub)

theorem paid : Paid w.scale.poly w.site.mint u := hc.safe.paid w.level_le_poly hc.poly hc.small'

theorem margin (b : Bool) (hy : Desk.fieldOfView y) :
    Margin (w.site.mint.par b y) (u (putAt b y)) :=
  (hc.quote b hy).margin (hc.small' _)

theorem poly_back : CdPoly K M := hc.paid.back

omit [SafeAPI] in
theorem β : Wide w .run (fun _ => x.β) := (hc.rate 0).level.β.toWide
omit [SafeAPI] in
theorem tape : Wide w .run (fun _ => x.j) := (hc.rate 0).level.j.toWide

omit [SafeAPI] in
theorem echo_R : Ev (Echo w.site.ticks R) := by
  filter_upwards [hc.raw.echo_d, hc.raw.echo_base, hc.echo_metric,
    echo_wide hc.β false, echo_wide hc.tape false] with _ hd hb hg hβ hj
  have ha : Echo w.site.ticks (w.site.mint.calib + x.β) :=
    fun z => congrArg₂ (· + ·) (congrArg Neg.neg (gau_echo hd hb z)) (hβ z)
  exact fun z => congrArg₂ (· + ·) (res_echo hd ha hg z) (hj z)

variable [WeatherAPI]

omit [SafeAPI] in
theorem poly_R : CdPoly K R := by
  have f := hc.film
  have hz : Ev (‖Ask.run.z‖ = 1) := .of_forall (norm_one (α := ℂ))
  have h : CdPoly K A := CdPoly.add (f.gau f.d) <|
    CdPoly.add (CdPoly.neg (hc.raw.report.fade_negl.left.gau f.d)) (poly_wide hc.β hz false)
  exact CdPoly.add (CdPoly.add f.grav (f.cut f.d h)) (poly_wide hc.tape hz false)

omit [SafeAPI] in
theorem base : CdNegl K w.site.mint.baseStress :=
  CdNegl.congr hc.raw.report.fade_negl.grav
    (hc.raw.vac_exact.mono fun h => by rw [h, sub_zero]; rfl)

variable [Bank.API] [SightAPI] [FieldAPI]

/-- Bank restoration to Cartesian addresses: a strip identity suffices. -/
theorem res_strip (sy : Ev (strip w.site y)) : ‖R Xy‖ ≺[w.scale.poly] 1 := by
  have hy := strip.view sy
  refine strict_congr (strict_add
    (mv_strict (hc.poly_back.eval Xy) (hc.nl (b := b) sy)) (hc.base.eval Xy)) ?_
  filter_upwards [hc.smooth, cd_wide hc.β false, (hc.quote b hy).here,
    (hc.margin b hy).sound] with _ hu hβ hh hs
  rw [stage, hh.laws.resid (hu.contDiffAt (putAt_ne _ _))
    (hβ.contDiffAt (putAt_ne _ _)) _ hs, Pi.neg_apply, sub_neg_eq_add, add_right_comm
    (_ - _), sub_add_cancel]
  rfl

theorem last : Last w d G x where
  proper := hc.proper
  weather := hc.weather
  smooth := hc.paid.metric_cd hc.smooth
  rate := hc.rate
  image := by
    refine hc.cam.mono fun h z hz => ?_
    by_cases hz' : z = 0
    · simp [hz', Mint.metric]
    · rw [Mint.metric, Mint.metric, puncture_eq _ hz', puncture_eq _ hz', h hz]
  residual :=
    negl_strip hc.pos (z := 1) (f := fun _ => R)
      (hc.echo_R.mono (fun h => twists_one_iff.mpr fun _ => h))
      (fun _ _ _ sy => hc.res_strip sy) 0 hc.poly_R

end Item

/-! ## Common linear step -/

variable {v : Hy (Duo Film)} {h : Hy (Duo Fabric)}

def decoded (w : Theater) (u : Hy Fabric) (h : Hy (Duo Fabric)) : Hy (Duo Fabric) :=
  fun i => w.site.mint.dMetric u (h i)

local notation "H" => decoded w u h
local notation "post" => w.site.post j.side j.z j.band
local notation "τ" => a4 • j.f + post (knob v)
local notation "C" => fun i => reply w.site G (H i) (v i)
local notation "L" => fun i => gravLin G (H i) + cut w.site.T G (C i) + Film.j (v i)

namespace Service

variable (hs : Service w d x u j v h)
include hs

theorem β : Wide w (.reply j) (fun i => (v i).β) := (hs.rate 0).level.β.toWide

theorem tape : Wide w (.reply j) (fun i => (v i).j) := (hs.rate 0).level.j.toWide

variable [SafeAPI] [Bank.API] (hc : Item w d x u)
include hc

theorem winds : j.Winds w H := by
  filter_upwards [hc.safe.echo, hc.echo, hs.twist]
  exact fun _ he hu ht => twist_dMetric he hu ht

omit [Bank.API] in
theorem cd (i : Bool) : Ev (IsCd ∞ (H i)) :=
  hc.paid.dMetric_cd hc.smooth (hs.smooth i)

variable [WeatherAPI] [SealAPI] [SightAPI] [FieldAPI]

/-- Linear restoration. In particular we first used the nonlinear
closure to know that the gauge itself is negligible. -/
theorem strip_err (i : Bool) (sy : Ev (strip w.site y)) (hp : j.pin → b = j.side) :
    ‖L i Xy - M Xy *ᵥ τ i Xy‖ ≺[w.scale.poly] 1 := by
  have hy := strip.view sy
  have q := hc.quote b hy
  have ha : CdNegl K A := (SealAPI.close hc.last).1
  have hc₁ : ‖Render.rj1 A Xy‖ ≺[w.scale.poly] 1 := by
    have ht : cnorm 1 A Xy ≺₀[w.scale.poly] 1 := (ha 1).tiny_cnorm (.of_forall (putAt_ne _ _))
    ugrow [ht, Ev.of_forall (norm_rj1_le_cnorm A Xy)]
  have cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 4 → E)}
      (hf : Ev (IsCd ∞ f)) : Ev (ContDiffAt ℝ ∞ f Xy) :=
    hf.mono fun h => h.contDiffAt (putAt_ne _ _)
  have e := q.restore.dresid w.level_le_poly (cd hc.smooth) (cd (hs.smooth i))
    (cd (cd_wide hc.β false)) (cd (cd_wide hs.β i))
    (hc.small' _) (hs.jets i b y sy).value hc₁
    («τ» := -x.j) (hc.nl sy) (-(v i).j)
  have t := hs.lin i hc sy hp (fun _ hu =>
    (q.margin (fun e => hu (e.mono w.level_le_sub))).sound)
  refine strict_congr (strict_add e (mv_strict (hc.poly_back.eval Xy) t)) (.of_forall ?_)
  intro
  rw [Pi.neg_apply, sub_neg_eq_add, mulVec_sub, stage, dstage, sub_add_sub_cancel]
  rfl

end Service

/-! ## Spectral pin -/

theorem band_smul (d₀ : VField) (g k : Fabric) (r : ℝ) :
    House.band d₀ g (r • k) = r • House.band d₀ g k := by
  unfold House.band
  rw [(Render.gravLin_linear _).smul, (lin_linear _ _).smul, (cut_linear _ _).smul, smul_add]

namespace Service

local notation "α" => K • knob v
local notation "z" => putAt j.side y

variable (hs : Service w d x u j v h)
include hs

theorem size : ‖α‖ ≲[w.scale.poly] 1 := by
  have h : ‖knob v‖ ≲[w.scale.sub] a4 := (hs.rate 0).level.slow.q
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [h.mono w.scale.sub_le, inv_K w]

variable (hp : j.pin)
include hp

theorem support (i : Bool) :
    Ev (Function.support ((K • H) i) ⊆ zone j.side 0.12) := by
  refine (hs.shape hp).mono fun h r hr => ?_
  by_contra e
  exact hr ((congrArg (K • ·) (dMetric_zero (h i r e))).trans (smul_zero _))

theorem special (h : j.Special) :
    ‖α - j.defect‖ ≺[w.scale.sub] 1 := by
  have he : Ev (‖α - j.defect‖ = |K| * ‖knob v - a4 • j.defect‖) := by
    filter_upwards [inv_K w] with _ he
    rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul, he, one_smul]
  ugrow [((hs.rate 0).border j rfl hp).special h, he, inv_K w, w.scale.a_sub]

variable [SafeAPI] [Bank.API] (hc : Item w d x u)
include hc

omit hp in
theorem pin_price (i : Bool) (sy : Ev (strip w.site y)) :
    CJ w.scale.poly 1 ((K • H) i) z := by
  have hz : Ev (z ≠ 0) := .of_forall (putAt_ne _ _)
  exact cj_dMetric hz
    ((cj_poly (hc.safe.domain.mono fun h => h.cell_isCd) hc.safe.cell hz).mono_budget
      w.level_le_poly)
    (cj_poly hc.smooth hc.poly hz)
    (hs.jets i j.side y sy)
    ((hc.margin j.side (strip.view sy)).grad.mono_budget w.level_le_poly)

variable [WeatherAPI] [SealAPI] [SightAPI] [FieldAPI]

theorem peek (i : Bool) :
    j.band.peek (fun y' => outL j.side G y' *ᵥ (K • H) i (putAt j.side y')) -
      (Replay.probe i * j.goal).re ≺[w.scale.poly] 1 := by
  have hpeek := SealAPI.peek j v i _ hc.last hs.valid hp hs.rate (hs.cam i)
  have hr := peek_pay (f := w.site.ch j.side (h i)) hpeek
  have hm : Ev (∀ y, rad (sp y) ≤ 0.121 →
      w.site.mint.Here j.side y ∧ Bank.Sound (w.site.mint.par j.side y) (u (putAt j.side y))) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have hy' : Desk.fieldOfView y := hy.mono fun h => h.trans (by norm_num)
    exact (hc.quote j.side hy').here.and (hc.margin j.side hy').sound
  have he : Ev (j.band.peek (fun y' => outL j.side G y' *ᵥ (K • H) i (putAt j.side y')) -
        (Replay.probe i * j.goal).re =
      j.band.peek (K • w.site.ch j.side (h i)) - (Replay.probe i * j.goal).re) := by
    filter_upwards [hm, hs.shape hp] with _ hm hh
    exact congrArg (fun g => j.band.peek g - _) (peek_dMetric (hh i) hm K)
  ugrow [he, hr]

omit [SafeAPI] [Bank.API] [WeatherAPI] [SealAPI] in
theorem faint (i : Bool) (sy : Ev (strip w.site y)) : ‖(v i).j z‖ ≺[w.scale.poly] 1 := by
  have hy : Ev (rad (sp y) ≤ 0.14) := sy.mono fun h => h.1.trans (by norm_num)
  have hw := ((hs.proper hc).wind.weight_tile (c := j.side) hy (sy.mono fun h => h.2)).1
  refine every_order fun n => ?_
  have t := ((hs.rate 0).level.faint hp n i z (.of_forall (putAt_ne _ _))).value
  beta_reduce at t
  ugrow [t, hw]

/-- Spectral response equation. In the chamber core, the choice of
normalization gives a precise conversion on forces too, so we can
keep a negligible error even with the scalar border. -/
theorem pin_err (i : Bool) (sy : Ev (strip w.site y)) (hy : Ev (rad (sp y) ≤ 0.121)) :
    ‖outM j.side G y *ᵥ House.band w.site.T G ((K • H) i) z -
      w.site.ch j.side (j.f i + post α i) y‖ ≺[w.scale.poly] 1 := by
  have hw := strict_sub (hs.strip_err (b := j.side) hc i sy (fun _ => rfl)) (hs.faint hp hc i sy)
  have hy' := strip.view sy
  refine strict_congr (mv_strict ((hc.film.boundedM j.side hy').mono w.level_le_poly)
    (strict_smul (cost_K w) hw)) ?_
  filter_upwards [hy, inv_K w, (hs.rate 0).level.fixed hp,
    (hc.quote j.side hy').restore.core hy (hc.small' _)] with _ hy he hβ hT
  have hL : L i - (v i).j = House.band w.site.T G (H i) := by
    beta_reduce
    rw [add_sub_cancel_right, reply, hβ, add_zero]
    rfl
  have hτ : K • τ = j.f + post α := by rw [smul_add, smul_smul, he, one_smul, map_smul]
  have hτ' : K • τ i z = (j.f i + post α i) z := congrFun (congrFun hτ i) z
  rw [sub_right_comm, ← Pi.sub_apply, hL, smul_sub, ← mulVec_smul, hτ', mulVec_sub,
    mulVec_mulVec, hT, Site.ch_apply, ite_eq_left hy, Pi.smul_apply, band_smul]
  rfl

theorem win : j.Won w G (K • H) α where
  winds := winds_pay (hs.winds hc)
  supp := hs.support hp
  cd i k := (hs.cd hc i).mono fun h _ hx =>
    ((h.const_smul K).of_le (finite_le_infty k)).contDiffAt hx
  size := hs.size
  poly i k y hy := by
    have t := hs.pin_price hc i (y := y) (hy.mono fun h => ⟨h.1.trans (by norm_num), h.2⟩)
    exact (((cj_put (hy.mono fun h => h.1.trans (by norm_num))).mp t).jet k).bound
  err i y hy :=
    hs.pin_err hp hc i (hy.mono fun h => ⟨h.1.trans (by norm_num), h.2⟩) hy.left
  peek := hs.peek hp hc
  special := hs.special hp

end Service

/-! ## Unitary-multiplier control job -/

section

variable {z : Hy Circle}

/-- Pair twists, with unit-modulus multiplier. -/
def Spins (w : Theater) (z : Hy Circle) (f : Hy (Duo (V 4 → E))) : Prop :=
  Ev (Twists w.site.ticks z (fun i => f (finTwoEquiv i)))

variable {f g : Hy (Duo (V 4 → E))}

theorem Spins.add (hf : Spins w z f) (hg : Spins w z g) : Spins w z (f + g) := by
  filter_upwards [hf, hg] with _ hf hg
  exact hf.add hg

theorem Spins.sub (hf : Spins w z f) (hg : Spins w z g) : Spins w z (f - g) := by
  filter_upwards [hf, hg] with _ hf hg
  exact hf.sub hg

theorem Spins.winds (hf : Spins w z f) (hz : Ev (j.z = (z : ℂ))) : j.Winds w f := by
  filter_upwards [hf, hz] with _ hf hz
  rw [hz]; exact twist_of hf

theorem spins_of (hz : Ev (j.z = (z : ℂ))) (hw : j.Winds w f)
    (h : Ev (∀ i, f i 0 = 0)) : Spins w z f := by
  filter_upwards [hw, h, hz] with _ hw h hz
  rw [hz] at hw; exact twists_of hw h

theorem spins_wide (hz : Ev (j.z = (z : ℂ))) (hw : Wide w (.reply j) f) :
    Spins w z f := spins_of hz hw.twist hw.puncture

end

theorem dilated {f : V 4 → E} {n : ℕ} (hf : Echo n f) :
    Render.dilate (2 ^ (n : ℤ)) f = f :=
  funext hf

local notation "P" => fun i z => M z *ᵥ j.f i z

namespace Service
open SmoothBranching.Extensions

variable (hs : Service w d x u j v h) (hn : ¬j.pin)
include hs hn

theorem unit : Ev (‖j.z‖ = 1) := (hs.valid.ctrl hn).left

theorem zone_P (i : Bool) : Ev (Function.support (P i) ⊆ zone j.side 0.13) := by
  refine hs.valid.support.mono fun hf x hx => ?_
  have hh := hf i x (fun h => hx (by beta_reduce; rw [h, mulVec_zero]))
  rw [ite_eq_right hn, show (0.130 : ℝ) = 0.13 by norm_num] at hh; exact hh

variable [SafeAPI] (hc : Item w d x u)
include hc

theorem poly_P (i : Bool) : CdPoly K (P i) := by
  have hb := hc.paid.back_cd hc.smooth
  refine poly_cj ?_ fun _ hx => cj_mv (cj_poly hb hc.poly_back hx)
    ((cheap hs.valid.wide (hs.unit hn) i hx).mono_budget w.scale.sub_le)
  filter_upwards [hb, cd_wide hs.valid.wide i] with _ h g
  exact ⟨by rw [g.at_zero, mulVec_zero],
    fun hx => (h.contDiffAt hx).matrix_mulVec (g.contDiffAt hx)⟩

theorem poly_H (i : Bool) : CdPoly K (H i) :=
  hc.paid.dMetric (hs.poly i hn)

theorem poly_C [WeatherAPI] (i : Bool) : CdPoly K (C i) :=
  CdPoly.add (hc.film.lin hc.film.d (hs.poly_H hn hc i))
    (poly_wide hs.β (hs.unit hn) i)

variable [Bank.API]

omit hn in
theorem winds_P : j.Winds w P := by
  filter_upwards [hc.safe.echo, hc.echo, hs.valid.wide.twist] with _ he hu hf
  intro z hz i
  beta_reduce
  change Twist w.site j.z X j.f at hf
  rw [hf z hz, echo_back he hu z, rotate, rotate, mulVec_sub, mulVec_smul, mulVec_smul]

section

variable {z : Hy Circle} (hz : Ev (j.z = (z : ℂ)))
include hz

omit hn in
theorem spins_H : Spins w z H :=
  spins_of hz (hs.winds hc)
    (Filter.eventually_all.mpr fun i => (hs.cd hc i).mono fun h => h.at_zero)

omit hn in
theorem spins_C : Spins w z C := by
  have hl : Spins w z (fun i => House.lin w.site.T G (H i)) := by
    filter_upwards [hs.spins_H hc hz, Filter.eventually_all.mpr (hs.cd hc),
      hc.raw.echo_d, hc.echo_metric] with _ ht hd he hg
    refine (lin_linear _ _).twist (fun i => (hd _).of_le (by simp)) ht ?_
    intro l
    unfold Render.scroll
    change Echo w.site.ticks w.site.T at he
    rw [← lin_dilate (by positivity), dilated he, dilated hg]
  exact hl.add (spins_wide hz hs.β)

theorem spins_work : Spins w z (a4 • P) := by
  have ht := spins_of hz (hs.winds_P hc)
    (Filter.eventually_all.mpr fun i => ((hs.poly_P hn hc i).isCd 0).mono fun h => h.at_zero)
  filter_upwards [ht] with _ ht
  exact ht.smul _

theorem spins_L [WeatherAPI] : Spins w z L := by
  have hv : Spins w z (fun i => gravLin G (H i)) := by
    filter_upwards [hs.spins_H hc hz, Filter.eventually_all.mpr (hs.cd hc),
      hc.echo_metric] with _ ht hd hg
    refine (Render.gravLin_linear _).twist (fun i => (hd _).of_le (by decide)) ht ?_
    intro l
    unfold Render.scroll
    rw [← Render.gravLin_dilate (by positivity), dilated hg]
  have hk : Spins w z (fun i => cut w.site.T G (C i)) := by
    have hf : Ev (∀ i, IsCd 1 (C i)) :=
      Filter.eventually_all.mpr fun i => by simpa using! (hs.poly_C hn hc i).isCd 1
    filter_upwards [hs.spins_C hc hz, hf, hc.raw.echo_d, hc.echo_metric] with _ ht hd he hg
    refine (cut_linear _ _).twist (fun i => hd _) ht ?_
    intro l
    unfold Render.scroll
    change Echo w.site.ticks w.site.T at he
    rw [← cut_dilate (by positivity), dilated he, dilated hg]
  exact (hv.add hk).add (spins_wide hz hs.tape)

end

omit [Bank.API] in
/-- Approximate conversion for control jobs, also off the core. -/
theorem feed (i : Bool) (y : Hy (V 4)) (hy : Ev (rad (sp y) ≤ 0.13)) :
    ‖w.site.mint.via j.side y *ᵥ (outM j.side G y *ᵥ P i (putAt j.side y)) -
      j.f i (putAt j.side y)‖ ≺[w.scale.sub] 1 := by
  have q := hc.quote j.side (hy.mono fun h => h.trans (by norm_num))
  let z : Hy (V 4) := putAt j.side y
  let N : Hy Sq := w.site.mint.via j.side y * (outM j.side G y * M z) - 1
  have hn' : ‖N‖ ≺[w.scale.sub] 1 := q.restore.pay w.level_le_sub (hc.small _)
  have hw : ‖j.f i z‖ ≲[w.scale.sub] 1 :=
    (cheap hs.valid.wide (hs.unit hn) i (.of_forall (putAt_ne _ _))).value
  have t : ‖N *ᵥ j.f i z‖ ≺[w.scale.sub] 1 := by
    ugrow [hn', hw, Ev.of_forall (norm_mulVec_le N (j.f i z))]
  refine strict_congr t (.of_forall ?_)
  intro
  beta_reduce
  unfold N
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

omit hs hn hc [SafeAPI] [Bank.API] in
theorem reduce {f : Hy (V 4 → E)} (h : CdPoly K f) : CdPoly K (a4 • f) := by
  have hp : a4 ≲[w.scale.poly] 1 := by ugrow [(w.scale.a_sub.bound.mono w.scale.sub_le)]
  intro j
  simpa using (Tiny.cdn j).smul hp (h j)

variable [WeatherAPI] [SightAPI] [FieldAPI] [SealAPI]
variable {z : Hy Circle} (hz : Ev (j.z = (z : ℂ)))
include hz

theorem err (i : Bool) : CdNegl K (L i - a4 • P i) := by
  obtain ⟨k, rfl⟩ := finTwoEquiv.surjective i
  refine negl_strip hc.pos ((hs.spins_L hn hc hz).sub (hs.spins_work hn hc hz)) ?_ k ?_
  · intro i b y sy
    refine strict_congr (hs.strip_err (b := b) hc (finTwoEquiv i) sy (fun hp => (hn hp).elim)) ?_
    filter_upwards [hs.valid.ctrl hn] with _ ht
    rw [ht.2.1, Site.post_blank, LinearMap.zero_apply, add_zero, Pi.smul_apply,
      Pi.smul_apply, mulVec_smul]
    rfl
  · exact ((CdPoly.add (hc.film.gravLin (hs.poly_H hn hc _))
      (hc.film.cut hc.film.d (hs.poly_C hn hc _))).add (poly_wide hs.tape
        (hs.unit hn) _)).sub (reduce (hs.poly_P hn hc _))

/-- Use linear closure. Note we claim these conclusions only in the
control (unitary-twist) case. -/
theorem sealed (i : Bool) :
    Brick.RimNegl K j.side 0.13 (C i) ∧ CdNegl K ((v i).j - w.box.act (C i)) := by
  exact (SealAPI.free j v i (H i) (a4 • M) hc.last hs.valid hn hs.rate
    (hs.poly_H hn hc i) (hs.cd hc i) (by
      filter_upwards [hc.cam, hs.cam i] with _ hu hh z hz
      rw [decoded, Mint.dMetric, Mint.dMetric]
      by_cases hz' : z = 0
      · simp [hz']
      · rw [puncture_eq _ hz', puncture_eq _ hz', hu hz, hh hz])
    (reduce hc.poly_back) ((hs.err hn hc hz i).congr (.of_forall (by
      intro
      congr 1
      funext z
      rw [Pi.smul_apply, Pi.smul_apply, smul_mulVec])))).2

theorem turn : j.Turn w G (K • H) (K • C) P where
  winds_h := winds_pay (hs.winds hc)
  winds_c := winds_pay ((hs.spins_C hc hz).winds hz)
  winds_p := hs.winds_P hc
  poly_h i k := gauge_pay w k (hs.poly_H hn hc i k)
  poly_c i k := gauge_pay w k (hs.poly_C hn hc i k)
  poly_p := hs.poly_P hn hc
  supp := hs.zone_P hn
  rim i := rim_pay w (hs.poly_C hn hc i).isCd (hs.sealed hn hc hz i).1
  feed := hs.feed hn hc
  err i := by
    have ht := (hs.err hn hc hz i).sub (hs.sealed hn hc hz i).2
    refine CdNegl.congr (fun k => gauge_pay w k (ht k)) ?_
    filter_upwards [inv_K w] with _ he
    rw [sub_right_comm, smul_sub, smul_smul, he, one_smul, Pi.smul_apply, Pi.smul_apply,
      (Render.gravLin_linear _).smul, Box.addCut, (cut_linear _ _).smul, map_smul]
    rw [sub_sub_eq_add_sub, add_right_comm (_ + _), add_sub_cancel_right,
      smul_add, smul_add, add_assoc]

end Service

variable [Bank.API] [SafeAPI] [WeatherAPI] [SightAPI] [FieldAPI] [SealAPI]

theorem dealt (hc : Item w d x u) (hs : Service w d x u j v h) : j.Dealt w G := by
  refine ⟨_, hc.echo_metric, CdNegl.refl _ _, ?_⟩
  split
  · rename_i hp
    exact ⟨_, _, hs.win hp hc⟩
  · rename_i hn
    have hz : Ev (∃ z : Circle, j.z = (z : ℂ)) := by
      filter_upwards [hs.unit hn] with _ he
      exact ⟨⟨_, mem_sphere_zero_iff_norm.mpr he⟩, rfl⟩
    obtain ⟨z, hz⟩ := ev_exists.mp hz
    exact ⟨_, _, _, hs.turn hn hc hz⟩

public theorem shelf : ShelfAPI :=
  ⟨fun h => h.last, dealt⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Rest.shelf

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest
