module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Signals
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Beam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh

/-!
# The radar chart and starting estimates

Part of table construction (L4). Sets up notation for the remaining
construction steps. Main results:

* `mount`: existence of the radar chart with all estimates (`Panel`).
* `Panel.signal`, `Panel.rays_approx`: sharp estimates for fast metric in radar.

Functions globally defined, estimates may be local. Our estimates
are formulated with a `Site` hypothesis on the hyperpoint (like `Cv`),
e.g. for a single hyperpoint the estimate can proceed unconditionally
once the hypothesis is established. No fixed closed domain needed.
At ordinary points, `Clean` is instead the background regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price Sat.Tactic

open ER

open scoped Accelerate FastAdditive Fly Weigh
set_option synthInstance.maxSize 512
open Corner (rad dir)
open Topology Filter
open scoped ContDiff Real

/-! ## Setup for local estimates -/

/-- Fixed parameters for constructing the table. -/
structure Ground where
  t : ℝ
  U : Set Pt
  ax : Axis
  base : TenF
  s : Frozen

/-- Internal parameters. Includes a slightly enlarged scale `α`
for slow perturbations. -/
structure Scene where
  g : TenF
  F : Series
  α : ℝ
  D : Pt ≃ₜ Pt

namespace Ground

variable (T : Ground)

def origin := X.cons T.t (0 : X 3)

/-- Local background conditions in axis coordinates. -/
structure Clean (y : Pt) : Prop where
  mem : y ∈ interior T.U
  axis : T.ax.GoodAt (tensor T.base) (y 0)
  metric : TemporalAt ⊤ (tensor T.base) (T.ax.lab y)
  a : CAt ⊤ T.s.a (T.ax.lab y)
  lam : CAt ⊤ T.s.lam (T.ax.lab y)
  f : CAt ⊤ T.s.f (T.ax.lab y)

/-- Local sites: use all hyperpoints with standard part in an open ball. -/
def Site (r : ℝ) (x : ℋ Pt) : Prop := ∃ z, Cv x z ∧ ‖z - T.origin‖ < r

end Ground

/-- Old (axis) coordinates. `Scene.D` goes to radar. -/
def Scene.old (S : Scene) : Pt → Pt := S.D.symm

lemma Scene.continuous_old (S : Scene) : Continuous S.old := S.D.symm.continuous

variable (K : Scale)
local notation "k" => (K.val)
local notation "ε" => (a K.val)

/-- Bulk site condition. -/
def Bright (x : ℋ Pt) : Prop := Ev (6 / k ≤ rad x)

/-- Preparing for the estimates with *ordinary* implicit constants:
choose `α` to absorb the subpower costs, all derivative orders at once. -/
structure Prep (T : Ground) (g : ℋ TenF) (F : ℋ Series) (α : ℋ ℝ) : Prop where
  spec : Spec K T.U T.ax T.base g F (BeamEq T.s T.base)
  size : Ev (ε ^ 2 ≤ α ∧ α ≤ ε)
  sharp : K.g.Dom α (ε ^ 2)
  mean (y : ℋ Pt) : Ev (y ∈ T.U) →
    ordinary.Sym ⊤ (F.mean - T.base ∘ T.ax.lab) y (con k y) α
  lag {y : ℋ Pt} : Ev (y ∈ exterior k T.U) → Ev (rad y ≤ 2) → ∀ s,
    ordinary.Sym ⊤ (F.phase s - signedTime s) y (con k y) ((rho k y + α) * rho k y)

/-- Radar chart and local starting estimates. -/
structure Panel (T : Ground) (S : ℋ Scene) (r : ℝ) : Prop
    extends Prep K T S.g S.F S.α where
  pos : 0 < r
  small : r ≤ 1 / 100
  clean (y) : ‖y - T.origin‖ < 2*r → T.Clean y
  chart : Ev (Charted S.D)
  shift (y : ℋ Pt) :
    ordinary.Sym ⊤ (fun z => S.D z - z) y (con k y) ((rho k y + S.α) * rho k y)
  phases {x : ℋ Pt} : T.Site r x → Bright K x →
    Ev (∀ᶠ y in 𝓝 x, ∀ s, S.F.phase s (S.old y) = signedTime s y)
  dir {x : ℋ Pt} : T.Site r x → Bright K x → Ev (dir (S.old x) = dir x)

variable {K}

variable {x y : ℋ Pt} {T : Ground} {S : ℋ Scene} {r r' : ℝ}

/-! ## Saturation tools -/

lemma widen {E : Type} [PseudoMetricSpace E] {z : E} {p : ℋ (E → Prop)}
    (h : ∀ x : ℋ E, Cv x z → Ev (p x)) :
    ∃ d : ℝ, 0 < d ∧ Ev (∀ x, dist x z < d → p x) := by
  obtain ⟨s, hs, he⟩ := ev_follows_uniform h
  obtain ⟨d, hd, hd'⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨d, hd, he.mono fun he x hx => he x (hd' hx)⟩

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Pt → E)} {p : ℋ (Pt → Prop)} {w : ℋ ScalF}

/-- Recording symbol estimates without any implicit losses, for saturation. -/
private def Hard (K : Scale) (p : ℋ (Pt → Prop)) (f : ℋ (Pt → E)) (w : ℋ ScalF)
    (b : ℋ ℝ) :=
  ∀ l : List (Fin 4), Ev (∀ x, p x →
    ‖pds l f x‖ ≤ |b * w x * (l.map (con K.val x)).prod|)

private lemma hard_big (h : ∀ x : ℋ Pt, Ev (p x) →
      K.g.Sym ⊤ f x (con k x) (w x))
    {b : ℋ ℝ} (hn : ¬ K.g.Dom b 1) : Hard K p f w b := by
  intro l
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  simpa only [mul_assoc, ← abs_mul] using ((h x hx).bound l le_top).factor_big hn

private lemma hard_result {b : ℋ ℝ} (h : Hard K p f w b)
    (hx : Ev (p x)) (hu : UCAt ⊤ f x) :
    ordinary.Sym ⊤ f x (con k x) (b * w x) :=
  ⟨hu, fun l _ _ => Gauge.Dom.of_le (by evt [h l, hx] with h hx; exact h x hx)⟩

end

variable (K) in
/-- Like `Gauge.Dom.underspill` but the predicate is `Sat` instead of
internal. Works because membership in this gauge's limited class
is itself `Sat`: can pass to an internal separator. -/
private lemma harden {p : (ℋ ℝ) → Prop} (hp : Sat p)
    (h : ∀ b : ℋ ℝ, ¬ K.g.Dom b 1 → p b) :
    ∃ b : ℋ ℝ, Ev (1 ≤ b) ∧ K.g.Dom b 1 ∧ p b := by
  by_contra! hn
  have hq : Sat fun b : ℋ ℝ => Ev (1 ≤ b) ∧ K.g.Dom b 1 := by sati
  obtain ⟨_, hf, hq⟩ := hp.separate hq fun x hx => hn x hx.1 hx.2
  obtain ⟨x, hx, hx'⟩ := Gauge.Dom.underspill fun x hx _ => hf x (h x hx)
  obtain ⟨hx', hy⟩ := Ev.and_iff.mp hx'
  exact hq x ⟨hx', hx⟩ hy

variable {g : ℋ TenF} {F : ℋ Series} {α : ℋ ℝ}

private lemma prepare (hs : Spec K T.U T.ax T.base g F (BeamEq T.s T.base)) :
    ∃ α : ℋ ℝ, Prep K T g F α := by
  let m : ℋ TenF := F.mean - T.base ∘ T.ax.lab
  let p : ℋ (Pt → Prop) := fun y => y ∈ exterior k T.U ∧ rad y ≤ 2
  let f : ℋ (Bool → ScalF) := fun s => F.phase s - F.phase₀ s
  let w : ℋ ScalF := fun y => ε ^ 2 * rho k y
  have hf (s : Bool) (y : ℋ Pt) (hy : Ev (p y)) :
      K.g.Sym ⊤ (f s) y (con k y) (w y) :=
    hs.phase_step (hy.mono (fun h => h.1)) (rad_over₂ K (hy.mono (fun h => h.2))) s
  have sat : Sat fun b : ℋ ℝ =>
      Hard K (fun y => y ∈ T.U) m (fun _ => ε^2) b ∧ ∀ s, Hard K p (f s) w b := by
    unfold Hard; sati
  obtain ⟨b, hb, hb', hm, hp⟩ := harden K sat
    (fun b hb => ⟨hard_big (fun _ => hs.con_mean) hb, fun s => hard_big (hf s) hb⟩)
  let α : ℋ ℝ := b * ε^2
  have hl : Ev (ε^2 ≤ α) := by evt [hb]; exact le_mul_of_one_le_left (sq_nonneg ε) hb
  have ha : K.g.Dom α (ε^2) := by weigh! [hb']
  refine ⟨α, hs, hl.and (by weigh [ha]), ha, ?_, ?_⟩
  · exact fun y hy => hard_result hm hy (hs.con_mean hy).uc
  intro y hy hr s
  have hh := hard_result (hp s) (hy.and hr) (hf s y (hy.and hr)).uc
  have h₀ := hs.phase₀_shift hy (rad_over₂ K hr) s
  apply sym_reshape (f' := fun z => f s z + (F.phase₀ s - signedTime s) z)
  · evt []; ext; simp [f]
  exact (hh.mono (by weigh! [hl, radial K y])).add (h₀.mono (by weigh [hl, radial K y]))

/-! ## Standard cutoffs and site calculus -/

/-- Standard smooth cutoff (fixed scale). -/
structure Taper (T : Ground) (r : ℝ) (χ : ScalF) : Prop where
  reg : Smooth χ
  bound (x : Pt) : |χ x| ≤ 1
  zero (x : Pt) : r ≤ ‖x - T.origin‖ → χ x = 0
  one (x : Pt) : ‖x - T.origin‖ ≤ r/2 → χ x = 1

lemma taper (T : Ground) (hr : 0 < r) : ∃ χ : ScalF, Taper T r χ := by
  let b : ContDiffBump T.origin := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b, smooth_of b.contDiff, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [abs_of_nonneg (b.nonneg)]
    exact b.le_one
  · apply b.zero_of_le_dist; rwa [dist_eq_norm]
  · apply b.one_of_mem_closedBall; rwa [Metric.mem_closedBall, dist_eq_norm]

lemma Taper.off {χ} (h : Taper T r χ) {x : Pt} (hx : r < ‖x - T.origin‖) :
    χ =ᶠ[𝓝 x] fun _ => 0 :=
  ((continuousAt_id.sub continuousAt_const).norm.eventually (lt_mem_nhds hx)).mono
    fun y hy => h.zero y hy.le

lemma Taper.on {χ} (h : Taper T r χ) {x : Pt} (hx : ‖x - T.origin‖ < r/2) :
    χ =ᶠ[𝓝 x] fun _ => 1 :=
  ((continuousAt_id.sub continuousAt_const).norm.eventually (gt_mem_nhds hx)).mono
    fun y hy => h.one y hy.le

lemma norm_from_origin (T : Ground) (x : Pt) :
    rad x ≤ 2 * ‖x - T.origin‖ := by
  simpa only [Corner.rad, X.tail_sub, Ground.origin, X.tail_cons, sub_zero]
    using rad_le (x - T.origin)

namespace Ground.Site

lemma mono (hx : T.Site r x) (h : r ≤ r') : T.Site r' x :=
  hx.imp fun _ hz => ⟨hz.1, hz.2.trans_le h⟩

lemma norm (hx : T.Site r x) : Ev (‖x - T.origin‖ < r) := by
  obtain ⟨z, hz, h⟩ := hx
  exact hz.ev ((continuousAt_id.sub continuousAt_const).norm.eventually (gt_mem_nhds h))

lemma of_cv (hx : Cv x T.origin) (hr : 0 < r) : T.Site r x :=
  ⟨_, hx, by simpa⟩

lemma of_inner (hx : Ev (‖x - T.origin‖ ≤ r)) (hr : r < r') : T.Site r' x := by
  obtain ⟨z, hz, hc⟩ := exists_cv_mem (isCompact_closedBall T.origin r)
    (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx)
  exact ⟨z, hc, lt_of_le_of_lt (by rwa [← dist_eq_norm]) hr⟩

lemma offset (hx : T.Site r x) {D : ℋ (Pt → Pt)} (hd : Ev (Offset D)) :
    T.Site (2*r) (D x) := by
  obtain ⟨z, hz, hr⟩ := hx
  obtain ⟨d, h₁, h₂⟩ := exists_between hr
  apply of_inner (r := 2*d) _ (by gcongr)
  evt [hd, (norm (show T.Site d x from ⟨z, hz, h₁⟩))] with hd h
  have hh := (hd.bounds x T.origin).1
  rw [show D T.origin = T.origin from hd.axis _] at hh
  exact hh.trans (by gcongr)

lemma next (hx : T.Site r x) (hy : Ev (nextTo k x y)) : T.Site r y := by
  have h : Ev (‖y - x‖ ≤ |π/k|) := hy.mono fun h => h.2
  have hd : K.g.Dom (y - x) ε := by weigh [h]
  exact hx.imp fun _ h => ⟨cv_like h.1 hd, h.2⟩

end Ground.Site

lemma out_of_site {δ : ℝ} (h : δ < r) (hx : ¬ T.Site r x) :
    Ev (δ < ‖x - T.origin‖) := by
  have hn : ¬ Ev (‖x - T.origin‖ ≤ δ) := fun hn => hx (.of_inner hn h)
  exact (Ev.not_iff.mpr hn).mono fun h => not_le.mp h

lemma Taper.uniform {G : Gauge} {χ} (h : Taper T r χ) (x : ℋ Pt) :
    G.Sym ⊤ χ x (fun _ => 1) 1 := by
  by_cases hx : T.Site (r+1) x
  · obtain ⟨z, hz, -⟩ := hx
    exact (CvJet.fixed (h.reg z) hz).sym.of_ordinary
  exact Gauge.Sym.zero.congr ((out_of_site (lt_add_one r) hx).mono fun hn => h.off hn)

variable (K) in
lemma Taper.sym {G : Gauge} {χ} (h : Taper T r χ) (x : ℋ Pt) :
    G.Sym ⊤ χ x (con k x) 1 :=
  (h.uniform x).cost (con_lower K x)

lemma tiny_norm {E : Type} [SeminormedAddCommGroup E] {u : ℋ E} {r : ℝ}
    (h : Cv u 0) (hr : 0 < r) : Ev (‖u‖ ≤ r) := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    h.ev (Metric.closedBall_mem_nhds 0 hr)

/-! ## Small coordinate changes -/

private lemma realize {v : Pt → Pt} (hv : Smooth v)
    (hd : ∀ x, ‖fderiv ℝ v x‖ ≤ 1/100) (ha : ∀ t, v (X.cons t 0) = 0) :
    ∃ D : Pt ≃ₜ Pt, Charted D ∧ ∀ x, D x = x + v x := by
  let c : NNReal := ⟨1/100, by norm_num⟩
  have hdiff : Differentiable ℝ v := fun x => (hv x).diff le_top
  have hl : LipschitzWith c v := lipschitzWith_of_nnnorm_fderiv_le hdiff hd
  have hb (x y : Pt) : ‖v x - v y‖ ≤ (1/100) * ‖x-y‖ := by
    simpa only [dist_eq_norm] using! hl.dist_le_mul x y
  let e := ContinuousLinearEquiv.refl ℝ Pt
  have hf : ApproximatesLinearOn (fun x => x + v x) e.toContinuousLinearMap Set.univ c := by
    intro x _ y _
    change ‖_ - (x-y)‖ ≤ _
    rw [show x + v x - (y + v y) - (x-y) = v x - v y by abel]
    exact hb x y
  have hc : c < 1 := by change (1:ℝ)/100 < 1; norm_num
  let D := hf.toHomeomorph _ (.inr (by simpa [e]))
  have hs : ContDiff ℝ ∞ D := contDiff_id.add hv.contDiff
  refine ⟨D, ⟨smooth_of hs, ?_, fun x y => ?_, fun t => ?_⟩, fun x => rfl⟩
  · let L (x : Pt) := ContinuousLinearEquiv.ofUnit (Units.add 1 (fderiv ℝ v x)
      (lt_of_le_of_lt (hd x) (by norm_num)))
    apply smooth_of
    apply D.contDiff_symm (f₀' := L) _ hs
    intro x
    exact (hasFDerivAt_id x).add (hdiff x).hasFDerivAt
  · change ‖x + v x - x - (y + v y - y)‖ ≤ _
    rw [add_sub_cancel_left, add_sub_cancel_left]
    price only [hb x y]
  · change _ + v (X.cons t 0) = _
    rw [ha, add_zero]

private lemma det_bound {D : ℋ (Pt ≃ₜ Pt)} (h : Ev (Charted D)) (x : ℋ Pt) :
    ordinary.Dom (1 : ℋ ℝ) (fderiv ℝ D (D.symm x)).det := by
  have hb : ordinary.Dom (fderiv ℝ D.symm x) 2 := by
    apply Gauge.Dom.of_le
    evt [h]
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h.offset_old.lipschitz
  obtain ⟨L, hL⟩ := (hb.trans (.const _)).exists_cv
  have hd := (hL.post ContinuousLinearMap.continuous_det.continuousAt).dom
  have he : Ev ((fderiv ℝ D (D.symm x)).det * (fderiv ℝ D.symm x).det = 1) := by
    evt [h]
    have hc := fderiv_comp x ((h.go _).diff le_top) ((h.old _).diff le_top)
    rw [show D ∘ D.symm = id from funext D.apply_symm_apply, fderiv_id] at hc
    unfold ContinuousLinearMap.det
    rw [← LinearMap.det_comp]
    change ((fderiv ℝ D (D.symm x)).comp (fderiv ℝ D.symm x)).det = 1
    rw [← hc]
    exact LinearMap.det_id
  weigh! [he, hd]

/-! ## Making the radar chart

`nudge` is the displacement to radar variables where the phases
are valid. To extend as a near-identity global diffeomorphism:

* Cut off core of radius `2/k` and near boundary of a fixed patch.
* Also restrict the radius to `≤ 2*b`. This ensures a small
  slope `O(b + α)` uniformly, even if we shrink `b` down to
  `1/k` (important: cutoff respects the conormal estimates).
* Thus get a fixed small `b` which works.
-/

private def nudge (F : Series) (y : Pt) : Pt :=
  let p := (F.phase true - signedTime true) y
  let q := (F.phase false - signedTime false) y
  ((p+q) * (1/2)) • e₀ + ((p-q) * (1/2)) • normal y

private def soften (l b : ℝ) (χ : ScalF) (F : Series) (y : Pt) :=
  (χ y * (1 - iris b y) * iris (2*l⁻¹) y) • nudge F y

/-- Interior radar identities, using angle preservation by smallness. -/
private lemma radar_point {F : Series} {D : Pt ≃ₜ Pt} (hd : Offset D)
    {y : Pt} (hr : 0 < rad y) (he : D y = y + nudge F y) :
    dir (D y) = dir y ∧ ∀ s, F.phase s y = signedTime s (D y) := by
  let p := F.phase true y - signedTime true y
  let q := F.phase false y - signedTime false y
  let a := (p+q) * (1/2)
  let b := (p-q) * (1/2)
  have e : D y = y + (a • e₀ + b • normal y) := he
  have h₀ : D y 0 = y 0 + a := by simp [e, e₀, normal_zero]
  have he₀ : X.tail e₀ = 0 := by ext; simp [X.tail, e₀]
  have hx : X.tail (D y) = (rad y + b) • dir y := by
    simp [e, he₀, normal, add_smul, rad_dir]
  have hlen : len (dir y) = 1 := dir_shell hr
  have ht : rad (D y - y) = |b| := by
    rw [Corner.rad, X.tail_sub, hx, add_smul, rad_dir, add_sub_cancel_left, len_smul, hlen,
      mul_one]
  have hb : 0 < rad y + b := by
    price only [hr, ht, hd.shift y, rad_le (D y - y)]
  have hr' : rad (D y) = rad y + b := by
    rw [Corner.rad, hx, len_smul, hlen, abs_of_pos hb, mul_one]
  constructor
  · have he := rad_dir (D y)
    rw [hr', hx] at he
    exact smul_right_injective _ hb.ne' he
  intro s
  rw [signedTime, h₀, hr']
  cases s <;>
    simp only [signedTime, poleSign, a, b, p, q, Bool.false_eq_true, ↓reduceIte] <;> price! only

private lemma soften_support {l b r : ℝ} (hl : 0 < l) (hb : 0 < b)
    {χ} (hχ : Taper T r χ) (F : Series) (y : Pt) :
    (2*l⁻¹ ≤ rad y ∧ rad y ≤ 2*b ∧ ‖y-T.origin‖ ≤ r) ∨
      (soften l b χ F =ᶠ[𝓝 y] 0) := by
  rcases lt_or_ge (rad y) (2*l⁻¹) with hy | hy
  · right
    filter_upwards [iris_shut (by positivity) hy] with z hz
    simp [soften, hz]
  rcases lt_or_ge (2*b) (rad y) with hu | hu
  · right
    filter_upwards [iris_open hb (show 101/100*b < rad y by price only [hb, hu])] with z hz
    simp [soften, hz]
  rcases lt_or_ge r ‖y-T.origin‖ with hv | hv
  · right
    filter_upwards [hχ.off hv] with z hz
    simp [soften, hz]
  exact .inl ⟨hy, hu, hv⟩

section
open scoped Est

variable (h : Prep K T g F α) (hr : ∀ y, ‖y-T.origin‖ ≤ r → T.Clean y)
  {χ} (hχ : Taper T r χ)
include h hr hχ

private lemma soft {b : ℋ ℝ} (hb : Ev (k⁻¹ ≤ b ∧ b ≤ 1)) (y : ℋ Pt) :
    Ev (CAt ⊤ (soften k b χ F) y) ∧
    ordinary.Sym ⊤ (soften k b χ F) y (con k y) ((min (rho k y) b + α) * rho k y) := by
  have hb' : Ev (0 < b) := by weigh [hb]
  rcases Ev.or_iff.mp (hb'.mono fun hb => soften_support K.pos hb hχ F y) with hy | hy
  · have he : Ev (y ∈ exterior k T.U) := by
      evt [hy]
      exact ⟨interior_subset (hr y hy.2.2).mem, by price only [K.pos, hy]⟩
    have hx : Ev (k⁻¹ ≤ rad y ∧ rad y ≤ 2) := by
      evt [hy, hb]; price only [K.pos, hy, hb]
    constructor
    · evt [he, h.spec.smooth, bulk_pos hx] with he hs hp
      have hp' (s) : CAt ⊤ (F.phase s - signedTime s) y :=
        (hs.phase s y he).sub (cAt_signed s hp)
      unfold soften
      dsimp only [nudge]
      est [hχ.reg y, iris_smooth b y, iris_smooth (2*k⁻¹) y]
    · have hi : Ev (k⁻¹ ≤ 2*k⁻¹ ∧ 2*k⁻¹ ≤ 1) :=
        Ev.and_iff.mpr ⟨by evt []; price only [K.pos], by weigh⟩
      unfold soften
      dsimp only [nudge]
      est [sym_iris (G := ordinary) hi y, sym_iris (G := ordinary) hb y,
        hχ.sym (G := ordinary) K y, h.lag he (bulk_cap hx), sym_normal (G := ordinary) hx]
      have hr : Ev (rho k y ≤ 3*b) := by
        evt [hy, hb]; unfold rho; price only [hy, hb]
      weigh [radial K y, hr, hb, h.size]
  · exact ⟨hy.mono fun hy => contDiffAt_const.congr_of_eventuallyEq hy,
      Gauge.Sym.congr (.const .zero) hy⟩

private lemma tame_soft :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      Ev (∀ y, ‖fderiv ℝ (soften k b χ F) y‖ ≤ 1/100) := by
  let p : ℋ (ℝ → Prop) := fun b => k⁻¹ ≤ b ∧ b ≤ 1 →
    ∀ y, ‖fderiv ℝ (soften k b χ F) y‖ ≤ 1/100
  have ht (b : ℋ ℝ) (cb : Cv b 0) : Ev (p b) := by
    refine Ev.imp_iff.mpr fun hb => Ev.forall_iff.mpr fun y => ?_
    have hh : ordinary.Dom (fderiv ℝ (soften k b χ F) y) (b+α) :=
      ((soft h hr hχ hb y).2.drift.fderiv_bound (l := ⊤) le_top fun i => by
        weigh [radial K y, hb, h.size, con_to_inv (G := ordinary) K y i]).val
    have ca := tiny_cv (h.sharp.trans (by weigh))
    exact tiny_norm (hh.cv_zero (by simpa using cb.add ca)) (by norm_num)
  obtain ⟨c, hc, hp⟩ := widen ht
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min hc zero_lt_one)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hb'
  refine ⟨b, hb, h₂.le, ?_⟩
  have hk : Ev (k⁻¹ ≤ b) := by weigh [hb]
  evt [hk, hp]
  exact hp b (by simpa [abs_of_pos hb]) ⟨hk, h₂.le⟩

end

private lemma radar_near {D : Pt ≃ₜ Pt} {χ} {l b : ℝ} {F : Series}
    (hχ : Taper T r χ) (ho : Offset D)
    (he : ∀ y, D y = y + soften l b χ F y) (hl : 0 < l)
    {x : Pt} (hn : ‖x - T.origin‖ < min (r/4) (b/100)) (hr : 6/l ≤ rad x) :
    ∀ᶠ y in 𝓝 x, dir (D.symm y) = dir y ∧ ∀ s, F.phase s (D.symm y) = signedTime s y := by
  have hv : 5/l < rad x := by price only [hl, hr]
  filter_upwards [(continuousAt_id.sub continuousAt_const).norm.eventually
    (gt_mem_nhds hn), near_lt_rad hv] with y hy hr'
  change ‖y - T.origin‖ < _ at hy
  obtain ⟨z, rfl⟩ := D.surjective y
  rw [D.symm_apply_apply]
  have hz := (ho.bounds z T.origin).2
  rw [show D T.origin = T.origin from ho.axis _] at hz
  have ha : 101/100 * (2*l⁻¹) ≤ rad z := by price only [hr', hl, ho.radial z]
  have h : D z = z + nudge F z := by
    rw [he, soften, hχ.one z (by price! only [hy, hz]),
      iris_zero (by price! only [hy]) (by price! only [hy, hz, norm_from_origin T z]),
      iris_one (by positivity) ha]
    simp
  have hp := radar_point ho (by price only [ha, hl]) h
  exact ⟨hp.1.symm, hp.2⟩

lemma clean_near (T : Ground) (hx : T.origin ∈ interior T.U)
    (ha : T.ax.GoodAt (tensor T.base) T.t)
    (hr : ∀ᶠ p in 𝓝 (T.ax.pos T.t),
      CAt ⊤ T.s.a p ∧ CAt ⊤ T.s.lam p ∧ CAt ⊤ T.s.f p) :
    ∀ᶠ y in 𝓝 T.origin, T.Clean y := by
  have ht : Tendsto (fun y : Pt => y 0) (𝓝 T.origin) (𝓝 T.t) :=
    (continuous_apply 0).continuousAt
  have hl : Tendsto T.ax.lab (𝓝 T.origin) (𝓝 (T.ax.pos T.t)) := by
    rw [← T.ax.lab_zero]
    exact (Axis.GoodAt.lab_reg ha).continuousAt
  filter_upwards [isOpen_interior.mem_nhds hx, ht.eventually ha.near,
      hl.eventually ha.metric, hl.eventually hr] with y hx ha hm hr
  exact ⟨hx, ha, hm, hr.1, hr.2.1, hr.2.2⟩

/-- Make the chart, including extension and estimates. -/
lemma mount (hs : Spec K T.U T.ax T.base g F (BeamEq T.s T.base))
    (hc : ∀ᶠ y in 𝓝 T.origin, T.Clean y) :
    ∃ (S : ℋ Scene) (r : ℝ), Ev (S.g = g) ∧ Panel K T S r := by
  obtain ⟨α, h⟩ := prepare hs
  obtain ⟨r, hr, hc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hc
  have clean (y) (hy : ‖y - T.origin‖ ≤ r) := hc (show y ∈ Metric.closedBall T.origin r by
    rwa [Metric.mem_closedBall, dist_eq_norm])
  obtain ⟨χ, hχ⟩ := taper T hr
  obtain ⟨b, hb, hu, hv⟩ := tame_soft h clean hχ
  have hk : Ev (k⁻¹ ≤ b ∧ b ≤ 1) := Ev.and_iff.mpr ⟨by weigh [hb], Ev.all hu⟩
  have hsoft := soft h clean hχ hk
  have hs : Ev (Smooth (soften k b χ F)) :=
    Ev.forall_iff.mpr fun y => (hsoft y).1
  have hd : Ev (∃ D : Pt ≃ₜ Pt, Charted D ∧ ∀ y, D y = y + soften k b χ F y) := by
    evt [hs, hv]
    apply realize hs hv
    intro t
    have hz : rad (X.cons t 0) = 0 := by simp [Corner.rad]
    have hi : 0 < 2*k⁻¹ := by price only [K.pos]
    rw [soften, iris_zero hi (hz.trans_le hi.le), mul_zero, zero_smul]
  obtain ⟨D, hd⟩ := Ev.exists_iff.mp hd
  let S : ℋ Scene := ⟨g, F, α, D⟩
  let r' := min (r/4) (b/100)
  have radar {x : ℋ Pt} (hx : T.Site r' x) (hr : Bright K x) :
      Ev (∀ᶠ y in 𝓝 x, dir (S.old y) = dir y ∧
        ∀ s, S.F.phase s (S.old y) = signedTime s y) := by
    evt [hd, hx.norm, hr] with hd hn hr
    exact radar_near hχ hd.1.offset hd.2 K.pos hn hr
  refine ⟨S, r', Ev.all rfl, h, by unfold r'; positivity, by unfold r'; price only [hu],
    fun y hy => clean y (by unfold r' at hy; price only [hy]),
    hd.mono (fun hd => hd.1), ?_, ?_, ?_⟩
  · intro y
    change ordinary.Sym ⊤ _ y _ ((rho k y + α) * _)
    apply ((hsoft y).2.mono (by weigh [h.size, hk, radial K y])).congr
    evt [hd]
    exact Eventually.of_forall fun z => show D z - z = _ by rw [hd.2, add_sub_cancel_left]
  · exact fun hx hr => (radar hx hr).mono fun h => h.mono fun _ hy => hy.2
  · exact fun hx hr => (radar hx hr).mono fun h => h.self_of_nhds.1

/-! ## Panel calculus

Use symbolic inversion in the conormal costs of the radar point,
so the costs on both sides are the same and there's no determinant
distortion to account for beyond the ordinary lower bound.
-/

variable {G : Gauge}

lemma fits_move {f : ℋ (Pt → Pt)} {c d : ℋ (Fin 4 → ℝ)} {r : ℋ ℝ}
    (h : G.Drift ⊤ (fun y => f y - y) x c r)
    (hd : ∀ i, G.Dom (d i) (c i)) (hn : ∀ i, Ev (d i ≠ 0))
    (hr : ∀ i, G.Dom r (d i)⁻¹) :
    G.Fits ⊤ f x c d := by
  apply Gauge.Fits.of_inv
  intro i
  have ht : G.Drift ⊤ (fun y : Pt => y i) x c (d i)⁻¹ :=
    Gauge.Drift.coord_self i (by weigh [hd i, hn i])
  simpa only [Axes.coord_pi, Pi.sub_apply, sub_add_cancel] using
    ((h.coord i).mono (hr i)).add ht

variable (K) in
lemma con_ne (x : ℋ Pt) : Ev (∀ i, con k x i ≠ 0) := by
  evt [rhoP K x] with h
  intro i; unfold con; split <;> positivity

lemma fits_con {f : ℋ (Pt → Pt)} {z : ℋ Pt}
    (h : G.Sym ⊤ (fun y => f y - y) z (con k x) (rho k x))
    (hr : G.Dom (rho k x) (rho k y)) :
    G.Fits ⊤ f z (con k x) (con k y) :=
  fits_move h.drift (con_change hr) (fun i => (con_ne K y).mono fun h => h i)
    fun i => by weigh [hr, con_lower (G := G) K y i, con_to_inv (G := G) K y i]

namespace Panel

variable (P : Panel K T S r)
include P

lemma shrink (hr' : 0 < r') (hr : r' ≤ r) : Panel K T S r' :=
  ⟨P.toPrep, hr', hr.trans P.small, fun y hy => P.clean y (by price only [hy, hr]),
    P.chart, P.shift, fun hx => P.phases (hx.mono hr), fun hx => P.dir (hx.mono hr)⟩

lemma offset : Ev (Offset S.D) := P.chart.mono fun h => h.offset
lemma offset_old : Ev (Offset S.old) := P.chart.mono fun h => h.offset_old

lemma go_fits (y : ℋ Pt) : G.Fits ⊤ S.D y (con k y) (con k (S.D y)) :=
  fits_con ((P.shift y).of_ordinary.mono (by weigh [radial K y, P.size]))
    (offset_rho K P.offset y).2.1.of_ordinary

/-- Ledger comparing old and radar scales. -/
lemma ledger (x : ℋ Pt) :
    Ev (k⁻¹ ≤ rho k x) ∧ Ev (rho k x ≤ 2) ∧ Ev (ε ^ 2 ≤ S.α) ∧ Ev (S.α ≤ ε) ∧
    ordinary.Dom (rho k (S.old x)) (rho k x) ∧
    ordinary.Dom (rho k x) (rho k (S.old x)) ∧ Ev (0 < rho k (S.old x)) := by
  obtain ⟨hu, hl, _, hp⟩ := offset_rho K P.offset_old x
  obtain ⟨a, b⟩ := Ev.and_iff.mp (radial K x)
  obtain ⟨c, d⟩ := Ev.and_iff.mp P.size
  exact ⟨a, b, c, d, hu, hl, hp⟩

lemma old_shift (x : ℋ Pt) :
    ordinary.Sym ⊤ (fun z => S.old z - z) x (con k x) ((rho k x + S.α) * rho k x) := by
  have hh := P.ledger x
  have hs : ordinary.Sym ⊤ (fun y => S.D y - y) (S.old x) (con k x)
      ((rho k x + S.α) * rho k x) :=
    ((P.shift _).cost (con_change (by weigh [hh]))).mono (by weigh [hh])
  have hd : ordinary.Fits ⊤ S.D (S.old x) (con k x) (con k x) :=
    fits_con (hs.mono (by weigh [hh])) .refl
  have hi : ordinary.Fits ⊤ S.old x (con k x) (con k x) :=
    hd.inverse_det (con_ne K x) (UCAt.of_ev (P.chart.mono fun h => h.old x))
      (Ev.all (Eventually.of_forall fun y => S.D.apply_symm_apply y)) (det_bound P.chart x)
  apply ((hs.comp hi).neg).congr
  evt []
  exact Eventually.of_forall fun y => by simp [Scene.old]

lemma old_fits (x : ℋ Pt) : G.Fits ⊤ S.old x (con k x) (con k (S.old x)) :=
  fits_con ((P.old_shift x).of_ordinary.mono (by weigh [P.ledger x])) (by weigh [P.ledger x])

lemma old_fast (x : ℋ Pt) : G.Fits ⊤ S.old x (fun _ => k) (fun _ => k) :=
  fits_move (con_refine ((P.old_shift x).of_ordinary.mono (by weigh [P.ledger x])).drift)
    (fun _ => .refl) (fun _ => by weigh) (fun _ => .refl)

lemma pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℋ (Pt → E)} {r : ℋ ℝ}
    (h : G.Sym ⊤ u (S.old x) (con k (S.old x)) r) :
    G.Sym ⊤ (u ∘ S.old) x (con k x) r :=
  h.comp (P.old_fits x)

lemma old_site (hx : T.Site r x) : T.Site (2*r) (S.old x) := hx.offset P.offset_old

lemma clean_old (hx : T.Site r x) : Ev (T.Clean (S.old x)) :=
  (P.old_site hx).norm.mono fun h => P.clean _ h

lemma interior (hx : T.Site r x) : Ev (S.old x ∈ interior T.U) :=
  (P.clean_old hx).mono fun h => h.mem

lemma mem (hx : T.Site r x) : Ev (S.old x ∈ T.U) :=
  (P.interior hx).mono fun h => interior_subset h

lemma cap (hx : T.Site r x) : Ev (rad x ≤ 2) := by
  evt [hx.norm] with h
  price only [h, P.small, norm_from_origin T x]

lemma cap_old (hx : T.Site r x) : Ev (rad (S.old x) ≤ 2) := by
  evt [(P.old_site hx).norm] with h
  price only [h, P.small, norm_from_origin T (S.old x)]

lemma radial_old (hx : T.Site r x) :
    ordinary.Dom (rad (S.old x)) (rho k (S.old x)) :=
  rad_over₂ K (P.cap_old hx)

lemma lit (hx : T.Site r x) (hb : Bright K x) :
    Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2) := by
  evt [hb, P.cap hx] with hb hu
  price only [hb, hu, K.pos]

lemma exterior_old (hx : T.Site r x) (hb : Bright K x) : Ev (S.old x ∈ exterior k T.U) := by
  evt [hb, P.offset_old, P.mem hx] with hb ho hm
  exact ⟨hm, by price only [hb, ho.radial x, K.pos]⟩

lemma core_old (hx : T.Site r x) (hb : ¬ Bright K x) : Ev (S.old x ∈ core k T.U) := by
  unfold Bright at hb
  evt [Ev.not_iff.mpr hb, P.offset_old, P.mem hx] with hb ho hm
  exact ⟨hm, by price only [hb, ho.radial x, K.pos]⟩

lemma lit_old (hx : T.Site r x) (hb : Bright K x) :
    Ev (k⁻¹ ≤ rad (S.old x) ∧ rad (S.old x) ≤ 2) :=
  ((P.exterior_old hx hb).mono fun h => h.2.le).and (P.cap_old hx)

lemma cv_alpha : Cv S.α 0 := tiny_cv (P.sharp.trans (by weigh))

end Panel

lemma next_bright (h : Ev (nextTo k x y)) : Bright K x ↔ Bright K y := by
  unfold Bright
  rw [← Ev.iff_iff]
  evt [next_rad h] with h
  rw [h]

lemma dark (h : ¬ Bright K x) : Ev (k⁻¹ ≤ rho k x ∧ rho k x ≤ 7*k⁻¹) := by
  unfold Bright at h
  evt [Ev.not_iff.mpr h] with h
  exact ⟨rho_min _, by unfold rho; price only [h]⟩

/-! ## The fast metric -/

/-- Oscillatory metric perturbation in radar variables. -/
def Scene.spark (S : Scene) (T : Ground) : TenF :=
  flash T.ax S.g S.F ∘ S.old

/-- Leading amplitude, including inverse radius, in radar variables. -/
def Scene.A (S : Scene) (s : Bool) : CTenF :=
  S.F.radiation s ∘ S.old

namespace Panel

variable (P : Panel K T S r)
include P

private lemma signal_lit (hx : T.Site r x) (hb : Bright K x) :
    Signal K (S.spark T) x (ε * k⁻¹ / rho k x) := by
  let f : ℋ (Bool → ℤ → CTenF) := fun s j y =>
    tone k j (signedTime s) y • (packet k S.F s j ∘ S.old) y
  let u : ℋ CTenF := fun y => ∑ s, ∑ j ∈ S.F.modes, f s j y
  have hu : Signal K u x (ε * k⁻¹ / rho k x) := by
    unfold u
    apply Signal.bool
    intro s
    apply Signal.hsum P.spec.card_bound
    intro j hj
    apply (RadialPhase.signed s (P.lit hx hb)).signal (P.cap hx) (P.spec.freq_bound hj)
    intro y hy
    have hx' := hx.next hy
    have he := P.exterior_old hx' ((next_bright hy).mp hb)
    have hr := P.radial_old hx'
    constructor
    · apply ((P.pull (P.spec.packet_bound he hr s hj)).cost (next_con hy)).mono
      weigh [P.ledger y, next_rho hy]
    · intro h
      apply ((P.pull (P.spec.packet_even he hr s hj h)).cost (next_con hy)).mono
      weigh [P.ledger y, next_rho hy]
  have eq (y : ℋ Pt) (hy : Ev (nextTo k x y)) :
      Ev (S.spark T =ᶠ[𝓝 y] fun z => realPart (u z)) := by
    have h := hx.next hy
    have b := (next_bright hy).mp hb
    evt [P.phases h b,
      P.spec.flash_exterior (P.interior h) (P.exterior_old h b)] with hp he
    filter_upwards [hp, S.continuous_old.continuousAt.eventually he] with z hp he
    change flash _ _ _ (S.old z) = _ at he ⊢
    rw [he]
    simp only [tone, hp, u, f, Function.comp_apply]
  exact hu.real.congr (eq x (next_here _ _)) (eq _ (next_back _ _))

/-- Fast metric with parity and angular estimates. In the exterior
the packet phases are precisely radial; even in the core one can
arrange to use a radial phase. -/
lemma signal (hx : T.Site r x) : Signal K (S.spark T) x (ε * k⁻¹ / rho k x) := by
  by_cases hb : Bright K x
  · exact P.signal_lit hx hb
  -- In the dark zone absorb the small time coordinate correction into amplitudes.
  let lag : ℋ ScalF := fun y => S.old y 0 - y 0
  let A : ℋ (ℤ → CTenF) := fun j y => tone k j lag y • S.F.coreAmp j (S.old y)
  let u : ℋ CTenF := fun y => ∑ j ∈ S.F.modes, tone k j (fun z => z 0) y • A j y
  have hu : Signal K u x (ε * k⁻¹ / rho k x) := by
    unfold u
    apply Signal.hsum P.spec.card_bound
    intro j hj
    apply (RadialPhase.time K x).signal (P.cap hx) (P.spec.freq_bound hj)
    intro y hy
    have b := mt (next_bright hy).mpr hb
    have hc := P.core_old (hx.next hy) b
    have ha := P.pull ((P.spec.core_fast j _ hj hc).cost (cost_in hc))
    have ht : K.g.Sym ⊤ (tone k j lag) y (con k y) 1 := by
      apply tone_bound _ (P.spec.freq_bound hj)
      apply ((P.old_shift y).of_ordinary.apply 0).drift.mono
      weigh [P.ledger y, dark b]
    have h := (ht.smul ha).cost (next_con hy)
    exact ⟨h.mono (by weigh [parity_up (G := K.g) K j, dark hb]),
      fun he => h.mono (by weigh [parity_even K he, dark hb])⟩
  have eq (y : ℋ Pt) (hy : Ev (nextTo k x y)) :
      Ev (S.spark T =ᶠ[𝓝 y] fun z => realPart (u z)) := by
    have h := hx.next hy
    evt [P.spec.flash_core (P.interior h)
      (P.core_old h (mt (next_bright hy).mpr hb))] with he
    filter_upwards [S.continuous_old.continuousAt.eventually he] with z he
    change flash _ _ _ (S.old z) = _
    rw [he]
    simp only [tone, u, A, lag, smul_smul, ← cis_add, ← mul_add, add_sub_cancel]
  exact hu.real.congr (eq x (next_here _ _)) (eq _ (next_back _ _))

lemma amp (hx : T.Site r x) (hb : Bright K x) (s) :
    K.g.Sym ⊤ (S.A s) x (con k x) (rho k x)⁻¹ := by
  have he := P.exterior_old hx hb
  have hy := P.lit_old hx hb
  exact (P.pull ((sym_inv_rad hy).smul (P.spec.con_A he s))).mono (by weigh [P.ledger x])

/-- Jets of fast metric to leading order: plane-jet oscillations
from each of the two amplitudes. -/
lemma rays_approx (hx : T.Site r x) (hb : Bright K x) :
    K.g.Dom (jet k (S.spark T) x - rays k S.A x)
      (ε * k⁻¹ / rho k x * err k x) := by
  apply pattern_error (P.lit hx hb) (P.amp hx hb)
  have h := monody_error P.spec (P.interior hx) (P.exterior_old hx hb) (P.radial_old hx)
  apply ((h.comp (P.old_fast x)).mono (by weigh [P.ledger x])).congr
  evt [P.phases hx hb] with hp
  filter_upwards [hp] with y hp
  simp only [Function.comp_apply, Pi.sub_apply, monody, carrier, hp, pattern, Scene.A, Scene.spark]

end Panel

variable (K) in
lemma cv_rho (hx : Cv x T.origin) : Cv (rho k x) 0 := by
  have hr : Cv (min 1 (rad x)) 0 := by
    simpa [Ground.origin, Corner.rad] using
      (hx.post ((continuous_const (y := (1:ℝ))).min rad_cont).continuousAt)
  have hk : Cv k⁻¹ 0 := tiny_cv (K := K) (by weigh)
  simpa [rho] using hr.add hk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
