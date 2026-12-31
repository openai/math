module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep.GlobalPClosedOutside
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFWeight
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEquivariance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntFieldDom

/-!
# Cutting and pasting on one seam: estimates for simultaneous preparation

Continues `Outside`. One view of the gluing in the center chart on the
closed manifold (the exterior) and a second on the model end (the
interior). The seam links the two. Use interior, exterior and seam
units for lengths, with fields scaled accordingly.

* Weighted pair calculus for the semilinear constraint formulation (HK).
* `EndData`: interior background, equation, estimates.
* `Knobs`: parameters for scale, insertion formulas, error estimates.

Continued in `PrepAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep

set_option autoImplicit false
open Filter Topology
open scoped Accelerate FastAdditive

-- Shortcut the search for finite dimensionality in normed spaces.

attribute [local instance 2100] Module.Finite.self Module.Finite.prod Module.Finite.pi
  ContinuousLinearMap.instModuleFinite

open Set Global Global.HK

/-!
## Two-point calculus on the model end

Wrap weighted bounds for pairs with separate value and difference rates; apply to
the normalized jet remainders in the semilinear constraints.
-/

section Estimates

open AFWeight
open scoped ContDiff

variable {τ a b : ℋ ℝ}

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {m : Mode} {j k : ℕ} {d d' : ℝ}

abbrev ws (m : Mode) (j : ℕ) (d : ℝ) : RawSpace (X 3 → E) :=
  space m j d E

namespace Bound

variable {f : ℋ (Bool → X 3 → E)} {g : ℋ (Bool → X 3 → F)}

lemma wmono (hf : Bound τ (ws m j d) a f) (hk : k ≤ j) (hd : d ≤ d') :
    Bound τ (ws m k d') a f :=
  ⟨fun c => (hf.bd c).wmono hk hd, hf.diff.wmono hk hd⟩

lemma wsup (hf : Bound τ (ws m j d) a f) :
    Bound τ (ws .sup j d) a f :=
  ⟨fun c => (hf.bd c).wsup, hf.diff.wsup⟩

lemma wzero (hf : Bound τ (ws m j d) a f) (hd : d ≤ 0) :
    Bound τ (ws .sup j 0) a f :=
  hf.wsup.wmono le_rfl hd

lemma wlocal (hf : Bound τ (ws m j d) a f) {U} (hu : Region U) :
    Bound τ (sob j U) a f :=
  hres ⟨fun c => (hf.bd c).wlocal hu.compact, hf.diff.wlocal hu.compact⟩ subset_closure

lemma wclm (hf : Bound τ (ws m j d) a f) (L : E →L[ℝ] F) :
    Bound τ (ws m j d) a (fun c x => L (f c x)) :=
  ⟨fun c => (hf.bd c).wclm L,
    (hf.diff.wclm L).congr (.all (funext fun _ => map_sub L _ _))⟩

lemma wpair (hf : Bound τ (ws m j d) a f) (hg : Bound τ (ws m j d) a g) :
    Bound τ (ws m j d) a (fun c x => (f c x, g c x)) :=
  ⟨fun c => (hf.bd c).wpair (hg.bd c), hf.diff.wpair hg.diff⟩

lemma wpi {α : Type} [Fintype α] {v : ℋ (Bool → α → X 3 → E)}
    (hv : ∀ p, Bound τ (ws m j d) a (fun c => v c p)) :
    Bound τ (ws m j d) a (fun c x p => v c p x) :=
  ⟨fun c => .wpi fun p => (hv p).bd c, .wpi fun p => (hv p).diff⟩

lemma wbil (hf : Bound τ (ws m j d) a f) (hg : Bound τ (ws .sup j d') b g)
    (hj : 12 ≤ j) (L : E →L[ℝ] F →L[ℝ] G) :
    Bound τ (ws m j (d+d')) (a*b) (fun c x => L (f c x) (g c x)) :=
  hf.hbilinear hg L fun h h' => h.wbil h' hj L

open ContinuousLinearMap

lemma wapp {L : ℋ (Bool → X 3 → E →L[ℝ] F)}
    (hf : Bound τ (ws m j d) a f) (hL : Bound τ (ws .sup j 0) b L)
    (hj : 12 ≤ j) :
    Bound τ (ws m j d) (a*b) (fun c x => L c x (f c x)) := by
  simpa only [add_zero] using! hf.wbil hL hj (apply ℝ F)

lemma wcomp (hf : Bound τ (ws .sup j 0) 1 f) (hj : 12 ≤ j) {q : E → F}
    (hq : ContDiff ℝ ∞ q) :
    Bound τ (ws .sup j 0) 1 (fun c x => q (f c x)) := by
  refine ⟨fun c => (hf.bd c).wcomp hj hq, ?_⟩
  have hv := hf.bd true
  have hw := hf.bd false
  have hsl := (hw.wpair (hv.sub hw)).wcomp hj (slope_smooth hq)
  have h := hf.diff.wbil hsl hj (apply ℝ F)
  rw [add_zero] at h
  exact (h.congr_right (Ev.all (mul_one _))).congr
    (Ev.all (funext fun _ => slope_sub hq _ _))

variable {g h : ℋ (Bool → X 3 → E)}

lemma winc (hf : Bound τ (ws .sup j 0) 1 f) (hj : 12 ≤ j) {q : E → F}
    (hq : ContDiff ℝ ∞ q)
    (hh : Bound τ (ws .sup j 0) a h) (ha : ordinary.Dom a 1) :
    Bound τ (ws .sup j 0) a (fun c x => q (f c x + h c x) - q (f c x)) := by
  have hv := hh.wapp ((hf.wpair (hh.trans ha)).wcomp hj (slope_smooth hq)) hj
  exact hv.right.congr fun _ => .all (funext fun _ => slope_apply hq _ _)

lemma wtaylor (hf : Bound τ (ws .sup j 0) 1 f) (hj : 12 ≤ j) {q : E → F}
    (hq : ContDiff ℝ ∞ q) (hd : d ≤ 0)
    (hh : Bound τ (ws m j d) a h) (ha : ordinary.Dom a 1) :
    Bound τ (ws m j d) (a*a) (fun c x =>
      q (f c x + h c x) - q (f c x) - fderiv ℝ q (f c x) (h c x)) := by
  have hsl := (hf.wclm (inl ℝ E E)).winc hj (slope_smooth hq)
    ((hh.wzero hd).wclm (inr ℝ E E)) ha
  refine (hh.wapp hsl hj).congr (fun c => .all <| funext fun x => ?_)
  simp [slopeMap_zero, slope_apply hq]

lemma wmix (hf : Bound τ (ws .sup j 0) 1 f) (hj : 12 ≤ j) {q : E → F}
    (hq : ContDiff ℝ ∞ q) (hd : d ≤ 0)
    (hg : Bound τ (ws m j d) 1 g)
    (hh : Bound τ (ws .sup j 0) a h) (ha : ordinary.Dom a 1) :
    Bound τ (ws m j d) a (fun c x =>
      (q (f c x + h c x + g c x) - q (f c x + h c x)) -
      (q (f c x + g c x) - q (f c x))) := by
  have hsl := (hf.wpair (hg.wzero hd)).winc hj (slope_smooth hq)
    (hh.wclm (inl ℝ E E)) ha
  have hv := hg.wapp hsl hj
  refine hv.left.congr (fun c => .all <| funext fun x => ?_)
  simp [slope_apply hq]

end Bound

def br (x : X 3) : ℝ := Real.sqrt (1 + len x ^ 2)

lemma br_one (x : X 3) : 1 ≤ br x :=
  (Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith)

lemma br_pos (x : X 3) : 0 < br x := zero_lt_one.trans_le (br_one x)

namespace Bound

variable {f : ℋ (Bool → X 3 → E)}

lemma wbr (hf : Bound τ (ws m j d) a f) (hj : 12 ≤ j) (e : ℝ) :
    Bound τ (ws m j (d+e)) a (fun c x => br x ^ e • f c x) := by
  have h := hf.wbil (.const (RDom.wbracket j e)) hj (ContinuousLinearMap.lsmul ℝ ℝ).flip
  exact h.right

end Bound

lemma ws_local {f : X 3 → E} (hf : (ws m j d).Has f) {U} (hu : Region U) : (sob j U).Has f := by
  have h := ((RDom.const hf).wlocal hu.compact).has_std
  exact (sob_restrict ((sob ..).bd_size h) subset_closure).has

lemma ws_diff {f : X 3 → E} (hf : (ws m j d).Has f) (hj : 3 ≤ j) (x : X 3) :
    DifferentiableAt ℝ f x := by
  have hu := Region.ball x zero_lt_one
  exact ((hu.alg hj).C₁ (ws_local hf hu) x (Metric.mem_ball_self zero_lt_one)).diff1

lemma Bound.wpd {f : ℋ (Bool → X 3 → E)} (hf : Bound τ (ws m j d) a f)
    (hj : 8 ≤ j) (p : Fin 3) :
    Bound τ (ws m (j-1) (d-1)) a (fun c => pd p (f c)) :=
  ⟨fun c => (hf.bd c).wpder hj p, (hf.diff.wpder hj p).congr <|
    ((hf.bd true).has.and (hf.bd false).has).mono fun h => funext fun _ => pd_sub p
      (ws_diff h.1 (by omega) _) (ws_diff h.2 (by omega) _)⟩

lemma Bound.wsmall {f : ℋ (Bool → X 3 → E)} (hf : Bound τ (ws m j d) a f)
    (hj : 6 ≤ j) (hd : d ≤ 0) (ha : Cv a 0) {ε : ℝ} (he : 0 < ε) (c : Bool) :
    Ev (∀ x, ‖f c x‖ ≤ ε) := by
  refine Ev.forall_iff.mpr fun x => ?_
  have h := ((hf.wzero hd).bd c).weval hj x
  simp only [Real.rpow_zero, mul_one] at h
  exact (h.cv_zero ha).norm.eventually (ge_mem_nhds (by rwa [norm_zero]))

lemma ws_decay {f : X 3 → E} (hf : (ws m j d).Has f) (hj : 6 ≤ j) (hd : d < 0) :
    Tendsto f (cocompact _) (𝓝 0) := by
  have hb : Tendsto br (cocompact _) atTop := by
    refine tendsto_atTop_mono (fun x => (norm_le_len x).trans ?_) tendsto_norm_cocompact_atTop
    unfold br
    exact Real.le_sqrt_of_sq_le (by linarith)
  have ht : Tendsto (fun x => br x ^ d) (cocompact _) (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr hd)).comp hb
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop] at ht ⊢
  refine tendsto_of_follows fun x hx => ((RDom.const hf).weval hj x).cv_zero ?_
  simp only [one_mul]
  exact ht.comp hx

/-! ### Normalized jet

Measured in annulus units, the jet of a decaying field has that same decay. We
implement this directly on the model end using the radial bracket as length scale;
both the nonlinearity and its derivative are homogeneous for this normalization.
-/

lemma nu_res (r : ℝ) (z : Jet) : nu 0 (z.1, r • z.2) = r ^ 2 • nu 0 z := by
  simpa only [mul_zero] using! N_dilate 0 r z.1 z.2

def nj (v : Fields) (x : X 3) : Jet := ((valJet v x).1, br x • (valJet v x).2)

lemma nu_nj (v : Fields) (x) :
    nu 0 (nj v x) = br x ^ 2 • nu 0 (valJet v x) :=
  nu_res ..

lemma dnu_nj (v w : Fields) (x) :
    fderiv ℝ (nu 0) (nj v x) (nj w x) =
    br x ^ 2 • fderiv ℝ (nu 0) (valJet v x) (valJet w x) :=
  fderiv_rescale_snd (br_pos x).ne' (Eventually.of_forall (nu_res _)) _

section

variable {v w e : Fields} {x : X 3} {q : Jet → Y}

lemma RegAt.njadd (hv : RegAt v x) (hw : RegAt w x) :
    nj (v+w) x = nj v x + nj w x := by
  unfold nj
  rewrite [hv.jadd hw, Prod.fst_add, Prod.snd_add, smul_add]
  rfl

lemma ntaylor (hv : RegAt v x) (hw : RegAt w x)
    (h1 : q =ᶠ[𝓝 (nj v x)] nu 0) (h2 : q =ᶠ[𝓝 (nj (v+w) x)] nu 0) :
    q (nj v x + nj w x) - q (nj v x) - fderiv ℝ q (nj v x) (nj w x) =
      br x ^ 2 • (phi 0 (v+w) x - phi 0 v x - dphi 0 v w x) := by
  rw [←hv.njadd hw, h1.self_of_nhds, h2.self_of_nhds, h1.fderiv_eq, nu_nj, nu_nj,
    dnu_nj, hv.taylor hw, smul_sub, smul_sub]

lemma nmix (hv : RegAt v x) (hw : RegAt w x) (he : RegAt e x)
    (h1 : q =ᶠ[𝓝 (nj v x)] nu 0) (h2 : q =ᶠ[𝓝 (nj (v+w) x)] nu 0)
    (h3 : q =ᶠ[𝓝 (nj (v+e) x)] nu 0)
    (h4 : q =ᶠ[𝓝 (nj (v+e+w) x)] nu 0) :
    (q (nj v x + nj e x + nj w x) - q (nj v x + nj e x)) -
      (q (nj v x + nj w x) - q (nj v x)) =
      br x ^ 2 • ((phi 0 (v+e+w) x - phi 0 (v+e) x) - (phi 0 (v+w) x - phi 0 v x)) := by
  rw [←hv.njadd he, ←(hv.add he).njadd hw, ←hv.njadd hw,
    h1.self_of_nhds, h2.self_of_nhds, h3.self_of_nhds, h4.self_of_nhds]
  simp only [nu_nj, ←smul_sub, phi_nu]
  congr 1
  rw [(hv.add he).Ladd hw, hv.Ladd hw]
  abel

end

abbrev wx (m : Mode) (j : ℕ) (d : ℝ) : RawSpace Fields :=
  (ws m j d).prod (ws m (j-1) (d-1))

lemma wx_reg {v} (hv : (wx m j d).Has v) (hj : 5 ≤ j) (x : X 3) : RegAt v x := by
  have hu := Region.ball x zero_lt_one
  exact (hu.high hj).reg ⟨ws_local hv.1 hu, ws_local hv.2 hu⟩ (Metric.mem_ball_self zero_lt_one)

lemma wx_flat (j) : (wx .sup j 0).Has flat :=
  ⟨(RDom.wconst (Gauge.Dom.const _) j).has_std, (ws ..).zero⟩

namespace Bound

variable {v w e : ℋ (Bool → Fields)}

lemma wxlocal (hv : Bound τ (wx m j d) a v) {U} (hu : Region U) :
    Bound τ (coordX j U) a v :=
  (hv.fst.wlocal hu).prod (hv.snd.wlocal hu)

lemma wxreg (hv : Bound τ (wx m j d) a v) (hj : 5 ≤ j) :
    ∀ c, Ev (∀ x, RegAt (v c) x) :=
  fun c => (hv.bd c).has.mono fun hi => wx_reg hi hj

lemma wxzero (hv : Bound τ (wx m j d) a v) (hd : d ≤ 0) :
    Bound τ (wx .sup j 0) a v :=
  (hv.fst.wzero hd).prod (hv.snd.wsup.wmono le_rfl (sub_le_sub hd le_rfl))

lemma wxjet (hv : Bound τ (wx m j d) a v) (hj : 13 ≤ j) :
    Bound τ (ws m (j-1) d) a (fun c => nj (v c)) := by
  have hjet : Bound τ (ws m (j-1) (d-1)) a (fun c => jet (v c)) :=
    (wpi (hv.fst.wpd (by omega))).wpair hv.snd
  have h := hjet.wbr (by omega) 1
  simp only [Real.rpow_one, sub_add_cancel] at h
  exact (hv.fst.wmono (Nat.sub_le ..) le_rfl).wpair h

lemma wunbr {f : ℋ (Bool → X 3 → E)}
    (hf : Bound τ (ws m j d) a (fun c x => br x ^ 2 • f c x)) (hj : 12 ≤ j) :
    Bound τ (ws m j (d-2)) a f := by
  refine (hf.wbr hj (-2)).congr (fun c => .all <| funext fun x => ?_)
  rw [Real.rpow_neg (br_pos x).le, Real.rpow_two, inv_smul_smul₀ (pow_ne_zero _ (br_pos x).ne')]

lemma wxtaylor (hv : Bound τ (wx .sup j 0) 1 v) (hj : 13 ≤ j) (hd : d ≤ 0)
    (hw : Bound τ (wx m j d) a w) (hlen : ordinary.Dom a 1)
    {g} (hg : 0 < g)
    (hs : ∀ c, Ev (Gap g univ (v c) ∧ Gap g univ (v c + w c))) :
    Bound τ (ws m (j-1) (d-2)) (a*a) (fun c =>
      phi 0 (v c + w c) - phi 0 (v c) - dphi 0 (v c) (w c)) := by
  obtain ⟨q, hq, he⟩ := nu_cut 0 hg
  have hj' : 5 ≤ j := by omega
  refine wunbr
    (((hv.wxjet hj).wtaylor (by omega) hq hd (hw.wxjet hj) hlen).congr ?_) (by omega)
  intro c
  evt [hv.wxreg hj' c, hw.wxreg hj' c, hs c] with h1 h2 h
  funext x
  exact ntaylor (h1 x) (h2 x) (he _ (h.1 x trivial)) (he _ (h.2 x trivial))

lemma wxmix (hv : Bound τ (wx .sup j 0) 1 v) (hj : 13 ≤ j) (hd : d ≤ 0)
    (hw : Bound τ (wx m j d) 1 w) (he : Bound τ (wx .sup j 0) a e)
    (hlen : ordinary.Dom a 1)
    {g} (hg : 0 < g)
    (hs : ∀ c, Ev (Gap g univ (v c) ∧ Gap g univ (v c + w c) ∧
      Gap g univ (v c + e c) ∧ Gap g univ (v c + e c + w c))) :
    Bound τ (ws m (j-1) (d-2)) a (fun c =>
      (phi 0 (v c + e c + w c) - phi 0 (v c + e c)) -
      (phi 0 (v c + w c) - phi 0 (v c))) := by
  obtain ⟨q, hq, hq'⟩ := nu_cut 0 hg
  have hj' : 5 ≤ j := by omega
  refine wunbr
    (((hv.wxjet hj).wmix (by omega) hq hd (hw.wxjet hj) (he.wxjet hj) hlen).congr ?_) (by omega)
  intro c
  evt [hv.wxreg hj' c, hw.wxreg hj' c, he.wxreg hj' c, hs c] with h1 h2 h3 h
  funext x
  obtain ⟨h4, h5, h6, h7⟩ := h
  exact nmix (h1 x) (h2 x) (h3 x)
    (hq' _ (h4 x trivial)) (hq' _ (h5 x trivial)) (hq' _ (h6 x trivial)) (hq' _ (h7 x trivial))

end Bound

/-! ### Zoom and spread

Zoom a decaying perturbation onto a fixed annulus. Conversely, spread a perturbation
supported in a fixed ball to a large ball of the end with uniform weighted control.
-/

lemma Bound.wzoom {f : ℋ (Bool → X 3 → E)} (hf : Bound τ (ws m j d) 1 f)
    {R : ℋ ℝ} (hR : Ev (1 ≤ R))
    {U} (hu : Region U) (h0 : 0 ∉ closure U) :
    Bound τ (sob j U) (R ^ d) (fun c x => f c (R • x)) := by
  refine left (hres ⟨fun c => (hf.bd c).wzoom hR hu.compact h0, ?_⟩ subset_closure)
  exact (hf.diff.wzoom hR hu.compact h0).congr_right (.all (mul_right_comm ..))

lemma Bound.wxzoom {v} (hv : Bound τ (wx m j d) 1 v)
    {R : ℋ ℝ} (hR : Ev (1 ≤ R))
    {U} (hu : Region U) (h0 : 0 ∉ closure U) :
    Bound τ (coordX j U) (R ^ d) (fun c => dilate (R) (v c)) := by
  refine (hv.fst.wzoom hR hu h0).prod (((hv.snd.wzoom hR hu h0).smul R).rate ?_)
  evt [hR]
  have hp := zero_lt_one.trans_le hR
  rw [Real.rpow_sub hp, Real.rpow_one, mul_div_cancel₀ _ hp.ne']

private lemma rin (k : ℕ) : zone k ⊆ Metric.ball 0 2 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  refine (norm_le_len x).trans_lt ?_
  cases k with
  | zero => exact hx
  | succ => exact hx.2

private lemma rout {k : ℕ} {s : ℝ} (hs : s ≤ 1) (hu : 6 < radius k * s)
    {x} (hx : x ∈ zone k) : 3 ≤ len ((radius k * s) • x) := by
  have hl : 1/2 < len x := by
    cases k with
    | zero =>
      change 6 < 1*s at hu
      linarith only [hu, hs]
    | succ => exact hx.1
  rw [len_smul, abs_of_pos (show 0 < radius k * s by linarith only [hu])]
  nlinarith only [hl, hu]

lemma spread {p : ℝ} (hp : 0 ≤ p) (hj : 5 ≤ j)
    {s : ℋ ℝ} (hs : Ev (0 < s ∧ s ≤ 1))
    {f : ℋ (X 3 → E)} (hf : RDom (sob j (Metric.ball 0 16)) f a)
    (hfz : Ev (∀ x, 3 ≤ len x → f x = 0)) :
    RDom (ws .sup j (-p)) (fun x => s ^ p • f (s • x)) a := by
  refine RDom.wsup_of fun k => ?_
  have hk (k) : 0 < radius k := by cases k <;> simp [radius, pow_pos]
  let u : ℋ ℝ := radius k * s
  have hu : Ev (0 ≤ u) := hs.mono fun h => mul_nonneg (hk k).le h.1.le
  suffices h : RDom (sob j (zone k)) (u ^ p • (fun x => f (u • x))) a by
    refine h.congr (hs.mono fun h => funext fun x => ?_)
    simp [u, piece, Real.mul_rpow (hk k).le h.1.le, smul_smul, mul_comm s]
  rcases Ev.or_iff.mp (.all (le_or_gt u 6)) with hi | hi
  · have hc : ordinary.Dom (u ^ p) 1 := by
      refine (Gauge.Dom.of_le ?_).trans (.const (6 ^ p))
      evt [hu, hi]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hu p)]
      exact (Real.rpow_le_rpow hu hi hp).trans (le_abs_self _)
    refine ((shrink (by norm_num) (by norm_num) hj ?_ hf).hMono
      (.all fun hx => rin k hx)).smul_one hc
    evt [hu, hi]
    exact ⟨hu, by linarith only [hi]⟩
  · refine RDom.zero.hEq ?_
    evt [hi, hs, hfz]
    exact fun x hx => by rw [Pi.zero_apply, Pi.smul_apply, hfz _ (rout hs.2 hi hx), smul_zero]

lemma Bound.wspread {p : ℝ} {f : ℋ (Bool → X 3 → E)}
    (hf : Bound τ (sob j (Metric.ball 0 16)) a f)
    (hj : 5 ≤ j) (hp : 0 ≤ p)
    (hz : ∀ c, Ev (∀ x, 3 ≤ len x → f c x = 0))
    {s : ℋ ℝ} (hs : Ev (0 < s ∧ s ≤ 1)) :
    Bound τ (ws .sup j (-p)) a (fun c x => s ^ p • f c (s • x)) := by
  refine ⟨fun c => spread hp hj hs (hf.bd c) (hz c), ?_⟩
  refine (spread hp hj hs hf.diff ?_).congr (.all (funext fun _ => smul_sub ..))
  evt [hz true, hz false] with h₁ h₂
  exact fun _ hx => by rw [Pi.sub_apply, h₁ _ hx, h₂ _ hx, sub_self]

lemma Bound.wxspread {v}
    (hv : Bound τ (coordX j (Metric.ball 0 16)) a v)
    (hj : 6 ≤ j)
    (hz : ∀ c, Ev (∀ x, 3 ≤ len x → val x (v c) = 0))
    {s : ℋ ℝ} (hs : Ev (0 < s ∧ s ≤ 1)) :
    Bound τ (wx .sup j 0) a (fun c => dilate s (v c)) := by
  have h := hv.fst.wspread (by omega) (le_refl 0)
    (fun c => (hz c).mono fun hi x hx => congrArg Prod.fst (hi x hx)) hs
  have k := hv.snd.wspread (by omega) zero_le_one
    (fun c => (hz c).mono fun hi x hx => congrArg Prod.snd (hi x hx)) hs
  simpa only [wx, neg_zero, Real.rpow_zero, Real.rpow_one, one_smul, zero_sub] using! h.prod k

end Estimates

/-!
## One interior end

Interior equation, safety and matching. The small exterior field on this end
is treated here as a parameter.
-/

section Inner

open AFWeight

abbrev halfDecay : ℝ := -1/2

abbrev inside (j : ℕ) := sym (wx .l2 j halfDecay)

abbrev target (j : ℕ) : RawSpace (X 3 → Y) := ws .l2 (j-2) (halfDecay-2)

abbrev slow (j : ℕ) := wx .sup j 0

lemma weak_x (j : ℕ) : weakData j = wx .l2 j halfDecay := by
  unfold weakData wx
  rw [show (-3/2 : ℝ) = halfDecay-1 by norm_num [halfDecay]]

lemma weak_y (j : ℕ) : weakSource j = target j := by
  unfold weakSource
  rw [show (-5/2 : ℝ) = halfDecay-2 by norm_num [halfDecay]]

variable {j : ℕ}

lemma target_complete (hj : 8 ≤ j) : (target j).Complete :=
  AFWeight.complete (by omega)

lemma target_sep (j : ℕ) : (target j).Sep := inferInstance

/-- Smooth interior background with right inverse. -/
structure EndData where
  v : Fields
  mem (j : ℕ) : (inside j).Has (v-flat)
  pos : ∀ x, (v.1 x).PosDef
  exact_ : phi 0 v = 0
  inv : WeakRI v

namespace EndData
open ClosedPrep.Extensions

variable (B : EndData)

def D (p : Fields) := dphi 0 B.v p
def solver (y : X 3 → Y) : Fields := B.inv.sol y

lemma D_zero : B.D 0 = 0 := funext fun _ => dphi_zero ..

lemma bound (hj : 22 ≤ j) : ∃ K > 0, ∀ y, (target j).Has y →
    (inside j).Bd (K * (target j).size y) (B.solver y) := by
  rw [←weak_y]
  obtain ⟨K, hK, h⟩ := B.inv.bound j hj
  rw [weak_x] at h
  exact ⟨K, hK, fun y hy => ⟨⟨(h y hy).has, ⟨fun x => (B.inv.symmetric hj hy x).1,
    fun x => (B.inv.symmetric hj hy x).2⟩⟩, (h y hy).le⟩⟩

lemma ri (hj : 22 ≤ j) : ∃ K, RightInv inside target j K B.D B.solver := by
  obtain ⟨K, hK, h⟩ := B.bound hj
  refine ⟨K, hK, map_zero _, ⟨hK.le, fun _ hy => hy, fun _ hy => (h _ hy).has, ?_⟩, ?_, ?_⟩
  · intro y hy z hz
    unfold solver
    rw [← map_sub]
    exact (h _ ((target j).sub hy hz)).le
  · intro p hp y hy
    have he : dphi 0 B.v (B.solver y) = y := B.inv.solves hj (by rwa [weak_y])
    funext x
    have h1 := wx_reg hp.1 (by omega) x
    have h2 := wx_reg (h y hy).has.1 (by omega) x
    unfold D
    rw [dphi_add _ _ h1.H h1.K h2.H h2.K, he]
    rfl
  · intro k hk y hy
    obtain ⟨_, _, h'⟩ := B.bound (hj.trans hk)
    exact (h' y hy).has

/-- Interior perturbation of flat, including the reference tail. -/
def part (p : Fields) : Fields := B.v - flat + p

lemma enter (p : Fields) : flat + B.part p = B.v + p := by unfold part; abel

lemma part_sym {p} (hp : Sym p) : Sym (B.part p) := (B.mem 0).2.add hp

lemma local_mem (j : ℕ) {U} (hu : Region U) : (coordX j U).Has B.v :=
  has_of_sub (hu.flat_mem j) ⟨ws_local (B.mem j).1.1 hu, ws_local (B.mem j).1.2 hu⟩

lemma continuous : Continuous B.v.1 := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h := ws_diff (B.mem 3).1.1 le_rfl x
  change DifferentiableAt ℝ (B.v.1 - fun _ => Mat.one 3) x at h
  simpa only [sub_add_cancel] using h.continuousAt.add
    (show ContinuousAt (fun _ => Mat.one 3) x from continuousAt_const)

lemma compact : IsCompact (insert (Mat.one 3) (range B.v.1)) := by
  have h := ws_decay (B.mem 6).1.1 le_rfl (by norm_num [halfDecay])
  change Tendsto (fun x => B.v.1 x - Mat.one 3) _ _ at h
  have h' := h.add_const (Mat.one 3)
  simp only [sub_add_cancel, zero_add] at h'
  exact h'.isCompact_insert_range_of_cocompact B.continuous

/-- Uniform stability constants for the segment joining the flat metric and the interior H. -/
structure Margin where
  d : ℝ
  dpos : 0 < d
  r : ℝ
  rpos : 0 < r
  stable : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ H : Mat 3,
    ‖H - (Mat.one 3 + s • (B.v.1 x - Mat.one 3))‖ ≤ r + r →
      d < H.det ∧ (H.Symm → H.PosDef)

lemma margin_exists : Nonempty B.Margin := by
  let f (z : Mat 3 × ℝ) := Mat.one 3 + z.2 • (z.1 - Mat.one 3)
  have hc := (B.compact.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image
    (show Continuous f by unfold f; fun_prop)
  have hp : ∀ A ∈ f '' ((insert (Mat.one 3) (range B.v.1)) ×ˢ Icc 0 1), A.PosDef := by
    rintro _ ⟨⟨H, s⟩, ⟨hh, hs⟩, rfl⟩
    have hh' : H.PosDef := by
      rcases hh with rfl | ⟨x, rfl⟩
      · exact .one
      · exact B.pos x
    rw [show f (H, s) = (1-s) • Mat.one 3 + s • H by
      change _ + s • (H - _) = _
      rw [smul_sub, sub_smul, one_smul]
      abel]
    exact Mat.convex_posDef Mat.PosDef.one hh' (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel ..)
  obtain ⟨d, hd, r, hr, h⟩ := positive_margin hc hp
  refine ⟨⟨d, hd, r/2, half_pos hr, fun x s hs A hA =>
    h _ ⟨(B.v.1 x, s), ⟨Or.inr ⟨x, rfl⟩, hs⟩, rfl⟩ _ (hA.trans (add_halves r).le)⟩⟩

def margin : B.Margin := Classical.choice B.margin_exists

def Good (p e : Fields) : Prop :=
  (∀ x, ‖p.1 x‖ ≤ B.margin.r) ∧ ∀ x, ‖e.1 x‖ ≤ B.margin.r

namespace Good

variable {B} {p e : Fields}

lemma stable (h : B.Good p e) (x) {s} (hs : s ∈ Icc (0 : ℝ) 1)
    {H} (he : H = (flat+e).1 x + s • (B.part p).1 x) :
    B.margin.d < H.det ∧ (H.Symm → H.PosDef) := by
  refine B.margin.stable x s hs H ?_
  rw [he]
  change ‖Mat.one 3 + e.1 x + s • (B.v.1 x - Mat.one 3 + p.1 x) -
    (Mat.one 3 + s • (B.v.1 x - Mat.one 3))‖ ≤ _
  rw [smul_add, add_add_add_comm, add_sub_cancel_left]
  refine (norm_add_le ..).trans (add_le_add (h.2 x) ?_)
  rw [norm_smul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (h.1 x)

lemma gap_base (h : B.Good p e) : Gap B.margin.d univ (flat+e) :=
  fun x _ => (h.stable x (left_mem_Icc.mpr zero_le_one) (by rw [zero_smul, add_zero])).1

lemma gap_full (h : B.Good p e) : Gap B.margin.d univ (flat+e+B.part p) :=
  fun x _ => (h.stable x (right_mem_Icc.mpr zero_le_one) (by rw [one_smul]; rfl)).1

lemma zero (B : EndData) : B.Good 0 0 :=
  let h : ∀ _ : X 3, ‖(0 : Mat 3)‖ ≤ B.margin.r := fun _ => by
    rw [norm_zero]
    exact B.margin.rpos.le
  ⟨h, h⟩

lemma gap_inner (h : B.Good p e) : Gap B.margin.d univ (flat+B.part p) := by
  have h' : B.Good p 0 := ⟨h.1, (zero B).2⟩
  simpa only [add_zero] using h'.gap_full

lemma gap_flat (B : EndData) : Gap B.margin.d univ flat := by
  simpa only [add_zero] using (zero B).gap_base

lemma gap_v (B : EndData) : Gap B.margin.d univ B.v := by
  simpa only [B.enter, add_zero] using (zero B).gap_inner

end Good

def whole (p e : Fields) := flat + e + B.part p

/-- Coupled interior equation. -/
def eqn (p e : Fields) := phi 0 (B.whole p e) - phi 0 (flat + e)

def rem (p e : Fields) := B.eqn p e - B.D p

lemma whole_eq (p e : Fields) : B.whole p e = B.v + (p+e) := by
  unfold whole part
  abel

lemma phi_flat : phi 0 flat = 0 := by
  funext x
  simpa [dil_flat] using phi0_dil (x := x) 0 flat

variable {τ r : ℋ ℝ} {p e : ℋ (Bool → Fields)}

lemma bound_part (hp : Bound τ (inside j) 1 p) :
    Bound τ (inside j) 1 (fun c => B.part (p c)) :=
  (Bound.std τ _ (B.mem j)).add hp

lemma rem_bound (hj : 13 ≤ j)
    (hp : Bound τ (inside j) r p) (he : Bound τ (slow j) (r^2) e)
    (hr : ordinary.Dom r 1)
    (hg : ∀ c, Ev (B.Good (p c) (e c))) :
    Bound τ (target (j+1)) (r^2) (fun c => B.rem (p c) (e c)) := by
  have hd : halfDecay ≤ 0 := by norm_num [halfDecay]
  have hf := Bound.std τ _ (wx_flat j)
  have hv : Bound τ (slow j) 1 (fun _ => B.v) := by
    simpa only [sub_add_cancel] using ((Bound.std τ _ (B.mem j)).unsym.wxzero hd).add hf
  have hr2 : ordinary.Dom (r^2) 1 := by simpa using hr.pow 2
  have ht := hv.wxtaylor hj hd hp.unsym hr B.margin.dpos
    (fun c => (hg c).mono fun hi => ⟨Good.gap_v B, by rw [←B.enter]; exact hi.gap_inner⟩)
  have hm := hf.wxmix hj hd (B.bound_part (hp.trans hr)).unsym he hr2 B.margin.dpos
    (fun c => (hg c).mono fun hi => ⟨Good.gap_flat B, hi.gap_inner, hi.gap_base, hi.gap_full⟩)
  refine (hm.add (ht.rate (.all (pow_two _).symm))).congr (fun c => Ev.all fun [_] => ?_)
  unfold rem eqn whole D
  rw [B.enter, phi_flat, B.exact_]
  abel

lemma good_eventually (hj : 6 ≤ j)
    (hp : Bound τ (inside j) r p) (he : Bound τ (slow j) (r^2) e)
    (hr : Cv r 0) :
    ∀ c, Ev (B.Good (p c) (e c)) := by
  have hr2 : Cv (r^2) 0 := by simpa using! hr.pow 2
  have hd : halfDecay ≤ 0 := by norm_num [halfDecay]
  exact fun c => (hp.unsym.fst.wsmall hj hd hr B.margin.rpos c).and
    (he.fst.wsmall hj le_rfl hr2 B.margin.rpos c)

lemma close_eventually {U} (h : High j U)
    (hp : Bound τ (inside j) r p) (he : Bound τ (slow j) (r^2) e)
    (hr : Cv r 0) {ε} (hε : 0 < ε) :
    ∀ c, Ev ((coordX j U).Bd ε
      (decode (B.whole (p c) (e c)) - decode B.v)) := by
  have hl := (h.decode_lip (B.local_mem _ h.toRegion)
    B.continuous.continuousOn (fun _ _ => B.pos _)).tendsto
  have hr2 : Cv (r^2) 0 := by simpa using! hr.pow 2
  simp only [B.whole_eq]
  refine fun c => (hl.comp ?_).near_bd hε
  simpa only [add_zero] using (near_const (x := B.v)).near_add
    ((((hp.unsym.wxlocal h.toRegion).bd c).near_zero hr).near_add
      (((he.wxlocal h.toRegion).bd c).near_zero hr2))

end EndData

end Inner

/-!
## One seam

Pure chart computation joining exterior and interior fields, before interpreting
on a manifold. The unknown and constraint source are both assembled by plain
cut-and-paste superposition. The coupled equations in exterior and interior
slots are chosen so their assembly is the constraint operator on assembled
data. Transition error in the exterior slot is lower order (derivatives on
cutoffs), localized away from both edges of the seam. Interior slot keeps even
the interaction with the indented exterior metric (through `indent`), instead
of sending this to the transition error.

`Knobs` controls all seams jointly. `ρ` sets size of interior perturbations;
`δ = ρ²` sets size of exterior perturbations and exterior seam scale. `R`
sets interior seam scale, chosen very large after both. The insertion shrinks
by factor `t = δ/R`.

-/

section Seam

open scoped ContDiff

def disk : Set (X 3) := {x | len x < 2}
def ringZone : Set (X 3) := disk \ {x | len x ≤ 1/2}

lemma disk_sub : disk ⊆ Metric.ball 0 2 := fun x hx => by
  rw [Metric.mem_ball, dist_zero_right]
  exact (norm_le_len x).trans_lt hx

lemma disk_region : Region disk :=
  ⟨isOpen_lt continuous_len continuous_const,
    (lipDomain_len_lt (by norm_num)).hGeom (Metric.isBounded_ball.subset disk_sub)⟩

lemma ring_region : Region ringZone := by
  have hc : IsClosed {x : X 3 | len x ≤ 1/2} := isClosed_le continuous_len continuous_const
  have hd : LipDomain disk := lipDomain_len_lt (by norm_num)
  have hr : LipDomain ringZone := by
    apply hd.diff (lipDomain_len_le (by norm_num))
    rw [hc.closure_eq, disk_region.open_.interior_eq]
    exact fun _ hx => lt_of_le_of_lt hx (show (1 : ℝ)/2 < 2 by norm_num)
  exact ⟨disk_region.open_.sdiff hc,
    hr.hGeom (Metric.isBounded_ball.subset (fun _ hx => disk_sub hx.1))⟩

lemma ring_away : 0 ∉ closure ringZone := by
  rw [mem_closure_iff_frequently, not_frequently]
  filter_upwards [continuous_len.continuousAt.eventually
    (gt_mem_nhds (show len (0 : X 3) < 1/2 by simp))] with x hx
  exact fun hr => hr.2 hx.le

def χ (x : X 3) := Real.smoothTransition (2 - len x ^ 2)

def ψ (x : X 3) := Real.smoothTransition (5 - len x ^ 2)

lemma χ_smooth : ContDiff ℝ ∞ χ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_len_sq)

lemma ψ_smooth : ContDiff ℝ ∞ ψ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_len_sq)

lemma χ_mem (x) : χ x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

variable {x : X 3}

lemma χ_one (hx : len x < 1) : χ x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [len_nonneg x])

lemma χ_zero (hx : 3/2 < len x) : χ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

lemma χ_out (hx : x ∉ disk) : χ x = 0 :=
  χ_zero (lt_of_lt_of_le (by norm_num) (le_of_not_gt hx))

lemma ψ_one (hx : x ∈ disk) : ψ x = 1 := by
  change len x < 2 at hx
  exact Real.smoothTransition.one_of_one_le (by nlinarith [len_nonneg x])

lemma ψ_zero (hx : 3 ≤ len x) : ψ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

lemma edge_support (v w : Fields) : tsupport (err χ v w) ⊆ interior ringZone := by
  have hc : IsClosed {x : X 3 | len x ∈ Icc 1 (3/2)} := isClosed_Icc.preimage continuous_len
  refine (closure_minimal ?_ hc).trans ?_
  · intro x hx
    refine ⟨le_of_not_gt fun h => hx (err_one _ _ ?_), le_of_not_gt fun h => hx (err_zero _ _ ?_)⟩
    · exact (continuous_len.continuousAt.eventually (gt_mem_nhds h)).mono fun _ => χ_one
    · exact (continuous_len.continuousAt.eventually (lt_mem_nhds h)).mono fun _ => χ_zero
  · rw [ring_region.open_.interior_eq]
    exact fun _ hx => ⟨hx.2.trans_lt (by norm_num), not_le.mpr (lt_of_lt_of_le (by norm_num) hx.1)⟩

lemma support_disk {E : Type} [Zero E] (f : X 3 → E)
    (h : ∀ x, 3/2 < len x → f x = 0) : tsupport f ⊆ interior disk := by
  have hc : IsClosed {x : X 3 | len x ≤ 3/2} := isClosed_le continuous_len continuous_const
  have hs : Function.support f ⊆ {x | len x ≤ 3/2} :=
    fun x hx => le_of_not_gt fun hx' => hx (h x hx')
  refine (closure_minimal hs hc).trans ?_
  rw [disk_region.open_.interior_eq]
  exact fun _ hx => lt_of_le_of_lt hx (show (3 : ℝ)/2 < 2 by norm_num)

lemma Sym.cut {v : Fields} (hv : Sym v) (f) : Sym (cut f v) :=
  ⟨fun x => (hv.H x).smul _, fun x => (hv.K x).smul _⟩

structure Knobs where
  ρ : ℝ
  R : ℝ
  pos : 0 < ρ
  le_one : ρ ≤ 1
  large : 2 ≤ R

namespace Knobs
variable (k : Knobs)

def δ := k.ρ ^ 2
def t := k.δ * k.R⁻¹

lemma δpos : 0 < k.δ := pow_pos k.pos _
lemma δle : k.δ ≤ 1 := pow_le_one₀ k.pos.le k.le_one
lemma big : 1 ≤ k.R := one_le_two.trans k.large
lemma Rpos : 0 < k.R := zero_lt_one.trans_le k.big
lemma tpos : 0 < k.t := mul_pos k.δpos (inv_pos.mpr k.Rpos)

def Fits (r : ℝ) : Prop := k.δ * 16 ≤ r

lemma fits_map {r} (h : k.Fits r) (hx : x ∈ disk) :
    k.δ • x ∈ Metric.ball (0 : X 3) r := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg k.δpos.le]
  exact (mul_lt_mul_of_pos_left ((norm_le_len x).trans_lt
    ((show len x < 2 from hx).trans (by norm_num))) k.δpos).trans_le h

lemma inward (hx : x ∈ disk) : len (k.R⁻¹ • x) < 1 := by
  rw [len_smul, abs_of_pos (inv_pos.mpr k.Rpos), inv_mul_lt_iff₀ k.Rpos, mul_one]
  exact (show len x < 2 from hx).trans_le k.large

lemma inward_disk (hx : x ∈ disk) : k.R⁻¹ • x ∈ disk :=
  (k.inward hx).trans (by norm_num)

lemma fits_t {r} (h : k.Fits r) (hx : x ∈ disk) :
    k.t • x ∈ Metric.ball (0 : X 3) r := by
  rw [t, mul_smul]
  exact k.fits_map h (k.inward_disk hx)

def price (j : ℕ) : ℝ :=
  k.δ⁻¹ ^ 2 * (dilCost (j-1) k.δ⁻¹ * k.R ^ halfDecay)

/-- Cost is paid in the exterior norm, but a large interior radius beats it. -/
lemma schedule (j : ℕ) :
    ∃ k : ℋ Knobs, Cv k.ρ 0 ∧ ordinary.Dom (k.price j) (k.δ * k.ρ) := by
  let r (n : ℕ) := (1 : ℝ) / (n+1 : ℝ)
  have h (n : ℕ) : ∃ k : Knobs, k.ρ = r n ∧ ‖k.price j‖ ≤ k.δ * k.ρ := by
    have hp : 0 < r n := by unfold r; positivity
    have hle : r n ≤ 1 := one_div_le_one_div_of_le zero_lt_one (by simp) |>.trans (by norm_num)
    let d := (r n ^ 2)⁻¹
    have ht : Tendsto (fun y : ℝ => y ^ halfDecay) atTop (𝓝 0) := by
      rw [halfDecay, neg_div]
      exact tendsto_rpow_neg_atTop (by norm_num)
    have ht' := (ht.const_mul (dilCost (j-1) d)).const_mul (d ^ 2)
    have ht'' := ht'.norm
    rw [mul_zero, mul_zero, norm_zero] at ht''
    obtain ⟨y, hy, hb⟩ := ((eventually_ge_atTop (2 : ℝ)).and
      (ht''.eventually (gt_mem_nhds (mul_pos (pow_pos hp 2) hp)))).exists
    exact ⟨⟨r n, y, hp, hle, hy⟩, rfl, hb.le⟩
  choose s hs hb using h
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n => (hs n).symm)
  exact ⟨s Cur.n, ht.comp follows_n, .of_le (.all ((hb _).trans (le_abs_self _)))⟩

variable (B : EndData)

/-- Exterior view in seam units. -/
def view (E : Fields) := dilate k.δ E

/-- Small deviation from flat, indented into the interior equation. -/
def indent (E : Fields) := dilate k.R⁻¹ (cut ψ (k.view E - flat))

/-- Interior insertion perturbation in seam units. -/
def zoom (p : Fields) := dilate k.R (B.part p)

def addin (p : Fields) := dilate k.δ⁻¹ (cut χ (k.zoom B p))

def send (w : X 3 → Y) (x : X 3) := k.δ⁻¹ ^ 2 • w (k.δ⁻¹ • x)

def addsrc (w : X 3 → Y) :=
  k.send (fun x => χ x • (k.R ^ 2 • w (k.R • x)))

def edge (E p : Fields) := k.send (err χ (k.view E) (k.zoom B p))

variable (E p : Fields)

lemma addin_sym (hp : Sym p) : Sym (k.addin B p) :=
  (((B.part_sym hp).dilate _).cut _).dilate _

lemma addsrc_add (w z : X 3 → Y) :
    k.addsrc (w+z) = k.addsrc w + k.addsrc z := by
  funext x
  simp [addsrc, send, smul_add]

lemma addsrc_zero : k.addsrc 0 = 0 := by
  funext x
  simp [addsrc, send]

lemma addin_off (hx : k.δ⁻¹ • x ∉ disk) : val x (k.addin B p) = 0 := by
  simp [val, addin, dilate, cut, χ_out hx]

lemma edge_off (hx : k.δ⁻¹ • x ∉ disk) : k.edge B E p x = 0 := by
  have hz : err χ (k.view E) (k.zoom B p) (k.δ⁻¹ • x) = 0 := by
    by_contra h
    exact hx (interior_subset (edge_support _ _ (subset_tsupport _ h))).1
  rw [edge, send, hz, smul_zero]

lemma off_disk {r} (h : k.Fits r) (hx : x ∉ Metric.ball (0 : X 3) r) :
    k.δ⁻¹ • x ∉ disk := fun hh =>
  hx (by simpa only [smul_inv_smul₀ k.δpos.ne'] using k.fits_map h hh)

lemma interior_base (hx : x ∈ disk) :
    val x (dilate k.R (flat + k.indent E)) = val x (k.view E) := by
  rw [dil_add, dil_flat, indent, dil_inv _ k.Rpos.ne',
    map_add, val_cut, ψ_one hx, one_smul, map_sub, add_sub_cancel]

lemma interior_full (hx : x ∈ disk) :
    val x (dilate k.R (B.whole p (k.indent E))) = val x (k.view E + k.zoom B p) := by
  rw [EndData.whole, dil_add, map_add, map_add, k.interior_base E hx]
  rfl

lemma view_sum :
    k.view (E + k.addin B p) = k.view E + cut χ (k.zoom B p) := by
  rw [view, view, dil_add, addin, dil_inv _ k.δpos.ne']

lemma read_disk (hx : x ∈ disk) :
    val x (dilate k.t (E + k.addin B p)) = val x (B.whole p (k.indent E)) := by
  calc
    _ = val x (dilate k.R⁻¹ (k.view (E + k.addin B p))) := by
      rw [view, dil_comp, t, mul_comm]
    _ = val x (dilate k.R⁻¹ (dilate k.R (B.whole p (k.indent E)))) := by
      apply val_dil
      rw [k.interior_full B E p (k.inward_disk hx), k.view_sum,
        map_add, map_add, val_cut, χ_one (k.inward hx), one_smul]
    _ = _ := by rw [dil_comp, inv_mul_cancel₀ k.Rpos.ne', dil_one]

lemma src_disk (hx : x ∈ disk) :
    k.R ^ 2 • B.eqn p (k.indent E) (k.R • x) =
    phi 0 (k.view E + k.zoom B p) x - phi 0 (k.view E) x := by
  rw [EndData.eqn, Pi.sub_apply, smul_sub, ←phi0_dil, ←phi0_dil]
  have hd := disk_region.open_.eventually_mem hx
  rw [eq_phi _ (hd.mono fun _ => k.interior_full B E p),
    eq_phi _ (hd.mono fun _ => k.interior_base E)]

lemma send_phi :
    k.send (phi 0 (k.view E)) x = phi 0 E x := by
  rw [send, view, ←phi0_dil, dil_comp, inv_mul_cancel₀ k.δpos.ne', dil_one]

lemma seam (x : X 3) :
    phi 0 (E + k.addin B p) x = phi 0 E x + k.edge B E p x +
      k.addsrc (B.eqn p (k.indent E)) x := by
  rw [← k.send_phi, ← k.send_phi E, edge, addsrc, k.view_sum]
  unfold send
  beta_reduce
  rw [←smul_add, ←smul_add, err]
  congr 1
  by_cases hx : k.δ⁻¹ • x ∈ disk
  · rw [k.src_disk B E p hx]
    abel
  · rw [χ_out hx, zero_smul, zero_smul]
    abel

section

variable (hg : B.Good p (k.indent E))
include hg

lemma stable (hx : x ∈ disk) {s} (hs : s ∈ Icc (0 : ℝ) 1) {H}
    (he : H = (k.view E).1 x + s • (k.zoom B p).1 x) :
    B.margin.d < H.det ∧ (H.Symm → H.PosDef) := by
  apply hg.stable (k.R • x) hs
  rw [he, ← val_fst (k.interior_base E hx)]
  rfl

lemma gaps :
    Gap B.margin.d ringZone (k.view E) ∧
    Gap B.margin.d ringZone (k.view E + k.zoom B p) ∧
    Gap B.margin.d ringZone (k.view E + cut χ (k.zoom B p)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (k.stable B E p hg hx.1 (left_mem_Icc.mpr zero_le_one) (by simp)).1
  · exact (k.stable B E p hg hx.1 (right_mem_Icc.mpr zero_le_one) (by simp)).1
  · exact (k.stable B E p hg hx.1 (χ_mem x) rfl).1

lemma safe_at (hp : (E.1 x).PosDef) (hs : ((E + k.addin B p).1 x).Symm) :
    ((E + k.addin B p).1 x).PosDef := by
  by_cases hx : k.δ⁻¹ • x ∈ disk
  · refine (k.stable B E p hg hx (χ_mem (k.δ⁻¹ • x)) ?_).2 hs
    change _ = (k.view E + cut χ (k.zoom B p)).1 _
    rw [←k.view_sum]
    simp [view, dilate, smul_inv_smul₀ k.δpos.ne']
  · have hz : (k.addin B p).1 x = 0 := congrArg Prod.fst (k.addin_off B p hx)
    simpa [hz] using hp

end
end Knobs

variable {τ : ℋ ℝ} {j : ℕ}

lemma dom_of_bounds {a b : ℋ ℝ} (h : Ev (0 ≤ a ∧ a ≤ b)) : ordinary.Dom a b :=
  .of_le (h.mono fun h => by rw [Real.norm_of_nonneg h.1]; exact h.2.trans (le_abs_self _))

namespace Bound

variable {p E : ℋ (Bool → Fields)}

lemma addin (hp : Bound τ (inside j) 1 p) (hj : 5 ≤ j) (k : Knobs) (B : EndData) :
    Bound τ (coordX j univ) 1 (fun c => k.addin B (p c)) := by
  have hz : Bound τ (coordX j disk) 1 (fun c => k.zoom B (p c)) := by
    have hr := mul_pos k.Rpos (by norm_num : (0 : ℝ) < 2)
    refine ((B.bound_part hp).unsym.wxlocal (Region.ball 0 hr)).xdil k.Rpos ?_
    intro x hx
    have hx' := disk_sub hx
    rw [Metric.mem_ball, dist_zero_right] at hx' ⊢
    rw [norm_smul, Real.norm_of_nonneg k.Rpos.le]
    exact mul_lt_mul_of_pos_left hx' k.Rpos
  have hc := hz.xcut (disk_region.high hj) χ_smooth
  refine ((hc.fst.hglobal ?_).prod (hc.snd.hglobal ?_)).xdil
    (inv_pos.mpr k.δpos) (mapsTo_univ ..)
  all_goals
    exact fun _ => .all fun [_] => support_disk _ (fun _ hx => by simp [cut, χ_zero hx])

variable {k : ℋ Knobs}

lemma restore {E : Type} [AddCommGroup E] [Module ℝ E]
    {S : ℋ (RawSpace E)} {f g : ℋ (Bool → E)}
    (hf : Bound τ S k.δ (fun c => f c - g c)) (hg : Bound τ S 1 g) :
    Bound τ S 1 f :=
  ((hf.trans (dom_of_bounds (.all ⟨k.δpos.le, k.δle⟩))).add hg).congr
    fun _ => .all (sub_add_cancel ..)

lemma view {r} {u : Fields} (hr : 0 < r) (hj : 6 ≤ j)
    (hu : Bound τ (coordX j (Metric.ball 0 r)) 1 (fun _ => u))
    (h0 : u.1 0 = Mat.one 3)
    (he : Bound τ (coordX j (Metric.ball 0 r)) k.δ (fun c => E c - u))
    (hk : Ev (k.Fits r)) :
    Bound τ (coordX j (Metric.ball 0 16)) k.δ
      (fun c => k.view (E c) - flat) := by
  have hb : (0 : ℝ) < 16 := by norm_num
  have hs : Ev (0 ≤ k.δ ∧ k.δ*16 ≤ r) := hk.mono fun hi => ⟨k.δpos.le, hi⟩
  have hH := (hu.fst.hshrink_sub hr hb (by omega) hs).right
  have hK := (((he.restore hu).snd.hshrink hr hb (by omega) hs).smul k.δ).right
  refine (((he.fst.hshrink hr hb (by omega) hs).add hH).prod hK).congr
    (fun c => .all fun [_] => ?_)
  apply Prod.ext <;> funext x <;> simp [Knobs.view, dilate, flat, h0]

variable (hv : Bound τ (coordX j (Metric.ball 0 16)) k.δ
  (fun c => k.view (E c) - flat))
include hv

lemma indent (hj : 6 ≤ j) :
    Bound τ (slow j) k.δ (fun c => k.indent (E c)) := by
  have hh : High j (Metric.ball 0 16) :=
    (Region.ball _ (by norm_num)).high (by omega)
  refine (hv.xcut hh ψ_smooth).wxspread hj (fun _ => .all fun _ hx => ?_)
    (.all ⟨inv_pos.mpr k.Rpos, inv_le_one_of_one_le₀ k.big⟩)
  rw [val_cut, ψ_zero hx, zero_smul]

omit hv in
lemma send {w : ℋ (Bool → X 3 → Y)}
    (hw : Bound τ (sob (j-1) univ) (k.R ^ halfDecay) w) :
    Bound τ (sob (j-1) univ) (k.price j) (fun c => k.send (w c)) := by
  exact (hw.hdil_price .refl (.all ⟨inv_pos.mpr k.δpos, mapsTo_univ ..⟩)).smul _

lemma edge (hj : 5 ≤ j) (B : EndData)
    (hp : Bound τ (inside j) 1 p)
    (hg : ∀ c, Ev (B.Good (p c) (k.indent (E c)))) :
    Bound τ (sob (j-1) univ) (k.price j)
      (fun c => k.edge B (E c) (p c)) := by
  have hv' : Bound τ (coordX j ringZone) 1 (fun c => k.view (E c)) := by
    have hs : ringZone ⊆ Metric.ball 0 16 := fun _ hx =>
      Metric.ball_subset_ball (by norm_num) (disk_sub hx.1)
    exact (hv.xres hs).restore (std τ _ (ring_region.flat_mem j))
  have hz := (B.bound_part hp).unsym.wxzoom (.all k.big) ring_region ring_away
  have hg' (c) := (hg c).mono fun hi => k.gaps B _ _ hi
  refine send ((hv'.xerr (ring_region.high hj) hz ?_ χ_smooth
    ⟨_, B.margin.dpos, fun c => (hg' c).mono fun hi => hi.1⟩
    ⟨_, B.margin.dpos, fun c => (hg' c).mono fun hi => hi.2.1⟩
    ⟨_, B.margin.dpos, fun c => (hg' c).mono fun hi => hi.2.2⟩).hglobal
    (fun _ => .all fun [_] => edge_support ..))
  exact dom_of_bounds (.all ⟨Real.rpow_nonneg k.Rpos.le _,
    Real.rpow_le_one_of_one_le_of_nonpos k.big (by norm_num [halfDecay])⟩)

end Bound
end Seam

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep
