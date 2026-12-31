module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GateEinsteinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.WP
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStepDomain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BiPer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Ancient auxiliary solution: the auxiliary Einstein solver

We prove `Gate.Aux.EinsteinAPI`. This file sets up the operator algebra
and obtains the station-uniform damping (`tune`). Then it derives all
needed consequences for matching and preparation of gate input (`Chart.success`)
from bounds and convergence assumed on a sequence of corrections (`Trail`).
Finally it obtains existence, estimates and continuity via WPAPI.
For this last step, and for the buffer match, we factor out what needs
neither a pin nor deep asymptotics. Given `Core` (central damping certificate)
for the profile, we tune and set up a chart using only a `RegularSite` of
sufficient regularity. A sufficiently small `Trial` in such a chart — just
uniform smallness in sufficiently many derivatives, plus explicit smallness
of residual — earns a `Cert` (certificate for successful PDE solution;
see `Chart.certified`), and solutions so certified enjoy continuous
dependence (`Chart.continuity`). The additional hypotheses of a
`GateRow`, notably `Slow` and gate geometry, enter to produce `Gate.Input`
for the original API, not in solving the ancient auxiliary problem itself.

See `Gate.Einstein.API` for statements. Compare the manuscript, especially Ai2.1 and Ic2.2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.Build

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section

open PDE Einstein _root_.Set _root_.Filter
open scoped Topology Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

public abbrev X := V 4
public abbrev M := Mat 4 4

variable {k : ℕ} {s : Site} {p : Row} {x : X}

/-! ## Correction equation

Unknown: additive correction `u` to the normalized symmetric metric. All background
quantities in the operator are captured in the single parameter `par`, which does
not depend on `u` and only uses controlled fields (e.g., derivatives of scale,
not scale itself).
-/

@[expose]
public def proto (p : Row) (x : X) : Sym := pack (p.g x)
@[expose]
public def field (p : Row) (u : X → Sym) (x : X) : Sym := proto p x + u x
@[expose]
public def metric (p : Row) (u : X → Sym) (x : X) : M := full (field p u x)
@[expose]
public def theta (s : Site) (p : Row) := params s.S p.σ p.lam

public abbrev Data := Sample × (Fin 4 → Fin 4 → Sym) × ℝ

@[expose]
public def par (s : Site) (χ : X → ℝ) (p : Row) (x : X) : Data :=
  (sample (theta s p) (proto p) x, grad (grad (proto p)) x, χ x)

@[expose]
public def stat (s : Site) (χ : X → ℝ) (x : X) : Data :=
  (stationSample s.g s.S x, grad (grad (pack ∘ s.g)) x, χ x)

public abbrev baseline (z : Data) : Sym := z.1.2.1

@[expose]
public def snap (z : Data) (j : Jet1 Sym) : Sample :=
  (z.1.1, z.1.2 + j)

/-- Normalized RHS less the frozen-principal Hessian contribution of the prototype. -/
@[expose]
public def model (z : Data) (j : Jet1 Sym) : Sym :=
  rhs (snap z j) -
    ∑ i, ∑ k', invMetric (baseline z + j.1) i k' • z.2.1 i k'

/-- Negative residual of the prototype. -/
@[expose]
public def bias (z : Data) := model z 0

@[expose]
public def raw (z : Data) (j : Jet1 Sym) := model z j - bias z

@[expose]
public def lin (z : Data) : Jet1 Sym →L[ℝ] Sym :=
  fderiv ℝ (raw z) 0

@[expose]
public def src (b : ℝ) (z : Data) (j : Jet1 Sym) : Sym :=
  raw z j - z.2.2 • damp b (invMetric (baseline z)) j

@[expose]
public def safe (r : Sym) : Prop := Sliced (full r)
@[expose]
public def domain : Set (Data × Sym) :=
  {d | safe (baseline d.1) ∧ safe (baseline d.1 + d.2)}

lemma safe.det_ne {r : Sym} (h : safe r) : (full r).det ≠ 0 :=
  (show Sliced _ from h).det_ne

lemma safe_open : IsOpen {r | safe r} := by
  have h := isOpen_sliced.preimage full.continuous
  simpa only [Set.preimage_ofPred_eq, full_symm, true_implies, safe] using h

public lemma domain_open : IsOpen domain := by
  have c : Continuous (fun d : Data × Sym => baseline d.1) :=
    continuous_fst.fst.snd.fst
  exact (safe_open.preimage c).inter (safe_open.preimage (c.add continuous_snd))

lemma dom_zero {z} (hz : safe (baseline z)) : (z, 0) ∈ domain :=
  ⟨hz, (add_zero (baseline z)).symm ▸ hz⟩

lemma model_zero (z) (j : Fin 4 → Sym) :
    model z (0, j) = rhs (snap z (0, j)) -
      ∑ i, ∑ k', invMetric (baseline z) i k' • z.2.1 i k' := by
  unfold model
  rw [add_zero]

lemma snap_zero (z : Data) : snap z 0 = z.1 :=
  Prod.ext rfl (add_zero _)

section Operator
variable [NFAPI]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E} {z : E → Data} {j : E → Jet1 Sym}
  (cz : ContDiffAt ℝ ∞ z a) (cj : ContDiffAt ℝ ∞ j a)
include cz cj

lemma model_smooth (hs : safe (baseline (z a) + (j a).1)) :
    ContDiffAt ℝ ∞ (fun y => model (z y) (j y)) a := by
  have cs : ContDiffAt ℝ ∞ (fun y => snap (z y) (j y)) a :=
    cz.fst.fst.prodMk (cz.fst.snd.add cj)
  have cr := (NFAPI.rhs_cd (z := snap (z a) (j a)) hs.det_ne).fun_comp a cs
  have cm := (NFAPI.invMetric_cd hs.det_ne).fun_comp a cs.snd.fst
  have ch := contDiffAt_pi.mp cz.snd.fst
  unfold model
  refine cr.sub ?_
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k' _ =>
    (cm.matrix_elem i k').fun_smul (contDiffAt_pi.mp (ch i) k')

lemma raw_smooth (hs : (z a, (j a).1) ∈ domain) :
    ContDiffAt ℝ ∞ (fun y => raw (z y) (j y)) a :=
  (model_smooth cz cj hs.2).sub
    (model_smooth cz contDiffAt_const (dom_zero hs.1).2)

public lemma src_smooth (b) (hs : (z a, (j a).1) ∈ domain) :
    ContDiffAt ℝ ∞ (fun y => src b (z y) (j y)) a :=
  let cm := (NFAPI.invMetric_cd hs.1.det_ne).fun_comp a cz.fst.snd.fst
  (raw_smooth cz cj hs).sub
    (cz.snd.snd.fun_smul (((contDiff_damp b).contDiffAt.fun_comp a cm).clm_apply cj))

end

variable {z : Data}

public lemma bias_smooth (h : safe (baseline z)) : ContDiffAt ℝ ∞ bias z :=
  model_smooth contDiffAt_id contDiffAt_const (dom_zero h).2

lemma lin_smooth (h : safe (baseline z)) : ContDiffAt ℝ ∞ lin z := by
  refine ContDiffAt.fderiv (f := raw) (n := ∞) ?_ contDiffAt_const le_rfl
  exact raw_smooth contDiffAt_id.fst contDiffAt_id.snd (dom_zero h)

/-- The equation of the correction has zero state as a solution for homogeneous
forcing. Masked bias is supplied separately as the forcing. -/
@[expose]
public def wave (b : ℝ) : Wave Data Sym where
  dom := domain
  g d := full (baseline d.1 + d.2)
  F d := src b d.1.1 (d.1.2, d.2)
  open_dom := domain_open
  smooth_g := (full.contDiff.comp
    (contDiff_fst.fst.snd.fst.add contDiff_snd)).contDiffOn
  smooth_F _ hd := (src_smooth contDiffAt_id.fst.fst
    (contDiffAt_id.fst.snd.prodMk contDiffAt_id.snd) b hd.1).contDiffWithinAt
  sliced _ h := h.2

lemma wave_zero (b z) : (wave b).F ((z, 0), 0) = 0 := by
  change src b z 0 = 0
  rw [src, raw, bias, sub_self, map_zero, smul_zero, sub_zero]

lemma lin_raw (h : safe (baseline z)) : HasFDerivAt (raw z) (lin z) 0 :=
  ((raw_smooth (a := (0 : Jet1 Sym)) (z := fun _ => z) contDiffAt_const contDiffAt_id
    (dom_zero h)).differentiableAt (by decide)).hasFDerivAt

lemma src_lin (h : safe (baseline z)) (b : ℝ) :
    fderiv ℝ (src b z) 0 = lin z - z.2.2 • damp b (invMetric (baseline z)) :=
  ((lin_raw h).sub (z.2.2 • damp b (invMetric (baseline z))).hasFDerivAt).fderiv

/-- For the damping test, apply the linearization only to pure jets. The frozen Hessian
term in the difference equation does not affect this calculation. -/
public lemma lin_pure (h : safe (baseline z)) (ξ : X) (v : Sym) :
    lin z (pureJet ξ v) = metricDrift z.1 (pureJet ξ v) := by
  let L := ContinuousLinearMap.inr ℝ Sym (Fin 4 → Sym)
  have dl := L.hasFDerivAt (x := 0)
  have draw := (lin_raw h).comp (f := L) 0 dl
  have ds := (hasFDerivAt_const z.1.1 0).prodMk (dl.const_add z.1.2)
  have d : HasFDerivAt rhs (fderiv ℝ rhs z.1) (snap z 0) := by
    rw [snap_zero]
    exact ((NFAPI.rhs_cd h.det_ne).differentiableAt (by decide)).hasFDerivAt
  have dr := d.comp (f := fun x => snap z (L x)) 0 ds
  let c := ∑ i, ∑ k', invMetric (baseline z + 0) i k' • z.2.1 i k'
  have eq := draw.unique ((dr.sub_const c).sub_const (bias z))
  exact DFunLike.congr_fun eq (pureJet ξ v).2

end Operator

/-! ## Residual identities -/

public lemma proto_full (h : ∀ y, (p.g y).IsSymm) (x) :
    full (proto p x) = p.g x :=
  full_pack (h x)

public lemma metric_eq (h : ∀ y, (p.g y).IsSymm) (u : X → Sym) (x) :
    metric p u x = p.g x + full (u x) :=
  (map_add full _ _).trans (by rw [proto_full h])

lemma field_cd {u : X → Sym} {n}
    (hv : ContDiff ℝ n (proto p)) (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (field p u) :=
  hv.add hu

lemma wave_hess {u : X → Sym} (hu : ContDiffAt ℝ 2 u x) (g : M) :
    wavePrincipal g u x = ∑ i, ∑ j, g i j • grad (grad u) x i j := by
  unfold wavePrincipal
  have d : ContDiffAt ℝ 1 (grad u) x := hu.grad le_rfl
  have hj j : DifferentiableAt ℝ (pd j u) x :=
    (contDiffAt_pi.mp d j).differentiableAt (by decide)
  unfold grad
  simp only [pd_pi hj]

section
variable [NFAPI] {u : X → Sym}
  (hv : ContDiffAt ℝ 2 (proto p) x)
  (hu : ContDiffAt ℝ 2 u x)
  (hσ : ContDiffAt ℝ 2 p.σ x)

omit [NFAPI] in
lemma field_snap (s : Site) (χ) (dv : DifferentiableAt ℝ (proto p) x)
    (du : DifferentiableAt ℝ u x) :
    sample (theta s p) (field p u) x = snap (par s χ p x) (u x, grad u x) :=
  Prod.ext rfl (Prod.ext rfl (grad_add dv du))

include hv hσ

public lemma residual_proto (s : Site) (χ) (h : ∀ y, (p.g y).IsSymm) :
    p.residual s p.g x = full (-(bias (par s χ p x))) := by
  have e : p.physical p.g = phys p.σ (proto p) := by
    funext y; rw [phys, proto_full h]; rfl
  have n := NFAPI.FΛ_eq s.S (Λ := p.μ x) (ℓ := p.lam) hσ hv rfl
  let z := par s χ p x
  have b : bias z = rhs z.1 - wavePrincipal (invMetric (proto p x)) (proto p) x := by
    rw [bias, show (0 : Jet1 Sym) = (0, 0) from rfl, model_zero, wave_hess hv]
    rw [show ((0,0) : Jet1 Sym) = 0 from rfl, snap_zero]
    rfl
  rw [Row.residual, e, n, b, neg_sub]
  rfl

include hu

lemma residual_field (s : Site) (b : ℝ) {χ} (hχ : χ x = 0) :
    p.residual s (metric p u) x =
      full ((wave b).resid (par s χ p) u x - bias (par s χ p x)) := by
  let g := invMetric (field p u x)
  let z := par s χ p x
  let j := (u x, grad u x)
  have m : model z j = rhs (sample (theta s p) (field p u) x) -
      wavePrincipal g (proto p) x := by
    rw [field_snap s χ (hv.differentiableAt (by decide)) (hu.differentiableAt (by decide)),
      wave_hess hv]
    rfl

  have add : wavePrincipal g (field p u) x =
      wavePrincipal g (proto p) x + wavePrincipal g u x :=
    wavePrincipal_add g hv hu
  have hf : ContDiffAt ℝ 2 (field p u) x := hv.add hu
  refine (NFAPI.FΛ_eq s.S (Λ := p.μ x) (ℓ := p.lam) hσ hf rfl).trans (congrArg full ?_)
  change wavePrincipal g _ _ - rhs (sample (theta s p) (field p u) x) =
    (wavePrincipal g u x - src b z j) - bias z
  rw [add, src, show z.2.2 = 0 from hχ, zero_smul, sub_zero, raw, m]
  exact rearrange _ _ _ _
where
  rearrange (a b c d : Sym) : a + b - c = b - (c - a - d) - d := by
    abel

end

/-! ## Background profile -/

variable {R : Region} {w b o : ℝ} {q : ℕ → Row}

/-- Background regularity and exterior geometry; omits the hypotheses
used to construct the core damping or prove gate passage at a pin. -/
public structure RegularSite (k : ℕ) (s : Site) : Prop where
  order : 40 ≤ k
  period_pos : 0 < s.P
  per : BiPer s.P s.g
  settings_per : BiPer s.P s.S
  cd : ContDiff ℝ 2 s.g
  settings_sm : ContDiff ℝ ∞ s.S
  sliced : ∀ x, Sliced (s.g x)
  ramps : Ramps s.P s.K (fun x => (s.g x)⁻¹)

lemma regularSite (hs : Station k s) : RegularSite k s :=
  ⟨hs.order, hs.period_pos, hs.per, hs.settings_per, hs.cd, hs.settings_sm, hs.sliced, hs.ramps⟩

/-- Convenience hypothesis to get enough regularity of the station.
Free in the presence of any ready sequence. -/
@[expose]
public def Rich (k : ℕ) (s : Site) : Prop :=
  ∀ χ, BiPer s.P χ → ContDiff ℝ ∞ χ →
    BiPer s.P (stat s χ) ∧ ContDiff ℝ (k + 4 : ℕ) (stat s χ)

section
variable (h : Ready k s w R b o q) (hs : RegularSite k s)
include h

lemma proto_tracks :
    Tracks (k + 6) s.P (fun i => proto (q i)) (pack ∘ s.g) :=
  h.metric.clm pack

include hs

lemma theta_tracks :
    Tracks (k + 4) s.P (fun i => theta s (q i)) (params s.S stationScale 0) :=
  let c := tracks_fixed (k := k + 5) hs.settings_per hs.settings_sm
  let l : k + 4 ≤ k + 6 := Nat.le_add_right _ 2
  ((c.of_le (Nat.le_succ _)).prodMk (c.grad le_rfl)).prodMk
    ((h.potential.of_le l).prodMk ((h.scale.of_le l).prodMk (h.scale.grad (Nat.le_succ _))))

lemma par_tracks {χ} (bi : BiPer s.P χ) (sm : ContDiff ℝ ∞ χ) :
    Tracks (k + 4) s.P (fun i => par s χ (q i)) (stat s χ) :=
  let g := proto_tracks h
  (((theta_tracks h hs).prodMk ((g.of_le (Nat.le_add_right _ 2)).prodMk
    (g.grad (Nat.le_succ _)))).prodMk (((g.grad le_rfl).grad le_rfl).prodMk (tracks_fixed bi sm)))

lemma rich_of_ready : Rich k s :=
  fun _ bi sm => let t := par_tracks h hs bi sm; ⟨t.bi, t.regular⟩
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose]
public def inverse (s : Site) (x : X) := (s.g x)⁻¹

@[expose]
public def profile (s : Site) (A : Data → Jet1 E →L[ℝ] E) (x : X) : Coeff E :=
  (inverse s x, grad (inverse s) x, A (stat s 0 x))

variable (hs : RegularSite k s)

include hs

lemma full_stat (χ x) : full (baseline (stat s χ x)) = s.g x :=
  full_pack (hs.sliced x).isSymm

public lemma safe_stat (χ x) : safe (baseline (stat s χ x)) := by
  rw [safe, full_stat hs]
  exact hs.sliced x

lemma inverse_stat (χ x) :
    invMetric (baseline (stat s χ x)) = inverse s x := by
  rw [invMetric, full_stat hs]; rfl

lemma inverse_cd : ContDiff ℝ 1 (inverse s) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (hs.cd.contDiffAt.of_le (by decide)).matrix_inv (hs.sliced x).det_ne

lemma good (x) : GoodWave (inverse s x) :=
  ⟨(hs.sliced x).inv, (hs.sliced x).inv_neg⟩

lemma cone :
    (fun x => (waveCone (inverse s x)).causal) = (fun x => (Cone.ofSlice (s.g x)).causal) := by
  funext x
  rw [waveCone, inverse, (hs.sliced x).inv_inv]

lemma profile_props (hr : Rich k s) (A : Data → Jet1 E →L[ℝ] E)
    (ha : ∀ z, safe (baseline z) → ContinuousAt A z) :
    BiPer s.P (profile s A) ∧ Continuous (profile s A) := by
  obtain ⟨bp, h⟩ := hr 0 (BiPer.const _) contDiff_const
  have bi : BiPer s.P (inverse s) := hs.per.comp Inv.inv
  have cd := inverse_cd hs
  refine ⟨bi.prodMk (bi.grad.prodMk (bp.comp A)), cd.continuous.prodMk
    (Continuous.prodMk ?_ (continuous_iff_continuousAt.mpr fun x =>
      (ha _ (safe_stat hs 0 x)).comp h.continuous.continuousAt))⟩
  exact continuous_iff_continuousAt.mpr fun x =>
    (cd.contDiffAt.grad (k := 0) (by decide)).continuousAt

public lemma mk_profile [NFAPI] (A : Sample → Jet1 E →L[ℝ] E) :
    mkCoeff A ∘ stationSample s.g s.S = profile s (A ∘ Prod.fst) := by
  have i : (fun x => invMetric ((pack ∘ s.g) x)) = inverse s :=
    funext (inverse_stat hs 0)
  funext x
  have d : DifferentiableAt ℝ (pack ∘ s.g) x :=
    pack.differentiableAt.comp x (hs.cd.contDiffAt.differentiableAt (by decide))
  rw [Function.comp_apply, stationSample,
    mkCoeff_sample _ _ (w := pack ∘ s.g) (safe_stat hs 0 x).det_ne d, i, congrFun i x]
  rfl

end

section
variable (hs : Station k s) (hr : Rich k s) [NFAPI]
include hs hr

lemma gate_profile {v} (g : GateChoice s.P s.g s.src s.K v b R)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Sample → Jet1 E →L[ℝ] E)
    (ha : ∀ z : Sample, (full z.2.1).det ≠ 0 → ContDiffAt ℝ ∞ A z)
    {ξ} (ham : Hamilton s.P (inverse s) (grad (inverse s)) s.src ξ 0)
    (damp : Damping s.P (mkCoeff A ∘ stationSample s.g s.S) s.src ξ 0 0) :
    Profile R (mkCoeff A ∘ stationSample s.g s.S) := by
  rw [mk_profile (regularSite hs)] at damp ⊢
  have h := profile_props (regularSite hs) hr (A ∘ Prod.fst) fun z hz =>
    (ha z.1 hz.det_ne).continuousAt.comp continuous_fst.continuousAt
  refine ⟨h.2.continuousOn, ?_, fun x _ => good (regularSite hs) x, inverse_cd (regularSite hs), fun _ => rfl,
    s.src, ξ, ?_, ?_⟩
  · rw [Region.step, g.period, ← tx_single_zero]; exact h.1.time
  · change Pin R (inverse s) (grad (inverse s)) _ _
    refine ⟨?_, g.source, ?_⟩
    · rwa [g.period]
    · rw [cone (regularSite hs)]
      exact g.attracts
  · rwa [g.period]

lemma gate_profiles {v} (g : GateChoice s.P s.g s.src s.K v b R) :
    Profile R (metricCoeff ∘ stationSample s.g s.S) ∧
    Profile R (constraintCoeff ∘ stationSample s.g s.S) := by
  obtain ⟨ξ, ham⟩ := hs.geometry.hamilton _ _ hs.source
  have damp := hs.damping _ _ hs.source ξ ham 0 (Nat.zero_le _)
  rw [neg_zero] at ham damp
  exact ⟨gate_profile hs hr g metricDrift (fun _ => cd_metricDrift) ham damp.1,
    gate_profile hs hr g constraintDrift (fun _ => cd_constraintDrift) ham damp.2⟩

end

section
variable (hs : Station k s) [NFAPI]
include hs

lemma ray_damping {γ ξ χ m}
    (hg : (γ, χ) ∈ s.rays)
    (ham : Hamilton s.P (inverse s) (grad (inverse s)) γ ξ (-χ))
    (hm : m ≤ k + 4) :
    Damping s.P (profile s lin) γ ξ (-χ) m := by
  have h := (hs.damping _ _ hg ξ ham m hm).1
  rw [metricCoeff, mk_profile (regularSite hs)] at h
  obtain ⟨B, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨B, h₁, h₂, h₃, fun t v hv => ?_⟩
  dsimp only [profile]
  rw [lin_pure (safe_stat (regularSite hs) _ _)]
  exact h₄ t v hv

def negate (r : (ℝ → X) × ℝ) := (r.1, -r.2)

lemma core [CoreAPI] [CollectionAPI]
    (hb : BiPer s.P (profile s lin)) (hc : Continuous (profile s lin))
    (m : ℕ) (hm : m ≤ k + 4) :
    Core s.P s.K (profile s lin) m := by
  obtain ⟨_, _, fit⟩ := hs.ramps.fit
  obtain ⟨R, hp, hK⟩ := CollectionAPI.exists_region hs.period_pos
    hs.ramps.closed hs.ramps.periodic ⟨_, fit⟩
  rw [← hp, ← hK]
  refine CoreAPI.core R _ m ?_ hc.continuousOn (inverse_cd (regularSite hs)) (fun _ => rfl)
    (fun x _ => good (regularSite hs) x) (negate '' s.rays) (hs.geometry.finite.image negate)
    ⟨_, mem_image_of_mem negate hs.source⟩ ?_ ?_ ?_
  · rw [Region.step, hp, ← tx_single_zero]
    exact hb.time
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨q, hq, rfl⟩ hn
    exact hs.geometry.sep r hr q hq (fun e => hn (congrArg negate e))
  · rintro _ ⟨⟨γ, χ⟩, hg, rfl⟩
    obtain ⟨ξ, ham⟩ := hs.geometry.hamilton γ χ hg
    rw [hp]
    exact ⟨ξ, ham, ray_damping hs hg ham hm⟩
  · intro d hd h
    change AttractsTo R (fun x => (waveCone (inverse s x)).causal) d
    rw [cone (regularSite hs)]
    refine CollectionAPI.attractsTo (rays := s.rays) ?_ fun _ _ hg x _ => ?_
    · rw [hK]; exact hs.geometry.collects
    · rw [abs_of_nonneg (hd x)]
      exact h _ (mem_image_of_mem negate hg) x

end

/-! ## Choice of damping and forcing mask -/

@[expose]
public def reference (s : Site) (b : ℝ) (χ : X → ℝ) (x : X) : Coeff Sym :=
  dampCoeff b (χ x) (profile s lin x)

/-- Damping `b`, `χ` and forcing mask `ζ`, fixed for the station and width. -/
public structure Tune (k : ℕ) (s : Site) (w b : ℝ) (χ ζ : X → ℝ) : Prop where
  station : RegularSite k s
  rich : Rich k s
  pos : 0 < w
  per : BiPer s.P χ
  smooth : ContDiff ℝ ∞ χ
  off : ∀ x ∈ Metric.thickening (w/2) s.K, χ x = 0
  stable : ∀ m ≤ k + 4, Stable (reference s b χ) m
  mask_per : BiPer s.P ζ
  mask_smooth : ContDiff ℝ ∞ ζ
  mask_one : ∀ x ∈ Metric.thickening (w/2) s.K, ζ x = 1
  mask_zero : ∀ x, ‖sp x‖ ≤ 1/2 → x ∉ Metric.thickening w s.K → ζ =ᶠ[𝓝 x] 0

/-! ## Fixing a parameter tube -/

/-- All station-uniform choices up to (not including) smallness thresholds. -/
public structure Chart (k : ℕ) (s : Site) (w : ℝ) where
  b : ℝ
  χ : X → ℝ
  ζ : X → ℝ
  K : Set Data
  B : ℝ
  η : ℝ
  tune : Tune k s w b χ ζ
  compact : IsCompact K
  pos : 0 < η
  tube : ∀ z ∈ K, ∀ v, ‖v‖ ≤ η → (z, v) ∈ domain
  cover : ∀ x z, dist z (stat s χ x) ≤ η → z ∈ K
  upper : ∀ x, η + jnorm (k + 4) (stat s χ) x ≤ B

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ℝ} {f : X → E} {g : ℕ → X → E}

omit [NormedSpace ℝ E] in
public lemma per_bound (hP : 0 < P) (hf : BiPer P f) (hc : Continuous f) :
    ∃ B, ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B, h⟩ := (hf.isCompact_range hP hc).exists_bound_of_continuousOn continuousOn_id
  exact ⟨B, fun x => h _ (mem_range_self x)⟩

public lemma fixed_bound (hP : 0 < P) (hf : BiPer P f) (hc : ContDiff ℝ k f) :
    ∃ B, ∀ x, jnorm k f x ≤ B := by
  obtain ⟨B, h⟩ := ((hf.jnorm k).isCompact_range hP hc.continuous_jnorm).bddAbove
  exact ⟨B, fun x => h (mem_range_self x)⟩

lemma value_close (hP : 0 < P) (h : Tracks k P g f) {r} (hr : 0 < r) :
    ∀ᶠ i in atTop, ∀ x, ‖(g i - f) x‖ ≤ r :=
  eventually_past (((h.tendsto_dist hP).eventually (ge_mem_nhds hr)).mono
    fun _ hi => (dist_eq_norm ..).symm.trans_le hi)

lemma launch_close (hP : 0 < P) (h : Tracks k P g f) {r} (hr : 0 < r) :
    ∀ᶠ i in atTop, ∀ x, jnorm k (g i - f) x ≤ r := by
  induction k generalizing E with
  | zero => exact (value_close hP h hr).mono fun _ hi x => jnorm_zero.trans_le (hi x)
  | succ k ih =>
    filter_upwards [value_close hP h hr, ih (h.fderiv le_rfl)] with i hi hi'
    have eq : fderiv ℝ (g i - f) = fderiv ℝ (g i) - fderiv ℝ f :=
      funext fun _ => fderiv_sub ((h.smooth i).differentiable (by decide) _)
        (h.regular.differentiable (by simp) _)
    intro x
    rw [jnorm_succ', eq]
    exact max_le (hi x) (hi' x)

end

/-- Tune damping and mask, then fix a tube about station parameters.
`high` can exceed the tracking order: if core stability is provided
through the higher order, also preserve it in the tuned profile. -/
public lemma tune [NFAPI] [DampingAPI] {high : ℕ}
    (hs : RegularSite k s) (hr : Rich k s) (le : k ≤ high)
    (hd : BiPer s.P (profile s lin) → Continuous (profile s lin) →
      ∀ m ≤ high + 4, Core s.P s.K (profile s lin) m) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∃ a : Chart k s w,
      ∀ m ≤ high + 4, Stable (reference s a.b a.χ) m := by
  have ⟨bi, co⟩ := profile_props hs hr lin fun _ hz => (lin_smooth hz).continuousAt
  obtain ⟨b, χ, _, pχ, sχ, pos, off, stable⟩ :=
    DampingAPI.exterior hs.period_pos bi co (good hs) hs.ramps (hd bi co)
  filter_upwards [Ioo_mem_nhdsGT pos, BiPer.mask s.K hs.ramps.periodic hs.ramps.fit] with w hw mask
  obtain ⟨ζ, pζ, sζ, one, zero⟩ := mask
  have t : Tune k s w b χ ζ := by
    refine ⟨hs, hr, hw.1, pχ, sχ, fun x hx => off x ?_,
      fun m hm => stable m (by omega), pζ, sζ, one, zero⟩
    exact Metric.thickening_mono ((half_lt_self hw.1).trans hw.2).le _ hx
  obtain ⟨bp, hg⟩ := t.rich χ t.per t.smooth
  have K := bp.isCompact_range t.station.period_pos hg.continuous
  have safe : range (stat s χ) ×ˢ {0} ⊆ domain := by
    rintro ⟨z,v⟩ ⟨⟨x, (rfl : stat s χ x = z)⟩, (rfl : v = 0)⟩
    exact dom_zero (safe_stat t.station χ x)
  obtain ⟨U, V, oU, oV, hU, hV, h⟩ :=
    generalized_tube_lemma K isCompact_singleton domain_open safe
  obtain ⟨r, r0, hr⟩ := K.exists_cthickening_subset_open oU hU
  obtain ⟨η, η0, hη⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (oV.mem_nhds (hV (mem_singleton (0 : Sym))))
  obtain ⟨B, hB⟩ := fixed_bound t.station.period_pos bp hg
  refine ⟨⟨b, χ, ζ, Metric.cthickening r _, min r η + B, min r η, t, K.cthickening, lt_min r0 η0,
    ?_, ?_, fun x => add_le_add le_rfl (hB x)⟩, stable⟩
  · exact fun _ hz _ hv =>
      h ⟨hr hz, hη ((dist_zero_right _).trans_le (hv.trans (min_le_right ..)))⟩
  · exact fun x z hz => Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_range_self x)
      (hz.trans (min_le_left ..))

@[expose]
public def Chart.data (a : Chart k s w) (p : Row) := par s a.χ p

lemma Chart.data_tracks (a : Chart k s w) (h : Ready k s w R b o q) :
    Tracks (k + 4) s.P (fun i => a.data (q i)) (stat s a.χ) :=
  par_tracks h a.tune.station a.tune.per a.tune.smooth

public lemma Chart.zero (a : Chart k s w) {z} (hz : z ∈ a.K) : (z, 0) ∈ domain :=
  a.tube _ hz 0 (by rw [norm_zero]; exact a.pos.le)

public lemma Chart.stat_regular (a : Chart k s w) :
    BiPer s.P (stat s a.χ) ∧ ContDiff ℝ (k + 4 : ℕ) (stat s a.χ) :=
  a.tune.rich _ a.tune.per a.tune.smooth

/-- A uniformly small input; not required to get smaller into the past. -/
public structure Trial (a : Chart k s w) (r : ℝ) (p : Row) : Prop where
  sigma : ContDiff ℝ ∞ p.σ
  symm : ∀ x, (p.g x).IsSymm
  smooth : ContDiff ℝ ∞ (a.data p)
  per : PerOn univ (a.data p)
  close : ∀ x, jnorm (k + 4) (a.data p - stat s a.χ) x ≤ r
  pos : ∀ t, 0 < p.δ t
  mono : Monotone p.δ
  small : ∀ t, p.δ t ≤ r
  residual : ∀ x ∈ Metric.thickening w s.K,
    jnorm (k+4) (p.residual s p.g) x ≤ p.δ (x 0) ^ 2

lemma ready_small (h : Ready k s w R b o q) {ε} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t, (q i).δ t ≤ ε :=
  (eventually_deeper.mp (h.small.eventually (ge_mem_nhds hε))).1

lemma Chart.trial (a : Chart k s w) (h : Ready k s w R b o q) {r} (hr : 0 < r) :
    ∀ᶠ i in atTop, Trial a r (q i) := by
  have t := a.data_tracks h
  filter_upwards [h.symm, launch_close a.tune.station.period_pos t hr, ready_small h hr,
    h.residual] with i sym c sm res
  exact ⟨h.smooth i, sym, t.smooth i, t.space i, c, h.pos i, h.mono i, sm, res⟩

public abbrev Regular (a : Chart k s w) (p : Row) := Trial a a.η p

public lemma finite (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

variable {a : Chart k s w}

public lemma Trial.relax {r r'} (h : Trial a r p) (hr : r ≤ r') : Trial a r' p :=
  { h with
    close := fun x => (h.close x).trans hr
    small := fun t => (h.small t).trans hr }

public lemma Trial.dist {r} (h : Trial a r p) (x) : dist (a.data p x) (stat s a.χ x) ≤ r := by
  rw [dist_eq_norm]
  exact (norm_le_jnorm _ (a.data p - stat s a.χ) x).trans (h.close x)

public lemma Chart.bound (a : Chart k s w) {f : X → Data} {x}
    (hf : ContDiffAt ℝ (k + 4 : ℕ) f x) (h : jnorm (k + 4) (f - stat s a.χ) x ≤ a.η) :
    jnorm (k + 4) f x ≤ a.B := by
  have d := a.stat_regular.2.contDiffAt (x := x)
  rw [← sub_add_cancel f (stat s a.χ)]
  exact (jnorm_add (hf.sub d) d).trans
    ((add_le_add h le_rfl).trans (a.upper x))

namespace Regular
variable (h : Regular a p)
include h

public lemma range (x) : a.data p x ∈ a.K := a.cover _ _ (h.dist x)

public lemma bound (x) : jnorm (k + 4) (a.data p) x ≤ a.B :=
  a.bound (h.smooth.of_le (finite _)).contDiffAt (h.close x)

lemma proto_sm : ContDiff ℝ ∞ (proto p) :=
  h.smooth.fst.snd.fst

lemma theta_sm : ContDiff ℝ ∞ (theta s p) :=
  h.smooth.fst.fst

public lemma parts (m : ℕ) (x) :
    jnorm m (proto p) x ≤ jnorm m (a.data p) x ∧
    jnorm m (theta s p) x ≤ jnorm m (a.data p) x := by
  have d := (h.smooth.of_le (finite m)).contDiffAt (x := x)
  rw [jnorm_prod d, jnorm_prod d.fst, jnorm_prod d.fst.snd]
  exact ⟨le_max_of_le_left (le_max_of_le_right (le_max_left ..)),
    le_max_of_le_left (le_max_left ..)⟩

public lemma safe (x) : safe (baseline (a.data p x)) :=
  (a.zero (h.range x)).1

end Regular

/-! ## Startup tapers and forcing bounds -/

public def taper (T : ℝ) (x : X) : ℝ := Real.smoothTransition (x 0 + -T)

public lemma taper_sm (T) : ContDiff ℝ ∞ (taper T) :=
  Real.smoothTransition.contDiff.fun_comp ((contDiff_apply ℝ ℝ 0).add contDiff_const)

lemma taper_zero {T} (h : x 0 < T) : taper T x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)

lemma taper_one (x) : ∀ᶠ T in atBot, taper T x = 1 :=
  (eventually_le_atBot (x 0 - 1)).mono fun _ h =>
    Real.smoothTransition.one_of_one_le (le_sub_comm.mp h)

lemma taper_per (T) : PerOn univ (taper T) := by
  intro _ _ _ _
  rfl

lemma transition_bound (m : ℕ) :
    ∃ C, ∀ t, jnorm m Real.smoothTransition t ≤ C := by
  have c : ContDiff ℝ m Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    c.continuous_jnorm.continuousOn
  refine ⟨max C 1, fun t => ?_⟩
  rcases lt_or_ge t 0 with ht|ht
  · have e : Real.smoothTransition =ᶠ[𝓝 t] 0 :=
      (ge_mem_nhds ht).mono fun _ => Real.smoothTransition.zero_of_nonpos
    rw [jnorm_congr e, jnorm_zero_fun]
    exact le_max_of_le_right zero_le_one
  rcases lt_or_ge 1 t with ht'|ht'
  · have e : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => 1) :=
      (le_mem_nhds ht').mono fun _ => Real.smoothTransition.one_of_one_le
    rw [jnorm_congr e, jnorm_const, norm_one]
    exact le_max_right ..
  exact le_max_of_le_left (h (mem_image_of_mem _ ⟨ht, ht'⟩))

lemma taper_bound (m : ℕ) : ∃ C, ∀ T x, jnorm m (taper T) x ≤ C := by
  let L : X →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  obtain ⟨C, hc⟩ := transition_bound m
  refine ⟨max 1 ‖L‖ ^ m * C, fun T x => ?_⟩
  have d : ContDiff ℝ m (fun t => Real.smoothTransition (t + -T)) :=
    Real.smoothTransition.contDiff.fun_comp (contDiff_id.add contDiff_const)
  refine (jnorm_comp_clm L d.contDiffAt).trans
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_max_of_le_left zero_le_one) _))
  rw [jnorm_comp_add_right]
  exact hc _

public lemma jnorm_full {u : X → Sym} (h : ContDiffAt ℝ k u x) :
    jnorm k (fun y => full (u y)) x = jnorm k u x := by
  let L : Sym →ₗᵢ[ℝ] M := ⟨full.toLinearMap, norm_full⟩
  have e (i : ℕ) (hi : i ≤ k) :
      ‖iteratedFDeriv ℝ i (fun y => full (u y)) x‖ = ‖iteratedFDeriv ℝ i u x‖ :=
    L.norm_iteratedFDeriv_comp_left h (Nat.cast_le.mpr hi)
  apply le_antisymm
  · exact jnorm_le_iff.mpr fun i hi => (e i hi).trans_le (iteratedFDeriv_le_jnorm hi)
  · exact jnorm_le_iff.mpr fun i hi => (e i hi).symm.trans_le (iteratedFDeriv_le_jnorm hi)

@[expose]
public def Chart.force (a : Chart k s w) (p : Row) (f : X → ℝ) (x : X) : Sym :=
  (f x * a.ζ x) • bias (a.data p x)

namespace Regular
variable (h : Regular a p)
include h

lemma force_per (T) : PerOn univ (a.force p (taper T)) :=
  ((taper_per T).mul a.tune.mask_per.space).smul (h.per.comp bias)

variable [NFAPI]

lemma bias_sm : ContDiff ℝ ∞ (fun x => bias (a.data p x)) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (bias_smooth (h.safe x)).fun_comp x h.smooth.contDiffAt

public lemma force_sm (T) : ContDiff ℝ ∞ (a.force p (taper T)) :=
  ((taper_sm T).mul a.tune.mask_smooth).smul h.bias_sm

lemma residual_eq :
    p.residual s p.g = fun x => full (-bias (a.data p x)) :=
  funext fun _ => residual_proto (h.proto_sm.contDiffAt.of_le (by decide))
    (h.sigma.contDiffAt.of_le (by decide)) _ _ h.symm

lemma bias_bound (hx : x ∈ Metric.thickening w s.K) :
    jnorm (k+4) (fun x => bias (a.data p x)) x ≤ p.δ (x 0) ^ 2 := by
  have d := h.residual x hx
  rwa [h.residual_eq, jnorm_full (h.bias_sm.neg.contDiffAt.of_le (finite _)), jnorm_fun_neg] at d

end Regular

public lemma Chart.mask_bound (a : Chart k s w) (m : ℕ) :
    ∃ C, ∀ T x, jnorm m (fun y => taper T y * a.ζ y) x ≤ C := by
  obtain ⟨C, c⟩ := taper_bound m
  have d := a.tune.mask_smooth.of_le (finite m)
  obtain ⟨D, h⟩ := fixed_bound a.tune.station.period_pos a.tune.mask_per d
  have p : (0 : ℝ) ≤ 2 ^ m := pow_nonneg zero_le_two _
  refine ⟨2 ^ m * C * D, fun T x => ?_⟩
  exact (jnorm_fun_mul ((taper_sm T).contDiffAt.of_le (finite m)) d.contDiffAt).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (c T x) p) (h x)
      (jnorm_nonneg ..) (mul_nonneg p ((jnorm_nonneg ..).trans (c T x))))

lemma reduce_jnorm {u : X → Sym} (h : PerOn univ u) (x : X) :
    jnorm k u (reduce4 x) = jnorm k u x := by
  obtain ⟨n, hn⟩ := exists_reduce4 x
  rw [hn, ← jnorm_comp_add_right]
  exact jnorm_congr (.of_forall fun _ => h.add_latt4 trivial n)

lemma Chart.force_bound [NFAPI] (a : Chart k s w) :
    ∃ D, 0 < D ∧ ∀ p, Regular a p → ∀ T x,
      jnorm (k+4) (a.force p (taper T)) x ≤ D * p.δ (x 0) ^ 2 := by
  obtain ⟨C, c⟩ := a.mask_bound (k + 4)
  let D := max 1 (2 ^ (k+4) * C)
  have pos : 0 < D := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨D, pos, fun p h T x => ?_⟩
  rw [← reduce_jnorm (h.force_per T) x, ← reduce4_time x]
  have hx : ‖sp (reduce4 x)‖ ≤ 1/2 := (sp_reduce4 x).symm ▸ norm_reduce_le _
  generalize reduce4 x = y at *
  by_cases hy : y ∈ Metric.thickening w s.K
  · have d := ((taper_sm T).mul a.tune.mask_smooth).of_le (finite (k + 4))
    refine (jnorm_smul d.contDiffAt (h.bias_sm.contDiffAt.of_le (finite _))).trans
      (mul_le_mul (le_max_of_le_right ?_) (h.bias_bound hy) (jnorm_nonneg ..) pos.le)
    exact mul_le_mul_of_nonneg_left (c T y) (pow_nonneg zero_le_two _)
  · have e : a.force p (taper T) =ᶠ[𝓝 y] 0 := by
      filter_upwards [a.tune.mask_zero y hx hy] with z hz
      rw [force, show a.ζ z = 0 from hz, mul_zero, zero_smul, Pi.zero_apply]
    rw [jnorm_congr e, jnorm_zero_fun]
    exact mul_nonneg pos.le (sq_nonneg _)

/-! ## Consequences for any converging trail of corrections -/

lemma Chart.twelve (a : Chart k s w) : 12 ≤ k + 1 :=
  ((by decide : 12 ≤ 40).trans a.tune.station.order).trans (Nat.le_succ _)

public lemma Chart.two (a : Chart k s w) : (2 : ℕ∞ω) ≤ (k + 1 : ℕ) :=
  Nat.cast_le.mpr ((by decide : 2 ≤ 12).trans a.twelve)

variable [NFAPI]

public structure Solution (a : Chart k s w) (p : Row) (f : X → ℝ) (u : X → Sym) : Prop where
  reg : Regular a p
  cd : ContDiff ℝ (k + 1 : ℕ) u
  per : PerOn univ u
  bound : ∀ x, jnorm (k + 1) u x ≤ p.δ (x 0)
  equation : (wave a.b).resid (a.data p) u = a.force p f

public structure Started (a : Chart k s w) (p : Row) (T : ℝ) (u : X → Sym) : Prop
    extends Solution a p (taper T) u where
  smooth : ContDiff ℝ ∞ u
  early : ∀ x, x 0 < T → u x = 0

public structure Trail (a : Chart k s w) (p : Row) (T : ℕ → ℝ) (u : ℕ → X → Sym) (v : X → Sym) :
    Prop where
  final : Solution a p (fun _ => 1) v
  started : ∀ n, Started a p (T n) (u n)
  time : Tendsto T atTop atBot
  lim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))

variable {f : X → ℝ} {u : X → Sym}

namespace Solution
variable (h : Solution a p f u)
include h

lemma jet (x) : ‖(u x, grad u x)‖ ≤ p.δ (x 0) := by
  rw [Prod.norm_def]
  refine le_trans (max_le (norm_le_jnorm (k+1) u x) ?_) (h.bound x)
  exact (pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun i =>
    (norm_pd_le i u x).trans (fderiv_le_jnorm (Nat.succ_pos k))

lemma dom (x) : (a.data p x, u x) ∈ domain :=
  a.tube _ (h.reg.range x) _ (((norm_le_jnorm ..).trans (h.bound x)).trans (h.reg.small _))

public lemma sliced (x) : Sliced (metric p u x) :=
  (h.dom x).2

lemma field_sample (x) :
    sample (theta s p) (field p u) x = snap (a.data p x) (u x, grad u x) :=
  field_snap _ _ (h.reg.proto_sm.contDiffAt.differentiableAt (by decide))
    ((h.cd.of_le a.two).contDiffAt.differentiableAt (by decide))

lemma sample_dist (x) :
    dist (sample (theta s p) (field p u) x) (stationSample s.g s.S x) ≤
      p.δ (x 0) + dist (a.data p x) (stat s a.χ x) := by
  let z := a.data p x
  rw [h.field_sample]
  refine (dist_triangle _ z.1 _).trans (add_le_add ?_ ?_)
  · rw [snap, Prod.dist_eq, dist_self]
    exact max_le (h.reg.pos _).le (by rw [add_comm, dist_add_self_left]; exact h.jet x)
  · rw [@Prod.dist_eq Sample]; exact le_max_left ..

public lemma metric_dist (x) :
    dist (metric p u x) (s.g x) ≤
      p.δ (x 0) + dist (a.data p x) (stat s a.χ x) := by
  refine le_trans ?_ (h.sample_dist x)
  rw [metric, ← full_stat a.tune.station a.χ x, isometry_full.dist_eq,
    @Prod.dist_eq Param]
  refine le_max_of_le_right ?_
  rw [Prod.dist_eq]
  exact le_max_left ..

lemma low : ContDiff ℝ 12 (field p u) ∧
    ∀ x, jnorm 12 (field p u) x ≤ a.B + a.η := by
  have cu : ContDiff ℝ 12 u := h.cd.of_le (Nat.cast_le.mpr a.twelve)
  have cp : ContDiff ℝ 12 (proto p) := h.reg.proto_sm.of_le (by decide)
  refine ⟨field_cd cp cu, fun x => ?_⟩
  exact (jnorm_add (k := 12) cp.contDiffAt cu.contDiffAt).trans (add_le_add
    ((jnorm_mono (a.twelve.trans (Nat.le_add_right _ 3))).trans
      ((h.reg.parts _ x).1.trans (h.reg.bound x)))
    ((jnorm_mono a.twelve).trans ((h.bound x).trans (h.reg.small _))))

public lemma residual_closure (hx : x ∈ Metric.thickening (w/2) s.K) :
    p.residual s (metric p u) x =
      full (f x • bias (a.data p x) - bias (a.data p x)) := by
  refine (residual_field (h.reg.proto_sm.contDiffAt.of_le (by decide))
    (h.cd.contDiffAt.of_le a.two) (h.reg.sigma.contDiffAt.of_le (by decide))
    _ a.b (a.tune.off x hx)).trans ?_
  change full ((wave a.b).resid (a.data p) u x - bias (a.data p x)) = _
  rw [h.equation, Chart.force, a.tune.mask_one x hx, mul_one]

end Solution

lemma Chart.samples (a : Chart k s w) (p : Row) :
    ∃ C : Set Sample, IsCompact C ∧ (∀ z ∈ C, Sliced (full z.2.1)) ∧
      ∀ f u, Solution a p f u → ∀ x, sample (theta s p) (field p u) x ∈ C := by
  have c : Continuous (fun d : Data × Jet1 Sym => snap d.1 d.2) :=
    continuous_fst.fst.fst.prodMk (continuous_fst.fst.snd.add continuous_snd)
  refine ⟨_, (a.compact.prod (isCompact_closedBall 0 a.η)).image c, ?_, fun f u h x => ?_⟩
  · rintro _ ⟨⟨z, j⟩, ⟨hz, hj⟩, rfl⟩
    exact (a.tube z hz j.1 ((norm_fst_le j).trans (mem_closedBall_zero_iff.mp hj))).2
  · exact ⟨(_, _), ⟨h.reg.range x,
      mem_closedBall_zero_iff.mpr ((h.jet x).trans (h.reg.small _))⟩, (h.field_sample x).symm⟩

/-! ### Buffer match -/

/-- Comparisons for buffer match alone. -/
public structure Buffer (a : Chart k s w) (b o : ℝ) (p : Row) : Prop where
  radius : b ∈ Ioo 0 (1/2)
  exact : ∀ x ∈ Metric.thickening w s.K, x 0 < o → rad (sp x) ≤ b →
    p.residual s p.g x = 0
  temporal {f : X → ℝ} {u : X → Sym} : Solution a p f u → ∀ x, rad (sp x) = b →
    (Cone.ofSlice (metric p u x)).temporal (grad (fun y => rad (sp y)) x)

/-- Comparisons on an individual sufficiently late readiness-row. -/
structure GateRow (a : Chart k s w) (R : Region) (b o : ℝ) (p : Row) : Prop
    extends Buffer a b o p where
  station : Station k s
  slow : SlowPast s.P (a.data p)
  gate : GateChoice s.P s.g s.src s.K (w/2) b R
  mu : ∀ x, x 0 < o → p.μ x = p.Λ
  constraint : ∀ x ∈ Metric.thickening w s.K, x 0 < o → rad (sp x) ≤ b →
    Ein.C s.S (p.physical p.g) x = 0
  outflow {f : X → ℝ} {u : X → Sym} : Solution a p f u → ∀ x ∈ R.K, x ∉ R.inflow →
    ∀ z, (Cone.ofSlice (metric p u x)).causal z → fderiv ℝ R.rho x z ≤ 0
  compare : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ x, x 0 ≤ T →
    p.δ (x 0) + dist (a.data p x) (stat s a.χ x) < ε

lemma Chart.gateRow [CollectionAPI] (hs : Station k s) (a : Chart k s w) (h : Ready k s w R b o q) :
    ∀ᶠ i in atTop, GateRow a R b o (q i) := by
  have st := a.tune.station
  obtain ⟨r, rp, sph⟩ := CollectionAPI.sphere_tolerance st.period_pos st.per.time
    st.cd.continuous st.sliced h.radius.1 h.temporal
  obtain ⟨t, tp, out⟩ := h.gate.outflow
  have lim : Tendsto (fun v => (q v.1).δ (v.2 0) + dist (a.data (q v.1) v.2) (stat s a.χ v.2))
      past (𝓝 0) :=
    add_zero (0 : ℝ) ▸ (h.small.comp tendsto_past_time).add
      ((a.data_tracks h).tendsto_dist st.period_pos)
  have ev : ∀ᶠ i in atTop, ∀ x,
      (q i).δ (x 0) + dist (a.data (q i) x) (stat s a.χ x) < min r t :=
    eventually_past (lim.eventually (gt_mem_nhds (lt_min rp tp)))
  filter_upwards [h.exact, ev, (a.data_tracks h).slow] with i ex near slow
  refine ⟨⟨h.radius, fun _ hx ht hr => (ex _ hx ht hr).1, ?_⟩, hs, slow, h.gate, h.mu i,
    fun _ hx ht hr => (ex _ hx ht hr).2, ?_, fun ε he =>
    eventually_past_launch (p := fun i x =>
      (q i).δ (x 0) + dist (a.data (q i) x) (stat s a.χ x) < ε)
      (lim.eventually (gt_mem_nhds he)) i⟩
  · exact fun hu x hx => sph x hx _ (hu.sliced x)
      ((hu.metric_dist x).trans_lt (lt_min_iff.mp (near x)).1)
  · exact fun hu x hx no => out x hx no _ (hu.sliced x)
      ((hu.metric_dist x).trans_lt (lt_min_iff.mp (near x)).2)

namespace Buffer
variable (g : Buffer a b o p)
include g

lemma force_zero (h : Regular a p) (ht : x 0 < o) (hr : rad (sp x) ≤ b) :
    a.force p f x = 0 := by
  unfold Chart.force
  by_cases hx : x ∈ Metric.thickening w s.K
  · have z := g.exact x hx ht hr
    simp only [h.residual_eq, map_neg, neg_eq_zero] at z
    rw [full_injective (z.trans (map_zero full).symm), smul_zero]
  · have z := (a.tune.mask_zero x (((norm_le_rad _).trans hr).trans g.radius.2.le) hx).eq_of_nhds
    rw [z, Pi.zero_apply, mul_zero, zero_smul]

lemma buffer [FinitePropagation] {τ} (h : Started a p τ u)
    (ht : x 0 < o) (hr : rad (sp x) ≤ b) : u x = 0 := by
  let K := {y : X | y 0 < o ∧ rad (sp y) ≤ b}
  have dep : Depends ((wave a.b).metric (a.data p) u) K {y | y 0 < τ} :=
    Depends.cylinder _ _ _ _ g.radius.1 fun y _ hy =>
      ⟨h.sliced y, g.temporal h.toSolution y hy⟩
  refine ((wave a.b).unique (v := fun _ => 0) dep
    (fun _ _ => h.reg.smooth.contDiffAt.of_le (by decide))
    (fun _ _ => h.smooth.contDiffAt.of_le (by decide)) (fun _ _ => contDiffAt_const)
    (fun y _ => h.dom y) (fun y _ => a.zero (h.reg.range y)) ?_ ?_ x ⟨ht, hr⟩).1
  · intro y hy
    rw [h.equation, g.force_zero h.reg hy.1 hy.2, Wave.resid, wavePrincipal_const,
      grad_const, wave_zero, sub_zero]
  · intro y hy
    have e : u =ᶠ[𝓝 y] (fun _ => 0) :=
      ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds hy.2)).mono fun _ => h.early _
    exact ⟨e.eq_of_nhds, grad_congr e⟩

end Buffer

namespace GateRow
variable (g : GateRow a R b o p)
include g

lemma inflow_buffer (ht : x 0 < o) (hx : x ∈ R.K) (hin : x ∈ R.inflow) :
    ∀ᶠ y in 𝓝 x, y 0 < o ∧ rad (sp y) ≤ b :=
  ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds ht)).and
    ((continuous_rad.comp continuous_sp).continuousAt.eventually
      (ge_mem_nhds (g.gate.inflow x hx hin)))

lemma inner_collar (hx : x ∈ R.band o 0) :
    ∀ᶠ y in 𝓝 x, y 0 < o ∧ y ∈ Metric.thickening (w/2) s.K :=
  ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds hx.1)).and
    (Metric.isOpen_thickening.eventually_mem (g.gate.in_collar hx.2))

lemma residual (h : Solution a p f u) (hx : x ∈ R.band o 0) :
    Ein.FΛ p.Λ s.S (phys p.σ (field p u)) =ᶠ[𝓝 x]
      (fun y => full (f y • bias (a.data p y) - bias (a.data p y))) := by
  filter_upwards [g.inner_collar hx] with y hy
  rw [← g.mu y hy.1]
  exact h.residual_closure hy.2

end GateRow

/-! ### Slow jet growth in the gate input -/

section
variable {I : Type} {l : Filter I} {X₀ : I → X} (ht : ∀ᶠ i in l, X₀ i 0 ≤ o)

variable (slow : SlowPast s.P (a.data p))
include ht slow

omit [NFAPI] in
lemma data_slow (r : Regular a p) (m : ℕ) :
    Slow l (fun i => X₀ i 0) (fun i => jnorm m (a.data p) (X₀ i)) :=
  (slow.jnorm_slow a.tune.station.period_pos r.per r.smooth o m).comp
    (tendsto_principal.mpr ht)

lemma mismatch_slow (r : Regular a p) (T : I → ℝ) :
    SlowJet ∞ l (fun i => X₀ i 0)
      (fun i y => full (taper (T i) y • bias (a.data p y) - bias (a.data p y))) X₀ := by
  have ta : SlowJet ∞ l (fun i => X₀ i 0) (fun i => taper (T i)) X₀ := by
    refine .of_slow_jnorm (.of_forall fun _ => (taper_sm _).contDiffAt) (fun m _ => ?_)
    obtain ⟨C, h⟩ := taper_bound m
    exact Slow.of_bound (.of_forall fun i =>
      (Real.norm_of_nonneg (jnorm_nonneg ..)).trans_le (h _ _))
  have da : SlowJet ∞ l (fun i => X₀ i 0) (fun _ => a.data p) X₀ :=
    .of_slow_jnorm (.of_forall fun _ => r.smooth.contDiffAt) fun m _ => data_slow ht slow r m
  obtain ⟨C, c⟩ := taper_bound 0
  have mem i : taper (T i) (X₀ i) ∈ Metric.closedBall (0 : ℝ) C :=
    mem_closedBall_zero_iff.mpr ((norm_le_jnorm ..).trans (c _ _))
  have d (z : ℝ × Data) (hz : z ∈ Metric.closedBall (0 : ℝ) C ×ˢ a.K) :
      ContDiffAt ℝ ∞ (fun y => y.1 • bias y.2 - bias y.2) z := by
    have b := (bias_smooth (a.zero hz.2).1).fun_comp z contDiffAt_id.snd
    exact (contDiffAt_id.fst.fun_smul b).sub b
  exact ((ta.prodMk da).postCompact ((isCompact_closedBall _ _).prod a.compact)
    d (.of_forall fun i => ⟨mem i, r.range _⟩)).clm full

end

/-! ### Producing the gate input -/

def window (o : ℝ) (T : ℕ → ℝ) : Band := ⟨fun n => T n - 1, o⟩

namespace Trail

variable {T : ℕ → ℝ} {z : ℕ → X → Sym} {v : X → Sym}
  (h : Trail a p T z v) (g : GateRow a R b o p)
include h

lemma member {d : X → Sym}
    (m : Member R (window o T) (field p v) (fun n => field p (z n)) d x) :
    x ∈ R.K ∧ ∃ f u, Solution a p f u ∧ d = field p u := by
  rcases m with ⟨rfl, hx⟩ | ⟨n, rfl, hx⟩
  · exact ⟨hx.2, _, _, h.final, rfl⟩
  · exact ⟨hx.2, _, _, (h.started n).toSolution, rfl⟩

include g

lemma residual (m : ℕ) :
    SlowOn ((window o T).zone R 0) (fun n =>
      jnorm m (Ein.FΛ p.Λ s.S (phys p.σ (field p (z n))))) := by
  let l := Filter.principal {i : ℕ × X | i.2 ∈ (window o T).zone R 0 i.1}
  have ht : ∀ᶠ i in l, i.2 0 ≤ o := eventually_principal.mpr fun _ hi => hi.1.2.le
  have hs : SlowJet ∞ l (fun i => i.2 0)
      (fun i => Ein.FΛ p.Λ s.S (phys p.σ (field p (z i.1)))) Prod.snd :=
    (mismatch_slow ht g.slow h.final.reg (fun i => T i.1)).congr
      (eventually_principal.mpr fun i hi =>
        (g.residual (h.started i.1).toSolution ⟨hi.1.2, hi.2⟩).symm)
  exact hs.slow_jnorm m (finite _)

variable [FinitePropagation]

lemma feed (m : ℕ) :
    SlowOn ((window o T).feed R) (fun n => jnorm m (field p (z n))) := by
  let l := Filter.principal {i : ℕ × X | i.2 ∈ (window o T).feed R i.1}
  have ht : ∀ᶠ i in l, i.2 0 ≤ o := eventually_principal.mpr fun _ hi => hi.1.1.2.le
  refine (data_slow ht g.slow h.final.reg m).of_le_real (eventually_principal.mpr ?_)
  rintro ⟨n,x⟩ hx
  have zero : z n =ᶠ[𝓝 x] 0 := by
    rcases hx.2 with hi | hlo
    · exact (g.inflow_buffer hx.1.1.2 hx.1.2 hi).mono fun _ hy =>
        g.buffer (h.started n) hy.1 hy.2
    · have lt : x 0 < T n := hlo.trans_lt (sub_lt_self _ zero_lt_one)
      exact ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds lt)).mono
        fun _ => (h.started n).early _
  have e : field p (z n) =ᶠ[𝓝 x] proto p :=
    zero.mono fun y hy => by rw [field, hy, Pi.zero_apply, add_zero]
  change ‖jnorm m (field p (z n)) x‖ ≤ _
  rw [jnorm_congr e, Real.norm_of_nonneg (jnorm_nonneg ..)]
  exact (h.final.reg.parts m x).1

omit g in
public lemma buffer (g : Buffer a b o p) (ht : x 0 < o) (hr : rad (sp x) ≤ b) :
    metric p v x = p.g x := by
  have vz : v x = 0 :=
    tendsto_nhds_unique (h.lim x) (tendsto_const_nhds.congr
      fun n => (g.buffer (h.started n) ht hr).symm)
  rw [metric_eq h.final.reg.symm, vz, map_zero, add_zero]

lemma inflow (hx : x ∈ R.band o 0) (hin : x ∈ R.inflow) :
    ∀ᶠ y in 𝓝 x, Ein.C s.S (phys p.σ (field p v)) y = 0 := by
  have hb := g.inflow_buffer hx.1 hx.2 hin
  have e : phys p.σ (field p v) =ᶠ[𝓝 x] p.physical p.g :=
    hb.mono fun y hy => congrArg (Real.exp (p.σ y) • ·) (h.buffer g.toBuffer hy.1 hy.2)
  filter_upwards [e.eventuallyEq_nhds, hb, g.inner_collar hx] with y he hy hc
  have wd := half_lt_self a.tune.pos
  exact (Ein.C_congr .rfl he).trans
    (g.constraint y (Metric.thickening_mono wd.le _ hc.2) hy.1 hy.2)

lemma gate_input :
    Approximation p.Λ R (window o T) s.S p.σ p.lam (field p v)
      (fun n => field p (z n)) (stationSample s.g s.S) where
  regular _ _ := ⟨a.tune.station.settings_sm.contDiffAt, h.final.reg.sigma.contDiffAt⟩
  potential _ hx := ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds hx.1)).mono
    fun y hy => by rw [Row.lam, g.mu y hy]
  bounded := ⟨a.B, fun x _ =>
    (h.final.reg.parts 1 x).2.trans ((jnorm_mono (Nat.succ_pos _)).trans (h.final.reg.bound x))⟩
  slow m := by
    have ht : ∀ᶠ x in Filter.principal (R.band o 0), (id x : X) 0 ≤ o :=
      eventually_principal.mpr fun _ hx => hx.1.le
    exact (data_slow ht g.slow h.final.reg m).of_le_real (.of_forall fun x =>
      (Real.norm_of_nonneg (jnorm_nonneg ..)).trans_le (h.final.reg.parts m x).2)
  lo := tendsto_atBot_mono (fun _ => (sub_lt_self _ zero_lt_one).le) h.time
  smooth n _ _ := (field_cd h.final.reg.proto_sm (h.started n).smooth).contDiffAt
  feed := h.feed g
  lim x _ := tendsto_const_nhds.add (h.lim x)
  cd _ _ m := by
    obtain ⟨_, _, _, hu, rfl⟩ := h.member m
    exact hu.low.1.contDiffAt
  low := ⟨a.B + a.η, fun _ x m => by
    obtain ⟨_, _, _, hu, rfl⟩ := h.member m
    exact hu.low.2 x⟩
  solves _ hx := (g.residual h.final hx).mono fun y he => by
    simpa only [one_smul, sub_self, map_zero] using he
  residual := h.residual g
  compact := by
    obtain ⟨C, c, d, mem⟩ := a.samples p
    refine ⟨C, c, d, fun _ x m => ?_⟩
    obtain ⟨_, _, _, hu, rfl⟩ := h.member m
    exact mem _ _ hu x
  outflow _ x m := by
    obtain ⟨hx, _, _, hu, rfl⟩ := h.member m
    exact g.outflow hu x hx
  inflow _ := h.inflow g
  compare ε he := by
    obtain ⟨t, ht⟩ := g.compare ε he
    refine ⟨t, fun _ x m hx => ?_⟩
    obtain ⟨_, _, _, hu, rfl⟩ := h.member m
    exact (hu.sample_dist x).trans (ht x hx).le
  metric := (gate_profiles g.station a.tune.rich g.gate).1
  constraint := (gate_profiles g.station a.tune.rich g.gate).2

end Trail

theorem Chart.success [CollectionAPI] [FinitePropagation] (hs : Station k s)
    (a : Chart k s w) (h : Ready k s w R b o q) :
    ∀ᶠ i in atTop, ∀ T z v, Trail a (q i) T z v →
      Success s w R b o (q i) (metric (q i) v) := by
  filter_upwards [a.gateRow hs h] with i g
  intro T z v t
  refine ⟨t.final.sliced, fun x hx => ?_, fun _ => t.buffer g.toBuffer,
    fun r hr _ hd => ⟨_, _, _, _, _, _, _, t.gate_input g,
      ⟨r, hr, hd⟩, fun _ _ => ⟨.rfl, .rfl⟩⟩⟩
  rw [t.final.residual_closure hx, one_smul, sub_self, map_zero]

end

/-!
## The auxiliary Einstein solver

Apply `WPAPI` to the damped correction problem.
We fix uniform neighborhoods of acceptance along with the stationary
damping choices. A row earns a *certificate* by being sufficiently
small and possessing an ancient correction obtained as a limit of
tapered corrections (taper starts tend to −∞). This suffices for
activation of the solver, independently of gate or sequence. Any
certified choice enjoys continuous dependence; ready sequences eventually
have certificates, and the gate conclusions hold there for any certified
choice.
-/

section

open PDE Einstein _root_.Set _root_.Filter
open scoped Topology Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix
set_option synthInstance.maxSize 1024

variable {k : ℕ} {s : Site} {p : Row} {x : X}
  {w b o : ℝ} {R : Region} {q : ℕ → Row}

namespace Chart

variable (a : Chart k s w) [NFAPI]

@[expose]
public def bg (p : Row) (x : X) : Coeff Sym :=
  background (wave a.b) (a.data p x) (grad (a.data p) x)

@[expose]
public def target (x : X) : Coeff Sym := reference s a.b a.χ x

lemma background_station (x) :
    background (wave a.b) (stat s a.χ x) (grad (stat s a.χ) x) = a.target x := by
  have hz := safe_stat a.tune.station a.χ
  have inv := inverse_stat a.tune.station a.χ
  have pr (y) : principal (wave a.b) (stat s a.χ y, 0) = inverse s y := by
    change invMetric (_ + 0) = _
    rw [add_zero]
    exact inv y
  have cd := a.stat_regular.2.differentiable (by simp)
  rw [background_eq _ _ (cd x), pr, funext pr]
  · have e : stateDrift (wave a.b) (stat s a.χ x) =
        lin (stat s a.χ x) - a.χ x • damp a.b (inverse s x) := by
      rw [← inv]
      exact src_lin (hz x) _
    rw [e]
    rfl
  · exact dom_zero (hz x)

public structure Small (ε : ℝ) (p : Row) : Prop where
  delta : ∀ t, p.δ t ≤ ε
  dist : ∀ x, dist (a.bg p x) (a.target x) ≤ ε

public lemma Small.relax {a : Chart k s w} {ε ε'} (h : a.Small ε p) (le : ε ≤ ε') : a.Small ε' p :=
  ⟨fun t => (h.delta t).trans le, fun x => (h.dist x).trans le⟩

lemma small {ε} (hε : 0 < ε) : ∃ r > 0, ∀ {p}, Trial a r p → a.Small ε p := by
  have hp := a.tune.station.period_pos
  let dz (p : Row) (x) : Jet1 Data := (a.data p x, grad (a.data p) x)
  let ds (x) : Jet1 Data := (stat s a.χ x, grad (stat s a.χ) x)
  obtain ⟨bi, cd⟩ := a.stat_regular
  have gd : (0 : ℕ∞ω) + 1 ≤ (k + 4 : ℕ) := by
    rw [zero_add]
    exact_mod_cast Nat.succ_pos _
  have cp : IsCompact (range ds) :=
    (bi.prodMk bi.grad).isCompact_range hp (cd.continuous.prodMk
      (continuous_iff_continuousAt.mpr fun _ =>
        (cd.contDiffAt.grad gd).continuousAt))
  let f (z : Jet1 Data) := background (wave a.b) z.1 z.2
  have c : ∀ y ∈ range ds, ContinuousAt f y := by
    rintro _ ⟨x, rfl⟩
    exact (smooth_background (wave a.b)
      (dom_zero (safe_stat a.tune.station a.χ x)) _).continuousAt
  obtain ⟨r, hr, near⟩ := Metric.uniformity_basis_dist_le.mem_iff.mp
    (cp.uniformContinuousAt_of_continuousAt f c (Metric.dist_mem_uniformity hε))
  refine ⟨min r ε, lt_min hr hε, fun {p} h =>
    ⟨fun t => (h.small t).trans (min_le_right ..), fun x => ?_⟩⟩
  have hi : dist (dz p x) (ds x) ≤ r := by
    refine le_trans ?_ (min_le_left _ ε)
    rw [Prod.dist_eq]
    refine max_le (h.dist x) ?_
    have gs : grad (a.data p - stat s a.χ) x = grad (a.data p) x - grad (stat s a.χ) x :=
      funext fun _ => pd_sub (h.smooth.differentiable (by decide) x)
        (cd.differentiable (by simp) x)
    change dist (grad (a.data p) x) (grad (stat s a.χ) x) ≤ _
    rw [dist_eq_norm, ← gs]
    exact le_trans ((pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun i =>
      (norm_pd_le i _ x).trans (fderiv_le_jnorm (Nat.succ_pos _))) (h.close x)
  rw [← a.background_station, dist_comm]
  have hn := near (a := (ds x, dz p x)) ((dist_comm _ _).trans_le hi)
  exact le_of_lt (hn ⟨x, rfl⟩)

public structure Cert (ε : ℝ) (p : Row) (v : X → Sym) : Prop where
  small : a.Small ε p
  trail : ∃ T z, Trail a p T z v

variable {a} in
public lemma Cert.final {ε v} (h : a.Cert ε p v) :
    Solution a p (fun _ => 1) v := by
  obtain ⟨_, _, t⟩ := h.trail
  exact t.final

@[expose]
public def Continuity (ε : ℝ) : Prop :=
  ∀ {q : ℕ → Row} {p u v}, (∀ i, a.Cert ε (q i) (u i)) → a.Cert ε p v →
    (∀ x, Tendsto (fun i => a.data (q i) x) atTop (𝓝 (a.data p x))) →
    TendsCOn k atTop u v univ

omit [NFAPI] in
include a in
public lemma order : 2 ≤ k := le_trans (by decide) a.tune.station.order

public lemma continuity [WPAPI] : ∃ ε, 0 < ε ∧ a.Continuity ε := by
  obtain ⟨ε, hε, h⟩ := WPAPI.continuity (wave a.b) a.compact (fun _ => a.zero)
    (a.tune.stable 0 (Nat.zero_le _)) a.B
  refine ⟨ε, hε, ?_⟩
  intro q p u v hu hv t
  have r := hv.final.reg
  refine h a.order (r.smooth.of_le (by simp)) r.per r.range ?_ hv.small.dist
    (hv.final.cd.of_le a.two) hv.final.per ?_ ?_ t ?_
  · intro x
    exact (jnorm_mono (by omega : 1 ≤ k + 4)).trans (r.bound x)
  · intro x
    exact (jnorm_mono (a.order.trans (Nat.le_succ _))).trans
      ((hv.final.bound x).trans (hv.small.delta _))
  · exact Eventually.of_forall fun i => ⟨(hu i).final.cd, (hu i).final.per,
      fun x => ((hu i).final.bound x).trans ((hu i).small.delta _)⟩
  · intro x
    have eq (i) := (hu i).final.equation
    simp only [eq, hv.final.equation, Chart.force]
    exact tendsto_const_nhds.smul ((bias_smooth (r.safe x)).continuousAt.tendsto.comp (t x))

section
omit [NFAPI]

lemma point {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → X → E} {v m} (h : TendsCAt m atTop u v x) :
    Tendsto (fun i => u i x) atTop (𝓝 (v x)) :=
  h.tendsto_apply tendsto_const_nhds

lemma gradient {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → X → E} {v m} (n : ℕ∞ω) (h : TendsCAt m atTop u v x) (hle : n + 1 ≤ m) :
    TendsCAt n atTop (fun i => grad (u i)) (grad v) x :=
  (h.fderiv_right hle).clm gradRead

public lemma data_tends
    (g : TendsCAt k atTop (fun i => (q i).g) p.g x)
    (dσ : TendsCAt 1 atTop (fun i => (q i).dσ) p.dσ x)
    (lam : TendsCAt 0 atTop (fun i => (q i).lam) p.lam x) :
    Tendsto (fun i => a.data (q i) x) atTop (𝓝 (a.data p x)) := by
  have v := g.clm pack
  have dv := gradient 1 v (by exact_mod_cast a.order)
  have ddv := gradient 0 dv (by simp)
  have ddσ := gradient 0 dσ (by simp)
  have t : Tendsto (fun i => theta s (q i) x) atTop (𝓝 (theta s p x)) :=
    tendsto_const_nhds.prodMk_nhds
      ((point lam).prodMk_nhds ((point dσ).prodMk_nhds (point ddσ)))
  exact (t.prodMk_nhds ((point v).prodMk_nhds (point dv))).prodMk_nhds
    ((point ddv).prodMk_nhds tendsto_const_nhds)

end

/-- Smooth starts with one extra derivative under control. -/
def Starts (p : Row) : Prop :=
  ∀ T : ℝ, ∃ u, Started a p T u ∧ ∀ x, jnorm (k + 2) u x ≤ p.δ (x 0)

omit [NFAPI] in
lemma cost {C D m : ℝ} (hC : 0 < C) (hD : 0 < D) (hm : 0 ≤ m)
    (hi : m ≤ 1 / (C * D)) : C * (D * m ^ 2) ≤ m :=
  calc C * (D * m ^ 2) = (m * (C * D)) * m := by ring
    _ ≤ _ := mul_le_of_le_one_left hm ((le_div_iff₀ (mul_pos hC hD)).mp hi)

lemma starts [WPAPI] :
    ∃ r > 0, ∀ {p}, Trial a r p → a.Starts p := by
  have hk : 30 ≤ k + 4 := by have := a.tune.station.order; omega
  obtain ⟨ε, hε, C, hC, solve⟩ := WPAPI.solve (wave a.b) a.compact
    (fun _ hz => ⟨a.zero hz, wave_zero ..⟩) hk a.tune.stable a.B
  obtain ⟨D, hD, force⟩ := a.force_bound
  obtain ⟨σ, hσ, sm⟩ := a.small hε
  refine ⟨min (min a.η σ) (min (1 / (C * D)) (1 / (1 * D))),
    lt_min (lt_min a.pos hσ) (by positivity), ?_⟩
  intro p h T
  have r : Regular a p := h.relax (min_le_of_left_le (min_le_left ..))
  have hs := sm (h.relax (min_le_of_left_le (min_le_right ..)))
  have hδ t := le_min_iff.mp (le_min_iff.mp (h.small t)).2
  have spend t := cost hC hD (h.pos t).le (hδ t).1
  have pay t := cost zero_lt_one hD (h.pos t).le (hδ t).2
  have early (x : X) (hx : x 0 < T) : a.force p (taper T) x = 0 := by
    rw [Chart.force, taper_zero hx, zero_mul, zero_smul]
  let d (t) := D * p.δ t ^ 2
  have mono : Monotone d := fun _ _ hxy =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (r.pos _).le (r.mono hxy) 2) hD.le
  have small (t) : d t ≤ ε := by
    have e := pay t
    rw [one_mul] at e
    exact e.trans (hs.delta t)
  obtain ⟨u, sm, per, zero, -, eq, bound⟩ := solve r.smooth r.per r.range r.bound hs.dist
    (r.force_sm T) (r.force_per T) early mono small (force _ r T)
  have ub (x) : jnorm (k + 2) u x ≤ p.δ (x 0) := (bound x).trans (spend _)
  exact ⟨u, ⟨⟨r, sm.of_le (finite _), per,
    fun x => (jnorm_mono (Nat.le_succ _)).trans (ub x), eq⟩, sm, zero⟩, ub⟩

lemma resid_tends {u : ℕ → X → Sym} {v}
    (t : TendsCAt 2 atTop u v x) (cd : ∀ i, ContDiffAt ℝ 2 (u i) x)
    (dom : (a.data p x, v x) ∈ domain) :
    Tendsto (fun i => (wave a.b).resid (a.data p) (u i) x) atTop
      (𝓝 ((wave a.b).resid (a.data p) v x)) := by
  have d := gradient 1 t (by decide)
  have dd := gradient 0 d (by simp)
  unfold Wave.resid
  apply Tendsto.sub
  · have pr : Tendsto (fun i => ((wave a.b).metric (a.data p) (u i) x)⁻¹) atTop
        (𝓝 (((wave a.b).metric (a.data p) v x)⁻¹)) :=
      (smooth_principal (wave a.b) dom).continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (point t))
    have e (i) := wave_hess (cd i)
    rw [wave_hess t.contDiffAt]
    simp only [e]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (pr.matrix_elem i j).smul
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (point dd) i) j)
  · have c : ContinuousAt (wave a.b).F ((a.data p x, v x), grad v x) := by
      refine ((wave a.b).smooth_F.contDiffAt ?_).continuousAt
      exact ((wave a.b).open_dom.prod isOpen_univ).mem_nhds ⟨dom, trivial⟩
    have l := (tendsto_const_nhds (x := a.data p x)).prodMk_nhds (point t)
    exact c.tendsto.comp (l.prodMk_nhds (point d))

lemma trail {T : ℕ → ℝ} {u : ℕ → X → Sym} {v}
    (h : ∀ i, Started a p (T i) (u i))
    (ht : Tendsto T atTop atBot)
    (t : TendsCOn (k + 1 : ℕ) atTop u v univ) : Trail a p T u v := by
  have lim (x) := t x trivial
  have bnd (x) : jnorm (k + 1) v x ≤ p.δ (x 0) := by
    have j : Tendsto (fun i => jnorm (k + 1) (u i) x) atTop (𝓝 (jnorm (k + 1) v x)) := by
      have tn : Tendsto (fun i : ℕ => (i, x)) atTop (atTop ×ˢ 𝓝 x) :=
        tendsto_id.prodMk tendsto_const_nhds
      have tj := ((lim x).tendsto_jnorm le_rfl).comp tn
      exact tj
    exact le_of_tendsto' j (fun i => (h i).bound x)
  have r := (h 0).reg
  refine ⟨⟨r, contDiff_iff_contDiffAt.mpr (fun x => (lim x).contDiffAt), ?_, bnd, ?_⟩, h, ht,
    fun x => point (lim x)⟩
  · intro τ hτ y n
    exact tendsto_nhds_unique_of_eventuallyEq (point (lim _)) (point (lim _))
      (Eventually.of_forall fun i => (h i).per τ hτ y n)
  · funext x
    have dom := a.tube _ (r.range x) _ ((norm_le_jnorm _ _ _).trans
      ((bnd x).trans (r.small _)))
    have res := a.resid_tends ((lim x).of_le a.two)
      (fun i => ((h i).cd.of_le a.two).contDiffAt) dom
    refine tendsto_nhds_unique_of_eventuallyEq res tendsto_const_nhds ?_
    filter_upwards [ht.eventually (taper_one x)] with i hi
    rw [(h i).equation, Chart.force, Chart.force, hi]

lemma cert_of_starts {ε} (hs : a.Starts p) (he : a.Small ε p) :
    ∃ v, a.Cert ε p v := by
  let T (n : ℕ) := -(n : ℝ)
  have ht : Tendsto T atTop atBot := tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  choose u h bound using fun n => hs (T n)
  obtain ⟨v, α, ha, t⟩ := TendsCOn.ascoli_seq (u := u) (s := univ) (k := k + 1)
    (fun _ _ => ⟨ε, Eventually.of_forall fun z =>
      ⟨((h z.1).smooth.of_le (by simp)).contDiffAt,
        (bound z.1 z.2).trans (he.delta _)⟩⟩)
  exact ⟨v, he, T ∘ α, _, a.trail (fun i => h (α i)) (ht.comp ha.tendsto_atTop) t⟩

public lemma certified [WPAPI] {ε} (hε : 0 < ε) :
    ∃ r > 0, ∀ {p}, Trial a r p → ∃ v, a.Cert ε p v := by
  obtain ⟨r, hr, s⟩ := a.starts
  obtain ⟨r', hr', g⟩ := a.small hε
  exact ⟨_, lt_min hr hr', fun h => a.cert_of_starts
    (s (h.relax (min_le_left ..))) (g (h.relax (min_le_right ..)))⟩

open Classical in
def pick (ε : ℝ) (p : Row) : X → Sym :=
  if h : ∃ v, a.Cert ε p v then h.choose else 0

def solver (ε : ℝ) : Solver where
  solve p x := p.g x + full (a.pick ε p x)
  good p := ∃ v, a.Cert ε p v

variable {ε : ℝ}

lemma pick_cert (h : (a.solver ε).good p) : a.Cert ε p (a.pick ε p) := by
  change ∃ v, a.Cert ε p v at h
  rw [pick, dite_eq_left h]
  exact h.choose_spec

lemma pick_bound (ε : ℝ) (pos : ∀ t, 0 < p.δ t) :
    ContDiff ℝ k (a.pick ε p) ∧ PerOn univ (a.pick ε p) ∧
    ∀ x, jnorm k (a.pick ε p) x ≤ p.δ (x 0) := by
  by_cases h : ∃ v, a.Cert ε p v
  · have r := (a.pick_cert h).final
    exact ⟨r.cd.of_le (by exact_mod_cast Nat.le_succ k), r.per,
      fun x => (jnorm_mono (Nat.le_succ k)).trans (r.bound x)⟩
  · rw [pick, dite_eq_right h]
    refine ⟨contDiff_const, fun _ _ _ _ => rfl, fun x => ?_⟩
    rw [jnorm_zero_fun]
    exact (pos _).le

variable [WPAPI] [CollectionAPI] [FinitePropagation]

lemma result (hs : Station k s) (hε : 0 < ε) (h : Ready k s w R b o q) :
    Result k s w R b o q (a.solver ε) := by
  let g (i) := (a.solver ε).solve (q i)
  have pick (i) := a.pick_bound ε (h.pos i)
  have cd (i) : ContDiff ℝ k (g i) :=
    ((h.metric.smooth i).of_le (finite k)).add (full.contDiff.comp (pick i).1)
  have close (i x) : jnorm k (g i - (q i).g) x ≤ (q i).δ (x 0) := by
    have e : g i - (q i).g = fun y => full (a.pick ε (q i) y) :=
      funext fun y => add_sub_cancel_left _ _
    rw [e, jnorm_full (pick i).1.contDiffAt]
    exact (pick i).2.2 x
  refine ⟨cd, fun i => (h.metric.space i).add ((pick i).2.1.comp full), close, ?_, ?_⟩
  · refine (h.metric.of_le (by omega : k ≤ k+6)).approaches_close
      a.tune.station.period_pos cd ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.small.comp tendsto_past_time) (fun _ => jnorm_nonneg ..) (fun _ => close _ _)
  · obtain ⟨r, hr, hr'⟩ := a.certified hε
    filter_upwards [a.trial h hr, a.success hs h] with i tr ok
    have cert := hr' tr
    refine ⟨cert, ?_⟩
    obtain ⟨_, _, t⟩ := (a.pick_cert cert).trail
    have e : metric (q i) (a.pick ε (q i)) = (a.solver ε).solve (q i) :=
      funext (metric_eq t.final.reg.symm _)
    rw [← e]
    exact ok _ _ _ t

include a in
lemma exists_solver (hs : Station k s) : ∃ σ, Valid k s w σ := by
  obtain ⟨ε, hε, cont⟩ := a.continuity
  refine ⟨a.solver ε, a.result hs hε, ?_⟩
  intro q p hq hp g dσ lam
  have t := cont (fun i => a.pick_cert (hq i)) (a.pick_cert hp)
    (fun x => a.data_tends (g x trivial) (dσ x trivial) (lam x trivial))
  exact fun x hx => (g x hx).add ((t x hx).clm full)

end Chart

public theorem makeEinsteinAPI [NFAPI] [CoreAPI] [CollectionAPI] [DampingAPI]
    [WPAPI] [FinitePropagation] : EinsteinAPI := by
  constructor
  intro k s hs
  by_cases hr : Rich k s
  · filter_upwards [tune (regularSite hs) hr le_rfl (core hs)] with w hw
    obtain ⟨a, -⟩ := hw
    exact a.exists_solver hs
  · refine Eventually.of_forall fun _ => ⟨⟨Row.g, fun _ => False⟩, ?_, ?_⟩
    · intro _ _ _ _ h
      exact False.elim (hr (rich_of_ready h (regularSite hs)))
    · intro _ _ _ h
      exact False.elim h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gate.Auxiliary.Build.makeEinsteinAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.Build
