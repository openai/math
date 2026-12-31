module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.CurvatureFn

/-!
# Probe calculus

* Basic calculus of probes, i.e., pullback to an auxiliary parameter
  domain; keeping track of ordinary derivatives in convergence statements.
* Metric calculations (`Fields`); e.g., `fields_transfer` about
  pulling across a coordinate transformation.
* Ramification as a probe. How convergence for a function and its radial
  derivative implies convergence for all ordinary first derivatives (`Upgrade`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set SmoothBranching.Cartan Kerr SmoothBranching.Coord
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

open AP (depthVec)

/-!
## Smooth convergence after probing; two extra ordinary derivatives

If curves or fields converge with ramification in the depth variable, we
cannot immediately take an ordinary transverse derivative and keep such
convergence. We therefore *also* control certain unramified derivatives.
For the metric we track through second order.

A probe is just precomposition by an auxiliary parameterization (e.g. with
ramification) that can depend on the sequence index. We track convergence of
a two-jet after this precomposition. One can compose fields as usual, using
for the second field the probe pushed forward by the first.
-/
section

/-- For convergence of families including their reference index. -/
structure Root (ι : Type) where
  l : Filter ι
  ref : ι
  has : pure ref ≤ l

/-- Probing functions on E near p ∈ A. -/
structure Probe (ι A E : Type) where
  r : Root ι
  p : A
  atPt : ι → A → E

variable {ι A E F G : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k j : ℕ∞ω}

namespace Root

abbrev At (r : Root ι) (k : ℕ∞ω) (f : ι → E → F) (p : E) :=
  TendsCAt k r.l f (f r.ref) p

lemma focus (r : Root ι) {X : Type} (u : Filter X) :
    Tendsto (fun x => (r.ref, x)) u (r.l ×ˢ u) :=
  (tendsto_const_pure.mono_right r.has).prodMk tendsto_id

lemma changeAt (r : Root ι) {f g : ι → E → F} {p : E}
    (h : r.At k f p) (e : ∀ᶠ z in r.l ×ˢ 𝓝 p, f z.1 z.2 = g z.1 z.2) :
    r.At k g p :=
  h.congr e ((r.focus _).eventually e)

section
variable {κ : Type} {l : Filter κ} {b : κ → ι} {c : ι}

/-- Use when a family has a separately given reference. -/
def adjoin (l : Filter κ) (b : κ → ι) (c : ι) : Root ι :=
  ⟨map b l ⊔ pure c, c, le_sup_right⟩

lemma tendsto_adjoin : Tendsto b l (adjoin l b c).l := le_sup_left

lemma ev_adjoin {X : Type} {u : Filter X} {P : ι × X → Prop}
    (h : ∀ᶠ p in l ×ˢ u, P (b p.1, p.2))
    (hc : ∀ᶠ x in u, P (c, x)) :
    ∀ᶠ p in (adjoin l b c).l ×ˢ u, P p := by
  rw [adjoin, sup_prod]
  refine ⟨?_, ?_⟩
  · rw [← map_id (f := u), prod_map_map_eq]
    exact h
  · filter_upwards [tendsto_fst.eventually (show ∀ᶠ i in pure c, i = c from rfl),
      tendsto_snd.eventually hc] with ⟨i, x⟩ rfl hp
    exact hp

lemma at_adjoin {f : ι → E → F} {p : E} (h : TendsCAt k l (fun i => f (b i)) (f c) p) :
    (adjoin l b c).At k f p where
  contDiffAt := h.contDiffAt
  eventually_contDiffAt hj hn := ev_adjoin (h.eventually_contDiffAt hj hn)
    ((h.contDiffAt.of_le hj).eventually hn)
  tendsto_jet n hn _ hS := ev_adjoin (h.tendsto_jet n hn hS)
    (h.contDiffAt.continuousAt_iteratedFDeriv hn hS)

end

end Root

namespace Probe

abbrev loc (s : Probe ι A E) := s.r.l ×ˢ 𝓝 s.p
abbrev base (s : Probe ι A E) := s.atPt s.r.ref s.p

/-- Compose the probe with f. -/
abbrev push (s : Probe ι A E) (f : ι → E → F) : Probe ι A F :=
  ⟨s.r, s.p, fun i y => f i (s.atPt i y)⟩

/-- Convergence after probing. -/
abbrev Val (s : Probe ι A E) (k : ℕ∞ω) (f : ι → E → F) :=
  s.r.At k (fun i x => f i (s.atPt i x)) s.p

/-- Ordinary differentiability at probed points. -/
abbrev Cd (s : Probe ι A E) (k : ℕ∞ω) (f : ι → E → F) :=
  ∀ᶠ z in s.loc, ContDiffAt ℝ k (f z.1) (s.atPt z.1 z.2)

/-- After probing, convergence of the one-jet. -/
structure One (s : Probe ι A E) (k : ℕ∞ω) (f : ι → E → F) : Prop where
  cd : s.Cd 1 f
  val : s.Val k f
  d : s.Val k fun i => fderiv ℝ (f i)

/-- Even the derivative passes the one-jet test. -/
structure Two (s : Probe ι A E) (k : ℕ∞ω) (f : ι → E → F) : Prop where
  one : s.One k f
  d : s.One k fun i => fderiv ℝ (f i)

variable {s : Probe ι A E} {f g : ι → E → F}

omit [NormedSpace ℝ A] in
lemma Cd.lower (h : s.Cd k f) (hj : j ≤ k) : s.Cd j f := h.mono fun _ h => h.of_le hj

lemma One.lower (h : s.One k f) (hj : j ≤ k) : s.One j f :=
  ⟨h.cd, h.val.of_le hj, h.d.of_le hj⟩

lemma Two.lower (h : s.Two k f) (hj : j ≤ k) : s.Two j f :=
  ⟨h.one.lower hj, h.d.lower hj⟩

lemma One.diff (h : s.One k f) :
    ∀ᶠ z in s.loc, DifferentiableAt ℝ (f z.1) (s.atPt z.1 z.2) :=
  h.cd.mono fun _ h => h.differentiableAt one_ne_zero

lemma Two.cd (h : s.Two k f) : s.Cd 2 f := by
  filter_upwards [h.one.cd, h.d.cd] with z hf hd
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, ⟨_, hf.eventually (by decide),
    fun y h =>
      ((show ContDiffAt ℝ 1 (f z.1) y from h).differentiableAt one_ne_zero).hasFDerivAt⟩, hd⟩

lemma One.congr (h : s.One k f)
    (e : ∀ᶠ z in s.loc, f z.1 =ᶠ[𝓝 (s.atPt z.1 z.2)] g z.1) :
    s.One k g := by
  refine ⟨?_, s.r.changeAt h.val ?_, s.r.changeAt h.d ?_⟩
  · filter_upwards [h.cd, e] with _ h e using h.congr_of_eventuallyEq e.symm
  · exact e.mono fun _ h => h.eq_of_nhds
  · exact e.mono fun _ h => h.fderiv_eq

lemma Two.congr (h : s.Two k f)
    (e : ∀ᶠ z in s.loc, f z.1 =ᶠ[𝓝 (s.atPt z.1 z.2)] g z.1) :
    s.Two k g :=
  ⟨h.one.congr e, h.d.congr (e.mono fun _ h => h.fderiv)⟩

lemma One.comp {g : ι → F → G}
    (hf : s.One k f) (hg : (s.push f).One k g) :
    s.One k (fun i x => g i (f i x)) := by
  refine ⟨?_, hg.val, s.r.changeAt (hg.d.clm_comp hf.d) ?_⟩
  · filter_upwards [hf.cd, hg.cd] with _ a b using b.comp _ a
  · filter_upwards [hf.diff, hg.diff] with _ a b using (fderiv_comp _ b a).symm

abbrev Converges (s : Probe ι A E) (k : ℕ∞ω) :=
  s.r.At k s.atPt s.p

lemma one_of_at (hs : s.Converges k)
    (hf : s.r.At (k+1) f s.base) : s.One k f where
  cd := (tendsto_fst.prodMk hs.tendsto).eventually
    (hf.eventually_contDiffAt le_add_self (by decide))
  val := hs.andThen (hf.of_le le_self_add)
  d := hs.andThen (hf.fderiv_right le_rfl)

lemma two_of_at (hs : s.Converges k) (hf : s.r.At (k+1+1) f s.base) : s.Two k f :=
  ⟨one_of_at hs (hf.of_le le_self_add), one_of_at hs (hf.fderiv_right le_rfl)⟩

lemma one_fixed (hs : s.Converges k) {g : E → F} (hg : ContDiffAt ℝ (k+1) g s.base) :
    s.One k (fun _ => g) := one_of_at hs hg.tendsCAt

lemma two_fixed (hs : s.Converges k) {g : E → F} (hg : ContDiffAt ℝ (k+1+1) g s.base) :
    s.Two k (fun _ => g) := two_of_at hs hg.tendsCAt

@[elab_without_expected_type]
lemma One.post (hf : s.One k f) {g : F → G} (hg : ContDiffAt ℝ (k+1) g (f s.r.ref s.base)) :
    s.One k (fun i x => g (f i x)) :=
  hf.comp (one_fixed hf.val hg)

lemma One.pair {g : ι → E → G} (hf : s.One k f) (hg : s.One k g) :
    s.One k (fun i x => (f i x, g i x)) where
  cd := by filter_upwards [hf.cd, hg.cd] with _ a b using a.prodMk b
  val := hf.val.prodMk hg.val
  d := by
    refine s.r.changeAt ((hf.d.prodMk hg.d).post
      (ContinuousLinearMap.prodL ℝ).contDiff.contDiffAt) ?_
    filter_upwards [hf.diff, hg.diff] with _ a b using (a.fderiv_prodMk b).symm

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma One.clm_comp {a : ι → E → G →L[ℝ] H} {b : ι → E → F →L[ℝ] G}
    (ha : s.One k a) (hb : s.One k b) :
    s.One k (fun i x => (a i x).comp (b i x)) :=
  (ha.pair hb).post (contDiffAt_fst.clm_comp contDiffAt_snd)

lemma One.sub (hf : s.One k f) (hg : s.One k g) :
    s.One k (fun i x => f i x - g i x) :=
  (hf.pair hg).post (contDiffAt_fst.sub contDiffAt_snd)

lemma Two.comp {g : ι → F → G}
    (hf : s.Two k f) (hg : (s.push f).Two k g) :
    s.Two k (fun i x => g i (f i x)) where
  one := hf.one.comp hg.one
  d := ((hf.one.comp hg.d).clm_comp hf.d).congr (by
    filter_upwards [hf.one.cd, hg.one.cd] with z a b
    filter_upwards [a.eventually (by decide), a.continuousAt.eventually
      (b.eventually (by decide))] with y a b using
        (fderiv_comp y (b.differentiableAt one_ne_zero) (a.differentiableAt one_ne_zero)).symm)

@[elab_without_expected_type]
lemma Two.post (hf : s.Two k f) {g : F → G}
    (hg : ContDiffAt ℝ (k+1+1) g (f s.r.ref s.base)) :
    s.Two k (fun i x => g (f i x)) :=
  hf.comp (two_fixed hf.one.val hg)

lemma Two.pair {g : ι → E → G} (hf : s.Two k f) (hg : s.Two k g) :
    s.Two k (fun i x => (f i x, g i x)) where
  one := hf.one.pair hg.one
  d := ((hf.d.pair hg.d).post
    (ContinuousLinearMap.prodL ℝ).contDiff.contDiffAt).congr (by
      filter_upwards [hf.one.cd, hg.one.cd] with z a b
      filter_upwards [a.eventually (by decide), b.eventually (by decide)] with y a b using
        ((a.differentiableAt one_ne_zero).fderiv_prodMk (b.differentiableAt one_ne_zero)).symm)

lemma One.fst {f : ι → E → F × G} (hf : s.One k f) :
    s.One k (fun i x => (f i x).1) :=
  hf.post contDiffAt_fst

lemma One.snd {f : ι → E → F × G} (hf : s.One k f) :
    s.One k (fun i x => (f i x).2) :=
  hf.post contDiffAt_snd

lemma two_of_d (hc : s.Cd 1 f) (hv : s.Val k f)
    (hd : s.One k (fun i => fderiv ℝ (f i))) : s.Two k f :=
  ⟨⟨hc, hv, hd.val⟩, hd⟩

end Probe

end

/-!
## Metric invariants after probing
-/
section

namespace Probe

variable {ι A E F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞ω} {s : Probe ι A (V 4)}

lemma val_clm {f : ι → V 4 → V 4 →L[ℝ] F}
    (h : ∀ i : Fin 4, s.Val k (fun c z => f c z (Pi.single i 1))) : s.Val k f := by
  let L (i : Fin 4) := ContinuousLinearMap.smulRightL ℝ (V 4) F (ContinuousLinearMap.proj i)
  have H : s.Val k (fun c z => ∑ i : Fin 4, L i (f c z (Pi.single i 1))) :=
    TendsCAt.sum fun i _ => (h i).clm (L i)
  refine s.r.changeAt H (.of_forall fun _ => ?_)
  ext v
  rw [sum_apply]
  exact (clm_apply_eq_sum _ v).symm

variable {f : ι → V 4 → F}

lemma two_of_pd (hc : s.Cd 2 f) (h : s.Val k f)
    (h₁ : ∀ i, s.Val k (fun c => pd i (f c)))
    (h₂ : ∀ i j, s.Val k (fun c => pd i (pd j (f c)))) : s.Two k f := by
  refine two_of_d (hc.lower (by decide)) h
    ⟨hc.mono (fun _ hc => hc.fderiv_right le_rfl), val_clm h₁,
      val_clm (fun i => val_clm (fun j => ?_))⟩
  exact s.r.changeAt (h₂ i j) (hc.mono fun _ hc => SmoothBranching.pd_pd_eq hc i j)

lemma One.pd_val (h : s.One k f) (i : Fin 4) : s.Val k (fun c => pd i (f c)) :=
  h.d.clm_apply (tendsCAt_const tendsto_const_nhds)

lemma Two.pdpd_val (h : s.Two k f) (i j : Fin 4) :
    s.Val k (fun c => pd i (pd j (f c))) :=
  s.r.changeAt ((h.d.pd_val i).clm_apply
    (tendsCAt_const (c₀ := Pi.single j 1) tendsto_const_nhds))
      (h.cd.mono fun _ hc => (SmoothBranching.pd_pd_eq hc i j).symm)

/-- Exactly the convergence data of the collar pack plus C² of the metrics at probes. -/
structure Fields (s : Probe ι A (V 4)) (k : ℕ∞ω) (c : ι → Cap) : Prop where
  g : s.Two k (fun i => (c i).g)
  d : s.Val k (fun i => (c i).d)

variable {c : ι → Cap}

lemma fields (hc : s.Cd 2 (fun i => (c i).g)) (h : s.Val k (fun i => pack (c i))) :
    s.Fields k c :=
  ⟨two_of_pd hc h.fst (fun i => h.snd.fst.apply i)
    (fun i j => (h.snd.snd.fst.apply i).apply j), h.snd.snd.snd⟩

lemma Fields.pack_val (h : s.Fields k c) : s.Val k (fun i => pack (c i)) :=
  h.g.one.val.prodMk ((TendsCAt.pi h.g.one.pd_val).prodMk
    ((TendsCAt.pi (fun i => TendsCAt.pi (h.g.pdpd_val i))).prodMk h.d))

lemma two_jac {Y : ι → V 4 → V 4} (h : s.Two k (fun i => fderiv ℝ (Y i))) :
    s.Two k (fun i => jacmat (Y i)) := by
  have e : (fun i => jacmat (Y i)) =
      (fun i z => (matCL 4 4).symm (fderiv ℝ (Y i) z)) := by
    funext i z
    rw [← matCL_jacmat, ContinuousLinearEquiv.symm_apply_apply]
  rw [e]
  exact h.post (matCL 4 4).symm.contDiff.contDiffAt

private def tm (ε : ℝ) (p : (ℝ × Mat 4 4) × Mat 4 4) : Mat 4 4 :=
  (ε * p.1.1)^2 • pull p.2 p.1.2

private def td (ε : ℝ) (p : (ℝ × Mat 4 4) × T4 4) : T4 4 :=
  (ε^2 * p.1.1) • pull4 p.2 p.1.2

lemma fields_transfer (ε : ℝ) {Y : ι → V 4 → V 4} {L : ι → V 4 → ℝ}
    (hy : s.Two k Y) (hd : s.Two k (fun i => fderiv ℝ (Y i))) (hl : s.Two k L)
    (h : (s.push Y).Fields k c) :
    s.Fields k (fun i => transfer ε (Y i) (L i) (c i)) := by
  have p := hl.pair (two_jac hd)
  refine ⟨((p.pair (hy.comp h.g)).post (g := tm ε) ?_),
    (p.one.val.prodMk h.d).post (g := td ε) ?_⟩
  · exact ((contDiffAt_const.mul contDiffAt_fst.fst).pow 2).smul
      (contDiffAt_snd.pull contDiffAt_fst.snd)
  · exact (contDiffAt_const.mul contDiffAt_fst.fst).smul
      (cd_pull4 contDiffAt_snd contDiffAt_fst.snd)

variable {g : ι → V 4 → Mat 4 4}

lemma Two.connection_one (h : s.Two k g) (det : (g s.r.ref s.base).det ≠ 0) :
    s.One k (fun i => christ (g i)) := by
  have d : s.One k (fun i z j => pd j (g i) z) :=
    h.d.post (contDiffAt_pi.mpr fun j => contDiffAt_id.clm_apply contDiffAt_const)
  exact (h.one.pair d).post (CurvatureFn.cd_christ det)

lemma Two.schouten_val (h : s.Two k g) (det : (g s.r.ref s.base).det ≠ 0) :
    s.Val k (fun i => schouten (g i)) := by
  have j : s.Val k (fun i => CurvatureFn.j2 (g i)) :=
    h.one.val.prodMk ((TendsCAt.pi h.one.pd_val).prodMk
      (TendsCAt.pi fun i => TendsCAt.pi (h.pdpd_val i)))
  refine s.r.changeAt (j.post (CurvatureFn.cd_schouten det)) ?_
  filter_upwards [h.cd, h.one.val.tendsto.eventually
    (continuousAt_id.matrix_det.eventually_ne det)] with _ h d
    using CurvatureFn.schouten_j2 h d

end Probe

lemma side_first {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : V 4} {f g : V 4 → F}
    (hf : ContDiffAt ℝ 1 f z) (hg : ContDiffAt ℝ 1 g z)
    (e : f =ᶠ[𝓝[side] z] g) :
    fderiv ℝ f =ᶠ[𝓝[side] z] fderiv ℝ g := by
  filter_upwards [eventually_mem_nhdsWithin,
    (hf.eventually (by decide)).filter_mono nhdsWithin_le_nhds,
    (hg.eventually (by decide)).filter_mono nhdsWithin_le_nhds,
    eventually_eventually_nhdsWithin.mpr e] with q h f g e using
      side_deriv h (f.differentiableAt one_ne_zero) (g.differentiableAt one_ne_zero) e

lemma pack_agree {c c' : Cap} {z : V 4}
    (h : ContDiffAt ℝ 2 c.g z) (h' : ContDiffAt ℝ 2 c'.g z)
    (g : c.g =ᶠ[𝓝[side] z] c'.g) (d : c.d =ᶠ[𝓝[side] z] c'.d) :
    pack c =ᶠ[𝓝[side] z] pack c' := by
  have dg := side_first (h.of_le (by decide)) (h'.of_le (by decide)) g
  have dd := side_first (h.fderiv_right le_rfl) (h'.fderiv_right le_rfl) dg
  filter_upwards [g, d, dg, dd, (h.eventually (by decide)).filter_mono nhdsWithin_le_nhds,
    (h'.eventually (by decide)).filter_mono nhdsWithin_le_nhds]
    with q g d dg dd h h'
  simp only [pack, g, d, SmoothBranching.pd_pd_eq h, SmoothBranching.pd_pd_eq h', dd]
  unfold pd
  rw [dg]

end

/-!
## Ramified depth probes
-/
section

variable {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : ℕ} {p : V 4 × ℝ} {z : V 4} {k : ℕ∞ω} {l : Filter ι}
  {f : ι → V 4 → F} {f₀ : V 4 → F}

/-- Canonical lift under ramification. -/
def anchor (m : ℕ) (z : V 4) : V 4 × ℝ := (z, x z ^ (m : ℝ)⁻¹)

def depthProbe (r : Root ι) (m : ℕ) (z : V 4) : Probe ι (V 4 × ℝ) (V 4) :=
  ⟨r, anchor m z, fun _ => power m⟩

lemma cd_power (m : ℕ) (hp : x p.1 < 2) : ContDiffAt ℝ k (power m) p :=
  cd_ray contDiffAt_fst (contDiffAt_snd.pow m) hp

lemma depth_conv {r : Root ι} (hz : x z < 2) : (depthProbe r m z).Converges k :=
  (cd_power m (p := anchor m z) hz).tendsCAt

lemma anchor_eq (hm : 0 < m) (hz : z ∈ side) : (anchor m z).2 ^ m = x z :=
  Real.rpow_inv_natCast_pow hz hm.ne'

lemma power_anchor (hm : 0 < m) (hz : z ∈ side) : power m (anchor m z) = z := by
  rw [power, anchor_eq hm hz]
  exact polar_repr z

lemma cont_anchor (m : ℕ) : Continuous (anchor m) :=
  continuous_id.prodMk (continuous_x.rpow_const (fun _ => Or.inr (by positivity)))

lemma x_power (hp : x p.1 < 2) (ht : p.2 ^ m < 2) : x (power m p) = p.2 ^ m :=
  ray_x hp ht

lemma ev_power (hp : x p.1 < 2) (ht : p.2 ^ m < 2) :
    ∀ᶠ q in 𝓝 p, x q.1 < 2 ∧ q.2 ^ m < 2 :=
  (continuousAt_fst.eventually (ev_lt hp)).and
    ((continuousAt_snd.pow m).eventually (gt_mem_nhds ht))

lemma tendsto_power (hv : Even m) (hp : x p.1 < 2) (ht : p.2 ^ m < 2) :
    Tendsto (power m) (𝓝 p) (𝓝[side] power m p) :=
  tendsto_nhdsWithin_iff.mpr ⟨(cd_power (k := 0) m hp).continuousAt,
    (ev_power hp ht).mono fun _ h => (hv.pow_nonneg _).trans_eq (x_power h.1 h.2).symm⟩

lemma power_loc (hm : 0 < m) (hv : Even m) (hz : x z ∈ Ico 0 2) :
    Tendsto (power m) (𝓝 (anchor m z)) (𝓝[side] z) := by
  have e := anchor_eq hm hz.1
  exact (tendsto_power (p := anchor m z) hv hz.2 (e.trans_lt hz.2)).mono_right
    (by rw [power_anchor hm hz.1])

lemma Ram.of_local (h : TendsCAt k l f f₀ z) : Ram m k l f f₀ z := by
  rintro p hp _ rfl
  exact (cd_power m hp).tendsCAt.andThen h

lemma Ram.at_anchor (hm : 0 < m) (hz : x z ∈ Ico 0 2) (h : Ram m k l f f₀ z) :
    TendsCAt k l (fun i => f i ∘ power m) (f₀ ∘ power m) (anchor m z) :=
  h _ hz.2 ((anchor_eq hm hz.1).trans_lt hz.2) (power_anchor hm hz.1)

private lemma interior_anchor (hm : 0 < m) (hz : x z ∈ Ioo 0 2)
    (h : TendsCAt k l (fun i => f i ∘ power m) (f₀ ∘ power m) (anchor m z)) :
    TendsCAt k l f f₀ z := by
  have c : ContDiffAt ℝ k (anchor m) z :=
    contDiffAt_id.prodMk ((contDiffAt_x hz.2).rpow_const_of_ne hz.1.ne')
  refine (c.tendsCAt.andThen h).congr ?_ ?_
  · exact tendsto_snd.eventually (ev_pos hz.1) |>.mono fun p hp =>
      congrArg (f p.1) (power_anchor hm hp.le)
  exact (ev_pos hz.1).mono fun _ hp => congrArg f₀ (power_anchor hm hp.le)

lemma Ram.interior (hm : 0 < m) (hz : x z ∈ Ioo 0 2) (h : Ram m k l f f₀ z) :
    TendsCAt k l f f₀ z :=
  interior_anchor hm hz (h.at_anchor hm ⟨hz.1.le, hz.2⟩)

lemma Ram.of_anchor (hm : 0 < m) (hz : x z ∈ Ico 0 2)
    (h : TendsCAt k l (fun i => f i ∘ power m) (f₀ ∘ power m) (anchor m z)) :
    Ram m k l f f₀ z := by
  rcases hz.1.lt_or_eq with hp|h0
  · exact .of_local (interior_anchor hm ⟨hp, hz.2⟩ h)
  intro p hp ht e
  let k₀ (p : V 4 × ℝ) := (power m p, p.2)
  have kp : k₀ p = anchor m z := by
    refine Prod.ext e ?_
    have a := anchor_eq hm hz.1
    rw [← h0] at a
    have b := x_power hp ht
    rw [e, ← h0] at b
    exact (eq_zero_of_pow_eq_zero b.symm).trans (eq_zero_of_pow_eq_zero a).symm
  have d : ContDiffAt ℝ k k₀ p := (cd_power m hp).prodMk contDiffAt_snd
  rw [← kp] at h
  have ee : ∀ᶠ q in 𝓝 p, power m (k₀ q) = power m q := by
    filter_upwards [ev_power hp ht] with q h
    change ray (power m q) (q.2 ^ m) = _
    rw [← x_power h.1 h.2, ray_self]
  exact (d.tendsCAt.andThen h).congr
    ((tendsto_snd.eventually ee).mono fun q => congrArg (f q.1))
    (ee.mono fun _ => congrArg f₀)

lemma anchor_limit (hm : 0 < m) (hz : z ∈ side)
    (h : TendsCAt k l (fun i => f i ∘ power m) (f₀ ∘ power m) (anchor m z)) :
    Tendsto (fun p => f p.1 p.2) (l ×ˢ 𝓝[side] z) (𝓝 (f₀ z)) := by
  have H := h.tendsto
  rw [Function.comp_apply, power_anchor hm hz] at H
  refine (H.comp (tendsto_fst.prodMk ((cont_anchor m).continuousAt.tendsto.comp
    (tendsto_snd.mono_right nhdsWithin_le_nhds)))).congr' ?_
  exact (tendsto_snd.eventually eventually_mem_nhdsWithin).mono fun p hp =>
    congrArg (f p.1) (power_anchor hm hp)

/-- First-variable derivative at a self-anchored point is tangential projection. -/
lemma tangent_power (hz : x z < 2) {t : ℝ} (ht : t^m = x z) (v : V 4) :
    HasTan (z, t) (v, 0) (power m) (v - fderiv ℝ x z v • depthVec z) := by
  have e : power m = fun p => p.1 + (p.2 ^ m - x p.1) • depthVec p.1 :=
    funext fun p => ray_sub _ _
  have i := HasTan.id (z, t) (v, 0)
  rw [e]
  rw [(i.fst.add (((i.snd.pow m).sub (i.fst.comp (.of_diff (differentiableAt_x hz)))).smul
    (i.fst.comp (tan_depthVec hz _)))).certificate]
  dsimp only
  rw [ht, sub_self, zero_smul, add_zero, mul_zero, zero_sub, neg_smul, sub_eq_add_neg]

end

/-!
## Recovering ordinary jets before probing

Use the convergence of ∂w f ∘ power (∂w is the depth derivative).
The derivative of f after probing also sees its tangential directions.
Combining these recovers Df (again converging after probing).
Iterate, using [∂w, D] of order one.
-/
section

def radial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V 4 → F) (z : V 4) : F :=
  fderiv ℝ f z (depthVec z)

namespace Upgrade

variable {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma comm {z : V 4} {f : V 4 → F} (hz : x z < 2) (hf : ContDiffAt ℝ 2 f z) :
    radial (fderiv ℝ f) z =
      fderiv ℝ (radial f) z - (fderiv ℝ f z).comp (fderiv ℝ depthVec z) := by
  have d := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  ext v
  have e : fderiv ℝ (radial f) z v = _ :=
    ((HasTan.of_diff d).clm_apply (.of_diff (tan_depthVec hz v).diff)).eq
  rw [radial, sub_apply, e, ContinuousLinearMap.comp_apply,
    add_sub_cancel_right]
  exact hf.isSymmSndFDerivAt (by simp) _ _

variable {m : ℕ} {z : V 4} {r : Root ι} {k : ℕ∞ω} {f : ι → V 4 → F}
local notation "s" => depthProbe r m z

lemma one (hm : 0 < m) (hz : x z ∈ Ico 0 2)
    (hc : (s).Cd 1 f) (hf : (s).Val (k+1) f)
    (hw : (s).Val k (fun i => radial (f i))) :
    (s).One k f := by
  refine ⟨hc, hf.of_le le_self_add, Probe.val_clm fun j => ?_⟩
  let v : V 4 := Pi.single j 1
  let a := (s).p
  let re := fun p => (power m p, p.2)
  have ha : power m a = z := power_anchor hm hz.1
  have ea : re a = a := Prod.ext ha rfl
  have h0 : ContDiffAt ℝ k re a :=
    (cd_power (p := a) _ hz.2).prodMk contDiffAt_snd
  have ht := hf.fderiv_right le_rfl
  have t : r.At k (fun i p => fderiv ℝ (fun q => f i (power m q))
      (re p) (v, 0)) a := by
    refine (h0.tendsCAt.andThen ?_).clm_apply (tendsCAt_const tendsto_const_nhds)
    rw [ea]
    exact ht
  have dx : ContDiffAt ℝ k (fun p => fderiv ℝ x (power m p) v) a :=
    (((contDiffAt_x ((congrArg x ha).trans_lt hz.2)).fderiv_right le_rfl).comp a
      (cd_power (p := a) _ hz.2)).clm_apply contDiffAt_const
  refine r.changeAt (t.add (dx.tendsCAt.smul hw)) ?_
  have ev := ev_power (p := a) hz.2 ((anchor_eq hm hz.1).trans_lt hz.2)
  filter_upwards [hc, tendsto_snd.eventually ev] with ⟨i, p⟩ hc e
  have ex := x_power e.1 e.2
  have ep : power m (re p) = power m p := by
    change ray (power m p) (p.2^m) = _
    rw [← ex, ray_self]
  have d : DifferentiableAt ℝ (f i) (power m (re p)) := by
    rw [ep]; exact hc.differentiableAt one_ne_zero
  change fderiv ℝ (fun q => f i (power m q)) (re p) (v, 0) +
    fderiv ℝ x (power m p) v • radial (f i) (power m p) = fderiv ℝ (f i) (power m p) v
  have g : HasTan (re p) (v, 0) (power m) _ := tangent_power (ex.trans_lt e.2) ex.symm v
  rw [(g.comp (.of_diff d)).eq, ep, map_sub, map_smul, radial, sub_add_cancel]

private lemma base_vec (hm : 0 < m) (hz : x z ∈ Ico 0 2) :
    (s).Two k (fun _ => depthVec) :=
  Probe.two_fixed (depth_conv hz.2)
    (cd_depthVec ((congrArg x (power_anchor hm hz.1)).trans_lt hz.2))

private lemma germ (hm : 0 < m) (hz : x z ∈ Ico 0 2)
    (hc : (s).Cd 2 f) :
    ∀ᶠ p in (s).loc,
      (fun q => fderiv ℝ (radial (f p.1)) q -
        (fderiv ℝ (f p.1) q).comp (fderiv ℝ depthVec q)) =ᶠ[𝓝 (power m p.2)]
        radial (fderiv ℝ (f p.1)) := by
  have e := ev_power (p := anchor m z) hz.2 ((anchor_eq hm hz.1).trans_lt hz.2)
  filter_upwards [hc, tendsto_snd.eventually e] with p hc e
  filter_upwards [hc.eventually (by decide),
    ev_lt ((x_power e.1 e.2).trans_lt e.2)] with q hc e using (comm e hc).symm

lemma two (hm : 0 < m) (hz : x z ∈ Ico 0 2)
    (hc : (s).Cd 2 f) (hf : (s).Val (k+1+1) f)
    (hw : (s).One (k+1) (fun i => radial (f i))) :
    (s).Two k f := by
  have h := one hm hz (hc.lower (by decide)) hf hw.val
  refine ⟨h.lower le_self_add, one hm hz (hc.mono fun _ h => h.fderiv_right le_rfl) h.d ?_⟩
  have bw : (s).Two (k+1) (fun _ => depthVec) := base_vec hm hz
  exact r.changeAt ((hw.d.sub (h.d.clm_comp bw.one.d)).of_le le_self_add)
    ((germ hm hz hc).mono fun _ e => e.eq_of_nhds)

lemma third (hm : 0 < m) (hz : x z ∈ Ico 0 2)
    (hc : (s).Cd 3 f) (hf : (s).Val (k+1+1+1) f)
    (hw : (s).Two (k+1+1) (fun i => radial (f i))) :
    (s).Two k (fun i => fderiv ℝ (f i)) := by
  have h := one hm hz (hc.lower (by decide)) hf hw.one.val
  refine two hm hz (hc.mono fun _ h => h.fderiv_right le_rfl) h.d ?_
  have g : (s).Cd 2 f := hc.lower (by decide)
  have h₂ := two hm hz g hf hw.one
  exact ((hw.d.lower le_self_add).sub
    (h₂.d.clm_comp (base_vec hm hz).d)).congr (germ hm hz g)

end Upgrade

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar
