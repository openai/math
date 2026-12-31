module

public import OAI.MathematicalPhysics.VacuumCollapse.VIKerrFarLawConstruction
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist.Valid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic

/-!
# The far system for Cartan histories

* `Realizes.exists_realization` provides the smoothly extended model data.
* `Realizes.eqAt` verifies the conormal PDEs. Assumes the Cartan API and
  that model fields are solutions (contracts).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Backend

open scoped Extensions.Matrix

set_option autoImplicit false
open scoped Matrix ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

noncomputable section
open SmoothBranching
open scoped SmoothBranching.PolyFamily

/-!
## Smooth extension of the Kerr coefficients

Build actual background data for the system. These agree with the model for
all small |x|, up to clipping the Kerr parameter. A smooth extension of the
matrix inverse covers small perturbations of the coframe (compactness lets us
cover these perturbations uniformly near the unperturbed sphere).

No asymptotic computation is needed here; we use just smoothness of Kerr
through null infinity, stationarity and invertibility.
-/

section
open SmoothBranching.CEFE

open Set Filter

@[expose] public section

def spin (r : Raw) : Spin := Spin.ofTwoL (weyl r)

def frozenY (p : V 4) : V 4 → Spin := spin ∘ Model.raw p

def dataAt (p z : V 4) : Packet :=
  let a := (Model.raw p z).A
  ((a, frozenY p z),
   (cov a (frozenY p) z, fun i => pd i (frozenY · z) p),
   (fun i => Model.rateA z p (e4 i)),
   (Thread.X z, fun i => pd i Thread.X z),
   (2 - x z)⁻¹)

lemma cd_spin {r : Raw} (hr : r.cof.det ≠ 0) : ContDiffAt ℝ ∞ spin r :=
  Spin.ofTwoL.contDiff.comp_contDiffAt _ (by poly_fam; exact hr)

structure Realizes (s : Extensions) (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/100
  fits {z} (hz : |x z| < δ) (p) :
    ∃ q : V 4, ‖q‖ < 1/100 ∧ (‖p‖ < δ → q = p) ∧
      s.core (ang z, x z, p) = dataAt q z
  frame {z} (hz : |x z| < δ) (p) (a) (ha : ‖a‖ < δ) :
    let c := (s.core (ang z, x z, p)).conn + a
    s.frame c = (legsOf c)⁻¹

end

namespace Realizes

public lemma band {s δ} (h : Realizes s δ) {r : ℝ} (hr : |r| < δ) :
    r ∈ Model.band := by
  rcases abs_lt.mp (hr.trans_le h.small) with ⟨a,b⟩
  exact ⟨lt_trans (by norm_num) a, b.trans (by norm_num)⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma stationary (p) {z w} (h : sp z = sp w) :
    dataAt p z = dataAt p w := by
  have hY (q) {u v} (hu : sp u = sp v) : frozenY q u = frozenY q v :=
    congrArg spin (Model.raw_eq_of_sp_eq q hu)
  simp only [dataAt, cov, pd, Model.raw_eq_of_sp_eq _ h, hY _ h,
    Model.fderiv_eq_of_sp_eq (hY p) h, Model.rateA_eq_of_sp_eq h, Thread.X_stationary h,
    Model.fderiv_eq_of_sp_eq Thread.X_stationary h, Model.x_eq h]

private lemma cd_partial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : V 4 × V 4} (f : V 4 × V 4 → V 4 → E) {g : V 4 × V 4 → V 4}
    (hg : ContDiffAt ℝ ∞ g w) (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (w, g w)) :
    ContDiffAt ℝ ∞ (fun u i => pd i (f u) (g u)) w :=
  contDiffAt_pi.mpr fun _ => (hf.fderiv hg (by simp)).clm_apply contDiffAt_const

private lemma cd_dataAt {p z : V 4} (hp : ‖p‖ < 1/100) (hz : x z ∈ Model.band) :
    ContDiffAt ℝ ∞ (Function.uncurry dataAt) (p,z) := by
  have hz' := Model.band_lt hz
  have ha := Model.contDiffAt_raw_A_joint hp hz
  have hy : ContDiffAt ℝ ∞ (Function.uncurry frozenY) (p,z) :=
    (cd_spin (Model.det_raw hp hz)).comp (p,z) (Model.contDiffAt_raw_joint hp hz)
  have hdy := cd_partial (w := (p,z)) (fun u => frozenY u.1) contDiffAt_snd
    (hy.comp ((p,z),z) (f := fun u => (u.1.1, u.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
  have hD := hdy.add ((pot.contDiff.comp_contDiffAt _ ha).clm_apply hy)
  have hry := cd_partial (w := (p,z)) (fun u q => frozenY q u.2) contDiffAt_fst
    (hy.comp ((p,z),p) (f := fun u => (u.2, u.1.2)) (contDiffAt_snd.prodMk contDiffAt_fst.snd))
  have hra := cd_partial (w := (p,z)) (fun u q => (Model.raw q u.2).A) contDiffAt_fst
    (ha.comp ((p,z),p) (f := fun u => (u.2, u.1.2)) (contDiffAt_snd.prodMk contDiffAt_fst.snd))
  have hX := Thread.contDiffAt_X (n := ∞) hz'
  have hthread := (hX.comp (p,z) contDiffAt_snd).prodMk
    (cd_partial (fun _ => Thread.X) contDiffAt_snd (hX.comp _ contDiffAt_snd))
  have hd : ContDiffAt ℝ ∞ (fun y => (2 - x y)⁻¹) z :=
    (contDiffAt_const.sub (contDiffAt_x hz')).inv (sub_pos.mpr hz').ne'
  have hdd := hd.comp (p,z) contDiffAt_snd
  exact (ha.prodMk hy).prodMk ((hD.prodMk hry).prodMk
    (hra.prodMk (hthread.prodMk hdd)))

private def posn (b : Base) := polar 0 b.2.1 b.1

private def field (b : Base) := dataAt b.2.2 (posn b)

private lemma at0 {n : V 3} (hn : rad n = 1) : x (posn (n,0)) ∈ Model.band := by
  change x (polar 0 0 n) ∈ _
  rw [x_polar _ (by norm_num) hn]
  exact ⟨by norm_num, by norm_num⟩

private lemma extendField :
    ∃ c : Base → Packet, ContDiff ℝ ∞ c ∧
    ∀ n, rad n = 1 → c =ᶠ[𝓝 (n,0)] field := by
  have hposn : ContDiff ℝ ∞ posn := contDiff_polar contDiff_const contDiff_snd.fst contDiff_fst
  let U := {b : Base | ‖b.2.2‖ < 1/100 ∧ x (posn b) ∈ Model.band}
  have hopen : IsOpen U :=
    (isOpen_lt continuous_snd.snd.norm continuous_const).inter
      (Model.isOpen_band.preimage (continuous_x.comp hposn.continuous))
  have hcd : ContDiffOn ℝ ∞ field U := fun b hb =>
    ((cd_dataAt hb.1 hb.2).comp b (f := fun b => (b.2.2, posn b))
      (contDiffAt_snd.snd.prodMk hposn.contDiffAt)).contDiffWithinAt
  have hin : ({n | rad n = 1} ×ˢ {0}) ⊆ U := by
    rintro ⟨n,v⟩ ⟨hn,rfl : v = 0⟩
    exact ⟨Model.zero_small, at0 hn⟩
  obtain ⟨c, hc, he⟩ := PDE.exists_global_contDiff le_rfl
    ((isCompact_rad_eq 1).isClosed.prod isClosed_singleton) hopen hin hcd
  exact ⟨c, hc, fun _ hn => he _ ⟨hn,rfl⟩⟩

private abbrev Shift := (ℝ × V 4) × Conn

private lemma both :
    ∃ s : Extensions, ∀ᶠ u : Shift in 𝓝 0, ∀ n, rad n = 1 →
      s.core (n,u.1) = field (n,u.1) ∧
      s.frame ((s.core (n,u.1)).conn + u.2) = (legsOf ((s.core (n,u.1)).conn + u.2))⁻¹ := by
  obtain ⟨c, hc, he⟩ := extendField
  let E (y : Shift × V 3) := legsOf ((c (y.2,y.1.1)).conn + y.1.2)
  have hp : Continuous (fun y : Shift × V 3 => (y.2,y.1.1)) :=
    continuous_snd.prodMk continuous_fst.fst
  have hE : Continuous E := by
    unfold E
    poly_fam
    exact (hc.continuous.comp hp).continuousAt
  have hK := (isCompact_rad_eq 1).image (hE.comp
    ((continuous_const (y := 0)).prodMk continuous_id))
  have ho : IsOpen {m : Mat 4 4 | m.det ≠ 0} :=
    isOpen_ne_fun (by poly_fam) continuous_const
  obtain ⟨inv, hi, hie⟩ := PDE.exists_global_contDiff (f := fun m => m⁻¹)
    le_rfl hK.isClosed ho (by
      rintro _ ⟨n,hn,rfl⟩
      change (legsOf ((c (n,0)).conn + 0)).det ≠ 0
      rw [(he n hn).eq_of_nhds, add_zero]
      exact Model.det_raw Model.zero_small (at0 hn))
    (fun m hm => ContDiffAt.contDiffWithinAt (by poly_fam; exact hm))
  exact ⟨⟨c,inv,hc,hi⟩, (isCompact_rad_eq 1).eventually_forall_of_forall_eventually fun n hn =>
    ((hp.continuousAt (x := (0,n))).eventually (he n hn)).and
      (hE.continuousAt.eventually (hie _ ⟨n,hn,rfl⟩))⟩

private lemma clip {ε : ℝ} (he : 0 < ε) : ∃ f : V 4 → V 4, ContDiff ℝ ∞ f ∧
    (∀ p, ‖f p‖ < ε) ∧ (∀ p, ‖p‖ < ε/2 → f p = p) := by
  let b : ContDiffBump (0 : V 4) := ⟨ε/2, ε, half_pos he, half_lt_self he⟩
  refine ⟨_, b.contDiff.smul contDiff_id, fun p => ?_, fun p hp => ?_⟩
  · change ‖b p • p‖ < ε
    by_cases h : b p = 0
    · rwa [h, zero_smul, norm_zero]
    have hp : p ∈ Metric.ball 0 b.rOut := b.support_eq ▸ (show p ∈ Function.support b from h)
    rw [Metric.mem_ball, dist_zero_right] at hp
    rw [norm_smul, Real.norm_of_nonneg b.nonneg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b.le_one) hp
  · have : p ∈ Metric.closedBall 0 b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hp.le
    change b p • p = p
    rw [b.one_of_mem_closedBall this, one_smul]

public theorem exists_realization : ∃ s δ, Realizes s δ := by
  obtain ⟨s, hs⟩ := both
  obtain ⟨r, hr, hs'⟩ := Metric.eventually_nhds_iff.mp hs
  let ε := min r (1/100)
  have he := lt_min hr (by norm_num : (0 : ℝ) < 1/100)
  have small : ε ≤ 1/100 := min_le_right ..
  obtain ⟨f, hf, hfε, hfid⟩ := clip he
  let t : Extensions :=
    { s with
      core := fun b => s.core (b.1,b.2.1,f b.2.2)
      cdCore := s.cdCore.comp (contDiff_fst.prodMk
        (contDiff_snd.fst.prodMk (hf.comp contDiff_snd.snd))) }
  have spec {z} (hz : |x z| < ε/2) (p) (a : Conn) (ha : ‖a‖ < ε/2) :
      let c := t.core (ang z,x z,p)
      c = dataAt (f p) z ∧ t.frame (c.conn + a) = (legsOf (c.conn + a))⁻¹ := by
    have hu : dist ((x z,f p),a) 0 < r := by
      rw [dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]
      exact lt_of_lt_of_le (max_lt (max_lt (hz.trans (half_lt_self he)) (hfε p))
        (ha.trans (half_lt_self he))) (min_le_left ..)
    have hz' : x z < 2 :=
      ((le_abs_self _).trans_lt hz).trans ((half_lt_self he).trans
        (small.trans_lt (by norm_num)))
    have H := hs' hu (ang z) (rad_ang hz')
    refine ⟨H.1.trans (stationary _ ?_), H.2⟩
    exact (sp_polar ..).trans (sub_x_smul_ang z)
  exact ⟨t, ε/2, half_pos he, (half_lt_self he).le.trans small,
    fun hz p => ⟨f p, (hfε p).trans_le small, hfid p,
      (spec hz p 0 (by rw [norm_zero]; exact half_pos he)).1⟩,
    fun hz p a ha => (spec hz p a ha).2⟩

end Realizes
end

/-!
## The equations

Starting from the Cartan equations for a history, derive the far-field system.

* Bianchi. The cyclic identity implies the evolution equation in the current
  frame. Apply this equation both to the solution and to a Kerr model at
  frozen parameters. Subtraction gives an equation with sources depending
  on the connection difference and parameter speed. To put it in conormal
  form we also use the alignment given by the parallel tractor.
* Transport. Use the difference curl equation (already available), contracted
  with the threading field. In particular terms quadratic in connection
  differences drop out by threading gauge.
-/

open SmoothBranching.Extensions
open SmoothBranching.CEFE

open _root_.Set _root_.Filter

variable {z : V 4} {S : Set (V 4)} {u : V 4 → Raw} {h : Hist}

private lemma pd_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : V 4 → E} (hz : z ∈ S) (hs : UniqueDiffWithinAt ℝ S z)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (he : f =ᶠ[𝓝[S] z] g) (i) : pd i f z = pd i g z := by
  rw [← pdWithin_eq_pd hs hf, ← pdWithin_eq_pd hs hg]
  exact he.pdWithin_eq (he.self_of_nhdsWithin hz)

/-! ## The spin evolution equation -/

private lemma diff_spin (hu : DifferentiableAt ℝ u z) (hd : (u z).cof.det ≠ 0) :
    DifferentiableAt ℝ (spin ∘ u) z :=
  ((cd_spin hd).differentiableAt (by simp)).comp _ hu

public lemma toTwo_spin [CartanAPI] (hu : RawVac u z) :
    Spin.toTwo (spin (u z)) = weyl (u z) :=
  Spin.toTwo_ofTwo (CartanAPI.isWeyl hu)

public lemma evolution [CartanAPI] (hz : z ∈ S) (hs : UniqueDiffWithinAt ℝ S z)
    (h : ∀ᶠ y in 𝓝[S] z, RawVac u y) :
    contract (u z).cof⁻¹ (cov (u z).A (spin ∘ u) z) = 0 := by
  have hu := h.self_of_nhdsWithin hz
  have d := diff_spin hu.diff hu.det
  have dw : DifferentiableAt ℝ (weyl ∘ u) z := by
    poly_fam
    · exact hu.diff
    · exact hu.det
  have hp (i) : Spin.toTwoL (pd i (spin ∘ u) z) = pd i (weyl ∘ u) z := by
    rw [← pd_clm_comp _ d]
    exact pd_congr hz hs (Spin.toTwoL.differentiableAt.comp _ d) dw
      (h.mono fun _ hy => toTwo_spin hy) _
  have e (i) : Spin.toTwo (cov (u z).A (spin ∘ u) z i) = bw u z i := by
    change Spin.toTwoL (pd i (spin ∘ u) z +
      (Spin.act ((u z).A i).γ (spin (u z)) - (3*((u z).A i).lam) • spin (u z))) = _
    rw [map_add, hp, map_sub, map_smul, Spin.toTwoL_apply, Spin.toTwoL_apply,
      Spin.toTwo_act, toTwo_spin hu]
    rfl
  have inv := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu.det)
  refine contract_zero _ _ (Spin.good_of_pull _ _ _ inv fun i j k => ?_)
  rw [e, e, e]
  exact CartanAPI.bianchi hu i j k

-- Use the top row of tractor parallelism.

private lemma aligned [CartanAPI] (v : h.Valid S) (hz : z ∈ S)
    (hs : UniqueDiffWithinAt ℝ S z) (hx : x z < 2) :
    Aligned (ang z) (x z) (h.u z).cof⁻¹ (h.u z).A := by
  have hu := v.vac hz
  have hb : ξ (ang z) = flat (Model.I z).n ᵥ* (h.u z).cof - x z • scale (h.u z).A := by
    funext i
    have hp : (pd i (fun y => (h.u y).I) z).Ω = pd i x z := by
      have d : DifferentiableAt ℝ (fun y => (h.u y).I) z := hu.diff.fst
      exact (pd_fst d).symm.trans (pd_congr hz hs d.fst (differentiableAt_x hx)
        (mem_of_superset self_mem_nhdsWithin fun _ hy => congrArg Tcr.Ω (v.I hy)) _)
    have hpar := CartanAPI.par hu i
    rw [v.I hz] at hpar
    have hΩ := congrArg Tcr.Ω hpar
    change Tcr.Ω (pd i _ _) +
      (((h.u z).A i).lam * x z - mdot ((h.u z).A i).e (Model.I z).n) = 0 at hΩ
    rw [hp, pd, fderiv_x hx, ← ξ_dot, dotProduct_single, mul_one] at hΩ
    change _ = flat _ ⬝ᵥ ((h.u z).A i).e - x z * ((h.u z).A i).lam
    rw [flat_dot, mul_comm]
    exact (eq_neg_of_add_eq_zero_left hΩ).trans (neg_sub ..)
  have hf : IsLinearMap ℝ flat := by poly_fam
  rw [Aligned, hb, Matrix.sub_vecMul, Matrix.vecMul_vecMul, Matrix.smul_vecMul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu.det), Matrix.vecMul_one,
    Model.I_n, hf.map_sub, hf.map_smul]
  rfl

private lemma τ_eq (i) : e4 i 0 = τ i := by
  simp [τ, e4, Pi.single_apply, eq_comm]

local notation "param" => h.p (z 0)
local notation "pdot" => deriv h.p (z 0)
local notation "data" => dataAt param z
local notation "errY" => Spin.ofTwoL ∘ h.errW
local notation "cur" => h.u z
local notation "bg" => h.model z
local notation "da" => h.errA z
local notation "daf" => forgetP da

-- Chain rule contribution from the moving model.

private lemma pd_model (v : h.Valid S) (hz : z ∈ S) (i) :
    pd i (spin ∘ h.model) z =
      pd i (frozenY param) z + τ i • eval pdot (data).rateY := by
  have d : ContDiffAt ℝ ∞ (Function.uncurry frozenY) (param,z) :=
    (cd_spin (v.det_model hz)).comp (param,z) (v.regular hz)
  have dp := ((v.cd_p hz).differentiableAt (by simp)).hasDerivAt
  have he := Model.pd_with_parameter _ (d.differentiableAt (by simp)) dp i
  rw [τ_eq, fderiv_apply_eq_sum_pd] at he
  exact he

private lemma cov_sub {f m b : V 4 → Spin}
    (hf : DifferentiableAt ℝ f z) (hm : DifferentiableAt ℝ m z) (hb : b z = m z)
    (r : Frm Spin) (hp : ∀ i, pd i m z = pd i b z + r i) (c a : Conn) :
    cov c (f - m) z = cov c f z - cov a b z -
      (pot (forgetP (c - a)) (b z) + r) := by
  have e : pot (forgetP (c - a)) = pot c - pot a := by
    rw [← map_sub]
    exact ContinuousLinearMap.ext fun _ => rfl
  rw [e]
  funext i
  simp only [cov, map_sub, sub_apply, Pi.add_apply, Pi.sub_apply, pd_sub hf hm, hp, hb]
  abel

-- Bridge compositions only after evaluating at z; avoid asking defeq
-- to compare the (different) frozen and moving functions.

private lemma frozen_eq : frozenY param z = (spin ∘ h.model) z :=
  (Function.comp_apply (f := spin) (g := Model.raw param) (x := z)).trans
    (Function.comp_apply (f := spin) (g := h.model) (x := z)).symm

private lemma sub_cov (v : h.Valid S) (hz : z ∈ S) :
    cov (cur).A errY z =
      cov (cur).A (spin ∘ h.u) z - (data).D -
      (pot daf (data).y + fun i => τ i • eval pdot (data).rateY) := by
  have d₁ := diff_spin (v.vac hz).diff (v.vac hz).det
  have d₂ := diff_spin ((v.cd_model hz).differentiableAt (by simp)) (v.det_model hz)
  have he : errY = (spin ∘ h.u) - (spin ∘ h.model) :=
    funext fun _ => map_sub Spin.ofTwoL _ _
  rewrite [he]
  exact cov_sub d₁ d₂ frozen_eq (b := frozenY param)
    (fun i => τ i • eval pdot (data).rateY) (pd_model v hz) (cur).A (bg).A

local notation "F" => (Raw.cof cur)⁻¹
local notation "F₀" => (Raw.cof bg)⁻¹

private lemma frames (v : h.Valid S) (hz : z ∈ S) :
    F * legsOf daf * F₀ = F₀ - F := by
  have e : legsOf daf = (cur).cof - (bg).cof := rfl
  rw [e, mul_sub, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (v.vac hz).det),
    sub_mul, one_mul, mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (v.det_model hz)), mul_one]

private lemma spin_source [CartanAPI] [Model.Solution] (v : h.Valid S) (hz : z ∈ S)
    (hs : UniqueDiffWithinAt ℝ S z) (hx : x z ∈ Model.band) :
    contract F (cov (cur).A errY z) = (data).spinSource F F₀ (daf,pdot) := by
  have h1 := evolution hz hs (u := h.u)
    (mem_of_superset self_mem_nhdsWithin fun _ hy => v.vac hy)
  have h0 : contract F₀ (data).D = 0 :=
    evolution hz hs (u := Model.raw param) (((Model.band_mem_nhds hx).mono
      fun _ hy => Model.rawVac (v.small hz) hy).filter_mono nhdsWithin_le_nhds)
  rw [sub_cov v hz, map_sub, map_sub, h1, Packet.spinSource, frames v hz,
    map_sub, sub_apply, h0]

/-! ## Transport -/

private lemma transport_aux {a : V 4 → Conn} {X : V 4 → V 4}
    (hz : z ∈ S) (hs : UniqueDiffWithinAt ℝ S z)
    (ha : DifferentiableAt ℝ a z) (hX : DifferentiableAt ℝ X z)
    (hg : ∀ᶠ y in 𝓝[S] z, eval (X y) (a y) = 0)
    (j : Fin 4) (l : TAlg →ₗ[ℝ] TAlg) (m : V 4 →ₗ[ℝ] TAlg)
    (e : Frm (V 4)) (q : Conn)
    (hc : ∀ i, pd i a z j = pd j a z i + l (a z i) - q i + m (e i)) :
    fderiv ℝ a z (X z) j =
      -eval (pd j X z) (a z) - eval (X z) q + m (eval (X z) e) := by
  let r : V 4 →L[ℝ] Conn →L[ℝ] TAlg := bilin eval (by poly_fam)
  have hd := pd_congr hz hs ((r.differentiableAt.comp _ hX).clm_apply ha)
    (differentiableAt_const _) hg j
  change pd j (fun y => r (X y) (a y)) z = _ at hd
  rw [pd_const, pd_bilinear r hX ha] at hd
  have hder : eval (X z) (pd j a z) = -eval (pd j X z) (a z) :=
    eq_neg_of_add_eq_zero_right hd
  rw [fderiv_apply_eq_sum_pd, Finset.sum_apply]
  simp only [Pi.smul_apply, hc, smul_add, smul_sub, ← map_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← map_sum]
  rw [← hder, show ∑ i, X z i • a z i = 0 from hg.self_of_nhdsWithin hz, map_zero, add_zero]
  rfl

private lemma legs_add : legs ((bg).A + daf) = legs (cur).A :=
  (show legs ((bg).A + da) = _ from congrArg legs (add_sub_cancel ..))

-- Reordering curl terms

private lemma shuffle {a b c d r s u v : TAlg}
    (h : a + b - (c + d) = (r+s-u) - v) :
    a = c + (d + s - u) - (b + v) + r := by
  rw [sub_eq_iff_eq_add, ← eq_sub_iff_add_eq] at h
  rw [h]; abel

private lemma transport [CartanAPI] (v : h.Valid S) (hz : z ∈ S)
    (hs : UniqueDiffWithinAt ℝ S z) (hx : x z < 2)
    (hg : ∀ᶠ y in 𝓝[S] z, eval (Thread.X y) (h.errA y) = 0) :
    fderiv ℝ h.errA z (Thread.X z) =
      (data).transSource (Model.I z) (da,pdot) +
      (data).couple (Model.I z) daf (errY z) := by
  have ha := (v.cd_errA hz).differentiableAt (by simp)
  have hX := (Thread.contDiffAt_X (n := ∞) hx).differentiableAt (by simp)
  have he : Spin.toTwo (errY z) = h.errW z := Spin.toTwo_ofTwo (v.weyl_errW hz)
  have hy : Spin.toTwo (data).y = weyl bg := toTwo_spin (v.frozen hz)
  have hr : eval pdot (data).rateA = Model.rateA z param pdot :=
    (clm_apply_eq_sum _ _).symm
  funext j
  dsimp only [Pi.add_apply, Packet.couple, Packet.transSource]
  rw [he, hy, hr, show (data).conn = (bg).A from rfl, legs_add]
  let e := legs (cur).A
  let m := (plin% (fun t => insertJ (Model.I z) (on₂ (h.errW z) t (e j)))).mk' _
  let l := (plin% (fun t => kwA bg j t +
    insertJ (Model.I z) (on₂ (weyl bg) t.e (da j).e) - t.br (da j))).mk' _
  let r := Model.rateA z param pdot
  let q := fun i => kwA bg i (da j) + (τ i • r j - τ j • r i)
  refine transport_aux hz hs ha hX hg j l m e q fun i => ?_
  have hc := v.curl_moving hz i j
  dsimp only [connCurl, connPd] at hc
  rw [pd_apply ha, pd_apply ha, τ_eq, τ_eq, (plin% (insertJ (Model.I z))).map_add] at hc
  exact shuffle hc

/-! ## Both equations with extended coefficients -/

private lemma corr_add (n r d F' i) :
    corr n r d F' ((bg).A + daf) i = corr n r d F' (cur).A i := by
  have e : (bg).A + da = (cur).A := add_sub_cancel ..
  conv_rhs => rw [← e]
  exact ContinuousLinearMap.ext fun _ => corr_congr _ _ _ _ rfl _ rfl

public theorem Realizes.eqAt [CartanAPI] [Model.Solution]
    {s δ} (hs : Realizes s δ)
    (v : h.Valid S) (hz : z ∈ S) (hd : UniqueDiffWithinAt ℝ S z)
    (hg : ∀ᶠ y in 𝓝[S] z, eval (Thread.X y) (h.errA y) = 0)
    (hpos : 0 < x z) (hx : x z < δ) (hp : ‖param‖ < δ) (ha : ‖daf‖ < δ) :
    s.law.EqAt z param pdot errY h.errA := by
  have hx' : |x z| < δ := (abs_of_pos hpos).trans_lt hx
  have hb := hs.band hx'
  have hx2 := Model.band_lt hb
  obtain ⟨q, -, he, hc⟩ := hs.fits hx' param
  rw [he hp] at hc
  have hF := hs.frame hx' param _ ha
  have hF₀ := hs.frame hx' param 0 (by rw [norm_zero]; exact hs.pos)
  simp only [hc, show (data).conn = (bg).A from rfl, add_zero, legsOf, legs_add] at hF hF₀
  let u : Point := (ang z, (x z,param), daf)
  have hd₀ : s.packet u = data := hc
  have hcoeff : (fun i => s.coeff i u) = corr (ang z) (x z) (2 - x z)⁻¹ F (cur).A := by
    funext i
    dsimp only [Extensions.coeff]
    rw [hd₀, show (data).conn = (bg).A from rfl, show u.2.2 = daf from rfl, hF]
    exact corr_add _ _ _ _ _
  dsimp only [Law.EqAt, Extensions.law]
  constructor
  · change weylShape.L z (fun i => s.coeff i u) errY =
      (s.packet u).spinL (s.frame ((s.packet u).conn + daf)) (s.frame (s.packet u).conn)
        (daf,pdot)
    rw [hcoeff, L_eq hx2 hpos.ne' (aligned v hz hd hx2), hd₀,
      show (data).conn = (bg).A from rfl, hF, hF₀]
    exact spin_source v hz hd hb
  · rw [hc, hd₀]
    exact transport v hz hd hx2 hg

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Backend
