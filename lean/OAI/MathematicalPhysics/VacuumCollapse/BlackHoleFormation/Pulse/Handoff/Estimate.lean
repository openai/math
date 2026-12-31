module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Sew
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Track
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchEquations
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAction
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Comparison estimates for the glued metric

We work throughout in the ultrapower and with a pair of solutions
(individually close to the linear Kerr model; a gain in their difference).
The metrics must be compared at the *same* argument in cylinder
coordinates, after gluing and at scale. The basic estimate here uses
`Conversion`, i.e. the transfer of estimates under metric reconstruction
in a given wing, and measures deviations in the two-derivative b-norm.

* For fixed charts reaching directly into one wing, we get `Probe.compare`.
* On the strip we need to account for the motion of the chart between
  solutions; see `Cross.compare`.
* The case of the compact patch is easier; see `early_compare`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr
open AP hiding Pt
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Ultra Spatial Spatial.Seam Chart

/-! ## Data -/

/-- Parameters global to the proof of estimates. -/
public structure Scene where
  k : ℕ
  A : ℝ
  size : GoodSize A
  tests : ∀ r : ℝ, A < r → SkyTest k r
  a : Hy (V 3)
  d : Hy ℝ
  α : Hy ℝ
  c : Hy (Bool → Chest)
  W : Hy (Bool → Wings)
  reg : BaseRegime a d α
  enter : Ev (Enter (k + 3) A a d α c)
  leave : Leave (k + 3) A a d α c W

namespace Scene

@[expose] public def metrics (D : Scene) : Hy (Bool → Tensor) :=
  fun i => sew D.A D.a (D.c i) (D.W i)

/-- Expected error size when using unit r. -/
@[expose] public def cost (D : Scene) [UIdx] (r : ℝ) : ℝ := D.α * r ^ (-(1 / 2) : ℝ)

/-- Normalized chart for accessing a wing. -/
@[expose] public def Y (D : Scene) (s : Chart) [UIdx] (r : ℝ) : V 4 → V 4 :=
  s.toAP D.A r D.a

/-- Point in the normalized chart going to a wing. -/
public structure Probe (D : Scene) (s : Chart) (r : Hy ℝ) (z : Hy (V 4))
    : Prop extends Normal s r z where
  inside : Ev (Inside s.wing D.A (D.Y s 1 (zoom r z)))
  lower : Ev (0.5 * r < D.Y s 1 (zoom r z) 0)

/-- Point in a wing chart at which we can apply AP estimates. -/
structure View (D : Scene) (s : Chart) (r : Hy ℝ) (z : Hy (V 4))
    : Prop extends Base r z where
  inside : Ev (Inside s.wing D.A (zoom r z))
  pos_limit {u : V 4} : Near (𝓝 u) z → 0 < u 0

variable {D : Scene} {s : Chart} {r : Hy ℝ} {z : Hy (V 4)}

public lemma spin (D : Scene) : ‖D.a‖ ≺ 1 := by
  intro h
  exact D.reg.spin.trans_strict D.reg.small (by simpa only [one_pow] using h.pow 2)

public lemma cost_le (D : Scene) (h : Ev (1 ≤ r)) : D.cost r ≲ D.α := by
  simpa only [cost, Real.rpow_zero, mul_one] using
    (Bound.refl D.α).mul (rpow_bound h (by norm_num : -(1 / 2 : ℝ) ≤ 0))

lemma cost_small (D : Scene) (h : Ev (1 ≤ r)) : D.cost r ≺ 1 :=
  (D.cost_le h).trans_strict D.reg.small

lemma spin_param (D : Scene) : ‖(-3 : ℝ) • D.a‖ ≲ 1 := by
  simp only [norm_smul]
  exact D.spin.bound.const_mul _

lemma param (D : Scene) (s : Chart) (hm : r⁻¹ ≲ 1) :
    ‖s.param r⁻¹ D.a‖ ≲ 1 := by
  have ha : ‖(-3 : ℝ) • s.orient D.a‖ ≲ 1 := by
    cases s
    · exact D.spin_param
    · simpa only [orient, smul_neg, norm_neg] using D.spin_param
    · exact D.spin_param
  simpa only [Chart.param, norm_smul, Real.norm_eq_abs, one_pow, one_mul] using (hm.pow 2).abs.mul ha

lemma Probe.xeq (h : Probe D s r z) : Ev (x ∘ D.Y s r =ᶠ[𝓝 z] x) := by
  filter_upwards [h.depth'] with _ hx
  filter_upwards [continuous_x.continuousAt (Iio_mem_nhds hx.2)]
    with _ hx using s.x_toAP _ _ _ hx

lemma Probe.zoom_eq (h : Probe D s r z) :
    Ev (D.Y s 1 (zoom r z) = zoom r (D.Y s r z)) := by
  filter_upwards [h.scale, h.depth'] with _ hr hx using s.zoom_toAP _ _ hr hx.2

lemma Probe.jet (h : Probe D s r z) (k : ℕ) :
    J k 1 (D.Y s r) z :=
  chart_jet h.toNormal D.spin.bound (by simpa only [mul_one] using h.mass.mul (.const (s.shift D.A))) k

lemma Probe.near_x (h : Probe D s r z) {u : V 4} (hn : Near (𝓝 u) (D.Y s r z)) :
    Near (𝓝 (x u)) (x z) :=
  (Handoff.near_x hn).congr (h.xeq.mono fun e => e.self_of_nhds)

lemma Probe.view (h : Probe D s r z) : View D s r (D.Y s r z) := by
  refine ⟨⟨h.scale, ?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [h.depth_pos, h.xeq] with _ hx he
    exact (show x (D.Y s r z) = x z from he.self_of_nhds).symm ▸ hx
  · obtain ⟨u, hu⟩ := (h.jet 0).extract
    exact ⟨u, hu.near, (h.depth_limit (h.near_x hu.near)).2⟩
  · filter_upwards [h.inside, h.zoom_eq] with _ hi he
    rwa [← he]
  · intro u hn
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.5) ((Near.const _).le (hn.apply 0) ?_)
    filter_upwards [h.lower, h.zoom_eq, h.pos] with _ ht he hr
    rw [he, zoom_time, mul_comm] at ht
    exact (lt_of_mul_lt_mul_left ht hr.le).le

/-! ## AP input -/

lemma une {q : Q} (hq : ‖q‖ ∈ Icc (1 / 2 : ℝ) 2) : q ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hq.1)

def state (D : Scene) (s : Chart) [UIdx] (r : ℝ) (i : Bool) : Raw :=
  focus r ((D.W i).raw s.wing)

lemma focus_valid {s : Raw} {r : ℝ} {z : V 4} {p : AP.Pt}
    (hr : 1 ≤ r) (hz : x z < 2) (h : Valid ∞ s (zoom r z))
    (ht : p.v = z 0) (hx : p.w = x z) (hu : p.u ≠ 0) :
    IsEquiv (focus r s) ∧ ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (focus r s) q ∧ FullAt 1 1 (focus r s) q := by
  have h0 := (zero_lt_one.trans_le hr).ne'
  have cd (p : AP.Pt) : ContDiffAt ℝ ∞ (AP.Pt.zoom r) p :=
    (AP.Pt.contDiffAt_zoom (p := (r, p)) h0).comp p
      (contDiffAt_const.prodMk contDiffAt_id)
  have hok := h.ap (p := p.zoom r) (by rw [zoom_time, ← ht]; rfl)
    (by rw [x_zoom hz (scaled_lt hr hz), ← hx]; rfl) hu
  refine ⟨h.equiv.zoom r, ?_⟩
  filter_upwards [(cd p).continuousAt.eventually hok] with q ⟨_, hd, hf⟩
  exact ⟨(State.contDiffAt_zoom (p := (r, s (q.zoom r))) h0).comp
      (f := fun q => (r, s (q.zoom r))) q
      (contDiffAt_const.prodMk (hd.comp q (cd q))),
    hf.zoom h0 (hd.differentiableAt (by simp)) (differentiableAt_const _)⟩

lemma outgoing (D : Scene) (s : Chart) :
    FocusNear (D.k + 3) s.wing D.A (s.orient D.a) D.d D.α
      (fun i => (D.W i).raw s.wing) := by
  cases s
  · exact D.leave.past
  · exact D.leave.future
  · exact D.leave.past

lemma limit_lower {x : Hy ℝ} {u : ℝ} (hn : Near (𝓝 u) x)
    (hu : 0 < u) : 1 ≲ x := by
  by_contra he
  exact hu.ne' (hn.unique (near_zero_iff.mpr he))

lemma zoom_product {r : ℝ} {z : V 4} (hr : 1 ≤ r) (hz : x z < 2) :
    zoom r z 0 * x (zoom r z) = z 0 * x z := by
  rw [zoom_time, x_zoom hz (scaled_lt hr hz), mul_mul_mul_comm,
    mul_inv_cancel₀ (zero_lt_one.trans_le hr).ne', one_mul]

lemma View.ap (h : View D s r z) {j : ℕ} (hj : j ≤ D.k + 1) {p : Hy AP.Pt}
    (ht : Ev (p.v = z 0)) (hx : Ev (p.w = x z)) (hu : Ev (‖p.u‖ ∈ Icc (1 / 2 : ℝ) 2)) :
    APClose D.d j (D.cost r) r⁻¹ (s.param r⁻¹ D.a) (D.state s r) p := by
  have ht0 : Ev (s.wing.start D.A ≤ r * p.v) := by
    filter_upwards [h.inside, ht] with _ hi ht
    rw [ht]
    exact hi.time.le
  have hw : Ev (p.v * p.w ∈ s.wing.range) := by
    filter_upwards [h.inside, ht, hx, h.scale, h.depth'] with _ hi ht hx hr hd
    rw [ht, hx, ← zoom_product hr hd.2]
    exact mem_of_mem_nhds (hi.range_mem D.size)
  obtain ⟨v, hv, _⟩ := h.limit
  have hv' := (hv.apply 0).congr (ht.mono fun h => h.symm)
  have hx' := (near_x hv).congr (hx.mono fun h => h.symm)
  obtain ⟨q, hq⟩ := exists_near_of_norm_le (hu.mono fun h => h.2)
  obtain ⟨hc, hp⟩ := D.outgoing s r p h.scale ((v 0, x v), q)
    (h.pos_limit hv) ((hv'.prodMk hx').prodMk hq) ht0 hw
    ((h.depth.and hx).mono fun hh => hh.1.1.trans_eq hh.2.symm) hu
  refine ⟨?_, hc.of_le (by omega), hp.of_le (by omega)⟩
  filter_upwards [D.leave.fits, h.scale, h.depth', h.inside, ht, hx, hu]
    with _ hf hr hd hi ht hx hu i
  exact focus_valid hr hd.2 (wing_valid D.size (hf i) hi) ht hx (une hu)

/-! ## Early (compact) patch -/

lemma early_twin (D : Scene) {p : Hy AP.Pt}
    (hp : Ev (p ∈ (Chest.late (7 * D.A)).set))
    (hu : Ev (‖p.u‖ ∈ Icc (1 / 2 : ℝ) 2)) :
    KP.LensTwin D.d (D.k + 3) D.α
      (fun i q => (D.c i).u q - (Chest.target D.a).u q) p := by
  have each (i : Bool) : JetAt .base (D.k + 3) D.α
      (fun y => (D.c i).u (p.lens y) - (Chest.target D.a).u (p.lens y)) p := by
    refine .of_bound (.refl _) ?_
    filter_upwards [D.enter, hp, hu] with _ he hp hu using (he.near i).slab p hp hu
  refine ⟨each _, each _, ?_⟩
  simp only [Function.comp_apply, sub_sub_sub_cancel_right]
  refine .of_bound (.refl _) ?_
  filter_upwards [D.enter, hp, hu] with _ he hp hu using he.pair.slab p hp hu

lemma early_ap (D : Scene) (hz : Ev (z ∈ zone 0.02)) (he : Ev (advanced z < 5.5 * D.A))
    {p : Hy AP.Pt} (ht : Ev (p.v = radial D.a z 0))
    (hx : Ev (p.w = x (radial D.a z))) (hu : Ev (‖p.u‖ ∈ Icc (1 / 2 : ℝ) 2)) :
    APClose D.d D.k D.α 1 ((-3 : ℝ) • D.a) (fun i => (D.c i).u) p := by
  have hw : Ev (p.w ∈ Ioo 0 0.62) := by
    filter_upwards [hz, hx] with _ hz hx
    rw [hx]; exact radial_depth _ hz
  have hp : Ev (p ∈ (Chest.late (7 * D.A)).set) := by
    filter_upwards [hz, he, ht, hw, hu] with _ hz he ht hw hu
    exact compact_mem D.size (by rw [ht]; exact ⟨hz.2.2, he⟩) hw (une hu)
  have tw := D.early_twin hp hu
  refine ⟨?_, tw.fst.of_le (Nat.le_succ _), (tw.snd.of_le (Nat.le_add_right ..)).mono ?_⟩
  · filter_upwards [D.enter, hz, he, ht, hx, hu] with _ h hz he ht hx hu i
    have hv := early_valid D.size D.a (h.late i) hz he
    exact ⟨hv.equiv, (hv.ap ht hx (une hu)).mono fun _ h => h.2⟩
  · refine Bound.of_le (D.reg.pos.mono fun h => h.le) ?_
    filter_upwards [D.reg.pos, hw] with _ h hw
    exact le_mul_of_one_le_right h.le (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      hw.1 (hw.2.le.trans (by norm_num)) (by norm_num))

end Scene

/-! ## Metric estimates with fixed chart -/

namespace BTwin

variable {k : ℕ} {d A : Hy ℝ} {f g : Hy (Bool → Tensor)} {z : Hy (V 4)}

lemma congr_metric (h : BTwin d k A f z)
    (he : Ev (∀ i, g i =ᶠ[𝓝 z] f i)) : BTwin d k A g z := by
  constructor
  · filter_upwards [h.cd, he] with _ hc he i using (hc i).congr_of_eventuallyEq (he i)
  · intro i
    exact (Bound.of_ev_eq (he.mono fun he => bnorm2_congr (he i))).trans (h.size i)
  · exact (Bound.of_ev_eq (he.mono fun he =>
      bnorm2_congr ((he false).sub (he true)))).trans h.diff

lemma from_twin (hx : Ev (x z ∈ Ioo 0 1.5)) (h : Twin d (k + 2) A f z) :
    BTwin d k A f z := by
  refine ⟨?_, fun i => bnorm2_of_jet hx (h.member i), bnorm2_of_jet hx h.diff⟩
  filter_upwards [h.left.cd, h.right.cd] with _ hl hr
  rintro (_ | _) <;> assumption

lemma to_twin (h : BTwin d k A f z)
    (hx : Ev (x z ∈ Ioo 0 1.5)) (hx' : 1 ≲ x z) :
    Twin d (k + 2) A f z :=
  ⟨jet_of_bnorm2 hx hx' (h.cd.mono fun hc => hc _) (h.size _),
   jet_of_bnorm2 hx hx' (h.cd.mono fun hc => hc _) (h.size _),
   jet_of_bnorm2 hx hx' (h.cd.mono fun hc => (hc false).sub (hc true)) h.diff⟩

end BTwin

section Fixed

namespace Scene

/-- Comparison to the linear Kerr reference, after zoom. -/
@[expose] public def Compares (D : Scene) (s : Chart) (r : Hy ℝ) (g : Hy (Bool → Tensor))
    (z : Hy (V 4)) : Prop :=
  BTwin D.d D.k (D.cost r)
    (fun i => Coord.pullback (zoom r) (g i) - s.extension r⁻¹ D.a) z

variable [Conversion]
variable {D : Scene} {s : Chart} {r : Hy ℝ} {z : Hy (V 4)}

public lemma Probe.compare [PhysicalAPI] (h : Probe D s r z)
    {g : Hy (Bool → Tensor)}
    (he : Ev (∀ i, g i =ᶠ[𝓝 (zoom r z)] piece s D.A D.a (D.W i))) :
    Compares D s r g z := by
  refine (Conversion.transfer (s := D.state s r)
    D.reg.pair (D.cost_small h.scale) h.mass (D.param s h.mass)
    h.bound h.depth (h.jet _) h.xeq (fun _ => h.view.ap (Nat.le_succ _))).congr_metric ?_
  have hf : Ev (s = .F → r⁻¹ * x z < 0.1) := eventually_imp_distrib_left.mpr h.future
  filter_upwards [h.scale, h.depth', he, hf, h.germ (r⁻¹ * s.shift D.A) D.a]
    with _ hr hx he hf hg i
  exact ((zoom_pullback_congr hx.2 (he i)).trans
    (piece_zoom s hr hx hf (D.W i))).sub hg.symm

/-- Away from null infinity this gives tracking in ordinary jets of
the normalized metric in wing coordinates. Allowing arbitrary accessible
arguments will let us precompose with moving charts. -/
lemma View.escort (h : View D P r z) (hx : 1 ≲ x z) :
    ∃ M, Escort D.d (D.k + 3) (D.cost r) (cg 1 (KP.model r⁻¹ (P.param r⁻¹ D.a)))
      (fun i => cg 1 (D.state P r i)) z M := by
  have hs := D.cost_small h.scale
  have ha := D.param P h.mass
  have hb' := Conversion.transfer (Y := id)
    D.reg.pair hs h.mass ha h.bound h.depth (.id (Budget.bound_base.mpr h.bound))
    (.of_forall (.refl _ _)) (fun _ => h.ap (j := D.k + 1) le_rfl)
  simp only [Coord.pullback_id] at hb'
  obtain ⟨M, hv⟩ := J.extract (model_jet h.toBase D.spin.bound (D.k + 3))
  exact ⟨M, ⟨hs, hv.center, hb'.to_twin h.depth hx⟩, hv.near⟩

public lemma early_compare (D : Scene) (hz : Ev (z ∈ zone 0.02))
    (he : Ev (advanced z < 5.5 * D.A)) (hn : Normal P 1 z) :
    BTwin D.d D.k D.α (fun i => D.metrics i - P.extension 1 D.a) z := by
  have hx : Ev (x ∘ radial D.a =ᶠ[𝓝 z] x) := by
    filter_upwards [hz] with _ hz
    filter_upwards [zone_mem_nhds hz] with _ hz using x_radial _ (zone_depth hz).2
  refine (Conversion.transfer (s := fun i => (D.c i).u)
    D.reg.pair D.reg.small .rfl D.spin_param hn.bound hn.depth ?_ hx ?_).congr_metric ?_
  · simp only [radial_eq]
    simpa only [inv_one] using chart_jet hn D.spin.bound .zero _
  · exact fun _ => D.early_ap hz he
  · filter_upwards [hz, he, hn.germ 0 D.a] with _ hz he hg i
    rw [inv_one, Chart.param, one_pow, one_smul, ← radial_eq] at hg
    exact (sew_early D.size _ hz he).sub hg.symm

end Scene
end Fixed

/-! ## Moving pullbacks

The ordinary-jets lemma uses `Escort` calculus, tracking pairs.
We'll also need a secant analogue.
-/

section
open SmoothBranching.Extensions

abbrev Jac := V 4 →L[ℝ] V 4
abbrev Pack := (V 4 × V 4) × (Jac × Mat 4 4)
def jacM (L : Jac) : Mat 4 4 :=
  Matrix.of fun i j => L (Pi.single j 1) i

def outPB (p : Pack) :=
  (x p.1.1 / x p.1.2) ^ 2 • pull p.2.2 (jacM p.2.1)

lemma outPB_cd {p : Pack} (h : x p.1.1 < 2) (h' : x p.1.2 ∈ Ioo 0 2) :
    ContDiffAt ℝ ∞ outPB p := by
  have b : ContDiffAt ℝ ∞ (fun p => jacM p.2.1) p :=
    contDiffAt_matrix.mpr fun i j => contDiffAt_pi.mp
      (contDiffAt_id.snd.fst.clm_apply (contDiffAt_const (c := Pi.single j 1))) i
  exact ((((contDiffAt_x h).comp (g := x) p contDiffAt_id.fst.fst).div
    ((contDiffAt_x h'.2).comp (g := x) p contDiffAt_id.fst.snd) h'.1.ne').pow 2).smul
    (contDiffAt_id.snd.snd.pull b)

variable {θ : Quad}

@[elab_without_expected_type]
public lemma post {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : Hy (Four → E)} {x : E} {f : E → F}
    (hq : θ.Smooth q) (hn : Near (𝓝 x) (q (false, false))) (hc : ContDiffAt ℝ ∞ f x) :
    θ.Smooth (fun i => f (q i)) :=
  hq.post ((hq.toLoose.limit_eq (a := (false, false)) hn).symm ▸ hc.of_le (by decide))

/-- Comparison at first order in parameters under a moving repull. -/
public lemma secant_repull {Y : Hy (Four → V 4 → V 4)}
    {g : Hy (Four → Tensor)} {z y : V 4}
    (hx : x z < 2) (hy : x y ∈ Ioo 0 2)
    (hq : θ.Smooth (fun i => Y i z)) (hn : Near (𝓝 y) (Y (false, false) z))
    (hd : θ.Smooth (fun i => fderiv ℝ (Y i) z))
    (hg : θ.Smooth (fun i => g i (Y i z))) :
    θ.Smooth (fun i => repull (Y i) (g i) z) := by
  have hb := hd.prod hg
  have ha := (Quad.Smooth.const z).prod hq
  exact post (ha.prod hb) (((Near.const z).prodMk hn).prodMk (hb.near _))
    (outPB_cd hx hy)

lemma move_repull {k : ℕ} {d A : Hy ℝ}
    {Y : Hy (Bool → V 4 → V 4)} {R : Hy (V 4 → V 4)}
    {g : Hy (Bool → Tensor)} {G : Hy Tensor}
    {z : Hy (V 4)} {z₀ u : V 4}
    (hz : Near (𝓝 z₀) z) (hx : x z₀ < 2)
    (hu : x u ∈ Ioo 0 2)
    (hy : Escort d (k + 1) A R Y z u)
    (hg : ∀ y : Hy (V 4), Near (𝓝 u) y → ∃ M, Escort d (k + 1) A G g y M) :
    Twin d k A (fun i => repull (Y i) (g i) - repull R G) z := by
  have hy' := hy.lower (Nat.le_succ k)
  obtain ⟨_, hb⟩ := hy'.track.after_any fun y h => hg y (h.near_left hy.near)
  obtain ⟨_, hj⟩ := hy.track.fderiv
  have ha := ((Center.id.visible hz).escort hy.track.small).prod hy'
  exact ((ha.prod (hj.prod hb)).map _ (outPB_cd hx hu)).track.err

end

/-! ## The strip -/

namespace Scene

/-- Coarse seam bound. -/
public lemma steady (D : Scene) (i : Bool) : Ev (Steady D.A D.a (D.W i)) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun hb => ev_imp.mpr fun hu => ?_
  have hv := J.boundVal ((D.leave.seam u hb hu).member i)
  have hr : Ev (1 ≤ Real.exp u.t) := by
    filter_upwards [hb] with _ hb
    exact le_trans (by linarith only [D.size.large] : 1 ≤ 3 * D.A) hb.1.1
  have hs := sigma_decay hr (Near.const 0) (j := 15) (β := 0) (by norm_num)
  simp only [Real.log_exp, add_zero, Real.rpow_zero] at hs
  have hs := D.reg.small.mul_bound hs (.of_forall one_ne_zero)
  simp only [one_mul] at hs
  have hj := near_zero_iff.mpr (hv.trans_strict hs)
  filter_upwards [hj.ev (ge_mem_nhds (by norm_num : (0 : ℝ) < 0.01))] with _ he
  rw [bridge, interpolate, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans he

/-- Crossing the strip in a common system of units with access to both
AP charts. The estimates below compare to the past-side reference. -/
public structure Cross (D : Scene) (r : Hy ℝ) (z : Hy (V 4)) : Prop where
  left : Probe D P r z
  right : Probe D F r z
  strip : Ev (Strip D.A (zoom r z))

variable {D : Scene} {s : Chart} {r : Hy ℝ} {z : Hy (V 4)}
variable {u : V 4}

namespace Cross

variable (h : Cross D r z)
include h

/-! ### Aperture margin -/

lemma left_depth (hn : Near (𝓝 u) (D.Y P r z)) : x u ∈ Ioo 0 1.5 :=
  ⟨h.left.x_pos (h.left.near_x hn) rfl, (h.left.depth_limit (h.left.near_x hn)).2⟩

lemma left_margins :
    Ev (3 * D.A < r * D.Y P r z 0 ∧ D.Y P r z 0 * x (D.Y P r z) < 1.03) := by
  filter_upwards [h.left.scale, h.left.view.depth', h.left.zoom_eq, h.strip]
    with _ hr hx eq hs
  have et : r * D.Y P r z 0 = p D.A (zoom r z) := by
    rw [← zoom_time, ← eq]
    exact P_time ..
  refine ⟨(D.size.lt_strip_p hs.1 hs.2.1).trans_eq et.symm, ?_⟩
  rw [← zoom_product hr hx.2, ← eq, Y,
    x_toAP _ _ _ _ (zone_depth hs.1).2, P_time]
  exact hs.2.2

/-- Every infinitesimally nearby point works in the past wing. -/
lemma halo (hn : Near (𝓝 u) (D.Y P r z))
    {y : Hy (V 4)} (hy : Near (𝓝 u) y) :
    View D P r y := by
  have hx := h.left_depth hn
  have ht := h.left.view.pos_limit hn
  have hb : Base r y := ⟨h.left.scale, (near_x hy).open isOpen_Ioi hx.1, _, hy, hx.2⟩
  refine ⟨hb, ?_, fun hz => hy.unique hz ▸ ht⟩
  have upper : u 0 * x u < Wing.high .past :=
    (((hn.apply 0).mul (near_x hn)).le (.const _)
      (h.left_margins.mono fun h => h.2.le)).trans_lt (by norm_num [Wing.high])
  filter_upwards [
    ((hy.apply 0).mul (near_x hy)).ev_lt (.const _) upper,
    (hn.apply 0).ev_lt ((Near.const (3 : ℝ)).mul (hy.apply 0))
      (lt_mul_of_one_lt_left ht (by norm_num)),
    hb.scale, hb.depth', h.left_margins] with _ hu ht hr hx hm
  have hp := zero_lt_one.trans_le hr
  constructor
  · rw [x_zoom hx.2 (scaled_lt hr hx.2)]
    exact ⟨mul_pos (inv_pos.mpr hp) hx.1, scaled_lt hr hx.2⟩
  · have hl := hm.1.trans (mul_lt_mul_of_pos_left ht hp)
    rw [mul_left_comm r] at hl
    exact lt_of_mul_lt_mul_left hl (by norm_num)
  · rwa [zoom_product hr hx.2]

/-! ### Interpolation in the spin lift -/

lemma lift :
    ∃ (l : Hy (V 4 → Pt)) (v : Pt), Visible (D.k + 3) l z v ∧ v.q ≠ 0 ∧
      Ev (∀ᶠ y in 𝓝 z, Over (D.Y F r y) (l y)) := by
  obtain ⟨_, hj⟩ := (h.right.jet (D.k + 3)).extract
  have hv := h.right.view
  obtain ⟨g, hg, he⟩ := exists_section (hv.pos_limit hj.near) (hv.limit_lt hj.near)
  refine ⟨_, _, hj.map g hg, he.self_of_nhds.ne, ?_⟩
  filter_upwards [hj.jet.cd, hj.near.ev he.eventually_nhds] with _ hc he
  exact hc.continuousAt.eventually he

variable {l : Hy (V 4 → Pt)} {v : Pt}

omit h in
lemma cd_base {p : (ℝ × V 3) × V 4 × Pt}
    (hp : 0 < p.2.1 0) (hx : x p.2.1 < 2) (hd : p.1.1 * x p.2.1 < 1 / 2) :
    ContDiffAt ℝ ∞ (fun p => base p.1.1 p.1.2 p.2.1 p.2.2) p := by
  have hi : ContDiffAt ℝ ∞ (fun y => y) p := contDiffAt_id
  have ct := contDiffAt_pi.mp hi.snd.fst 0
  have cx := (contDiffAt_x hx).comp (g := x) p hi.snd.fst
  have cq := contDiffAt_rotLift hi.fst.snd
    ((cd_turn (gap_ne hd)).comp (g := turn) p (hi.fst.fst.mul cx)) hi.snd.snd.snd
  exact (contDiffAt_fromAP hp).comp p ((ct.prodMk cx).prodMk cq)

lemma base_info (hl : Visible (D.k + 3) l z v) (hv : v.q ≠ 0) :
    ∃ b, Visible (D.k + 3) (baseLift D.A r D.a l) z b ∧ b.q ≠ 0 ∧ b.ap.w < 2 := by
  obtain ⟨y, hy⟩ := (h.left.jet (D.k + 3)).extract
  obtain ⟨m, hm⟩ := h.left.mass_limit
  obtain ⟨a, ha⟩ := extractNear D.spin.bound
  have hp := h.left.view.pos_limit hy.near
  have hx := h.left.view.limit_lt hy.near
  have hf := h.right.future_limit hm (h.left.near_x hy.near) rfl
  refine ⟨base m a y v,
    (((Center.const _).visible (hm.prodMk ha)).prod (hy.prod hl)).map _
      (cd_base hp hx hf), rotLift_ne_zero _ _ hv, ?_⟩
  rw [base, ap_fromAP hp]; exact hx

variable [PhysicalAPI]

lemma slip_twin (hl : Visible (D.k + 3) l z v)
    (ho : Ev (∀ᶠ y in 𝓝 z, Over (D.Y F r y) (l y))) :
    Twin D.d (D.k + 3) (D.cost r) (fun i => slip r D.a (D.W i) l) z := by
  let lift : Hy (V 4 → Pt) := tick r ∘ l
  have hb : Ev (Wing.future.band D.A (lift z)) := by
    filter_upwards [ho, h.strip, h.right.scale, h.right.depth'] with _ ho hs hr hx
    exact strip_band D.size hs (future_tick hr hx.2 ho.self_of_nhds)
  have hr : Ev (lift z).Regular := ho.mono fun ho => ho.self_of_nhds.regular
  refine ((D.leave.seam (lift z) hb hr).comp_right (r := lift) ?_).mono
    ((Bound.refl _).mul (sigma_decay h.right.scale hl.near.fst.fst (by norm_num)))
  simpa only [lift, Function.comp_apply, tick_sub] using hl.center.jet

/-- The normalized charts, close to the past-side chart at the
seam-error rate (including in difference estimates). -/
lemma charts :
    ∃ (Y : Hy (Bool → V 4 → V 4)) (u : V 4),
      Escort D.d (D.k + 3) (D.cost r) (D.Y P r) Y z u ∧
      Ev (∀ i : Bool, Reads D.A r D.a (D.W i) (Y i) z) := by
  obtain ⟨l, v, hl, hv, ho⟩ := h.lift
  obtain ⟨b, hb, hq, hd⟩ := h.base_info hl hv
  have hs := D.cost_small h.left.scale
  have he : Escort D.d (D.k + 3) (D.cost r) (fun _ => 0)
      (fun i => slip r D.a (D.W i) l) z 0 :=
    ⟨⟨hs, .const _, by simpa only [sub_zero] using h.slip_twin hl ho⟩, .const _⟩
  have ha := ((hb.escort hs).prod he).map _ cd_interpolate.contDiffAt
  have eq (u : Pt) : Function.uncurry interpolate (u, 0) = u := by simp [interpolate]
  simp only [eq] at ha
  refine ⟨fun i => project ∘ adjusted D.A r D.a (D.W i) l, project b,
    (ha.map _ (cd_project hq)).congr ?_ (fun _ => .of_forall .rfl), ?_⟩
  · filter_upwards [ho, h.strip, h.left.scale, h.left.depth'] with _ ho hs hr hx
    filter_upwards [ho, (contDiffAt_zoom (k := ∞) r hx.2).continuousAt.eventually hs.eventually,
      continuous_x.continuousAt (Iio_mem_nhds hx.2)] with _ ho hs hx
    exact (base_law D.size hr hx hs ho).1.proj.symm
  · refine eventually_all.mpr fun i => ?_
    have hi : Visible (D.k + 3) (adjusted D.A r D.a (D.W i) l) z b := ha.side i
    filter_upwards [h.strip, h.left.scale, h.left.depth', D.leave.fits, D.steady i, ho, hi.jet.cd,
      hi.near.snd.ev_ne (.const 0) hq,
      (hi.near.map_nhds continuous_ap.continuousAt).fst.snd.ev_lt (.const _) hd]
      with _ hs hr hx hf ht ho cd hq hd
    exact read_adjusted D.size hr hx.2 hs (hf i).toOk ht ho
      (cd.of_le (by exact_mod_cast (by omega : 1 ≤ D.k + 3))) hq hd

/-! ### Comparison on the strip -/

public lemma compare [Conversion] : Compares D P r D.metrics z := by
  obtain ⟨Y, _, ha, he⟩ := h.charts
  obtain ⟨_, hz, _⟩ := h.left.limit
  have hu := h.left_depth ha.near
  have hm := move_repull (k := D.k + 2) hz (h.left.limit_lt hz)
    ⟨hu.1, hu.2.trans (by norm_num)⟩ ha
    (fun _ hy => (h.halo ha.near hy).escort (limit_lower (near_x hy) hu.1))
  refine (BTwin.from_twin h.left.depth hm).congr_metric ?_
  filter_upwards [D.leave.fits, h.strip, h.left.depth', he, h.left.xeq,
    h.left.germ (r⁻¹ * P.shift D.A) D.a] with _ hf hs hx he heq hg i
  refine ((zoom_pullback_congr hx.2 (sew_strip D.size D.a (hf i) hs)).trans
    (he i)).sub (hg.symm.trans ?_)
  filter_upwards [heq, continuous_x.continuousAt (Ioi_mem_nhds hx.1)]
    with _ heq (hy : 0 < x _)
  exact (repull_pb _ hy.ne' heq).symm

end Cross
end Scene

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
