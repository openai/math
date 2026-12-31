module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Beam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Backdrop
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice

/-!
# Construction of the radar table

The local patch: prove the radar optics on a screen.

1. In the bulk, the eikonal errors carry through the gauge change.
   Base phases are close, and satisfy exact optical identities.
2. Fast interaction. Record both the leading action on slow fields
   and the collinear cancellation. Here we exploit separation of
   the two families.
3. Slow geometry. Project the principal matrix and choose a harmless
   drift approximating the first coefficient.
4. Transport. We need only transport up to relative error `O(ε²)`
   (with subpower losses).

Then: assemble the global table in radar coordinates, for use in
retarded estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false

noncomputable section

open scoped Dominance Est Price VPrice

open ER

open scoped Accelerate FastAdditive Fly Weigh
set_option synthInstance.maxSize 512
open Corner (rad dir)
open Robust (Princip flat)
open Topology
open Filter
open scoped ContDiff Real

/-! ## Two optical pictures -/

namespace Scene

variable (S : Scene) (T : Ground)

/-- Pullback of the unperturbed phase; we also use the perturbed
phase, which in radar coordinates is just `signedTime`. -/
def φ (s : Bool) : ScalF := S.F.phase₀ s ∘ S.old

def q (s : Bool) : Pt → Pt := grad4 (S.φ s)

def ξ (s : Bool) (x : Pt) : Pt := chain₁ (S.J T x) (S.q s x)

/-- Leading interaction factor normalized by the transport
coefficient. -/
def line (s : Bool) (x : Pt) : Val :=
  (S.factor T x / (2 * poleSign s)) • port (S.b T x) (S.ξ T s x)

end Scene

/-- Interior regularity and exact optical identities. -/
structure Optical (T : Ground) (S : Scene) (x : Pt) : Prop extends Exposed T S x where
  pos : 0 < rad x
  phase (s) : CAt ⊤ (S.φ s) x
  amp (s) : CAt ⊤ (S.A s) x
  miss (s) : Twist.miss x (S.M T x).2.2 s =
    S.factor T x * (normalizer (S.m x) * S.F.eik T.ax s (S.old x))
  circular (s) : Circular (S.b T x) (S.ξ T s x) (S.A s x)
  transport (s θ) : (S.B T x).run (fringe (S.φ s) (osc θ ∘ S.A s) x) = 0
  sep : S.A true x = 0 ∨ S.A false x = 0

variable {T : Ground}

section
variable {S : Scene} {x : Pt}

lemma miss_eq (hr : Ready T S x) (hp : 0 < rad x) (s)
    (hc : CAt ⊤ (S.F.phase s) (S.old x))
    (he : S.F.phase s ∘ S.old =ᶠ[𝓝 x] signedTime s) :
    Twist.miss x (S.M T x).2.2 s =
      S.factor T x * (normalizer (S.m x) * S.F.eik T.ax s (S.old x)) := by
  have hg : grad4 (S.F.phase s ∘ S.old) x = ray s x :=
    (grad_congr he).trans (grad_signed s hp)
  unfold Twist.miss nullity Series.eik
  rw [Scene.M_mat]
  change _ = _ * (_ * nullForm (S.m x)
    (grad4 (S.F.phase s ∘ T.ax.localize) (S.lab T x)))
  rw [(hr.axis_depicts hc).grad, hg, ← radarMat_form]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rfl

lemma make_optical {l : ℝ} (hl : 0 < l) (hx : Exposed T S x) (hp : 0 < rad x)
    (ho : S.old x ∈ exterior l T.U)
    (he : ∀ s, S.F.phase s ∘ S.old =ᶠ[𝓝 x] signedTime s)
    (hc : S.F.Smooth l T.U)
    (hs : S.F.A true (S.old x) = 0 ∨ S.F.A false (S.old x) = 0)
    (hw : ∀ s, BeamEq T.s T.base (S.F.phase₀ s ∘ T.ax.localize)
      (S.F.radiation s ∘ T.ax.localize) (S.lab T x)) :
    Optical T S x := by
  have ha (s) : CAt ⊤ (S.F.radiation s) (S.old x) := by
    have hp' := lt_trans (inv_pos.mpr hl) ho.2
    exact ((cAt_rad hp').inv hp'.ne').smul (hc.A s _ ho)
  have ph s := hx.axis_depicts (hc.phase₀ s _ ho)
  have rad' s := hx.axis_depicts (ha s)
  have hb s := shade_beam hx.base_depicts (ph s) (rad' s) (hw s)
  refine ⟨hx, hp, fun s => (ph s).radar, fun s => (rad' s).radar,
    fun s => miss_eq hx.toReady hp s (hc.phase s _ ho) (he s),
    fun s => (hb s).1, fun s => (hb s).2 _, ?_⟩
  simpa only [Scene.A, Function.comp_apply, Series.radiation, smul_eq_zero]
    using hs.imp (fun h => Or.inr h) (fun h => Or.inr h)

lemma Optical.line (h : Optical T S x) (s) : CAt ⊤ (S.line T s) x := by
  have hξ : CAt ⊤ (S.ξ T s) x := by
    unfold Scene.ξ Scene.q chain₁ grad4
    est [h.J, h.phase s]
  exact (h.factor.div_const _).smul ((port_reg h.bt _).comp
    (f := fun y => (S.b T y, S.ξ T s y)) x (h.b.prodMk hξ))

end

variable {K : Scale} {S : ℋ Scene} {r : ℝ} {x : ℋ Pt}
local notation "k" => (K.val)
local notation "ε" => (a K.val)

namespace Screen
variable (P : Screen K T S r) (hx : T.Site r x) (hb : Bright K x)
include P hx hb

lemma optical_germ : Ev (∀ᶠ y in 𝓝 x, Optical T S y) := by
  have ready := hx.germ (p := Exposed T S) (fun _ => P.exposed)
  evt [ready, bulk_pos (P.lit hx hb), P.exterior_old hx hb, P.phases hx hb,
       P.spec.smooth, P.spec.sep, P.spec.wave, show Ev (0 < k) by weigh]
    with ready hp ho he hc hs hw hk
  filter_upwards [ready, near_lt_rad hp,
    (rad_cont.comp S.continuous_old).continuousAt.eventually (lt_mem_nhds ho.2),
    eventually_eventually_nhds.mpr he] with y hr hp' ho' he'
  have hoy : S.old y ∈ exterior k T.U := ⟨interior_subset hr.clean.mem, ho'⟩
  exact make_optical hk hr hp' hoy (fun s => he'.mono fun _ h => h s) hc (hs _ hoy)
    (fun s => hw s _ hoy)

lemma optical : Ev (Optical T S x) := (P.optical_germ hx hb).mono fun h => h.self_of_nhds

/-- Conormal eikonal defect. -/
lemma miss (s) :
    K.g.Sym ⊤ (fun y => Twist.miss y (S.M T y).2.2 s)
      x (con k x) (ε ^ 2 * k⁻¹ / rho k x) := by
  have hn := image_bound (f := normalizer) (P.m hx)
    (fun _ h => normalizer_reg (P.m_temporal hx h))
  have ho := P.exterior_old hx hb
  have h := P.pull ((P.spec.eik s _ ho).cost (cost_out ho))
  apply (((P.factor hx).of_ordinary.mul (hn.of_ordinary.mul h)).mono ?_).congr
  · exact (P.optical_germ hx hb).mono fun hr => hr.mono fun _ h => h.miss s
  · unfold p
    weigh [P.ledger x, bulk (P.lit_old hx hb)]

/-- Change in phase (no frequency factor here). -/
lemma slip (s) :
    K.g.Sym ⊤ (signedTime s - S.φ s) x (con k x) (ε ^ 2 * rho k x) := by
  have h := P.spec.phase_step (P.exterior_old hx hb) (P.radial_old hx) s
  apply ((P.pull h).mono (by weigh [P.ledger x])).congr
  evt [P.phases hx hb] with he
  exact he.mono fun _ h => congrArg (· - _) (h s).symm

lemma slip_q (s) :
    K.g.Sym ⊤ (fun y => ray s y - S.q s y) x (con k x) (ε ^ 2) := by
  apply (((P.slip hx hb s).con_grad).mono (by weigh)).congr
  evt [P.optical_germ hx hb] with h
  filter_upwards [h] with y h
  have eq := jet_one_split (cAt_signed s h.pos) (h.phase s)
  rw [jet_one, jet_one, jet_one, grad_signed s h.pos] at eq
  exact congrArg (fun j => j.2.1) eq

lemma q (s) : K.g.Sym ⊤ (S.q s) x (con k x) 1 := by
  have h := (sym_ray (P.lit hx hb) s).sub ((P.slip_q hx hb s).mono (by weigh))
  simpa only [sub_sub_cancel] using h

lemma line (s) :
    K.g.Sym ⊤ (S.line T s) x (con k x) 1 := by
  let u : ℋ (Pt → Val × Jac × Pt) := fun y => (S.b T y, S.J T y, S.q s y)
  have hu : K.g.Sym ⊤ u x (con k x) 1 :=
    (P.b hx).of_ordinary.prodMk ((P.J hx).of_ordinary.prodMk (P.q hx hb s))
  obtain ⟨b, ht, hbc, -⟩ := P.metrics_cv hx
  obtain ⟨J, hJ⟩ := (P.J hx).val.exists_cv
  obtain ⟨q, hr⟩ := (sym_ray (G := ordinary) (P.lit hx hb) s).val.exists_cv
  have hq : Cv (S.q s x) q := by
    apply cv_like (K := K) hr
    simpa only [neg_sub] using (P.slip_q hx hb s).val.neg.trans (b := ε) (by weigh)
  have hc : Cv (u x) (b, J, q) := hbc.prodMk_nhds (hJ.prodMk_nhds hq)
  let f : Val × Jac × Pt → Val × Pt := fun z => (z.1, chain₁ z.2.1 z.2.2)
  have hf : CAt ⊤ f (b, J, q) := by unfold f chain₁; est
  have hp := hu.drift.post_smooth_cv hc ((port_reg ht _).comp (f := f) _ hf)
  unfold Scene.line
  simp only [div_eq_mul_inv]
  exact (((P.factor hx).of_ordinary.mul (.const (.const _))).smul hp).mono (by weigh)

end Screen

/-! ## Leading interactions

Operate first on model jets with exact identities, using the *new*
phase angle but *old* phase gradient. (These are model jets only;
they need not come from a function!) In this calculation separation
of wave families matters only for `Optical.cross`.

Then approximate the genuine jets with these model jets (`train`),
so also the fast operator with its linear model. This gets two
approximations to relative error `err`:

* `potential_hit`: leading action on a slow field is polarized
* `cancel_hit`: leading action of the fast operator on a jet
  with quarter-shifted polarization vanishes.
-/

/-- Action of the model potential. -/
def strike (l : ℝ) (A : Bool → CTenF) (L : Bool → TenF) (x : Pt) (v : Val) : Val :=
  ∑ s, (L s x ⬝ᵥ v) •
    (2 * poleSign s * (a l * l)) • osc (l * signedTime s x) (A s x)

lemma Op.zero_run (j : Jet Val) : Op.run 0 j = 0 :=
  (Op.clm.flip j).map_zero

lemma oscJet_zero (θ : ℝ) (q : Pt) : oscJet θ q 0 = 0 := by
  ext <;> simp [oscJet, osc_zero]

namespace Scene
variable (S : Scene) (T : Ground)

/-- Monochromatic scaled jet, constructed with the old phase
gradient to get exact collinearity. -/
def monojet (l : ℝ) (s : Bool) (x : Pt) : Jet Val :=
  oscJet (l * signedTime s x) (S.q s x) (S.A s x)

def crossjet (l : ℝ) (s : Bool) (x : Pt) : Jet Val :=
  oscJet (l * signedTime s x) (S.q s x) (Complex.I • S.A s x)

def train (l : ℝ) (x : Pt) : Jet Val :=
  (a l * l⁻¹) • ∑ s, S.monojet l s x

def model (l : ℝ) (x : Pt) : Op :=
  ∑ s, (a l * l) • S.glint T x (S.monojet l s x)

lemma glint_train {l : ℝ} (hl : l ≠ 0) (x : Pt) :
    l^2 • S.glint T x (S.train l x) = S.model T l x := by
  unfold model train
  have ha : l^2 * (a l * l⁻¹) = a l * l := by
    rw [pow_two, mul_assoc, mul_left_comm l (a l), mul_inv_cancel₀ hl, mul_one, mul_comm]
  rw [map_smul, smul_smul, ha, map_sum, Finset.smul_sum]

end Scene

namespace Optical
variable {S : Scene} {x : Pt} (h : Optical T S x) (l : ℝ)
include h

lemma potential (s) (v : Val) :
    mulV ((a l * l) • (S.glint T x (S.monojet l s x)).1) v =
    (S.line T s x ⬝ᵥ v) •
      (2 * poleSign s * (a l * l)) • osc (l * signedTime s x) (S.A s x) := by
  have hn := (h.circular s).opt
  unfold Scene.ξ at hn
  unfold Scene.glint Scene.monojet Scene.line Scene.ξ
  rw [smul_mulV, glint_potential h.bt _ hn, smul_dotProduct, smul_eq_mul,
    smul_smul, smul_smul]
  congr 1
  have hn : 2 * poleSign s ≠ 0 := by cases s <;> norm_num [poleSign]
  rw [← mul_assoc _ _ (a l * l), mul_right_comm _ _ (2 * poleSign s), div_mul_cancel₀ _ hn]
  ring

lemma leading (v : Val) :
    mulV (S.model T l x).1 v = strike l S.A (S.line T) x v := by
  simp only [Scene.model, strike, Fintype.sum_bool, Prod.fst_add,
    Prod.smul_fst, add_mulV, h.potential]

lemma cross (s t) :
    (S.glint T x (S.monojet l s x)).run (S.crossjet l t x) = 0 := by
  unfold Scene.glint Scene.monojet Scene.crossjet
  by_cases he : s = t
  · subst t
    exact glint_cancel h.bt _ (h.circular s) _
  have : S.A s x = 0 ∨ S.A t x = 0 := by
    cases s <;> cases t
    · contradiction
    · exact h.sep.symm
    · exact h.sep
    · contradiction
  rcases this with ha | ha
  · rw [ha, oscJet_zero, map_zero, Op.zero_run]
  · rw [ha, smul_zero, oscJet_zero, Op.run_zero]

lemma cancel (t) :
    (S.model T l x).run (S.crossjet l t x) = 0 := by
  simp only [Scene.model, Fintype.sum_bool, Op.add_run, Op.smul_run, h.cross, smul_zero, add_zero]

end Optical

lemma jet_tilt {G : Gauge} {u v : ℋ ℝ} {z : ℋ (Ten ℂ)} (hz : G.Dom z u)
    {p q : ℋ Pt} (hp : G.Dom p 1) (hq : G.Dom q 1) (hd : G.Dom (p-q) v)
    (θ : ℋ ℝ) :
    G.Dom (oscJet θ p z - oscJet θ q z) (u * v) := by
  let d : ℋ Pt := p-q
  apply reshape (y := (0, fun i => d i • osc θ (Complex.I • z),
    fun i j => (- (d i * p j + q i * d j)) • osc θ z))
  · evt []
    simp only [oscJet, d, Prod.mk_sub_mk, sub_self, Prod.mk.injEq, true_and, Pi.sub_apply]
    constructor
    · funext i; exact (sub_smul ..).symm
    funext i j
    rw [Pi.sub_apply, Pi.sub_apply, ← sub_smul]
    congr 1
    ring
  est [hz, hp, hq, show G.Dom d v from hd]
  dominance

namespace Screen

variable (P : Screen K T S r) (hx : T.Site r x)
include P hx

lemma fast : K.g.Dom (S.fast T k x) (ε * k / rho k x) := by
  have h := P.fast_signal hx (χ := fun _ => 1) (fun _ => .const .refl)
  simpa only [one_smul] using h.fast.val

variable (hb : Bright K x)
include hb

lemma tilt (s) {z : ℋ (Ten ℂ)} (hz : K.g.Dom z (rho k x)⁻¹)
    (θ : ℋ ℝ) :
    K.g.Dom (oscJet θ (ray s x) z - oscJet θ (S.q s x) z) ((rho k x)⁻¹ * ε^2) :=
  jet_tilt hz (dom_ray ..) (P.q hx hb s).val (P.slip_q hx hb s).val θ

lemma train :
    K.g.Dom (jet k (S.spark T) x - S.train k x)
      (ε * k⁻¹ / rho k x * err k x) := by
  have h : K.g.Dom (rays k S.A x - S.train k x)
      (ε * k⁻¹ / rho k x * err k x) := by
    simp only [rays, Scene.train, ← smul_sub, ← Finset.sum_sub_distrib]
    apply (Gauge.Dom.refl.smul (Gauge.Dom.sum _ (fun s _ =>
      P.tilt hx hb s (P.amp hx hb s).val _))).trans
    weigh [P.ledger x]
  simpa only [sub_add_sub_cancel] using (P.rays_approx hx hb).add h

lemma model :
    K.g.Dom (S.fast T k x - S.model T k x)
      (ε * k / rho k x * err k x) := by
  apply reshape
  · evt [show Ev (k ≠ 0) by weigh] with hk
    rw [Scene.fast, ← S.glint_train T hk, ← smul_sub]
  apply (Gauge.Dom.refl.smul (Screen.glint P hx (P.train hx hb))).trans
  weigh

lemma potential_hit (v : ℋ Val) :
    K.g.Dom (mulV (S.fast T k x).1 v - strike k S.A (S.line T) x v)
      (ε * k / rho k x * err k x * ‖v‖) := by
  apply reshape
  · evt [P.optical hx hb] with h
    rw [← h.leading, ← sub_mulV]
  exact dom_mulV (P.model hx hb).fst (by weigh)

lemma cancel_hit (s) :
    K.g.Dom ((S.fast T k x).run
      (oscJet (k * signedTime s x) (ray s x) (Complex.I • S.A s x)))
      (ε * k / rho k x ^ 2 * err k x) := by
  let j : ℋ (Jet Val) := oscJet (k * signedTime s x) (ray s x) (Complex.I • S.A s x)
  let i : ℋ (Jet Val) := S.crossjet k s x
  have ha : K.g.Dom (Complex.I • S.A s x) (rho k x)⁻¹ := by
    est [(P.amp hx hb s).val]; weigh
  have hi : K.g.Dom i (rho k x)⁻¹ := dom_oscJet ha (P.q hx hb s).val _
  have hd : K.g.Dom (j-i) ((rho k x)⁻¹ * ε^2) := P.tilt hx hb s ha _
  apply reshape (y := (S.fast T k x).run (j-i) + (S.fast T k x - S.model T k x).run i)
  · evt [P.optical hx hb] with h
    rw [Op.run_sub, Op.sub_run, show (S.model T k x).run i = 0 from h.cancel ..,
      sub_zero, sub_add_cancel]
  exact ((dom_run (P.fast hx) hd).trans (by weigh [P.ledger x])).add
    ((dom_run (P.model hx hb) hi).trans (by weigh))

end Screen

/-! ## Shuttering

Generic cutoff at a point: in case `p` we have estimates on
the uncut object; otherwise we're off the cutoff.
-/

def veil {E : Type} [SMul ℝ E] (χ : ScalF) (u : Pt → E) (x : Pt) : E := χ x • u x

variable (K) in
structure Shutter (χ : ℋ ScalF) (x : ℋ Pt) (p : Prop) : Prop where
  reg : Ev (CAt ⊤ χ x)
  sym : ordinary.Sym ⊤ χ x (con k x) 1
  off : ¬ p → Ev (χ =ᶠ[𝓝 x] fun _ => 0)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma veil_zero {χ : ScalF} {x : Pt} (h : χ =ᶠ[𝓝 x] fun _ => 0) (u : Pt → E) :
    veil χ u =ᶠ[𝓝 x] fun _ => 0 :=
  h.mono fun y hy => by rw [veil, hy, zero_smul]

lemma veil_one {χ : ScalF} {x : Pt} (h : χ =ᶠ[𝓝 x] fun _ => 1) (u : Pt → E) :
    veil χ u =ᶠ[𝓝 x] u :=
  h.mono fun y hy => by rw [veil, hy, one_smul]

namespace Shutter

variable {χ : ℋ ScalF} {p : Prop} (h : Shutter K χ x p)
include h

lemma zero (hp : ¬ p) (u : ℋ (Pt → E)) : Ev (veil χ u =ᶠ[𝓝 x] fun _ => 0) :=
  (h.off hp).mono fun ho => veil_zero ho u

lemma regular {u : ℋ (Pt → E)} (hu : p → Ev (CAt ⊤ u x)) :
    Ev (CAt ⊤ (veil χ u) x) := by
  by_cases hp : p
  · evt [h.reg, hu hp] with hr hu
    exact hr.smul hu
  exact (h.zero hp u).mono fun he => contDiffAt_const.congr_of_eventuallyEq he

lemma bound {G : Gauge} {u : ℋ (Pt → E)} {r : ℋ ℝ}
    (hu : p → G.Sym ⊤ u x (con k x) r) :
    G.Sym ⊤ (veil χ u) x (con k x) r := by
  by_cases hp : p
  · exact (h.sym.of_ordinary.smul (hu hp)).mono (by weigh)
  exact Gauge.Sym.zero.congr (h.zero hp u)

end Shutter

lemma iris_shutter {h : ℋ ℝ} (hh : Ev (k⁻¹ ≤ h ∧ h ≤ 1)) (x : ℋ Pt) :
    Shutter K (iris h) x (Ev (h ≤ rad x)) where
  reg := Ev.all (iris_smooth h x)
  sym := sym_iris hh x
  off hp := by
    evt [Ev.not_iff.mpr hp, show Ev (0 < h) by weigh [hh]] with he hp
    exact iris_shut hp (not_le.mp he)

def aperture (l : ℝ) : ScalF := iris (6 / l)

variable (K) in
lemma shutter (x : ℋ Pt) : Shutter K (aperture k) x (Bright K x) := by
  apply iris_shutter
  evt [show Ev (6 ≤ k) by weigh] with h
  rw [← one_div]
  exact ⟨div_le_div_of_nonneg_right (by norm_num) K.pos.le,
    (div_le_one K.pos).mpr h⟩

variable (K) in
/-- Clear of the core: the aperture at radius 6/k has opened fully. -/
def Clear (x : ℋ Pt) : Prop := Ev (8/k ≤ rad x)

lemma Clear.bright (h : Clear K x) : Bright K x :=
  h.mono fun h => le_trans (div_le_div_of_nonneg_right (by norm_num) K.pos.le) h

lemma Clear.on (h : Clear K x) :
    Ev (aperture k =ᶠ[𝓝 x] fun _ => 1) := by
  unfold Clear at h
  evt [h]
  apply iris_open (by have := K.pos; positivity)
  refine lt_of_lt_of_le ?_ h
  rw [← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right K.pos).mpr (by norm_num)

lemma Clear.veil (h : Clear K x) (u : ℋ (Pt → E)) :
    Ev (Radar.veil (aperture k) u =ᶠ[𝓝 x] u) :=
  h.on.mono fun he => veil_one he u

lemma hazy (h : ¬ Clear K x) : Ev (k⁻¹ ≤ rho k x ∧ rho k x ≤ 9*k⁻¹) := by
  unfold Clear at h
  evt [Ev.not_iff.mpr h] with h
  unfold rho
  price only [h, rad_nn x]

lemma clear_of_out (h : Ev (ε^3 ≤ rad x)) : Clear K x := by
  unfold Clear
  weigh [h]

end

namespace Scene

variable (S : Scene) (T : Ground)

def amplitude (l : ℝ) (s : Bool) := veil (aperture l) (S.A s)
def gain (l : ℝ) (s : Bool) := veil (aperture l) (S.line T s)

lemma amplitude_axis {l : ℝ} (hl : 0 < l) {x : Pt} (h : rad x = 0) (s) :
    S.amplitude l s =ᶠ[𝓝 x] 0 :=
  veil_zero (iris_shut (by positivity) (by rw [h]; positivity)) _

end Scene

lemma Clear.amp (h : Clear K x) (S : ℋ Scene) (s) :
    Ev (S.amplitude k s =ᶠ[𝓝 x] S.A s) := h.veil _

namespace Screen

variable (P : Screen K T S r) (hx : T.Site r x)
include P hx

lemma amplitude_reg (s) : Ev (CAt ⊤ (S.amplitude k s) x) :=
  (shutter K x).regular fun hb => (P.optical hx hb).mono fun h => h.amp s

lemma amplitude (s) :
    K.g.Sym ⊤ (S.amplitude k s) x (con k x) (rho k x)⁻¹ :=
  (shutter K x).bound fun hb => P.amp hx hb s

lemma gain_reg (s) : Ev (CAt ⊤ (S.gain T k s) x) :=
  (shutter K x).regular fun hb => (P.optical hx hb).mono fun h => h.line s

lemma gain (s) : K.g.Sym ⊤ (S.gain T k s) x (con k x) 1 :=
  (shutter K x).bound fun hb => P.line hx hb s

lemma leading (v : ℋ Val) :
    K.g.Dom
      (mulV (S.fast T k x).1 v - strike k (S.amplitude k) (S.gain T k) x v)
      (ε * k / rho k x * err k x * ‖v‖) := by
  by_cases hc : Clear K x
  · refine reshape ?_ (P.potential_hit hx hc.bright v)
    evt [hc.on] with he
    simp only [strike, Scene.amplitude, Scene.gain, veil, he.self_of_nhds, one_smul]
  unfold strike
  est [P.fast hx, fun s => (P.amplitude hx s).val, fun s => (P.gain hx s).val]
  weigh [hazy hc]

lemma cancel (s) :
    K.g.Dom ((S.fast T k x).run
      (oscJet (k * signedTime s x) (ray s x) (Complex.I • S.amplitude k s x)))
      (ε * k / rho k x ^ 2 * err k x) := by
  by_cases hc : Clear K x
  · refine reshape ?_ (P.cancel_hit hx hc.bright s)
    evt [hc.amp S s] with he
    rw [he.self_of_nhds]
  unfold oscJet
  est [P.fast hx, (P.amplitude hx s).val]
  weigh [hazy hc]

end Screen

/-! ## Projecting the principal matrix -/

/-- Divergence-form optical background plus a drift. -/
def spine (W : Twist) (c : Robust.Drift IdS) (x : Pt) : Op :=
  (0, low W.G c x, W.G x)

namespace Scene

variable (S : Scene) (T : Ground)

def raw (x : Pt) : Rot → Pt :=
  Twist.lift x ((S.M T x).2.2 - flat)

def W (l : ℝ) : Twist := veil (aperture l) (S.raw T)

def c (l : ℝ) : Robust.Drift IdS :=
  veil (iris S.α) (fun x => (S.M T x).2.1 - low (S.W T l).G 0 x)

def Q (l : ℝ) : Pt → Op := spine (S.W T l) (S.c T l)

/-- Slow mismatch. -/
def slow (l : ℝ) (x : Pt) : Op :=
  (S.M T x).tune l - (S.Q T l x).tune l

lemma first_eq (l : ℝ) (x : Pt) (h : iris S.α x = 1) :
    (S.M T x).2.1 = (S.Q T l x).2.1 := by
  funext i
  simp [Q, spine, c, veil, h, low]

lemma rest {l : ℝ} (hl : l ≠ 0) (x : Pt) :
    S.slow T l x + S.fast T l x =
    (S.actual T x).tune l - (S.Q T l x).tune l := by
  rw [fast_eq S T hl, slow]
  abel

lemma rest_symm {l : ℝ} (hl : l ≠ 0) (x : Pt) (i j) :
    (S.slow T l x + S.fast T l x).2.2 i j =
      (S.slow T l x + S.fast T l x).2.2 j i := by
  rw [S.rest T hl]
  simp only [Op.tune, actual, Q, spine, Prod.snd_sub, Pi.sub_apply, Pi.smul_apply]
  rw [mode_symm, G_symm]

end Scene

namespace Screen

variable (P : Screen K T S r) (hx : T.Site r x)
include P hx

lemma W_reg : Ev (CAt ⊤ (S.W T k) x) := by
  apply (shutter K x).regular
  intro hb
  evt [P.optical hx hb] with h
  have hp := h.pos
  unfold Scene.raw Twist.lift center
  est [h.M] <;> positivity

lemma c_reg : Ev (CAt ⊤ (S.c T k) x) := by
  evt [P.exposed hx, P.W_reg hx] with h hw
  unfold Scene.c veil low
  est [h.M, hw, iris_smooth S.α x]

lemma slow_reg : Ev (CAt ⊤ (S.slow T k) x) := by
  evt [P.exposed hx, P.W_reg hx, P.c_reg hx] with h hw hc
  unfold Scene.slow Op.tune Scene.Q spine low
  est [h.M, hw, hc]

lemma twist :
    ordinary.Sym ⊤ (S.W T k) x (con k x) ((rho k x + S.α) / rho k x) := by
  apply (shutter K x).bound
  intro hb
  have hr := P.lit hx hb
  let d : ℋ Princip := fun y => (S.M T y).2.2 - flat
  change ordinary.Sym ⊤ (fun y => Twist.lift y (d y)) x _ _
  have hd : ordinary.Sym ⊤ d x (con k x) (rho k x + S.α) := P.M_shift hx
  unfold Twist.lift
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  est [hd, sym_center (G := ordinary) hr, sym_inv_rad (G := ordinary) hr,
    sym_omega (G := ordinary) K (P.cap hx)]
  weigh [P.ledger x]

lemma Q_shift :
    ordinary.Sym ⊤ (fun y => (S.Q T k y).2.2 - flat)
      x (con k x) (rho k x + S.α) := by
  exact sym_G_dev (by weigh [P.size]) ((P.twist hx).mono (by weigh [P.ledger x]))
    (.inr (P.cap hx))

lemma dG :
    ordinary.Sym ⊤ (grad4 (S.W T k).G) x (con k x)
      ((rho k x + S.α) / rho k x) := by
  exact sym_grad_shift (P.Q_shift hx)

/-- The only discrepancy in the principal matrix from projection
is a linear combination of eikonal errors, except in the core. -/
lemma mismatch_mat :
    K.g.Sym ⊤ (fun y => (S.M T y).2.2 - (S.Q T k y).2.2) x (con k x)
      (ε^2 * k⁻¹ / rho k x) := by
  by_cases hc : Clear K x
  swap
  · have h := (P.M_shift hx).sub (P.Q_shift hx)
    simp only [sub_sub_sub_cancel_right] at h
    exact h.of_ordinary.mono (by weigh [P.ledger x, P.sharp, hazy hc])
  apply Gauge.Sym.congr (f := fun y => Twist.defect y (S.M T y).2.2)
  · unfold Twist.defect
    simp only [div_eq_mul_inv]
    est [P.miss hx hc.bright, sym_normal (G := K.g) (P.lit hx hc.bright)]
    weigh
  evt [P.optical_germ hx hc.bright, hc.veil (S.raw T)] with hh he
  filter_upwards [hh, he] with y h he
  exact Twist.projection h.pos (S.mode_symm T S.m y) (inv_mul_cancel₀ h.ne)
    (W := S.W T k) he

omit hx in
lemma alpha_ready : Ev (k⁻¹ ≤ S.α ∧ S.α ≤ 1) := by
  exact Ev.and (by weigh [P.size]) (by weigh [P.size])

/-- To arrange the drift uniformly bounded we cut it off at an
intermediate scale (`α`); the mismatch is still sufficiently small. -/
lemma drift : ordinary.Sym ⊤ (S.c T k) x (con k x) 1 := by
  apply (iris_shutter P.alpha_ready x).bound
  intro h
  exact ((P.first hx).sub (sym_low (P.dG hx) .zero)).mono
    (by weigh [P.ledger x, h, visible₂ K (P.cap hx)])

lemma Q_first :
    ordinary.Sym ⊤ (fun y => (S.Q T k y).2.1) x (con k x)
      ((rho k x + S.α) / rho k x) :=
  sym_low (P.dG hx) ((P.drift hx).mono (by weigh [P.ledger x]))

lemma mismatch_first :
    K.g.Sym ⊤ (fun y => (S.M T y).2.1 - (S.Q T k y).2.1)
      x (con k x) (ε^2 / rho k x) := by
  by_cases h : Ev (101/100 * S.α < rad x)
  · apply Gauge.Sym.zero.congr
    evt [h, show Ev (0 < S.α) by weigh [P.size]] with h hp
    exact (iris_open hp h).mono fun y hy => sub_eq_zero.mpr (S.first_eq T k y hy)
  have h' : Ev (rho k x ≤ 3 * S.α) := by
    evt [Ev.not_iff.mpr h, P.alpha_ready] with h ha
    unfold rho
    price only [h, ha, rad_nn x]
  exact ((P.first hx).sub (P.Q_first hx)).of_ordinary.mono
    (by weigh [P.ledger x, P.sharp, h'])

lemma slow_potential :
    K.g.Sym ⊤ (fun y => (S.slow T k y).1)
      x (con k x) (ε^2 * k / rho k x * err k x) := by
  simp only [Scene.slow, Op.tune, Scene.Q, spine, Prod.fst_sub, sub_zero]
  exact (P.potential hx).of_ordinary.mono (by weigh [P.ledger x, P.sharp])

lemma slow :
    K.g.Sym ⊤ (S.slow T k) x (con k x) (ε^2 * k / rho k x) := by
  have hr := P.ledger x
  apply (P.slow_potential hx).mono (by weigh [hr]) |>.prodMk
  change K.g.Sym ⊤ (fun y => (S.slow T k y).2) _ _ _
  simp only [Scene.slow, Op.tune, Prod.mk_sub_mk, ← smul_sub]
  est [P.mismatch_first hx, P.mismatch_mat hx]
  weigh [hr]

end Screen

/-! ## Approximate transport -/

lemma fringe_sub {x : Pt} {φ ψ : ScalF}
    (hf : CAt ⊤ φ x) (hg : CAt ⊤ ψ x) (u : TenF) :
    fringe (φ - ψ) u x = fringe φ u x - fringe ψ u x := by
  have he := jet_one_split hf hg
  rw [jet_one, jet_one, jet_one] at he
  have hg : grad4 (φ-ψ) x = _ := congrArg (fun j => j.2.1) he.symm
  have hh : hes4 (φ-ψ) x = _ := congrArg (fun j => j.2.2) he.symm
  unfold fringe
  rw [hg, hh]
  simp only [Prod.mk_sub_mk, sub_self, Prod.mk.injEq, true_and, Pi.sub_apply]
  constructor
  · exact funext fun i => sub_smul ..
  funext i j
  rw [mul_sub, sub_smul, sub_smul, Pi.sub_apply, Pi.sub_apply]
  abel

/-- Transport operator: use only principal and first order slots. -/
lemma fringe_bound {b : ℋ Op} {r s : ℋ ℝ} {φ : ℋ ScalF} {u : ℋ TenF}
    (hb : K.g.Dom (b.weight (rho k x)).2 r)
    (hg : K.g.Sym ⊤ (grad4 φ) x (con k x) s)
    (hu : K.g.Sym ⊤ u x (con k x) (rho k x)⁻¹) :
    K.g.Dom (b.run (fringe φ u x)) (r * s / rho k x ^ 2) := by
  have hf : K.g.Dom (rho k x • b.2.1) r := hb.fst
  have hm : K.g.Dom b.2.2 r := hb.snd
  simp only [Op.run, fringe, mulV_zero, zero_add]
  have h₁ : K.g.Dom b.2.1 (r / rho k x) := by
    have h := hf.norm
    simp only [norm_smul] at h
    weigh [h, radial K x]
  est [h₁, hm, hg.val, (hg.to_hes (con_to_inv K x)).val, hu.val, hu.con_grad.val]
  weigh

lemma weight_sub (a b : Op) (r : ℝ) :
    (a-b).weight r = a.weight r - b.weight r := by simp [Op.weight, smul_sub]

namespace Screen
variable (P : Screen K T S r) (hx : T.Site r x)
include P hx

lemma transport_error :
    K.g.Dom ((S.Q T k x - S.B T x).weight (rho k x)).2 (ε^2) := by
  simp only [weight_sub]
  have h : K.g.Dom
      ((S.M T x).weight (rho k x) - (S.Q T k x).weight (rho k x)).2 (ε^2) := by
    simp only [Op.weight, Prod.mk_sub_mk, ← smul_sub]
    est [(P.mismatch_mat hx).val, (P.mismatch_first hx).val]
    weigh [P.ledger x]
  simpa only [Prod.snd_sub, sub_sub_sub_cancel_left] using
    (((P.mode_shift hx).of_ordinary.val.trans P.sharp).snd.sub h)

/-- Transport law with the new optical background. Compare
to base transport with the old phase, using closeness of coefficients
and of phase gradients. -/
lemma transport (hb : Bright K x) (s) (θ : ℋ ℝ) :
    K.g.Dom ((S.Q T k x).run (fringe (signedTime s) (osc θ ∘ S.A s) x))
      (ε ^ 2 / rho k x ^ 2) := by
  let ψ := signedTime s
  let u : ℋ TenF := osc θ ∘ S.A s
  apply reshape (y :=
    (S.Q T k x - S.B T x).run (fringe ψ u x) +
    (S.B T x).run (fringe (ψ - S.φ s) u x))
  · evt [P.optical hx hb] with h
    unfold u ψ
    rw [fringe_sub (cAt_signed s h.pos) (h.phase s), Op.sub_run, Op.run_sub,
      h.transport, sub_zero, sub_add_cancel]
  have hu := sym_osc (P.amp hx hb s) θ
  have hr := P.lit hx hb
  have hs := P.slip hx hb s
  apply Gauge.Dom.add
  · exact (fringe_bound (P.transport_error hx) (sym_signed_grad hr s) hu).trans (by weigh)
  · exact (fringe_bound (P.base_bound hx).of_ordinary.val.snd hs.con_grad hu).trans
      (by weigh)

end Screen

/-! ## Assembling the table -/

/-- A point on the axis. -/
def vertex (t : ℝ) : Pt := X.cons t 0

def polar (S : Scene) (χ : ScalF) (s : Bool) (z : Pt) :=
  χ (vertex (z 0)) • S.F.tip s (z 0, X.tail z)

def clock (S : Scene) (lead : ℝ) (x : Pt) := S.old x 0 - lead

/-- Global plate by two nested cutoffs: the outer one `χ` inert where the
inner one `η` requests transport or leading cancellations. We choose the
cutoffs on a sufficiently small fixed screen, to have algebraic smallness
for the background geometry (`near_trim`, `patch`). -/
def plate (T : Ground) (S : Scene) (l : ℝ) (χ η : ScalF) (lead : ℝ) : Plate where
  tau := clock S lead
  W := veil χ (S.W T l)
  c := veil χ (S.c T l)
  S := veil η (S.slow T l)
  H := veil η (S.fast T l)
  A s := veil χ (S.amplitude l s)
  tip := polar S χ
  lam s := veil η (S.gain T l s)
  cut := η

def diff (T : Ground) (S : Scene) (χ : ScalF) :=
  veil χ (fun x => S.factor T x - 1)

def localChart (T : Ground) (S : Scene) (χ : ScalF) : Chart where
  go := S.D
  factor y := 1 + diff T S χ (S.D y)

variable {δ : ℝ} {χ η : ScalF}
variable (K) in
structure Patch (T : Ground) (S : ℋ Scene) (r δ : ℝ) (χ η : ScalF) (lead M : ℝ) : Prop
    extends Screen K T S r where
  radius : 0 < δ
  lt : δ < r
  outer : Taper T δ χ
  inner : Taper T (δ/4) η
  mild : Ev (∀ x, Twist.Small (veil χ (S.W T k)) x)
  late : |T.t| + 1 ≤ M
  time : Ev (ClockOK M (clock S lead))

/-! ## Choosing the patch -/

lemma norm_normal_le (x : Pt) : ‖normal x‖ ≤ 1 := by
  unfold normal Corner.dir
  rw [X.norm_cons, norm_zero]
  refine max_le zero_le_one ?_
  by_cases h : X.tail x = 0
  · simp [h, ang]
  exact (norm_le_len _).trans_eq (dir_shell (x := x) (len_pos.mpr h))

lemma small_trim {W : ℋ Twist} (h : Cv (rad x * ‖W x‖) 0) :
    Ev (Twist.Small W x) := by
  let a : ℋ ℝ := rad x * ‖W x‖
  have hb : ordinary.Dom (rad x * ‖W x‖) 1 := h.dom
  have hg : ordinary.Dom (W.G x - flat) a := by
    simp only [Twist.G, add_sub_cancel_left]
    unfold outrigger
    est; unfold a; dominance
  have ha : ordinary.Dom (W.angular x) a := by
    unfold Twist.angular Twist.v
    est; unfold a; dominance [hb]
  have speed (s : Bool) : Ev (‖W.dirV s x‖ ≤ 4) := by
    have hd : ordinary.Dom (∑ m, W.v s x m • omega m x) a := by
      unfold Twist.v
      est; unfold a; dominance
    evt [tiny_norm (hd.cv_zero h) zero_lt_one] with hd
    have h1 : ‖poleSign s • e₀‖ = 1 := by
      cases s <;> simp [e₀, poleSign, axis_pi, Pi.norm_single]
    unfold Twist.dirV
    vprice only [norm_normal_le x, h1, hd]
  evt [tiny_norm (hg.cv_zero h) (by norm_num : (0:ℝ) < 1/200),
       tiny_norm (ha.cv_zero h) (by norm_num : (0:ℝ) < 1/10000), ev_bool speed]
       with hg ha hs
  exact ⟨hg, hs, ha⟩

namespace Screen
variable (P : Screen K T S r)
include P

lemma clock_ok (lead : ℝ) :
    ∃ M : ℝ, |T.t| + 1 ≤ M ∧ Ev (ClockOK M (clock S lead)) := by
  have h (x : ℋ Pt) : ordinary.Dom (clock S lead x - x 0) 1 := by
    apply reshape (y := (S.old x - x) 0 - lead)
    · evt []
      exact sub_right_comm ..
    exact (((P.old_shift x).val.coord 0).trans (by weigh [P.ledger x])).sub (.const lead)
  obtain ⟨c, hc, hu⟩ := Gauge.Dom.uniform (x := fun x => clock S lead x - x 0)
    (a := fun _ => 1) (p := fun _ => True) (fun x _ => h x)
  obtain ⟨a, ha⟩ := hc.exists_cv
  refine ⟨max (|T.t| + 1) (a + 1), le_max_left .., ?_⟩
  evt [hu, ha.ev (gt_mem_nhds (lt_add_one a)), P.offset_old] with hu ha ho
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · refine le_trans ?_ (le_max_of_le_right ha.le)
    simpa only [Real.norm_eq_abs, abs_one, mul_one] using hu.2 x trivial
  · have h := (norm_le_pi_norm ((S.old x - x) - (S.old y - y)) 0).trans (ho.lip x y)
    unfold clock
    rw [sub_right_comm _ lead, sub_right_comm _ lead (y 0), sub_sub_sub_cancel_right]
    exact h

lemma near_trim (hx : Cv x T.origin) :
    Ev (∀ χ : ScalF, |χ x| ≤ 1 → Twist.Small (veil χ (S.W T k)) x) := by
  have hs : T.Site r x := .of_cv hx P.pos
  refine Ev.forall_iff.mpr fun χ => Ev.imp_iff.mpr fun hχ => small_trim ?_
  have hb : ordinary.Dom (rad x * ‖veil χ (S.W T k) x‖) (rho k x + S.α) := by
    unfold veil
    est [(P.twist hs).val]
    weigh [visible₂ K (P.cap hs), hχ]
  exact hb.cv_zero (by simpa using (cv_rho K hx).add P.cv_alpha)

lemma patch :
    ∃ δ χ η, 0 < δ ∧ ∀ lead, ∃ M, Patch K T S r δ χ η lead M := by
  obtain ⟨d, hd, hu⟩ := widen (p := fun x =>
    ∀ χ : ScalF, |χ x| ≤ 1 → Twist.Small (veil χ (S.W T k)) x)
    (fun _ hx => P.near_trim hx)
  let δ := min d (r/2)
  have hp : 0 < δ := lt_min hd (by price only [P.pos])
  obtain ⟨χ, hχ⟩ := taper T hp
  obtain ⟨η, hη⟩ := taper T (by positivity : 0 < δ/4)
  have mild : Ev (∀ x, Twist.Small (veil χ (S.W T k)) x) := by
    refine Ev.forall_iff.mpr fun x => ?_
    by_cases hx : Ev (dist x T.origin < d)
    · evt [hu, hx]
      exact hu x hx χ (hχ.bound x)
    apply small_trim
    apply Tendsto.congr' _ tendsto_const_nhds
    change Ev (0 = rad x * ‖veil χ (S.W T k) x‖)
    evt [Ev.not_iff.mpr hx] with hx
    rw [dist_eq_norm, not_lt] at hx
    rw [veil, hχ.zero x (le_trans (min_le_left ..) hx), zero_smul, norm_zero, mul_zero]
  refine ⟨δ, χ, η, hp, fun lead => ?_⟩
  obtain ⟨M, hl, ht⟩ := P.clock_ok lead
  have hδ : δ < r := by unfold δ; price only [P.pos]
  exact ⟨M, P, hp, hδ, hχ, hη, mild, hl, ht⟩

end Screen

/-! ## Taper facts -/

variable {lead M : ℝ}

lemma time_bound (T : Ground) (x : Pt) :
    |x 0| ≤ |T.t| + ‖x - T.origin‖ := by
  have h := norm_le_norm_add_norm_sub T.t (x 0)
  rw [norm_sub_rev, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h.trans (add_le_add le_rfl (norm_le_pi_norm (x - T.origin) 0))

lemma shadow_bound (T : Ground) (x : Pt) :
    ‖vertex (x 0) - T.origin‖ ≤ ‖x - T.origin‖ := by
  rw [← X.cons_tail (vertex (x 0) - T.origin), X.norm_cons, X.tail_sub]
  exact max_le (norm_le_pi_norm (x - T.origin) 0)
    (by simp [vertex, Ground.origin])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma step {G : Gauge} {y : ℋ Pt} {d : ℋ ℝ} {u : ℋ (Pt → E)}
    (hd : G.Dom (y - x) d)
    (h : ∀ z : ℋ Pt, Ev (z ∈ segment ℝ x y) → G.Sym ⊤ u z (fun _ => 1) 1) :
    G.Dom (u y - u x) d := by
  refine Gauge.dom_segment_coord fun z hz => ⟨(h z hz).uc.diff le_top, fun i => ?_⟩
  exact ((hd.coord i).smul ((h z hz).pd (l := ⊤) i le_top).val).trans (by weigh)

namespace Taper

variable (h : Taper T δ χ)
include h

variable (K) in
lemma shutter (hr : δ < r) (x : ℋ Pt) : Shutter K χ x (T.Site r x) where
  reg := Ev.all (h.reg x)
  sym := h.sym K x
  off hx := (out_of_site hr hx).mono fun hn => h.off hn

lemma site (hr : δ < r) (hne : Ev (χ x ≠ 0)) : T.Site r x :=
  .of_inner (hne.mono fun hne => le_of_not_ge fun h' => hne (h.zero _ h')) hr

lemma support (u : Pt → E) (x : Pt) (hx : δ ≤ ‖x - T.origin‖) : veil χ u x = 0 := by
  rw [veil, h.zero _ hx, zero_smul]

lemma radial (u : Pt → E) {d : ℝ} (hd : 2 * δ ≤ d) :
    RadSupp d (veil χ u) :=
  fun x hx => h.support u x (by price only [hd, hx, norm_from_origin T x])

variable (K)
include K

lemma smooth (hr : δ < r) {u : ℋ (Pt → E)}
    (hu : ∀ x : ℋ Pt, T.Site r x → Ev (CAt ⊤ u x)) :
    Ev (Smooth (veil χ u)) :=
  Ev.forall_iff.mpr fun x => (h.shutter K hr x).regular (hu x)

lemma compact (hr : δ < r) {u : ℋ (Pt → E)}
    (hu : ∀ x : ℋ Pt, T.Site r x → Ev (CAt ⊤ u x)) :
    Ev (Cpt (veil χ u)) := by
  evt [h.smooth K hr hu] with hs
  exact ⟨hs.contDiff, .of_support_subset_isCompact (isCompact_closedBall T.origin δ)
    (fun x hx => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact le_of_not_ge fun hn => hx (h.support u x hn))⟩

end Taper

namespace Patch
variable (P : Patch K T S r δ χ η lead M)
include P

lemma inner_lt : δ / 4 < r := by price only [P.lt, P.radius]

lemma tiny : δ < 1/100 := P.lt.trans_le P.small

lemma outer_cut (x : ℋ Pt) : Shutter K χ x (T.Site r x) :=
  P.outer.shutter K P.lt x

lemma inner_cut (x : ℋ Pt) : Shutter K η x (T.Site r x) :=
  P.inner.shutter K P.inner_lt x

lemma outer_on {x : Pt} (hx : η x ≠ 0) : χ =ᶠ[𝓝 x] fun _ => 1 :=
  P.outer.on <| (lt_of_not_ge (fun hn => hx (P.inner.zero x hn))).trans
    (by price only [P.radius])

/-! ## The polar data

Cut the tip amplitude over the axis (`polar`). We need the
amplitude multiplied by radius close to these data. Proceed in
three steps: use this property locally before cutting off;
bound the error changing where we evaluate the cutoff; slide
the time of evaluation along the axis. See `limit_tip`.
-/

lemma axis_tip {t : ℝ} (ht : ‖vertex t - T.origin‖ < 2*r) {v}
    (hv : v ∈ shell 3) : (t, v) ∈ tipSet T.U :=
  ⟨interior_subset (P.clean _ ht).mem, hv⟩

lemma beyond {x : Pt} (hx : ¬ ‖x - T.origin‖ < 2*r) : δ < ‖x - T.origin‖ := by
  price only [hx, P.lt, P.pos]

omit P in
lemma vert_smooth (z : Pt) : CAt ⊤ (fun y : Pt => vertex (y 0)) z := by
  unfold vertex
  est

omit P in
lemma polar_off {z : Pt} (S : Scene) (s)
    (h : χ =ᶠ[𝓝 (vertex (z 0))] fun _ => 0) :
    polar S χ s =ᶠ[𝓝 z] fun _ => 0 :=
  ((vert_smooth z).continuousAt.eventually h).mono fun y hy => by rw [polar, hy, zero_smul]

lemma polar_ok (s) : Ev (PlaneData (polar S χ s)) := by
  evt [P.spec.smooth] with h
  constructor
  · intro z hz
    by_cases hx : ‖vertex (z 0) - T.origin‖ < 2*r
    · unfold polar
      exact ((P.outer.reg _).comp z (vert_smooth z)).smul
        ((h.tip s _ (P.axis_tip hx hz)).comp (f := fun y : Pt => (y 0, X.tail y)) z
          (show CAt ⊤ _ _ from by est))
    exact contDiffAt_const.congr_of_eventuallyEq
      (polar_off S s (P.outer.off (P.beyond hx)))
  · refine ⟨|T.t| + δ, fun z _ hx => ?_⟩
    have hb : |z 0| ≤ |T.t| + ‖vertex (z 0) - T.origin‖ :=
      time_bound T (vertex (z 0))
    rw [polar, P.outer.zero _ (by price! only [hb, hx]), zero_smul]

lemma antipodal : Ev (∀ z, z ∈ shellT 3 →
    polar S χ false z = -polar S χ true (X.cons (z 0) (-X.tail z))) := by
  evt [P.spec.match_tip] with h
  intro z hz
  simp only [polar, X.cons_zero, X.tail_cons]
  by_cases hx : ‖vertex (z 0) - T.origin‖ < 2*r
  · rw [h _ (P.axis_tip hx hz), smul_neg]
  · rw [P.outer.zero _ (P.beyond hx).le, zero_smul, zero_smul, neg_zero]

lemma tip (s) (z : ℋ Pt) (hz : Ev (z ∈ shellT 3)) :
    K.g.Sym ⊤ (polar S χ s) z (fun _ => 1) 1 := by
  by_cases hx : T.Site r (vertex (z 0))
  swap
  · exact Gauge.Sym.zero.congr (((P.outer_cut _).off hx).mono fun h => polar_off S s h)
  let e (z : Pt) := (z 0, X.tail z)
  have he : Ev (e z ∈ tipSet T.U) := by
    evt [hx.norm, hz] with hn hz
    exact P.axis_tip (hn.trans (by price only [P.pos])) hz
  have proj (i : Fin 4) : K.g.Drift ⊤ (fun y : Pt => y i) z (fun _ => 1) 1 :=
    .coord_self _ (by weigh)
  have vd : K.g.Drift ⊤ (fun y : Pt => vertex (y 0)) z (fun _ => 1) 1 := by
    refine .pi fun i => ?_
    cases i using Fin.cases
    · exact proj 0
    · exact Gauge.Sym.zero.drift
  have ed : K.g.Drift ⊤ e z (fun _ => 1) 1 :=
    (proj 0).prodMk (.pi fun i => proj i.succ)
  have hχ := (P.outer.uniform _).comp (vd.fits fun _ => by weigh)
  have ht := (P.spec.tip s _ he).comp (ed.fits fun _ => by weigh)
  exact (hχ.smul ht).mono (by weigh)

omit P in
lemma damp {u : ℋ E} {c a b : ℋ ℝ} (hc : K.g.Dom c a)
    (hu : Ev (c ≠ 0) → K.g.Dom u b) : K.g.Dom (c • u) (a*b) := by
  by_cases he : Ev (c = 0)
  · exact reshape (he.mono fun h => by rw [h, zero_smul]) Gauge.Dom.zero
  exact hc.smul (hu (Ev.not_iff.mpr he))

section

variable (hp : Ev (0 < rad x)) (hc : Ev (rad x ≤ 2))
include hp

local notation "τ" => (S.old x 0)

lemma axis_mem (hx : T.Site r x) : Ev ((τ, dir x) ∈ tipSet T.U) := by
  evt [(P.old_site hx).norm, hp] with hd hp
  exact P.axis_tip ((shadow_bound _ _).trans_lt hd) (dir_shell hp)

lemma local_tip (hx : T.Site r x) (s) :
    K.g.Dom (rad x • S.amplitude k s x - S.F.tip s (τ, dir x))
      (rho k x + err k x) := by
  have hr := P.ledger x
  by_cases hv : Clear K x
  swap
  · est [(P.amplitude hx s).val, (P.spec.tip s _ (P.axis_mem hp hx)).val]
    weigh [hazy hv, visible₂ K (P.cap hx)]
  have hb := hv.bright
  apply reshape (y := (rad x - rad (S.old x)) • S.A s x +
    (S.F.A s (S.old x) - S.F.tip s (τ, dir (S.old x))))
  · evt [hv.amp S s, P.dir hx hb, bulk_pos (P.lit_old hx hb)] with he hd hp'
    rw [he.self_of_nhds, sub_smul, hd]
    have hi : rad (S.old x) • S.A s x = S.F.A s (S.old x) :=
      smul_inv_smul₀ hp'.ne' _
    rw [hi, sub_add_sub_cancel]
  have hd : K.g.Dom (rad x - rad (S.old x)) ((rho k x + S.α) * rho k x) := by
    weigh [(P.old_shift x).val, show Ev (|rad x - rad (S.old x)| ≤ 2 * ‖S.old x - x‖) by
      evt []
      rw [abs_sub_comm]
      exact rad_lip _ _]
  exact ((hd.smul (P.amp hx hb s).val).trans (by weigh [hr, P.sharp])).add
    ((P.spec.limit s _ (P.exterior_old hx hb)).trans (by weigh [hr, P.radial_old hx]))

include hc

lemma tip_slide (s) :
    K.g.Dom (polar S χ s (X.cons τ (dir x)) -
      polar S χ s (X.cons (signedTime s x) (dir x))) (rho k x) := by
  apply step
  · apply reshape (y := X.cons ((S.old x - x) 0 - poleSign s * rad x) 0)
    · evt []
      simp [signedTime, ← X.cons_sub, sub_add_eq_sub_sub]
    refine Gauge.Dom.cons (.sub ?_ ?_) .zero
    · exact ((P.old_shift x).of_ordinary.val.coord 0).trans (by weigh [P.ledger x])
    · weigh [visible₂ K hc]
  · intro z hz
    apply P.tip
    evt [hp, hz]
    change X.tail z ∈ shell 3
    rw [segment_tail hz (by simp), X.tail_cons]
    exact dir_shell hp

lemma taper_tip (s) :
    K.g.Dom ((χ x - χ (vertex τ)) • S.F.tip s (τ, dir x)) (rho k x) := by
  have hd : K.g.Dom (χ x - χ (vertex τ)) (rho k x) := by
    refine step ?_ fun _ _ => P.outer.uniform _
    apply reshape (y := X.cons (-((S.old x - x) 0)) (X.tail x))
    · evt []
      rw [← X.cons_tail (x - vertex τ)]
      simp [vertex]
    exact Gauge.Dom.cons
      (((P.old_shift x).of_ordinary.val.coord 0).neg.trans (by weigh [P.ledger x]))
      ((dom_tail x).trans (rad_over₂ K hc))
  refine (damp (b := 1) hd ?_).trans (by weigh)
  intro he
  refine (P.spec.tip s _ ?_).val
  by_cases hx : T.Site r x
  · exact P.axis_mem hp hx
  evt [(P.outer_cut x).off hx, he, hp] with h he hp
  refine P.axis_tip ?_ (dir_shell hp)
  by_contra hn
  exact he (by rw [h.self_of_nhds, P.outer.zero _ (P.beyond hn).le, sub_self])

lemma limit_tip (s) :
    K.g.Dom (rad x • veil χ (S.amplitude k s) x -
      polar S χ s (X.cons (signedTime s x) (dir x))) (rho k x + err k x) := by
  have hd : K.g.Dom (rho k x) (rho k x + err k x) := by weigh [radial K x]
  have h₁ := damp (P.outer.uniform (G := K.g) x).val
    (fun he => P.local_tip hp (P.outer.site P.lt he) s)
  have h₂ := (P.taper_tip hp hc s).trans hd
  have h₃ := (P.tip_slide hp hc s).trans hd
  refine reshape ?_ (((h₁.trans (by weigh)).add h₂).add h₃)
  evt []
  rw [veil, smul_comm (rad x), smul_sub, sub_smul, sub_add_sub_cancel]
  simp only [polar, X.cons_zero, X.tail_cons, sub_add_sub_cancel]

end

/-! ## Global table -/

local notation "𝔹" => (plate T S K.val χ η lead)

lemma regularity :
    Ev (Smooth (𝔹).W ∧ Smooth (𝔹).c ∧
      Smooth (𝔹).S ∧ Smooth (𝔹).H ∧
      (∀ s, Cpt ((𝔹).A s)) ∧ (∀ s, Cpt ((𝔹).lam s))) := by
  refine Ev.and (P.outer.smooth K P.lt (fun _ => P.W_reg)) ?_
  refine Ev.and (P.outer.smooth K P.lt (fun _ => P.c_reg)) ?_
  refine Ev.and (P.inner.smooth K P.inner_lt (fun _ => P.slow_reg)) ?_
  refine Ev.and (P.inner.smooth K P.inner_lt
    (fun _ hx => (P.exposed hx).mono fun h => h.fast k)) ?_
  exact Ev.and
    (ev_bool (fun s => P.outer.compact K P.lt (fun _ hx => P.amplitude_reg hx s)))
    (ev_bool (fun s => P.inner.compact K P.inner_lt (fun _ hx => P.gain_reg hx s)))

lemma ok : Ev (PlateOK M 𝔹) := by
  have ht : Ev (∀ s, PlaneData ((𝔹).tip s)) := ev_bool P.polar_ok
  evt [P.regularity, P.time, P.mild, ht, P.antipodal] with hr hc hm ht ha
  obtain ⟨hw, hd, hs, hf, hA, hl⟩ := hr
  have hδ : 2 * δ ≤ 1 := by price only [P.tiny]
  refine ⟨hc, hw, P.outer.radial _ hδ, hm, hd, P.outer.radial _ hδ, hs, hf,
    ?_, hA, fun _ => P.outer.radial _ (by price only [P.tiny]), ?_, ht, ha,
    hl, ?_, P.inner.reg, P.inner.bound⟩
  · intro x i j
    simp only [Plate.rest, plate, Pi.add_apply, veil, ← smul_add, Prod.smul_snd,
      Pi.smul_apply]
    rw [S.rest_symm T K.pos.ne']
  · intro s x hx
    change veil _ _ =ᶠ[_] _
    filter_upwards [S.amplitude_axis K.pos hx s] with y hy
    simp [veil, hy]
  · intro s x hx
    apply P.inner.support
    rcases hx with hx | hx
    · price! only [P.late, P.tiny, time_bound T x, hx]
    · price only [norm_from_origin T x, P.tiny, hx]

lemma signal (x : ℋ Pt) :
    Signal K (𝔹).H x (ε * k / rho k x) := by
  by_cases hx : T.Site r x
  · exact P.fast_signal hx (P.inner.sym K)
  have hb : ¬ T.Site r (back k x) := by
    intro hb
    apply hx
    apply Ground.Site.next (K := K) hb
    exact (next_back k x).mono fun h => h.symm
  exact (Signal.zero ..).congr
    ((P.inner_cut _).zero hx _) ((P.inner_cut _).zero hb _)

lemma leading_plate (x : ℋ Pt) (v : ℋ Val) :
    K.g.Dom (mulV ((𝔹).H x).1 v - (𝔹).leading k x v)
      (ε * k / rho k x * err k x * ‖v‖) := by
  have h := damp (P.inner.uniform (G := K.g) x).val
    (fun he => Screen.leading P.toScreen (P.inner.site P.inner_lt he) v)
  refine reshape ?_ (h.trans (by weigh))
  evt []
  simp only [Plate.leading, Plate.beam, plate, strike, veil, Prod.smul_fst,
    smul_mulV, smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_dotProduct, smul_eq_mul, mul_smul]
  by_cases he : η x = 0
  · rw [he, zero_smul, zero_smul]
  rw [(P.outer_on he).self_of_nhds, one_smul]

lemma cancel_plate (s) (x : ℋ Pt) :
    K.g.Dom (((𝔹).H x).run ((𝔹).ideal k s x))
      (ε * k / rho k x ^ 2 * err k x) := by
  have h := damp (P.inner.uniform (G := K.g) x).val
    (fun he => P.cancel (P.inner.site P.inner_lt he) s)
  refine reshape ?_ (h.trans (by weigh))
  evt []
  simp only [Plate.ideal, plate, veil, Op.smul_run]
  by_cases he : η x = 0
  · rw [he, zero_smul, zero_smul]
  rw [(P.outer_on he).self_of_nhds, one_smul]

omit P in
lemma spine_veil {x : Pt} (hx : χ =ᶠ[𝓝 x] fun _ => 1)
    (W : Twist) (c : Robust.Drift IdS) :
    spine (veil χ W) (veil χ c) x = spine W c x := by
  have hG : Twist.G (veil χ W) =ᶠ[𝓝 x] W.G := by
    filter_upwards [veil_one hx W] with y hy
    funext i j; simp only [Twist.G, hy]
  have hm : low (Twist.G (veil χ W)) (veil χ c) x = low W.G c x := by
    funext j
    simp only [low, fun i => pd_congr i hG, (veil_one hx c).self_of_nhds]
  rw [spine, spine, hG.self_of_nhds, hm]

omit P in
lemma fringe_congr {u v : TenF} {x : Pt} (h : u =ᶠ[𝓝 x] v) (φ : ScalF) :
    fringe φ u x = fringe φ v x := by
  rw [fringe, fringe, h.self_of_nhds, grad_congr h]

lemma transport_plate (s) (θ : ℋ ℝ)
    (h : Ev (η x ≠ 0 ∧ ε ^ 3 ≤ rad x)) :
    K.g.Dom (front (𝔹).W.G (low (𝔹).W.G (𝔹).c) (signedTime s)
      (osc θ ∘ (𝔹).A s) x) (ε ^ 2 / rho k x ^ 2) := by
  obtain ⟨he, hr⟩ := Ev.and_iff.mp h
  have hc := clear_of_out hr
  refine reshape ?_ (P.transport (P.inner.site P.inner_lt he) hc.bright s θ)
  evt [he, hc.amp S s] with he ha
  have hx := P.outer_on he
  have ha' : (𝔹).A s =ᶠ[𝓝 x] S.A s := (veil_one hx _).trans ha
  have hs : spine (𝔹).W (𝔹).c x = S.Q T k x := spine_veil hx _ _
  rw [← hs, ← fringe_congr (ha'.fun_comp (osc θ)), run_fringe]
  rfl

lemma table : Table K M 𝔹 where
  ok := P.ok
  twist x := (P.outer_cut x).bound fun hx =>
    (P.twist hx).mono (by weigh [P.ledger x])
  twist_sharp x := (P.outer_cut x).bound fun hx =>
    (P.twist hx).of_ordinary.mono (by weigh [P.ledger x, P.sharp])
  drift x := (P.outer_cut x).bound (fun hx => P.drift hx)
  slow x := (P.inner_cut x).bound (fun hx => P.slow hx)
  slow0 x := ((P.inner_cut x).bound (fun hx => P.slow_potential hx)).val
  fast x := (P.signal x).fast
  turn_fast m x := ((P.signal x).angular m).val
  parity x := (P.signal x).parity.mono (by weigh)
  amp s x := (P.outer_cut x).bound (fun hx => P.amplitude hx s)
  tip := P.tip
  limit_tip s x h :=
    P.limit_tip (Ev.and_iff.mp h).1 (h.mono fun h => h.2.trans (by norm_num)) s
  lam s x := (P.inner_cut x).bound (fun hx => P.gain hx s)
  leading := P.leading_plate
  cancel := P.cancel_plate
  transport s θ _ := P.transport_plate s θ

/-! ## Recovering the original equation near the center -/

lemma chart_ok : Ev (localChart T S χ).OK := by
  have hs : Ev (Smooth (diff T S χ)) :=
    P.outer.smooth K P.lt fun _ hx =>
      (P.exposed hx).mono fun h => h.factor.sub contDiffAt_const
  have hb : Ev (∀ x, |diff T S χ x| ≤ 1/2) := by
    refine Ev.forall_iff.mpr fun x => ?_
    by_cases hx : T.Site r x
    · evt [P.factor_bound hx] with hb
      rw [diff, veil, smul_eq_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (P.outer.bound x)).trans hb
    evt [(P.outer_cut x).off hx] with he
    rw [diff, veil, he.self_of_nhds, zero_smul]
    norm_num
  evt [P.chart, hs, hb] with h hs hb
  refine ⟨h, fun x => contDiffAt_const.add ((hs _).comp x (h.go x)), fun x => ?_⟩
  change |1 + diff T S χ (S.D x) - 1| ≤ 1/2
  rw [add_sub_cancel_left]
  exact hb _

lemma zone : Ev (Set.MapsTo S.D (Metric.closedBall T.origin (δ/100)) ((𝔹).zone k M)) := by
  have hp := P.radius
  evt [P.offset, show Ev (|π/k| ≤ δ/100) by weigh [hp]] with ho hb
  intro y hy
  let x := S.D y
  have hx : ‖x - T.origin‖ ≤ 2 * (δ/100) := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [← show S.D T.origin = T.origin from ho.axis _]
    exact (ho.bounds y _).1.trans (by price! only [hy])
  have ht : x 0 ≤ M := by
    price! only [time_bound T x, hx, P.late, P.tiny]
  refine ⟨ht, P.inner.one x (by price only [hx]), P.inner.one (back k x) ?_⟩
  rw [back, sub_right_comm]
  apply (norm_sub_le ..).trans
  rw [X.norm_cons, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs]
  price! only [hx, hb]

omit P in
lemma on_spine {B : Plate} (hb : PlateOK M B) {u : TenF} (hu : Smooth u) (x) :
    B.Q₀ u x = (spine B.W B.c x).run (jet 1 u x) := by
  have hz : mulV 0 (u x) = 0 := (mulVCLM.flip (u x)).map_zero
  simp only [hb.Q₀_eq hu, wave, spine, Op.run, jet_one, hz, zero_add]
  exact add_comm ..

lemma matches_chart {g : ℋ TenF} (hg : Ev (S.g = g)) :
    ChartMatch K M 𝔹
      (fun u => T.s.linF g (u ∘ T.ax.localize) ∘ T.ax.lab)
      lead (Metric.closedBall T.origin (δ/100)) (localChart T S χ) where
  ok := P.chart_ok
  near x := (P.shift x).mono (by weigh [P.ledger x])
  factor y := by
    have h : ordinary.Sym ⊤ (diff T S χ) (S.D y) (con k (S.D y)) 1 :=
      (P.outer_cut _).bound fun hx => (P.factor hx).sub (.const .refl)
    exact (Gauge.Sym.const .refl).add (h.comp (P.go_fits y))
  zone := P.zone
  time := by evt []; simp [plate, localChart, clock, Scene.old]
  eq := by
    have he : Ev (∀ x, η x ≠ 0 → Exposed T S x) :=
      Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun he =>
        P.exposed (P.inner.site P.inner_lt he)
    evt [P.ok, P.zone, he, hg] with hb hz he hg
    intro u hu y hy
    let x := S.D y
    change (𝔹).P k u x = (1 + diff T S χ x) •
      T.s.linF g (u ∘ S.radar T) (T.ax.lab y)
    have hs := smooth_of hu.smooth
    have hi : η x = 1 := (hz hy).2.1
    have hx := hi.symm ▸ one_ne_zero (α := ℝ)
    have hc := P.outer_on hx
    have hq : spine (𝔹).W (𝔹).c x = S.Q T k x := spine_veil hc _ _
    have hk := K.pos.ne'
    have hr : (𝔹).rest x = (S.actual T x).tune k - (S.Q T k x).tune k := by
      simp only [plate, Plate.rest, Pi.add_apply, veil, hi, one_smul]
      exact S.rest T hk x
    have hL : S.lab T x = T.ax.lab y := congrArg T.ax.lab (S.D.symm_apply_apply y)
    rw [Plate.P, Pi.add_apply, applyJet, on_spine hb hs, hq, hr, Op.sub_run,
      run_tune hk, run_tune hk, add_sub_cancel, (he x hx).equation (hs x),
      hL, hg, diff, veil, hc.self_of_nhds, one_smul, add_sub_cancel]

end Patch

/-- Preparation for energy estimates. Given a focus satisfying the
hypotheses, choose a fixed lens about a vertex. The linearized
equation there agrees up to a harmless factor with an equation
extended to all radar spacetime and satisfying the `Table`. -/
public theorem construct
    {K : Scale} {U : Set Pt} {ax : Axis} {base : TenF}
    {g : ℋ TenF} {F : ℋ Series} {s : Frozen} {t : ℝ}
    (hs : Spec K U ax base g F (BeamEq s base))
    (hx : X.cons t 0 ∈ interior U)
    (ha : ax.GoodAt (tensor base) t)
    (hr : ∀ᶠ p in 𝓝 (ax.pos t),
      CAt ⊤ s.a p ∧ CAt ⊤ s.lam p ∧ CAt ⊤ s.f p) :
    ∃ r : ℝ, 0 < r ∧ ∀ lead : ℝ, ∃ (M : ℝ) (B : ℋ Plate) (c : ℋ Chart),
      Table K M B ∧
      ChartMatch K M B (fun u => s.linF g (u ∘ ax.localize) ∘ ax.lab)
        lead (Metric.closedBall (X.cons t 0) r) c := by
  let T : Ground := ⟨t, U, ax, base, s⟩
  have hc := clean_near T hx ha hr
  obtain ⟨S, _, hg, p⟩ := mount (T := T) hs hc
  obtain ⟨_, h⟩ := p.screen
  obtain ⟨δ, χ, η, hp, hp'⟩ := h.patch
  refine ⟨δ / 100, by positivity, fun lead => ?_⟩
  obtain ⟨M, P⟩ := hp' lead
  exact ⟨M, _, _, P.table, P.matches_chart hg⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
