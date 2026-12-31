module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge.Calibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge.Wall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIWeigh
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.JPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Slice coercivity via quadratic compensation

Extract phase from raw, track prices, and reduce the boundary
charge estimate to a free approximation statement about the
curvature on that slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Weigh

set_option autoImplicit false

@[expose] public section
noncomputable section

open Soft.Geo.Extensions SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily VRing

open _root_.Set
open _root_.Filter hiding map₂
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open Reflection Years Ultra KV MeasureTheory
open Soft Soft.Geo Soft.Charge
set_option linter.unusedSectionVars false
open scoped Real
open scoped FastInstances.Euclidean ComplexConjugate
open ADS.Wave CEFE.Wave Wave.WStable

open Action.Adapter

def page (g : Reel) := resplit 0 g

lemma page_a (g p) : (page g p).a = conn g p := by
  change splitConn 0 _ = _
  rw [splitConn]
  have e (I) : insertJ₁ I 0 = 0 := by vring
  rw [e, sub_zero]
  rfl

variable [SplitAPI] [GeoExterior]

lemma page_F (g p) : (page g p).F = weyl g p := by
  have h (I a) : rShift I a 0 = 0 := by vring
  have k : w11 TAlg.op ESU.A₀ 0 = 0 := by vring
  change splitHigh 0 _ - highDiff 0 p = _
  have e : Ed₁ (E := LorAlg) 0 p = 0 := by
    simpa using (GeoExterior.Ed₁_add (E := LorAlg) (p := p) (f := 0) (g := 0) cmAt_const cmAt_const).symm
  rw [splitHigh, h, sub_zero, highDiff, Pi.zero_apply, k, add_zero, e, sub_zero]
  rfl

lemma page_solder (g p) : (page g p).solder = (g p).cof :=
  solder_resplitAt ..

lemma actual {a b : ℝ} {g} (h : Live a b g) : Actual (Ioo a b) (page g) := by
  have s : iSlab (Ioo a b) ⊆ iSlab (Icc a b) := fun _ z => ⟨Ioo_subset_Icc_self z.1, z.2⟩
  refine ⟨isOpen_Ioo, fun p _ => cm_resplit cm_const h.smooth p,
    fun p t z => ?_, fun p t => good_resplitAt (h.good p (s t)) _ _,
    fun _ _ => rfl, fun p t => ?_⟩
  · rw [page_a]
    exact (h.wall p (s t).1 z).vanishes
  have e : p ∈ closure (interior {x | (g x).I = ESU.I₀ x}) :=
    closure_mono (interior_mono (show iSlab (Ioo a b) ⊆ _ from
      fun x z => (h.good x (s z)).infEq))
      (SlabLaw.thick_iSlab (by rw [isOpen_Ioo.interior_eq]; exact subset_closure) t)
  change phaseError (resplit 0 g) p 0 = 0
  rw [phaseError_resplit (c := 0) cmAt_const ((h.smooth p).of_le (by decide)) e,
    Pi.zero_apply, toPhaseError_zero_potential, h.actual p (s t)]

def reads (a b : ℝ) (g : Reel) (w : Rep) :=
  ∀ y ∈ tube, y 0 ∈ Ioo a b → ReflectsAt g w y

lemma reads.inscribed {a b g w} (r : reads a b g w) (h : Live a b g) :
    Inscribed Skin.disk w (Ioo a b) (page g) := by
  refine ⟨actual h, ?_⟩
  intro y _ z t
  have k : y ∈ tube := by
    change _ ≤ (1:ℝ)
    change 0 ≤ defZ y at z
    rw [defZ, sph.factor, sub_nonneg, le_div_iff₀ (sph.one_add_dot_pos _)] at z
    linarith only [z]
  obtain ⟨c, e, d⟩ := r y k t
  exact ⟨c, by rw [visor, page_solder]; exact e,
    fun a => by rw [gain, visor, page_solder, page_F]; exact d a⟩

variable [Atlas] [TractorAPI] [EdgeAPI] [PairingAPI]

def center (w : Rep) (t) := (charges (Rep.stress w) t).1
def fee (t) := value t (compact 1 0)

lemma law {a b g w t} (h : Live a b g) (r : reads a b g w)
    (z : t ∈ Ioo a b) (d : ∀ p ∈ Charge.slice t, (page g p).solder.det ≠ 0) :
    center w t = fee t (page g) :=
  (r.inscribed h).charge_eq z d (compact 1 0)

variable {E : Type} [NormedAddCommGroup E]
lemma slice_eq {f : ESU → E} (h : Continuous f) (t) : Optimal.slice t f = northL2 t f := by
  have c : Continuous (fun q => f (t, q)) := h.comp (continuous_const.prodMk continuous_id)
  unfold Optimal.slice northL2
  rw [← ENNReal.coe_ofNat, lpNorm_nnreal_eq_integral_norm_rpow (by norm_num) c.aestronglyMeasurable]
  norm_num [Real.sqrt_eq_rpow]
  rfl

variable {a b t ε : Hy ℝ} {g : Hy Reel} {p : Hy ESU}

abbrev At (t : Hy ℝ) (p : Hy ESU) := Ev (p ∈ Charge.slice t)

lemma uniform {α : Type} [Nonempty α] (P : Hy (α → Prop)) (f : Hy (α → ℝ))
    (h : ∀ x : Hy α, Ev (P x) → f x ≲ ε) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ x, P x → |f x| ≤ C * |ε|) := by
  obtain ⟨D, l, _, z⟩ := Budget.base.uniform P f (fun _ => ε) fun x y =>
    Budget.bound_base.mpr (h x y)

  obtain ⟨C, c, e⟩ := l
  refine ⟨C, c, ?_⟩
  filter_upwards [z, e] with _ z e x y
  exact (z x y).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by simpa using e)) (abs_nonneg _))

lemma north_price {f : Hy (ESU → E)}
    (h : ∀ p : Hy ESU, At t p → ‖f p‖ ≲ ε) :
    northL2 t f ≲ ε := by
  obtain ⟨C, c, z⟩ := uniform (· ∈ Charge.slice t) (fun p => ‖f p‖) h
  have e : Ev (0 ≤ northL2 t f ∧ northL2 t f ≤
      (C * |ε|) * northL2 0 (fun _ => (1:ℝ))) := by
    filter_upwards [z] with _ z
    exact ⟨north_nonneg, north_bound (by positivity) fun p y => by simpa using z p y⟩
  price [e]

structure Small (a b t ε : Hy ℝ) (g : Hy Reel) : Prop where
  pos : Ev (0 < (ε : ℝ))
  tiny : ε ≺ 1
  live : Ev (Live a b g)
  time : Ev ((t : ℝ) ∈ Ioo a b)
  cost (w : List (Fin 4)) (l : w.length ≤ 1) (p : Hy ESU) (z : At t p) :
    ‖Ederivs w (weyl g) p‖ ≲ ε ∧ ‖Ederivs w (conn g) p‖ ≲ ε

namespace Small
variable (h : Small a b t ε g)
include h

lemma paper : Ev (Paper {t} (page g)) := by
  filter_upwards [h.time, h.live] with _ z l; exact (actual l).paper.mono (singleton_subset_iff.mpr z)

lemma raw (z : At t p) :
    ‖weyl g p‖ ≲ ε ∧ ‖conn g p‖ ≲ ε := h.cost [] (by decide) p z

lemma wings (z : At t p) :
    ‖fOf (page g) p‖ ≲ ε ∧ ‖aOf (page g) p‖ ≲ ε := by
  simpa only [fOf, aOf, page_F, page_a] using h.raw z

lemma price_page (z : At t p) : ‖page g p‖ ≲ ε := by
  obtain ⟨C, _, e⟩ := seal_bound
  have f : Ev (‖page g p‖ ≤ max (‖aOf (page g) p‖)
      (max (C * ‖fOf (page g) p‖) (max 0 ‖fOf (page g) p‖))) := by
    filter_upwards [h.paper, z] with _ d z
    change max (‖aOf (page g) p‖)
      (max (‖bOf (page g) p‖) (max ‖(0 : Frm LorAlg)‖ ‖fOf (page g) p‖)) ≤ _
    refine max_le_max le_rfl (max_le_max ?_ (max_le_max (by simp) le_rfl))
    change ‖bOf (page g) p‖ ≤ _
    rw [d.dual p z]
    exact (e ..).2
  price [h.wings z, f]

lemma slab (z : At t p) : Ev (p ∈ iSlab (Ioo a b)) := by
  filter_upwards [h.time, z] with _ d z
  exact ⟨by change p.1 ∈ Ioo a b; rwa [show p.1 = t from z.1], z.2⟩

lemma flaw_est (z : At t p) :
    ∃ C : ℝ, Ev (‖flaw (page g) p‖ ≤ C * ‖page g p‖ * ‖page g p‖) := by
    refine ⟨‖flawL‖, ?_⟩
    filter_upwards [h.live, h.slab z] with _ l y
    rw [(actual l).flaw_eq y]
    exact flawL.le_opNorm₂ ..

lemma flaws (z : At t p) :
    ‖errA (page g) p‖ ≲ ε^2 ∧ ‖errB (page g) p‖ ≲ ε^2 := by
  obtain ⟨C, e⟩ := h.flaw_est z
  change Ev (max ‖errA (page g) p‖ ‖errB (page g) p‖ ≤ C * ‖page g p‖ * ‖page g p‖) at e
  price [e, h.price_page z]

omit h in
lemma leg_map : IsLinearMap ℝ legPart := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma near (z : At t p) : Near (𝓝 1) (page g p).solder := by
  have e : Near (𝓝 0) (conn g p) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    change Ev (dist (conn g p) 0 < r)
    simp only [dist_zero_right]
    price [(h.raw z).2, h.tiny, hr]
  simp only [PairingAPI.solder_eq, page_a]
  let L := leg_map.mk'.toContinuousLinearMap
  simpa using! (Near.const 1).add (e.map_nhds L.continuous.continuousAt)

lemma det : Ev (∀ p ∈ Charge.slice t, (page g p).solder.det ≠ 0) :=
  ev_forall.mpr fun p => ev_imp.mpr fun z =>
    ((h.near z).map_nhds continuousAt_id.matrix_det).ev_ne (.const _) (by simp)

abbrev size (t) (g) := northL2 t (weyl g)

lemma size_cost : size t g ≲ ε := north_price fun _ z => (h.raw z).1

lemma f_size : northL2 t (fOf (page g)) ≲ ε := north_price fun _ z => (h.wings z).1

end Small

variable [GeoCart] [EulerLagrangeAPI]

/-- A free comparison through curvature only. -/
structure Across (t ε : Hy ℝ) (g : Hy Reel) (v : Hy Script) : Prop where
  plain : Ev (Plain {t} v)
  sign : Ev (0 ≤ fee t v)
  close : northL2 t (weyl g - fOf v) ≲ ε^2
  coercive : Small.size t g ^ 4 ≲ ε ^ 2 * (fee t v + ε^3)

namespace Across
variable {v : Hy Script} (r : Across t ε g v)
include r

lemma close' : northL2 t (fOf (page g - v)) ≲ ε^2 := by
  have e g v : fOf (page g - v) = weyl g - fOf v := by
    ext1 p
    change (page g p).F - _ = _
    rw [page_F]
    rfl
  simp only [e]; exact r.close

variable (h : Small a b t ε g)

omit r in
lemma north_trim {f g : ESU → E} {t}
    (hf : ContinuousOn f (Charge.slice t)) (hg : ContinuousOn g (Charge.slice t)) :
    northL2 t g ≤ northL2 t f + northL2 t (f-g) := by
  have n := north_add hf (hf.sub hg).neg
  rw [← sub_eq_add_neg, sub_sub_cancel] at n
  simpa only [northL2, Pi.neg_apply, norm_neg] using n

include h
lemma cost : northL2 t (fOf v) ≲ ε := by
  have e : Ev (0 ≤ northL2 t (fOf v) ∧ northL2 t (fOf v) ≤ northL2 t (fOf (page g)) +
      northL2 t (fOf (page g - v))) := by
    filter_upwards [r.plain, h.paper] with _ l k
    exact ⟨north_nonneg, north_trim (regF k.reg).cont (regF (plain_paper l).reg).cont⟩
  price [e, h.f_size, r.close', h.tiny]

lemma gain : fee t (page g) - fee t v ≲ ε^3 := by
  obtain ⟨C, _, k⟩ := beta_compare
  have A := north_price fun _ z => (h.wings z).2
  have D := north_price fun _ z => (h.flaws z).1
  have G := north_price fun _ z => (h.flaws z).2
  have e := (h.paper.and r.plain).mono fun p => k p.1 p.1 p.2 p.2 (compact 1 0)
  unfold fee value
  simp only [← mul_sub]
  price [A, D, G, e, h.f_size, r.close', r.cost h, h.tiny]

variable {w : Hy Rep} {en : Hy ℝ}

lemma deliver [StillAPI] (refl : Ev (reads a b g w))
    (energy : Ev ((en : ℝ) = |center w t|)) :
    Optimal.slice t (weyl g) ^ 4 ≲ ε^2 * (en + ε^3) ∧
    (Ev (center w t < 0) → en ≲ ε^3) := by
  have p : Ev (center w t = fee t (page g)) := by
    filter_upwards [h.live, refl, h.time, h.det] with _ l w t d; exact law l w t d
  constructor
  · have s : Ev (Optimal.slice t (weyl g) = Small.size t g) :=
      h.live.mono fun l => slice_eq (cm_weyl l.smooth).continuous t
    price [s, h.pos, p, r.sign, r.coercive, r.gain h, energy]
  · intro n
    price [r.gain h, p, energy, n, r.sign]

end Across

def Crossing : Prop :=
  ∀ {a b t ε : Hy ℝ} {g : Hy Reel}, Small a b t ε g → ∃ v : Hy Script, Across t ε g v

theorem finish [StillAPI] (c : Crossing) : WeighAPI where
  coercive := by
    intro a b t ε E g w live time r e pos tiny cost
    have h : Small a b t ε g :=
      ⟨pos, tiny, live, time, fun _ l _ z => cost _ l _ (z.mono fun y =>
        ⟨by change _ ∈ box _; rw [show _ = t from y.1]; exact ⟨le_rfl, by linarith⟩, y.2⟩)⟩
    obtain ⟨v, t⟩ := c h
    exact t.deliver h r e

/-! ## Pure curvature -/

variable [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B : Hy ℝ} {f : Hy (ESU → E)}

structure Cost (A : Hy ℝ) (f : Hy (ESU → E)) (p : Hy ESU) : Prop where
  cd : Ev (CmAt ESU 1 f p)
  val : ‖f p‖ ≲ A
  der (j) : ‖Ederiv j f p‖ ≲ A

lemma Cost.post (l : Cost A f p) (tiny : A ≺ 1)
    {s : E → F} (c : ContDiffAt ℝ 1 s 0) (e : s 0 = 0) :
    Cost A (s ∘ f) p := by
  have n : Near (𝓝 0) (f p) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    change Ev (dist (f p) 0 < r)
    simp only [dist_zero_right]
    price [tiny, hr, l.val]
  have d := n.ev (c.eventually (by decide))
  constructor
  · filter_upwards [l.cd, d] with _ x y; exact x.postcomp y
  · obtain ⟨K, t, u, r⟩ := c.exists_lipschitzOnWith
    have q : Ev (‖(s ∘ f) p‖ ≤ K * ‖f p‖) := by
      filter_upwards [n u] with _ y
      simpa [e] using r.dist_le_mul (f p) y _ (mem_of_mem_nhds u)
    price [q, l.val]

  intro j
  obtain ⟨K, _, k⟩ := (n.map_nhds (c.continuousAt_fderiv (by decide))).bounded
  have q : Ev (‖Ederiv j (s ∘ f) p‖ ≤ ‖fderiv ℝ s (f p)‖ * ‖Ederiv j f p‖) := by
    filter_upwards [l.cd, d] with _ x y
    rw [Ederiv, Function.comp_def, frD_postcomp _ x (y.differentiableAt (by decide))]
    exact ContinuousLinearMap.le_opNorm ..
  price [k, q, l.der j]

lemma Cost.apply {v : Hy (ESU → E →L[ℝ] F)}
    (l : Cost A v p) (h : Cost A f p) :
    Cost (A^2) (fun q => v q (f q)) p := by
  constructor
  · filter_upwards [l.cd, h.cd] with _ x y; exact x.clm_apply y
  · have e : Ev (‖v p (f p)‖ ≤ ‖v p‖ * ‖f p‖) := .of_forall (ContinuousLinearMap.le_opNorm ..)
    price [e, l.val, h.val]
  intro j
  have e : Ev (‖Ederiv j (fun q => v q (f q)) p‖ ≤
      ‖Ederiv j v p‖ * ‖f p‖ + ‖v p‖ * ‖Ederiv j f p‖) := by
    filter_upwards [l.cd, h.cd] with _ x y
    rw [Ederiv, frD_clm_apply _ x y]
    exact (norm_add_le ..).trans (add_le_add (ContinuousLinearMap.le_opNorm ..)
      (ContinuousLinearMap.le_opNorm ..))
  price [e, l.val, h.val, l.der j, h.der j]

def pullErr (m : Mat 4 4) : Two LorAlg →L[ℝ] Two LorAlg :=
  (Sym.pull₂_lin m).mk'.toContinuousLinearMap - .id ℝ _

def pullOp (a : Frm TAlg) := pullErr (1 + legPart a)⁻¹

lemma pullOp_zero : pullOp 0 = 0 := by
  rw [pullOp, Small.leg_map.map_zero, add_zero, inv_one, pullErr, sub_eq_zero]
  exact ContinuousLinearMap.ext (fun r => pull₂_one _)

lemma pullOp_cd : ContDiffAt ℝ 1 pullOp 0 := by
  have c : ContDiffAt ℝ ∞ (fun a : Frm TAlg => (1 + legPart a)⁻¹) 0 :=
    (contDiffAt_const.add Small.leg_map.mk'.toContinuousLinearMap.contDiff.contDiffAt).matrix_inv
      (by simp [Small.leg_map.map_zero])
  have d : ContDiff ℝ ∞ (fun x : Mat 4 4 × Two LorAlg => pull₂ x.1 x.2) := by poly_fam

  have s : ContDiff ℝ ∞ pullErr := contDiff_clm_apply_iff.mpr fun _ =>
    (d.comp (contDiff_id.prodMk contDiff_const)).sub contDiff_const
  exact (c.then_geo s.contDiffAt).of_le (by decide)

def pureR (g : Reel) (p : ESU) := prism (page g p)

lemma diff_eq (g) : pureR g - weyl g = fun p => pullOp (conn g p) (weyl g p) := by
  funext p
  rw [Pi.sub_apply, pureR, prism, page_F, PairingAPI.solder_eq, page_a]
  rfl

variable [StillAPI]

lemma Cost.restore {v : Hy (ESU → E)} (l : Cost A (v-f) p) (h : Cost B f p)
    (s : A ≲ B) : Cost B v p := by
  have c : Ev (CmAt ESU 1 v p) := by
    filter_upwards [l.cd, h.cd] with _ x y
    rw [← sub_add_cancel v f]
    exact x.add y
  refine ⟨c, ?_, ?_⟩
  · have k : Ev (‖v p‖ ≤ ‖(v-f) p‖ + ‖f p‖) :=
      .of_forall (by intro; simpa using norm_add_le ((v-f) p) (f p))
    price [k, l.val, h.val, s]
  intro j
  have k : Ev (‖Ederiv j v p‖ ≤ ‖Ederiv j (v-f) p‖ + ‖Ederiv j f p‖) := by
    filter_upwards [c, h.cd] with _ x y
    have e : Ederiv j (v-f) p = Ederiv j v p - Ederiv j f p := frD_sub _ x y j
    rw [e]; simpa using norm_add_le (Ederiv j v p - Ederiv j f p) (Ederiv j f p)
  price [k, l.der j, h.der j, s]

namespace Small
variable (h : Small a b t ε g)
include h

lemma raw_cost (z : At t p) :
    Cost ε (weyl g) p ∧ Cost ε (conn g) p :=
  ⟨⟨h.live.mono fun l => (cm_weyl l.smooth p).of_le (by decide), (h.raw z).1,
    fun j => (h.cost [j] (by simp) p z).1⟩,
    ⟨h.live.mono fun l => (cm_conn l.smooth p).of_le (by decide), (h.raw z).2,
      fun j => (h.cost [j] (by simp) p z).2⟩⟩

lemma gap (z : At t p) :
    Cost (ε^2) (pureR g - weyl g) p := by
  have s := ((h.raw_cost z).2.post h.tiny pullOp_cd pullOp_zero).apply (h.raw_cost z).1
  exact (congrArg (fun f : Hy (ESU → Two LorAlg) => Cost (ε^2) f p)
    (funext fun _ => diff_eq g)).mpr s

lemma pure_cost (z : At t p) : Cost ε (pureR g) p :=
  (h.gap z).restore (h.raw_cost z).1 (by price [h.tiny])

lemma gap_norm : northL2 t (pureR g - weyl g) ≲ ε^2 :=
  north_price fun _ z => (h.gap z).val

end Small

def traceD (f : ESU → Two LorAlg) (p : ESU) :=
  ∑ i : Fin 3, (Ederiv i.succ f p).2 i

lemma ed_trace (f : ESU → Two LorAlg) (p) : Ed₂ f p 0 = traceD f p := by
  unfold Ed₂ ED₂ d₂ traceD
  vring

def kick (a : Frm TAlg) (r : Two LorAlg) := opWedge a r 0

lemma kick_eq (r : Two LorAlg) :
    let x := hWedge flatLegs r 0
    kick ESU.A₀ r = (space x.2, space x.1) := by
  dsimp only
  unfold kick
  vring

lemma kick_zero {r} (p : Charge.Pure r) : kick ESU.A₀ r = 0 := by
  rw [kick_eq, p]; rfl

variable {x y : Hy E}

lemma fee_congr (e : Ev (x = y)) (h : ‖y‖ ≲ A) : ‖x‖ ≲ A := by
  have n : Ev (‖x‖ = ‖y‖) := e.mono (congrArg _)
  price [n, h]

lemma fee_sub (h : ‖x‖ ≲ A) (k : ‖y‖ ≲ A) : ‖x-y‖ ≲ A := by
  have e : Ev (‖x-y‖ ≤ ‖x‖ + ‖y‖) := .of_forall (norm_sub_le ..)
  price [e, h, k]

lemma fee_sum {ι : Type} (s : Finset ι) {f : Hy (ι → E)}
    (h : ∀ i : ι, ‖f i‖ ≲ A) :
    ‖∑ i ∈ s, f i‖ ≲ A := by
  classical
  induction s using Finset.induction with
  | empty => simp; price []
  | insert i s e ih =>
    have k : Ev (‖∑ j ∈ insert i s, f j‖ ≤ ‖f i‖ + ‖∑ j ∈ s, f j‖) :=
      .of_forall (by intro; rw [Finset.sum_insert e]; exact norm_add_le ..)
    price [k, ih, h i]

lemma fee_lim [FiniteDimensional ℝ E] {L : E → F} (l : IsLinearMap ℝ L)
    (h : ‖x‖ ≲ A) : ‖L x‖ ≲ A := by
  let B := l.mk'.toContinuousLinearMap
  have e : Ev (‖L x‖ ≤ ‖B‖ * ‖x‖) := .of_forall (B.le_opNorm _)
  price [e, h]

lemma fee_bil [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : E → F → G} (l : IsBilinearMap ℝ L) {y : Hy F}
    (h : ‖x‖ ≲ A) (k : ‖y‖ ≲ B) :
    ‖L x y‖ ≲ A * B := by
  have e : Ev (‖L x y‖ ≤ ‖Charge.bil l‖ * ‖x‖ * ‖y‖) := .of_forall ((Charge.bil l).le_opNorm₂ ..)
  price [e, h, k]

lemma kick_bil : IsBilinearMap ℝ kick := by unfold kick; poly_fam

lemma pay_trace {f : Hy (ESU → Two LorAlg)} (h : Cost A f p) : ‖traceD f p‖ ≲ A :=
  fee_sum _ (fun i => fee_lim (L := fun r => r.2 i) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (h.der i.succ))

lemma trace_eq {a b : ℝ} {g : Reel} (h : Live a b g) {p} (s : p ∈ iSlab (Ioo a b))
    (d : CmAt ESU 1 (pureR g) p) (j : Charge.Pure (pureR g p)) :
    traceD (pureR g) p = traceD (pureR g - weyl g) p -
      (kick (conn g p) (weyl g p) - kick ESU.A₀ ((pureR g - weyl g) p)) := by
  have e := congrFun ((actual h).bianchi s).1 0
  rw [show fOf (page g) = weyl g from funext (page_F g), Pi.add_apply, ed_trace,
    page_a, page_F] at e

  change traceD _ _ + kick _ _ = 0 at e
  rw [kick_bil.add_left, add_comm (kick ..)] at e
  have l : IsLinearMap ℝ (kick ESU.A₀) := ⟨kick_bil.add_right _, fun c x => kick_bil.smul_right ..⟩
  have c := (cm_weyl h.smooth p).of_le (show 1 ≤ (∞:ℕ∞ω) by decide)
  have k : traceD (pureR g - weyl g) p = traceD (pureR g) p - traceD (weyl g) p := by
    rw [traceD, traceD, traceD, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact congrArg (fun r : Two LorAlg => r.2 i) (frD_sub _ d c i.succ)
  rw [k, Pi.sub_apply, l.map_sub, kick_zero j, zero_sub, sub_neg_eq_add, sub_sub, e, sub_zero]

namespace Small
variable (h : Small a b t ε g)
include h

lemma pure : Ev (∀ p ∈ Charge.slice t, Charge.Pure (pureR g p)) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun z => ?_
  filter_upwards [h.live, h.slab z, h.det, z] with _ l e d z
  exact (actual l).pure e (d _ z)

lemma pay_div (z : At t p) : ‖traceD (pureR g) p‖ ≲ ε^2 := by
  have k := fee_bil kick_bil (h.raw z).2 (h.raw z).1
  have l : IsLinearMap ℝ (kick ESU.A₀) := ⟨kick_bil.add_right _, fun _ _ => kick_bil.smul_right ..⟩
  refine fee_congr ?_ (fee_sub (pay_trace (h.gap z))
    (fee_sub (k.trans (by price [])) (fee_lim l (h.gap z).val)))
  filter_upwards [h.live, h.slab z, (h.pure_cost z).cd, h.pure, z] with _ l s c j z
  exact trace_eq l s c (j _ z)

lemma pure_edge : Ev (∀ p ∈ Charge.slice t, ESU.z p = 0 → traceTwo p (pureR g p)) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun z => ?_
  filter_upwards [h.live, h.slab z, h.det, z] with _ l s d z w
  have e := (l.wall p (Ioo_subset_Icc_self s.1) w).trace
  change traceTwo p (weyl g p - 0) at e
  unfold pureR
  rwa [EdgeAPI.traceTwo_congr w ((actual l).prism_tan s w (d _ z)), page_F, ← sub_zero (weyl g p)]

end Small

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Weigh
