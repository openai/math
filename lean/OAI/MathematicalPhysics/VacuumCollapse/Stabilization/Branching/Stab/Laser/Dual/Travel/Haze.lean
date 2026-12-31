module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Travel.Cooler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.Travel.Pack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.WC
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Cooling
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Travel

open scoped Names

open_stabilization_methods

/-!
# Routes and visibility in a periodic model

The masked-return argument of Hm3.2.

Main theorem: `Model.Harbor.dark`. No price obstruction in a trapping window
on the sky in the case of cooled recurrence. This is the purely local version:
we only need price laws on a patch along one trip.

* Routes (lifts to spacetime of one null trajectory) and visibility of field
  singularities; masks respect this visibility (`Model.watches`).
* `Harbor` argument: one trip with a wave escaping a source, or carrying
  homogeneous data, produces a test on which price must be negligible.
  Substantial lemma `Dock.long`: the spatial cutoff error is invisible.
* `Mask` argument: improve that test to masked returns and combine with
  the geometric series resolver, annihilating even a single Beamlet price.

Here and throughout all visibility conflicts are about characteristic directions;
non-characteristic field singularities won't matter since they cannot cause
non-negligible costs (price ellipticity).

## A torus model at a phase-space obstruction

Adaptor for Hm3.2.

* Set up `Oasis`: a locale of convergence to smooth coefficients and
  compatibility with the thermal machinery.
* Given a seam center in the locale with a clean full trip, form a spatially
  periodic equation agreeing on the orbit's neighborhood; use the same
  smooth clipping function in both limit and approximants. Yields a `Model`.
* Apply the harbor theorem. Cooling criterion by `Gear` for singleton
  obstruction, with no need to relate potential labels from different
  representations of the dynamics. Contradicts price charges accumulating at
  such center given a windows property.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual SmoothBranching.Stab.Laser.Dual.Travel

open _root_.Set _root_.Filter Topology Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Stab.Laser.Cross SmoothBranching.Stab.Port.HJ Branching.WJ SmoothBranching.WJ
open SmoothBranching.He hiding Rate wave
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
variable {ι : Type} [Fintype ι]

namespace Model

variable (M : Model ι) {s t : ℝ} {z : Phase}

abbrev g : Met := WC.spMetric M.w₀
abbrev A : Principal := WC.spDual M.w₀

lemma metric_per : shift M.P M.g = M.g := by
  funext x
  simp [shift, g, WC.spMetric, WC.spDual, Ground.uncurry, sp_add, M.per₀ _]

lemma reg (x) : Bichar.Regular M.g x := by
  rw [← tx_sp x]
  exact (M.region₀ 2).regular le_rfl trivial _

lemma same (x) : Same M.A M.g x where
  cd := by rw [← tx_sp x]; exact (M.region₀ 2).cd_dual trivial _
  pos := .of_forall fun y => ⟨1, one_pos, by
    rw [one_smul, ← tx_sp y]
    exact (Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr ((M.region₀ 2).det_dual trivial _))).symm⟩

lemma lives (hz : z.2 ≠ 0) : Lives M.g s z t :=
  (M.region₀ 2).lives le_rfl trivial hz trivial

lemma tor_ray (hz : z.2 ≠ 0) :
    Micro.ray (He.ham M.w₀) s z t = Bichar.ray M.g s z t :=
  (M.region₀ 2).ray_bichar le_rfl trivial hz trivial

lemma tor_deck (hz : z.2 ≠ 0) (i : Λ 3) :
    pRay M.g s (deckPhase i z) t = deckPhase i (pRay M.g s z t) := by
  unfold pRay
  rw [← M.tor_ray (z := deckPhase i z) hz, M.ham₀.ray_deck trivial hz trivial,
    M.tor_ray hz]
  rfl

lemma nz (hz : rad z.2 = 1) : z.2 ≠ 0 := rad_pos_iff.mp (hz.symm ▸ one_pos)

structure Route where
  z : ℝ → Phase
  unit (s : ℝ) : rad (z s).2 = 1
  follows (s t : ℝ) : pRay M.g s (z s) t = z t

def path (s : ℝ) (z : Phase) (hz : rad z.2 = 1) : M.Route where
  z := pRay M.g s z
  unit _ := (M.lives (nz hz)).rad_pRay
  follows _ _ := (M.lives (nz hz)).p_comp (M.lives (nz hz))

lemma route_at (s) (hz : rad z.2 = 1) : ∃ r : M.Route, r.z s = z :=
  ⟨M.path s z hz, (pRay_self ..).trans (normed_eq hz)⟩

variable {M}

namespace Route

variable (r : M.Route)

lemma ne (t) : (r.z t).2 ≠ 0 := nz (r.unit t)
def pos (t) := tx t (r.z t).1

lemma site (s t) : event M.g s (r.z s) t = r.pos t := by
  unfold pos
  rw [← r.follows s t]
  rfl

lemma place (t) : Travel.place M.w₀ (r.z 0) t = (r.z t).1 := by
  unfold Travel.place
  rw [M.tor_ray (r.ne 0), ← pRay_fst, r.follows]

lemma deck {q : M.Route} (h : sky (r.z s) = sky (q.z s)) (t) :
    sky (r.z t) = sky (q.z t) := by
  obtain ⟨h, i, he⟩ := of_sky_eq h
  rw [dir_eq (r.unit s), dir_eq (q.unit s)] at h
  rw [← r.follows s t, show r.z s = deckPhase i (q.z s) from Prod.ext he h,
    M.tor_deck (q.ne s), q.follows, sky_deck]

/-- The route in the previous period's notation (phase at t=P is our phase at t=0). -/
def prior : M.Route where
  z t := r.z (t - M.P)
  unit t := r.unit _
  follows s t := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    have h := pRay_shift (-M.P) M.g s (r.z (s + -M.P)) t
    rw [metric_neg M.metric_per, r.follows] at h
    exact h

lemma prior_end : r.prior.z M.P = r.z 0 := congrArg _ (sub_self _)

end Route

variable {σ : Scale} {r : M.Route} {S : Set X} {n : ℕ} {u f : Hy (Dual.Signal ι)}

lemma Route.line [Crossing] [FlatAPI] (h : ∀ a ∈ uIcc s t, r.pos a ∈ S) :
    Line σ M.A ∅ 0 n M.e M.g S s (r.z s) t where
  through := ⟨M.lives (r.ne _), fun _ ha => by rw [← pRay_fst, r.follows]; exact h _ ha⟩
  same _ _ := M.same _
  criterion _ _ := by
    apply RegularCriterion.smooth
    refine .of_forall fun x => ⟨fun k => M.tends k x, ?_⟩
    refine (tendsto_fst.eventually (M.region 0)).mono fun z hz => ?_
    obtain ⟨_, h⟩ := hz.hyp (mem_univ (z.2 0))
    exact h.symm _
  start := notMem_empty _
  finish := notMem_empty _
  dense _ _ := subset_closure (notMem_empty _)
  transverse _ _ h := False.elim h

/-- A field front at time t along the given ray, in either overall sign. -/
def Visible (σ : Scale) (u : Hy (Dual.Signal ι)) (r : M.Route) (t : ℝ) :=
  Travel.Flag (FrontOf σ u) M.g t (r.z t)

namespace Visible

lemma congr (h : Visible σ u r s)
    (he : ∀ y : Hy X, Near (𝓝 (r.pos s)) y → Ev (u y = f y)) : Visible σ f r s :=
  h.imp fun _ hz => ⟨hz.1, hz.2.congr he⟩

lemma ev (h : Visible σ u r s) (he : Ev (u = f)) : Visible σ f r s :=
  h.congr fun _ _ => he.mono fun e => congrFun e _

lemma agree (h : Visible σ u r s) {T} (ht : T ∈ 𝓝 s)
    (he : Ev (EqOn u f (zone T))) : Visible σ f r s := by
  refine h.congr fun y hy => ?_
  have : Near (𝓝 s) (y 0) := hy.map (continuous_apply 0).continuousAt
  exact (he.and (this.ev ht)).mono fun e => e.1 e.2

lemma zero : ¬ Visible σ 0 r s := fun ⟨_, _, hf⟩ => FrontOf.no_zero hf

lemma prior (h : Visible σ (shift M.P u) r 0) : Visible σ u r.prior M.P := by
  unfold Visible
  rw [r.prior_end]
  obtain ⟨c, hc, hf⟩ := h
  refine ⟨c, hc, ?_⟩
  have h := hf.shift (-(tx M.P 0))
  have he := cov_shift M.P M.g 0 (r.z 0)
  rw [M.metric_per, zero_add] at he
  simpa [shift, sub_neg_eq_add, he, ← tx_add] using h

variable [Crossing] [FlatAPI] [AlongAPI] [FrontAPI]

lemma trace (h : Visible σ u r s) (hu : Rate σ.poly 2 u) (he : Ev (Dual.wave M.e u = f))
    (t : ℝ) : Visible σ u r t ∨ ∃ a ∈ uIcc s t, Visible σ f r a := by
  refine or_iff_not_imp_right.mpr fun hn => ?_
  unfold Visible
  rw [← r.follows s t]
  refine (Route.line (n := 0) fun _ _ => mem_univ _).field_flag
    (hu.reg _) (M.rate.reg _) h (.inr ⟨fun _ _ => notMem_empty _, fun a ha => ?_⟩)
  rw [r.follows]
  exact fun hf => hn ⟨a, ha, Visible.ev hf he⟩

lemma whole (h : Visible σ u r s) (hu : Rate σ.poly 2 u) (he : Ev (Dual.wave M.e u = 0))
    (t : ℝ) : Visible σ u r t :=
  (h.trace hu he t).resolve_right (fun ⟨_, _, hf⟩ => zero hf)

end Visible

variable (M)

/-- Directions on the sky where the free wave from these data is visible
somewhere in that direction at the seam. -/
def seen (σ : Scale) (x : Hy (Vehicle ι)) : Set Sky :=
  {z | ∃ r : M.Route, Visible σ (M.dyn x) r 0 ∧ sky (r.z 0) = z}

lemma seen_live (x : Hy (Vehicle ι)) : M.seen σ x ⊆ Live := by
  rintro _ ⟨r, _, rfl⟩
  exact live (r.ne _)

lemma see {x : Hy (Vehicle ι)} {r : M.Route} (h : Visible σ (M.dyn x) r 0) :
    sky (r.z 0) ∈ M.seen σ x := ⟨r, h, rfl⟩

variable {M} {x y : Hy (Vehicle ι)} {a : X → ℝ} {w p : X}

lemma click_reg (ha : ContDiff ℝ ∞ a) (hu : Dual.Reg σ (n+2) u S) :
    Dual.Reg σ n (click M.e a u) S := by
  have h : Dual.Slow σ a S := .of_std fun _ _ => ha.contDiffAt
  exact ((h.reg _).smul hu |>.wave (M.rate.reg _)).sub
    ((h.reg _).smul (hu.wave (M.rate.reg _)))

lemma click_front (ha : ContDiff ℝ ∞ a) (hu : Dual.Reg σ 2 u {w})
    (hf : FrontOf σ (click M.e a u) w p) : FrontOf σ u w p := by
  by_contra hn
  have h : Clear σ (0+2) u w p := ⟨hu, hn⟩
  have hs : Dual.Slow σ a {w} := .of_std fun _ _ => ha.contDiffAt
  exact (((h.smul hs).wave_slow (M.slow _ _)).sub
    ((h.wave_slow (M.slow _ _)).smul hs)).2 hf

lemma no_front (h : ∀ y : Hy X, Near (𝓝 w) y → Ev (u y = 0)) : ¬FrontOf σ u w p :=
  fun hf => FrontOf.no_zero (hf.congr h)

lemma no_click_one (h : a =ᶠ[𝓝 w] fun _ => 1) :
    ¬FrontOf σ (click M.e a u) w p :=
  no_front fun _ hy => (hy.ev (eventually_eventually_nhds.mpr h)).mono fun h =>
    click_one h _ _

lemma no_click_zero (h : a =ᶠ[𝓝 w] fun _ => 0) :
    ¬FrontOf σ (click M.e a u) w p :=
  no_front fun _ hy => (hy.ev (eventually_eventually_nhds.mpr h)).mono fun h =>
    click_zero h _ _

lemma no_shutter (h : a =ᶠ[𝓝 w] fun _ => 0) :
    ¬FrontOf σ (shutter a u) w p :=
  no_front fun _ hy => (hy.ev h).mono fun h => by simp [shutter, h]

lemma shutter_front (ha : ContDiff ℝ ∞ a)
    (hf : FrontOf σ (shutter a u) w p) : FrontOf σ u w p :=
  hf.of_smul (.of_std fun _ _ => ha.contDiffAt)

variable [TorAPI] [BasicTorAPI] [PhaseAPI]

def viewer (M : Model ι) (σ : Scale) (hn : 51000 ≤ n) : Viewer ι σ.poly n where
  seen := M.seen σ
  live _ := M.seen_live _
  zero := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨_, hf, _⟩
    exact Visible.zero (hf.ev M.dyn_zero)
  sum hx hy he := by
    rintro _ ⟨r, hf, rfl⟩
    obtain ⟨c, hc, h⟩ := (hf.ev (M.dyn_congr he)).ev (M.dyn_add hn hx hy)
    rcases h.of_add ((M.rolls hn hx).rate.lower (Nat.zero_le _) |>.reg _)
        ((M.rolls hn hy).rate.lower (Nat.zero_le _) |>.reg _) with h | h
    · exact Or.inl (M.see ⟨c, hc, h⟩)
    · exact Or.inr (M.see ⟨c, hc, h⟩)

private lemma approx {v : Hy (Dual.Signal ι)}
    (hu : Ev (Car u)) (hv : Ev (Car v)) (ht : Ev (seat u s = seat v s))
    {T} (hs : T ∈ 𝓝 s)
    (he : Ev (EqOn (Dual.wave M.e u) (Dual.wave M.e v) (zone T))) :
    ∃ W ∈ 𝓝 s, Ev (EqOn u v (zone W)) := by
  obtain ⟨_, _, h, hn, hw⟩ := exists_Icc_mem_subset_of_mem_nhds hs
  refine ⟨_, hn, ?_⟩
  filter_upwards [M.smooth, hu, hv, ht, he] with i hm hu hv ht he
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hn
  exact hm.agree hu hv (hn.1.trans hn.2) h
    (he.mono fun _ hx => hw hx) ht

variable [Crossing] [FlatAPI] [AlongAPI] [FrontAPI]

/-- For y equal to masked data, `seen y` stays on the seeset of the
input, with points where the mask cuts out removed. Key step:
the masked data are also the data of forced backward solution v.
Thus visibility must encounter a forcing singularity along the same
route during the window. -/
private lemma shadow (hn : 51000 ≤ n) (hx : Fit σ.poly n x) (hy : Fit σ.poly n y)
    {p : Pane M.P} {χ : X → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hg : Glow M p σ.poly χ (M.dyn x) y)
    {W : Set Sky} (hw : ∀ r : M.Route, sky (r.z 0) ∈ W →
      ∀ t ∈ Icc p.a p.b, χ =ᶠ[𝓝 (r.pos t)] fun _ => 0) :
    M.seen σ y ⊆ M.seen σ x \ W := by
  obtain ⟨v, hv, hv₀, hvP, he⟩ := hg
  rintro _ ⟨r, hf, rfl⟩
  have start : Visible σ v r 0 := by
    have k := M.rolls hn hy
    obtain ⟨_, ht, e⟩ := approx (M := M) k.car hv.car
      ((k.data.and hv₀).mono fun h => h.1.trans h.2.symm)
      (gt_mem_nhds p.left) (by
        filter_upwards [k.equation, he] with i h e
        rw [h, e]
        exact fun _ hz =>
          (click_one ((continuous_apply 0).continuousAt.eventually (p.beta_left hz)) _ _).symm)
    exact hf.agree ht e
  rcases start.trace hv he M.P with finish | ⟨t, _, c, hc', h⟩
  · obtain ⟨_, ht, e⟩ := approx (M := M) (v := 0) hv.car (ev_const.mpr Car.zero)
      (hvP.mono fun h => h.trans (seat_zero _).symm)
      (lt_mem_nhds p.right) (by
        filter_upwards [he] with i e
        rw [wave_zero, e]
        exact fun _ hz =>
          click_zero ((continuous_apply 0).continuousAt.eventually (p.beta_right hz)) _ _)
    exact (Visible.zero (finish.agree ht e)).elim
  have ht : t ∈ Icc p.a p.b := by
    have g : Tendsto (fun x : X => x 0) (𝓝 (r.pos t)) (𝓝 t) := (continuous_apply 0).continuousAt
    constructor
    · exact le_of_not_gt fun e => no_click_one
        (g.eventually (p.beta_left e)) h
    · exact le_of_not_gt fun e => no_click_zero
        (g.eventually (p.beta_right e)) h
  have k := M.rolls hn hx
  have hσ := k.rate.lower (show 2 ≤ n-200 by omega)
  have hs : Dual.Slow σ χ {r.pos t} := .of_std fun _ _ => hc.contDiffAt
  have hf := click_front p.dial_cd ((hs.reg _).smul (hσ.reg _)) h
  have hu : Visible σ (M.dyn x) r t := ⟨c, hc', shutter_front hc hf⟩
  exact ⟨M.see (hu.whole hσ k.equation 0), fun h => no_shutter (hw r h t ht) hf⟩

/-- Spacetime window masks respect visibility, for both the operator and
its complement, allowing us later to invoke Boolean mask constructions. -/
lemma watches [DecidableEq ι] (M : Model ι) (σ : Scale) (hn : 51500 ≤ n) :
    M.Watches (M.viewer σ (show 51000 ≤ n by omega)) := by
  intro p X' Y h U W hu hw x hx
  have g := window_glow h hn hx
  have hy : Smooth (Y 0) := fun s => h.bdY s (.of_forall ⟨le_rfl, M.pos.le⟩)
  have hn' : 51000 ≤ n := by omega
  have ha {W c} (h : p.Hit M.w₀ W c) (r : M.Route) (hz : sky (r.z 0) ∈ W)
      (t) (ht : t ∈ Icc p.a p.b) : p.iris =ᶠ[𝓝 (r.pos t)] fun _ => c := by
    refine continuous_sp.continuousAt.eventually (p := fun x => p.χ x = c) ?_
    simpa [r.place, Route.pos, EventuallyEq] using h _ (r.ne _) hz t ht
  have k := M.rolls hn' hx
  exact ⟨shadow hn' hx (hy.ap hx) p.iris_cd g (ha hw),
    shadow hn' hx ((Smooth.id.sub hy).ap hx)
      (contDiff_const.sub p.iris_cd)
      (g.complement (k.rate.lower (by omega)) k.equation k.data)
      fun r hz t ht => (ha hu r hz t ht).mono fun _ hh => sub_eq_zero.mpr hh.symm⟩

end Model

/-! ## Temporal switches -/

lemma wave_sub (e : Eqn ι) {u v : Dual.Signal ι}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    Dual.wave e (u - v) = Dual.wave e u - Dual.wave e v := by
  have h := wave_add e (hu.sub hv) hv
  change Dual.wave e (u - v + v) = _ at h
  exact eq_sub_iff_add_eq.mpr (by rw [sub_add_cancel] at h; exact h.symm)

lemma click_chain (e : Eqn ι) {c a b : X → ℝ} {u : Dual.Signal ι}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hu : ContDiff ℝ 2 u) :
    Dual.wave e (shutter c (shutter (a-b) u)) - click e c (shutter (a-b) u) =
      shutter c (shutter (a-b) (Dual.wave e u)) + shutter c (click e a u)
      - shutter c (click e b u) := by
  unfold click
  have h : shutter (a-b) u = shutter a u - shutter b u :=
    funext fun _ => sub_smul _ _ _
  rw [sub_sub_cancel, h, wave_sub e (shutter_cd ha hu) (shutter_cd hb hu)]
  funext z
  simp only [shutter, Pi.sub_apply, Pi.add_apply, sub_smul, smul_sub]
  abel

def dial (s : ℝ) (z : X) := rise (-3/4) (-1/2) (z 0 - s)
def band (s : ℝ) := Icc (s-3/4) (s-1/2)
def gate (P : ℝ) := dial 0 - dial P

lemma dial_cd (s) : ContDiff ℝ ∞ (dial s) :=
  (rise_cd ..).comp ((contDiff_apply ℝ ℝ 0).sub contDiff_const)

lemma gate_cd (P) : ContDiff ℝ ∞ (gate P) := (dial_cd _).sub (dial_cd _)

section
variable {s P : ℝ} {z : X}

private lemma time_at (s : ℝ) (z : X) : Tendsto (fun y : X => y 0 - s) (𝓝 z) (𝓝 (z 0 - s)) :=
  (continuous_apply 0).continuousAt.sub continuousAt_const

lemma dial_zero (h : z 0 < s-3/4) : dial s =ᶠ[𝓝 z] fun _ => 0 :=
  (rise_left (a := -3/4) (b := -1/2) (t := z 0 - s) (by norm_num)
    (by linarith)).comp_tendsto (time_at s z)

lemma dial_one (h : s-1/2 < z 0) : dial s =ᶠ[𝓝 z] fun _ => 1 :=
  (rise_right (a := -3/4) (b := -1/2) (t := z 0 - s) (by norm_num)
    (by linarith)).comp_tendsto (time_at s z)

lemma dial_out (h : z 0 ∉ band s) (e : Eqn ι) (u) : click e (dial s) u z = 0 := by
  rcases not_and_or.mp h with h | h
  · exact click_zero (dial_zero (not_le.mp h)) _ _
  · exact click_one (dial_one (not_le.mp h)) _ _

lemma gate_one (h : z 0 = 0) (hp : 1 ≤ P) : gate P =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [dial_one (show 0-1/2 < z 0 by linarith),
    dial_zero (show z 0 < P-3/4 by linarith)] with _ h k
  exact (congrArg₂ (· - ·) h k).trans (sub_zero _)

lemma gate_zero (hp : 1 ≤ P) (h : z 0 ∉ Icc (-1) P) :
    gate P =ᶠ[𝓝 z] fun _ => 0 := by
  suffices k : dial 0 =ᶠ[𝓝 z] dial P from k.mono fun _ hy => sub_eq_zero.mpr hy
  rcases not_and_or.mp h with h | h
  · exact (dial_zero (by linarith)).trans (dial_zero (by linarith)).symm
  · exact (dial_one (by linarith)).trans (dial_one (by linarith)).symm

lemma dial_congr {T : Set ℝ} (ht : band s ⊆ interior T) {u v : Dual.Signal ι}
    (he : EqOn u v (zone T)) (e) : click e (dial s) u = click e (dial s) v := by
  funext z
  by_cases h : z 0 ∈ band s
  · have k : u =ᶠ[𝓝 z] v :=
      ((continuous_apply 0).continuousAt.eventually
        (show ∀ᶠ t in 𝓝 (z 0), t ∈ T from mem_interior_iff_mem_nhds.mp (ht h))).mono
        fun _ hy => he hy
    have j : shutter (dial s) u =ᶠ[𝓝 z] shutter (dial s) v := .smul (EventuallyEq.refl _ (dial s)) k
    exact congrArg₂ (· - ·) (wave_germ j e)
      (congrArg (dial s z • ·) (wave_germ k e))
  rw [dial_out h, dial_out h]

end

namespace Model

variable (M : Model ι)

/-- A patch on which the price tests the periodic equation. -/
structure Harbor where
  σ : Scale
  m : ℕ
  patch : Set X
  χ : X → ℝ
  v : Hy (Price ι)
  twist : Hy ℂ
  small {x} (h : x ∈ patch) : ‖sp x‖ < 1/4
  step {x} (h : x ∈ patch) : x + tx M.P 0 ∈ patch
  cd : ContDiff ℝ ∞ χ
  per : Function.Periodic χ (tx M.P 0)
  span : tsupport χ ⊆ patch
  echo : Echo v twist (tx M.P 0)
  warm : Ev (Real.exp (-(M.P / 2)) ≤ ‖twist‖)
  sound : Sound σ v m patch
  quiet : Quiet σ v patch
  solves : Solves σ v M.e m patch

namespace Harbor

variable {M} (h : M.Harbor)

def core : Set X := interior {x | h.χ x = 1}

lemma lit {x} (hx : x ∈ h.core) : h.χ =ᶠ[𝓝 x] fun _ => 1 :=
  mem_interior_iff_mem_nhds.mp hx

lemma core_sub : h.core ⊆ h.patch :=
  fun _ hx => h.span (subset_tsupport _ ((h.lit hx).self_of_nhds.trans_ne one_ne_zero))

lemma core_shift (x : X) (hx : x + tx M.P 0 ∈ h.core) : x ∈ h.core :=
  mem_interior_iff_mem_nhds.mpr
    (((continuous_id.add continuous_const).continuousAt.eventually (h.lit hx)).mono
      fun y hy => (h.per y).symm.trans hy)

lemma χslow (S : Set X) : Dual.Slow h.σ h.χ S := .of_std fun _ _ => h.cd.contDiffAt

variable {s t : ℝ} {r : M.Route} {u f : Hy (Dual.Signal ι)} {x y : Hy (Vehicle ι)}

def tile (I : Set ℝ) := h.patch ∩ zone I

lemma fits_tile {I} (hi : IsCompact I)
    (he : Ev (∀ z, (z ∉ tsupport h.χ ∨ z 0 ∉ I) → f z = 0)) :
    Dual.Fits f (h.tile I) := by
  have hc : IsClosed (tsupport h.χ ∩ zone I) :=
    (isClosed_tsupport _).inter (hi.isClosed.preimage (continuous_apply 0))
  have hk : IsCompact (tsupport h.χ ∩ zone I) :=
    ((hi.prod (isCompact_closedBall (0 : V 3) (1/4))).image
      (continuous_fst.tx continuous_snd)).of_isClosed_subset hc fun z hz =>
      ⟨(z 0, sp z), ⟨hz.2, mem_closedBall_zero_iff.mpr (h.small (h.span hz.1)).le⟩, tx_sp z⟩
  refine (Fits.of_compact hk ?_).mono (inter_subset_inter_left _ h.span)
  filter_upwards [he] with i he
  exact closure_minimal (fun z hz =>
    ⟨by_contra fun a => hz (he z (.inl a)), by_contra fun a => hz (he z (.inr a))⟩) hc

def charge (s : ℝ) (z : Phase) := Travel.Flag (Front h.σ h.v) M.g s z

lemma detect [FrontAPI] {I} (hf : Dual.Fits f (h.tile I))
    (hr : Dual.Reg h.σ (h.m+1) f (h.tile I)) (hn : ¬ Cheap h.σ h.v f) :
    ∃ (r : M.Route), ∃ s ∈ I, r.pos s ∈ h.patch ∧ h.charge s (r.z s) ∧
      Visible h.σ f r s := by
  obtain ⟨z, hz, p, hp, hg⟩ := FrontAPI.detect
    (h.sound.mono inter_subset_left) (h.quiet.mono inter_subset_left) hf hr hn
  have hs := singleton_subset_iff.mpr hz.1
  have hnull : p ⬝ᵥ M.A z *ᵥ p = 0 := by
    refine FrontAPI.characteristic hp (h.sound.mono hs) (h.solves.mono hs)
      ((M.slow _ _).soft _) fun y hy => ?_
    exact (continuous_fst.continuousAt.tendsto.comp (M.tends 0 z).tendsto).comp (tendsto_id.prodMk hy)
  obtain ⟨e, he, hu, c, hc, rfl⟩ :=
    flag_representation (M.reg z).sliced (M.same _) hp.1 hnull
  obtain ⟨r, rfl⟩ := M.route_at (z 0) hu
  exact ⟨r, _, hz.2, he.symm ▸ hz.1, ⟨c, hc, by rw [he]; exact hp⟩,
    c, hc, by rw [he]; exact hg⟩

def a : Hy ℂ := h.twist⁻¹

lemma twist_ne : Ev (h.twist ≠ 0) :=
  h.warm.mono fun hz => norm_pos_iff.mp ((Real.exp_pos _).trans_le hz)

lemma a_bound : Ev (‖h.a‖ ≤ Real.exp (M.P / 2)) :=
  h.warm.mono fun hz => by
    rw [a, norm_inv]
    simpa only [Real.exp_neg, inv_inv] using inv_anti₀ (Real.exp_pos _) hz

lemma a_poly : ‖h.a‖ ≲[h.σ.poly] 1 :=
  (show ‖h.a‖ ≲[h.σ.poly] Real.exp (M.P / 2) from
    .of_le (.of_forall (norm_nonneg _)) h.a_bound).trans (.const _)

/-- Click with spatial cutoff. -/
def k (s : ℝ) (u : Hy (Dual.Signal ι)) : Hy (Dual.Signal ι) :=
  shutter h.χ (click M.e (dial s) u)

/-- Our surrogate for a price pairing on data. We work before applying v,
i.e. with the test itself: click on the free wave from these data. -/
def b (x : Hy (Vehicle ι)) : Hy (Dual.Signal ι) := h.k 0 (M.dyn x)

lemma k_fits : Dual.Fits (h.k s u) (h.tile (band s)) := by
  apply h.fits_tile isCompact_Icc
  refine .of_forall fun z hz => ?_
  unfold k shutter
  rcases hz with hz|hz
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  · rw [dial_out hz, smul_zero]

lemma k_congr {T : Set ℝ} (ht : band s ⊆ interior T)
    (he : Ev (EqOn u f (zone T))) : Ev (h.k s u = h.k s f) :=
  he.mono fun e => by rw [k, k, dial_congr ht e]

lemma k_shift : Ev (shift M.P (h.k M.P u) = h.k 0 (shift M.P u)) := by
  filter_upwards [M.wave_past u, M.wave_past (shutter (dial M.P) u)] with i ha hb
  have ed (x : X) : dial M.P (x + tx M.P 0) = dial 0 x := by simp [dial]
  have es : shutter (dial 0) (shift M.P u) =
      fun x => shutter (dial M.P) u (x + tx M.P 0) :=
    funext fun x => by simp only [shutter, ed]; rfl
  funext x
  unfold k click
  change Dual.wave M.e (shift M.P u) = _ at ha
  rw [es, hb]
  simp only [shift, ha, shutter, Pi.sub_apply, ed, h.per _]

lemma bill (he : Ev (h.k 0 (shift M.P u) = h.b y)) :
    Cheap h.σ h.v (h.k M.P u - h.a • h.b y) := by
  have hzero : Ev (h.v (h.k M.P u - h.a • h.b y) = 0) := by
    filter_upwards [h.k_shift (u := u), he, h.twist_ne,
      h.echo (h.k M.P u) (h.k_fits.mono (subset_univ _))]
      with i hk he hn hec
    change h.v (shift M.P (h.k M.P u)) = _ at hec
    rw [map_sub, map_smul, smul_eq_mul, ← he, ← hk, hec,
      a, inv_mul_cancel_left₀ hn, sub_self]
  unfold Cheap
  ugrow [show Ev (‖h.v (h.k M.P u - h.a • h.b y)‖ = 0) from
    hzero.mono fun e => norm_eq_zero.mpr e]

/-- Geometric input for masking: rays departing in O that meet the test patch
(on that lift), including at the entry or exit switch, lie in the core throughout
the trip. And if they end with price-visible direction they land in K. -/
def Dock (O K : Set Sky) : Prop :=
  ∀ (r : M.Route), sky (r.z 0) ∈ O →
    ∀ s ∈ Icc (-1) M.P, r.pos s ∈ h.patch →
      (∀ t ∈ Icc (-1) M.P, r.pos t ∈ h.core) ∧
      (h.charge 0 (r.z M.P) → sky (r.z M.P) ∈ K)

/-- Only visible along rays departing in O. -/
def Aimed (O : Set Sky) (u : Hy (Dual.Signal ι)) : Prop :=
  ∀ (r : M.Route) (s), Visible h.σ u r s → sky (r.z 0) ∈ O

variable {h} {O K : Set Sky}

/-- Checking the exit term, wrapped to the entry switch:
if the ray of a matched singularity has sky origin in O in the
original trip's notation, then the exit point must lie in K. -/
lemma Dock.exit [Crossing] [FlatAPI] [AlongAPI] [FrontAPI] (d : h.Dock O K)
    (ho : sky (r.prior.z 0) ∈ O)
    (hs : s ∈ band 0) (hp : r.pos s ∈ h.patch) (hc : h.charge s (r.z s)) :
    sky (r.z 0) ∈ K := by
  have es (t) : r.prior.pos (t + M.P) = r.pos t + tx M.P 0 := by
    simp [Route.pos, Route.prior, ← tx_add]
  have st : s ≤ 0 := hs.2.trans (by norm_num)
  have lo : -1 ≤ s + M.P := by linarith [hs.1, M.one]
  have k (t) (ht : t ∈ Icc s 0) : t + M.P ∈ Icc (-1) M.P :=
    ⟨lo.trans (by gcongr; exact ht.1), by linarith [ht.2]⟩
  obtain ⟨hin, hout⟩ := d r.prior ho _ (k s ⟨le_rfl,st⟩) (by rw [es]; exact h.step hp)
  rw [r.prior_end] at hout
  have l (t) (ht : t ∈ uIcc s 0) : r.pos t ∈ h.patch :=
    h.core_sub (h.core_shift _ (by
      rw [← es]; apply hin; apply k; rwa [uIcc_of_le st] at ht))
  apply hout
  unfold charge
  rw [← r.follows s 0]
  exact (Route.line l).price_flag le_rfl h.sound h.solves hc

/-- Price balance on a trip (before masking). We test with a spatial cutoff
and temporal gate; any matched cost for spatial cutoff error would force
a visible ray by detection, departing in O by Aimed, but then we're in
the core, with cutoff constant 1, impossible. -/
lemma Dock.long [FrontAPI] (d : h.Dock O K) (hu : Rate h.σ.poly (h.m+3) u)
    (ha : h.Aimed O u) :
    Cheap h.σ h.v
      (shutter h.χ (shutter (gate M.P) (Dual.wave M.e u)) + h.k 0 u - h.k M.P u) := by
  let g : Hy (Dual.Signal ι) := shutter (gate M.P) u
  have hg {S} : Dual.Reg h.σ (h.m+3) g S :=
    ((Slow.of_std fun _ _ => (gate_cd M.P).contDiffAt).reg _).smul (hu.reg _)
  let I := Icc (-1) M.P
  have hg₀ [UIdx] (z : X) (hz : z 0 ∉ I) : g =ᶠ[𝓝 z] 0 :=
    (gate_zero M.one hz).mono fun _ hy => by simp [g, shutter, hy]
  have hf : Dual.Fits (shutter h.χ g) (h.tile I) := by
    refine h.fits_tile isCompact_Icc (.of_forall fun z hz => ?_)
    rcases hz with hz|hz
    · simp [shutter, image_eq_zero_of_notMem_tsupport hz]
    · simp [shutter, (hg₀ z hz).self_of_nhds]
  have hf' : Dual.Fits (shutter h.χ (Dual.wave M.e g)) (h.tile I) := by
    refine h.fits_tile isCompact_Icc (.of_forall fun z hz => ?_)
    rcases hz with hz|hz
    · simp [shutter, image_eq_zero_of_notMem_tsupport hz]
    · simp [shutter, wave_germ (hg₀ z hz), wave_zero]
  have hf'' : Dual.Fits (click M.e h.χ g) (h.tile I) := (hf.wave M.e).sub hf'
  have he : Cheap h.σ h.v (click M.e h.χ g) := by
    by_contra hn
    obtain ⟨r, t, ht, hp, _, c, hc, hF⟩ :=
      h.detect hf'' (click_reg h.cd hg) hn
    have hu : Visible h.σ u r t :=
      ⟨c, hc, shutter_front (gate_cd _) (click_front h.cd (hg.le (by omega)) hF)⟩
    have hx := (d r (ha r t hu) t ht hp).1 t ht
    exact no_click_one (h.lit hx) hF
  have hh := h.solves _ (hf.mono inter_subset_left)
    (((h.χslow _).reg _).smul (hg.le (by omega)))
  exact (hh.sub he).congr ((hu.lower (show 2 ≤ h.m+3 by omega)).car.mono fun q =>
    click_chain _ (dial_cd _) (dial_cd _) q.cd)

variable (h)

/-- Minimum number of derivatives for the return argument (ample). -/
def ample (n : ℕ) := h.m + 60000 ≤ n

variable {n : ℕ}

lemma ample.low (hn : h.ample n) : 51000 ≤ n := by unfold ample at hn; omega

abbrev Seat (n : ℕ) := Fit (ι := ι) h.σ.poly n

structure Mask (n : ℕ) (O K : Set Sky) (C : Hy (Drive ι)) : Prop where
  high : h.ample n
  dock : h.Dock O K
  smooth : Smooth C
  centers {x : Hy (Vehicle ι)} (hx : h.Seat n x) : M.seen h.σ (C x) ⊆ O
  error {x : Hy (Vehicle ι)} (hx : h.Seat n x) :
    M.seen h.σ (x - C x) ⊆ M.seen h.σ x \ K

variable {C : Hy (Drive ι)}

lemma Mask.compFit (m : h.Mask n O K C) (hx : h.Seat n x) :
    h.Seat n (x - C x) := (Smooth.id.sub m.smooth).ap hx

variable [TorAPI] [BasicTorAPI] [PhaseAPI]

lemma dyn_rate (hn : h.ample n) (hx : h.Seat n x) :
    Rate h.σ.poly (h.m+3) (M.dyn x) :=
  (M.rolls (hn.low h) hx).rate.lower (by unfold ample at hn; omega)

omit [TorAPI] [BasicTorAPI] [PhaseAPI] in
lemma b_eq (he : Ev (x = y)) : Ev (h.b x = h.b y) :=
  (M.dyn_congr he).mono fun e => by simp [b, k, e]

lemma b_add (hn : h.ample n) (hx : h.Seat n x) (hy : h.Seat n y) :
    Ev (h.b (x+y) = h.b x + h.b y) := by
  have hl := hn.low h
  filter_upwards [M.dyn_add hl hx hy, (M.rolls hl hx).car, (M.rolls hl hy).car] with i he hu hv
  simp only [b, k]
  rw [he, click_add _ (dial_cd _) hu.cd hv.cd, shutter_add]

lemma b_smul (hn : h.ample n) (hx : h.Seat n x) {c : Hy ℂ} (hc : ‖c‖ ≲[h.σ.poly] 1) :
    Ev (h.b (c • x) = c • h.b x) :=
  (M.dyn_smul (hn.low h) hx hc).mono fun e => by
    simp only [b, k]
    rw [e, click_smul, shutter_smul]

lemma hush (hx : ∀ r, Fit .base r x) : Cheap h.σ h.v (h.b x) := by
  have hd : Dual.Slow h.σ (dial 0) h.patch := .of_std fun _ _ => (dial_cd _).contDiffAt
  have hg := M.slow_dyn hx (σ := h.σ) h.patch
  have he := M.slow h.σ h.patch
  exact h.quiet _ (h.k_fits.mono inter_subset_left) ((h.χslow _).smul
    (((hd.smul hg).wave he).sub (hd.smul (hg.wave he))))

variable [Crossing] [FlatAPI] [AlongAPI] [FrontAPI]

lemma b_detect (hn : h.ample n) (hx : h.Seat n x) (hbad : ¬Cheap h.σ h.v (h.b x)) :
    ∃ r : M.Route, sky (r.z 0) ∈ M.seen h.σ x ∧
      ∃ s ∈ band 0, r.pos s ∈ h.patch ∧ h.charge s (r.z s) := by
  have k := M.rolls (hn.low h) hx
  have hu := h.dyn_rate hn hx
  obtain ⟨r, s, hs, hp, hc, c, hc', hf⟩ := h.detect h.k_fits
    (((h.χslow _).reg _).smul (click_reg (dial_cd _) (hu.reg _))) hbad
  have hv := hu.lower (show 2 ≤ h.m+3 by omega)
  have hF : Visible h.σ (M.dyn x) r s :=
    ⟨c, hc', click_front (dial_cd _) (hv.reg _) (shutter_front h.cd hf)⟩
  exact ⟨r, M.see (hF.whole hv k.equation 0), s, hs, hp, hc⟩

def tail : Set ℝ := Icc (-7/8) 1

variable {h}

/-- If testing b on (1−C)y at return incurred a cost, we'd get
a matched ray outside K and visible for y. The latter means visibility
of the original solution in the corresponding sky direction. But then
the prior origin of our ray lies in O and we get a contradiction to
the window property. -/
lemma Mask.discount (m : h.Mask n O K C) (ha : h.Aimed O u) (hy : h.Seat n y)
    (he : Ev (EqOn (shift M.P u) (M.dyn y) (zone tail))) :
    Cheap h.σ h.v (h.b y - h.b (C y)) := by
  have hc := (m.compFit h hy)
  suffices hf : Cheap h.σ h.v (h.b (y - C y)) by
    refine hf.congr ?_
    filter_upwards [h.b_add m.high hc (m.smooth.ap hy),
      h.b_eq (x := (y-C y) + C y) (.of_forall (sub_add_cancel _ _))] with i ha hb
    exact eq_sub_iff_add_eq.mpr (ha.symm.trans hb)
  by_contra hn
  obtain ⟨r, hh, s, hs, hp, hc⟩ := h.b_detect m.high hc hn
  obtain ⟨⟨q, hq, eq⟩, hnot⟩ := m.error hy hh
  have hw := (hq.agree (show tail ∈ 𝓝 0 from Icc_mem_nhds (by norm_num) one_pos)
      (he.mono fun e => e.symm)).prior
  have ee := q.prior.deck (s := M.P) (q := r.prior)
    (by rw [q.prior_end, r.prior_end]; exact eq) 0
  exact hnot (m.dock.exit (ee ▸ ha _ _ hw) hs hp hc)

/-- Thus the masked price balance with twisted b term. -/
lemma Mask.ticket (m : h.Mask n O K C) (hu : Rate h.σ.poly (h.m+3) u)
    (ha : h.Aimed O u) (hy : h.Seat n y) (ht : Ev (seat u M.P = y))
    (he : Ev (EqOn (shift M.P (Dual.wave M.e u)) 0 (zone tail))) :
    Cheap h.σ h.v (shutter h.χ (shutter (gate M.P) (Dual.wave M.e u))
      + h.k 0 u - h.a • h.b (C y)) := by
  have hc := (hu.lower (show 2 ≤ h.m+3 by omega)).car
  have e : Ev (EqOn (shift M.P u) (M.dyn y) (zone tail)) :=
    M.agrees (m.high.low h) hy (hc.mono fun c => c.shift _)
      (ht.mono fun e => by unfold shift; rw [seat_shift, zero_add]; exact e)
      (by norm_num) ⟨by norm_num, zero_le_one⟩
      (((M.wave_past u).and he).mono fun ⟨e, f⟩ => by unfold shift; rw [e]; exact f)
  have k : band 0 ⊆ interior tail := by
    rw [tail, interior_Icc]
    exact fun _ ht => ⟨lt_of_lt_of_le (by norm_num) ht.1,
      lt_of_le_of_lt ht.2 (by norm_num)⟩
  have h₁ := m.dock.long hu ha
  have h₂ := h.bill (y := y) (h.k_congr k e)
  have h₃ := (m.discount ha hy e).smul h.a_poly
  exact ((h₁.add h₂).add h₃).congr (.of_forall (by intro; rw [smul_sub]; abel))

variable {U : Hy (Drive ι)}

lemma Mask.returns (m : h.Mask n O K C) (hu : M.Free U) (hx : h.Seat n x) :
    Cheap h.σ h.v (h.b (C x) - h.a • h.b (C (U (C x)))) := by
  have hc := m.smooth.ap hx
  have k := M.rolls (m.high.low h) hc
  have hf := h.dyn_rate m.high hc
  have ha : h.Aimed O (M.dyn (C x)) :=
    fun _ _ hv => m.centers hx (M.see
      (hv.whole (hf.lower (by omega)) k.equation 0))
  refine (m.ticket hf ha (hu.smooth.ap hc)
    (((hu.seat k.car k.equation).and k.data).mono fun ⟨e,g⟩ => by rw [← e, g])
    (k.equation.mono fun e => by rw [e]; exact fun _ _ => rfl)).congr ?_
  filter_upwards [k.equation] with i e
  rw [e, show shutter h.χ (shutter (gate M.P) (0:Dual.Signal ι)) = 0 by
        funext z; simp [shutter], zero_add]
  rfl

/-- Endpoint of the resolver argument: b on any C x is cheap.
We combine the resolver identity and returns on that very solution;
low modes are cheap by quiet. -/
lemma Mask.zero [DecidableEq ι] (m : h.Mask n O K C) (hu : M.Free U)
    {S : Set Sky} (hf : M.Frost n (n+1) S)
    (hg : MicMask .base (n+1) (M.w 0) S C)
    (hx : Fit h.σ.poly (n+1) x) : Cheap h.σ h.v (h.b (C x)) := by
  obtain ⟨y, d, D, hy, hd, hD, he⟩ := hf.solve hu m.smooth hg h.a_bound hx
  have hl := m.smooth.ap (Fit.down hx hf.1)
  have hq := m.smooth.ap hy
  have hr := m.smooth.ap (hu.smooth.ap hq)
  have hh : h.Seat n D := (hD _).mono (Budget.base_le _)
  refine ((m.returns hu hy).add ((h.hush hD).smul hd)).congr ?_
  filter_upwards [h.b_add m.high hl (Fit.smul_one hr h.a_poly),
    h.b_add m.high hq (Fit.smul_one hh hd), h.b_smul m.high hr h.a_poly,
    h.b_smul m.high hh hd, h.b_eq he] with i hl hr ha hd he
  rw [hl, ha, hr, hd] at he
  rw [← add_sub_right_comm, ← he, add_sub_cancel_right]

end Harbor

lemma wav_rigid {G : Mat 4 4} {x y : V 3} {c d : ℝ}
    (hg : Sliced G) (hx : rad x = 1) (hy : rad y = 1) (hc : c ≠ 0)
    (he : c • wav G x = d • wav G y) : x = y := by
  have ex := (wav_spec hg (rad_pos_iff.mp (hx.symm ▸ one_pos))).neg
  have ey := (wav_spec hg (rad_pos_iff.mp (hy.symm ▸ one_pos))).neg
  have e : wav G x = (c⁻¹*d) • wav G y := by
    rw [mul_smul, ← he, inv_smul_smul₀ hc]
  rw [e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at ex
  have hp := pos_of_mul_neg_left ex ey.le
  have f := congrArg sp e
  rw [sp_wav, sp_smul, sp_wav] at f
  exact (dir_eq hx).symm.trans ((congrArg dir f).trans
    ((dir_smul hp y).trans (dir_eq hy)))

lemma g_deck : Deck M.g := by
  have k := deck_uncurry (u := M.w₀) (fun _ _ => (M.region₀ 0).per trivial)
  exact fun i z => congrArg (fun a => a.1⁻¹) (k i z)

namespace Harbor

open SmoothBranching.PDE

variable {M} {h : M.Harbor} {r : M.Route} {z : Phase} {s : ℝ} {u f : Hy (Dual.Signal ι)}
  {n : ℕ} {O K S : Set Sky} {U C : Hy (Drive ι)}

structure Launch (h : M.Harbor) (z : Phase) (f : Hy (Dual.Signal ι)) : Prop where
  unit : rad z.2 = 1
  core : tx 0 z.1 ∈ h.core
  beam : ∃ c : ℝ, c ≠ 0 ∧ Beamlet h.σ (tx 0 z.1) (c • Bichar.cov M.g 0 z) f

lemma Launch.small (l : h.Launch z f) : ‖sp (tx 0 z.1)‖ < 1/4 :=
  h.small (h.core_sub l.core)

lemma Launch.aim [FrontAPI] (l : h.Launch z f) (hf : Visible h.σ (periodize4 f) r s) :
    sky (r.z 0) = sky z := by
  obtain ⟨c, hc, hb⟩ := l.beam
  obtain ⟨d, hd, hf⟩ := hf
  have hw := (wav_spec (M.reg (tx 0 z.1)).sliced (nz l.unit)).ne
  obtain ⟨⟨i, hi⟩, a, _, e⟩ := packet_front hb l.small (smul_ne_zero hc hw) hf
  rw [eq_sub_iff_add_eq, latt4, ← tx_add, add_zero] at hi
  have hs : s = 0 := congrFun hi 0
  subst s
  unfold Bichar.cov at e
  change tx 0 (_ + grid i) = _ at hi
  rw [← hi, show tx 0 ((r.z 0).1 + grid i) = tx 0 (r.z 0).1 + tx 0 (grid i)
      by rw [← tx_add, add_zero], M.g_deck i, smul_smul] at e
  have w := wav_rigid (M.reg _).sliced (r.unit _) l.unit hd e
  have eq : deckPhase i (r.z 0) = z :=
    Prod.ext (by simpa [deckPhase] using congrArg sp hi) w
  exact (sky_deck _ _).symm.trans (congrArg sky eq)

lemma Launch.cut (l : h.Launch z f) :
    Ev (shutter h.χ (shutter (gate M.P) (periodize4 f)) = f) := by
  obtain ⟨_, _, hb⟩ := l.beam
  filter_upwards [hb.fits.pt ((h.lit l.core).and (gate_one rfl M.one))]
    with i hi
  funext x
  unfold shutter
  have e (hx : f x ≠ 0) : h.χ x = 1 ∧ gate M.P x = 1 :=
    hi (subset_tsupport _ hx)
  by_cases g : h.χ x = 0
  · have : f x = 0 := by_contra fun hg => zero_ne_one (g.symm.trans (e hg).1)
    rw [g, zero_smul, this]
  rw [periodize4_eq f ((h.small (h.span (subset_tsupport _ g))).trans (by norm_num))]
  by_cases hx : f x = 0
  · rw [hx, smul_zero, smul_zero]
  · rw [(e hx).1, (e hx).2, one_smul, one_smul]

lemma Launch.off (l : h.Launch z f) :
    Ev (EqOn (shift M.P (periodize4 f)) 0 (zone tail)) := by
  obtain ⟨_, _, hb⟩ := l.beam
  have hnh : (Ici (1/8))ᶜ ∈ 𝓝 ((tx 0 z.1) 0) := by
    rw [compl_Ici]
    exact gt_mem_nhds (show 0 < (1:ℝ)/8 by norm_num)
  filter_upwards [packet_off hb hnh] with i he x hx
  exact he (show 1/8 ≤ x 0 + M.P by linarith [hx.1, M.one])

variable [DecidableEq ι] [TorAPI] [BasicTorAPI] [PhaseAPI] [Ground.RegAPI]
  [Crossing] [FlatAPI] [AlongAPI] [FrontAPI]

/-- Applying the ticket to the retarded wave, the entry term vanishes;
the remaining test of its forcing is exactly f. We know all b terms
of masked returns are cheap, so f itself must have been cheap. -/
lemma Mask.cheap (m : h.Mask n O K C) (hU : M.Free U)
    (hf : M.Frost n (n+1) S)
    (hg : MicMask .base (n+1) (M.w 0) S C)
    (l : h.Launch z f) (ho : sky z ∈ O) :
    Cheap h.σ h.v f := by
  obtain ⟨_, _, hb⟩ := l.beam
  obtain ⟨u, hu, he, early⟩ := M.retarded hb l.small
    (show (-1:ℝ) < -1/4 by norm_num)
    (show (-1:ℝ)/4 < 0 by norm_num)
  have ha : h.Aimed O u := by
    intro r s hv
    rcases hv.trace (hu 2) he (-1/2) with hv | ⟨_, _, hw⟩
    · exact (Visible.zero (hv.agree (Icc_mem_nhds (by norm_num) (by norm_num)) early)).elim
    · rwa [l.aim hw]
  have hy := (hu (n+2)).seat_fit M.P
  have ht := m.ticket (hu _) ha (Fit.down hy hf.1) (.of_forall rfl)
    ((he.and l.off).mono fun e => by rw [e.1]; exact e.2)
  refine (ht.add ((m.zero hU hf hg hy).smul h.a_poly)).congr ?_
  have k : band 0 ⊆ interior (Icc (-1) (-1/4)) := by
    rw [interior_Icc]
    exact fun _ ht => ⟨lt_of_lt_of_le (by norm_num) ht.1,
      lt_of_le_of_lt ht.2 (by norm_num)⟩
  have ek : Ev (h.k 0 u = 0) := by
    refine (h.k_congr k early).mono fun e => ?_
    have eg (a : X → ℝ) : shutter a (0:Dual.Signal ι) = 0 := funext fun _ => smul_zero _
    rw [e, Harbor.k, click, eg, wave_zero, eg, sub_self, eg]
  filter_upwards [he, ek, l.cut] with i he ek hc
  rw [sub_add_cancel, ek, add_zero, he, hc]

variable [MaskAPI] [RenewalAPI] [QuantAPI]

lemma dark_dock (hn : h.ample n) (hf : M.Frost n (n+1) S)
    (hk : IsCompact K) (hl : K ⊆ Live) (hO : IsOpen O) (hk' : K ⊆ O) (hs : O ⊆ S)
    (d : h.Dock O K) (hz : rad z.2 = 1) (hx : tx 0 z.1 ∈ h.core)
    (ho : sky z ∈ O) : ¬h.charge 0 z := by
  obtain ⟨⟨U, hu⟩, F, hF⟩ := M.exists_free_frame (n+1)
  obtain ⟨C, hc⟩ := screens
    (M.watches h.σ (show 51500 ≤ n by unfold ample at hn; omega)) hF hk hl hO hk'
  have m : h.Mask n O K C := by
    refine ⟨hn, d, hc.smooth, fun hx z hz => ?_, fun hx => hc.error hx⟩
    exact by_contra fun hnot => (hc.output hx hz).2 ⟨M.seen_live _ hz, hnot⟩
  rintro ⟨c, hc', _, f, hb, hbad⟩
  exact hbad (m.cheap hu hf (hc.mask hF (sdiff_subset_sdiff_right hs))
    ⟨hz, hx, c, hc', hb⟩ ho)

end Harbor
end Model

namespace Model.Harbor

private def shade (U : Set Phase) :=
  sky '' (U ∩ {z | rad z.2 = 1})

private lemma shade_compact {U : Set Phase} (hu : IsCompact U) : IsCompact (shade U) :=
  (hu.inter_right (isClosed_eq (continuous_rad.comp continuous_snd) continuous_const)
    ).image_of_continuousOn fun _ hz => (continuousAt_sky (nz hz.2)).continuousWithinAt

private lemma shade_nhds {U : Set Phase} (hu : IsOpen U)
    {z : Phase} (hz : rad z.2 = 1) (hm : z ∈ U) :
    sky z ∈ interior (shade U ∪ Liveᶜ) := by
  have hn := nz hz
  suffices h : shade U ∈ 𝓝[Live] (sky z) by
    rw [nhdsWithin, mem_inf_principal] at h
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset h fun _ hx => or_iff_not_imp_right.mpr
      fun h => hx (by_contra h))
  rw [← map_sky_nhds hn, mem_map]
  have hf := (cd_normed (n := 1) hn).continuousAt.eventually
    (hu.eventually_mem (show normed z ∈ U by rwa [normed_eq hz]))
  exact (hf.and (continuousAt_snd.eventually_ne hn)).mono fun y hy =>
    ⟨normed y, ⟨hy.1, rad_normed hy.2⟩, by
      obtain ⟨_, hr, he⟩ := exists_rescale y
      rw [he]; exact sky_dil y hr⟩

variable {M : Model ι} {h : M.Harbor} {U K : Set Phase}

private lemma lift_phase (r q : M.Route) (he : sky (r.z 0) = sky (q.z 0))
    {s} (hr : r.pos s ∈ h.patch) (hq : q.pos s ∈ h.patch) : r.z 0 = q.z 0 := by
  have : r.z s = q.z s := by
    refine eq_of_sky_eq (r.deck he s) ?_ ((r.unit _).trans (q.unit _).symm)
    have a := h.small hr
    have b := h.small hq
    simp [Route.pos] at a b
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_sub_le ..) (by linarith)
  rw [← r.follows s 0, ← q.follows s 0, this]

/-- Geometric input in local phase coordinates rather than sky. -/
def Window (h : M.Harbor) (U K : Set Phase) :=
  ∀ z ∈ U, rad z.2 = 1 →
    (∀ t ∈ Icc (-1) M.P, event M.g 0 z t ∈ h.core) ∧
    (h.charge 0 (pRay M.g 0 z M.P) → pRay M.g 0 z M.P ∈ K)

private lemma Window.route (w : h.Window U K) (r : M.Route) (hr : r.z 0 ∈ U) :
    (∀ t ∈ Icc (-1) M.P, r.pos t ∈ h.core) ∧
    (h.charge 0 (r.z M.P) → r.z M.P ∈ K) := by
  simpa only [r.site, r.follows] using w _ hr (r.unit _)

private lemma Window.dock (w : h.Window U K) {O} (ho : O ⊆ shade U ∪ Liveᶜ) :
    h.Dock O (shade K) := by
  intro r hr s hs hp
  have h₁ := (ho hr).resolve_right (fun n => n (live (r.ne _)))
  obtain ⟨z, ⟨hz, hu⟩, he⟩ := h₁
  obtain ⟨q, rfl⟩ := M.route_at 0 hu
  have h₂ := (w.route q hz).1 s hs
  have eq := lift_phase q r he (h.core_sub h₂) hp
  obtain ⟨a,b⟩ := w.route r (eq ▸ hz)
  exact ⟨a, fun hc => ⟨r.z M.P, ⟨b hc, r.unit _⟩, rfl⟩⟩

/-- Local masked-return theorem. Around a cooled center, any sufficiently small
window of departure phases has no visible price fronts, provided:

* these phases travel (for a return with some buffer) in the core of the patch;
* all endpoints with visible price front at the seam lie in a compact subset of
  the window, even if not assuming that the departures were visible. -/
theorem dark [DecidableEq ι] [TorAPI] [BasicTorAPI] [PhaseAPI] [Ground.RegAPI]
    [Crossing] [FlatAPI] [AlongAPI] [FrontAPI] [MaskAPI] [RenewalAPI] [QuantAPI] [ExtraAPI]
    (h : M.Harbor) {n : ℕ} (hn : h.ample n) {c : Phase} (hc : rad c.2 = 1)
    (cool : M.Cool (n+1) (sky c)) :
    ∃ V ∈ 𝓝 c, ∀ U K, IsOpen U → U ⊆ V → IsCompact K → K ⊆ U →
      h.Window U K → ∀ z ∈ U, rad z.2 = 1 → ¬h.charge 0 z := by
  obtain ⟨S, hs, hS, hf⟩ := M.frost cool
  refine ⟨sky ⁻¹' S, (continuousAt_sky (nz hc)) (hs.mem_nhds hS),
    fun U K hu huv hk hku w z hz ht => ?_⟩
  let O := S ∩ interior (shade U ∪ Liveᶜ)
  have ho {y : Phase} (hy : y ∈ U) (ht : rad y.2 = 1) : sky y ∈ O :=
    ⟨huv hy, shade_nhds hu ht hy⟩
  refine dark_dock hn hf (shade_compact hk) ?_ (hs.inter isOpen_interior)
    ?_ inter_subset_left (w.dock (inter_subset_right.trans interior_subset))
    ht ?_ (ho hz ht)
  · rintro _ ⟨_,h,rfl⟩; exact live (nz h.2)
  · rintro _ ⟨_,h,rfl⟩; exact ho (hku h.1) h.2
  · simpa [event] using (w _ hz ht).1 0 ⟨by norm_num, M.pos.le⟩

end Model.Harbor

end

/-! ## A torus model at a phase-space obstruction -/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual SmoothBranching.Stab.Laser.Dual.Travel

open _root_.Set _root_.Filter Topology Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Stab.Laser.Cross SmoothBranching.Stab.Port.HJ SmoothBranching.Gear Branching.WJ SmoothBranching.WJ
open SmoothBranching.He hiding Rate wave
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4

/-- Mapping into a given locale, fixing an open tube about the center path. -/
structure Reef (P : ℝ) (S : Set X) (c : ℝ → X) where
  r : X → X
  patch : Set X
  χ : X → ℝ
  cd : ContDiff ℝ ∞ r
  shift (x : X) : r (x + tx P 0) = r x + tx P 0
  deck : Deck r
  maps (x : X) : r x ∈ S
  fixes : EqOn r id patch
  isOpen : IsOpen patch
  repeat_patch (x : X) : x + tx P 0 ∈ patch ↔ x ∈ patch
  cdχ : ContDiff ℝ ∞ χ
  per : Function.Periodic χ (tx P 0)
  span : tsupport χ ⊆ patch
  lit (t) : c t ∈ interior {x | χ x = 1}

lemma reef {P : ℝ} (hp : 0 < P)
    {S : Set X} (ho : IsOpen S) (he : ∀ x, x + tx P 0 ∈ S ↔ x ∈ S)
    {c : ℝ → X} (hc : ContDiff ℝ ∞ c) (ht : ∀ t, c t 0 = t)
    (hp' : ∀ t, c (t + P) = c t + tx P 0)
    (hs : ∀ t, c t ∈ S) :
    Nonempty (Reef P S c) := by
  have hen : {x | ∀ t, c t + x ∈ S} ∈ 𝓝 0 := by
    have hm := ho.preimage ((hc.continuous.comp continuous_fst).add
      (continuous_snd (Y := X)))
    obtain ⟨u, v, _, hv, hu, h0, h⟩ := generalized_tube_lemma
      (isCompact_Icc (a := 0) (b := 0+P)) (isCompact_singleton (x := 0)) hm
      (by rintro ⟨t, x⟩ ⟨_, rfl : x = 0⟩; simpa using hs t)
    filter_upwards [hv.mem_nhds (h0 rfl)] with x hx t
    have p : Function.Periodic (fun t => c t + x ∈ S) P :=
      fun t => by beta_reduce; rw [hp', add_right_comm, he]
    obtain ⟨s, hs', eq⟩ := (p.image_Icc hp 0).symm.subset (mem_range_self t)
    exact eq ▸ h (mk_mem_prod (hu hs') hx)
  obtain ⟨f, fp, fc, maps, eq⟩ := PDE.exists_contDiff_periodic_local_id4 hen
  obtain ⟨U, hfix, hopen, h0⟩ := mem_nhds_iff.mp eq
  obtain ⟨χ, cd, _, span, lit⟩ := cutoff isCompact_singleton hopen (singleton_subset_iff.mpr h0)
  let d (x : X) := c (x 0)
  let q (x : X) := x - d x
  have hd : ContDiff ℝ ∞ d := hc.comp (by fun_prop)
  have hq : ContDiff ℝ ∞ q := contDiff_id.sub hd
  have qp : Function.Periodic q (tx P 0) := fun x => by
    simp only [q, d, Pi.add_apply, tx_zero, hp', add_sub_add_right_eq_sub]
  refine ⟨⟨fun x => d x + f (q x), q ⁻¹' U, χ ∘ q,
    hd.add (fc.comp hq), ?_, ?_, fun x => maps (q x) _, ?_,
    hopen.preimage hq.continuous, ?_, cd.comp hq, qp.comp _,
    (tsupport_comp_subset_preimage χ hq.continuous).trans (preimage_mono span), ?_⟩⟩
  · intro x
    rw [qp]
    simp only [d, Pi.add_apply, tx_zero, hp']
    exact add_right_comm ..
  · intro i x
    have hx : d (x + tx 0 (grid i)) = d x := by simp [d]
    dsimp only [q]
    rw [hx, add_sub_right_comm]
    exact congrArg _ (fp.add_latt4 (mem_univ ((x - d x) 0)) i)
  · intro x hx
    dsimp only
    rw [show f (q x) = q x from hfix hx]
    exact add_sub_cancel _ _
  · intro x
    simp only [mem_preimage, qp x]
  · intro t
    rw [mem_interior_iff_mem_nhds]
    have he' : q (c t) = 0 := by simp only [q, d, ht, sub_self]
    exact hq.continuous.continuousAt.eventually (he'.symm ▸ lit _ rfl)

lemma Reef.sub {P S c} (r : Reef P S c) : r.patch ⊆ S :=
  fun x hx => (show r.r x = x from r.fixes hx) ▸ r.maps x

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Climate]

def dye (l : Ground (LC ι ℝ)) : Eqn ι :=
  fun x => (l.uncurry x).toComplex

/-- Data for a model along seam-centers with orbits in S. -/
structure Oasis (a : Pitch ι) (g : Met) (S : Set X) where
  θ : Turf
  κ : ℝ
  src : Phase
  rack : Rack
  warm : Warm θ a.T κ src g rack
  l : Ground (LC ι ℝ)
  rated : Rated a.T disk g l 1
  one : 1 ≤ a.T
  disk : S ⊆ sp ⁻¹' Gear.disk
  sub : S ⊆ a.region
  clear : S ⊆ a.clear
  isOpen : IsOpen S
  per (x : X) : x + tx a.T 0 ∈ S ↔ x ∈ S
  twist : Ev (Real.exp (-(a.T / 2)) ≤ ‖a.z‖)
  good : Ev (∀ x ∈ S, (a.e x).good)
  echo : Ev (Function.Periodic a.e (tx a.T 0))
  tends (x) : x ∈ S → TendsCAt ∞ uf (@a.e) (dye l) x

namespace Oasis

variable {a : Pitch ι} {g : Met} {S : Set X} (o : Oasis a g S)
include o

lemma pos : 0 < a.T := lt_of_lt_of_le one_pos o.one

lemma small {x} (hx : x ∈ S) : ‖sp x‖ < 1 / 4 :=
  ((norm_le_rad _).trans (show rad (sp x) ≤ 0.133 from o.disk hx)).trans_lt (by norm_num)

lemma symbol {x} (hx : x ∈ S) : (dye o.l x).a = Gear.symbol (g x) :=
  o.rated.principal _ (o.disk hx)

lemma per_dye : Function.Periodic (dye o.l) (tx a.T 0) := by
  intro x
  simp only [dye, Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
  rw [o.rated.period]

section

variable [ClimateAPI]

lemma reg {x} (hx : x ∈ S) : Bichar.Regular g x :=
  o.warm.laws.zephyr.reg x (o.disk hx)

lemma dye_good {x} (hx : x ∈ S) : (dye o.l x).good := by
  rw [LC.good, o.symbol hx]
  exact symbol_good (o.reg hx).sliced

lemma orbit_cd {b} (h : ∀ t, Through g S 0 b t) :
    ContDiff ℝ ∞ (event g 0 b) := by
  let f : Met := fun x => (dye o.l x).a⁻¹
  have cd (x) (hx : x ∈ S) : ContDiffAt ℝ ∞ f x :=
    (o.tends x hx).contDiffAt.fst.matrix_inv (o.dye_good hx).1.det_ne
  have reg (x) (hx : x ∈ S) : Bichar.Regular f x :=
    regular_met (l := o.l.uncurry) (o.reg hx) (Eventually.mono (o.isOpen.mem_nhds hx) (fun _ => o.symbol))
  have matchRay (t) := (h t).conformal o.isOpen reg fun x hx => by
    simp only [f, o.symbol hx]
    exact symbol_inv (o.reg hx).sliced
  rw [show event g 0 b = event f 0 b from funext fun t => by
    rw [event, event, (matchRay t).2]]
  have rayCD : ContDiff ℝ ∞ (Bichar.ray f 0 b) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have l := (matchRay t).1
    exact (l.lives.cd (k := ∞) (by decide) (by decide)
      (fun t ht => cd _ (l.mem t ht))).comp t
        (f := fun u => (0, b, u)) (by fun_prop)
  unfold event
  exact (txCLE 3).contDiff.comp (contDiff_id.prodMk rayCD.fst)

lemma pRay_per {b} (h : ∀ t, Through g S 0 b t) (hb : pRay g 0 b a.T = b) :
    Function.Periodic (pRay g 0 b) a.T := by
  intro t
  have he := pRay_shift a.T g 0 b t
  rw [show shift a.T g = g from funext o.warm.laws.zephyr.period, zero_add] at he
  rw [he, ← (h a.T).lives.p_comp (h (t+a.T)).lives, hb]

lemma getReef {b} (h : ∀ t, Through g S 0 b t) (hb : pRay g 0 b a.T = b) :
    Nonempty (Reef a.T S (event g 0 b)) :=
  reef o.pos o.isOpen o.per (o.orbit_cd h) (fun _ => rfl)
    (fun t => by
      simp only [event, ← pRay_fst, o.pRay_per h hb t, ← tx_add, add_zero])
    (fun t => (h t).mem _ right_mem_uIcc)

end

variable [ClimateAPI] {b : Phase} (r : Reef a.T S (event g 0 b))

lemma seed :
    Seed a.T (Ground.curry (dye o.l ∘ r.r)) (Ground.curry (a.e ∘ r.r)) := by
  have deck (e : Eqn ι) : Deck (e ∘ r.r) := fun i x => congrArg e (r.deck i x)
  have per {e : Eqn ι} (he : Function.Periodic e (tx a.T 0)) :
      Function.Periodic (Ground.curry (e ∘ r.r)) a.T := by
    intro t
    funext x
    simp only [Ground.curry, Function.comp_apply]
    rw [show tx (t+a.T) x = tx t x + tx a.T 0 by rw [← tx_add, add_zero], r.shift, he]
  refine ⟨o.one, per o.per_dye, o.echo.mono per, ?_,
    .of_forall (fun t => (deck _).per t (mem_univ t)), ?_, ?_⟩
  · intro n
    let w : Wind ι := Ground.curry (dye o.l ∘ r.r)
    have cd (x) : ContDiffAt ℝ (n : ℕ∞ω) (Ground.uncurry w) x := by
      unfold w; rw [Ground.uncurry_curry]
      exact ((o.tends _ (r.maps x)).contDiffAt.comp x r.cd.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ _ => cd _,
      fun ht => (deck _).per _ ht, ?_⟩
    intro t _
    obtain ⟨M, _, h⟩ := WC.exists_hyp (w := w) (isCompact_singleton (x := t))
      (fun x _ => (cd x).continuousAt.continuousWithinAt) (deck _).per
      (fun _ _ _ => o.dye_good (r.maps _))
    exact ⟨M, h t rfl⟩
  · exact o.good.mono fun h t x =>
      ⟨(h _ (r.maps (tx t x))).1.isSymm, (h _ (r.maps (tx t x))).2⟩
  · intro n x
    simp only [Ground.uncurry_curry]
    exact (r.cd.contDiffAt.tendsCAt.andThen (o.tends _ (r.maps x))).of_le (WithTop.coe_le_coe.mpr le_top)

variable [SignRegionAPI]

def model : Model ι := (o.seed r).model

local notation "M" => (o.model r)

lemma agrees [UIdx] {x} (hx : x ∈ r.patch) : (M).e x = a.e x := by
  change Ground.uncurry (Ground.curry (a.e ∘ r.r)) x = _
  rw [Ground.uncurry_curry, Function.comp_apply, r.fixes hx]; rfl

variable {v : Hy (Price ι)}

def harbor (p : Paid a v) : (M).Harbor where
  σ := a.scale
  m := a.m
  patch := r.patch
  χ := r.χ
  v := v
  twist := a.z
  small h := o.small (r.sub h)
  step h := (r.repeat_patch _).mpr h
  cd := r.cdχ
  per := r.per
  span := r.span
  echo := p.echo
  warm := o.twist
  sound := p.sound.mono (r.sub.trans o.sub)
  quiet := p.quiet.mono (r.sub.trans o.clear)
  solves := by
    intro u hu hh
    apply (p.solves.mono (r.sub.trans o.sub) u hu hh).congr
    apply (hu.wave _).eq (hu.wave _)
    rintro y ⟨x, hx, hy⟩
    filter_upwards [hy.open r.isOpen hx] with i hi
    rw [Dual.wave, Dual.wave, o.agrees r hi]

lemma printed {x} (hx : x ∈ r.patch) :
    Ground.uncurry (M).w₀ x = (o.l.uncurry x).toComplex := by
  change Ground.uncurry (Ground.curry (dye o.l ∘ r.r)) x = _
  rw [Ground.uncurry_curry, Function.comp_apply, r.fixes hx]; rfl

lemma printed_top {x} (hx : x ∈ r.patch) :
    topPart (M).w₀ x = Gear.symbol (g x) :=
  (congrArg LC.a (o.printed r hx)).trans (o.symbol (r.sub hx))

lemma matchJet {x} (hx : x ∈ r.patch) : JetPair (M).w₀ o.l x :=
  ⟨congrArg LC.a (o.printed r hx),
    (show topPart (M).w₀ =ᶠ[𝓝 x] fun y => (o.l.uncurry y).a from
      Eventually.mono (r.isOpen.mem_nhds hx) <| fun _ hy =>
        congrArg LC.a (o.printed r hy)).fderiv_eq,
    congrArg LC.b (o.printed r hx)⟩

lemma reel : Reel a.T (M).w₀ := ⟨(M).region₀ _, (M).per₀⟩

lemma conform {x} (hx : x ∈ r.patch) :
    ∃ t : ℝ, 0 < t ∧ (M).g x = t • g x := by
  change ∃ t : ℝ, 0 < t ∧ (topPart (M).w₀ x)⁻¹ = _
  rw [o.printed_top r hx]
  exact symbol_inv (o.reg (r.sub hx)).sliced

lemma rays {z t} (h : Through g r.patch 0 z t) :
    Bichar.ray (M).g 0 z t = Bichar.ray g 0 z t :=
  (h.conformal r.isOpen (fun _ _ => (M).reg _) (fun _ => o.conform r)).2

lemma charge (p : Paid a v) {z} (hz : tx 0 z.1 ∈ r.patch) :
    (o.harbor r p).charge 0 z ↔ Travel.Flag (Front a.scale v) g 0 z := by
  change Travel.Flag (Front a.scale v) (M).g 0 z ↔ _
  obtain ⟨t, ht, he⟩ := o.conform r hz
  rw [Travel.Flag, Travel.Flag, Bichar.cov, he, wav_scale ht]
  rfl

variable [RenewalAPI] [TurnAPI] [CoolingAPI] [EnclosureAPI]

lemma cool (h : ∀ t, Through g S 0 b t) (hb : pRay g 0 b a.T = b) :
    ∀ᶠ n : ℕ in atTop, (M).Cool (n+1) (sky b) := by
  have here (t) : event g 0 b t ∈ r.patch :=
    r.span (subset_tsupport _ (by
      change r.χ _ ≠ 0
      have hx := interior_subset (r.lit t)
      rw [show r.χ (event g 0 b t) = 1 from hx]
      exact one_ne_zero))
  have matchJets (t) := o.matchJet r (here t)

  have ofLoop (k : ℝ) (hk : 0 < k) (hl : Loop a.T g b k) :
      ∀ᶠ n : ℕ in atTop, (M).Cool (n+1) (sky b) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / k))]
      with n hn
    have gt : (2:ℝ) < n * k := (div_lt_iff₀ hk).mp hn
    exact Or.inl (RenewalAPI.cold_of_captured o.one (o.reel r).regular
      (hl.loop_rate o.warm.laws.zephyr o.rated (o.reel r) matchJets (by linarith)).captured)

  obtain ⟨e, he⟩ := o.warm.laws.enclosure
  obtain ⟨z, hz, ht⟩ := he.laws.trapped b (fun t _ => (h t).mono o.disk)
  have zeq : z = b := by
    apply tendsto_nhds_unique ht
    refine tendsto_const_nhds.congr fun n => ?_
    have p := o.pRay_per h hb
    rw [periodic_future p n, ← p 0, zero_add, hb]
  subst z
  rcases hz with hz | hz | hz
  · exact ofLoop _ o.warm.laws.positive (by rw [hz]; exact he.laws.source_loop)
  · exact ofLoop _ (o.warm.laws.positive.trans he.laws.k_gt)
      (by rw [hz]; exact he.laws.sink_loop)
  · refine .of_forall fun n => Or.inr (o.warm.single hz o.rated le_rfl
      (o.reel r) matchJets ((M).region _) r.isOpen
      ⟨(h _).lives, fun t _ => here t⟩
      (fun _ => o.printed_top r) ?_ _ _ _ _)
    intro x _
    exact ((M).tends 200000 x).andThen
      (g := fun _ => Prod.fst) contDiffAt_fst.tendsCAt

end Oasis

def Spark (a : Pitch ι) (g : Met) (v : Hy (Price ι)) (S : Set X)
    (s : ℝ) (z : Phase) : Prop :=
  rad z.2 = 1 ∧ tx s z.1 ∈ S ∧ Travel.Flag (Front a.scale v) g s z

namespace Oasis

variable [ClimateAPI] [SignRegionAPI] [RenewalAPI] [TurnAPI] [CoolingAPI] [EnclosureAPI]
    [TorAPI] [BasicTorAPI] [PhaseAPI] [Ground.RegAPI]
    [Crossing] [FlatAPI] [AlongAPI] [FrontAPI] [MaskAPI] [QuantAPI] [ExtraAPI]

theorem dark {a : Pitch ι} {g : Met} {S : Set X} (o : Oasis a g S)
    {v : Hy (Price ι)} (p : Paid a v) {b}
    (h : ∀ t, Through g S 0 b t) (hb : pRay g 0 b a.T = b)
    (w : Windows g a.T {z | Spark a g v S 0 z} b) :
    ∀ᶠ z in 𝓝 b, ¬ Spark a g v S 0 z := by
  obtain ⟨r⟩ := o.getReef h hb
  let H := o.harbor r p

  have center (t) : Through g H.core 0 b t :=
    ⟨(h t).lives, fun _ _ => r.lit _⟩
  have last : a.T ∈ Icc (-1) a.T := right_mem_Icc.mpr ((by norm_num : (-1:ℝ) ≤ 1).trans o.one)
  have stable : ∀ᶠ z in 𝓝 b, ∀ t ∈ Icc (-1) a.T, Through g H.core 0 z t := by
    have fix (t) : ∀ᶠ z in 𝓝 b, Through g H.core 0 z t :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
        ((center t).eventually isOpen_interior)
    filter_upwards [fix (-1), fix a.T] with z h₁ h₂ t ht
    rcases le_total 0 t with ht'|ht'
    · exact h₂.sub (Icc_subset_uIcc ⟨ht',ht.2⟩)
    · exact h₁.sub (Icc_subset_uIcc' ⟨ht.1,ht'⟩)
  obtain ⟨n, hc, hn⟩ := ((o.cool r h hb).and (eventually_ge_atTop (a.m + 60000))).exists
  have unit := (h a.T).lives.rad_pRay
  rw [hb] at unit
  obtain ⟨V, hv, vd⟩ := H.dark hn unit hc
  obtain ⟨K, U, kh, kc, sub, op, inside, traps⟩ := w _ (inter_mem hv stable)

  have ok : H.Window U K := by
    intro z hz _
    have flies (t) (ht : t ∈ Icc (-1) a.T) : Through g r.patch 0 z t :=
      ((inside hz).2 t ht).mono H.core_sub
    constructor
    · intro t ht
      rw [event, o.rays r (flies t ht)]
      exact ((inside hz).2 t ht).finish
    · have through := flies a.T last
      have step : pRay (o.model r).g 0 z a.T = pRay g 0 z a.T :=
        congrArg _ (o.rays r through)
      have on : tx 0 (pRay g 0 z a.T).1 ∈ r.patch := by
        apply (r.repeat_patch _).mp
        rw [← tx_add, zero_add, add_zero]
        exact through.finish
      change H.charge 0 (pRay (o.model r).g _ z a.T) →
        pRay (o.model r).g _ z a.T ∈ K
      rw [step]
      exact fun h => traps hz ⟨through.lives.rad_pRay, r.sub on, (o.charge r p on).mp h⟩
  filter_upwards [mem_of_superset kh sub] with z hz spark
  have start := H.core_sub (((inside hz).2 _ last).start)
  exact vd U K op (inside.trans inter_subset_left) kc sub ok z hz spark.1
    ((o.charge r p start).mpr spark.2.2)

end Oasis

namespace Oasis

variable [ClimateAPI] {a : Pitch ι} {g : Met} {S : Set X} (o : Oasis a g S)
    {v : Hy (Price ι)} (p : Paid a v)
include o p

lemma echo_spark {z} {n : ℕ} (hx : tx 0 z.1 ∈ S) :
    tx (n*a.T) z.1 ∈ S ∧ (Spark a g v S (n*a.T) z → Spark a g v S 0 z) := by
  have hz : 1 ≲[a.scale.poly] ‖a.z‖ := by
    have pos := Real.exp_pos (-(a.T / 2))
    ugrow [o.twist,pos]
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul]; exact ⟨hx, id⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    have e : tx (n*a.T + a.T) z.1 = tx (n*a.T) z.1 + tx a.T 0 := by rw [← tx_add, add_zero]
    refine ⟨by rw [e]; exact (o.per _).mpr ih.1, fun ⟨hu, _, r, hr, flag⟩ =>
      ih.2 ⟨hu, ih.1, r, hr, ?_⟩⟩
    rw [Bichar.cov, e, o.warm.laws.zephyr.period] at flag
    simpa only [add_sub_cancel_right, Bichar.cov] using flag.shift p.echo hz

variable [SignRegionAPI] [RenewalAPI] [TurnAPI] [CoolingAPI] [EnclosureAPI]
    [TorAPI] [BasicTorAPI] [PhaseAPI] [Ground.RegAPI]
    [Crossing] [FlatAPI] [AlongAPI] [FrontAPI] [MaskAPI] [QuantAPI] [ExtraAPI]

theorem dusk_dark {R : ℝ} {h : Geometry.Sheet} {c : Code.Circuit}
    {B : Code.Node → Phase} {src sink : ℝ → V 3}
    (G : Hb.DAG c a.T R g h B) (poles : Hb.TwoPoles a.T g h src sink)
    (hf : ∀ s x, Spark a g v S s x → ∀ t ≥ s, Through g (Geometry.shell 0 R) s x t)
    (walk : ∀ s x, Spark a g v S s x → ∀ t ≥ s, event g s x t ∈ S →
      Spark a g v S t (pRay g s x t))
    (safe : h.phase 0 (src 0) ∉ arrivals g a.T (Spark a g v S))
    (centers : ∀ b, (b = h.phase 0 (sink 0) ∨ ∃ i ∈ c.nodes, b = B i) →
      ∀ t, Through g S 0 b t)
    {s x} : ¬ Spark a g v S s x := by
  intro hx
  obtain ⟨b, hc, _, _, hb, w, freq⟩ := dusk G poles hf safe hx
  have hr := centers b hc
  have d := o.dark p hr hb (w.mono (fun z spark => arrival_of_spark (i := 0)
    (by rw [Nat.cast_zero, zero_mul]; exact spark) spark.1))
  have he : ∀ᶠ y : Phase in 𝓝 b, tx 0 y.1 ∈ S :=
    (((txCLE 3).continuous.comp (continuous_const.prodMk continuous_fst))).continuousAt
      (o.isOpen.mem_nhds (hr 0).start)
  obtain ⟨y, ⟨n, t, z, ht, spark, rfl⟩, off, patch⟩ := (freq.and_eventually (d.and he)).exists
  obtain ⟨loc, price⟩ := o.echo_spark p (n := n) patch
  exact off (price (walk t z spark _ ht loc))

end Oasis

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Travel
