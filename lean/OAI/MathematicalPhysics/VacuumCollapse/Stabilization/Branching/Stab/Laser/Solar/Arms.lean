module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2Low
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreRobustAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar.Lamps
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacThermostat
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWind
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBLease
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Album.Film
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Almanac.Solar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Climate
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.BoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.SirenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar.West
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Zephyr
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegNonlinear
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWindLabel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar

open scoped Names

open_stabilization_methods

/-!
# Persistence of the X,C barriers; stability of the lasing weather on tuned trials

This file proves `Solar.Night` and `Solar.Day` in the context of other contracts.

For the barriers, we transfer the low-regularity no-trail test (*not* a cost- and
frequency-uniform high order test). We have the requisite shock convergence through
the potential of both auxiliary machines: unlike the central linearized equation,
the lower-order coefficients **including** potential are affine in the first
derivatives. Also the delay parts converge, as their sensing and sending regions don't
encounter the singular pumps. Having transferred the test, we immediately obtain
the vanishing result for C in the inner chamber, hence persistence of damping as
well by the C-zero option. In particular this conclusion needn't wait for the
outer-chamber adjustment.

For the trial weather, we use an internal family indexed by a bound on distance from
a reference *family* (at any of the parameters in a ball). The giant-potential
hypothesis transfers to the trials despite its pointwise nature, because we can afford
arbitrary polynomial losses here. We transfer it for the clipped lenses, which have
polynomial growth even including derivative, and use that they agree with the
unclipped lenses throughout the chamber once we use a large enough fixed clip index.
In this way we only need to verify the hypothesis at the single stage of the setup
considered in `Solar.West`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Micro SmoothBranching.Micro Branching.Ultra SmoothBranching.Ultra Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

section Breeze
open SmoothBranching.Ultra.Extensions
variable {I : Type} [Fintype I]

private lemma swap {b : Budget} {x y : Hy ℝ} (h : x ≺[b] 1) (e : Ev (x = y)) :
    y ≺[b] 1 := by ugrow [e, h]

private lemma swap₀ {x y : Hy ℝ} (h : x ≺ 1) (e : Ev (x = y)) :
    y ≺ 1 := by ugrow [e, h]

lemma shock_eq {W : Scale} {D : Hy (Set (V 4))} {a : V 4 → Mat 4 4}
    {E : Type} [Norm E] {b b' : Hy (V 4 → Mat 4 4)} {f f' : Hy (V 4 → E)}
    (h : Shock W D a b f) (e : Ev (b = b' ∧ f = f')) : Shock W D a b' f' := by
  intro p
  rcases h p with ⟨U, n, H⟩|⟨z, n, H⟩
  · left
    refine ⟨U, n, fun x hn hx => ?_⟩
    obtain ⟨A, B, C⟩ := H x hn hx
    refine ⟨swap₀ A ?_, swap₀ B ?_, swap₀ C ?_⟩ <;> exact e.mono fun g => by simp only [g.1, g.2]
  · right
    refine ⟨z, n, fun x hn hx => ?_⟩
    obtain ⟨A, B, C⟩ := H x hn hx
    refine ⟨swap A ?_, swap B ?_, swap C ?_⟩ <;> exact e.mono fun g => by simp only [g.1, g.2]

omit [Fintype I] in
lemma blend (l : Machine I) : Core.medium l.lc.uncurry = l.w := by
  funext t x
  simp [Core.medium, Machine.w]

lemma lower [DecidableEq I] [RobustAPI]
    {W : Scale} {P : ℝ} {c : Shop} {l : Machine I} {l' : Hy (Machine I)}
    (h : l.Post c P 250000)
    (h' : Ev (l'.Post c P 250000))
    (r : Core.Regular 1 P l.lc.uncurry)
    (r' : Ev (Core.Regular 100000 P l'.lc.uncurry))
    (s : ShockBC W (Core.slab P) l.lc.uncurry l'.lc.uncurry)
    (d : l.delay.Closer l'.delay 0 univ) :
    Machine.Lower l c P l' univ where
  ready := h'.mono fun f => f.basic.ready
  change := by
    refine ⟨h'.mono (fun f => f.bare), d, ?_⟩
    have hp := one_pos.trans_le h.period
    have est := (RobustAPI.low hp r r' (.inl ⟨_, s⟩)).2
    simp only [Ground.curry_uncurry] at est
    refine est.map (h'.mono fun f A ha => ?_)
    rw [Ground.WS_zero_iff] at ha ⊢
    refine ⟨ha.1, fun t _ => ?_⟩
    obtain ⟨t', ht, e⟩ :=
      (f.periodic.lc.sub h.periodic.lc).exists_mem_Ico hp t 0
    rw [zero_add] at ht
    rw [e]
    exact ha.2 t' (Ico_subset_Icc_self ht)
  tor i _ := by
    let m : Hy (Machine I) := l'.advance (i * P)
    have he : Ev (m = l') := h'.mono fun f => (f.periodic.int_mul i).advance
    have rm : Ev (Core.Regular 100000 P m.lc.uncurry) :=
      (he.and r').mono fun hs => hs.1.symm ▸ hs.2
    have mild : Core.MildClose P l.lc.uncurry m.lc.uncurry :=
      .inl ⟨_, shock_eq s (he.mono fun e => by simp [e])⟩
    constructor
    · have up := (RobustAPI.low (one_pos.trans_le h.period) r rm mild).1
      simp only [Core.Priced, blend] at up
      exact up
    · have n := RobustAPI.near h.period r rm mild
      simp only [Core.onePeriod, blend] at n
      exact n h.regular

lemma whisper {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Scale} {f : Ground E} {g : Hy (Ground E)} {r : ℝ}
    {P : ℝ} (hP : 1 ≤ P)
    (h : Ev ((Ground.WS r 0 univ).mem (g - f) ∧ Function.Periodic (g - f) P))
    (s : ∀ p (x : Hy (V 4)), Near (𝓝 p) x → Ev (sp x ∈ cube) →
      Thin W.sub (g.uncurry x) (f.uncurry x)) :
    g - f ≺₀g[Ground.WS 0 0 univ] 1 := by
  obtain ⟨δ, pos, sm, bd⟩ := uniform_power (S := txProd (Icc 0 P) cube)
    (f := fun x => ‖(g - f : Ground E).uncurry x‖) (W := W) (by
      intro x hx
      obtain ⟨p, _, e⟩ := (isCompact_txProd isCompact_Icc cube_compact).exists_near hx
      exact (s p x e (hx.mono fun h => h.2)).small)
  refine ⟨δ, ?_, (Budget.strict_base.mpr sm.strict).little⟩
  refine ((h.and pos).and bd).mono ?_
  rintro _ ⟨⟨⟨⟨_, hg⟩, per⟩, hp⟩, hle⟩
  rw [Ground.WS_zero_iff]
  refine ⟨hp.le, fun t ht => ?_⟩
  have b := Ground.WS_apply hg ht
  rw [sob_zero]
  refine torBall_of_bound b.per b.continuous fun x => ?_
  obtain ⟨m, hm⟩ := cube_copy x
  obtain ⟨t', ht', et⟩ := per.exists_mem_Ico (one_pos.trans_le hP) t 0
  rw [zero_add] at ht'
  have ex := b.per (x - grid m) m
  rw [sub_add_cancel] at ex
  dsimp only
  rw [ex, et]
  simpa using hle (tx t' (x - grid m)) ⟨Ico_subset_Icc_self ht', by simpa⟩

/-- Uniform (even power) pointwise convergence of the finite-memory terms. -/
structure Breeze (W : Scale) (d : Delay I) (d' : Hy (Delay I)) : Prop where
  layout : Ev (d'.count = d.count ∧ (d.count ≠ 0 → d'.span = d.span))
  sensor (i : ℕ) (hi : i < d.count) (p : V 4) (x : Hy (V 4))
      (hx : Near (𝓝 p) x) (hc : Ev (sp x ∈ cube)) :
    Thin W.sub ((d'.sensor i).uncurry x) ((d.sensor i).uncurry x)
  sender (i : ℕ) (hi : i < d.count) (p : V 4) (x : Hy (V 4))
      (hx : Near (𝓝 p) x) (hc : Ev (sp x ∈ cube)) :
    Thin W.sub ((d'.sender i).uncurry x) ((d.sender i).uncurry x)

lemma Breeze.close
    {W : Scale} {P : ℝ} {c : Shop} {l : Machine I} {l' : Hy (Machine I)}
    (d : Breeze W l.delay l'.delay)
    (h : l.Post c P 250000) (h' : Ev (l'.Post c P 250000)) :
    l.delay.Closer l'.delay 0 univ := by
  obtain ⟨_, r⟩ := h.ready
  refine ⟨d.layout, fun i hi => whisper (r := 0) h.period ?_ (d.sensor i hi),
    fun i hi => whisper (r := 250000 + 1 - 1) h.period ?_ (d.sender i hi)⟩
  · exact (d.layout.and h').mono fun hs => by
      obtain ⟨_, r'⟩ := hs.2.ready
      refine ⟨?_, (hs.2.periodic.delay.sensor i (hs.1.1.symm ▸ hi)).sub
        (h.periodic.delay.sensor i hi)⟩
      exact ⟨_, Ground.WS_valid.sub
        (r'.delay.sensor i (hs.1.1.symm ▸ hi)) (r.delay.sensor i hi)⟩
  · exact (d.layout.and h').mono fun hs => by
      obtain ⟨_, r'⟩ := hs.2.ready
      refine ⟨?_, (hs.2.periodic.delay.sender i (hs.1.1.symm ▸ hi)).sub
        (h.periodic.delay.sender i hi)⟩
      exact ⟨_, Ground.WS_valid.sub
        (r'.delay.sender i (hs.1.1.symm ▸ hi)).ws (r.delay.sender i hi).ws⟩

end Breeze

/-! ### Stability at low order -/

variable {W : Scale} {P : ℝ} {K : Set (V 3)} {c : Shop} {γ : ℕ}
  {s : Scene} {ξ : Hy (Slots ℝ)} {u₀ : SkyField} {u : Hy SkyField}

lemma stay [StabilityAPI] [LowStabilityAPI] [GridAPI] {s' : Hy Scene}
    (h : s.PostAux γ u₀ K c P)
    (h' : Ev (s'.PostAux γ u K c P))
    (ht : c.Tight)
    (ha : s.Armored u₀ K c)
    (hc : ∀ a j, j ∈ Icc (1 : ℝ) 40 → (s.auxMach γ a u₀).Cold c P j (-4))
    (lo : ∀ a, (s.auxMach γ a u₀).Lower c P (s'.auxMach γ a u) univ) :
    Ev (s'.Armored u K c) := by
  have nt (a) : Ev ((s'.auxMach γ a u).NoTrail c 32 (-4)) :=
    ((lo a).brisk (h.post a).basic ht
      (hc a 1 ⟨le_rfl, by norm_num⟩)
      (hc a 32 ⟨by norm_num, by norm_num⟩)
      (((h.post a).zero_iff (by norm_num) (by norm_num)).mpr
        (h.armored_iff.mp ha a))).noTrail (by norm_num) (by norm_num)
  filter_upwards [h', nt .c, nt .x] with _ g gc gx
  exact g.armored_iff.mpr fun | .c => gc | .x => gx

lemma AffineWire.snd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R : FrontState → E × F}
    (w : AffineWire R) : AffineWire (fun z => (R z).2) := by
  refine ⟨fun z hg => (w.cd z hg).snd, fun e g hg d => ?_⟩
  have diff : DifferentiableAt ℝ (fun d => R (e, g, d)) 0 :=
    ((w.cd (e, g, 0) hg).differentiableAt (by decide)).comp 0
      (differentiableAt_const _ |>.prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
  rw [diff.hasFDerivAt.snd.fderiv]
  exact congrArg Prod.snd (w.affine e g hg d)

theorem wire [Reduced.ReducedAPI] (a : Aux) : AffineWire a.wave := by
  cases a
  · exact ⟨fun _ => Reduced.cw_cd contDiffAt_id,
      fun e _ h => Reduced.cw_affine h e⟩
  · exact ⟨fun _ => Reduced.xw_cd contDiffAt_id,
      fun e _ h => Reduced.xw_affine h e⟩

lemma Light.windy [ClipAPI] [Wiring.API] [Reduced.ReducedAPI]
    (h : Light W P K s u₀ u ξ) (g : Ready γ K u₀) (a : Aux) (D) :
    ShockBC W D (s.auxMach γ a u₀).lc.uncurry ((allocated s ξ).auxMach γ a u).lc.uncurry := by
  have b := h.shock (wire a).snd g D
  cases a <;> exact b

lemma allocated_shape {k} (h : Shape k s) (e) : Shape k (allocated s e) where
  smooth := ⟨h.smooth.setup, h.smooth.paint⟩
  timed := h.timed.imp fun _ hp =>
    ⟨hp.1, hp.2.setup, hp.2.recv, hp.2.send⟩
  span_pos := h.span_pos

lemma front_good [ClipAPI] (x : V 4) : Reduced.Good (front γ s u₀ x).2.1 :=
  (ClipAPI.clips γ).good _

lemma cstate_cd [ClipAPI] : ContDiff ℝ ∞ (cstate γ) :=
  contDiff_fst.prodMk (((ClipAPI.clips γ).cd.comp contDiff_snd.fst).prodMk contDiff_snd.snd)

lemma front_cd [ClipAPI] (h : Shape ⊤ s) {k : ℕ∞} (hu : Profile (k + 1) u₀) :
    ContDiff ℝ k (front γ s u₀) :=
  ((cstate_cd (γ := γ)).of_le (WithTop.coe_le_coe.mpr le_top)).comp
    (((h.of_le le_top).env _ _).cd.prodMk hu.j1.cd)

lemma wind_reg [ClipAPI] [Reduced.ReducedAPI] (h : Shape ⊤ s) {n : ℕ}
    (hu : Profile (n + 1) u₀) (a : Aux) :
    Core.Regular n P (s.auxMach γ a u₀).lc.uncurry where
  cd x _ :=
    ((wire a).cd _ (front_good x)).of_le (WithTop.coe_le_coe.mpr le_top) |>.comp x (front_cd h hu).contDiffAt
  per t _ x m := by
    have e := ((h.of_le (show (0 : ℕ∞) + 1 ≤ ⊤ from le_top)).env (clip γ) u₀).per t x m
    change a.wave (front γ s u₀ _) = a.wave (front γ s u₀ _)
    simp [front, e, hu.j1.per t x m]
  good x _ := by cases a <;> exact (front_good x).goodA

lemma Gyre.profile {k : ℕ} (h : Gyre W P reachOrder u) (hk : k < reachOrder) :
    Ev (Profile k u) :=
  ((h.cd hk).and h.per).mono fun g => ⟨g.1, fun t => g.2 t (mem_univ _)⟩

/-- A lead sends zero on zero. -/
structure Lead {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : FrontState → E → F) : Prop where
  null (z) : r z 0 = 0
  cd {z} (hg : Reduced.Good z.1.2.1) : ContDiffAt ℝ 1 (Function.uncurry r) z

lemma lead_xScan : Lead Aux.xScan where
  null := Aux.xScan_zero
  cd hg := Aux.xScan_cd contDiffAt_fst hg contDiffAt_snd

lemma lead_cSend : Lead Aux.cSend where
  null := Aux.cSend_zero
  cd hg := Aux.cSend_cd contDiffAt_fst hg contDiffAt_snd

lemma lead_xSend : Lead Aux.xSend where
  null := Aux.xSend_zero
  cd hg := Aux.xSend_cd contDiffAt_fst hg contDiffAt_snd

namespace Rise

variable [ClipAPI] [Wiring.API] (h : Rise W P K s u₀ u ξ)
include h

lemma lead {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : FrontState → E → F} (a : Lead r)
    {q : Ground E} (hq : Profile ⊤ q) (fp : footprint q ⊆ s.setup.locus)
    {p} {x : Hy (V 4)} (hx : Near (𝓝 p) x) (hc : Ev (sp x ∈ cube)) :
    Thin W.sub (r (front γ (allocated s ξ) u x) (q.uncurry x))
      (r (front γ s u₀ x) (q.uncurry x)) := by
  by_cases hz : Ev (x ∈ s.setup.locus)
  · have base : Profile (0 + 1) u₀ := ev_const.mp (h.base.profile (k := 1) (by decide))
    have e := (h.shape.of_le (show (0 : ℕ∞) + 1 ≤ ⊤ from le_top)).env (clip γ) u₀
    have thin : Thin W.sub (front γ (allocated s ξ) u x) (front γ s u₀ x) :=
      (((h.clipped γ).thin x).prodMk (h.touch x hz)).comp
        ((hx.map (e.cd.continuous.tendsto p)).prodMk (hx.map (base.j1.cd.continuous.tendsto p)))
        ((cstate_cd.of_le (by decide)).contDiffAt)
    exact (thin.prodMk Thin.refl).comp
      ((hx.map ((front_cd h.shape base).continuous.tendsto p)).prodMk
        (hx.map (hq.cd.continuous.tendsto p))) (a.cd (front_good p))
  exact Thin.of_eq (((ev_not.mpr hz).and hc).mono fun w => by
    rw [image_eq_zero_of_notMem_tsupport (fun t => w.1 (fp ⟨t, w.2⟩)), a.null, a.null])

omit h [ClipAPI] [Wiring.API] in
lemma layout (a : Aux) (t : Setup) (z y) :
    (a.delay t z).count = (a.delay t y).count ∧
    ((a.delay t y).count ≠ 0 → (a.delay t z).span = (a.delay t y).span) :=
  ⟨rfl, fun _ => rfl⟩

lemma breeze (a : Aux) :
    Breeze W (s.auxMach γ a u₀).delay ((allocated s ξ).auxMach γ a u).delay where
  layout := .of_forall (layout a s.setup ((allocated s ξ).windState γ u) (s.windState γ u₀))
  sensor i _ _ _ hx hc := by
    cases a <;> dsimp only [Scene.auxMach, Aux.wind, Aux.delay, Ground.uncurry,
      allocated, Scene.windState]
    · exact Thin.refl
    · exact h.lead (γ := γ) lead_xScan (h.shape.smooth.setup.recvX i)
        (fun _ t => Or.inl (mem_iUnion.mpr ⟨i, Or.inl (Or.inl t)⟩)) hx hc
  sender i _ _ _ hx hc := by
    cases a <;> dsimp only [Scene.auxMach, Aux.wind, Aux.delay, Ground.uncurry,
      allocated, Scene.windState]
    · exact h.lead (γ := γ) lead_cSend ((h.shape.smooth.setup.sendC i).of_le le_top).j1
        (fun _ t => Or.inr (mem_iUnion.mpr ⟨i, Or.inl (Or.inr (footprint_j1 t))⟩)) hx hc
    · exact h.lead (γ := γ) lead_xSend (h.shape.smooth.setup.sendX i)
        (fun _ t => Or.inr (mem_iUnion.mpr ⟨i, Or.inl (Or.inl t)⟩)) hx hc

end Rise

lemma Light.armored [StabilityAPI] [LowStabilityAPI] [GridAPI] [RobustAPI] [ClipAPI]
    [Wiring.API] [Reduced.ReducedAPI]
    (h : Light W P K s u₀ u ξ)
    (g : Ready γ K u₀)
    (m : s.PostAux γ u₀ K c P)
    (m' : Ev ((allocated s ξ).PostAux γ u K c P))
    (ht : c.Tight)
    (ha : s.Armored u₀ K c)
    (hc : ∀ a j, j ∈ Icc (1 : ℝ) 40 → (s.auxMach γ a u₀).Cold c P j (-4)) :
    Ev ((allocated s ξ).Armored u K c) := by
  refine stay m m' ht ha hc fun a => ?_
  have post := m'.mono fun s => s.post a
  refine lower (m.post a) post (wind_reg h.shape ?_ a) ?_ (h.windy g a _)
    ((h.breeze a).close (m.post a) post)
  · exact ev_const.mp (h.base.profile (k := 2) (by decide))
  · exact (h.actual.profile (k := 100001) (by decide)).mono fun f => wind_reg (allocated_shape h.shape _) f a

lemma felt {E : Type} [NormedAddCommGroup E] {b : Budget} {v₀ : Ground E} {v : Hy (Ground E)}
    (h : ∀ x : Hy (V 4), Ev (sp x ∈ K) → Thin b (v.uncurry x) (v₀.uncurry x)) :
    Feeling v₀ v K := by
  intro t x hx
  have := (h (tx t x) (by simpa)).small.strict
  simpa using this.little

lemma Rise.season (h : Rise W P K s u₀ u ξ) : Season s P u₀ K :=
  ⟨h.shape.of_le le_top, h.periodic, (ev_const.mp (h.base.profile (by decide))).class,
   ev_const.mp h.base.periodic, h.cooling.compact⟩

lemma Light.zephyr [Gear.ZephyrAPI] (h : Light W P K s u₀ u ξ) {r : ℝ} (hr : 0 < r)
    (hz : ∃ ν < r, Gear.Zephyr P ν (met u₀) K) :
    Ev (∃ ν < r, Gear.Zephyr P ν (met u) K) := by
  obtain ⟨ν, hn, z⟩ := hz
  obtain ⟨v, v₁, v₂⟩ := exists_between (max_lt hr hn)
  obtain ⟨U, sub, l⟩ := h.lite
  exact (z.persists_lite sub l (h.actual.periodic.mono fun p x => by
    simp [met, Ground.uncurry, sp_add, p _]) (max_lt_iff.mp v₁).1 (max_lt_iff.mp v₁).2).mono
      fun _ a => ⟨_, v₂, a⟩

/-! ### Persistence results -/

section
variable [StabilityAPI] [LowStabilityAPI] [GridAPI] [RobustAPI] [ClipAPI]
    [Wiring.API] [Reduced.ReducedAPI] [PanelAPI] [WindAPI]
  {θ : Turf} {w e : Setup}

lemma Light.armorI [BarrierAPI] [ThermostatAPI] [Gear.ZephyrAPI]
    (h : Light W P ki w.shrink u₀ u 0)
    (hθ : θ.Valid) (ha : ArmorI θ w u₀ P) (hm : HallI w u₀ 1000000 P)
    (hm' : Ev (HallI w u 1000000 P))
    (hf : ∀ t x, x ∈ ki → w.shrink.F u₀ t x = 0)
    (hf' : Ev (∀ t x, x ∈ ki → w.shrink.F u t x = 0)) :
    Ev (ArmorI θ w u P) := by
  have hp := ha.zephyr.choose_spec.2.one
  obtain ⟨γ, g⟩ := h.eventually_ready.exists
  have m := hm.postAuxI le_rfl hp g
  have q : Ev (w.shrink.Armored u ki shopI) := h.armored g m
    ((hm'.and (h.ready g)).mono fun x => x.1.postAuxI le_rfl hp x.2)
    PanelAPI.acceptsI.tight ha.stable fun _ _ => m.coldI hθ ha _
  have hd := h.season.damped ha.damped
    (felt fun x _ => h.env.thin x) (felt h.cooling.value)
    (Or.inr (felt (b := W.sub) fun x hx => Thin.of_eq (by
      filter_upwards [hm', hf', q, hx] with _ a b c d
      exact ((a.clear le_rfl c b).1 _ _ d).trans ((hm.clear le_rfl ha.stable hf).1 _ _ d).symm)))
  have := hθ.oddS.pos
  filter_upwards [hd, h.zephyr (by positivity) ha.zephyr, q] with _ a b c
  exact ⟨a, b, c⟩

lemma Light.armorE {ξ₀ r} (h : Light W P (ke r) (e.expand ξ₀) u₀ u ξ)
    (hθ : θ.Valid) (ha : ArmorE θ e ξ₀ r u₀ P) (hm : HallE e ξ₀ r u₀ 1000000 P)
    (hm' : Ev (HallE e ξ r u 1000000 P))
    (hg : Ev (Guard θ e ξ r u P)) :
    Ev (ArmorE θ e ξ r u P) := by
  have hp := ha.guard.zephyr.choose_spec.2.one
  obtain ⟨γ, g⟩ := h.eventually_ready.exists
  have m := hm.postAuxE le_rfl hp g
  have tight := (PanelAPI.acceptsE
    (Icc_subset_Icc (by norm_num) (by norm_num) hm.studio.radius)).tight
  have q := h.armored g m
    ((hm'.and (h.ready g)).mono fun x => x.1.postAuxE le_rfl hp x.2)
    tight ha.stable fun _ _ => m.coldE hθ ha _
  exact (hg.and q).mono fun x => ⟨x.1, x.2⟩

end
end

/-! ## Night -/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control
open Cal (Env)
open Port.Control.Base (show0)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

lemma hallI [Cusp.Engine] {θ : Turf} {τ : Take θ} (h : τ.On) : HallI τ.setup τ.u 1000000 τ.P :=
  ⟨h.studio.setup.of_le le_top,
   ⟨iso_cd h.sound (j := 1000000) (by unfold Turf.sound; upar at h.valid.tower), fun t => h.per t (mem_univ _)⟩,
   h.periodic.u, h.studio.good, h.studio.out⟩

lemma hallE {e ξ r v P n} (h : StudioE e ξ r v ⊤ P) (period : Function.Periodic v P)
    (iso : (Ground.Iso n univ).mem v) (per : v.Per univ) (hn : 1000000 < n) :
    HallE e ξ r v 1000000 P :=
  ⟨⟨h.setup.of_le le_top, h.valid, h.radius, h.good, h.rim, h.edge⟩,
   ⟨iso_cd iso hn, fun t => per t (mem_univ _)⟩, period⟩

lemma solve [Cusp.Engine] {θ : Turf} {τ : Take θ} (h : τ.On) (hk : τ.k = 0) :
    ∀ t x, x ∈ ki → τ.setup.shrink.F τ.u t x = 0 := by
  rw [← h.shrink]
  intro t x hx
  simpa [Take.F, hk, He.Damp.op] using h.eqn t hx

section
variable [Base] [Ray.Layout] [Keys] [Requested] [Album.Base] {e : Env}

lemma trickle [Tracks] [Album.Film] [Album.Media]
    (he : Requested.valid e) {p : Hy (Cue e)} (hp : ‖p‖ ≲ 1) :
    ((Album.guide e).fn p).xi - (show0 e).xi ≺₀g[pulse.sub, slotsGauge] 1 := by
  have q : (Album.Base.zero e).xi = (show0 e).xi := congrArg Run.xi (Album.good he).base
  obtain ⟨s, a, b⟩ := ((Album.pictures he).real p hp).xi
  refine ⟨‖pulse.σ‖ * s, a.mono fun t => ?_, ?_⟩
  · simpa [Album.guide, q] using slotsGauge_valid.smul pulse.σ t
  · ugrow [b, pulse.σ_sub, pulse.a_sub]

end

lemma pitch_hi {θ : Turf} (h : θ.Valid) : 1000000 < θ.pitch := by
  unfold Turf.pitch Turf.sound Turf.cash
  upar at h.tower

lemma solve_at [Cusp.Engine] {θ : Turf} {τ : Take θ} (h : τ.On) (hk : τ.k = 0)
    {w u} (e : τ.setup = w) (f : τ.u = u) :
    ∀ t x, x ∈ ki → w.shrink.F u t x = 0 := e ▸ f ▸ solve h hk

lemma band_facts [Cusp.Engine] {θ : Turf} {τ : Take θ} {b : Band θ}
    (h : (b.take τ).On) (hk : τ.k = 0) :
    HallI τ.setup b.u 1000000 τ.P ∧
      ∀ t x, x ∈ ki → τ.setup.shrink.F b.u t x = 0 :=
  ⟨hallI h, solve_at h hk rfl rfl⟩

section
variable [Base] [Ray.Layout] [Keys] [Requested] [Cusp.Engine] [Album.Base]
  [Cal.SiteCore] [Cal.SiteData] [Stage] [Tracks]
  [RenderBaseAPI] [StoryAPI] [LatchAPI]
  [Piano] [CutD] [FixM] [FixM.API]
  [StabilityAPI] [LowStabilityAPI] [GridAPI] [RobustAPI] [ClipAPI]
    [Wiring.API] [Reduced.ReducedAPI] [PanelAPI] [WindAPI]

lemma vest [Vespers] [BarrierAPI] [ThermostatAPI] [Gear.ZephyrAPI]
    {e : Env} (he : Requested.valid e) {p : Hy (Cue e)} (hp : Ev (‖p‖ < 4.5)) :
    Ev (ArmorI e.θ (show0 e).setup (fixed p) (show0 e).P) := by
  have d := deck he
  have h := d.duet.play
  have a := (Vespers.noon he hp).light h
  rw [h.shrink] at a
  have h' := ((FixM.fixed he).on _ hp).mono fun b => band_facts b d.cues.k
  exact a.armorI h.valid d.duet.shielded.west (hallI h)
    (h'.mono fun x => x.1) (solve h d.cues.k) (h'.mono fun x => x.2)

open Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Ray.Layout
variable [Vespers] [BarrierAPI] [ThermostatAPI] [Gear.ZephyrAPI]
  [Next.East] [Next.East.API] [Album.Media] [Album.Film]
  [Ground.RegAPI] [ParaExtraAPI] [ParaPhysAPI]

theorem night : Night where
  east {e} he p hp := by
    let a : Hy (Album e.θ) := (Door.frame e).fn p
    have d := (deck he).duet
    have r := d.union
    have P := one_pos.trans_le d.play.one
    have hi := pitch_hi d.play.valid
    have hi' : 1000000 < Next.East.order e.θ := lt_of_lt_of_le hi (Nat.le_add_right ..)
    have l := Next.East.passage he
    have pass := l.passport p hp
    have gr : Gyre pulse (show0 e).P reachOrder (show0 e).v :=
      (Gyre.reference (le_trans (by decide) hi.le) P r.period r.per r.iso).of_le
        (le_trans (by decide) hi.le) (by decide)
    have gr' : Gyre pulse (show0 e).P reachOrder a.v :=
      Gyre.of_le ⟨P, le_trans (by decide) hi'.le, pass.mono fun x => x.periodic,
        pass.mono fun x => x.per, l.poly p hp⟩ (le_trans (by decide) hi'.le) (by decide)
    have wake : WakeE pulse (show0 e).P (show0 e).cap (show0 e).v a.v :=
      ⟨⟨gr, gr'⟩, r.studio.radius,
        fun _ _ _ _ => thin_haze ((Next.East.scope he).haze p hp) gr.base.cd⟩
    have w := wake.full PanelAPI.forBand r.canon (pass.mono fun x => x.canon)
    refine ⟨fun z _ => w.dawn.one (w.dawn.cloudless z), ?_, ?_⟩
    · have small := (FixM.API.tilt he).lt p (hp.mono fun x => x.trans (by norm_num))
      have lamp := w.light (ξ := a.xi) r.studio
        (trickle he (p := (CutD.tilt e).fn p) (by ugrow [small]))
      exact lamp.armorE d.play.valid d.shielded.east (hallE r.studio r.period r.iso r.per hi)
        (pass.mono fun x => hallE x.studio x.periodic x.iso x.per hi')
        (pass.mono fun x => x.guard)
    · exact (vest he (hp.mono fun x => x.trans (by norm_num))).mono fun h _ => h

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Solar.night

/-! ## Day -/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control
open Cal (Env)
open Port.Control.Base (show0)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix
open Branching.Gear SmoothBranching.Gear Branching.Ground SmoothBranching.Ground Almanac

lemma Thin.comp_bounded {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {x y : Hy E} {f : E → F} [ProperSpace E] (h : Thin b x y) (cd : ContDiff ℝ ∞ f)
    (rate : ∀ z : Hy E, Thin b z y → ‖fderiv ℝ f z‖ ≲[b] 1) :
    Thin b (f x) (f y) := by
  have mean (x y : E) : ∃ z, ‖z - y‖ ≤ ‖x - y‖ ∧
      ‖f x - f y‖ ≤ ‖fderiv ℝ f z‖ * ‖x - y‖ := by
    have hx : x ∈ Metric.closedBall y ‖x - y‖ := by simp [Metric.mem_closedBall, dist_eq_norm]
    obtain ⟨z, hz, hi⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨_, hx⟩
      (cd.continuous_fderiv (by decide)).norm.continuousOn
    exact ⟨z, by simpa [Metric.mem_closedBall, dist_eq_norm] using hz,
      (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
        (fun _ _ => cd.differentiable (by decide) _) (fun _ ht => hi ht)
        (Metric.mem_closedBall_self (norm_nonneg _)) hx⟩
  let z : Hy E := (mean x y).choose
  have e : Ev (‖z - y‖ ≤ ‖x - y‖) := .of_forall (mean x y).choose_spec.1
  have q := rate z (by unfold Thin; ugrow [e, h.small])
  have g : Ev (‖f x - f y‖ ≤ ‖fderiv ℝ f z‖ * ‖x - y‖) :=
    .of_forall (mean x y).choose_spec.2
  unfold Thin
  ugrow [q, g, h.small]

lemma Thin.lin {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] {b : Budget}
    {x y : Hy (E × WJ.Jet2 (I → ℝ))} {f : WJ.Form E I}
    (h : Thin b x y) (r : f.Regular) (hp : ‖y‖ ≲[b] 1) (hg : ‖(y.1, y.2.1.1)‖ ≲ 1) :
    Thin b (f.lin x) (f.lin y) := by
  refine h.comp_bounded r.cd_lin fun z hz => (r.jet_lin ?_ ?_).fderiv.val
  · have e : Ev (‖z‖ - ‖y‖ ≤ ‖z - y‖) := .of_forall (norm_sub_norm_le ..)
    ugrow [hz.small, hp, e]
  · have d := (hz.fst.prodMk hz.snd.fst.fst).small.strict
    have e : Ev (‖(z.1, z.2.1.1)‖ - ‖(y.1, y.2.1.1)‖ ≤ ‖(z.1, z.2.1.1) - (y.1, y.2.1.1)‖) :=
      .of_forall (norm_sub_norm_le ..)
    ugrow [d, hg, e]

section
variable {W : Scale} {P : ℝ} {K : Set (V 3)} {s : Scene}
  {u₀ : SkyField} {u v : Hy SkyField}

lemma prism (γ : ℕ) (s : Scene) (u : SkyField) (x : V 4) :
    clippedBulb γ s u x = (clip γ).form.lin (((clip γ).env s u).uncurry x, WJ.j2 u.uncurry x) := by
  simp [clippedBulb, Ground.uncurry, Doctrine.lc, Doctrine.state, Ground.j2, Ground.j1, WJ.j2, WJ.j1]

lemma bound_pair {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {b : Budget}
    {x : Hy E} {y : Hy F} (hx : ‖x‖ ≲[b] 1) (hy : ‖y‖ ≲[b] 1) : ‖(x, y)‖ ≲[b] 1 := by
  simp only [Prod.norm_def]
  have e : Ev (max ‖x‖ ‖y‖ ≤ ‖x‖ + ‖y‖) :=
    .of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
  have n : Ev (0 ≤ max ‖x‖ ‖y‖) := .of_forall (le_max_of_le_left (norm_nonneg _))
  ugrow [hx, hy, e, n]

lemma Dimmed.flicker [ClipAPI] [Wiring.API] (d : Dimmed W P reachOrder u v)
    (h : Light W P K s u₀ u s.xi) (γ : ℕ) (x : Hy (V 4)) :
    Thin W.poly (clippedBulb γ s v x) (clippedBulb γ s u x) := by
  have e := d.clipped h.toRise γ
  simp only [prism]
  refine ((e.thin x).prodMk (d.two x)).lin (ClipAPI.regular γ) ?_ ?_
  · exact bound_pair (W.poly.of_bound (e.bound₀ x)) (d.start.two x)
  · exact Budget.bound_base.mp (bound_pair (Budget.bound_base.mpr (e.bound₀ x))
      (Budget.bound_base.mpr (h.finite x)))

variable [ClipAPI] [Wiring.API]

omit [Wiring.API] in
lemma tidy {γ} (h : Light W P ki s u₀ u s.xi) (a : Ready γ ki u₀)
    {x : Hy (V 4)} (hx : Ev (x ∈ westZone)) :
    Ev (clippedBulb γ s u x = bulb s u x) := by
  filter_upwards [h.ready a, h.match_actual a, hx] with i b c hx
  exact c.lc (b _ _ ((show rad (sp x) < 0.133 from hx).le))

lemma Dimmed.sunny {w nodes}
    (d : Dimmed W P reachOrder u v)
    (h : Light W P ki w.shrink u₀ u w.shrink.xi)
    (g : Light W P ki w.shrink u₀ v w.shrink.xi)
    (s : SunnyI W P w nodes u₀ u) :
    SunnyI W P w nodes u₀ v where
  fresh := d.fresh s.fresh
  local_at p hp := by
    obtain ⟨γ, a⟩ := h.eventually_ready.exists
    exact (s.local_at p hp).transfer fun x _ hx =>
      ⟨hx, ((d.flicker h γ x).restore (tidy g a hx) (tidy h a hx)).small⟩
end

variable [Cusp.Engine] [Climate]
  {θ : Turf} {r : Rack} {τ : Take θ} {s : Hy (Take θ)} {u v : Hy SkyField}
  {nodes : Set (V 4)}

structure Deposit (r : Rack) (τ : Take θ) (nodes : Set (V 4)) (u : Hy SkyField) : Prop where
  tuned : τ.Tuned r
  noon : WakeFullI pulse τ.P τ.setup nodes τ.u u
  sun : SunnyI pulse τ.P τ.setup nodes τ.u u
  keep : TendsCOn 200000 uf (fun i => (@u i).uncurry) τ.u.uncurry r.keep

omit [Climate] in
lemma west_light (g : WakeFullI pulse τ.P τ.setup nodes τ.u u) (h : τ.On) :
    Light pulse τ.P ki τ.setup.shrink τ.u u τ.setup.shrink.xi :=
  g.light h.studio.setup h.studio.good

namespace Deposit

variable (g : Deposit r τ nodes u)
include g

lemma lamp : Light pulse τ.P ki τ.scene τ.u u τ.scene.xi := by
  rw [g.tuned.shrink]
  exact west_light g.noon g.tuned.toPlaying

lemma give [ClipAPI] [Wiring.API] (t : Trial pulse τ u s) :
    Deposit r τ nodes s.u := by
  have d := g.noon.actual.dimmed (t.per.mono fun x => x.2) (t.per.mono fun x => x.1) t.tiny
  have n := g.noon.dimmed d
  exact ⟨g.tuned, n, d.sunny (west_light g.noon g.tuned.toPlaying)
    (west_light n g.tuned.toPlaying) g.sun,
    fun z hz => d.tends (j := 200000) (by decide) (g.keep z hz)⟩

lemma localize (p : V 4) (hp : p ∈ txProd (Icc 0 τ.P) ki) :
    Giant.Local pulse p westZone (bulb τ.scene τ.u p).a (bulb τ.scene u) := by
  rw [g.tuned.shrink]
  exact g.sun.local_at p hp

lemma val (t : Hy ℝ) (x : Hy (V 3)) : ‖u t x‖ ≲ 1 := by
  simpa using g.lamp.finite (tx t x)

end Deposit

namespace Deposit

variable (g : Deposit r τ nodes s.u)
include g

lemma weather [ClimateAPI] (ht : Ev (s.tune r = 0)) :
    Gear.Weather θ τ.P τ.rates.κ τ.red τ.I r 0 s.I where
  warm := g.tuned.warm
  tends z hz := (g.keep z hz).post (Reduced.decode_cd contDiffAt_id)
  regular z hz := by
    obtain ⟨U, e, l⟩ := g.lamp.lite
    exact l.eventually_regular _ (e (show sp z ∈ disk from interior_subset (g.tuned.warm.laws.keep hz)))
  admit := ht.mono fun h => by
    obtain ⟨D, d, b, a, -⟩ := g.tuned.warm.admissible 0
    refine ⟨D, d, b, a, fun n hn => ?_⟩
    have h' : r.detune s.I n = 0 := congrFun h ⟨n, hn⟩
    simp [h', a rfl]

lemma hot [ClimateAPI] [ClipAPI] [Wiring.API] [Reduced.ReducedAPI]
    {γ} (a : Ready γ ki τ.u)
    (t : Trial pulse τ u s) (l : Ev (s.Live ⊤ ∧ s.tune r = 0)) :
    Hot pulse r τ γ s where
  fix := t.fix
  live := l.mono fun v => v.1
  ready := g.lamp.ready a
  iso := g.lamp.actual.poly
  values := g.val
  sensor := g.lamp.toWakeTrace.finite
  weather := g.weather (l.mono fun v => v.2)
  shock := by
    have h : ShockB pulse univ (clippedBulb γ τ.scene τ.u) (clippedBulb γ τ.scene s.u) :=
      g.lamp.shock_b a _
    change ShockB pulse univ (clippedBulb γ τ.scene τ.u) (clippedBulb γ s.scene s.u)
    exact shock_eq h (t.fix.mono fun v => by simp [v.2.1])
  core p hp hq := by
    change Giant.Local pulse p westZone (bulb τ.scene τ.u p).a (bulb s.scene s.u)
    exact (g.localize p ⟨hp, hq⟩).transfer fun _ _ hx =>
      ⟨hx, Thin.of_eq (t.fix.mono fun v => by rw [v.2.1])⟩
end Deposit

lemma Deposit.credit [ClipAPI] [Wiring.API] (g : Deposit r τ nodes u)
    {p : Hy Props} {γ : ℕ} (hg : Ev (p.γ = γ)) (slow : Props.Slow pulse.poly p)
    (rep : ∀ {s : Hy (Take θ)}, Trial pulse τ u s → Ev (s.Live ⊤ ∧ s.tune r = 0) →
      Report pulse.poly p s) :
    Credit pulse τ u r p where
  slow := slow
  studio t := by
    filter_upwards [t.fix, (g.give t).lamp.cooling.studioI g.tuned.studio]
      with i f a
    rw [f.1, f.2.1, f.2.2.1, f.2.2.2, ← g.tuned.off]
    exact a
  sensor t := (g.give t).lamp.toWakeTrace.finite
  values {s} t z x := by
    refine ⟨(g.give t).val _ _, ?_⟩
    have e : ‖(clip γ).env τ.scene s.u z x‖ ≲ 1 := by
      have b : ‖((clip γ).env τ.scene s.u).uncurry (tx z x)‖ ≲ 1 :=
        ((g.give t).lamp.clipped γ).symm.bound₀ _
      simpa using b
    have eq : Ev (‖(clip γ).env τ.scene s.u z x‖ = ‖(clip p.γ).env s.scene s.u z x‖) :=
      (hg.and t.fix).mono fun f => by rw [f.1, f.2.2.1]
    ugrow [eq, e]
  report := rep

lemma treasury [SolarAPI] [ClimateAPI] [ClipAPI] [Wiring.API] [Reduced.ReducedAPI]
    {M : Type} [NormedAddCommGroup M] {a : Hy (M → SkyField)}
    (h : ∀ p : Hy M, Ev (‖p‖ < 5.4) → Deposit r τ nodes (a p)) :
    ∃ q : Hy Props, ∀ p : Hy M, Ev (‖p‖ < 5.4) → Credit pulse τ (a p) r q := by
  let A : Hy (ℝ → Set (Take θ)) := fun δ =>
    {s | ∃ p, ‖p‖ < 5.4 ∧
      (s.P = τ.P ∧ s.scene = τ.scene ∧ s.damp = τ.damp ∧ s.k = 0) ∧
      (s.u.Per univ ∧ Function.Periodic s.u τ.P) ∧
      (Iso 500001 univ).ball (s.u - a p) δ ∧ s.Live ⊤ ∧ s.tune r = 0}
  have g := h 0 (.of_forall (by norm_num))
  obtain ⟨γ, hg⟩ := g.lamp.eventually_ready.exists
  obtain ⟨q, e, slow, _, _, give⟩ := SolarAPI.reports («ω» := pulse) g.tuned hg A (by
    intro δ s d m
    obtain ⟨p, v⟩ := ev_exists.mp m
    have t : Trial pulse τ (a p) s :=
      ⟨v.mono fun f => f.2.1, v.mono fun f => f.2.2.1, δ,
       v.mono fun f => f.2.2.2.1, d⟩
    exact ((h p (v.mono fun f => f.1)).give t).hot hg t (v.mono fun f => f.2.2.2.2))
  refine ⟨q, fun p hp => (h p hp).credit e slow fun {s} t l => ?_⟩
  obtain ⟨δ, b, d⟩ := t.tiny
  exact (give δ s d (by
    filter_upwards [hp, t.fix, t.per, b, l] with _ x y z i j
    exact ⟨p, x, y, z, i, j⟩)).2

open Optics Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray

variable [Base] [Layout] [Keys] [Requested]
  [Cal.SiteCore] [Cal.SiteData] [Stage] [Tracks]
  [RenderBaseAPI] [StoryAPI] [LatchAPI]
  [PaletteAPI] [PaletteGearAPI]
  [Album.Base] [Next.West] [Piano] [Piano.API] [Atlas] [Matins]
  [Phase.Theory] [Phase.RegularAPI] [Phase.RedAPI] [Next.ChamberAPI]
  [Booth] [BoothAPI] [Keys.Index] [SirenAPI]
  [SolarAPI] [ClimateAPI] [ClipAPI] [Wiring.API] [Reduced.ReducedAPI]

theorem day : Day where
  funds {e} he := by
    have h := (deck he).tuned (BoothAPI.keyed he)
    refine treasury (nodes := (Layout.fleet e).vertices)
      (a := fun p => ((Piano.arc e).fn p).u) fun p hp => ?_
    have b := Atlas.sunny he hp (Phase.RedAPI.glow he hp)
    refine ⟨h, Matins.noon he hp, b.change h.studio.setup (piano_west (Piano.good he) hp),
      fun z hz => ?_⟩
    have hi : 200000 ≤ e.θ.L := by upar at h.valid.tower
    exact ((SirenAPI.hearing he p hp).approach z hz).of_le (by exact_mod_cast hi)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Solar.day

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar
