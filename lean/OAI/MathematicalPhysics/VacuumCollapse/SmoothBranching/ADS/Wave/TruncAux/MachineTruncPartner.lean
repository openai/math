module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux.MachineTruncRays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOptic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticThrough
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteBridge

/-!
# Partner fields and station models

For a neighboring cell, contribution to the model field.
We move the through calculation inside the grid integral by
adjoint symmetry and Fubini. `Exchange` and the weak test comparison
are then consequences of pointwise formulas.

We then build up the model operators and their properties:
* moment and optical truncation in parallel (`ModelKind`);
* estimates including dipole gain and optics to zeroth order;
* lifting in joint parameters;
* motion, equivariance, and occupation reinflation;
* width retention to the same tiers in moment truncation.

The share calculus (`Link`, extended version of `Trunc.Shares`)
is assumed here; proved separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

open Pack
open scoped ComplexConjugate

variable [Request] [Design] [Block] [Loom] [Through]

class Link : Prop where
  api : Trunc.Shares
  good (τ u v : K) {p : ℝ} (hp : 0 < p) {Z : Trio} (hz : RegularZ p Z Set.univ) :
    (Z.share τ u v).Good p
  pair (τ u v : K) {p : ℝ} (hp : 0 < p) {Y Z : Trio}
      (hy : RegularZ p Y Set.univ) (hz : RegularZ p Z Set.univ) :
    Y.pair (Z.share τ u v) = Z.pair (Y.share (-τ) v u)
  joint (τ u v : K) {P R : Type} [Reps P R] {U : Set P} {Z : P → Trio}
      {p : ℝ} (hp : 0 < p)
      (hz : ∀ t ∈ U, RegularZ p (Z t) Set.univ) (lz : Trio.Joint Z U) :
    Trio.Joint (fun t => (Z t).share τ u v) U

-- This proof-internal module uses a common bundle of lower-level APIs.

set_option linter.unusedSectionVars false

variable [Link]
variable [ElemTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
variable [KmanTheory] [KBridgeTheory] [KPolarAPI]
variable [MomentTheory] [TubeTheory] [FitTheory]

section Share
variable {P R : Type} [Reps P R]
variable {p : ℝ} {X : Sheaf}

theorem share_integral (τ u v : K) (hp : 0 < p) {μ : MeasureZ P} [μ.Finite]
    {Y : P → Trio} (ly : Trio.Joint Y μ.set)
    (hy : ∀ t ∈ μ.set, RegularZ p (Y t) Set.univ) :
    (Trio.integral μ Y).share τ u v = Trio.integral μ (fun t => (Y t).share τ u v) := by
  have ls := Link.joint τ u v hp hy ly
  have ry := Trio.reg_integral ly hy
  apply (Link.good τ u v hp ry).detect
    (Trio.good_integral ls (fun t h => Link.good τ u v hp (hy t h)))
  intro Z rz
  rw [Trio.pair_integral rz.lifts ls, Link.pair τ u v hp rz.reg ry, Trio.pair_comm,
    Trio.pair_integral (Link.good _ _ _ hp rz.reg).lifts ly]
  exact integralZ_congr' fun t h => by rw [Link.pair τ u v hp rz.reg (hy t h), Trio.pair_comm]

theorem share_smul (τ u v a : K) (hp : 0 < p) {Y : Trio} (ry : RegularZ p Y Set.univ) :
    (a • Y).share τ u v = a • Y.share τ u v := by
  have rs : RegularZ p (a • Y) _ := (RegularZ.const a).smul ry
  apply (Link.good τ u v hp rs).detect ((Link.good τ u v hp ry).smul a)
  intro Z rz
  rw [Link.pair τ u v hp rz.reg rs, Trio.smul_pair, Trio.pair_smul, Link.pair τ u v hp rz.reg ry]

theorem packet_reg (hx : X.Plain) (w : Word) :
    RegularZ 100 (ray (X w) (X w)) Set.univ :=
  (ray_reg (by norm_num) (hx.band w) (hx.band w)).weaken (by norm_num)

theorem weight_reg (l : K) (hx : X.Plain) (w : Word) :
    RegularZ 100 (weight l X X w) Set.univ :=
  (RegularZ.const _).smul (packet_reg hx w)

theorem share_bud (τ u v l : K) (hx : X.Plain) :
    (budTrio l X).share τ u v =
      Trio.integral readZ (fun w => (weight l X X w).share τ u v) := by
  rw [bud_eq, moments_read l hx hx,
    share_integral τ u v (by norm_num) (weight_lifts' l hx hx)
      (fun w _ => weight_reg l hx w)]

theorem share_grid (τ u v l : K) (hx : X.Plain) :
    (budTrio l X).share τ u v =
      Trio.integral gridZ (fun w => l ^ satDeg w • (ray (X w) (X w)).share τ u v) := by
  have e (w : Word) : l ^ satDeg w • (ray (X w) (X w)).share τ u v =
      (weight l X X w).share τ u v :=
    (share_smul τ u v _ (by norm_num) (packet_reg hx w)).symm
  simp_rw [e]
  rw [share_bud τ u v l hx]
  symm
  funext n
  apply gridZ_eq_readZ
  · have j := Link.joint τ u v (by norm_num) (fun w _ => weight_reg l hx w) (weight_lifts l hx hx)
    zmove [j]
    zside
  · intro w _
    contrapose!
    intro hw
    rw [weight_crop l hx hx hw, Link.api.zero]
    rfl

theorem exchange : Trunc.Exchange where
  time τ l X hx n := by
    have h := congrArg (fun Y : Trio => Y.second n) (share_grid τ 1 0 l hx)
    simpa [crossTime, Trio.integral_second, Trio.share] using! h
  impact τ l X hx n j := by
    have h := congrArg (fun Y : Trio => Y.third n j) (share_grid τ 1 0 l hx)
    simpa [crossImpact, Trio.integral_third, Trio.share, integralZ_apply] using! h

/- Sharper dipole estimates by linear scaling. -/

theorem share_linear (τ u v a : K) (Z : Trio) :
    Z.share τ (a*u) (a*v) - Z.share τ 0 0 =
      a • (Z.share τ u v - Z.share τ 0 0) := by
  apply Trio.ext <;> simp [Trio.share, mul_smul]

theorem price_share_tail {τ u v : K} {d a : ℝ}
    (hp : 0 < p) {Z : Trio} (hz : Z.Good p)
    (hu : Price d (u / K.sin τ)) (hv : Price d (v / K.sin τ)) (hτ : K.sin τ ≠ 0)
    (pz : Price a Z) :
    Price (d + (a - 1000*p)) (Z.share τ u v - Z.share τ 0 0) := by
  conv => rhs; lhs; rw [← mul_div_cancel₀ u (mon_pos d).ne', ← mul_div_cancel₀ v (mon_pos d).ne']
  rw [share_linear]
  apply (Price.mon d).smul
  refine Price.sub (Link.api.price hp hz ?_ ?_ hτ pz) (Link.api.price hp hz ?_ ?_ hτ pz)
  · rw [div_right_comm]
    exact (hu.div (ExactPrice.mon d).low).mono (by simp)
  · rw [div_right_comm]
    exact (hv.div (ExactPrice.mon d).low).mono (by simp)
  all_goals simp

end Share

variable [InstallTheory] [OpticTheory] [OpticThroughTheory]
variable {P R : Type} [Reps P R] {s : Set P}
variable {X : Sheaf}

/-! ## The retained optical term -/

def bulb (q q' v l : K) (X : Sheaf) (w : Word) (n : KS2) : K :=
  l ^ satDeg w * (crossOpt q q' v (X w) (X w) n).re

theorem bulb_joint {q q' v l : P → K} {X : P → Sheaf} {w : P → Word}
    (hv : ∀ t ∈ s, 0 < v t) (hx : ∀ t ∈ s, (X t).Plain)
    (hw : ∀ t ∈ s, IntWord (w t))
    (lq : LiftsOn q s) (lq' : LiftsOn q' s) (lv : LiftsOn v s)
    (ll : LiftsOn l s) (lx : Sheaf.Joint X s) (lw : LiftsOn w s) :
    LiftPacket (fun t => bulb (q t) (q' t) (v t) (l t) (X t) (w t)) s := by
  have b := fun t h => ((hx t h).band (w t)).band
  have lp := liftsOn_pow_satDeg.comp (ll.pair lw) (fun t ht => hw t ht)
  have lc := lifts_crossOpt b b (lx.atWord lw hw) (lx.atWord lw hw) hv lq lq' lv
  exact (lp.comp (f := Prod.fst) (by zmove) (fun _ h => h)).mul lc.re

section
variable (q q' : K) {v : K} (hv : 0 < v) (l : K) (hx : X.Plain)
include hv

theorem optic_scale {x : Rad} (h : RadNice x) (a : K) (n : KS2) :
    crossOpt q q' v (a • x) (a • x) n = (a^2) • crossOpt q q' v x x n := by
  have i := InstallTheory.install q' hv
  have s := i.soft h.ess.softZ
  have s' := i.soft (h.smulK a).ess.softZ
  rw [i.lin.smulK h.ess.softZ] at s'
  unfold crossOpt
  rw [i.lin.smulK h.ess.softZ, (optic_lin s' _).smulK s, (optic_anti s _).smulK s,
    smul_comm v a, smul_comm v a, sq, mul_smul]

theorem optic_zero (n : KS2) :
    crossOpt q q' v 0 0 n = 0 := by
  simpa using optic_scale q q' hv RadNice.zero 0 n

include hx

theorem bulb_lifts :
    LiftPacket (bulb q q' v l X) {w | IntWord w} :=
  bulb_joint (fun _ _ => hv) (fun _ _ => hx) (fun _ h => h)
    (.const q) (.const q') (.const v) (.const l) hx.lifts.joint (by zmove)

theorem bulb_read :
    LiftPacket (bulb q q' v l X) readZ.set :=
  (bulb_lifts q q' hv l hx).mono fun _ h => int_readZ h

theorem bulb_even (flip : ∀ w, rflip (X w) = X w) (w : Word) :
    EvenZ 100 (bulb q q' v l X w) := by
  have h := hx.band w
  refine ⟨fun n => ?_, ?_⟩
  · unfold bulb
    rw [crossOpt_even h.ess h.ess (flip w) (flip w) hv]
  · exact (RegularZ.const _).mul
      (((regular_crossOpt (by norm_num) h.band h.band hv q q').weaken (by norm_num)).re)

theorem optic_read (n : KS2) :
    opticField q q' v l X n = ∫ᶻ w, bulb q q' v l X w n ∂readZ := by
  rw [← gridZ_eq_readZ]
  · rw [opticField, ← integralZ_const_mul]
    exact integralZ_congr' fun w _ => by simp [bulb, crossOpt, mul_left_comm]
  · zmove [bulb_lifts q q' hv l hx]
    zside
  · intro w _ ne
    apply hx.short
    intro e
    apply ne
    rw [bulb, e, optic_zero q q' hv]
    simp

theorem optic_inflate (z : K) :
    opticField q q' v 1 (X.inflate z) = opticField q q' v (z^2) X := by
  funext n
  rw [optic_read q q' hv _ (hx.inflate z), optic_read q q' hv _ hx]
  refine integralZ_congr' fun w _ => ?_
  rw [bulb, bulb, Sheaf.inflate, optic_scale q q' hv (hx.band w).nice]
  simp [pow_right_comm]

end

theorem optic_joint {q q' v l : P → K} {X : P → Sheaf}
    (hv : ∀ t ∈ s, 0 < v t) (hx : ∀ t ∈ s, (X t).Plain)
    (lq : LiftsOn q s) (lq' : LiftsOn q' s) (lv : LiftsOn v s)
    (ll : LiftsOn l s) (lx : Sheaf.Joint X s) :
    LiftPacket (fun t => opticField (q t) (q' t) (v t) (l t) (X t)) s := by
  suffices LiftPacket (fun t n => ∫ᶻ w, bulb (q t) (q' t) (v t) (l t) (X t) w n ∂readZ) s from
    this.congr fun t h => (optic_read _ _ (hv _ h) _ (hx _ h) _).symm
  have b : LiftPacket
      (fun p : P × Word => bulb (q p.1) (q' p.1) (v p.1) (l p.1) (X p.1) p.2)
      (s ×ˢ readZ.set) :=
    bulb_joint (fun p h => hv _ h.1) (fun p h => hx _ h.1) (fun p h => int_readZ h.2)
      (by zmove [lq]; zside) (by zmove [lq']; zside)
      (by zmove [lv]; zside) (by zmove [ll]; zside)
      (lx.compJ (by zmove) (fun p h => h.1)) (by zmove)
  unfold LiftPacket
  apply GenericAPI.FubiniTheory.integralZ_finite
  zmove [b]
  zside

theorem optic_arc (q q' : K) {v : K} (hv : 0 < v) (hx : X.Plain)
    {l : K → K} (al : Arc l) :
    Arc (fun t => opticField q q' v (l t) X) := by
  intro n
  change Arc (fun t => opticField q q' v (l t) X n)
  simp_rw [optic_read q q' hv _ hx]
  apply arc_integralZ_finite
  · intro w _
    exact (al.pow (satDeg w)).mul (.const _)
  · intro t _
    zmove [bulb_read q q' hv (l t) hx]; zside

theorem optic_diff {q q' v l : K} {p V : ℝ}
    (hx : X.Plain) (hp : 0 < p) (hv : Narrow (10^17*p) V v) (hq : Across p q q')
    (small : ∀ w, RadSmall p (X w)) (flip : ∀ w, rflip (X w) = X w)
    (pl : Price (-p) l) :
    Price (V - 10^8*p)
      (opticField q q' v l X - ((budTrio l X).share (q-q') 0 0).first) := by
  intro n
  rw [Pi.sub_apply, optic_read q q' hv.pos l hx, share_bud _ _ _ _ hx,
    Trio.integral_first, ← integralZ_sub]
  refine price_read ?_ (fun w _ => ?_)
  · have j := Link.joint (q-q') 0 0 (by norm_num) (fun w _ => weight_reg l hx w)
      (weight_lifts' l hx hx)
    unfold Trio.first
    zmove [bulb_read q q' hv.pos l hx, j]
    all_goals zside
  · have h := (hx.band w).nice
    have e : ∀ n, mρ (X w) (X w) (-n) = mρ (X w) (X w) n := by
      intro n
      rw [← (m_transport h h).ρ_rflip, flip]
    have b := low_pow (satDeg_le w) (neg_nonpos.mpr hp.le) pl
    push_cast at b
    have c := (crossOpt_through hp hv hq (small w) (small w) e n).re
    rw [KC.sub_re, crossVal, KC.mk_re] at c
    rw [weight, share_smul _ _ _ _ (by norm_num) (packet_reg hx w)]
    simp only [Trio.share, Trio.smul_first, Trio.mk_first, zero_smul, add_zero,
      Pi.smul_apply, smul_eq_mul, bulb, ← mul_sub]
    exact (b.mul c).mono (by linarith)

/-! ## A packet at a time -/

def fitLens (opt : Bool) (f : KS2 → K) (Y : Trio) : Trio :=
  if opt then Trio.mk f Y.second Y.third else Y

def lantern (opt : Bool) (q q' u v : K) (x : Rad) : Trio :=
  fitLens opt (fun n => (crossOpt q q' v x x n).re) ((ray x x).share (q-q') u v)

theorem fit_good {p : ℝ} {f : KS2 → K} {Y : Trio}
    (opt : Bool) (hf : EvenZ p f) (hy : Y.Good p) :
    (fitLens opt f Y).Good p := by
  cases opt
  · exact hy
  · exact ⟨hf, hy.second, hy.odd, hy.third⟩

theorem fit_joint {f : P → KS2 → K} {Y : P → Trio}
    (opt : Bool) (lf : LiftPacket f s) (ly : Trio.Joint Y s) :
    Trio.Joint (fun t => fitLens opt (f t) (Y t)) s := by
  cases opt
  · exact ly
  · exact lf.pair ly.snd

theorem shared_weight_joint (τ u v l : K) (hx : X.Plain) :
    Trio.Joint (fun w => (weight l X X w).share τ u v) readZ.set :=
  Link.joint τ u v (by norm_num) (fun w _ => weight_reg l hx w) (weight_lifts' l hx hx)

theorem bulb_one (q q' v : K) (X : Sheaf) (w : Word) :
    bulb q q' v 1 X w = (fun n => (crossOpt q q' v (X w) (X w) n).re) :=
  funext fun n => by simp [bulb]

section
variable (opt : Bool) (q q' u : K) {v : K} (hv : 0 < v) (hx : X.Plain)
include hv hx

theorem lanterns (l : K) :
    fitLens opt (opticField q q' v l X) ((budTrio l X).share (q-q') u v) =
    Trio.integral readZ (fun w =>
      fitLens opt (bulb q q' v l X w) ((weight l X X w).share (q-q') u v)) := by
  rw [share_bud _ _ _ _ hx]
  cases opt
  · rfl
  · apply Trio.ext
    · funext n
      rw [Trio.integral_first]
      exact optic_read q q' hv l hx n
    · funext n
      simp [fitLens, Trio.integral_second]
    · funext n
      simp [fitLens, Trio.integral_third]

theorem lanterns_good (l : K) (flip : ∀ w, rflip (X w) = X w) :
    (fitLens opt (opticField q q' v l X) ((budTrio l X).share (q-q') u v)).Good 100 := by
  rw [lanterns _ _ _ _ hv hx]
  apply Trio.good_integral
    (fit_joint opt (bulb_read q q' hv l hx) (shared_weight_joint _ u v l hx))
  intro w _
  exact fit_good opt (bulb_even q q' hv l hx flip w) (Link.good _ _ _ (by norm_num)
    (weight_reg l hx w))

theorem lanterns_one :
    fitLens opt (opticField q q' v 1 X) ((budTrio 1 X).share (q-q') u v) =
    Trio.integral readZ (fun w => lantern opt q q' u v (X w)) := by
  rw [lanterns _ _ _ _ hv hx]
  simp [lantern, bulb_one, weight]

theorem lantern_joint :
    Trio.Joint (fun w => lantern opt q q' u v (X w)) readZ.set := by
  simpa [lantern, bulb_one, weight] using
    fit_joint opt (bulb_read q q' hv 1 hx) (shared_weight_joint (q-q') u v 1 hx)

theorem lantern_good (flip : ∀ w, rflip (X w) = X w) (w : Word) :
    (lantern opt q q' u v (X w)).Good 100 := by
  have e := bulb_even q q' hv 1 hx flip w
  rw [bulb_one] at e
  exact fit_good opt e (Link.good _ _ _ (by norm_num) (packet_reg hx w))

end

/-! ## Matching the complex through expressions in the weak estimate -/

theorem im_zero {z : KC} (h : conj z = z) : z.im = 0 := by
  have e := congrArg KC.im h
  rw [KC.conj_im] at e
  linarith

theorem diag_rho {y : Rad} (hy : RadNice y) :
    (fun n => (mρ y y n).im) = (0 : Trio).first :=
  funext fun n => im_zero (congrFun (dens_laws.star_eq hy hy) n)

theorem cross_first (τ v : K) {y : Rad} (hy : RadNice y) :
    c₁ ((ray y y).share τ 1 v) = crossVal τ y y + v • crossAdj τ y y := by
  have t : (fun n => (mTime y y n).im) = (0 : Trio).second :=
    funext fun n => im_zero (congrFun (time_laws.star_eq hy hy) n)
  have j : (fun n i => (mImpact y y n i).im) = (0 : Trio).third :=
    funext fun n => funext fun i => im_zero (congrFun (congrFun (impact_laws.star_eq hy hy) n) i)
  funext n
  change (((_ : Trio).first n : K) : KC) = _
  rw [Pi.add_apply, Pi.smul_apply, crossVal, crossAdj, diag_rho hy, t, j]
  apply KC.ext
  · simp
    rfl
  · simp
    exact (congrArg (fun z : Trio => z.first n) (Link.api.zero τ 1 v)).symm

theorem cross_second (τ v : K) {y : Rad} (hy : RadNice y) :
    c₂ ((ray y y).share τ 1 v) = crossTime τ y y := by
  funext n
  change (((_ : Trio).second n : K) : KC) = _
  rw [Trio.share, one_smul, crossTime, diag_rho hy]
  apply KC.ext
  · simp; rfl
  · have h := congrArg (fun z : Trio => z.second n) (Link.api.zero τ 1 v)
    simpa [Trio.share] using h.symm

theorem cross_third (τ v : K) {y : Rad} (hy : RadNice y) :
    c₃ ((ray y y).share τ 1 v) = crossImpact τ y y := by
  funext n i
  change (((_ : Trio).third n i : K) : KC) = _
  rw [Trio.share, crossImpact, diag_rho hy]
  apply KC.ext
  · simp; rfl
  · have h := congrArg (fun z : Trio => z.third n i) (Link.api.zero τ 1 v)
    simpa [Trio.share] using h.symm

theorem lantern_op (opt : Bool) (q q' u : K) {v : K} (hv : 0 < v)
    {x y : Rad} (hx : RadNice x) (hy : RadBand 10 y) :
    (lantern opt q q' u v y).applyRad x =
      mADens (if opt then crossOpt q q' v y y
          else crossVal (q-q') y y + v • crossAdj (q-q') y y) x +
        u • (mATime (crossTime (q-q') y y) x + mAImpact (crossImpact (q-q') y y) x) := by
  have g := Link.good (q-q') 1 v (by norm_num) (ray_reg (by norm_num) hy hy)
  rw [← cross_second _ v hy.nice, ← cross_third _ v hy.nice, ← cross_first _ v hy.nice,
    smul_add, ← (time_laws.weight_lin hx).smulK (s₂ g), ← (impact_laws.weight_lin hx).smulK (s₃ g),
    ← map_smul, ← map_smul, apply_eq, ← add_assoc]
  congr 1
  · congr 1
    · congr 1
      cases opt
      · rfl
      · funext n
        change ((crossOpt q q' v y y n).re : KC) = crossOpt q q' v y y n
        apply KC.ext
        · simp
        · simp
          exact (im_zero (crossOpt_conj hy.ess.softZ hy.ess.softZ hv q q' n)).symm
    · congr 1
      cases opt <;> simp only [lantern, Trio.share, one_smul] <;> rfl
  · congr 1
    cases opt <;> simp only [lantern, Trio.share, one_smul] <;> rfl

/-! ## Context of a truncated boat -/

variable [SingleTheory] [SiteTheory]
variable {pl : Tray} {e : Bool} {p : ℝ}

def Edge (v : Boat) (i j : Site) : Prop :=
  i ≠ j ∧ v.grid.u i ≠ 0 ∧ v.grid.u j ≠ 0

structure Setting (v : Boat) (l : Dose) : Prop where
  cabin : v.Cabin
  matched : ∃ pl e, Bank.MatchGrid v.grid pl e 1.1 v.x
  reg : v.grid.Reg (c 112)
  speed : Price (-(c 112 : ℝ)) v.speed
  lp : Price 0 l
  ll : Lifts l

section
variable {v : Boat} {l : Dose} {i j : Site}

theorem setting (h : v.Truncated l) : Setting v l := by
  obtain ⟨hc, _, _, _, ⟨p, rfl⟩ | ⟨d, ld⟩⟩ := h
  · exact ⟨hc, ⟨_, _, p.toMatchGrid.mono p.tier.2 ⟨by norm_num, le_rfl⟩⟩,
      p.reg, p.speed_price, fun _ => .one, .const _⟩
  · exact ⟨hc, ⟨_, _, d.matchGrid⟩, d.reg, d.speed_price,
      ld.price.mono (by positivity), ld.lifts⟩

theorem firm (m : Bank.MatchGrid v.grid pl e p v.x) (hi : v.grid.u i ≠ 0) :
    (pl i).Firm (e && decide (i = 0)) p :=
  ⟨m.tier, _, m.valid i hi, by cases e <;> simp⟩

theorem tight_bud (m : Bank.MatchGrid v.grid pl e p v.x) (l : Dose) (i : Site) :
    (budTrio (l i) (v.x i)).Good p := by
  by_cases hi : v.grid.u i = 0
  · rw [m.absent i hi, (SingleTheory.moments.zero _).1]
    exact .zero
  · exact SingleTheory.moments.tight (firm m hi) _ (m.tight.site i)

namespace Setting
variable (h : Setting v l)
include h

theorem plain : Bank.Plain v.x :=
  let ⟨_, _, m⟩ := h.matched
  m.plain

theorem bud (i : Site) : (budTrio (l i) (v.x i)).Good 1.1 :=
  let ⟨_, _, m⟩ := h.matched
  tight_bud m _ _

theorem cell (i : Site) : (v.x i).Plain := h.plain.site i

theorem flip (i : Site) (w : Word) : rflip (v.x i w) = v.x i w :=
  let ⟨_, _, m⟩ := h.matched
  (m.tight.site i).flip w

theorem pos (hi : v.grid.u i ≠ 0) : 0 < v.grid.u i :=
  (h.reg.nonneg i).lt_of_ne (Ne.symm hi)

theorem pu : Price (0.98 * Vv) v.grid.u := h.cabin.1

theorem px : Price (-2 * Jj) v.x := h.cabin.2.1

theorem across (ij : Edge v i j) : Across (2*Jj) (v.grid.q i) (v.grid.q j) := by
  have ⟨n, p⟩ := h.reg.apart ij.2.1 ij.2.2 ij.1
  unfold Across
  zprice [n, p]

theorem sin_ne (ij : Edge v i j) : (v.grid.q i - v.grid.q j).sin ≠ 0 :=
  (h.reg.apart ij.2.1 ij.2.2 ij.1).1

theorem small (i : Site) (w : Word) : RadSmall (10*Jj) (v.x i w) :=
  ⟨((h.cell i).band w).mono (by zprice []), (h.px i w).mono (by zprice [])⟩

theorem narrow (hi : v.grid.u i ≠ 0) : ∃ U, Narrow (0.98 * Vv) U (v.grid.u i) := by
  obtain ⟨_, u⟩ := exists_exact hi
  exact ⟨_, h.pos hi, u, u.price_iff.mp (h.pu i)⟩

theorem low (hi : v.grid.u i ≠ 0) : Low (c 112) (v.grid.u i) := by
  zprice [hi, h.reg.lower i]

theorem pb (i : Site) :
    Price (-4.1 * Jj) (budTrio (l i) (v.x i)) :=
  (SingleTheory.moments.price (h.cell i) le_rfl (h.lp i) (h.px i)).mono
    (by unfold Single.fee; zprice [])

theorem self_price (i : Site) :
    Price (-5 * Jj) (v.selfField l i) := by
  intro n
  have pm := SingleTheory.moments.mass_price (h.cell i) le_rfl (h.lp i) (h.px i)
  exact ⟨(h.cabin.2.2.neg.mono (by zprice [])).sub
    (((Price.log _).mul pm).mono (by unfold Single.fee; zprice [])), .zero, .zero⟩

end Setting
end

/-! ## Three models -/

/-- `none` optical; `some full` explicit. -/
abbrev ModelKind := Option Bool

def dip (m : ModelKind) (x : K) : K :=
  if m.getD true then x else 0

def part (m : ModelKind) (v : Boat) (l : Dose) : Site → Site → Trio :=
  match m with
  | none => v.shine l
  | some b => v.share b l

def pool (m : ModelKind) (v : Boat) (l : Dose) (i : Site) : Trio :=
  v.selfField l i + Trio.integral siteZ (part m v l i)

def model (m : ModelKind) (v : Boat) (l : Dose) : Bank :=
  v.trGrad l (pool m v l)

section
variable (v : Boat) (b : Bool)

theorem share_eq : v.share b = part (some b) v := rfl
theorem shine_eq : v.shine = part none v := rfl
theorem sum_eq : v.sumField b = pool (some b) v := rfl
theorem light_eq : v.optField = pool none v := rfl
theorem tr_eq : v.Gtr b = model (some b) v := rfl
theorem opt_eq : v.Gopt = model none v := rfl

end

variable {v : Boat} {l : Dose} {i j : Site}

theorem edge_part (m : ModelKind) (ij : Edge v i j) :
    part m v l i j = fitLens m.isNone
      (opticField (v.grid.q i) (v.grid.q j) (v.grid.u j) (l j) (v.x j))
      ((budTrio (l j) (v.x j)).share (v.grid.q i - v.grid.q j)
        (dip m (v.grid.u i)) (dip m (v.grid.u j))) := by
  unfold Edge at ij
  cases m
  · rw [part, Boat.shine, ite_eq_left ij, Boat.share, ite_eq_left ij]
    rfl
  · rw [part, Boat.share, ite_eq_left ij]
    rfl

theorem vacant_part (m : ModelKind) (ij : ¬ Edge v i j) :
    part m v l i j = 0 := by
  unfold Edge at ij
  cases m
  · rw [part, Boat.shine, ite_eq_right ij, Boat.share, ite_eq_right ij]
    rfl
  · rw [part, Boat.share, ite_eq_right ij]

theorem base_good (hp : 0 < p) (b : Bool) (g : (budTrio (l j) (v.x j)).Good p) :
    (part (some b) v l i j).Good p := by
  by_cases ij : Edge v i j
  · rw [edge_part _ ij]
    exact Link.api.good _ _ _ hp g
  · rw [vacant_part _ ij]
    exact .zero

namespace Setting

variable (h : Setting v l)
include h

theorem part_good (m : ModelKind) (i j : Site) :
    (part m v l i j).Good 100 := by
  cases m
  · by_cases ij : Edge v i j
    · rw [edge_part _ ij]
      exact lanterns_good _ _ _ _ (h.pos ij.2.2) (h.cell j) _ (h.flip j)
    · rw [vacant_part _ ij]
      exact .zero
  · exact (base_good (by norm_num) _ (h.bud j)).weaken (by norm_num)

theorem base_price (b : Bool) : Price (-5 * Jj) (part (some b) v l) := by
  intro i j
  by_cases ij : Edge v i j
  · have ratio (k : Site) : Price 0 (dip (some b) (v.grid.u k) /
        (v.grid.q i - v.grid.q j).sin) := by
      unfold dip
      split
      · exact ((h.pu k).div (h.across ij)).mono (by zprice [])
      · simp
    rw [edge_part _ ij]
    exact (Link.api.price (by norm_num) (h.bud j) (ratio i) (ratio j) (h.sin_ne ij) (h.pb j)).mono
      (by zprice [])
  · rw [vacant_part _ ij]
    exact .zero

theorem tail_bound (ij : Edge v i j) {V : ℝ} {u : K}
    (pu : Price V u) (pv : Price V (v.grid.u j)) :
    Price (V - 8 * Jj)
      ((budTrio (l j) (v.x j)).share (v.grid.q i - v.grid.q j) u (v.grid.u j)
        - part (some false) v l i j) := by
  rw [edge_part _ ij]
  exact (price_share_tail (by norm_num) (h.bud j) (pu.div (h.across ij))
    (pv.div (h.across ij)) (h.sin_ne ij) (h.pb j)).mono (by zprice [])

theorem base_diff :
    Price (0.96 * Vv) (part (some true) v l - part (some false) v l) := by
  intro i j
  rw [Pi.sub_apply, Pi.sub_apply]
  by_cases ij : Edge v i j
  · rw [edge_part _ ij]
    exact (h.tail_bound ij (h.pu i) (h.pu j)).mono (by zprice [])
  · rw [vacant_part _ ij, vacant_part _ ij, sub_self]
    exact .zero

theorem first_diff (b : Bool) (i j : Site) {V : ℝ} (pj : Price V (v.grid.u j)) :
    Price (V - 10^50 * Jj) ((part none v l i j).first - (part (some b) v l i j).first) := by
  by_cases ij : Edge v i j
  swap
  · rw [vacant_part _ ij, vacant_part _ ij, sub_self]
    exact .zero
  obtain ⟨_, nar⟩ := h.narrow ij.2.2
  have le := nar.exactPrice.price_iff.mp pj
  have aux : Price (V - 10^50 * Jj)
      ((part none v l i j).first - (part (some false) v l i j).first) := by
    rw [edge_part _ ij, edge_part _ ij]
    exact (optic_diff (h.cell j) (by zprice []) (nar.mono (by zprice []))
      ((h.across ij).mono (by zprice [])) (h.small j) (h.flip j)
      ((h.lp j).mono (by zprice []))).mono (by zprice [le])
  cases b
  · exact aux
  rw [← sub_sub_sub_cancel_right _ _ ((part (some false) v l i j).first)]
  refine aux.sub ?_
  rw [edge_part _ ij]
  exact (Trio.price_iff.mp ((h.tail_bound ij .zero pj).mono
    (by zprice []))).1

theorem part_diff (m m' : ModelKind) :
    Price (0.96 * Vv) (part m v l - part m' v l) := by
  have aux (k : ModelKind) : Price (0.96 * Vv) (part k v l - part (some true) v l) := by
    match k with
    | none =>
      intro i j
      rw [Pi.sub_apply, Pi.sub_apply, Trio.price_iff, Trio.sub_first, Trio.sub_second,
        Trio.sub_third]
      refine ⟨(h.first_diff true i j (h.pu j)).mono (by zprice []), ?_, ?_⟩ <;> simp [part]
    | some true => rw [sub_self]; exact .zero
    | some false => exact h.base_diff.sub_symm
  exact (aux m).sub_trans (aux m').sub_symm

theorem part_price (m : ModelKind) : Price (-5 * Jj) (part m v l) := by
  rw [← sub_add_cancel (part m v l) (part (some false) v l)]
  exact ((h.part_diff m (some false)).mono (show -5 * Jj ≤ _ by zprice [])).add (h.base_price false)

end Setting

/-! ## Joint lifting -/

theorem cut {E : P → Prop} {f : P → K} {a : ℝ}
    (lf : LiftsOn f s) (lo : ∀ t ∈ s, E t → Low a (f t))
    (z : ∀ t ∈ s, ¬ E t → f t = 0) :
    DetectOn s E ∧ DetectOn s (fun t => ¬ E t) := by
  constructor
  · refine (DetectOn.neK lf (.const 0)).congr fun t ht => ⟨?_, fun e => (lo t ht e).ne_zero⟩
    intro h
    by_contra e
    exact h (z t ht e)
  · refine (DetectOn.highK lf a).congr fun t ht => ⟨fun h e => (lo t ht e) h, ?_⟩
    intro e
    rw [z t ht e]
    exact .zero

structure Plates (v : P → Boat) (l : P → Dose) (s : Set P) : Prop where
  point : ∀ t ∈ s, Setting (v t) (l t)
  joint : Boat.Joint v s
  lam : LiftsOn (Function.uncurry l) {t | t.1 ∈ s}

theorem Setting.plates (h : Setting v l) : Plates (fun _ => v) (fun _ => l) s :=
  ⟨fun _ _ => h,
    ⟨⟨by zmove [h.reg.lifts_q]; zside, by zmove [h.reg.lifts_u]; zside⟩, .const _,
      h.plain.lifts.joint⟩,
    by zmove [h.ll]; zside⟩

namespace Plates
variable {v : P → Boat} {l : P → Dose}
variable (h : Plates v l s)
include h

theorem comp {X S : Type} [Reps X S] {U : Set X} {f : X → P}
    (lf : LiftsOn f U) (ms : Set.MapsTo f U s) :
    Plates (fun x => v (f x)) (fun x => l (f x)) U :=
  ⟨fun _ hx => h.point _ (ms hx),
    ⟨⟨by zmove [h.joint.grid.q, lf] <;> intro z hz <;> first | exact hz | exact ms hz,
      by zmove [h.joint.grid.u, lf] <;> intro z hz <;> first | exact hz | exact ms hz⟩,
      h.joint.speed.comp lf ms, h.joint.x.compJ lf ms⟩,
    by zmove [h.lam, lf] <;> intro z hz <;> first | exact hz | exact ms hz⟩

variable {i j : P → Site}

theorem u (li : LiftsOn i s) : LiftsOn (fun t => (v t).grid.u (i t)) s :=
  h.joint.grid.u.comp ((show LiftsOn (fun t => t) s by zmove).pair li) (fun _ ht => ht)

theorem q (li : LiftsOn i s) : LiftsOn (fun t => (v t).grid.q (i t)) s := by
  zmove [h.joint.grid.q, li]; zside

theorem dose (li : LiftsOn i s) : LiftsOn (fun t => l t (i t)) s := by
  zmove [h.lam, li]; zside

theorem edge_link (li : LiftsOn i s) (lj : LiftsOn j s) :
    DetectOn s (fun t => Edge (v t) (i t) (j t)) ∧
    DetectOn s (fun t => ¬ Edge (v t) (i t) (j t)) := by
  refine cut (((h.u li).mul (h.u lj)).mul ((h.q li).sub (h.q lj)).sin)
    (fun t ht e => (((h.point _ ht).low e.2.1).mul ((h.point _ ht).low e.2.2)).mul
      ((h.point _ ht).across e)) ?_
  intro t _ he
  unfold Edge at he
  by_cases b : i t = j t
  · simp [b]
  · push Not at he
    by_cases n : (v t).grid.u (i t) = 0
    · simp [n]
    · simp [he b n]

theorem log (li : LiftsOn i s) :
    LiftsOn (fun t => K.log ((v t).grid.u (i t))) s := by
  obtain ⟨p, q⟩ := cut (h.u li) (fun t ht => (h.point t ht).low)
    (fun _ _ => not_ne_iff.mp)
  refine LiftsOn.glue₂ p q (fun _ _ => em _) ?_ ?_
  · exact ((h.u li).mono (fun _ ht => ht.1)).log fun _ ht => ht.2
  · exact (LiftsOn.const (K.log 0)).congr fun _ ht => congrArg _ (not_ne_iff.mp ht.2).symm

theorem slider (m : ModelKind) (li : LiftsOn i s) :
    LiftsOn (fun t => dip m ((v t).grid.u (i t))) s := by
  unfold dip
  split
  · exact h.u li
  · exact .const _

theorem part_hit (m : ModelKind) (li : LiftsOn i s) (lj : LiftsOn j s)
    (e : ∀ t ∈ s, Edge (v t) (i t) (j t)) :
    Trio.Joint (fun t => part m (v t) (l t) (i t) (j t)) s := by
  have g := fun t ht => (h.point t ht).cell (j t)
  have d := h.dose lj
  have x := h.joint.x.atSite lj
  have o := optic_joint (fun t ht => (h.point t ht).pos (e t ht).2.2) g
    (h.q li) (h.q lj) (h.u lj) d x
  have w := Link.api.joint (by norm_num) (fun t ht => (h.point t ht).bud (j t))
    (fun t ht => (h.point t ht).sin_ne (e t ht)) ((h.q li).sub (h.q lj))
    (h.slider m li) (h.slider m lj) (SingleTheory.moments.joint g d x)
  exact (fit_joint m.isNone o w).congr fun t ht => congrFun (edge_part _ (e _ ht)).symm t.2

theorem part_joint (m : ModelKind) (li : LiftsOn i s) (lj : LiftsOn j s) :
    Trio.Joint (fun t => part m (v t) (l t) (i t) (j t)) s := by
  obtain ⟨p, q⟩ := h.edge_link li lj
  refine LiftsOn.glue₂ (p.comp (f := Prod.fst) (by zmove) (fun _ ht => ht))
    (q.comp (f := Prod.fst) (by zmove) (fun _ ht => ht)) (fun _ _ => em _) ?_ ?_
  · have sub : {t | t ∈ s ∧ Edge (v t) (i t) (j t)} ⊆ s := fun _ ht => ht.1
    exact (h.comp (f := fun t => t) (by zmove) (fun _ ht => sub ht)).part_hit m
      (li.mono sub) (lj.mono sub) (fun _ ht => ht.2)
  · exact (LiftsOn.const 0).congr fun t ht => congrFun (vacant_part _ ht.2).symm t.2

theorem speed : LiftsOn (fun t => (v t).speed.d0) s ∧
    LiftsOn (fun t => (v t).speed.Ω) s ∧
    LiftsOn (fun t => (v t).speed.ν) s := by
  have g : LiftsOn (fun t => ((v t).speed.d0, (v t).speed.Ω, (v t).speed.ν)) s :=
    h.joint.speed
  exact ⟨g.fst, g.snd.fst, g.snd.snd⟩

theorem self_joint (li : LiftsOn i s) :
    Trio.Joint (fun t => (v t).selfField (l t) (i t)) s := by
  have g := h.speed.1.neg.sub ((h.log li).mul (SingleTheory.moments.mass_joint
    (fun t ht => (h.point t ht).cell _) (h.dose li) (h.joint.x.atSite li)))
  exact (g.comp (f := Prod.fst) (by zmove) (fun _ ht => ht)).pair (.const 0)

theorem pool_joint (m : ModelKind) (li : LiftsOn i s) :
    Trio.Joint (fun t => pool m (v t) (l t) (i t)) s := by
  apply (h.self_joint li).add
  apply GenericAPI.FubiniTheory.integralZ_finite
  have k := h.comp (f := Prod.fst) (U := {t : P × Site | t.1 ∈ s}) (by zmove) (fun _ ht => ht)
  have lj := k.part_joint m (i := fun t => i t.1) (j := Prod.snd)
    (by zmove [li]; zside) (by zmove)
  zmove [lj]
  zside

end Plates

namespace Setting

variable (h : Setting v l)
include h

theorem part_joint (m : ModelKind) (i : Site) :
    Trio.Joint (part m v l i) Set.univ :=
  h.plates.part_joint m (.const i) (show Lifts (fun t => t) by zmove)

theorem part_read (m : ModelKind) (i : Site) :
    Trio.Joint (part m v l i) siteZ.set := by
  rw [siteZ_set]
  exact h.part_joint m i

theorem distant_good (m : ModelKind) (i : Site) :
    (Trio.integral siteZ (part m v l i)).Good 100 :=
  Trio.good_integral (h.part_read m i) (fun _ _ => h.part_good m i _)

theorem pool_good (m : ModelKind) (i : Site) :
    (pool m v l i).Good 100 :=
  (Trio.good_scalar ⟨fun _ => rfl, .const _⟩).add (h.distant_good m i)

theorem pool_tight (hp : 0 < p) (bud : ∀ i, (budTrio (l i) (v.x i)).Good p)
    (b : Bool) (i : Site) : (pool (some b) v l i).Good p :=
  (Trio.good_scalar ⟨fun _ => rfl, .const _⟩).add (Trio.good_integral
    (h.part_read (some b) i) (fun j _ => base_good hp b (bud j)))

theorem pool_joint (m : ModelKind) :
    Trio.Joint (pool m v l) Set.univ :=
  h.plates.pool_joint m (show Lifts (fun t => t) by zmove)

theorem pool_price (m : ModelKind) : Price (-6 * Jj) (pool m v l) := by
  intro i
  apply Price.add ((h.self_price i).mono (by zprice []))
  rw [show -6 * Jj = -5 * Jj - Jj by ring]
  intro n
  exact price_siteZ (by zmove [h.part_joint m i]; zside) (fun j => h.part_price m i j n)

theorem pool_diff (m m' : ModelKind) : Price (0.95 * Vv) (pool m v l - pool m' v l) := by
  intro i
  rw [Pi.sub_apply, pool, pool, add_sub_add_left_eq_sub, ← Trio.integral_sub]
  apply Price.mono (p := 0.96 * Vv - Jj) _ (by zprice [])
  intro n
  exact price_siteZ (by
    simp only [Pi.sub_apply]
    zmove [h.part_joint m i, h.part_joint m' i]
    all_goals zside)
    (fun j => h.part_diff m m' i j n)

end Setting

namespace Plates
variable {v : P → Boat} {l : P → Dose}
variable (h : Plates v l s)
include h

theorem model_site_joint (m : ModelKind) {i : P → Site} (li : LiftsOn i s) :
    Sheaf.Joint (fun t => model m (v t) (l t) (i t)) s := by
  have g := fun t ht => (h.point t ht).cell (i t)
  have x := h.joint.x.atSite li
  have a := afG.joint g (h.dose li) x
  have b := SingleTheory.bends.joint (fun t ht => (h.point t ht).pool_good m (i t)) g
    (h.pool_joint m li) x
  have d := SingleTheory.tunes.joint g h.speed.2.1
    (Phase.lifts_eval.comp (h.speed.2.2.pair li) (fun _ _ => trivial)) x
  exact (a.addJ b).subJ (d.smulJ (h.u li))

theorem model_joint (m : ModelKind) :
    Bank.Joint (fun t => model m (v t) (l t)) s := by
  have k := h.comp (f := Prod.fst) (U := {t : P × Site | t.1 ∈ s}) (by zmove) (fun _ ht => ht)
  unfold Bank.Joint
  zmove [k.model_site_joint m (i := Prod.snd) (by zmove)]
  zside

theorem joints : Trunc.Joint v l s where
  sum b :=
    (h.comp (f := Prod.fst) (U := {t : P × Site | t.1 ∈ s})
      (by zmove) (fun _ ht => ht)).pool_joint (some b) (i := Prod.snd) (by zmove)
  tr b := h.model_joint (some b)
  share b :=
    (h.comp (f := Prod.fst) (U := {t : P × Site × Site | t.1 ∈ s})
      (by zmove) (fun _ ht => ht)).part_joint (some b)
      (i := fun t => t.2.1) (j := fun t => t.2.2) (by zmove) (by zmove)

end Plates

theorem model_zero (m : ModelKind) (z : v.x i = 0) : model m v l i = 0 := by
  have d (Ω ν) : Sheaf.detune Ω ν 0 = 0 := by
    simpa using (SingleTheory.tunes.maneuver Ω ν).smul 0 .zero
  rw [model, Boat.trGrad, z, afG.zero, SingleTheory.bends.zero,
    d, smul_zero, add_zero, sub_zero]

namespace Setting

variable (h : Setting v l)
include h

theorem model_lifts (m : ModelKind) : Bank.Lifts (model m v l) :=
  (h.plates.model_joint m (s := (Set.univ : Set K))).liftsVal (t := 0) trivial

theorem price (m : ModelKind) : Price (-(c 124 : ℝ)) (model m v l) := by
  intro i
  have a := afG.price (h.cell i) le_rfl (h.lp i) (h.px i)
  have b := SingleTheory.bends.price (h.pool_good m i) (h.cell i) (h.pool_price m i) (h.px i)
  have d := (h.pu i).smul (SingleTheory.tunes.price (h.cell i) h.speed.2.1 (h.speed.2.2 i) (h.px i))
  refine ((a.mono ?_).add (b.mono ?_)).sub (d.mono ?_) <;> unfold Single.fee <;> zprice []

theorem diff (m m' : ModelKind) :
    Price (0.9 * Vv) (model m v l - model m' v l) := by
  intro i
  have x := h.cell i
  have g := (h.pool_good m i).sub (h.pool_good m' i)
  have b := SingleTheory.bends.add_left g (h.pool_good m' i) x
  rw [sub_add_cancel] at b
  rw [Pi.sub_apply, model, model, Boat.trGrad, Boat.trGrad, sub_sub_sub_cancel_right,
    add_sub_add_left_eq_sub, b, add_sub_cancel_right]
  exact (SingleTheory.bends.price g x (h.pool_diff m m' i) (h.px i)).mono
    (by unfold Single.fee; zprice [])

theorem point : Trunc.Point v l := by
  constructor <;> simp only [tr_eq, opt_eq, sum_eq, light_eq, share_eq, shine_eq]
  case share_good => exact fun b _ _ => base_good (by norm_num) b (h.bud _)
  case sum_good => exact h.pool_tight (by norm_num) h.bud
  case share_joint => exact fun b => h.part_joint (some b)
  case sum_joint => exact fun b => h.pool_joint (some b)
  case share_price => exact h.base_price
  case sum_price => exact fun b => h.pool_price (some b)
  case tr_price => exact fun b => h.price (some b)
  case share_sub => exact h.base_diff.mono (by zprice [])
  case sum_sub => exact (h.pool_diff (some true) (some false)).mono (by zprice [])
  case tr_sub => exact h.diff (some true) (some false)
  case shine_good => exact h.part_good none
  case opt_good => exact h.pool_good none
  case shine_joint => exact h.part_joint none
  case opt_joint => exact h.pool_joint none
  case opt_price => exact h.pool_price none
  case shine_sub => exact fun b => (h.part_diff none (some b)).mono (by zprice [])
  case shine_sub_first => exact h.first_diff
  case opt_sub => exact fun b => (h.pool_diff none (some b)).mono (by zprice [])
  case gopt_sub => exact fun b => h.diff none (some b)
  case tr_zero => exact fun b _ z => model_zero (some b) z
  case gopt_zero => exact fun _ z => model_zero none z

end Setting

/-! ## Arc motion -/

structure TrackOK (m : ModelKind) (v : K → Boat) (l : K → Dose) : Prop where
  point : ∀ t ∈ delta, Setting (v t) (l t)
  move : Boat.Move v
  occ : Arc l
  opt : m = none → ∃ c, v = fun _ => c

namespace TrackOK
variable {m : ModelKind} {v : K → Boat} {l : K → Dose} (h : TrackOK m v l)
include h

theorem log (i : Site) : Arc (fun t => K.log ((v t).grid.u i)) := by
  by_cases hi : (v 0).grid.u i = 0
  · refine (Arc.const (K.log 0)).congr fun t ht => ?_
    rw [(h.move.grid.zero_iff ht i).mpr hi]
  obtain ⟨U, u⟩ := exists_exact hi
  refine Arc.log (h.move.grid.arc.2 i) u.low (fun t ht => ?_)
  zprice [u, h.move.grid.rel_u ht i]

theorem slider (i : Site) : Arc (fun t => dip m ((v t).grid.u i)) := by
  unfold dip
  split
  · exact h.move.grid.arc.2 i
  · exact .const _

theorem stable {t : K} (ht : t ∈ delta) :
    Edge (v t) i j ↔ Edge (v 0) i j := by
  simp only [Edge, ne_eq, h.move.grid.zero_iff ht]

theorem self_arc (i : Site) :
    Arc (fun t => (v t).selfField (l t) i) :=
  have b := SingleTheory.moments.mass_arc (fun t ht => (h.point t ht).cell i)
    (h.occ i) (h.move.x i)
  fun _ => ⟨h.move.speed.1.neg.sub ((h.log i).mul b), .const _⟩

theorem part_arc : Arc (fun t => part m (v t) (l t)) := by
  intro i j
  change Arc (fun t => part m (v t) (l t) i j)
  by_cases ij : Edge (v 0) i j
  swap
  · exact (Arc.const 0).congr fun _ ht => (vacant_part _ (mt (h.stable ht).mp ij)).symm
  apply Arc.congr _ (fun _ ht => (edge_part m ((h.stable ht).mpr ij)).symm)
  have z := h.point 0 (by simp)
  have b := SingleTheory.moments.arc (fun t ht => (h.point t ht).cell j)
    (h.occ j) (h.move.x j)
  have a := Link.api.arc (by norm_num)
    (fun t ht => (h.point t ht).bud j) (fun t ht => (h.point t ht).pb j)
    (z.sin_ne ij) (fun _ ht => (h.move.grid.rel_q ht ij.2.1 ij.2.2).mono (by norm_num))
    ((h.move.grid.arc.1 i).sub (h.move.grid.arc.1 j)) (h.slider i) (h.slider j) b
  cases m
  · obtain ⟨c, rfl⟩ := h.opt rfl
    exact fun n => ⟨optic_arc _ _ (z.pos ij.2.2) (z.cell j) (h.occ j) n, (a n).2⟩
  · exact a

theorem pool_arc : Arc (fun t => pool m (v t) (l t)) := by
  intro i n
  apply (h.self_arc i n).add
  exact arc_integralZ_finite (fun j _ => h.part_arc i j n) (fun t ht => by
    zmove [(h.point t ht).part_read m i]
    zside)

theorem model_arc : Arc (fun t => model m (v t) (l t)) := by
  intro i
  have g := fun t ht => (h.point t ht).cell i
  have x := h.move.x i
  have a := afG.arc g (h.occ i) x
  have b := SingleTheory.bends.arc (fun t ht => (h.point t ht).pool_good m i) g
    (h.pool_arc i) x
  have d := SingleTheory.tunes.arc g h.move.speed.2.1 (h.move.speed.2.2 i) x
  exact fun w z => ((a w z).add (b w z)).sub ((h.move.grid.arc.2 i).smul (d w z))

end TrackOK

theorem motion {v : K → Boat} {l : K → Dose}
    (h : ∀ t ∈ delta, (v t).Truncated (l t))
    (av : Boat.Move v) (al : Arc l) :
    Trunc.Motion v l :=
  have ok (b : Bool) : TrackOK (some b) v l :=
    ⟨fun t ht => setting (h t ht), av, al, by simp⟩
  ⟨fun b => (ok b).part_arc, fun b => (ok b).pool_arc, fun b => (ok b).model_arc⟩

/-! ## Reinflation and grading -/

namespace Setting
variable {z : Dose} (h : Setting v (z ^ 2))
include h

theorem part_inflate (m : ModelKind) : part m (v.inflate z) 1 = part m v (z ^ 2) := by
  funext i j
  by_cases ij : Edge v i j
  · rw [edge_part _ (show Edge (v.inflate z) i j from ij), edge_part _ ij]
    simp only [Boat.inflate, Bank.inflate, Pi.one_apply, Pi.pow_apply]
    rw [SingleTheory.moments.inflate _ _ (h.cell j), one_mul,
      optic_inflate _ _ (h.pos ij.2.2) (h.cell j)]
  · rw [vacant_part _ (show ¬ Edge (v.inflate z) i j from ij), vacant_part _ ij]

theorem pool_inflate (m : ModelKind) : pool m (v.inflate z) 1 = pool m v (z ^ 2) := by
  funext i
  rw [pool, pool, h.part_inflate]
  simp [Boat.selfField, Boat.inflate, Bank.inflate, SingleTheory.moments.mass_inflate _ _ (h.cell i)]

theorem model_inflate (m : ModelKind) :
    model m (v.inflate z) 1 = (model m v (z ^ 2)).inflate z := by
  funext i
  rw [model, model, h.pool_inflate]
  simp only [Boat.trGrad, Boat.inflate, Bank.inflate, Pi.one_apply, Sheaf.inflate_sub,
    Sheaf.inflate_add, Sheaf.inflate_smul]
  rw [afG.inflate _ _ (h.cell i), one_mul,
    SingleTheory.bends.inflate _ (h.pool_good m i) (h.cell i),
    (SingleTheory.tunes.maneuver ..).inflate _ (h.cell i), Pi.pow_apply]

end Setting

theorem grade (d : v.Deck pl e p) (c : v.Cabin) (hl : l ∈ occPool) (s : pl.Stays p l)
    (b : Bool) :
    (∀ i, (pool (some b) v l i).Good p) ∧ Bank.Fits pl e p (model (some b) v l) := by
  have h := setting (d.truncated c hl)
  have k (i) (hi : v.grid.u i ≠ 0) : (pl i).Housed (e && decide (i = 0)) p :=
    ⟨d.tier, firm d.matchGrid hi, d.drop i⟩
  have bud (i) : (budTrio (l i) (v.x i)).Good p := by
    by_cases hi : v.grid.u i = 0
    · rw [d.matchGrid.absent i hi, (SingleTheory.moments.zero _).1]
      exact .zero
    · exact SingleTheory.moments.fits (k i hi) (s i) (d.fits.site i)
  have g := h.pool_tight (by linarith [d.tier.1]) bud b
  refine ⟨g, fun i => ?_, h.model_lifts _⟩
  by_cases hi : v.grid.u i = 0
  · rw [model_zero _ (d.matchGrid.absent i hi)]
    exact .zero
  · have x := d.fits.site i
    have t := k i hi
    exact ((afG.fits t (s i) x).add (SingleTheory.bends.fits t (g i) x)).sub
      (((SingleTheory.tunes.maneuver ..).fits t x).smul _)

theorem graded (d : v.Deck pl e p) (c : v.Cabin) : Trunc.Graded v pl e p := by
  have h {z : Dose} (hz : z ∈ ampPool) := setting (d.truncated c hz.sq)
  have t (m) {l : K → Dose} (a : Arc l) (s : Set.MapsTo l delta occPool) :
      TrackOK m (fun _ => v) l :=
    ⟨fun _ ht => setting (d.truncated c (s ht)),
      ⟨.const _, .const _, .const _⟩, a, fun _ => ⟨_, rfl⟩⟩
  constructor <;> simp only [tr_eq, opt_eq, sum_eq, light_eq]
  case sum => exact @fun b _ hl s => (grade d c hl s b).1
  case tr => exact @fun b _ hl s => (grade d c hl s b).2
  case hol_sum => exact @fun b _ a s => (t (some b) a s).pool_arc
  case hol_opt => exact @fun _ a s => (t none a s).pool_arc
  case hol_tr => exact @fun b _ a s => (t (some b) a s).model_arc
  case hol_gopt => exact @fun _ a s => (t none a s).model_arc
  case inflate_sum => exact @fun b _ hz => (h hz).pool_inflate (some b)
  case inflate_opt => exact @fun _ hz => (h hz).pool_inflate none
  case inflate_tr => exact @fun b _ hz => (h hz).model_inflate (some b)
  case inflate_gopt => exact @fun _ hz => (h hz).model_inflate none

theorem raw (a : v.Port pl e p) (c : v.Cabin) : Trunc.Raw v pl e p := by
  have h := setting (a.truncated c)
  have g := h.pool_tight (by linarith [a.tier.1]) (tight_bud a.toMatchGrid 1)
  refine ⟨g, fun b => ?_⟩
  change Bank.Tight _ _ _ (model (some b) v 1)
  refine ⟨fun i => ?_, h.model_lifts _⟩
  by_cases hi : v.grid.u i = 0
  · rw [model_zero _ (a.absent i hi)]
    exact .zero
  · have x := a.tight.site i
    have t := firm a.toMatchGrid hi
    exact ((afG.tight t _ x).add (SingleTheory.bends.tight t (g b i) x)).sub
      (((SingleTheory.tunes.maneuver ..).tight t x).smul _)

/-! ## Explicit model symmetries -/

section
variable {v' : Boat} {lam' : Dose}

variable {lam : Dose} (sv : Setting v lam)
include sv

theorem rotate (full : Bool) (r : KS3) (φ : Phase)
    (hx : v'.x = v.x.act r φ) (hl : lam' = lam) (hg : v'.grid = v.grid)
    (hd : v'.speed.d0 = v.speed.d0)
    (hΩ : v'.speed.Ω = KS3.rotate r *ᵥ v.speed.Ω)
    (hν : v'.speed.ν = v.speed.ν) :
    v'.Gtr full lam' = (v.Gtr full lam).act r φ := by
  subst lam'
  funext i
  have x (j) : v'.x j = (v.x j).act r (φ j) := congrFun hx j
  have sy : v'.share full lam i = fun j => (v.share full lam i j).act r := by
    funext j
    rw [Boat.share, Boat.share, hg, x, SingleTheory.moments.act _ _ _ (sv.cell j)]
    split
    · exact Link.api.act _ _ _ _ (by norm_num) (sv.bud j)
    · apply Trio.ext <;> funext n <;> simp [Trio.act]
  have eq : v'.sumField full lam i = (v.sumField full lam i).act r := by
    rw [Boat.sumField, Boat.sumField, sy, Trio.act_add, Trio.act_integral, Boat.selfField,
      Boat.selfField, hd, hg, x, SingleTheory.moments.mass_act _ _ _ (sv.cell i)]
    congr 1
    apply Trio.ext <;> funext n <;> simp [Trio.act]
  change v'.Gtr full lam i = (v.Gtr full lam i).act r (φ i)
  have g : (v.sumField full lam i).Good 100 := sv.pool_good (some full) i
  rw [Boat.Gtr, Boat.Gtr, Boat.trGrad, Boat.trGrad, eq, hg, hΩ, hν, x,
    afG.act _ _ _ (sv.cell i), SingleTheory.bends.act _ _ g (sv.cell i),
    SingleTheory.tunes.act _ _ _ _ (sv.cell i)]
  simp only [sub_eq_add_neg, ← neg_smul, Sheaf.act_add, Sheaf.act_smul]

theorem reindex (full : Bool) (e : Site ≃ Site) (he : Lifts e) (_he' : Lifts e.symm)
    (hd : v'.speed.d0 = v.speed.d0) (hΩ : v'.speed.Ω = v.speed.Ω)
    (hx : ∀ i, v'.x i = v.x (e i))
    (h : ∀ i, v'.x i ≠ 0 →
      v'.grid.q i = v.grid.q (e i) ∧ v'.grid.u i = v.grid.u (e i) ∧
      v'.speed.ν i = v.speed.ν (e i) ∧ lam' i = lam (e i)) :
    ∀ i, v'.Gtr full lam' i = v.Gtr full lam (e i) := by
  intro i
  by_cases z : v'.x i = 0
  · exact (model_zero (some full) z).trans (model_zero (some full) ((hx i).symm.trans z)).symm
  obtain ⟨q, u, n, l⟩ := h i z
  have parts : v'.share full lam' i = fun j => v.share full lam (e i) (e j) := by
    funext j
    rw [Boat.share, Boat.share]
    by_cases zj : v'.x j = 0
    · rw [← hx, zj, (SingleTheory.moments.zero _).1, (SingleTheory.moments.zero _).1,
        Link.api.zero, Link.api.zero, ite_self, ite_self]
    · obtain ⟨qj, uj, _, lj⟩ := h j zj
      rw [q, u, qj, uj, lj, hx]
      simp
  have pool_eq : v'.sumField full lam' i = v.sumField full lam (e i) := by
    rw [Boat.sumField, Boat.sumField, parts, Boat.selfField, Boat.selfField, hd, u, l, hx]
    congr 1
    funext x
    have lift : Trio.Joint (v.share full lam (e i)) Set.univ := sv.part_joint (some full) _
    exact integral_siteZ_reindex (fun j => v.share full lam (e i) j x) e
      (by zmove [lift]; zside) he
  rw [Boat.Gtr, Boat.Gtr, Boat.trGrad, Boat.trGrad, pool_eq, hΩ, u, n, l, hx]

theorem symmetry : Trunc.Symmetry v lam v' lam' where
  act := rotate sv
  phase b φ hx hl hg hs := by
    rw [← Bank.act_one] at hx ⊢
    exact rotate sv b 1 φ hx hl hg (by rw [hs]) (by rw [Trio.rot_one, hs]) (by rw [hs])
  reindex := reindex sv
  ghost b hd hΩ hx h := by
    have l : Lifts (fun x : Site => x) := by zmove
    exact funext (reindex sv b (.refl _) l l hd hΩ (congrFun hx) h)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux
