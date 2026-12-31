module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Branch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Field -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.ShortAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Step -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StrongStarAt.WaveSpectralStrongLoss -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM

-- internal

/-!
# Robustness of linear estimates and grids [V F5]

See `Branch` for definitions and `Spectral` for more consequences.
This is also where we prove that the anchor test of `Field` is available
for ordinary hosts with a working grid; `BranchAPI` uses this in nonlinear
deformation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
noncomputable section

open Set Filter Topology
open Source (Config)
open Scale -- internal

section
open scoped Price Sat.Tactic
variable {K : Scale} -- internal

variable {c : Config} [c.Ready] {p : Play c}

-- begin internal

/-! ## Ordinary estimates near a fixed host

### Choosing a sufficiently slow scale

An elementary saturation argument. We also arrange that for any given
sequence of tests, if a test succeeds at a positive integer power of K
then it succeeds already at a fixed number. This is useful for thresholds,
e.g. recovering **standard** cutoffs while keeping standard iterates.
-/

def Reflect (K : Scale) (p : ℋ (ℝ → Prop)) :=
  ∀ i : ℕ, Ev (p (K.val ^ (i : ℝ))) → ∃ r : ℝ, 0 ≤ r ∧ Ev (p r)

theorem slow {E : Type} [NormedAddCommGroup E] {x : ℋ E} (hx : Cv x 0)
    (p : ℕ → ℋ (ℝ → Prop)) :
    ∃ K : Scale, K.Negl x ∧ ∀ n, Reflect K (p n) := by
  let ok n := ∃ r : ℝ, 0 ≤ r ∧ Ev (p n r)
  have hn : Cv ‖x‖ 0 := by simpa using hx.norm
  let good (y : ℋ ℕ) := Ev (‖x‖ ≤ (y+2:ℝ)^(-(y+2:ℝ))) ∧
    ∀ n (i : ℕ), Ev (p n ((y+2:ℝ)^(i:ℝ)) → ok n)
  have all (m : ℕ) : good m :=
    ⟨hn.eventually (ge_mem_nhds (by positivity)), fun n i =>
      Ev.imp_iff.mpr fun h => Ev.all ⟨_, by positivity, h⟩⟩
  obtain ⟨y, ⟨h, href⟩, hy⟩ :=
    (show Sat good by unfold good; sati).compact_nat_in (Q := fun i y => Ev (i ≤ y))
      (by intro; sati) fun m => ⟨m, all m, fun _ le => Ev.all le⟩

  have large (a : ℝ) : Ev (a ≤ y+2) := by
    obtain ⟨n, hn⟩ := exists_nat_gt a
    evt [hy n] with le
    price only [hn, le]
  let K : Scale := ⟨y+2, by intro; price only [], large⟩
  refine ⟨K, ?_, fun n i e => Ev.const_iff.mp (e.mp (href n i))⟩
  intro b c _
  evt [h, large (-c)] with h le
  exact h.trans (Real.rpow_le_rpow_of_exponent_le K.one_lt.le (neg_le.mp le))

theorem slow_negl {E : Type} [NormedAddCommGroup E] {x : ℋ E} (hx : Cv x 0) :
    ∃ K : Scale, K.Negl x :=
  let ⟨_, h, _⟩ := slow hx (fun _ => fun _ => True)
  ⟨_, h⟩

theorem Reflect.modt {f : ℋ (ℝ → Prop)} (h : Reflect K f)
    (hmono : Ev (∀ x y, x ≤ y → f x → f y)) {r : ℋ ℝ}
    (hr : K.Modt r) (he : Ev (f r)) : ∃ r : ℝ, Ev (f r) := by
  obtain ⟨b, hb⟩ := hr
  obtain ⟨i, hi⟩ := exists_nat_gt b
  suffices ∃ r : ℝ, 0 ≤ r ∧ Ev (f r) from this.imp fun _ => And.right
  apply h i
  evt [hb i hi, hmono, he] with h hmono he
  exact hmono _ _ ((le_abs_self _).trans h) he

/-- At fixed p choose the maximum permission. -/
def Play.permission (p : Play c) : Bool := by classical exact decide p.CanTune

omit [c.Ready] in
theorem Play.permission_true {p : Play c} : p.permission = true ↔ p.CanTune := by
  classical simp [permission]

-- end internal

namespace Near

variable {q : ℋ (Play c)} (h : Near p q) (hp : p.Host)
include h hp

-- begin internal

omit hp in
omit [c.Ready] in
theorem reflect (r : ℕ → ℋ (ℝ → Prop)) :
    ∃ K, Guest K p p.permission q ∧ ∀ n, Reflect K (r n) := by
  obtain ⟨B, _, hB, hr, hb⟩ := h.feed
  obtain ⟨K, hx, href⟩ := slow (h.path.prodMk_nhds hr) r
  refine ⟨K, ⟨⟨?_, h.profile, B, _, hB, hx.snd, hb⟩,
    h.stage, h.candidate, hx.fst⟩, href⟩
  rcases h.speed with ho|he
  · rw [Play.permission_true.mpr ho]
    exact Ev.all (by intro _ he; cases he)
  exact he.mono fun he _ => he

theorem venue_reflect (r : ℕ → ℋ (ℝ → Prop)) :
    ∃ K, Venue K p.toStage q p.permission ∧ ∀ n, Reflect K (r n) :=
  let ⟨K, g, h⟩ := h.reflect r
  ⟨K, ((hp.venue K Play.permission_true.mp).transfer g).1, h⟩

theorem as_guest : ∃ K, Venue K p.toStage p p.permission ∧ Guest K p p.permission q :=
  let ⟨K, g, _⟩ := h.reflect (fun _ => fun _ => True)
  ⟨K, hp.venue K Play.permission_true.mp, g⟩

/-- Also get a uniform estimate one level above watch (in fact at mid).
We'll use this later in the branch. -/
theorem super : ∃ M : ℝ, Ev (‖q.trace p.toStage univ (mid c)‖ ≤ M) :=
  let ⟨_, v, hr⟩ := h.venue_reflect hp (fun _ => fun M => ‖q.trace p.toStage univ (mid c)‖ ≤ M)
  (hr 0).modt (Ev.all (fun _ _ le e => e.trans le))
    (Modt.norm v.prepare.super) (Ev.all le_rfl)

-- end internal

public theorem host : Ev q.Host := /-impl-/
  let ⟨_, v, g⟩ := h.as_guest hp
  (v.transfer g).1.host_ev

public theorem out {move : Bool} (ho : p.Out move) : Ev (q.Out move) := /-impl-/ by
  cases move
  · exact (h.host hp).mono fun h => h.out
  obtain ⟨_, v, g⟩ := h.as_guest hp
  rw [← Play.permission_true.mpr ho]
  exact (v.transfer g).1.can

public theorem state_bound : ∃ M : ℝ, Ev (∀ t, (q.state t).Bd (high c) M) := /-impl-/
  let ⟨_, v, hr⟩ := h.venue_reflect hp (fun _ => fun M => ∀ t, (q.state t).Bd (high c) M)
  let ⟨_, hm, e⟩ := v.prepare.uniform
  (hr 0).modt (Ev.all (fun _ _ le e t => (e t).mono le)) hm (e.mono And.right)

public theorem state (t : ℋ ℝ) :
    Cv ((level c).norm ((high c - 1 : ℕ) : ℝ) (q.state t - p.state t)) 0 := /-impl-/
  let ⟨_, v, g⟩ := h.as_guest hp
  ((v.transfer g).2 t).norm.cv

variable {k : ℕ} (hk : Working c k)
include hk

public theorem cost {B : Set (X 3)} (hB : Box B)
    {move : Bool} (ho : move = true → p.CanTune) :
    ∃ M : ℝ, Ev (q.Cost move B k M) := /-impl-/ by
  obtain ⟨K, v, hr⟩ := h.venue_reflect hp (fun _ => q.Cost move B k)
  have hv : Venue K p.toStage q move := by
    cases move
    · exact v.toPolyHost.venue
    · rw [← Play.permission_true.mpr (ho rfl)]
      exact v
  obtain ⟨_, hm, e⟩ := hv.cost hB hk
  exact (hr 0).modt (Ev.all (fun _ _ le e => e.mono le)) hm e

public theorem high_pass {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ R : ℝ, 0 ≤ R ∧ Ev ((level c).Op k (level c) k
        (fun x => q.mon^[n] (x - (level c).cut R x)) ε) := /-impl-/ by
  obtain ⟨K, v, hr⟩ := h.venue_reflect hp (fun n => fun R => (level c).Op k (level c) k
    (fun x => q.mon^[n] (x - (level c).cut R x)) ε)
  filter_upwards [(v.contract_mon hk).tail hε] with n hn
  obtain ⟨i, hi⟩ := (tendsto_natCast_atTop_atTop.eventually hn).exists
  apply hr n i
  evt [hi]
  exact hi.congr fun _ hx =>
    congrArg _ (eq_sub_iff_add_eq'.mpr (hx.cut_add_tail _))

public theorem loss :
    ∀ ε > 0, Ev (∀ x : State c, x.Has k →
      (level c).norm (k-1) (q.mon x - p.mon x) ≤ ε * x.norm k) := /-impl-/ by
  intro ε hε
  obtain ⟨K, v, g⟩ := h.as_guest hp
  have hsmall : Ev (∀ x : Space c k, ‖x‖ = 1 →
      (level c).norm (k-1) (q.mon x.val - p.mon x.val) ≤ ε) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have hm : Mild K (level c) k x.val := .bd (hx.mono fun hx => x.bd.mono hx.le)
      (K.const_bd _).modt
    evt [(v.loss g hk hm (j := k-1) (by costs c [hk])).small hε] with h
    rw [Nat.cast_sub (by costs c [hk]), Nat.cast_one] at h
    exact h.norm_le
  evt [hsmall, h.host hp] with hsmall hq
  let L := ((level c).incl (sub_le_self (k:ℝ) zero_le_one)).comp (q.mono k - p.mono k)
  have he (x : Space c k) : ‖L x‖ = (level c).norm (k-1) (q.mon x.val - p.mon x.val) := by
    rw [← hq.mono_val hk x, ← hp.mono_val hk x]; rfl
  have hlo : ‖L‖ ≤ ε := ContinuousLinearMap.opNorm_le_of_unit_norm hε.le fun x hx =>
    (he x).trans_le (hsmall x hx)

  intro x hx
  exact (he ⟨x, hx⟩).symm.trans_le (L.le_of_opNorm_le hlo _)

/-- Strong convergence on both vectors and dual vectors. Use
density of smoother vectors; for the dual, convergence with a loss. -/
public theorem mono_star :
    StrongStarAt (fun i => (@q i).mono k) curU (p.mono k) := /-impl-/ by
  have hl : (k : ℝ)-1 ≤ k := sub_le_self _ zero_le_one
  refine StrongStarAt.of_loss ?_ ?_ _ ((level c).incl_injective hl) ?_
  · obtain ⟨M, hM⟩ := h.cost hp hk Box.empty (move := false) (by simp)
    refine ⟨M, ?_⟩
    evt [h.host hp, hM] with hq hM
    have hm := hq.prop_op_of_cost hk (free := false) .spin hq.stage.pos.le hM
    refine ContinuousLinearMap.opNorm_le_bound _ hm.nonneg fun x => ?_
    rw [HScale.Space.norm_def, hq.mono_val hk]
    exact hm.norm_le x.property
  · obtain ⟨K, v, g⟩ := h.as_guest hp
    refine ((level c).dense_fast k).mono fun x hx => tendsto_iff_dist_tendsto_zero.mpr ?_
    have hm : Mild K (level c) (k+18) x.val := ⟨Ev.all (hx _), const_m _⟩
    have ht := v.step_change g hk (by omega) (by costs c [hk]) hm (by costs c [hk]) le_rfl le_rfl
    refine Tendsto.congr' ?_ ht.norm.cv
    evt [h.host hp] with hq
    rw [HScale.Space.dist_def, hq.mono_val hk, hp.mono_val hk]
  · intro ε hε
    evt [h.host hp, h.loss hp hk _ hε] with hq hd
    intro x
    have h := hd _ x.property
    rw [← hq.mono_val hk x, ← hp.mono_val hk x] at h
    exact h

-- begin internal

omit h hp hk in
private theorem split {p : Play c} (hp : p.Host) (hk : Working c k)
    {u : Feed ℂ} (hu : p.AdmitsC k u) {v : State c} (hv : v.Has k) :
    p.step u v = (p.stepR u.re 0 + Complex.I • p.stepR u.im 0) + p.mon v := by
  have hr := hu.1.ofReal
  have hi := hu.2.ofReal
  have hz := (level c).has_zero k
  have hw := Play.Window.spin (p := p) (f := false)
  have hl := hp.stage.pos.le
  apply (hp.prop_split hk hw hl hu hv).trans
  congr 1
  have e := hp.prop_add hk hw hl hr hz (hi.smul Complex.I) (hz.smul Complex.I)
  have e₀ : u.re.ofReal + Complex.I • u.im.ofReal = u := Feed.join_parts _
  rw [e₀, hp.prop_smul hk hw hl hi hz, smul_zero, add_zero] at e
  exact e

-- end internal

/-- Convergence at fixed arguments. -/
public theorem step {u : Feed ℂ} (hu : p.AdmitsC k u) {v : State c} (hv : v.Has k) :
    Cv ((level c).norm k (q.step u v - p.step u v)) 0 := /-impl-/ by
  obtain ⟨K, hp', g⟩ := h.as_guest hp
  have hh {u : Feed ℝ} (hu : p.Admits k u) : Tiny K (level c) k (q.stepR u 0 - p.stepR u 0) := by
    refine hp'.forced_change g hk hu.toReg (fun he => hu.turn.resolve_right fun ho => ?_)
    rw [Play.permission_true.mpr ho] at he
    cases he

  have ht := (hh hu.1).add ((hh hu.2).smul (K.const_bd Complex.I).modt)
  have hq := (hp'.transfer g).1
  let x : Space c k := ⟨v, hv⟩
  have ha := tendsto_iff_norm_sub_tendsto_zero.mp ((h.mono_star hp hk).strong x)
  refine squeeze_zero' (.of_forall fun _ => (level c).norm_nonneg ..) ?_
    (show Cv _ 0 from by simpa only [add_zero] using ht.norm.cv.add ha)
  evt [ht.has, hq.host_ev, hq.canTune] with ht hq ho
  have move {u : Feed ℝ} (hu : p.Admits k u) : q.Admits k u :=
    ⟨hu.toReg, hu.turn.imp_right fun h => ho (Play.permission_true.mpr h)⟩
  rw [split hp hk hu hv, split hq hk ⟨move hu.1, move hu.2⟩ hv, add_sub_add_comm,
    add_sub_add_comm (q.stepR ..), ← smul_sub, ← hq.mono_val hk x, ← hp.mono_val hk x]
  exact (ht.bd.add (q.mono k x - p.mono k x).bd).norm_le

end Near

end

variable {c : Config} {p : Play c} {k j n : ℕ} [c.Ready]

/-- Upgrade if the jump is smoother, by HF contraction. -/
public theorem Play.Host.jump_has (hp : p.Host) (hk : Working c k)
    {v : State c} (hv : v.Has k) (hj : Working c j) (hz : (v - p.mon v).Has j) :
    v.Has j := /-impl-/ by
  rcases le_total j k with hjk|hkj
  · exact hv.lower (Nat.cast_le.mpr hjk)
  have h := PolyHost.of_const hp Ep.K
  have hm : Mild Ep.K (level c) k v := ⟨Ev.all hv, const_m _⟩
  exact Ev.const_iff.mp ((h.contract_mon hk).boost (h.contract_mon hj) hkj
    hm.has (hm.lower (Nat.zero_le _)) ⟨Ev.all hz, const_m _⟩).has

/-! ## Grid inversion

We make some fixed auxiliary choices to access the slab theory; these
will be useful also for the nonlinear deformation problem. -/

-- begin internal

section
open scoped Accelerate FastAdditive BoardMemo
variable {G : Grid c n} {m : Bool} {B : Set (X 3)}

/-- Fixed auxiliary choices. -/
structure Office (p : Play c) (G : Grid c n) (m : Bool) (B : Set (X 3)) where
  box : Set (X 3)
  turn : X n →L[ℝ] Drive c box (forceReg c)
  turn_eq (z) : (turn z).send m = G.control z
  inject : Dose c B p.L →L[ℝ] Drive c box (forceReg c)
  inject_eq (d) : (inject d).send m = d.send m
  hb : Box box
  hp : p.Host
  hg : G.Works p
  ho : m = true → p.CanTune

omit [c.Ready] in
theorem office (hp : p.Host) (hg : G.Works p) (ho : m = true → p.CanTune) (hB : Box B) :
    Nonempty (Office p G m B) := by
  obtain ⟨A, hA, hs⟩ := hg.box
  obtain ⟨M, hM⟩ := hg.knob_bd
    (B := A ∪ B) (fun z => (hs z).trans subset_union_left) (forceReg c)
  obtain ⟨T, hT⟩ := Drive.lift (m := m)
    (fun _ _ => Prod.ext (add_zero _).symm (Prod.ext (map_add G.knob ..) (add_zero _).symm))
    (fun _ _ => Prod.ext (smul_zero _).symm (Prod.ext (map_smul G.knob ..) (smul_zero _).symm))
    hM hg.valid (fun _ _ => rfl)
  obtain ⟨S, hS⟩ := Drive.lift (c := c) (B := A ∪ B) (h := forceReg c)
    (m := m) (M := 1) (F := fun d : Dose c B p.L => d.send m)
    (fun _ _ => Dose.send_add ..) (fun _ _ => Dose.send_smul ..)
    (fun d => by rw [one_mul]; exact (d.bound m).widen subset_union_right)
    (fun d => (d.reg m).profile) (fun _ e => by cases e; rfl)
  exact ⟨⟨_, T, hT, S, hS, hA.union hB, hp, hg, ho⟩⟩

namespace Office
variable (o : Office p G m B)

abbrev C : Chair c n := ⟨G, p.toStage, m, o.box, o.turn, o.turn_eq⟩

/-! ### Anchor test and grid persistence -/

section
open Chair

theorem model (K : Scale) : ∃ F, o.C.game.Model K p 0 F :=
  (Chair.valid (C := o.C) (o.hp.venue K o.ho) o.hb).model

/-- At p the bordered system is a linear isomorphism. -/
theorem border (hk : Range c k) :
    ∃ L : Seat c n k ≃L[ℝ] Seat c n k, o.C.JacSpec p L.toContinuousLinearMap := by
  obtain ⟨F, h⟩ := o.model Ep.K
  apply Ev.const_iff.mp
  evt [h.jac hk, h.fredholm Negl.zero hk] with hj hf
  let L := o.C.J F hk 0
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun x hx => ?_
    obtain ⟨h₁, h₂⟩ := hj x
    rw [hx] at h₁ h₂
    have hv := x.1.has.lower (Nat.cast_le.mpr hk.1)
    obtain ⟨h₁, h₂⟩ := o.hg.inj _ _ hv x.1.real (sub_eq_zero.mp h₁.symm).symm h₂.symm
    exact seat_ext h₁ h₂
  exact ⟨.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (hf.injective_iff_surjective.mp hi)), hj⟩

variable {K : Scale} {q : ℋ (Play c)}

/-- Comparing back to this fixed system gives the anchor test even for
a slab model centered at a guest. -/
theorem setup (guest : Guest K p m q) {F}
    (h : o.C.game.Model K q 0 F) : o.C.Setup K q F := by
  obtain ⟨L, hL⟩ := o.border atWork
  have hp := o.hp.venue K o.ho
  refine ⟨h, fun {x} hx hg => ?_⟩
  let y := fun [Cur] => dropSeat atHigh.1 x
  suffices hs : K.Negl (L.toContinuousLinearMap y - o.C.J F atWork 0 y) by
    have h : K.Negl (L y) := (hs.add hg).congr (Ev.all (sub_add_cancel ..))
    exact (h.fixL L.symm).congr (Ev.all (L.symm_apply_apply y))

  have hv := hp.change guest (k := workHi c) (j := work c) (l := forceReg c)
    (by costs c []) (by costs c []) (by costs c []) (by costs c [])
    (by costs c []) (by costs c []) o.hb (hx.snd.fixL o.turn) hx.fst
  refine Negl.prodMk (tiny_leaf.mp (hv.congr ?_)) (Negl.zero.congr ?_)
  · evt [h.jac atWork] with hj
    rw [Leaf.sub, (hL y).1, (hj y).1, sub_sub_sub_cancel_left, o.turn_eq]
    rfl
  · evt [h.jac atWork] with hj
    exact (sub_eq_zero.mpr ((hL y).2.trans (hj y).2.symm)).symm

include o in
/-- Thus the grid still works there. First get injectivity at the
higher level; any element of the work-level kernel bootstraps to
that level too. -/
theorem persists (guest : Guest K p m q) : Ev (G.Works q) := by
  have hv := ((o.hp.venue K o.ho).transfer guest).1
  obtain ⟨F, h⟩ := (Chair.valid (C := o.C) hv o.hb).model
  evt [((o.setup guest h).strong Negl.zero atHigh le_rfl).1, h.jac atHigh, hv.host_ev]
    with hu hj hq
  refine ⟨o.hg.valid, fun z v hv hr step read => ?_⟩
  have hi : v.Has (workHi c) := by
    have ha {k} : q.Admits k (G.control z) := .ofProfile (o.hg.valid _)
    apply hq.jump_has work_working hv workHi_working
    rw [sub_eq_of_eq_add (step.symm.trans (hq.stepR_split work_working ha hv))]
    exact hq.stepR_has workHi_working ha ((level c).has_zero _)
  let x : Seat c n (workHi c) := (⟨⟨_, hi⟩, HScale.Space.ext hr⟩, z)
  have hx : x = 0 := by
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
    rw [map_zero]
    exact seat_ext ((hj x).1.trans (sub_eq_zero.mpr step.symm)) ((hj x).2.trans read)
  exact ⟨congrArg (fun x => x.1.val) hx, congrArg Prod.snd hx⟩

end

end Office
end

-- end internal

/-- At levels at or above work, the bordered jump is an isomorphism. -/
public theorem Grid.Works.border {g : Grid c n} (hg : g.Works p) (hp : p.Host)
    (hk : Working c k) (hk₀ : work c ≤ k) :
    ∃ B : (RealSpace c k × X n) ≃L[ℝ] (RealSpace c k × X n),
      ∀ a, (B a).1.raw = a.1.raw - p.stepR (g.control a.2) a.1.raw ∧
        (B a).2 = g.read a.1.raw a.2 := /-impl-/
  (office (m := false) hp hg (by simp) Box.empty).some.border ⟨hk₀, by costs c [hk]⟩

public theorem Near.works {q : ℋ (Play c)} (h : Near p q) (hp : p.Host)
    {g : Grid c n} (hg : g.Works p) : Ev (g.Works q) := /-impl-/ by
  obtain ⟨_, _, guest⟩ := h.as_guest hp
  exact (office hp hg Play.permission_true.mp Box.empty).some.persists guest

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
