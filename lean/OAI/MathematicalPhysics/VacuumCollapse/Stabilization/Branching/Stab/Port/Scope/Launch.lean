module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Red
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.DualReceipt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Fourier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

open scoped Names

open_stabilization_methods

/-!
# Launch test packets

We need estimates for real song responses in a packet launched on
a red crossing. Use a complex wavelet for the forward operator
and take real components.

* `Ignites`, `Fire`, `Burn`: launch in a small room at red.
* `Deaf` criterion: if a receiver functional doesn't hear launches,
  we get cleanliness before the crossing.
* Compare the real packet on a finite slab to the Eulerian part of
  the actual retarded solution, using `LifeAPI`; the discrepancy
  through the controlled region is rapidly decreasing.
* To also get accurate slot data, test on the tip. This uses that
  even traces of spatial derivatives along the tip are smooth
  (`Pod.field_trace`, via smoothness on the lower side).
* `Burn.trim`: at the end of the slab, after the packet has passed out,
  we have rapidly decreasing seam data modulo blanks.
  Thus also the spectral reading (`Fire.cheap`) and solution itself
  at later times (`Burn.post`) are rapidly decreasing, provided
  elapsed time is at most logarithmic.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

section
open SmoothBranching.Ultra.Extensions
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Branching.Stab.Laser SmoothBranching.Stab.Laser _root_.Cross SmoothBranching.Stab.Laser.Cross SmoothBranching.Distr SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Set Filter Topology
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

abbrev Screen := ℂ →L[ℝ] ℝ

def blur (L : Screen) : Ten ℂ →L[ℝ] G :=
  .pi fun i => L.comp (.proj i)

def inkL : (G →L[ℝ] ℂ) →L[ℝ] Ten ℂ :=
  -.pi fun i => ContinuousLinearMap.apply ℝ ℂ (Pi.single i 1)

abbrev ink (a : Amp) : CInk := fun x => inkL (a x)

lemma blur_ping (a : Amp) (L : Screen) (k : ℝ) (q : V 4) (x) :
    blur L (start k⁻¹ (hue q) (ink a) x) = -ping L k (dotDual q) a x := by
  ext i
  rw [start, inv_inv, Pi.neg_apply, ← dotProduct_single_one (ping L k _ _ x), ping_dot]
  change L ((_ : ℂ) • -(a x (Pi.single i 1))) = _
  rw [smul_neg, map_neg]
  rfl

variable {a : Hy Amp} {x : V 4} (σ : Scale)

lemma ink_kick (h : HaloTest a x) : Kick σ.sub x (ink a) where
  supp _ m := near_nhds_iff.mp ((h.clm inkL).near_of_mem m)
  jets _ _ :=
    ⟨((h.clm inkL).support _ univ_mem).mono fun t =>
      t.cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top), σ.sub.of_bound ((h.clm inkL).bound _ _)⟩

lemma mid_inv : Mid σ σ.K⁻¹ := by
  refine ⟨σ.K_pos.mono fun h => inv_pos.mpr h, ?_, ?_⟩
  · ugrow [σ.K_sub]
  · ugrow [σ.K_poly]

variable {η : Hy (V 4 →L[ℝ] ℝ)} {q : V 4}

lemma ping_tame (r : Bib) (h : HaloTest a x) (near : Near (𝓝 (dotDual q)) η) (L) :
    TameBrief σ.poly (r.repeatTest (ping L σ.K η a)) := by
  obtain ⟨K, kc, kh⟩ := exists_compact_mem_nhds x
  have t := (h.support _ kh).mono fun e => ping_test L σ.K η e
  apply r.tame kc t
  intro y
  by_cases m : Ev (y ∈ K)
  swap
  · exact AllJetAt.zero.congr (((ev_not.mpr m).and t).mono fun g =>
      notMem_tsupport_iff_eventuallyEq.mp (fun d => g.1 (g.2.support d)))
  obtain ⟨z, _, hz⟩ := kc.exists_near m
  have ph : CB σ.poly (σ.K • η) z 1 :=
    ((CB.const (by ugrow [σ.K_poly])).smul ((cnear_clm near).cb.mono_budget (Budget.base_le _))).mul_one
  have d := ((h.cb z).mono_budget (Budget.base_le _)).modulate ph
  apply ((d.clm (dotDual.symm.toContinuousLinearMap.comp (ContinuousLinearMap.compL ℝ _ _ _ L))).jet hz).congr
  refine .of_forall (.of_forall fun y => ?_)
  simp only [ping, modu, smul_apply, smul_eq_mul, Distr.wave,
    Complex.ofReal_one, mul_one, Complex.ofReal_mul, ← mul_assoc]
  rfl

/-- Real channel from a forward wavelet, launched with a brief drive.
Drive equals minus the real component of the launch amplitude on the heart. -/
structure Burst where
  path : Passage
  σ : Scale
  q : Hy (V 4)
  a : Hy CInk
  w : Spray
  L : Screen
  f : Hy (Ground G)

abbrev Burst.view (j : Burst) := blur j.L

def Burst.trace (j : Burst) : Hy (V 4 → G) :=
  j.view ∘ j.w.u j.path j.σ.K⁻¹

variable {e : Cal.Env} {n : ℕ}

structure Ignites (b : Scope e n) (M : Mold) (U : Set (V 4)) (j : Burst) : Prop where
  path : b.Reed U j.path
  gem : b.Gem M j.path j.σ j.q j.a j.w
  tame : TameBrief j.σ.poly j.f
  front : Ev (∀ x ∈ b.heart,
    j.view (start j.σ.K⁻¹ (hue j.q) j.a x) = -j.f.uncurry x)

variable {b : Scope e n} {M : Mold} {U : Set (V 4)} {j : Burst}

/-- A reading doesn't see red launches in small tubes. -/
def Deaf (b : Scope e n) (M : Mold) (m : Hy Output) : Prop :=
  ∀ t : ℝ, ∃ U ∈ 𝓝 (b.tip t), ∀ j : Burst, b.Ignites M U j → Rapid j.σ (m j.f)

variable [Cal.SiteCore] {m : Hy Output} {u : Hy Signal} {P : Passage}

lemma Horn.free (g : b.Horn m u) (p : b.Hut) (path : b.Reed U P) (s : b.Seeds M P)
    (ne : P.p 0 ≠ 0) (hear : ∀ j : Burst, b.Ignites M U j → Rapid j.σ (m j.f)) :
    PClean u (P.x 0) (dotDual (P.p 0)) := by
  apply of_ping (g.db p _) ne
  intro σ η near a h L
  let q : Hy (V 4) := dotDual.symm η
  have nq : Near (𝓝 (P.p 0)) q := by
    simpa using near.map dotDual.symm.continuous.continuousAt
  obtain ⟨w, gem⟩ := s σ (mid_inv σ) q (near_nhds_iff.mp nq) _ (ink_kick σ h)
  obtain ⟨r⟩ := Bib.exists_bib
  have front : Ev (∀ x ∈ b.heart,
      blur L (start σ.K⁻¹ (hue q) (ink a) x) = -(r.repeatTest (ping L σ.K η a)).uncurry x) :=
    .of_forall fun x hx => by
      rw [blur_ping, p.repeat_eq r hx.1,
        show dotDual q = η from dotDual.apply_symm_apply η]
  let j : Burst := ⟨P, σ, q, ink a, w, L, r.repeatTest (ping L σ.K η a)⟩
  refine Rapid.of_eq ?_ (hear j ⟨path, gem, ping_tame σ r h near L, front⟩)
  exact (g.rep.and (h.support _ univ_mem)).mono fun g =>
    g.1.repeat_pair p r (ping_test _ _ _ g.2)

lemma Hearing.needs [Frame.ReadingAPI] {R : Prop} {z : Sky}
    (g : b.Hearing m u R z) (p : b.Hut) (eye : b.Eye M) (d : b.Deaf M m) :
    b.Needs u R z where
  wave := g.wave
  out := g.toHorn.out p
  red {y t} c hit lt := by
    obtain ⟨_, op, hear⟩ := d t
    obtain ⟨P, path, s, r, hr, x, q⟩ := eye.strike p c (p.hit_tip hit) lt op
    have l := c.lives.sub (Icc_subset_uIcc (Ico_subset_Icc_self hr))
    exact ⟨r, hr, x ▸ q ▸ g.toHorn.free p path s (q ▸ momentum_ne l) hear⟩

namespace Ignites

omit [Cal.SiteCore]

variable (i : b.Ignites M U j) {x : Hy (V 4)}
include i

lemma ink_jet (x) :
    JetAt j.σ.poly (brass e.θ + 2) 1 (j.w.u j.path j.σ.K⁻¹) x :=
  i.gem.wave.jet_u _ rfl _

lemma jet (x) :
    JetAt j.σ.poly (brass e.θ + 2) 1 j.trace x := by
  simpa only [one_mul] using! (i.ink_jet x).clm_comp
    (L := j.view) (j.σ.poly.of_bound (.const ‖j.view‖))

lemma struck (hx : Ev (x ∈ tsupport j.trace)) : Ev (x ∈ U) := by
  obtain ⟨_, halo⟩ := i.gem.wave.supp_u x (hx.mono fun h => tsupport_comp_subset (map_zero j.view) _ h)
  obtain ⟨_, _, d, _, op, _⟩ := i.path.halo halo
  exact d.mem op

lemma hits (hx : Ev (x ∈ b.heart)) :
    Rapid j.σ ((b.lc x).resid (WJ.j2 j.trace x) - j.f.uncurry x) := by
  have d := Dual.wave_add_start i.gem.wave i.path.good rfl i.path.eject hx
  refine Rapid.of_eq ?_ (Rapid.clm d j.view)
  filter_upwards [i.front, hx, (i.ink_jet x).cd] with _ eq m c
  rw [map_add, eq _ m, ← sub_eq_add_neg]
  congr 1
  apply wc_real b.lc j.L (c.of_le _)
  norm_cast
  omega

end Ignites

end

open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Branching.Stab.Laser SmoothBranching.Stab.Laser SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge SmoothBranching.Distr Branching.WJ SmoothBranching.WJ _root_.Set _root_.Filter Topology Branching.Ha SmoothBranching.Ha Life
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Cal.Env} {n : ℕ} {b : Scope e n} {M : Mold} {U : Set (V 4)} {j : Burst}

namespace Pod

variable [Cal.SiteCore] [Tracks] [Cusp.Engine] (p : b.Pod)
include p
variable {v : Ground (EAlg.Ten ℝ)} {x : V 4}

lemma push_at (mute : ∀ y ∈ b.τ.scene.sensors, v.uncurry =ᶠ[𝓝 y] 0) (h : x ∈ b.closedInside) :
    (b.pushF v).uncurry x = (b.lc x).resid (j2 v.uncurry x) := by
  have eq : b.measureEnv v = b.measureEnv 0 := by
    refine funext fun t => (p.shape 0).denvξ_congr Listens.univ orthodox
      (fun _ _ => rfl) ?_ (fun _ _ => rfl) (mem_univ t)
    intro y hy
    rw [Ground.uncurry_j1, Ground.uncurry_j1]
    exact j1_congr (mute _ hy.1)
  have z := eq.trans (Doctrine.denv_zero ..)
  change fderiv ℝ orthodox.form.resid (b.datum.uncurry x) ((b.measureEnv v).uncurry x,
    v.j2.uncurry x) = _
  rw [z, Ground.uncurry_j2]
  exact ((p.safe (p.hut.ki h)).lin_resid _).symm

lemma push_cont (d : v.Class 2 univ) (h : x ∈ b.closedInside) :
    ContinuousAt (b.pushF v).uncurry x := by
  have j2c (w : Ground (EAlg.Ten ℝ)) (g : w.Class 2 univ) : ContinuousAt w.j2.uncurry x := by
    rw [Ground.uncurry_j2]
    exact (j2_cd (g.at trivial) (m := 0) (by decide)).continuousAt
  have hi : 2 ≤ e.θ.xt / 10 := by unfold Turf.xt; upar at p.valid.tower
  have u : ContinuousAt b.datum.uncurry x :=
    p.weather_ok.cd.continuous.continuousAt.prodMk (j2c _ (p.basic.smooth.of_le hi))
  exact (((p.safe (p.hut.ki h)).resid.fderiv_right (m := 0) (by decide)).continuousAt.comp u).clm_apply
    ((p.measure_ok v).cd.continuous.continuousAt.prodMk (j2c _ d))

end Pod

/-- Open room for a launch, away from FIR sensors, with bounded time. -/
def Court (b : Scope e n) (U : Set (V 4)) : Prop :=
  (∀ y ∈ b.τ.scene.sensors, y ∉ U) ∧ ∃ C, ∀ x ∈ U, |x 0| < C

structure Fire (b : Scope e n) (M : Mold) (U : Set (V 4)) (j : Burst) : Prop
    extends b.Ignites M U j where
  court : b.Court U

def Burst.cloud (j : Burst) : Hy (Ground (EAlg.Ten ℝ)) :=
  Ground.curry j.trace

lemma brass_two (θ : Turf) : 2 ≤ brass θ := by unfold brass; omega

namespace Fire

variable (i : b.Fire M U j)
include i

lemma cloud_jet (x) :
    JetAt j.σ.poly (brass e.θ) 1 j.cloud.uncurry x := by
  simp only [Burst.cloud, Ground.uncurry_curry]
  exact (i.jet x).of_le (.of_forall (Nat.le_add_right ..))

lemma cloud_class : Ev (j.cloud.Class (brass e.θ) univ) :=
  ev_forall.mpr fun t => ev_imp.mpr fun _ => ev_forall.mpr fun y => (i.cloud_jet (tx t y)).cd

lemma cloud_support : Ev (∀ x ∉ U, j.cloud.uncurry =ᶠ[𝓝 x] 0) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun m => ?_
  have h : Ev (x ∉ tsupport j.trace) :=
    ev_not.mpr (fun c => (ev_not.mp m) (i.struck c))
  simp only [Burst.cloud, Ground.uncurry_curry]
  exact h.mono fun k => notMem_tsupport_iff_eventuallyEq.mp k

omit i in
lemma approx_in {S : Set (V 4)} {x : V 4} {f : V 4 → EAlg.Ten ℝ}
    (h : x ∈ closure S) (c : ContinuousAt f x) :
    ∃ y ∈ S, ‖f x‖ ≤ 2 * ‖f y‖ := by
  by_cases hx : ‖f x‖ = 0
  · obtain ⟨y, _, hy⟩ := mem_closure_iff_nhds.mp h _ univ_mem
    exact ⟨y, hy, hx ▸ by positivity⟩
  have k := (norm_nonneg _).lt_of_ne (Ne.symm hx)
  obtain ⟨y, m, hy⟩ := mem_closure_iff_nhds.mp h _
    (c.norm (Ici_mem_nhds (half_lt_self k)))
  exact ⟨y, hy, (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mp m⟩

variable [Cal.SiteCore] [Tracks] [Cusp.Engine]
variable {x : Hy (V 4)}

lemma cloud_error (p : b.Pod) (h : Ev (x ∈ closure b.inside)) :
    Rapid j.σ ((b.pushF j.cloud).uncurry x - j.f.uncurry x) := by
  let r : Hy (V 4 → EAlg.Ten ℝ) := (b.pushF j.cloud).uncurry - j.f.uncurry
  obtain ⟨y, hy⟩ := ev_exists.mp (((i.cloud_class.and i.tame.profile).and h).mono fun g =>
    approx_in (f := r) g.2 ((p.push_cont (g.1.1.of_le (brass_two _))
      (p.hut.closure_inside ▸ g.2)).sub g.1.2.cd.continuous.continuousAt))
  have heart := hy.mono fun g => p.hut.inside_heart g.1
  have k : Rapid j.σ (r y) := by
    refine Rapid.of_eq ?_ (i.hits heart)
    refine (i.cloud_support.and heart).mono fun g => ?_
    dsimp only [r, Pi.sub_apply]
    rw [p.push_at (fun z hz => g.1 _ (i.court.1 z hz)) g.2.1, Burst.cloud, Ground.uncurry_curry]
  have d : ‖r x‖ ≲ 2 * ‖r y‖ :=
    .of_le (.of_forall (norm_nonneg _)) (hy.mono fun g => g.2)
  unfold Rapid at k
  change ‖r x‖ ≺[j.σ.poly] 1
  ugrow [k, d]

end Fire

lemma brief_vol [Ground.RegAPI] {β} {f : Hy (Ground (EAlg.Ten ℝ))} (hf : TameBrief β f)
    (b : Scope e n) (T : Set ℝ) :
    Drive.accel f ≲g[β, b.τ.vol e.θ.mid T 1] 1 := by
  let k := e.θ.S + 80
  obtain ⟨C, -, dr⟩ := drum_of_iso (θ := e.θ) (n := k) (j := e.θ.mid)
    (by unfold k; omega) (by unfold Turf.mid k; push_cast; linarith)
  obtain ⟨c, ok, pos, bd⟩ := β.uniform (fun _ => True) (jnorm (k+1) f.uncurry)
    (fun _ => 1) (fun x _ => by simpa using ((hf.full 0).jets x (k+1)).bound)
  refine ⟨C*c, ?_, β.bound_one.mpr (β.mul (β.const _) ok)⟩
  filter_upwards [pos, bd, hf.profile] with i pos bd h
  have vol := dr (periods h) ((Ground.Iso_jnorm_iff .univ (classes h _)).mpr
    ⟨pos.le, fun x _ => by simpa [abs_of_nonneg (jnorm_nonneg ..)] using bd x trivial⟩)
  exact volume_restrict (volume_accel vol) (subset_univ _)

variable [Tracks]

abbrev cinder (b : Scope e n) (j : Burst) : Hy (Song e.θ) := b.ret j.f

variable {a d : ℝ}

structure Burn (b : Scope e n) (M : Mold) (U : Set (V 4)) (j : Burst) (a d : ℝ) :
    Prop extends b.Fire M U j where
  lt : a < d
  start : b.τ.Start true a
  low : ∃ a', a < a' ∧ Ev (Past a' j.f)
  high : Ev (Future d j.f)
  clock : ∀ x ∈ U, x 0 ∈ Ioo a d

variable [Cal.SiteCore] [Cusp.Engine]

lemma Fire.burn (i : b.Fire M U j) (p : b.Pod) (T) :
    ∃ a < T, ∃ k : ℤ, T < k * b.P ∧ b.Burn M U j a (k * b.P) := by
  obtain ⟨m, hm⟩ := i.tame.past
  obtain ⟨f, hf⟩ := i.tame.future
  obtain ⟨C, width⟩ := i.court.2
  obtain ⟨a, h, s⟩ := p.early (min T (min m (-C)))
  simp only [lt_min_iff] at h
  obtain ⟨k, hk⟩ := exists_int_gt (max T (max f C) / b.P)
  rw [div_lt_iff₀ p.pos, max_lt_iff, max_lt_iff] at hk
  refine ⟨a, h.1, k, hk.1, i, h.1.trans hk.1, s, ⟨m, h.2.1, hm⟩, ?_, fun x hx => ?_⟩
  · exact hf.mono fun g => g.mono hk.2.1.le
  · obtain ⟨l, r⟩ := abs_lt.mp (width x hx)
    exact ⟨h.2.2.trans l, r.trans hk.2.2⟩

omit [Tracks] [Cal.SiteCore] [Cusp.Engine] in
lemma vanish {β : Budget} {x y z : Hy ℝ} (h : x ≲[β] y) (g : y ≺[β] z) : x ≺[β] z :=
  fun k => g (k.trans h)

namespace Burn

variable (i : b.Burn M U j a d) (p : b.Stand)
include i p

lemma played : Ev (b.Played j.f (b.cinder j)) := i.tame.ret.mono fun h => p.macros.ret h

lemma class_high : Ev ((b.cinder j).u.Class (brass e.θ) univ) := by
  have hi : brass e.θ ≤ e.θ.S / 10 := by
    unfold brass Cusp.buffer Cusp.N
    upar at p.valid.tower
  exact (i.played p).mono fun h => h.profile.class.of_le hi

section
variable [Ground.RegAPI] [StateAPI]

lemma price :
    ∃ c : Hy ℝ, c ≲[j.σ.poly] 1 ∧
      Ev (Body.volume e.θ (Icc a d) (b.cinder j).body c ∧
          stGauge e.θ e.θ.mid (b.τ.slice d (b.cinder j)) c) := by
  obtain ⟨H, desk⟩ := p.ready.desk i.lt i.start p.ready.mid one_pos
  obtain ⟨m, hm, lo⟩ := i.low
  obtain ⟨c, v, cheap⟩ := brief_vol i.tame b (Icc a d)
  refine ⟨H*c, by ugrow [cheap], ?_⟩
  filter_upwards [lo, v, i.played p, i.tame.ret] with k lo v play ret
  rw [← play.drive] at v
  have s := p.ready.restrict play.plays.1 (subset_univ (Icc a d)) .univ i.start.stage
  obtain ⟨body, sl⟩ := desk.bound s v (by
    rw [show b.τ.slice a (b.cinder j) = 0 from ((p.playback ret).zero a (lo.mono hm.le).mute).1]
    exact StateAPI.st_valid.mono StateAPI.st_valid.zero (Take.vol_valid.nonneg v))
  exact ⟨body, sl d ⟨i.lt.le, le_rfl⟩⟩

lemma paid_slice :
    b.τ.slice d (b.cinder j) ≲g[j.σ.poly, stGauge e.θ e.θ.mid] 1 :=
  let ⟨c, k, v⟩ := i.price p
  ⟨c, v.mono fun h => h.2, k⟩

lemma paid_jet {x : Hy (V 4)} (ht : Ev (x 0 ∈ Icc a d)) :
    JetAt j.σ.poly (brass e.θ) 1 (b.cinder j).u.uncurry x := by
  obtain ⟨c, k, v⟩ := i.price p
  refine ⟨(i.class_high p).mono (fun g => g.at trivial),
    Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_) k⟩
  have hi : brass e.θ ≤ e.θ.S * 97 / 100 := by
    unfold brass Cusp.buffer Cusp.N
    upar at p.valid.tower
  filter_upwards [v, i.class_high p, ht] with l v g ht
  exact ((Ground.Iso_jnorm_iff (.Icc i.lt) (g.mono (subset_univ _))).mp
    (Ground.Iso_of_le v.1.1 hi)).2 _ ht
end

lemma cinder_start : Ev (∀ t ≤ a, (b.cinder j).u t = 0 ∧ (b.cinder j).slots t = 0) := by
  obtain ⟨r, lt, off⟩ := i.low
  exact (i.tame.ret.and off).mono fun h => p.macros.ret_zero h.1 (h.2.mono lt.le)

lemma cinder_first :
    Ev (∀ x : V 4, x 0 = a → (b.cinder j).u.uncurry =ᶠ[𝓝 x] 0) := by
  obtain ⟨r, lt, off⟩ := i.low
  refine (i.tame.ret.and off).mono fun h x hx => ?_
  exact ((continuous_apply 0).continuousAt.eventually (Iic_mem_nhds (hx.trans_lt lt))).mono fun y hy =>
    congrFun (p.macros.ret_zero h.1 h.2 _ hy).1 _

variable [Ground.RegAPI] [StateAPI]

lemma local_wave :
    Life.Local j.σ.poly b.τ true b.inside (Icc a d) (brass e.θ) ((b.cinder j).u - j.cloud) where
  smooth := ((i.class_high p).and i.cloud_class).mono fun h =>
    (h.1.sub h.2).mono (subset_univ _)
  bound x _ ht := ((i.paid_jet p ht).sub (i.cloud_jet x)).bound
  resid x h _ := by
    refine Rapid.of_eq ?_ (Rapid.neg (i.cloud_error p.toPod h))
    filter_upwards [i.class_high p, i.cloud_class, i.played p, h] with _ v c g hx
    rw [p.linF, p.push_sub (c.of_le (brass_two _)) (v.of_le (brass_two _)), neg_sub,
        ← g.dF (p.hut.ki (p.hut.closure_inside ▸ hx))]
    rfl

variable [LifeAPI]

lemma error :
    TinyWave j.σ.poly b.inside (Icc a d) (brass e.θ - 1) ((b.cinder j).u - j.cloud) := by
  obtain ⟨_, ward⟩ := p.hut.ward
  have w := ward.mono (subset_univ (Icc a d))
  refine (LifeAPI.license p.clear _).wave i.lt (.of_forall i.start) (.of_forall w.toYard)
    (fun _ => .of_forall w.hears) (by unfold brass; omega) (i.local_wave p) ?_
  apply TinyPair.of_zero
  filter_upwards [i.cinder_first p, i.cloud_support] with _ v c
  intro y _
  have g := (v (tx a y) rfl).sub (c _ (fun h => (i.clock _ h).1.false))
  rw [sub_self] at g
  rw [Ground.fst_pair, Ground.snd_pair]
  refine ⟨g.eq_of_nhds, ?_⟩
  have t : ContinuousAt (tx · y) a := continuousAt_id.tx continuousAt_const
  exact (g.comp_tendsto t).deriv_eq.trans (deriv_const _ _)

lemma residue {x : Hy (V 4)} (h : Ev (x ∈ b.closedInside))
    (ht : Ev (x 0 ∈ Icc a d)) :
    jnorm (brass e.θ - 1) ((b.cinder j).u.uncurry - j.trace) x ≺[j.σ.poly] 1 := by
  rw [← p.hut.closure_inside] at h
  have r := i.error p x h ht
  change jnorm _ ((b.cinder j).u.uncurry - (Ground.curry j.trace).uncurry) x ≺[j.σ.poly] 1 at r
  simpa only [Ground.uncurry_curry] using r

lemma residue_val {x : Hy (V 4)} (h : Ev (x ∈ b.closedInside))
    (ht : Ev (x 0 ∈ Icc a d)) :
    Rapid j.σ ((b.cinder j).u.uncurry x - j.trace x) := by
  have g := i.residue p h ht
  refine vanish (.of_le (.of_forall (norm_nonneg _)) ?_) g
  exact .of_forall (norm_le_jnorm _ ((b.cinder j).u.uncurry - j.trace) _)

lemma away {x : Hy (V 4)} (h : Ev (x ∈ b.closedInside))
    (ht : Ev (x 0 ∈ Icc a d)) (off : Ev (x ∉ U)) :
    jnorm (brass e.θ - 1) (b.cinder j).u.uncurry x ≺[j.σ.poly] 1 := by
  rw [← p.hut.closure_inside] at h
  refine vanish (.of_ev_eq ?_) (i.error p x h ht)
  exact (i.cloud_support.and off).mono fun g =>
    jnorm_congr (show (b.cinder j).u.uncurry =ᶠ[𝓝 x] (b.cinder j).u.uncurry - j.cloud.uncurry by
      simpa using EventuallyEq.sub (EventuallyEq.refl _ (b.cinder j).u.uncurry) (g.1 x g.2).symm)

end Burn

open scoped _root_.ContDiff
open Laser.Dual.Receipt

omit [Tracks] [Cusp.Engine] [Cal.SiteCore] in
/-- For tip traces one can approach strictly from the lower smooth side,
retaining all temporal jets. -/
lemma trace_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℝ × ℝ → E} (hf : Continuous f)
    (h : ∀ {t} (x d : Hy ℝ), Near (𝓝 t) x → Near (𝓝[<] 0) d →
      AllJetAt .base 1 f (x, d)) :
    ContDiff ℝ ∞ (fun t => f (t, 0)) := by
  obtain ⟨d, hd⟩ := exists_near (𝓝[<] (0:ℝ))
  have z := hd.mono nhdsWithin_le_nhds
  let g : Hy (ℝ → E) := fun t => f (t, d)
  have eq : cshadow g = fun t => f (t, 0) :=
    funext fun t => Tendsto.limUnder_eq (((Near.const t).prodMk z).map hf.continuousAt)
  rw [← eq]
  refine contDiff_iff_contDiffAt.mpr fun t => (tends_cshadow ?_).contDiffAt
  exact fun x hx => ((AllJetAt.of_near contDiffAt_id hx).prodMk
    (.const (AllJetAt.of_near contDiffAt_id z).val)).comp_left (h x d hx hd)

namespace Pod

variable [Gear.Climate] [RegularityAPI] (p : b.Pod) (v : Vocal b.s b.τ M)

include v

section
omit [Cal.SiteCore]

lemma sm_frame : ContDiff ℝ ∞ b.τ.frame := (RegularityAPI.sounds v).smooth_slots.fst
lemma sm_chart : ContDiff ℝ ∞ (Frame.chart b.τ.frame) :=
  contDiff_iff_contDiffAt.mpr fun _ => Frame.cd_chart (sm_frame v).contDiffAt
lemma sm_tip : ContDiff ℝ ∞ b.tip := by
  rw [funext b.tip_chart]
  exact (sm_chart v).comp (contDiff_id.tx contDiff_const)

end

include p

lemma sm_flat : ContDiff ℝ ∞ b.flatten :=
  contDiff_iff_contDiffAt.mpr fun _ => Frame.cd_unchart (sm_frame v).contDiffAt (p.hut.frame_ok _)

lemma field_below {x : V 4} {y : Hy (V 4)} (n : Near (𝓝 x) y)
    (m : Ev (b.flatten y ∈ (b.sector M).lower)) :
    AllJetAt .base 1 b.τ.u.uncurry y := by
  have w := RegularityAPI.sounds v
  apply ((AllJetAt.of_near (p.sm_flat v).contDiffAt n).comp_left (w.whole.lower w.valid _ m)).congr
  exact .of_forall (.of_forall fun x => congrArg _ (Frame.chart_unchart (p.hut.frame_ok _)).symm)

lemma field_trace (l) (len : List.length l ≤ depth e.θ) :
    ContDiff ℝ ∞ (fun t => pds l b.τ.u.uncurry (b.tip t)) := by
  have high : depth e.θ ≤ e.θ.xt / 10 := by
    unfold Turf.xt depth Cusp.N
    upar at p.valid.tower
  have c : Continuous (pds l b.τ.u.uncurry) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((p.basic.smooth.at trivial).pds l (m := 0) (by simpa using len.trans high)).continuousAt
  let g (z : ℝ × ℝ) := Frame.chart b.τ.frame (tx z.1 (tx z.2 0))
  have s : ContDiff ℝ ∞ g := (sm_chart v).comp (contDiff_fst.tx (contDiff_snd.tx contDiff_const))
  have eq (t) : b.tip t = g (t, 0) := by simp [g, b.tip_chart]
  rw [funext eq]
  apply trace_smooth (c.comp s.continuous)
  intro t x d nx nd
  have z := nx.prodMk (nd.mono nhdsWithin_le_nhds)
  refine (AllJetAt.of_near s.contDiffAt z).comp_left
    ((p.field_below v (z.map s.continuous.continuousAt) ?_).pds l)
  have w : (b.sector M).Valid := v.built.core_valid
  exact (nd.mem (Ioo_mem_nhdsLT w.bot_neg)).mono fun h => by
    dsimp only [g]
    rw [flatten, Frame.unchart_chart (p.hut.frame_ok _)]
    refine ⟨trivial, ?_⟩
    simpa [Sector.lowerSpace, Sector.ρ] using And.intro w.R.1 h

lemma pile_smooth : ContDiff ℝ ∞ (pile b.τ.tip) := by
  refine (contDiff_const.prodMk ((contDiff_pi.mpr fun k => ?_).prodMk
    (contDiff_pi.mpr fun k => p.field_trace v _ (key_length k)))).prodMk
    (RegularityAPI.sounds v).smooth_slots
  exact (p.hut.right.smooth.localS.cd.pds _ (by norm_cast)).comp (sm_tip v)

lemma packed : Clear b.τ.tip := by
  intro t ht
  obtain ⟨C, _, h⟩ := ht
  obtain ⟨d, hd⟩ := exists_near_of_norm_le (x := t) (C := C) (by simpa using h)
  exact ⟨⟨_, good_of_fine p.basic.reg.toFine trivial, hd.map (p.pile_smooth v).continuous.continuousAt⟩,
    .of_near (p.pile_smooth v).contDiffAt hd⟩

end Pod

/-- Add regular trace hypotheses at the red tip. -/
structure Organ (b : Scope e n) : Prop extends b.Stand where
  sm_tip : ContDiff ℝ ∞ b.tip
  packed : Clear b.τ.tip

omit [Tracks] [Cusp.Engine] [Cal.SiteCore] in
lemma depth_le (θ : Turf) : depth θ ≤ brass θ - 1 := by
  unfold depth brass Cusp.buffer; omega

namespace Burn

variable (i : b.Burn M U j a d)
include i

/-- Transverse even on curves approaching the tip in C¹. -/
lemma sharp (p : b.Organ) {x y : Hy (V 4)} {u : Hy ℝ}
    (h : j.path.Halo (tx u x)) (g : ‖y - deriv b.tip (x 0)‖ ≺ 1) :
    Ev (x 0 ∈ Ioo a d) ∧ 1 ≲ j.path.p u ⬝ᵥ y := by
  obtain ⟨w, q, nw, nq, hw, t⟩ := i.path.halo h
  have e := nw.map ((p.sm_tip.continuous_deriv (by simp)).comp (continuous_apply 0)).continuousAt
  have z : Near (𝓝 0) (y - deriv b.tip (x 0)) :=
    near_nhds_iff.mpr (by simpa)
  have ny : Near (𝓝 (deriv b.tip (w 0))) y := by simpa using z.add e
  exact ⟨(nw.mem hw).mono (fun h => i.clock _ h), real_rev
    ((nq.prodMk ny).map (continuous_fst.dotProduct continuous_snd).continuousAt) t.ne'⟩

variable [Ground.RegAPI] [StateAPI] [LifeAPI]

lemma tip_error (p : b.Stand) (l) (len : List.length l ≤ depth e.θ)
    (t : Hy ℝ) (ht : Ev (t ∈ Icc a d)) :
    Rapid j.σ (pds l (b.cinder j).u.uncurry (b.tip t) -
      j.view (pds l (j.w.u j.path j.σ.K⁻¹) (b.tip t))) := by
  have short := len.trans (depth_le _)
  refine vanish (.of_le (.of_forall (norm_nonneg _)) ?_)
    (i.residue p (.of_forall (p.hut.tip t)) ht)
  filter_upwards [i.class_high p, (i.jet (b.tip t)).cd, (i.ink_jet (b.tip t)).cd] with _ c g w
  have u := c.at (z := b.tip t) trivial
  have v := norm_pds_le_jnorm ((u.of_le (by norm_cast; omega)).sub
    (g.of_le (by norm_cast; omega))) short
  rw [pds_fun_sub (l := l) (u.of_le (by norm_cast; omega)) (g.of_le (by norm_cast; omega)),
    Burst.trace, Function.comp_def, pds_clm_comp (l := l) j.view (w.of_le (by norm_cast; omega))] at v
  exact v

variable [LawAPI] [Register] [Cross.ProbeAPI] (p : b.Organ)

include p

lemma slots : Rapid j.σ ((b.cinder j).slots d) := by
  refine shard (v := (b.cinder j).tip) p.valid i.lt.le ?_ ?_ p.packed
    (fun _ ht => AllJetAt.of_compact isCompact_Icc (fun _ _ => p.sm_tip.contDiffAt) ht)
    i.gem.wave i.path.good (mid_inv _) rfl ((depth_le _).trans (by omega))
    ?_ j.view (i.tip_error p.toStand) ?_ ?_ ?_
  · refine (i.class_high p.toStand).mono fun c => Ready.mono
      ⟨p.basic.reg.toFine, p.basic.reg.base, .zero, ?_⟩ (subset_univ _)
    exact c.of_le (by unfold brass; omega)
  · exact Close.of_exact ((i.played p.toStand).mono fun h =>
      ((LawAPI.flow_iff p.basic .univ).mp h.plays.1).law.mono (subset_univ _))
  · intro t _ u h
    have g : ‖deriv b.tip t - deriv b.tip (b.τ.tip.tip t 0)‖ ≺ 1 := by
      change ‖deriv b.tip t - deriv b.tip t‖ ≺ 1
      simp only [sub_self, norm_zero]
      ugrow []
    obtain ⟨l, k⟩ := i.sharp p h g
    exact ⟨l, k, i.gem.tip h.1⟩
  · exact fun _ _ _ _ => Rapid.of_eq (.of_forall pds_zero) Rapid.zero
  · exact Rapid.of_eq ((i.played p.toStand).mono fun h => congrArg Drive.rates h.drive) Rapid.zero
  · exact Rapid.of_eq ((i.cinder_start p.toStand).mono fun h => (h a le_rfl).2) Rapid.zero

lemma tiny : TinyBlank j.σ.poly b.inside d (b.τ.slice d (b.cinder j)) := by
  have endJet (y : Hy (V 3)) (h : Ev (tx d y ∈ b.closedInside)) :=
    i.away p.toStand h (.of_forall ⟨i.lt.le, le_rfl⟩)
      (.of_forall fun hy => (i.clock _ hy).2.false)
  have f := i.played p.toStand
  have ticks : Ticks j.σ.poly b.τ (Icc a d) (b.cinder j) :=
    Ticks.of_tune _ (f.mono fun g => (LawAPI.flow_iff p.basic i.start.stage).mp
      (p.ready.restrict g.plays.1 (subset_univ _) .univ i.start.stage))
      (f.mono fun g => congrArg Drive.rates g.drive)
      (f.mono fun g => congrArg Drive.tape g.drive)
  have faint := (LifeAPI.license p.clear _).faint i.lt ticks
    ((i.class_high p.toStand).mono fun g => (g.of_le (by unfold brass; omega)).mono (subset_univ _))
    (.of_forall ⟨i.lt.le, le_rfl⟩) (i.slots p)
    (vanish (.of_le (.of_forall (jnorm_nonneg ..)) (.of_forall (jnorm_mono (by unfold brass; omega))))
      (endJet _ (.of_forall (p.hut.tip d))))
  refine faint.blank_iff.mpr fun y hy => ?_
  simp only [p.hut.closure_inside] at hy
  have g := endJet y hy
  refine ⟨vanish (.of_le (.of_forall (norm_nonneg _)) (.of_forall
    (norm_le_jnorm _ (b.cinder j).u.uncurry (tx d y)))) g,
    vanish (.of_le (.of_forall (norm_nonneg _)) ?_) g⟩
  refine (i.class_high p.toStand).mono fun c => ?_
  have one : 1 ≤ brass e.θ - 1 := by unfold brass; omega
  have cd := (c.of_le (Nat.sub_le _ 1)).at (z := tx d y) trivial
  change ‖deriv (fun t => (b.cinder j).u.uncurry (tx t y)) d‖ ≤ _
  rw [(hasDerivAt_tx_left (cd.differentiableAt (by norm_cast; omega))).deriv]
  exact norm_pds_le_jnorm (l := [0]) cd one

lemma trim :
    ∃ y : Hy (State e.θ), Ev (Blank b.inside d (b.τ.slice d (b.cinder j) - y)) ∧
      y ≲g[j.σ.poly, stGauge e.θ e.θ.mid] 1 ∧ y ≺₀g[j.σ.poly, stGauge e.θ e.θ.readLevel] 1 := by
  obtain ⟨_, w⟩ := p.hut.ward
  exact LifeAPI.trim (.of_forall w.roomy) w.pos
    (.of_forall (by
      intro _ x h
      have hi : tx d x ∈ closure b.inside := h
      have hy := p.hut.ki (x := tx d x) (p.hut.closure_inside ▸ hi)
      rwa [sp_tx] at hy))
    (by upar at p.valid.tower)
    (by unfold Turf.mid Turf.readLevel; linarith) (i.paid_slice p.toStand) (i.tiny p)

end Burn

omit [Tracks] [Cusp.Engine] in
lemma Hut.blank_shift (p : b.Hut) (t : ℝ) (k : ℤ) (z : State e.θ) :
    Blank b.inside (t + k * b.P) z ↔ Blank b.inside t z := by
  have eq (x) : tx (t + k * b.P) x ∈ b.closedInside ↔ tx t x ∈ b.closedInside := by
    simpa [← tx_add] using p.shift_closed k (tx t x)
  simp only [Blank, PairZero, p.closure_inside, eq]

section
variable [Ground.RegAPI] [StateAPI] [LifeAPI] [LawAPI] [Dual.Receipt.Register] [Cross.ProbeAPI]
  [Green.Cold] [Green.Dichotomy] [Cal.HeaderFace] [Geometry.Sheet.BasinAPI] [TransportAPI]

lemma Burn.cheap_get {k : ℤ} (i : b.Burn M U j a (k * b.P)) (p : b.Organ) :
    Rapid j.σ (b.f.get (b.τ.slice (k * b.P) (b.cinder j))) := by
  obtain ⟨y, hy, yp, yt⟩ := i.trim p
  have v : EvValid (stGauge e.θ e.θ.mid) := .of_forall StateAPI.st_valid
  have eq := (hy.and (v.sub (i.paid_slice p.toStand) yp).mem).mono fun h =>
    p.get_zero h.2 ((p.hut.blank_shift 0 k _).mp (by simpa using h.1))
  simp only [map_sub, sub_eq_zero] at eq
  obtain ⟨c, hc⟩ := p.deck.cost p.ready
  have bd : (⇑b.f.get) ≲g[j.σ.poly, (stGauge e.θ e.θ.readLevel).op Gauge.ofNorm] 1 :=
    ⟨c, .of_forall hc.get, by ugrow []⟩
  apply Rapid.of_eq eq
  have r := gbound_ofNorm_iff.mp (bd.apply_right yt)
  unfold Rapid
  ugrow [r]

variable [MotionAPI]

lemma Fire.cheap (i : b.Fire M U j) (p : b.Organ) : Rapid j.σ (b.B j.f) := by
  obtain ⟨_, _, k, _, u⟩ := i.burn p.toPod 0
  refine Rapid.of_eq ?_ ((u.cheap_get p).clm
    (LinearMap.toContinuousLinearMap (b.A ^ k).symm.toLinearMap))
  filter_upwards [u.high, i.tame.brief, u.played p.toStand] with _ hi h play
  have sl := p.ready.slice_shift play.plays.1 (by rw [play.tape]; exact .zero) k 0
  rw [zero_add, cinder, p.ret_shift h.ret] at sl
  change _ = (b.A ^ k).symm _
  symm
  rw [LinearEquiv.symm_apply_eq, ← p.toPod.B_shift h,
    p.B_future (h.shift _) (by simpa using hi.shift (k*b.P)), sl]

end

/-- After the burning slab: effective slice price modulo blanks. -/
structure Ash (b : Scope e n) (w : Song e.θ) (t c : ℝ) : Prop where
  flows : b.τ.Flows w
  mute : w.drive.Mute (Ici t)
  clear : ∃ z, Blank b.inside t (b.τ.slice t w - z) ∧ stGauge e.θ e.θ.readLevel z c

namespace Ash

variable {w : Song e.θ} {k : ℤ} {c : ℝ}

lemma start (h : b.Ash w (k*b.P) c) (p : b.Pod) : b.Ash (Song.shift b.P k w) 0 c where
  flows := p.ready.shift h.flows _
  mute := h.mute.shift (fun _ g => mem_Ici.mpr (le_add_of_nonneg_left g))
  clear := by
    rw [p.ready.slice_shift h.flows (by rw [show w.tape = 0 from h.mute.1]; exact .zero)]
    obtain ⟨z, hz, g⟩ := h.clear
    exact ⟨z, (p.hut.blank_shift 0 k _).mp (by simpa using hz), g⟩

variable [StateAPI] [LifeAPI]

omit [Cal.SiteCore] [Cusp.Engine] [LifeAPI] in
lemma nonneg {t} (h : b.Ash w t c) : 0 ≤ c :=
  StateAPI.st_valid.nonneg h.clear.choose_spec.2

lemma slab (h : b.Ash w 0 c) (p : b.Pod) {D}
    (desk : b.τ.Desk true 0 b.P e.θ.readLevel 1 D) :
    b.Ash w b.P (D*c) ∧
    ∀ t ∈ Icc 0 b.P, ∀ x, tx t x ∈ b.closedInside → ‖w.u t x‖ ≤ D*c := by
  obtain ⟨z, blank, g⟩ := h.clear
  have ini : b.τ.Start true 0 := by simpa using p.ready.start 0
  obtain ⟨s, flows, d, z0⟩ := p.ready.ivp p.pos ini p.ready.readLevel one_pos
    Take.vol_valid.zero_mem ⟨_, g⟩
  obtain ⟨body, slice⟩ := desk.bound flows
    (d.symm ▸ Take.vol_valid.mono Take.vol_valid.zero h.nonneg) (z0.symm ▸ g)
  obtain ⟨_, ward⟩ := p.hut.ward
  have v := ward.mono (subset_univ (Icc 0 b.P))
  have mute : (w-s).drive.Mute (Ici 0) := by rw [map_sub, d, sub_zero]; exact h.mute
  have silent := LifeAPI.silence (s := w-s) p.clear p.pos ini v.toYard
    (fun _ => v.hears) v.sees
    (Submodule.sub_mem _ (p.ready.short h.flows) flows)
    ⟨mute.2.1, mute.1, fun x _ ht => congrFun (mute.2.2 ht.1) _⟩
    (by rwa [map_sub, z0])
  have last := right_mem_Icc.mpr p.pos.le
  refine ⟨⟨h.flows, h.mute.mono (Ici_subset_Ici.mpr p.pos.le),
    _, ?_, slice _ last⟩, fun t ht x hx => ?_⟩
  · rw [← map_sub]
    exact silent.blank _ last
  · rw [← p.hut.closure_inside] at hx
    rw [show w.u t x = s.u t x from sub_eq_zero.mp (congrArg Prod.fst (silent.jet _ hx ht))]
    exact Ground.Iso_eval body.1 ht x

def Paid (b : Scope e n) (w : Song e.θ) (t c : ℝ) : Prop :=
  ∀ x, tx t x ∈ b.closedInside → ‖w.u t x‖ ≤ c

omit [StateAPI] [LifeAPI] in
lemma unshift (p : b.Pod) {t c'} (g : c ≤ c')
    (h : Paid b (Song.shift b.P k w) t c) : Paid b w (t + k*b.P) c' := by
  intro x hx
  exact (h x ((p.hut.shift_closed k _).mp (by simpa [← tx_add] using hx))).trans g

lemma price (h : b.Ash w 0 c) (p : b.Pod) {D}
    (desk : b.τ.Desk true 0 b.P e.θ.readLevel 1 D) {t} (ht : 0 ≤ t) :
    Paid b w t (Real.exp (D * (t + 1)) * c) := by
  obtain ⟨N, large⟩ := exists_nat_gt t
  have one : 1 ≤ b.P := p.ready.one
  have d : D ≤ Real.exp D := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp D)
  induction N generalizing w c t with
  | zero => exact False.elim ((not_lt.mpr ht) (by simpa using large))
  | succ N ih =>
    obtain ⟨g, low⟩ := h.slab p desk
    rcases le_total t b.P with e | e
    · exact fun x hx => (low t ⟨ht, e⟩ x hx).trans (mul_le_mul_of_nonneg_right
        (d.trans (Real.exp_le_exp.mpr (LE.le.trans_eq (le_add_of_nonneg_left
          (mul_nonneg desk.nonneg ht)) (by ring)))) h.nonneg)
    have g' : b.Ash w ((1:ℤ) * b.P) (D*c) := by simpa using g
    have r := ih (g'.start p) (sub_nonneg.mpr e) (by push_cast at large; linarith)
    have cost : Real.exp (D * (t - b.P + 1)) * (D * c) ≤ Real.exp (D * (t + 1)) * c := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left d (Real.exp_pos _).le).trans ?_) h.nonneg
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [mul_nonneg desk.nonneg (sub_nonneg.mpr one)]
    simpa using unshift p cost r

lemma growth (p : b.Pod) :
    ∃ D, 0 ≤ D ∧ ∀ k : ℤ, ∀ w c, b.Ash w (k*b.P) c → ∀ t, k*b.P ≤ t →
      Paid b w t (Real.exp (D * (t - k*b.P + 1)) * c) := by
  obtain ⟨D, desk⟩ := p.ready.desk p.pos (by simpa using p.ready.start 0)
    p.ready.readLevel one_pos
  refine ⟨D, desk.nonneg, fun k w c h t ht => ?_⟩
  simpa using unshift p le_rfl ((h.start p).price p desk (sub_nonneg.mpr ht))

end Ash

variable [Ground.RegAPI] [StateAPI] [LifeAPI] [LawAPI] [Register] [Cross.ProbeAPI]

/-- Late field values remain tiny on timescales logarithmic in frequency. -/
lemma Burn.post {k : ℤ} (i : b.Burn M U j a (k*b.P)) (p : b.Organ)
    {x : Hy (V 4)} (hx : Ev (x ∈ b.closedInside)) (ht : Ev (k*b.P ≤ x 0))
    (poly : ∀ D : ℝ, 0 ≤ D → Real.exp (D * (x 0 - k*b.P + 1)) ≲[j.σ.poly] 1) :
    Rapid j.σ ((b.cinder j).u.uncurry x) := by
  obtain ⟨_, blank, _, c, paid, tiny⟩ := i.trim p
  obtain ⟨D, d, growth⟩ := Ash.growth p.toPod
  refine vanish (.of_le (.of_forall (norm_nonneg _)) ?_)
    (show Real.exp (D * (x 0 - k*b.P + 1)) * c ≺[j.σ.poly] 1 by ugrow [poly D d, tiny])
  filter_upwards [i.played p.toStand, i.high, blank, paid, hx, ht] with _ play hi z g m t
  exact growth k _ c ⟨play.plays.1, by rw [play.drive]; exact hi.mute, _, z, g⟩
    _ t (sp x) (by simpa using m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
