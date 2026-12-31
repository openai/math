module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Compare
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.SeamLife
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Suppress

open scoped Names

open_stabilization_methods

/-!
# Suppression on a live region

See Cd3, Xp2. This file handles the seam step in wave realization.

After subtracting the model, a leading discrepancy is an approximate
homogeneous linearized wave. Such errors are negligible if they

* are approximate solutions on a live region,
* satisfy echo boundary conditions,
* have remainder aliasing (nearby, **to all orders in the probe
  frequency**, high-regularity state on the initial slice),
* and, if the station is not stable, are negligible at a fixed finite
  number of probes.

Use finite slab estimates to propagate any high-regularity aliases.
A full lifetime of propagation essentially erases the freedom exterior
to the region. Thus we get a global high-norm bound on a seam fault.
Then use seam spectral theory. At stable stations this kills everything.
Otherwise it reduces the discrepancy to a finite-dimensional space of
loops, which we detect by probes.

Using this suppression the actual cube can be identified, through the
order needed, from local leading-order comparisons (`Offer` and
`ModeOffer` at the end of this file).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section

noncomputable section

section
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Generic
open Set Branching.Stab SmoothBranching.Stab Stab.Life SmoothBranching.Ultra

open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf}

def level (θ : Turf) := θ.xt / 100
def high (θ : Turf) : ℝ := θ.S + 400

structure Range [Cusp.Engine] [Tracks] (τ : Take θ) (U : Set (V 4)) : Prop where
  clear : Life.Clear τ
  ready : τ.Ready
  ward : ∃ ε, Ward τ ε U univ
  life : ∃ n, 0 < n ∧ Catch τ (shore U 0) n
  same : shore U 0 ⊆ shore U τ.P
  inside (t) : shore U t ⊆ Ha.ki
  add {u v : Field} : u.Class 2 τ.slab → v.Class 2 τ.slab →
    EqOn (τ.linF true (u + v)) (τ.linF true u + τ.linF true v) τ.slab

structure Approx [Cusp.Engine] (τ : Take θ) (U : Set (V 4)) (s : Hy (Song θ)) : Prop where
  wave : Local poly τ true U τ.slab (level θ) s.u
  slots : Ev (s.tip.QClass 1 τ.slab)
  law : ∀ t : Hy ℝ, Ev (t ∈ τ.slab) → ‖deriv s.slots t - τ.tip.dfield s.tip t‖ ≺[poly] 1

/-- A high state shadow agreeing at low order. Doesn't assert high-order
agreement, or even that the song slice belongs to the state space. -/
structure Alias [Tracks] (τ : Take θ) (U : Set (V 4))
    (s : Hy (Song θ)) (x : Hy (State θ)) : Prop where
  high : x ≲g[poly, stGauge θ (Suppress.high θ)] 1
  small : TinyBlank poly U 0 (τ.slice 0 s - x)

structure Faded (τ : Take θ) (U : Set (V 4)) (v : Hy (Body θ)) : Prop where
  field (x : Hy (V 4)) : Ev (x 0 ∈ τ.slab) → Ev (x ∈ U) → ‖v.u.uncurry x‖ ≺[poly] 1
  slots (t : Hy ℝ) : Ev (t ∈ τ.slab) → ‖v.slots t‖ ≺[poly] 1

/-- A discrepancy family for the homogeneous problem at multiplier `z`.
For a real periodic discrepancy take `s` constant and only two indices.
Typically we have the stronger body-level shift, but at this stage only
slice echo matters. -/
structure Family [Cusp.Engine] [Tracks] (τ : Take θ) (U : Set (V 4))
    (z : ℂ) (S : Set ℂ) (s : ℂ → Hy (Song θ)) : Prop where
  loud : Real.exp (-τ.γ * τ.P) ≤ ‖z‖
  one : 1 ∈ S
  two : -Complex.I ∈ S
  twist (w) : w * z ∈ S ↔ w ∈ S
  wave (w) : w ∈ S → Approx τ U (s w)
  off (w) : w ∈ S → Ev ((s w).drive = 0)
  echo (w) : w ∈ S → Ev (τ.slice τ.P (s w) = τ.slice 0 (s (w * z)))
  aliases : ∃ y : Hy (Cx (State θ)), ∀ w ∈ S, Alias τ U (s w) (y w)

variable {τ : Take θ} {U : Set (V 4)} {z : ℂ} {S : Set ℂ}

lemma level_ok (h : θ.Valid) : Cusp.buffer θ + 10 ≤ level θ := by
  unfold Cusp.buffer Cusp.N level Turf.xt
  upar at h.tower

lemma high_gt : θ.high < high θ := by
  unfold Turf.high high
  gcongr
  norm_num

lemma high_level (h : θ.Valid) : θ.Level θ.roof (high θ) := by
  unfold Turf.Level Turf.bottom high
  constructor <;> upar at h.tower

section
open scoped SmoothBranching.FilterAll
variable [Cusp.Engine] [Tracks] (r : Range τ U)
include r

private lemma lin_sub {u v : Field} (hu : u.Class (level θ) τ.slab)
    (hv : v.Class (level θ) τ.slab) {x : V 4} (hx : x 0 ∈ τ.slab) :
    (τ.linF true (u - v)).uncurry x =
      (τ.linF true u).uncurry x - (τ.linF true v).uncurry x := by
  have jl : 2 ≤ level θ := by have := level_ok r.ready.valid; omega
  have a := r.add ((hu.sub hv).of_le jl) (hv.of_le jl) hx
  rw [sub_add_cancel] at a
  exact (eq_sub_iff_add_eq).mpr (congrFun a (sp x)).symm

lemma Approx.sub {u v : Hy (Song θ)} (p : Approx τ U u) (q : Approx τ U v) :
    Approx τ U (u - v) where
  wave := {
    smooth := (p.wave.smooth.and q.wave.smooth).mono fun h => h.1.sub h.2
    bound x hx ht := by
      refine Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_)
        ((p.wave.bound x hx ht).add (q.wave.bound x hx ht))
      exact filter_all _ => jnorm_sub ((¡(p.wave.smooth)).at ¡ht) ((¡(q.wave.smooth)).at ¡ht)
    resid x hx ht := Negligible.congr (filter_all _ =>
      congrArg _ (lin_sub r ¡(p.wave.smooth) ¡(q.wave.smooth) ¡ht))
      (Negligible.norm_sub (p.wave.resid x hx ht) (q.wave.resid x hx ht))
  }
  slots := (p.slots.and q.slots).mono fun h t ht => (h.1 t ht).sub (h.2 t ht)

  law t ht := by
    refine Negligible.congr ?_ (Negligible.norm_sub (p.law t ht) (q.law t ht))
    filter_upwards [p.slots, q.slots, ht] with i h k ht
    have du : DifferentiableAt ℝ u.slots t := (h _ ht).differentiableAt (by norm_num)
    have dv : DifferentiableAt ℝ v.slots t := (k _ ht).differentiableAt (by norm_num)
    congr 1
    rw [map_sub, LinearMap.map_sub, Pi.sub_apply, sub_sub_sub_comm _ (τ.tip.dfield u.tip t)]
    exact congrArg (· - _) (deriv_sub du dv)

lemma approx_flow [LawAPI] {s : Hy (Song θ)}
    (f : Ev (τ.FlowOn true τ.slab s)) (z : Ev (s.force = 0))
    (b : s.body ≲g[poly, Body.volume θ τ.slab] 1) :
    Approx τ U s := by
  have tun : Ev (τ.TuneOn true τ.slab s) :=
    f.mono fun h => h.tune r.clear.toBasic (fun _ => Or.inr ⟨_, _, rfl, .zero⟩)
  refine ⟨⟨tun.mono (·.smooth), ?_, ?_⟩, tun.mono (fun h => h.slots.of_le (by decide)), ?_⟩
  · obtain ⟨_, bb, c⟩ := b
    intro x _ ht
    refine Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_) c
    filter_upwards [tun, ht, bb] with i h ht b
    have iso := Ground.Iso_of_le b.1 (show level θ ≤ θ.S * 97 / 100 by
      unfold level Turf.xt; omega)
    exact ((Ground.Iso_jnorm_iff (.Icc r.ready.pos) h.smooth).mp iso).2 x ht
  · intro x hx ht
    refine Negligible.zero ?_
    filter_upwards [tun, z, hx, ht] with i h z hx ht
    have spx : sp x ∈ Ha.ki := r.inside (x 0) (by simpa [shore] using hx)
    have e := h.eqn _ ht spx
    rw [z] at e
    exact norm_eq_zero.mpr e
  · intro t ht
    exact Negligible.zero (filter_all _ =>
      norm_eq_zero.mpr (sub_eq_zero.mpr ((¡tun).law _ ¡ht).deriv))

private lemma advance [LifeAPI] {s : Hy (Song θ)}
    (h : Approx τ U s) (z : Ev (s.drive = 0))
    (ic : TinyBlank poly U 0 (τ.slice 0 s)) :
    Faded τ U s.body ∧ TinyBlank poly U 0 (τ.slice τ.P s) := by
  have ticks : Ticks poly τ τ.slab s :=
    ⟨z.mono (fun z => by rw [Song.rates, z, map_zero]),
      z.mono (fun z => by rw [Song.tape, z, map_zero]), h.slots, h.law⟩
  obtain ⟨ε, w⟩ := r.ward
  have w := w.mono (subset_univ τ.slab)
  obtain ⟨tiny, endpt⟩ := (LifeAPI.license r.clear poly).song
    r.ready.pos (.of_forall .zero)
    (.of_forall w.toYard) (fun _ => .of_forall w.hears) (.of_forall w.sees)
    (level_ok r.ready.valid) h.wave ticks ic
  refine ⟨⟨fun x ht hx => ?_, fun t ht => (endpt t ht).1.slots⟩, ?_⟩
  · exact Negligible.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_jnorm ..))
      (tiny x (hx.mono (fun hx => subset_closure hx)) ht)
  · have b := (endpt τ.P (.of_forall ⟨r.ready.pos.le, le_rfl⟩)).2
    exact ⟨b.1, fun x hx => b.2 x (hx.mono fun hx => r.same hx)⟩

end

/-! ## Alias propagation -/

lemma blank_congr {x y : Hy (State θ)}
    (h : TinyBlank poly U 0 x) (e : Ev (y = x)) :
    TinyBlank poly U 0 y :=
  ⟨Negligible.congr (e.mono fun e => by simp only [e]) h.1,
   h.2.congr (e.mono fun e => by simp only [e])⟩

lemma blank_sub {x y : Hy (State θ)}
    (h : TinyBlank poly U 0 x) (k : TinyBlank poly U 0 y) :
    TinyBlank poly U 0 (x - y) :=
  ⟨Negligible.norm_sub h.1 k.1, h.2.sub k.2⟩

lemma coef_bound {R : Hy ℝ → Hy ℝ → Prop} [GRel R poly] (M : ℝ) {x : Hy ℝ} (hx : R x 1) :
    R (M * x) 1 := by
  simpa only [mul_one] using GRel.mul_right (.const M) hx

section
variable [Tracks]

private structure Sol (τ : Take θ) (x : Hy (State θ)) (v : Hy (Song θ)) : Prop where
  flow : Ev (τ.FlowOn true τ.slab v)
  off : Ev (v.drive = 0)
  ic : Ev (τ.slice 0 v = x)

private lemma sol_exists (v : τ.Ready) {x : Hy (State θ)}
    (hx : Ev ((stGauge θ (high θ)).mem x)) :
    ∃ s, Sol τ x s := by
  obtain ⟨s, h⟩ := ev_exists.mp <| hx.mono fun hx => v.ivp (fb := true)
    v.pos .zero (high_level v.valid) one_pos ⟨_, Take.vol_valid.zero⟩ hx
  exact ⟨s, h.left, h.right.left, h.right.right⟩

private lemma Sol.sub {x y : Hy (State θ)} {s v : Hy (Song θ)}
    (h : Sol τ x s) (k : Sol τ y v) : Sol τ (x - y) (s - v) where
  flow := (h.flow.and k.flow).mono fun e => (τ.flowSpace ..).sub_mem e.1 e.2
  off := (h.off.and k.off).mono fun e => by rw [map_sub, e.1, e.2, sub_self]
  ic := (h.ic.and k.ic).mono fun e => by rw [map_sub, e.1, e.2]

variable [StateAPI]

private lemma Sol.next {x : Hy (State θ)} {v : Hy (Song θ)} (h : Sol τ x v) (r : τ.Ready) :
    Ev (τ.slice τ.P v = τ.A x) :=
  (h.flow.and (h.off.and h.ic)).mono fun e => by
    rw [r.step e.1, e.2.1, e.2.2, map_zero, add_zero]

private lemma Sol.bound {x : Hy (State θ)} {v : Hy (Song θ)} (h : Sol τ x v) (r : τ.Ready)
    {j} (hj : θ.Level θ.roof j)
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R poly]
    (hx : GBound R (stGauge θ j) x 1) :
    GBound R (Body.volume θ τ.slab) v.body 1 := by
  obtain ⟨M, d⟩ := r.desk (fb := true) r.pos .zero hj one_pos
  obtain ⟨_, hx, b⟩ := hx
  refine ⟨_, ?_, coef_bound M b⟩
  filter_upwards [hx, h.flow, h.off, h.ic] with i hx f off ic
  exact (d.bound f (off ▸ Take.vol_valid.zero_of_nonneg (st_valid.nonneg hx)) (ic ▸ hx)).1

private lemma A_bound (v : τ.Ready) {j} (hj : θ.Level θ.roof j)
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R poly] {x : Hy (State θ)}
    (hx : GBound R (stGauge θ j) x 1) :
    GBound R (stGauge θ j) (τ.A x) 1 :=
  let ⟨M, h⟩ := v.A_bound hj
  let ⟨_, e, b⟩ := hx
  ⟨_, e.mono fun g => h.2 g, coef_bound M b⟩

variable [Cusp.Engine] [LawAPI] [LifeAPI]
variable {s : ℂ → Hy (Song θ)}

/- Any high alias supplies an exact solution shadowing through
the slab, so it transfers. -/

private lemma track (r : Range τ U) (g : Family τ U z S s)
    {w} (hw : w ∈ S) {x : Hy (State θ)} (a : Alias τ U (s w) x)
    {v} (h : Sol τ x v) :
    Faded τ U ((s w).body - v.body) ∧ Alias τ U (s (w*z)) (τ.A x) := by
  have j := high_level r.ready.valid
  have app := approx_flow r h.flow (h.off.mono fun e => by rw [Song.force, e, map_zero])
    (h.bound r.ready j a.high)
  obtain ⟨f, b⟩ := advance r ((g.wave w hw).sub r app)
    (((g.off w hw).and h.off).mono fun e => by simp only [map_sub, e.1, e.2, sub_self])
    (blank_congr a.small (h.ic.mono fun e => by simp only [map_sub, e]))
  refine ⟨f, A_bound r.ready j a.high, blank_congr b ?_⟩
  filter_upwards [g.echo w hw, h.next r.ready] with i e e'
  simp only [map_sub, e, e']

end

section
variable [Tracks] [StateAPI] [Cusp.Engine]

variable [LifeAPI]

private lemma wipe (r : Range τ U) {n} (hn : 0 < n)
    (c : Catch τ (shore U 0) n) {x : Hy (State θ)}
    (h : x ≲g[poly, stGauge θ (high θ)] 1)
    (b : TinyBlank poly U 0 x) :
    (τ.A ^ n) x ≺₀g[poly, stGauge θ θ.high] 1 := by
  obtain ⟨ε, w⟩ := r.ward
  have gt : 100 ≤ θ.high := by unfold Turf.high; upar at r.ready.valid.tower
  obtain ⟨y, e, yh, yt⟩ := LifeAPI.trim (.of_forall w.roomy) w.pos
    (.of_forall (fun h => r.inside 0 h)) gt high_gt h b
  have ye (m : ℕ) : (τ.A ^ m) y ≺₀g[poly, stGauge θ θ.high] 1 := by
    induction m with
    | zero => rwa [pow_zero]
    | succ m ih => rw [pow_succ']; exact A_bound r.ready r.ready.high ih
  refine (ye n).congr ?_
  filter_upwards [e, (st_valid.evValid.sub h yh).mem] with i e e'
  have a := LifeAPI.wipe r.clear r.ready hn (w.mono (subset_univ _)) c
    (mem_st_down e' (high_level r.ready.valid).1) e
  exact (sub_eq_zero.mp ((map_sub ..).symm.trans a)).symm

end

private lemma pair_up {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) {x : Hy (Cx E)}
    (r : x.re ≺₀g[poly, p] 1) (i : x.im ≺₀g[poly, p] 1) :
    x ≺₀g[poly, p.cx] 1 :=
  let ⟨_, e, b⟩ := r
  let ⟨_, d, c⟩ := i
  ⟨_, (e.and d).mono fun h => by simpa only [Cx.pair_self] using hp.cx_pair h.1 h.2, GRel.add b c⟩

private lemma pair_down {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} {x : Hy (Cx E)} (h : x ≺₀g[poly, p.cx] 1)
    (w : ℂ) : x w ≺₀g[poly, p] 1 := by
  obtain ⟨_, e, b⟩ := h
  exact ⟨_, e.mono fun h => by rw [mul_comm]; exact Gauge.cx_apply h w, coef_bound ‖w‖ b⟩

section
variable [Tracks] [StateAPI] [Cusp.Engine] [LifeAPI] [LawAPI]

variable {s : ℂ → Hy (Song θ)} (r : Range τ U) (g : Family τ U z S s)
include r g

private lemma step {w} (hw : w ∈ S) {x : Hy (State θ)}
    (a : Alias τ U (s w) x) : Alias τ U (s (w*z)) (τ.A x) :=
  let ⟨_, h⟩ := sol_exists r.ready a.high.mem
  (track r g hw a h).2

/- Put aliases through a whole lifetime. A mismatch between aliases
of the same wave is tiny at low order in-region; such a mismatch is
wiped. So after this many iterations, aliases have globally negligible
fault. -/

private lemma pin_fault (w : ℂ) (hw : w ∈ S) :
    ∃ (x : Hy (Cx (State θ))) (v : ℂ), Alias τ U (s w) (x v) ∧
      Ev ((stGauge θ θ.mid).cx.mem x) ∧
      z • x - Cx.map τ.A x ≺₀g[poly, (stGauge θ θ.high).cx] 1 := by
  obtain ⟨n, hn, c⟩ := r.life
  obtain ⟨y, a⟩ := g.aliases
  let x : Hy (Cx (State θ)) := Cx.map (τ.A ^ n) y
  have tw (b : ℂ) (m : ℕ) : b * z^m ∈ S ↔ b ∈ S := by
    induction m with
    | zero => rw [pow_zero, mul_one]
    | succ m ih => rw [pow_succ, ← mul_assoc, g.twist, ih]
  have all (b : ℂ) (hb : b ∈ S) : Alias τ U (s (b * z^n)) (x b) := by
    suffices ∀ m : ℕ, Alias τ U (s (b * z^m)) ((τ.A ^ m) (y b)) from this n
    intro m
    induction m with
    | zero => rw [pow_zero, mul_one, pow_zero]; exact a b hb
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, pow_succ' τ.A]
      exact step r g ((tw b m).mpr hb) ih
  have fault (b : ℂ) (hb : b ∈ S) :
      x (b*z) - τ.A (x b) ≺₀g[poly, stGauge θ θ.high] 1 := by
    have k := a (b*z) ((g.twist b).mpr hb)
    have h := step r g hb (a b hb)
    refine (wipe r hn c (st_valid.evValid.sub k.high h.high) ?_).congr ?_

    · exact blank_congr (blank_sub h.small k.small) (.of_forall (sub_sub_sub_cancel_left ..).symm)
    · refine .of_forall ?_
      intro i
      rw [map_sub, ← Module.End.mul_apply, ← pow_succ, pow_succ']
      rfl
  have mem (b : ℂ) (hb : b ∈ S) : Ev ((stGauge θ θ.mid).mem (x b)) :=
    (all b hb).high.mem.mono fun h =>
      mem_st_down h (by unfold Turf.mid high; gcongr; norm_num)
  let v := w / z^n
  have zv : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le g.loud)
  have e : v * z^n = w := div_mul_cancel₀ _ (pow_ne_zero _ zv)
  have hv := (tw v n).mp (e.symm ▸ hw)
  exact ⟨x, v, e ▸ all v hv,
    ((mem _ g.one).and (mem _ g.two)).mono fun h => st_valid.cx_mem.mpr h,
    pair_up st_valid (fault _ g.one) (fault _ g.two)⟩

end

section
variable [Tracks] [StateAPI] [PinAPI]

private lemma near_wind (r : τ.Ready) (hz : Real.exp (-τ.γ * τ.P) ≤ ‖z‖)
    {x : Hy (Cx (State θ))} (mem : Ev ((stGauge θ θ.mid).cx.mem x))
    (fault : z • x - Cx.map τ.A x ≺₀g[poly, (stGauge θ θ.high).cx] 1) :
    ∃ e : Hy (Cx (Song θ)), Ev (τ.Wind z 0 e) ∧
      x - τ.datum e ≺₀g[poly, (stGauge θ θ.mid).cx] 1 := by
  obtain ⟨M, h⟩ := PinAPI.distance r ((Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right r.frost_gamma r.pos)).trans_le hz)
  have zv : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hz)
  obtain ⟨c, f, b⟩ := fault
  have ex : Ev (∃ e, τ.Wind z 0 e ∧ (stGauge θ θ.mid).cx (x - τ.datum e) (M*c)) := by
    filter_upwards [mem, f] with i m f
    obtain ⟨y, p, cost⟩ := h x m _ f
    have ym : (stGauge θ θ.mid).cx.mem y := by
      simpa only [sub_sub_cancel] using st_valid.cx.sub_mem m ⟨_, cost⟩
    obtain ⟨e, he, rfl⟩ := r.echo zv (.wind τ zv 0) (fun _ => by rw [map_zero]; exact .zero)
      ym (by rw [Take.fault, map_zero, map_zero, add_zero, p, sub_self])
    exact ⟨e, he, cost⟩
  obtain ⟨e, d⟩ := ev_exists.mp ex
  exact ⟨e, d.left, _, d.right, coef_bound M b⟩

end

lemma strict {x : Hy ℝ} (h : x ≺₀[poly] 1) : x ≺[poly] 1 :=
  h.elim Negligible.zero id

section
variable {u v : Hy (Body θ)}

lemma Faded.congr (h : Faded τ U u) (e : Ev (u = v)) : Faded τ U v where
  field x ht hx := Negligible.congr (e.mono fun e => by simp only [e]) (h.field x ht hx)
  slots t ht := Negligible.congr (e.mono fun e => by simp only [e]) (h.slots t ht)

lemma Faded.add (h : Faded τ U u) (k : Faded τ U v) : Faded τ U (u + v) where
  field x ht hx := Negligible.norm_add (h.field x ht hx) (k.field x ht hx)
  slots t ht := Negligible.norm_add (h.slots t ht) (k.slots t ht)

lemma Faded.of_cost (h : u ≺₀g[poly, Body.volume θ τ.slab] 1) : Faded τ U u :=
  let ⟨_, b, c⟩ := h
  ⟨fun x ht _ => Negligible.of_le (.of_forall (norm_nonneg _))
    ((b.and ht).mono fun h => Ground.Iso_eval h.1.1 h.2 (sp x)) (strict c),
   fun _ ht => Negligible.of_le (.of_forall (norm_nonneg _))
    ((b.and ht).mono fun h => Gauge.cube_apply h.1.2 h.2) (strict c)⟩

end

section
variable [Tracks] [StateAPI] [Cusp.Engine] [LifeAPI] [LawAPI] [PinAPI]
variable {s : ℂ → Hy (Song θ)} (r : Range τ U) (g : Family τ U z S s)
include r g

/-- Near an exact echo. This is a local/seam result despite the
globally defined echo and the possible lack of high regularity
of the original discrepancy. -/
lemma suppressed {w} (hw : w ∈ S) :
    ∃ (e : Hy (Cx (Song θ))) (u : ℂ), Ev (τ.Wind z 0 e) ∧
      Faded τ U ((s w).body - (e u).body) := by
  obtain ⟨x, u, a, m, f⟩ := pin_fault r g w hw
  obtain ⟨e, ew, c⟩ := near_wind r.ready g.loud m f
  obtain ⟨v, h⟩ := sol_exists r.ready a.high.mem
  have k : Sol τ (τ.datum e u) (e u) :=
    ⟨ew.mono (fun p => r.ready.short (p.2.2 u).1),
      ew.mono (fun p => congrArg (· u) (p.1.trans (map_zero _))), .of_forall rfl⟩
  have cost : v.body - (e u).body ≺₀g[poly, Body.volume θ τ.slab] 1 :=
    (h.sub k).bound r.ready r.ready.mid (pair_down c u)
  exact ⟨e, u, ew, ((track r g hw a h).1.add (.of_cost cost)).congr
    (.of_forall (sub_add_sub_cancel ..))⟩

lemma stable [Green.Cold] [Green.Dichotomy] (st : τ.Stable) {w} (hw : w ∈ S) :
    Faded τ U (s w).body := by
  obtain ⟨e, u, ew, d⟩ := suppressed r g hw
  exact d.congr <| ew.mono fun h => by
    simp only [st.wind_zero r.ready g.loud h]
    exact sub_zero _

end

/-! ## Finite pinning -/

private lemma determining {E I : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (d : I) (f : I → Module.Dual ℝ E) :
    ∃ p : Fin (Module.finrank ℝ (Module.Dual ℝ E)) → I, ∀ x,
      (∀ j, f (p j) x = 0) → ∀ i, f i x = 0 := by
  obtain ⟨b, hb, s, h⟩ := exists_linearIndependent ℝ (range f)
  have := h.finite
  let := Fintype.ofFinite b
  obtain ⟨e⟩ : Nonempty (b ↪ Fin (Module.finrank ℝ (Module.Dual ℝ E))) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact h.fintype_card_le_finrank)
  choose g hg using fun t : b => hb t.2
  refine ⟨Function.extend e g (fun _ => d), fun x k i => ?_⟩
  have sub : Submodule.span ℝ (range f) ≤ LinearMap.ker (Module.Dual.eval ℝ E x) := by
    rw [← s, Submodule.span_le]
    intro t ht
    let u : b := ⟨t, ht⟩
    have h := k (e u)
    rw [e.injective.extend_apply, hg u] at h
    exact h
  exact sub (Submodule.subset_span (mem_range_self i))

private lemma lift_back {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) : ∃ R : F →ₗ[ℝ] E, ∀ x, f (R (f x)) = f x := by

  obtain ⟨g, h⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨R, e⟩ := g.exists_extend
  refine ⟨R, fun x => ?_⟩
  rw [← e] at h
  exact congrArg Subtype.val (DFunLike.congr_fun h (f.rangeRestrict x))

variable {n : ℕ}

lemma currency {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) (f : V n →ₗ[ℝ] E) (hf : ∀ x, p.mem (f x))
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R poly] {x : Hy (V n)}
    (h : ∀ i, R (x i) 1) : GBound R p (f x) 1 := by
  have line (i) : GBound R p (x i • f (Pi.basisFun ℝ _ i)) 1 := by
    obtain ⟨_, b⟩ := hf (Pi.basisFun ℝ _ i)
    simpa only [mul_one] using hp.evValid.smul_left (h i) ⟨_, .of_forall b, .const _⟩
  refine (hp.evValid.sum (t := Finset.univ)
    (z := fun i => x i • f (Pi.basisFun ℝ _ i)) (fun i _ => line i)).congr (.of_forall ?_)
  intro j
  simpa only [map_sum, map_smul, Pi.basisFun_repr] using
    congrArg f ((Pi.basisFun ℝ (Fin n)).sum_repr x)

def reads (p : Pure.Probe θ 0) : Body θ →ₗ[ℝ] ℝ :=
  p.read ∘ₗ LinearMap.inr ..

def At (τ : Take θ) (V : Set (V 4)) : Pure.Probe θ 0 → Prop
  | .field t x _ => t ∈ τ.slab ∧ tx t x ∈ V
  | .slot t _ => t ∈ τ.slab
  | .coeff _ => False

lemma At.mono {V : Set (V 4)} {p : Pure.Probe θ 0} (h : At τ U p) (s : U ⊆ V) :
    At τ V p := by
  cases p with
  | field => exact ⟨h.1, s h.2⟩
  | _ => exact h

private lemma lin_small {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ) {x : Hy E} (h : ‖x‖ ≺[poly] 1) :
    f x ≺[poly] 1 := by
  let F := f.toContinuousLinearMap
  have e : f x ≲[poly] ‖F‖ * ‖x‖ := .of_abs_le (.of_forall fun {_} =>
    (F.le_opNorm x).trans (le_abs_self _))
  exact Negligible.down e (strict (coef_bound _ (.inr h)))

lemma Faded.read {u : Hy (Body θ)} (h : Faded τ U u) {p} (hp : At τ U p) :
    reads p u ≺[poly] 1 := by
  cases p with
  | field t x f =>
    apply lin_small f
    simpa only [Ground.uncurry_tx] using!
      h.field (tx t x) (.of_forall (by simpa using hp.1)) (.of_forall hp.2)
  | slot t f => exact lin_small f (h.slots t (.of_forall hp))
  | coeff i => exact Fin.elim0 i

private lemma vanish {u : Hy (Body θ)}
    (h : Ev (∀ p, At τ U p → reads p u = 0)) :
    Faded τ U u where
  field x ht hx := by
    apply Negligible.zero
    filter_upwards [h, ht, hx] with i h ht hx
    exact norm_eq_zero.mpr ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp
      (fun f => h (.field (x 0) (sp x) f) ⟨ht, by simpa using hx⟩))
  slots t ht := Negligible.zero <|
    (h.and ht).mono fun k => norm_eq_zero.mpr ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp
      (fun f => k.1 (.slot t f) k.2))

structure Pinning [Tracks] (τ : Take θ) (U : Set (V 4)) (ps : Fin n → Pure.Probe θ 0) :
    Prop where
  valid (i) : At τ U (ps i)
  kills {s : Hy (Song θ)} (e : Ev (τ.Loop 0 s)) (h : ∀ i, reads (ps i) s.body ≺[poly] 1) :
    Faded τ U s.body

lemma Pinning.mono [Tracks] {W : Set (V 4)} {ps : Fin n → Pure.Probe θ 0}
    (h : Pinning τ W ps) (w : U ⊆ W) (v : ∀ i, At τ U (ps i)) : Pinning τ U ps :=
  ⟨v, fun e hp =>
    let k := h.kills e hp
    ⟨fun x t hx => k.field x t (hx.mono fun h => w h), k.slots⟩⟩

/- Finite-dimensional sampling with no injectivity hypothesis.
Pins determine *all* evaluations on the region of interest. A
linear generalized inverse upgrades exact determination to the
tiny analogue (uniform over the region). -/

private lemma finite_pin {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (pos : 0 < τ.P)
    (f : E →ₗ[ℝ] Body θ) (hf : ∀ x, (Body.volume θ τ.slab).mem (f x)) :
    ∃ ps : Fin (Module.finrank ℝ (Module.Dual ℝ E)) → Pure.Probe θ 0,
      (∀ i, At τ U (ps i)) ∧ ∀ x : Hy E,
      (∀ i, reads (ps i) (f x) ≺[poly] 1) → Faded τ U (f x) := by
  let I := {p | At τ U p}
  obtain ⟨ps, d⟩ := determining
    (⟨.slot 0 0, ⟨le_rfl, pos.le⟩⟩ : I) (fun p => reads p ∘ₗ f)

  let p := LinearMap.pi fun i => reads (ps i) ∘ₗ f
  obtain ⟨g, hg⟩ := lift_back p
  refine ⟨fun i => ps i, fun i => (ps i).2, fun x h => ?_⟩
  have c : f (g (p x)) ≺₀g[poly, Body.volume θ τ.slab] 1 :=
    currency Body.volume_valid (f ∘ₗ g) (fun y => hf (g y)) (x := p x)
      (fun i => .inr (h i))
  have z : Faded τ U (f (x - g (p x))) := by
    refine vanish (.of_forall ?_)
    intro j q hq
    have e : p (x - g (p x)) = 0 := by rw [map_sub, hg, sub_self]
    exact d (x - g (p x)) (fun i => congrFun e i) ⟨q, hq⟩
  exact (z.add (.of_cost c)).congr (.of_forall (by intro; simp only [map_sub, sub_add_cancel]))

/-- Uniform sample count. Only in-region probes are used. -/
lemma pins [Tracks] [StateAPI] [PinAPI] (r : τ.Ready) :
    ∃ n, ∀ U, ∃ ps : Fin n → Pure.Probe θ 0, Pinning τ U ps := by
  let K := τ.loopKernel (0 : ℝ →ₗ[ℝ] Page)
  have mem (x) : x ∈ K ↔ τ.Loop 0 x.2 := Take.mem_loopKernel
  have : FiniteDimensional ℝ K := (PinAPI.loop r _ (fun _ => Page.wrap_zero)).fd
  let f := Song.body ∘ₗ LinearMap.snd .. ∘ₗ K.subtype
  have hf (x : K) : (Body.volume θ τ.slab).mem (f x) :=
    let ⟨_, b⟩ := ((mem _).mp x.2).volume r Page.wrap_zero
    ⟨_, Body.volume_restrict b (subset_univ _)⟩
  refine ⟨Module.finrank ℝ (Module.Dual ℝ K), fun U => ?_⟩
  obtain ⟨ps, v, k⟩ := finite_pin (U := U) r.pos f hf
  refine ⟨ps, v, ?_⟩
  intro s e h
  have ex : Ev (∃ x : K, f x = s.body) := e.mono fun h =>
    ⟨⟨(0, s), (mem _).mpr h⟩, rfl⟩
  obtain ⟨x, xe⟩ := ev_exists.mp ex
  exact (k x (fun i => Negligible.congr (xe.mono fun e => congrArg _ e) (h i))).congr xe

section
variable [Cusp.Engine] [Tracks] {s : Hy (Song θ)}

structure Test (τ : Take θ) (U : Set (V 4)) (s : Hy (Song θ)) extends Approx τ U s where
  echo : Ev (τ.slice τ.P s = τ.slice 0 s)
  alias' : ∃ x, Alias τ U s x

private lemma single (r : Range τ U) (h : Test τ U s) (z : Ev (s.drive = 0)) :
    Family τ U 1 {1, -Complex.I} (fun _ => s) where
  loud := by simpa using r.ready.unit
  one := Or.inl rfl
  two := Or.inr rfl
  twist _ := by rw [mul_one]
  wave _ _ := h.toApprox
  off _ _ := z
  echo _ _ := h.echo
  aliases := by
    obtain ⟨x, a⟩ := h.alias'
    refine ⟨Cx.pair x x, ?_⟩
    rintro w (rfl | rfl)
    · exact (show Alias τ U s (Cx.pair x x).re by simpa only [Cx.pair_re])
    · exact (show Alias τ U s (Cx.pair x x).im by simpa only [Cx.pair_im])

variable [StateAPI] [PinAPI] [LifeAPI] [LawAPI]

lemma pbh (r : Range τ U) {ps : Fin n → Pure.Probe θ 0} (k : Pinning τ U ps)
    (h : Test τ U s) (z : Ev (s.drive = 0))
    (p : ∀ i, reads (ps i) s.body ≺[poly] 1) :
    Faded τ U s.body := by
  obtain ⟨e, u, w, d⟩ := suppressed r (single r h z) (w := 1) (Or.inl rfl)

  have a : Faded τ U (e u).body := by
    refine k.kills (w.mono fun w => w.loop u) (fun i => ?_)
    have m := d.read (k.valid i)
    have neg : - reads (ps i) (s.body - (e u).body) ≺[poly] 1 :=
      Negligible.down (.of_abs_le (.of_forall (abs_neg _).le)) m
    exact Negligible.congr (.of_forall (by intro; simp [map_sub])) (Negligible.add (p i) neg)
  exact (d.add a).congr (.of_forall (sub_add_cancel ..))

lemma steady [Green.Cold] [Green.Dichotomy] (r : Range τ U) (st : τ.Stable)
    (h : Test τ U s) (z : Ev (s.drive = 0)) : Faded τ U s.body :=
  stable r (single r h z) st (Or.inl (Eq.refl 1))

end

private lemma tiny_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) {x : Hy E} (h : ‖x‖ ≺[poly] 1) : ‖a • x‖ ≺[poly] 1 :=
  Negligible.congr (.of_forall (norm_smul ..)) (strict (coef_bound ‖a‖ (.inr h)))

section
variable [Tracks] [StateAPI]

lemma Alias.sub {s t : Hy (Song θ)} {x y : Hy (State θ)}
    (a : Alias τ U s x) (b : Alias τ U t y) : Alias τ U (s-t) (x-y) where
  high := st_valid.evValid.sub a.high b.high
  small := blank_congr (blank_sub a.small b.small)
    (.of_forall (by intro; rw [map_sub, sub_sub_sub_comm]))

lemma Alias.smul {s : Hy (Song θ)} {x : Hy (State θ)}
    (a : Alias τ U s x) (c : ℝ) : Alias τ U (c • s) (c • x) where
  high := by simpa only [mul_one] using st_valid.evValid.smul (.const c) a.high
  small := by
    have b := a.small
    simp only [map_smul, ← smul_sub]
    exact ⟨tiny_smul c b.1, fun y hy => ⟨tiny_smul c (b.2 y hy).1, tiny_smul c (b.2 y hy).2⟩⟩

variable [Cusp.Engine] [LawAPI] [LifeAPI] [PinAPI] [Green.Cold] [Green.Dichotomy]

lemma mode (r : Range τ U) (st : τ.Stable) {s : Hy (Cx (Song θ))}
    (hz : Real.exp (-τ.γ * τ.P) ≤ ‖z‖)
    (h : ∀ w, Approx τ U (s w))
    (zero : ∀ w, Ev ((s w).drive = 0))
    (echo : ∀ w, Ev (τ.slice τ.P (s w) = τ.slice 0 (s (w*z))))
    (aliases : ∀ w, ∃ x, Alias τ U (s w) x) (w : ℂ) : Faded τ U (s w).body := by
  refine stable (S := univ) (s := fun w => s w) r
    ⟨hz, trivial, trivial, fun _ => Iff.rfl, fun v _ => h v, fun v _ => zero v,
      fun v _ => echo v, ?_⟩ st (mem_univ w)
  obtain ⟨x, a⟩ := aliases 1
  obtain ⟨y, b⟩ := aliases (-Complex.I)
  refine ⟨Cx.pair x y, fun v _ => ?_⟩
  have k : Alias τ U (Cx.pair s.re s.im v) (Cx.pair x y v) :=
    (a.smul v.re).sub (b.smul v.im)
  simpa only [Cx.pair_self] using k

end

/-! ## Stable subtraction

For fixed tape columns choose linear loop lift.
At poly-size coefficients, lifted loops subtract from tests.
-/

section
variable [Tracks]

structure Tour (τ : Take θ) (c : V n →ₗ[ℝ] Page) (f : V n →ₗ[ℝ] Song θ) : Prop where
  wraps (x) : Page.Wrap (c x)
  plays (x) : τ.Loop (c x) (f x)

variable [StateAPI]

lemma lift [Green.Cold] [Green.Dichotomy] [PinAPI] (r : τ.Ready) (st : τ.Stable)
    (c : V n →ₗ[ℝ] Page) (hc : ∀ x, Page.Wrap (c x)) :
    ∃ f, Tour τ c f := by
  let fst := LinearMap.fst ℝ (V n) (Song θ)
  have inj : ∀ x ∈ τ.loopKernel c, fst x = 0 → x = 0 := by
    rintro ⟨x, y⟩ k (e : x = 0)
    subst x
    exact Prod.ext rfl (st.loop_zero r (by simpa using Take.mem_loopKernel.mp k))
  let p := fst ∘ₗ (τ.loopKernel c).subtype
  have surj : Function.Surjective p := fun x =>
    let ⟨u, h, e⟩ := ((PinAPI.loop r c hc).pinned rfl fst inj).2 x
    ⟨⟨u, h⟩, e⟩
  obtain ⟨g, e⟩ := p.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr surj)
  refine ⟨LinearMap.snd .. ∘ₗ (τ.loopKernel c).subtype ∘ₗ g, hc, fun x => ?_⟩
  have eq : (g x).val.1 = x := DFunLike.congr_fun e x
  have h := Take.mem_loopKernel.mp (g x).property
  rw [eq] at h
  exact h

variable {c : V n →ₗ[ℝ] Page} {f : V n →ₗ[ℝ] Song θ}

omit [Tracks] [StateAPI] in
private lemma component {R : Hy ℝ → Hy ℝ → Prop} [GRel R poly]
    {x : Hy (V n)} (h : R ‖x‖ 1) (i : Fin n) : R (x i) 1 :=
  GRel.pre (.of_abs_le (.of_forall ((norm_le_pi_norm x i).trans (le_abs_self _)))) h

lemma Tour.cost (t : Tour τ c f) (r : τ.Ready)
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R poly] {x : Hy (V n)} (h : R ‖x‖ 1) :
    GBound R (Body.volume θ univ) (f x).body 1 :=
  currency Body.volume_valid (Song.body ∘ₗ f)
    (fun _ => (t.plays _).volume r (t.wraps _)) (component h)

lemma Tour.echo (t : Tour τ c f) (r : τ.Ready) (x) :
    τ.slice τ.P (f x) = τ.slice 0 (f x) := by
  have play := t.plays x
  rw [r.step (r.short play.2.2.1), play.1]
  exact (play.chorus.step r (Take.admit_loop (j := θ.mid) (t.wraps x)).spool).symm

lemma Tour.initial [Green.Fast] (t : Tour τ c f) (r : τ.Ready) (x) :
    (stGauge θ (high θ)).mem (τ.slice 0 (f x)) :=
  mem_st_down ((t.plays _).up r (t.wraps x)) (by
    unfold high Turf.roof; upar at r.valid.tower)

variable [Cusp.Engine] [LawAPI]

lemma Tour.test [Green.Fast] (t : Tour τ c f) (r : Range τ U)
    {x : Hy (V n)} (h : ‖x‖ ≲[poly] 1) : Test τ U (f x) where
  toApprox := by
    refine approx_flow r (.of_forall (r.ready.short (t.plays _).2.2.1))
      (.of_forall ?_) ((t.cost r.ready h).map (.of_forall
        (fun _ b => Body.volume_restrict b (subset_univ _))))
    intro i
    rw [Song.force, (t.plays x).1]
    rfl
  echo := .of_forall (t.echo r.ready x)
  alias' := ⟨_, currency st_valid (τ.slice 0 ∘ₗ f) (t.initial r.ready) (component h),
    .of_zero poly (.of_forall (by intro; simp only [LinearMap.comp_apply, sub_self]; exact .zero))⟩

omit [LawAPI] in
lemma Test.sub (r : Range τ U) {s v : Hy (Song θ)} (h : Test τ U s) (k : Test τ U v) :
    Test τ U (s - v) where
  toApprox := h.toApprox.sub r k.toApprox
  echo := (h.echo.and k.echo).mono fun e => by simp only [map_sub, e.1, e.2]
  alias' :=
    let ⟨_, a⟩ := h.alias'
    let ⟨_, b⟩ := k.alias'
    ⟨_, a.sub b⟩

lemma Tour.shadows [Green.Fast] [Green.Cold] [Green.Dichotomy] [PinAPI] [LifeAPI]
    (t : Tour τ c f) (r : Range τ U) (st : τ.Stable) {x : Hy (V n)} {s : Hy (Song θ)}
    (hx : ‖x‖ ≲[poly] 1) (h : Test τ U s) (e : Ev (s.drive = Drive.loop (c x))) :
    Faded τ U (s.body - (f x).body) :=
  steady r st (h.sub r (t.test r hx))
    (e.mono fun e => by simp only [map_sub, e, (t.plays x).1, sub_self])

end

/-! ## Upgrading to thermal comparison

An approximant can be patched exterior to the cap level in question;
this is useful for doing slice arithmetic with the flow API.
Here we keep track of agreement with the unpatched version, of regularity,
and extrapolate from the reference slab via echo.
-/

open Filter

def Agree (U : Set (V 4)) (v w : Hy (Body θ)) : Prop :=
  Ev (EqOn v.u.uncurry w.u.uncurry U) ∧ Ev (v.slots = w.slots)

structure Power (τ : Take θ) (v : Hy (Body θ)) : Prop where
  field (x : Hy (V 4)) : Ev (x 0 ∈ τ.slab) →
    JetAt poly (precision θ + 1) 1 v.u.uncurry x
  slots (t : Hy ℝ) : Ev (t ∈ τ.slab) →
    JetAt poly (precision θ + 1) 1 v.slots t

structure Arena [Tracks] [Cusp.Engine] (τ : Take θ) (U : Set (V 4)) : Prop
    extends Range τ U where
  open_set : IsOpen U
  again (x) : x ∈ U → ∀ n : ℤ, x - tx (n * τ.P) 0 ∈ U

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Regular with negligible value. -/
structure Low (θ : Turf) (f : Hy (E → F)) (x : Hy E) : Prop where
  jet : JetAt poly (precision θ + 1) 1 f x
  value : ‖f x‖ ≺[poly] 1

variable {f g : Hy (E → F)} {x : Hy E}

private lemma Low.congr (h : Low θ f x) (e : Ev (g =ᶠ[nhds x] f)) : Low θ g x :=
  ⟨h.jet.congr e, Negligible.congr (e.mono fun e => congrArg _ e.eq_of_nhds) h.value⟩

private lemma Low.add (h : Low θ f x) (k : Low θ g x) : Low θ (f + g) x :=
  ⟨h.jet.add k.jet, Negligible.norm_add h.value k.value⟩

private lemma Low.shift (d : Hy E) (h : Low θ f (x-d)) (e : Ev (∀ y, g y = f (y-d))) :
    Low θ g x := by
  have eq := e.mono fun a => congrArg norm (a x)
  refine ⟨?_, Negligible.congr eq h.value⟩
  refine (JetAt.comp_add_left (-d)
    (h.jet.congr_point (.of_forall (by intro; simp [sub_eq_add_neg, add_comm])))).congr ?_
  exact e.mono (fun a => .of_forall (fun y => by simpa only [sub_eq_add_neg, add_comm] using a y))

lemma amplify {d : ℝ} (hd : 0 < d) (h : ∀ y : Hy E, Ev (y ∈ Metric.ball x d) → Low θ f y) :
    Ev (ContDiffAt ℝ (precision θ) f x) ∧ jnorm (precision θ) f x ≺[poly] 1 := by
  have hx : Ev (x ∈ Metric.ball x d) := .of_forall (Metric.mem_ball_self hd)
  refine ⟨((h x hx).jet.of_le (.of_forall (Nat.le_succ _))).cd, strict ?_⟩
  apply ((InterpCone.of_ball hx).scale _).jnorm_little (.const (precision θ + 1))
    (fun y e => .inr (h y e).value) (fun y e => (h y e).jet)

  · exact .of_forall (Nat.lt_succ_self _)
  · exact poly.of_bound (.of_at d⁻¹ (.of_forall
      (by intro; rw [abs_one, abs_of_pos hd, inv_mul_cancel₀ hd.ne'])))

end

structure LowOn (U : Set (V 4)) (T : Hy ℝ → Prop) (v : Hy (Body θ)) : Prop where
  field (x : Hy (V 4)) : T (x 0) → Ev (x ∈ U) → Low θ v.u.uncurry x
  slots (t : Hy ℝ) : T t → Low θ v.slots t

abbrev Down (U : Set (V 4)) (v : Hy (Body θ)) := LowOn U (fun _ => True) v

variable {T : Hy ℝ → Prop} {v v' : Hy (Body θ)}

lemma LowOn.add (h : LowOn U T v) (h' : LowOn U T v') : LowOn U T (v+v') where
  field x t e := (h.field x t e).add (h'.field x t e)
  slots t p := (h.slots t p).add (h'.slots t p)

lemma LowOn.congr (h : LowOn U T v) (e : Ev (v = v')) : LowOn U T v' where
  field x t p := (h.field x t p).congr (e.mono fun e => by simp only [e]; exact .rfl)
  slots t p := (h.slots t p).congr (e.mono fun e => by simp only [e]; exact .rfl)

lemma LowOn.agree (h : LowOn U T v) (e : Agree U v v') (o : IsOpen U) : LowOn U T v' where
  field x t p := (h.field x t p).congr
    ((e.1.and p).mono fun a => a.1.symm.eventuallyEq_of_mem (o.mem_nhds a.2))
  slots t p := (h.slots t p).congr (e.2.mono fun e => e.symm.eventuallyEq)

lemma fit_std {t : Hy ℝ} (p : 0 < τ.P) (h : t ≲ 1) :
    ∃ n : ℤ, Ev (t - n*τ.P ∈ τ.slab) := by
  obtain ⟨C, c⟩ := bound_one_iff.mp h
  obtain ⟨n, hn⟩ := exists_nat_gt (C / τ.P)
  have i : Ev (t ∈ Icc (-(n*τ.P)) (n*τ.P)) :=
    c.mono fun a => abs_le.mp (a.trans ((div_lt_iff₀ p).mp hn).le)
  clear hn
  induction n with
  | zero =>
    refine ⟨0, i.mono fun a => ?_⟩
    have : t = 0 := by simpa using a
    rw [this, Int.cast_zero, zero_mul, sub_zero]
    exact ⟨le_rfl, p.le⟩
  | succ n ih =>
    have trich : Ev (t ∈ Icc (-(n*τ.P)) (n*τ.P) ∨ t ≤ -(n*τ.P) ∨ n*τ.P ≤ t) :=
      .of_forall (by
        intro
        rcases le_total (-(n*τ.P)) t with a|a
        · exact (le_total t _).imp (fun b => ⟨a, b⟩) Or.inr
        · exact Or.inr (Or.inl a))
    rcases ev_or.mp trich with a|a
    · exact ih a
    rcases ev_or.mp a with a|a
    · refine ⟨-n.succ, (i.and a).mono fun w => ?_⟩
      push_cast at w ⊢
      constructor <;> linarith only [w.1.1, w.2]
    · refine ⟨n, (i.and a).mono fun w => ?_⟩
      push_cast at w ⊢
      constructor <;> linarith only [w.1.2, w.2]

section
variable [Tracks] [Cusp.Engine] (a : Arena τ U)
include a

private lemma extend
    (h : ∀ t : Hy ℝ, T t → ∃ n : Hy ℤ,
      Ev (t - n*τ.P ∈ τ.slab) ∧
      LowOn U (fun t => Ev (t ∈ τ.slab)) (Body.shift τ.P n v)) :
    LowOn U T v where
  field x p e := by
    obtain ⟨n, m, k⟩ := h _ p
    have e' := e.mono (fun e => a.again x e n)
    refine Low.shift _ (k.field _ ?_ e') (.of_forall ?_)
    · simpa using m
    · intro i y
      rw [Body.u_shift]
      change v.u (y 0) (sp y) = v.u _ _
      have sp_eq : sp (y - tx (n*τ.P) 0) = sp y - sp (tx (n*τ.P) 0) := rfl
      simp [sp_eq]
  slots t p := by
    obtain ⟨n, m, k⟩ := h _ p
    exact Low.shift _ (k.slots _ m) (.of_forall (by
      intro i y; rw [Body.slots_shift]; simp only [sub_add_cancel]))

end

private lemma low_short (h : Faded τ U v) (p : Power τ v) :
    LowOn U (fun t => Ev (t ∈ τ.slab)) v :=
  ⟨fun x t e => ⟨p.field x t, h.field x t e⟩, fun t e => ⟨p.slots t e, h.slots t e⟩⟩

lemma Power.sub (p : Power τ v) (q : Power τ v') : Power τ (v-v') where
  field x e := (p.field x e).sub (q.field x e)
  slots t e := (p.slots t e).sub (q.slots t e)

lemma Agree.sub {u : Hy (Body θ)} (h : Agree U v v') : Agree U (v-u) (v'-u) :=
  ⟨h.1.mono (fun e _ hx => congrArg (· - _) (e hx)), h.2.mono (fun e => congrArg (· - u.slots) e)⟩

lemma volume_power_field (ok : θ.Valid)
    (b : v ≲g[poly, Body.volume θ univ] 1) (x : Hy (V 4)) :
    JetAt poly (precision θ+1) 1 v.u.uncurry x := by
  have j : precision θ+1+1 ≤ θ.S * 97 / 100 := by unfold precision; upar at ok.tower
  obtain ⟨_, e, c⟩ := b
  exact JetAt.of_bound c <| e.mono fun h =>
    let i := Ground.Iso_of_le h.1 j
    ⟨(Ground.Iso_class i isOpen_univ).at trivial, Ground.Iso_jnorm i isOpen_univ trivial⟩

lemma volume_power_slots (ok : θ.Valid)
    (b : v ≲g[poly, Body.volume θ univ] 1) (t : Hy ℝ) :
    JetAt poly (precision θ+1) 1 v.slots t := by
  have j : precision θ+1+1 ≤ θ.S * 96 / 100 := by unfold precision; upar at ok.tower
  obtain ⟨_, e, c⟩ := b
  exact JetAt.of_bound c <| e.mono fun h =>
    let i := Gauge.cube_of_le h.2 j
    ⟨(Ground.cube_contDiffOn i isOpen_univ).contDiffAt univ_mem,
      Ground.cube_jnorm i isOpen_univ trivial⟩

lemma Power.of_cost (ok : θ.Valid)
    (b : v ≲g[poly, Body.volume θ univ] 1) : Power τ v :=
  ⟨fun x _ => volume_power_field ok b x, fun t _ => volume_power_slots ok b t⟩

lemma LowOn.of_cost (ok : θ.Valid)
    (b : v ≺₀g[poly, Body.volume θ univ] 1) : LowOn U T v := by
  have f := volume_power_field ok b.bound
  have g := volume_power_slots ok b.bound

  obtain ⟨_, e, c⟩ := b
  exact ⟨fun x _ _ => ⟨f x, Negligible.of_le (.of_forall (norm_nonneg _))
      (e.mono fun h => Ground.Iso_eval h.1 trivial (sp x)) (strict c)⟩,
    fun t _ => ⟨g t, Negligible.of_le (.of_forall (norm_nonneg _))
      (e.mono fun h => Gauge.cube_apply h.2 trivial) (strict c)⟩⟩

lemma At.read_eq (e : Agree U v v') {p} (hp : At τ U p) :
    Ev (reads p v = reads p v') := by
  cases p with
  | field t x f =>
    exact e.1.mono fun h => congrArg f <| by simpa only [Ground.uncurry_tx] using! h hp.2
  | slot t f => exact e.2.mono fun h => congrArg f (congrFun h t)
  | coeff i => exact Fin.elim0 i

/-! ## Capsule interfaces -/

/-- A periodic test for a raw discrepancy `v`. A patched-agreement
form is useful: the raw discrepancy needn't be regular, or even
periodic, in the exterior. -/
def Capsule [Cusp.Engine] [Tracks] (τ : Take θ) (U : Set (V 4))
    (v : Hy (Body θ)) (d : Hy Drive) : Prop :=
  ∃ s : Hy (Song θ), Agree U s.body v ∧ Test τ U s ∧ Power τ s.body ∧
    Ev (s.drive = d) ∧ Ev (Song.shift τ.P 1 s = s)

/-- A parallel criterion for a complex echo (zero drive). -/
def Prism [Cusp.Engine] [Tracks] (τ : Take θ) (U : Set (V 4))
    (z : ℂ) (v : ℂ → Hy (Body θ)) : Prop :=
  ∃ s : Hy (Cx (Song θ)), Ev (Cx.map (Song.shift τ.P 1) s = z • s) ∧
    ∀ w, Agree U (s w).body (v w) ∧ Approx τ U (s w) ∧ Power τ (s w).body ∧
      Ev ((s w).drive = 0) ∧ Ev (τ.slice τ.P (s w) = τ.slice 0 (s (w*z))) ∧
      ∃ x, Alias τ U (s w) x

section
variable [Cusp.Engine] [Tracks]

private lemma period (a : Arena τ U) {s : Hy (Song θ)}
    (h : Faded τ U s.body) (p : Power τ s.body) (shift : Ev (Song.shift τ.P 1 s = s)) :
    Down U s.body := by
  refine extend a (fun t _ => ?_)
  obtain ⟨n, m⟩ := ev_exists.mp (.of_forall
    (existsUnique_sub_zsmul_mem_Ico a.ready.pos t 0).exists)
  exact ⟨n, m.mono (fun e => Ico_subset_Icc_self (by rwa [zsmul_eq_mul, zero_add] at e)),
    (low_short h p).congr (shift.mono fun e => congrArg Song.body (Song.shift_fixed e n).symm)⟩

variable [StateAPI] [LawAPI] [PinAPI] [LifeAPI]

lemma Capsule.pinned (a : Arena τ U) (h : Capsule τ U v 0)
    {ps : Fin n → Pure.Probe θ 0} (k : Pinning τ U ps)
    (p : ∀ i, reads (ps i) v ≺[poly] 1) : Down U v := by
  obtain ⟨_, e, h, pw, o, s⟩ := h

  have f := pbh a.toRange k h o
    (fun i => Negligible.congr ((k.valid i).read_eq e) (p i))
  exact (period a f pw s).agree e a.open_set

variable [Green.Cold] [Green.Dichotomy]

lemma Prism.low (a : Arena τ U) (st : τ.Stable) {v : ℂ → Hy (Body θ)}
    (hz : Real.exp (-τ.γ * τ.P) ≤ ‖z‖) (h : Prism τ U z v) (w : ℂ) :
    LowOn U (fun (t : Hy ℝ) => t ≲ 1) (v w) := by
  obtain ⟨s, e, k⟩ := h
  have low (w : ℂ) := low_short (mode a.toRange st hz (fun w => (k w).2.1)
    (fun w => (k w).2.2.2.1) (fun w => (k w).2.2.2.2.1) (fun w => (k w).2.2.2.2.2) w) (k w).2.2.1
  refine (extend a ?_).agree (k w).1 a.open_set
  intro t ht
  obtain ⟨n, m⟩ := fit_std a.ready.pos ht
  have zv := norm_pos_iff.mp ((Real.exp_pos _).trans_le hz)
  exact ⟨n, m, (low (w * z ^ n)).congr (e.mono fun e => congrArg Song.body
    (congrArg (· w) (Song.shift_echo zv e n).symm))⟩

lemma Capsule.shadows [Green.Fast] (a : Arena τ U) (st : τ.Stable)
    {c : V n →ₗ[ℝ] Page} {f : V n →ₗ[ℝ] Song θ} (t : Tour τ c f)
    {x : Hy (V n)} (hx : ‖x‖ ≲[poly] 1)
    (h : Capsule τ U v (Drive.loop (c x))) :
    Down U (v - (f x).body) := by
  obtain ⟨s, e, h, p, d, b⟩ := h
  have k : Down U (s.body - (f x).body) :=
    period (s := s - f x) a (t.shadows a.toRange st hx h d)
      (p.sub (.of_cost a.ready.valid (t.cost a.ready hx)))
      (b.mono fun b => by simp only [map_sub, b, (t.plays x).2.1])
  exact k.agree e.sub a.open_set

end

/-! ## Caps -/

open Branching.Wedge SmoothBranching.Wedge

def Levels (k : ℝ) : Prop := k ∈ Ioo (0 : ℝ) 1

structure Run [Tracks] [Cusp.Engine] (τ : Take θ) (M : Mold) : Prop where
  path {k} (h : Levels k) : Arena τ (M.cap k)
  buffer {u k} (lo : -1 < u) (hi : Levels k) (h : u < k) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ M.cap u, Metric.ball x d ⊆ M.cap k

section
variable [Tracks] [Cusp.Engine] {M : Mold}
open scoped Topology

omit [Cusp.Engine] in
lemma common_pins {ps : Fin n → Pure.Probe θ 0} (k : Pinning τ (M.cap 1) ps) :
    ∀ᶠ z in 𝓝[<] (1 : ℝ), Pinning τ (M.cap z) ps := by
  have valid (p) (h : At τ (M.cap 1) p) : ∀ᶠ z in 𝓝[<] (1 : ℝ), At τ (M.cap z) p := by
    cases p with
    | field t x _ =>
      have g : ∀ᶠ z in 𝓝[<] (1 : ℝ), M.f (tx t x) < z :=
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h.2)
      exact g.mono (fun _ b => ⟨h.1, b⟩)
    | slot _ _ => exact .of_forall (fun _ => h)
    | coeff i => exact Fin.elim0 i
  filter_upwards [self_mem_nhdsWithin, eventually_all.mpr
    (fun i => valid _ (k.valid i))] with z hz g
  exact k.mono (fun x h => show M.f x < 1 from lt_trans (b := z) h hz) g

omit [Tracks] [Cusp.Engine] in
lemma levels : ∀ᶠ k in 𝓝[<] (1 : ℝ), Levels k :=
  (Ioo_mem_nhdsLT zero_lt_one)

lemma Run.quietOn (r : Run τ M)
    (time : ∀ (t s : Hy ℝ) (d : ℝ), T t → Ev (‖s - t‖ ≤ d) → T s)
    (h : ∀ᶠ k in 𝓝[<] (1 : ℝ), LowOn (M.cap k) T v) :
    QuietOn M T v where

  field {x} hx t := by
    obtain ⟨u, hu, e⟩ := hx
    have ub : ∀ᶠ k in 𝓝[<] (1 : ℝ), u < k :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu.2)
    obtain ⟨k, p, f, g⟩ := (h.and (levels.and ub)).exists
    obtain ⟨d, hd, b⟩ := r.buffer hu.1 f g
    exact amplify hd (fun y hy =>
      p.field y (time _ _ d t <| hy.mono fun hy =>
        (norm_le_pi_norm (y - x) 0).trans (mem_ball_iff_norm.mp hy).le)
        ((e.and hy).mono fun k => b x k.1 k.2))
  slots {t} ht :=
    let ⟨_, p⟩ := h.exists
    amplify one_pos (fun y hy =>
      p.slots y (time _ _ 1 ht (hy.mono fun e => (mem_ball_iff_norm.mp e).le)))

lemma Run.quiet (r : Run τ M) (h : ∀ᶠ k in 𝓝[<] (1 : ℝ), Down (M.cap k) v) :
    Quiet M v :=
  r.quietOn (fun _ _ _ _ _ => trivial) h

lemma Run.limited (r : Run τ M)
    (h : ∀ k, Levels k → LowOn (M.cap k) (fun (t : Hy ℝ) => t ≲ 1) v) :
    QuietOn M (fun (t : Hy ℝ) => t ≲ 1) v := by
  refine r.quietOn ?_ (levels.mono h)
  intro t s d ht b
  have q : s - t ≲ 1 := bound_one_iff.mpr ⟨_, b⟩
  simpa only [sub_add_cancel] using q.add ht

end

/-! ## Induction over probe axes

For the top coefficient of a probe cube, the step hypothesis
is availability of tests for the discrepancy on a family of
regions. The tests may depend on region (for patching and aliasing).
The drive used in the tests for the base comparison accounts
for the leading-order tape correction, which is not yet known tiny.

In stable comparison it's important to lift these corrections
to *one common loop*, realizing the discrepancy on **all** regions,
before applying the detection criterion. Mode comparisons needn't
be simultaneous with base comparisons: assume base realized first,
so no column corrections need to be treated in the mode step.
-/

end

open SmoothBranching SmoothBranching.Generic
open Set Branching.Stab SmoothBranching.Stab SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge
open scoped Topology SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf} {n : ℕ}

def modeDiff [Tracks] (τ : Take θ) (v : Voice)
    (da db df : Hy (Cx Field)) (σ : HC (Take θ)) (t : Finset ℕ) (w : ℂ) :
    Hy (Body θ) :=
  coef t ((v.song σ w).body - modeModel τ v w da db df)

abbrev NearQuiet (M : Mold) (v : Hy (Body θ)) :=
  QuietOn M (fun (t : Hy ℝ) => t ≲ 1) v

def Offer [Cusp.Engine] [Tracks] (τ : Take θ) (M : Mold) (a b : Hy Single)
    (f : Hy Field) (cols : Fin n → Page) (σ : HC (Take θ)) (d : HC (V n)) : Prop :=
  ∀ t ⊆ two, t.Nonempty → (∀ u, u ⊂ t → Mated τ M a b f σ d u) →
    ∀ k, Levels k → ∀ y : Hy (V n), Generic.Close (coef t d) y →
      Capsule τ (M.cap k) (diff τ a b f σ t) (Drive.loop (Pure.wind cols y))

def ModeOffer [Cusp.Engine] [Tracks] (τ : Take θ) (M : Mold)
    (v : Voice) (da db df : Hy (Cx Field)) (σ : HC (Take θ)) : Prop :=
  ∀ t ⊆ two, t.Nonempty →
    (∀ u, u ⊂ t → ∀ w, NearQuiet M (modeDiff τ v da db df σ u w)) →
    ∀ k, Levels k → Prism τ (M.cap k) v.z (modeDiff τ v da db df σ t)

variable {τ : Take θ} {M : Mold} {a b : Hy Single}
    {f : Hy Field} {cols : Fin n → Page} {σ : HC (Take θ)} {d : HC (V n)}

lemma blend_empty {E : Type} [AddCommGroup E] [Module ℝ E] [UIdx] (e l r f : E) :
    vertex ∅ (blend e l r f) = e := by
  simp [vertex, blend, mark, CIdx.bits]

private lemma model_empty [UIdx] (a b : Single) (f : Field) :
    vertex ∅ (model τ a b f) = τ.body :=
  Body.ext (blend_empty ..) rfl

private lemma modeModel_empty [Tracks] [UIdx] (v : Voice) (w) (a b f : Cx Field) :
    vertex ∅ (modeModel τ v w a b f) = (v.song τ w).body :=
  Body.ext (blend_empty ..) rfl

private lemma quiet_zero {T : Hy ℝ → Prop} {u : Hy (Body θ)} (e : Ev (u = 0)) :
    QuietOn M T u where
  field _ _ :=
    ⟨e.mono fun h => by simp only [h]; exact contDiffAt_const,
     Life.Negligible.zero (e.mono fun h => by simp only [h]; exact jnorm_zero_fun)⟩
  slots _ :=
    ⟨e.mono fun h => by simp only [h]; exact contDiffAt_const,
     Life.Negligible.zero (e.mono fun h => by simp only [h]; exact jnorm_zero_fun)⟩

variable [Cusp.Engine]

private lemma run_base (c : Cast τ a b cols σ d)
    (step : ∀ t ⊆ two, t.Nonempty → (∀ u, u ⊂ t → Mated τ M a b f σ d u) →
      Generic.Close (coef t d) 0 ∧ Quiet M (diff τ a b f σ t)) :
    Mated τ M a b f σ d two := by
  suffices ∀ t ⊆ two, Mated τ M a b f σ d t from this two le_rfl
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro ts
    have p (u) (ut : u ⊆ t) : Generic.Close (coef u d) 0 ∧ Quiet M (diff τ a b f σ u) := by
      rcases Finset.eq_empty_or_nonempty u with rfl | ne
      · refine ⟨Close.of_ev (c.zero.mono fun e => by simpa only [coef_empty] using e),
          quiet_zero <| c.root.mono fun e => ?_⟩
        simp only [diff, coef_empty]
        show (vertex ∅ σ).body - vertex ∅ (model τ a b f) = 0
        rw [e, model_empty, sub_self]
      · exact step u (ut.trans ts) ne
          (fun r ru => ih r (lt_of_lt_of_le ru ut) (ru.1.trans (ut.trans ts)))
    exact ⟨fun u ut => by simpa only [coef_zero] using (p u ut).1, fun u ut => (p u ut).2⟩

lemma cast_wrap (c : Cast τ a b cols σ d) (x : V n) :
    Page.Wrap (Pure.wind cols x) := by
  rw [Pure.wind_apply]
  exact Page.wrapped.sum_mem (fun i _ => (c.built i).wrap.smul _)

variable [Tracks]

lemma Run.ready (r : Run τ M) : τ.Ready :=
  let ⟨_, k⟩ := levels.exists
  (r.path k).ready

variable [StateAPI] [LawAPI] [PinAPI] [Life.LifeAPI]

lemma Offer.pbh (o : Offer τ M a b f cols σ d) (r : Run τ M)
    {N : ℕ} {ps : Fin N → Pure.Probe θ 0} (pins : Pinning τ (M.cap 1) ps)
    (c : Cast τ a b cols σ d) (match_d : Match two d 0)
    (p : ∀ t ⊆ two, ∀ i, (ps i).read (0, diff τ a b f σ t) ≺[poly] 1) :
    Mated τ M a b f σ d two := by
  refine run_base c (fun t ts ne ih => ?_)
  have e : Generic.Close (coef t d) 0 := by simpa only [coef_zero] using match_d t ts
  refine ⟨e, r.quiet ?_⟩
  filter_upwards [common_pins pins, levels] with k pin kℓ
  have cap := o t ts ne ih k kℓ 0 e
  simp only [map_zero] at cap
  exact cap.pinned (r.path kℓ) pin (p t ts)

variable [Green.Cold] [Green.Dichotomy]

lemma Offer.stable [Green.Fast] (o : Offer τ M a b f cols σ d) (r : Run τ M)
    (st : τ.Stable) (c : Cast τ a b cols σ d)
    (detect : Detects τ M a b f cols σ d) : Mated τ M a b f σ d two := by
  obtain ⟨g, tour⟩ := lift r.ready st _ (cast_wrap c)
  refine run_base c (fun t ts ne ih => ?_)
  have m := c.regular t ts
  have h k (hk : Levels k) :
      Down (M.cap k) (diff τ a b f σ t - (g (coef t d)).body) :=
    (o t ts ne ih k hk _ .rfl).shadows (r.path hk) st tour m
  have e := detect t ts ne ih _ _ (.of_forall (tour.plays _))
    (tour.cost r.ready m) .rfl (r.quiet (levels.mono h))
  have cost : (g (coef t d)).body ≺₀g[poly, Body.volume θ univ] 1 :=
    tour.cost r.ready (.inr (close_zero.mp e))
  exact ⟨e, r.quiet (levels.mono fun k hk =>
    ((h k hk).add (.of_cost r.ready.valid cost)).congr (.of_forall (sub_add_cancel ..)))⟩

lemma ModeOffer.stable {v : Voice} {da db df : Hy (Cx Field)}
    (o : ModeOffer τ M v da db df σ) (r : Run τ M) (st : τ.Stable)
    (hz : Real.exp (-τ.γ * τ.P) ≤ ‖v.z‖) (root : Ev (vertex ∅ σ = τ)) :
    ∀ w, ∀ t ⊆ two, NearQuiet M (modeDiff τ v da db df σ t w) := by
  intro w t
  induction t using Finset.strongInductionOn generalizing w with
  | _ t ih =>
    intro ts
    rcases Finset.eq_empty_or_nonempty t with rfl | ne
    · refine quiet_zero (root.mono fun e => ?_)
      simp only [modeDiff, coef_empty]
      show (v.song (vertex ∅ σ) w).body - vertex ∅ (modeModel τ v w da db df) = 0
      rw [e, modeModel_empty, sub_self]
    · exact r.limited fun k hk =>
        (o t ts ne (fun u ut w => ih u ut w (ut.1.trans ts)) k hk).low (r.path hk) st hz w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Suppress
