module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.ProbeTideDetail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Cell tests on periodic time

For reading the electric field in the reflecting argument (ADS qpre, iprice).

Given a compactly supported test of *cell* time, make a periodic
test of *lab* time, `chime q u f` (cell center `q`, cell size `u`,
lab period π). This file details some basic K calculus for this:

* liftability through the phase wrap,
* analytic widths (including the variable width in lab time),
* stability to changes of the cell center and size,
* how to unwind the time integral for one cell.

Then we put a probe at every cell and form a control signal `embed`.
See `Ink.sync` for its analytic widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open ZoomCalc Ultra

variable [Zoom] {A : Type}

/-- Install a cell test on lab time. The definition uses a choice at
the antipode; we only use this on tests supported well inside. -/
def chime (q u : K) (f : K → A) (t : K) : A :=
  f (((t-q)-(K.exists_reduce_pi (t-q)).choose*K.pi)/u)

/-- Small scale and finite cell-time support (in prices). -/
structure Strike [Zero A] (u : K) (f : K → A) : Prop where
  ne : u ≠ 0
  small : High 0 u
  cut {x} : f x ≠ 0 → Price 0 x

namespace Strike

variable {u : K} {f : K → A}

section

variable [Zero A]

theorem high {x} (h : Strike u f) (hx : f (x/u) ≠ 0) : High 0 x := by
  zprice [h.cut hx, h.ne, h.small]

private theorem gap {m n : K} (hm : IntK m) (hn : IntK n) (hne : m ≠ n) :
    K.pi ≤ |(n-m)*K.pi| := by
  rw [abs_mul, abs_of_pos K.pi_pos]
  apply le_mul_of_one_le_left K.pi_pos.le
  rcases lt_or_gt_of_ne hne with h|h
  · exact (le_sub_iff_add_le'.mpr (hm.add_one_le hn h)).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact (le_sub_iff_add_le'.mpr (hn.add_one_le hm h)).trans (le_abs_self _)

private theorem zero_far {m n x : K} (h : Strike u f) (hm : IntK m) (hn : IntK n)
    (hne : m ≠ n) (hx : |x-n*K.pi| ≤ 3*K.pi/4) :
    f ((x-m*K.pi)/u) = 0 := by
  by_contra g
  have sm : |x-m*K.pi| < K.pi/4 := by zprice +sign [h.high g]
  have l := abs_sub (x-m*K.pi) (x-n*K.pi)
  rw [sub_sub_sub_cancel_left, ← sub_mul] at l
  linarith only [gap hm hn hne, sm, hx, l]

theorem chime_eq (h : Strike u f) {q t n : K} (hn : IntK n)
    (hx : |(t-q)-n*K.pi| ≤ 3*K.pi/4) :
    chime q u f t = f (((t-q)-n*K.pi)/u) := by
  let m := (K.exists_reduce_pi (t-q)).choose
  change f (((t-q)-m*K.pi)/u) = _
  by_cases he : m = n
  · rw [he]
  obtain ⟨hm, hm'⟩ : IntK m ∧ _ := (K.exists_reduce_pi (t-q)).choose_spec
  rw [h.zero_far hm hn he hx, h.zero_far hn hm (Ne.symm he)
    (hm'.trans (by linarith only [K.pi_pos]))]

theorem periodic (h : Strike u f) (q t : K) {n} (hn : IntK n) :
    chime q u f (t+K.pi*n) = chime q u f t := by
  obtain ⟨m, hm, hm'⟩ := K.exists_reduce_pi (t-q)
  have hm'' : |(t-q)-m*K.pi| ≤ 3*K.pi/4 := hm'.trans (by linarith only [K.pi_pos])
  have e : ((t+K.pi*n)-q)-(m+n)*K.pi = (t-q)-m*K.pi := by ring
  rw [h.chime_eq (hm.add hn) (by rwa [e]), e, h.chime_eq hm hm'']

private theorem round_index {x : K} {X : Hy ℝ} (hx : Reads x X) :
    ∃ n, IntK n ∧ Reads n ↑(round X) ∧ |x-n| ≤ 1/2 := by
  have hm : Moderate ↑(round X) := by
    have hd : Moderate (X - ↑(round X)) :=
      (Moderate.const (1/2)).of_bound
        (.of_abs_le (.of_forall ((abs_sub_round _).trans (le_abs_self _))))
    simpa only [sub_sub_cancel] using hx.moderate.sub hd
  obtain ⟨n, hn⟩ := hm.exists_value
  refine ⟨n, ⟨_, hn⟩, hn, (hx.sub hn).abs.le
    (Reads.one.div (.ofNat 2) two_ne_zero) (.of_forall (abs_sub_round _))⟩

/-- Liftability includes variable centers, scales and tests. -/
theorem liftsOn {X R B : Type} [Reps X R] [Reps A B] {q v t : X → K}
    {g : X → K → A} {U : Set X} (hq : LiftsOn q U) (hv : LiftsOn v U)
    (hg : LiftsOn (Function.uncurry g) (U ×ˢ Set.univ))
    (ht : LiftsOn t U) (h : ∀ x ∈ U, Strike (v x) (g x)) :
    LiftsOn (fun x => chime (q x) (v x) (g x) (t x)) U := by
  refine ⟨fun a =>
    let z := ht.model a - hq.model a
    hg.model (a, (z-(round (z/Real.pi) : ℤ)*Real.pi)/hv.model a), ?_⟩
  intro x hx a ha
  have r := (ht.models hx ha).sub (hq.models hx ha)
  obtain ⟨n, hn, rn, bn⟩ := round_index (r.div .pi_const K.pi_ne_zero)
  have hh := mul_le_mul_of_nonneg_right bn (abs_nonneg K.pi)
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ K.pi_ne_zero, abs_of_pos K.pi_pos] at hh
  dsimp only
  rw [(h x hx).chime_eq hn (hh.trans (by linarith only [K.pi_pos]))]
  exact hg.models ⟨hx, Set.mem_univ _⟩
    (ha.pair ((r.sub (rn.mul .pi_const)).div (hv.models hx ha) (h x hx).ne))

theorem lifts {B : Type} [Reps A B] (h : Strike u f) (q : K) (hf : Lifts f) :
    Lifts (chime q u f) :=
  liftsOn (g := fun _ => f) (.const q) (.const u)
    (LiftsOn.id.snd.post hf) .id (fun _ _ => h)

private theorem widen {x y : K} (hx : |x| ≤ K.pi/2) (hy : High 0 (y-x)) :
    |y| ≤ 3*K.pi/4 := by
  have hs : |y-x| ≤ K.pi/4 := by zprice +sign [hy]
  have := abs_add_le (y-x) x
  rw [sub_add_cancel] at this
  linarith only [this, hx, hs]

/-- Lab-time width. Here ℓ and r can be the local strip width and
mark radius, respectively; the hypothesis involving ℓ₀ uses only
the strip's Lipschitz property and its bound at q. -/
theorem wide [Arcs A] {p : ℝ} (h : Strike u f)
    (holo : ∀ x, Hol f (disc p x)) (hp : 0 ≤ p)
    {q t ℓ ℓ₀ r : K} (hℓ : ℓ ≠ 0) (hr : r ≠ 0)
    (ctr : Price 0 (ℓ₀/u)) (lip : |ℓ-ℓ₀| ≤ 2*|K.sin (t-q)|)
    (rad : Price (p+1) (r/u)) :
    Hol (chime q u f)
      {y | High p ((y-t)/ℓ) ∨ High (-1) ((y-t)/r)} := by
  obtain ⟨n, hn, hx⟩ := K.exists_reduce_pi (t-q)
  let U := {y | High p ((y-t)/ℓ) ∨ High (-1) ((y-t)/r)}
  let z := fun y : K => (y-q)-n*K.pi
  have hz : Price 0 (z t) := by
    change |z t| ≤ _ at hx
    zprice +sign [hx]
  have lip' : valZ (z t) ≤ valZ (ℓ-ℓ₀) := by
    rw [← K.abs_sin_sub_of_zero (K.sin_int_mul_pi hn)] at lip
    change |ℓ-ℓ₀| ≤ 2 * |K.sin (z t)| at lip
    zprice +sign [lip, K.abs_sin_le_abs (z t)]
  have dz y : z y-z t = y-t := by dsimp [z]; ring
  have eq : Set.EqOn (fun y => f (z y/u)) (chime q u f) U := by
    intro y hy
    have hℓ' : Price 0 ℓ := by zprice [h.ne, h.small, ctr, lip', hz]
    apply (h.chime_eq hn _).symm
    refine widen hx ?_
    change High 0 (z y - z t)
    rw [dz]
    rcases hy with hy|hy
    · zprice [hp, hℓ, hℓ', hy]
    · zprice [hp, hr, h.ne, h.small, hy, rad]
  suffices Hol (fun y => f (z y/u)) U from this.congr eq
  by_cases cen : Price 0 (ℓ/u)
  · refine (holo (z t/u)).comp (f := fun y => z y/u) ?_ ?_
    · simp only [z, div_eq_mul_inv]
      exact ((Hol.id.sub (.const _)).sub (.const _)).mul (.const _)
    · intro y hy
      change High p (z y/u-z t/u)
      rw [← sub_div, dz]
      rcases hy with hy|hy
      · zprice [cen, hy, h.ne, hℓ]
      · zprice [rad, hy, h.ne, hr]
  · refine (Hol.const 0).congr ?_
    intro y hy
    symm
    by_contra hy'
    have close : High 0 ((y-t)/ℓ) := by
      rcases hy with hy|hy <;> zprice [cen, hp, rad, hy, hℓ, h.ne, hr]
    zprice [ctr, cen, h.ne, hℓ, h.cut hy', close, dz y, lip']

end

/-- A coarse cost for moving the cell center and size. -/
theorem price_sub [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {p k b d : ℝ} {q q' u' : K}
    (h : Strike u f) (holo : ∀ x, Hol f (disc p x)) (hf : Price b f)
    (hk : Low k u) (hp : 0 ≤ p) (hd : p+2*k < d)
    (hq : Price d (q-q')) (hu : Price d (u-u')) :
    Price (b+(d-2*k)-p) (chime q u f - chime q' u' f) := by
  intro t
  obtain ⟨n, hn, hx⟩ := K.exists_reduce_pi (t-q)
  let x := t-q-n*K.pi
  let y := t-q'-n*K.pi
  have hx' : Price 0 x := by change |x| ≤ _ at hx; zprice +sign [hx]
  have hy : Price d (y-x) := by dsimp [y, x]; rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
  have hk0 : 0 ≤ k := by zprice [hk, h.small]
  have hk' : Low k u' ∧ High 0 u' := by zprice [hk, h.small, hd, hp, hu]
  have h' : Strike u' f := ⟨by zprice [hk'.1], hk'.2, h.cut⟩
  have ba : High 0 (y-x) := by zprice [hy, hp, hd, hk0]
  rw [Pi.sub_apply, h.chime_eq hn (hx.trans (by linarith only [K.pi_pos])),
    h'.chime_eq hn (widen hx ba)]
  have dist : Price (d-2*k) (x/u-y/u') := by
    rw [show x/u-y/u' = (x-y)/u' - x*(u-u')/u/u' by field_simp [h.ne, h'.ne]; ring]
    zprice [hk0, hk, hk'.1, hy, hx', hu]
  exact (holo (y/u')).price_sub_disc (fun z _ => hf z)
    (mem_disc.mpr (dist.high (by linarith only [hd]))) mem_disc_self dist

variable [IntegrationTheory]

private theorem center (q : K) {G : K → K} (hp : ∀ t, G (t+K.pi) = G t) (hl : Lifts G) :
    integralZ (boxZ 0 K.pi) G = ∫ᶻ t in (-(K.pi/2))..(K.pi/2), G (t+q) := by
  rw [boxZ_translate (hl.restrict _)]
  let a := -(K.pi/2)+q
  rw [show K.pi/2+q = a+K.pi by dsimp [a]; ring]
  have e := boxZ_translate (a := 0) (b := a) (t := K.pi) (hl.restrict _)
  simp only [hp, zero_add] at e
  apply add_left_cancel (a := integralZ (boxZ 0 a) G)
  rw [boxZ_add_k (hl.restrict _), add_comm, e, boxZ_add_k (hl.restrict _)]

/-- Unwind the pairing between a cell test and periodic measurements.
`d` is an offset of the clock. -/
theorem unwind {B : Type} [Zero A] [Reps A B] {H : K → A → K} {d : K}
    (h : Strike u f) (hu : 0 < u) (q : K)
    (hd : High 0 d) (hf : Lifts f) (hH : Lifts (Function.uncurry H))
    (hp : ∀ t a, H (t+K.pi) a = H t a) (hz : ∀ t, H t 0 = 0) :
    (∫ᶻ t in 0..K.pi, H t (chime q u f (t+d))) =
    u * ∫ᶻ x, H (q+u*x) (f (x+d/u)) := by
  let F := fun t => H (t+q) (f ((t+d)/u))
  have hl : Lifts F := by
    simp only [F, div_eq_mul_inv]
    exact ((LiftsOn.id.add (.const _)).pair
      (((LiftsOn.id.add (.const _)).mul (.const _)).post hf)).post hH
  have sm t (ht : F t ≠ 0) : High 0 t := by
    have hw : f ((t+d)/u) ≠ 0 := fun e => ht (by simp only [F, e, hz])
    zprice [h.high hw, hd]
  let μ := boxZ (-(K.pi/2)) (K.pi/2)
  have he : -(K.pi/2) ≤ K.pi/2 := by linarith only [K.pi_pos]
  have mem {t} : t ∈ μ.set ↔ |t| ≤ K.pi/2 := by
    rw [abs_le, boxZ_set_k, Set.uIcc_of_le he, Set.mem_Icc]
  calc
    _ = ∫ᶻ t, H (t+q) (chime q u f (t+q+d)) ∂μ := by
      refine center q (G := fun t => H t (chime q u f (t+d))) (fun t => ?_) ?_
      · rw [hp, add_right_comm]
        simpa only [mul_one] using congrArg (H t) (h.periodic q (t+d) IntK.one)
      · exact (LiftsOn.id.pair ((LiftsOn.id.add (.const d)).post (h.lifts q hf))).post hH
    _ = integralZ μ F := by
      refine integralZ_congr fun t ht => ?_
      have e : (t+q+d-q)-0*K.pi = t+d := by ring
      rw [h.chime_eq IntK.zero, e]
      rw [e]
      exact widen (mem.mp ht) (by rwa [add_sub_cancel_left])
    _ = integralZ volumeZ F :=
      (volumeZ_eq_boxZ hl (fun _ => he)
        fun t ht => mem.mpr (by zprice +sign [sm t ht])).symm
    _ = _ := by
      rw [← volumeZ_scale (hl.integrable_volumeZ
            ⟨0, fun t ht => (sm t ht).price⟩) h.ne, abs_of_pos hu,
        show Nat.card (Cart.Index K) = 1 from show Nat.card Unit = 1 by simp,
        pow_one, smul_eq_mul]
      refine congrArg (u * ·) (integralZ_congr fun x _ => ?_)
      dsimp only [F]
      rw [smul_eq_mul, add_comm (u*x) q, add_div, mul_div_cancel_left₀ _ h.ne]

end Strike
end

open ZoomCalc Screen

section

variable [Request] [Design] [Block] [Loom]

/-! ## Full time grids

All cells populated and at station scales. -/

structure Full (g : Grid) : Prop extends Grid.Reg g (c 112) where
  pos (i) : 0 < g.u i
  primary : ExactPrice (Bb + Jj) (g.u 0)
  ordinary {i} : i ≠ 0 → Low (Vv + 2*Jj) (g.u i)
  narrow : Price Vv g.u

/-- Lab cell times and scales so near another grid that one can
keep using probes from there. -/
structure Tick (g h : Grid) : Prop where
  q : Price (s 520) (g.q - h.q)
  u : Price (s 520) (g.u - h.u)

theorem Tick.refl (g : Grid) : Tick g g where
  q := by rw [sub_self]; exact .zero
  u := by rw [sub_self]; exact .zero

theorem Tick.symm {g h} (e : Tick g h) : Tick h g := ⟨e.q.sub_symm, e.u.sub_symm⟩

namespace Full

variable {g h : Grid}

theorem ne (F : Full g) (i : Site) : g.u i ≠ 0 := (F.pos i).ne'

theorem small_scale (F : Full g) (i : Site) : High 0 (g.u i) :=
  (F.narrow i).high (by price [])

theorem low (F : Full g) (i : Site) : Low (Bb+Jj) (g.u i) := by
  by_cases hi : i = 0
  · exact hi ▸ F.primary.low
  · exact (F.ordinary hi).mono (by price [])

private theorem tick_scale (F : Full g) (e : Tick g h) (i : Site) :
    valZ (h.u i) = valZ (g.u i) ∧ h.u i ≠ 0 := by
  have hu : Price (s 520) (g.u i - h.u i) := e.u i
  zprice [F.low i, hu]

theorem tick (F : Full g) (e : Tick g h) (hr : h.Reg (c 112)) : Full h where
  toReg := hr
  pos i := (hr.nonneg i).lt_of_ne (Ne.symm (F.tick_scale e i).2)
  primary := by zprice [F.primary, (F.tick_scale e 0).1]
  ordinary {i} hi := by zprice [F.ordinary hi, (F.tick_scale e i).1]
  narrow i := by zprice [F.narrow i, (F.tick_scale e i).1]

/-- A strip fitting the neighboring grid still has small center widths. -/
theorem center {P : Echo.Plan} {k} (F : Full g) (hP : P.Valid k) (e : Tick g P.g)
    (i : Site) : Price 0 (P.s.L (g.q i) / g.u i) := by
  obtain ⟨eq, nz⟩ := F.tick_scale e i
  have hdist : Price (s 520) (P.s.L (g.q i) - P.s.L (P.g.q i)) := by
    have hq : Price (s 520) (g.q i - P.g.q i) := e.q i
    exact (show Price (s 520) (2*|K.sin (g.q i - P.g.q i)|) from
      by zprice [hq.sin_of]).of_abs_le ((hP.strip.lip ..).trans (le_abs_self _))
  zprice [eq, nz, hP.fit.center nz, F.low i, hdist]

end Full

/-! ## Installing a batch of probes -/

/-- Cell probes at all sites. -/
abbrev Script := Site → Signal

/-- A batch of probes of a given price, all at base tier. -/
structure Ink (b : ℝ) (β : Script) : Prop where
  test (i : Site) : Tide.Test baseTier (β i)
  lifts : Lifts (Function.uncurry β)
  price : Price b β

theorem Ink.mono {b b' : ℝ} {β : Script} (h : Ink b β) (hb : b' ≤ b) : Ink b' β :=
  ⟨h.test, h.lifts, h.price.mono hb⟩

end

variable [OptNorm]

section
variable [Zoom]

/-- Undo the optical normalization of the unit-energy cell, and normalize
the lab-time integral and the electric tensors. On the reading, due to
the time integral, this puts u³ on curvature and u⁵ on its Hessian. -/
def boost (u : K) : Spectrum →ₗ[K] Spectrum where
  toFun a := (2*K.real qOpt) • (u^2 • a.1, u^4 • a.2)
  map_add' a b := by rw [← smul_add, Prod.fst_add, Prod.snd_add, smul_add, smul_add]; rfl
  map_smul' c a := by
    dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    rw [smul_comm _ c a.1, smul_comm _ c a.2, smul_comm c _ (_, _)]
    rfl

theorem boost_apply (u : K) (a : Spectrum) :
    boost u a = (2*K.real qOpt) • (u^2 • a.1, u^4 • a.2) := rfl

theorem liftsOn_boost {X R : Type} [Reps X R] {a : X → Spectrum}
    {u : X → K} {U : Set X} (hu : LiftsOn u U) (ha : LiftsOn a U) :
    LiftsOn (fun x => boost (u x) (a x)) U :=
  (LiftsOn.const _).smul (((hu.pow 2).smul ha.fst).pair ((hu.pow 4).smul ha.snd))

theorem price_boost {u : K} {a : Spectrum} {b} (hu : Price 0 u)
    (ha : Price b a) : Price b (boost u a) := by
  rw [boost_apply]
  zprice [hu, ha]

theorem price_boost_sub {u v : K} {a : Spectrum} {b d} (hu : Price 0 u)
    (hv : Price 0 v) (hd : Price d (u-v)) (ha : Price b a) :
    Price (d+b) (boost u a - boost v a) := by
  have h2 : Price d (u^2-v^2) := by
    rw [sq_sub_sq]
    zprice [hu, hv, hd]
  have h4 : Price d (u^4-v^4) := by
    rw [show u^4-v^4 = (u^2-v^2)*(u^2+v^2) by ring]
    zprice [hu, hv, h2]
  rw [boost_apply, boost_apply, ← smul_sub, Prod.mk_sub_mk, ← sub_smul, ← sub_smul]
  zprice [ha, h2, h4]

end

variable [Request] [Design] [Block] [Loom]

/-- Probe at one site. -/
def probe (g : Grid) (β : Script) (i : Site) (t : K) : Spectrum :=
  boost (g.u i) (chime (g.q i) (g.u i) (β i) t)

/-- Install a batch of probes at all the station sites. -/
def embed (g : Grid) : Script →ₗ[K] Signal where
  toFun β t := ∫ᶻ i, probe g β i t ∂siteZ
  map_add' β β' := by
    funext t
    rw [Pi.add_apply, ← integralZ_add]
    exact integralZ_congr fun _ _ => (boost _).map_add _ _
  map_smul' c β := by
    funext t
    rw [Pi.smul_apply, RingHom.id_apply, ← integralZ_smul]
    exact integralZ_congr fun _ _ => (boost _).map_smul _ _

theorem embed_apply (g : Grid) (β : Script) (t : K) :
    embed g β t = ∫ᶻ i, probe g β i t ∂siteZ := rfl

namespace Ink

variable {g : Grid} {β : Script} {b : ℝ}

omit [OptNorm] in
theorem strike (h : Ink b β) (F : Full g) (i) : Strike (g.u i) (β i) :=
  ⟨F.ne i, F.small_scale i, (h.test i).cut⟩

theorem liftsOn_probe {X R : Type} [Reps X R] {β : X → Script}
    {t : X → K} {i : X → Site} {U : Set X} (F : Full g)
    (h : ∀ x ∈ U, Ink b (β x))
    (hl : LiftsOn (fun p : X × Site × K => β p.1 p.2.1 p.2.2) {p | p.1 ∈ U})
    (hi : LiftsOn i U) (ht : LiftsOn t U) :
    LiftsOn (fun x => probe g (β x) (i x) (t x)) U := by
  have hq := hi.post F.lifts_q
  have hu := hi.post F.lifts_u
  refine liftsOn_boost hu (Strike.liftsOn (g := fun x => β x (i x)) hq hu ?_ ht
    (fun x hx => (h x hx).strike F _))
  exact hl.comp (LiftsOn.id.fst.pair ((hi.comp LiftsOn.id.fst (fun _ hx => hx.1)).pair
    LiftsOn.id.snd)) (fun _ hx => hx.1)

theorem lifts_probe (h : Ink b β) (F : Full g) :
    Lifts (Function.uncurry (probe g β)) :=
  liftsOn_probe F (β := fun _ => β) (fun _ _ => h) (LiftsOn.id.snd.post h.lifts)
    LiftsOn.id.fst LiftsOn.id.snd

theorem lifts_probe_site (h : Ink b β) (F : Full g) (t : K) :
    Lifts (fun i => probe g β i t) :=
  (LiftsOn.id.pair (.const t)).post (h.lifts_probe F)

variable [SiteTheory]

theorem liftsOn_embed {X R : Type} [Reps X R] {β : X → Script} {U : Set X}
    (F : Full g) (h : ∀ x ∈ U, Ink b (β x))
    (hl : LiftsOn (fun p : X × Site × K => β p.1 p.2.1 p.2.2) {p | p.1 ∈ U}) :
    LiftsOn (fun z : X × K => embed g (β z.1) z.2) {z | z.1 ∈ U} := by
  simp only [embed_apply]
  refine liftsOn_siteZ (f := fun (z : X × K) i => probe g (β z.1) i z.2) ?_
  exact (liftsOn_probe F (β := fun z : (X × K) × Site => β z.1.1) (fun _ hz => h _ hz)
      (hl.comp (LiftsOn.id.fst.fst.fst.pair LiftsOn.id.snd) (fun _ hz => hz))
      LiftsOn.id.snd LiftsOn.id.fst.snd)

theorem lifts_embed (h : Ink b β) (F : Full g) : Lifts (embed g β) :=
  liftsOn_siteZ (f := fun t i => probe g β i t)
    ((LiftsOn.id.snd.pair LiftsOn.id.fst).post (h.lifts_probe F))

theorem price_embed (h : Ink b β) (F : Full g) : Price (b-Jj) (embed g β) :=
  fun t => price_siteZ (h.lifts_probe_site F t) fun i =>
    price_boost (F.small_scale i).price (h.price i _)

omit [SiteTheory] in
theorem price_probe_tick [ArcTheory] {g' : Grid} (h : Ink b β)
    (F : Full g) (F' : Full g') (e : Tick g g') :
    Price (b+(s 520:ℝ)*0.9) (probe g β - probe g' β) := by
  intro i t
  rw [Pi.sub_apply, Pi.sub_apply, probe, probe]
  have dc := (h.strike F i).price_sub
    (fun x => (h.test i).reg.hol x (Set.mem_univ x)) (h.price i)
    (F.low i) (by price []) (by price []) (e.q i) (e.u i)
  apply Price.sub_trans (b := boost (g.u i) (chime (g'.q i) (g'.u i) (β i) t))
  · rw [← map_sub]
    exact price_boost (F.small_scale i).price ((dc t).mono (by price []))
  · exact (price_boost_sub (F.small_scale i).price (F'.small_scale i).price
      (e.u i) (h.price i _)).mono (by price [])

theorem price_embed_tick [ArcTheory] {g' : Grid} (h : Ink b β)
    (F : Full g) (F' : Full g') (e : Tick g g') :
    Price (b+(s 519:ℝ)) (embed g β - embed g' β) := by
  intro t
  rw [Pi.sub_apply, embed_apply, embed_apply, ← integralZ_sub]
  exact (price_siteZ ((h.lifts_probe_site F t).sub (h.lifts_probe_site F' t))
    (fun i => h.price_probe_tick F F' e i t)).mono (by price [])

variable [IntegrationTheory]

theorem arc_embed {β : K → Script} (F : Full g) (h : ∀ z ∈ delta, Ink b (β z))
    (ha : Arc β) : Arc (fun z => embed g (β z)) := by
  intro t
  simp only [embed_apply]
  exact arc_integralZ_finite (fun i _ => (ha i _).linear (boost (g.u i)))
    (fun z hz => (h z hz).lifts_probe_site F t)

/-- Widths for the screen solver. -/
theorem sync {P : Echo.Plan} {k} {M : Marks} (h : Ink b β)
    (F : Full g) (hP : P.Valid k) (e : Tick g P.g) (hp : baseTier ≤ P.p)
    (nr : M.radius ≠ 0) (hr : Price (Bb+Jj+3) M.radius) :
    M.Sync P (embed g β) where
  lifts := h.lifts_embed F
  periodic t n hn := by
    rw [embed_apply, embed_apply]
    exact integralZ_congr fun i _ => congrArg (boost (g.u i))
      ((h.strike F i).periodic (g.q i) t hn)
  wide t y hy hy' := by
    simp only [embed_apply]
    refine arc_integralZ_finite (fun i _ => ?_) (fun _ _ => h.lifts_probe_site F _)
    have hh := (h.strike F i).wide
      (fun x => ((h.test i).reg.weaken hp).hol x (Set.mem_univ x))
      hP.pos.le (hP.strip.pos t).ne' nr (F.center hP e i) (hP.strip.lip ..)
      ((hr.div (F.low i)).mono (by linarith only [hP.tier.2]))
    exact (hh hy hy').linear (boost (g.u i))

end Ink

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes
