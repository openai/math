module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Desk.Pulse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Temporal sign via the adjoint reading

A pulse of one temporal sign is quiet to ears of the same sign. Here we
use a spacetime paradigm: readings localize flux by a fixed smooth
commutator (Green), so only **spacetime** nonstationary phase is needed.

Then quietness alone substitutes for an explicit pulse representation
in two key steps. See `High.projects` and `Mono.low`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Desk

open scoped Accelerate FastAdditive

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Dominance Price
open WKB Filter Topology Run SP Green MeasureTheory
open Ep (K)

variable [Epoch] {R : Region} {k : Shape} (q : Desk R k)

section
variable [Cur]

def phase (a : Atom R k) (d t : Bool) (p : X 4) :=
  freq a t * (q.lot a d t).φ p

theorem phasor (a : Atom R k) (d t : Bool) (p : X 4) :
    cis (q.phase a d t p) = carrier (q.lot a d t).φ (freq a t) p := by
  simp [cis, phase, carrier, mul_assoc]

end

omit [Epoch] in
theorem clear_cis (s : ℝ) : cis (-s) * cis s = 1 := by rw [← cis_add, neg_add_cancel, cis_zero]

def strip {E : Type} [SMul ℂ E] (φ : X 4 → ℝ) (u : X 4 → E) (p : X 4) :=
  cis (-φ p) • u p

variable {q} {a : ℋ (Atom R k)} {r m : ℝ} {d t : Bool}
variable {c : ℝ} {v : ℋ k.Field}

/-- Phase bounds and temporal sign. -/
structure Front (q : Desk R k) (t : Bool) (m : ℝ) (φ : ℋ (X 4 → ℝ)) : Prop where
  slopes (p : ℋ (X 4)) : Ev (p ∈ q.box.zone) →
    Ev (CAt ⊤ φ p) ∧ K.Tame p R.mesh m (grd φ) ∧
      K.Lo m (normal R p (grd φ p)) ∧
      Ev (0 < (if t then (-1:ℝ) else 1) * normal R p (grd φ p))

omit [Epoch] in
theorem near_diff {p} {φ : X 4 → ℝ} (h : CAt ⊤ φ p) :
    ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ φ x :=
  ((h.lower (le_top (a := 1))).eventually (by simp)).mono fun _ h => CAt.diff1 h

theorem High.front (h : q.High a r m) (d t : Bool) :
    q.Front t m (q.phase a d t) := by
  constructor
  intro p hp
  have core := h.core hp d t
  have g := h.good d t
  have s : Ev (CAt ⊤ (q.lot a d t).φ p) := (g.valid core).mono fun h => h.smooth
  have e : Ev (grd (q.phase a d t) =ᶠ[𝓝 p] freq a t • cov (q.lot a d t).φ) := by
    evt [s]
    exact (near_diff s).mono fun x hx => funext fun i =>
      pd_clm i (freq a t • ContinuousLinearMap.id ℝ ℝ) hx
  obtain ⟨f, l⟩ := h.future core
  have n : Ev (normal R p (grd (q.phase a d t) p) =
      freq a t * normal R p (cov (q.lot a d t).φ p)) := by
    evt [e]
    rw [normal, e.self_of_nhds, Pi.smul_apply, dotProduct_smul]
    rfl
  refine ⟨s.mono (fun h => contDiffAt_const.mul h),
    ((((Scale.Tame.const (h.freq_mag t).bd).smul (g.tame_cov core)).mono (by price)).congr e),
    ?_, ?_⟩
  · dominance only [l, n, h.freq_mag t]
  · evt [n, f, h.pos] with n f p
    rw [n]
    cases t <;> simpa [freq] using mul_pos p f

variable {φ ψ : ℋ (X 4 → ℝ)}

theorem Front.add {m'} (f : q.Front t m φ) (g : q.Front t m' ψ) :
    q.Front t (max m m') (φ+ψ) := by
  constructor
  intro p hp
  obtain ⟨sf, tf, lf, pf⟩ := f.slopes p hp
  obtain ⟨sg, tg, lg, pg⟩ := g.slopes p hp
  have e : Ev (grd (φ+ψ) =ᶠ[𝓝 p] grd φ + grd ψ) := by
    evt [sf, sg]
    exact ((near_diff sf).and (near_diff sg)).mono fun _ ⟨f, g⟩ => funext fun i => pd_add i f g
  have n : Ev (normal R p (grd (φ+ψ) p) =
      normal R p (grd φ p) + normal R p (grd ψ p)) := by
    evt [e]
    rw [normal, e.self_of_nhds, Pi.add_apply, dotProduct_add]
    rfl
  refine ⟨(sf.and sg).mono (fun ⟨f, g⟩ => f.add g),
    ((tf.mono (le_max_left ..)).add (tg.mono (le_max_right ..))).congr e, ?_, ?_⟩
  · have b : Ev (max ‖normal R p (grd φ p)‖ ‖normal R p (grd ψ p)‖ ≤
        ‖normal R p (grd (φ+ψ) p)‖) := by
      evt [pf, pg, n]
      price! only [pf, pg, n]
    rcases max_choice m m' with eq | eq <;> rw [eq]
    · exact lf.mono_left (b.mono fun l => le_of_max_le_left l)
    · exact lg.mono_left (b.mono fun l => le_of_max_le_right l)
  · evt [pf, pg, n]
    rw [n, mul_add]
    exact add_pos pf pg

/-! ## Support bookkeeping for either cutoff commutator -/

theorem slot [Cur] (R : Region) {ι : Type} [Fintype ι] {P : Twin ι} {s : ℝ}
    {u : Twin.Field ι ℂ} {p : X 4}
    (hp : P.comm (R.cut s) u p ≠ 0) :
    p 0 ∈ Set.Icc s (s+R.h) := by
  constructor
  · refine le_of_not_gt fun i => hp ?_
    rw [P.comm_congr (R.cut_left i) EventuallyEq.rfl]
    simp only [Twin.comm, Pi.zero_apply, zero_smul, sub_zero]
    exact Twin.act_eq_zero _ EventuallyEq.rfl
  · refine le_of_not_gt fun i => hp ?_
    rw [P.comm_congr (R.cut_right i) EventuallyEq.rfl]
    simp [Twin.comm]

theorem Air.comm_local (h : q.Air r v) (hr : r ≤ 100)
    (P : ℋ (Twin k.Idx)) {s : ℋ ℝ} (hs : Ev (Set.Icc s (s+R.h) ⊆ q.col.I)) :
    Ev (∀ p ∈ tsupport (P.comm (R.cut s) v),
      p 0 ∈ Set.Icc s (s+R.h) ∧ p ∈ q.col.slab ∧ p ∈ q.box.zone) := by
  evt [q.room, q.collar_inside, hs, h.thin] with g i hs ht
  have z : tsupport (P.comm (R.cut s) v) ⊆ {p | p 0 ∈ Set.Icc s (s+R.h)} :=
    closure_minimal (fun _ hp => slot R hp) (isClosed_Icc.preimage (continuous_apply _))
  intro p hp
  have c : p ∈ q.col.slab := hs (z hp)
  refine ⟨z hp, c, mem_of_mem_nhds (i p c), le_of_not_gt fun hi => ?_⟩
  have pu : p ∈ tsupport v := Twin.tsupport_comm _ _ _ hp
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) pu
  filter_upwards [i p c,
    (X.continuous_tail.dist continuous_const).continuousAt.eventually (lt_mem_nhds hi)]
    with y hy j
  exact ht _ hy ((show r*q.mark ≤ q.box.r by price!).trans_lt j)

/-! ## Adjoint ears -/

/-- An adjoint pulse to test the reading against. -/
structure Ear (q : Desk R k) (a : ℋ (Atom R k)) (r m : ℝ) (t : Bool) (v : ℋ k.Field) : Prop
    extends q.High a r m where
  test : q.Test (q.pulse a true t v)
  amp : Amp K (q.lot a true t) R.mesh (10*q.x) v

namespace Ear

variable {u : ℋ k.Field}
variable (h : q.Ear a r m t v)
include h

local notation "z" => q.pulse a true t v
local notation "θ" => q.phase a true t

/-- After the reading commutator one still has a low-cap amplitude. -/
theorem demod {p : ℋ (X 4)} (hp : Ev (p ∈ q.box.zone)) :
    K.Tame p R.mesh (10*q.x + 4*m) (strip θ (q.readout z)) := by
  have near := (q.reach.and hp).mono fun ⟨r, p⟩ => (Metric.mem_ball.mp (r p)).le
  have cost : 0 ≤ 2*R.mesh := by price only [q.cash]
  have qs : K.Tame p R.mesh (2*R.mesh) q.Q :=
    ((q.dual_diag (by evt [near]; price!)).mono cost).prodMk (q.dual_off near)
  have core := h.core hp true t
  have raw := tame_demodComm (h.good true t) core (h.freq_mag t)
    (by price only [h.high, q.cash]) cost qs (q.curtain_tame p) (h.amp.tame p core.1)
  refine (raw.mono (by price only [h.high, q.cash])).congr ?_
  evt []
  filter_upwards with x
  rw [strip, ← phasor, ← inv_eq_of_mul_eq_one_left (clear_cis _)]
  rfl

theorem inside :
    Ev (∀ p ∈ tsupport (strip ψ (q.leaf u z)),
      p ∈ q.prism.zone ∧ p ∈ q.col.slab) := by
  have hs : Ev (Set.Icc (q.s-q.c.d/4) (q.s-q.c.d/4 + R.h) ⊆ q.col.I) := by
    evt [q.room, q.short_cut] with g s
    intro _ ht
    constructor <;> price!
  evt [h.test.toAir.comm_local (by norm_num) q.Q hs, q.room, q.short_cut] with cut g s
  have sub : tsupport (strip ψ (q.leaf u z)) ⊆ tsupport (q.readout z) :=
    closure_mono fun p hp e => hp (by simp [strip, leaf, pair, e])
  intro p hp
  obtain ⟨time, c, b⟩ := cut p (sub hp)
  have pt : p 0 ∈ Set.Icc (q.s-2*q.c.d) q.s := by constructor <;> price!
  exact ⟨⟨pt, b.2⟩, c⟩

variable {n b : ℝ}

/-- Nonstationary test. `φ` is the primal phase, possibly zero. -/
theorem mute (hb : R.mesh ≤ b) (hn : b < n)
    (f : q.Front t n (φ + θ))
    (w : ∀ p : ℋ (X 4), Ev (p ∈ q.col.slab ∧ p ∈ q.box.zone) →
      K.Tame p b c (strip φ u)) :
    K.Negl (q.reading u z) := by
  let F : ℋ (X 4 → ℂ) := strip (φ + θ) (q.leaf u z)
  have inside := h.inside (ψ := φ + θ) (u := u)
  have ht : Ev (tsupport F ⊆ q.prism.zone) :=
    inside.mono fun i _ hp => (i _ hp).1
  have rep : Ev (osc (φ + θ) F = q.reading u z) := by
    evt [ht]
    have e : q.leaf u z = (fun p => cis ((φ + θ) p) • F p) := by
      funext p
      unfold F
      rw [strip, smul_smul, mul_comm, clear_cis, one_smul]
    rw [reading, e]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (fun n => hp (ht n)), smul_zero]
  have cp : Ev (HasCompactSupport F) :=
    (ht.and q.little).mono fun ⟨h, l⟩ => l.1.of_isClosed_subset (isClosed_tsupport _) h
  have pos (p : ℋ (X 4)) (hp : Ev (p ∈ tsupport F)) :
      Ev (p ∈ q.box.zone) :=
    (hp.and (ht.and q.walls)).mono fun ⟨p, i, w⟩ => w.2.1 (i p)
  have lo (p : ℋ (X 4)) (hp : Ev (p ∈ tsupport F)) :
      K.Lo n (grd (φ + θ) p) := by
    have fg := (f.slopes p (pos p hp)).2.2.1
    dominance only [fg, h.normal_dom (h.core (pos p hp) true t) (grd (φ + θ) p)]
  refine (negl_osc_iso (B := K.val ^ b)
    (Ev.all (Real.rpow_pos_of_pos K.pos _)) cp ?_
    (K.pow_mag (c + (10*q.x + 4*m))).bd.modt ?_ ?_ ?_).congr rep
  · exact q.little.volume ht
  · intro p hp
    have hp' := pos p hp
    have he := w p (((inside.and hp).mono fun ⟨i, p⟩ => (i _ p).2).and hp')
    have hz := (h.demod hp').cap hb
    refine ((he.bilinear (hz.clm Green.flip) dot).neg.congr ?_).sym
    evt []
    filter_upwards with x
    change strip (φ + θ) (q.leaf u z) x = -pair _ _
    rw [strip, Pi.add_apply, neg_add, cis_add, strip, strip,
      pair, flip_smul, dotProduct_smul, smul_dotProduct, leaf,
      pair, smul_neg, smul_smul, mul_comm (cis _)]
  · intro p hp
    obtain ⟨s, tame, _⟩ := f.slopes p (pos p hp)
    exact ⟨fun _ _ => s.mono fun h => h.lower le_top,
      (tame.cap hb).sym.mono (by dominance only [lo p hp])⟩
  · intro p hp h
    exact hn.not_ge ((lo p hp).le (by dominance only [h]))

/-- An ear is deaf to lower-frequency fields. -/
theorem muted {r'}
    (hu : q.Air r' u) (w : q.collar.Band 0 b c u)
    (hb : R.mesh ≤ b) (hm : b < m) :
    K.Negl (q.reading u z) := by
  refine h.mute (φ := 0) (c := c) hb hm (by simpa using h.front true t) fun p hp => ?_
  have hc := hp.mono (·.1)
  have tame : K.Tame p b c u :=
    ⟨(hu.sm.and hp).mono (fun ⟨s, p⟩ => s _ p.2.1),
      (View.band_zero_bare (d := q.collar) (by price only [hb, q.cash])).mp w p hc⟩
  exact tame.congr (Ev.all (fun {_} => Eventually.of_forall (fun x => by simp [strip])))

end Ear

/-- Not heard by any ear of the given temporal sign (up to negligible). -/
def Quiet (q : Desk R k) (t : Bool) (u : ℋ k.Field) : Prop :=
  ∀ ⦃a : ℋ (Atom R k)⦄ ⦃r m : ℝ⦄ ⦃v : ℋ k.Field⦄,
    q.Ear a r m t v → K.Negl (q.reading u (q.pulse a true t v))

/-- A solution quiet to ears of like sign. -/
structure Mono (q : Desk R k) (r : ℝ) (t : Bool) (u : ℋ k.Field) : Prop
    extends q.Signal r u where
  same : q.Quiet t u
  opposite : q.Quiet (!t) (star u)

theorem High.quiet (h : q.High a r m)
    (hv : Amp K (q.lot a d t) R.mesh c v) : q.Quiet t (q.pulse a d t v) := by
  intro _ _ n _ e
  refine e.mute (c := c) le_rfl (by price only [h.high, q.cash])
    ((h.front d t).add (e.front true t)) fun p hp => ?_
  refine (hv.tame p (((h.contains d t).and hp).mono fun ⟨s, p⟩ => s p.2.1)).congr ?_
  exact Ev.all (fun {_} => Eventually.of_forall fun y => by
    rw [strip, pulse, WKB.wave, ← phasor, smul_smul, clear_cis, one_smul])

theorem High.mono (h : q.High a r m)
    (hv : q.Sol a false t c v) :
    q.Mono (r+1) t (q.pulse a false t v) := by
  have b : Amp K (q.lot a true (!t)) R.mesh c (star v) := by
    cases t <;> exact hv.1.clm (starL ℝ).toContinuousLinearMap
  refine ⟨h.signal hv, h.quiet hv.1, ?_⟩
  have e [Cur] : star (q.pulse a false t v) = q.pulse a true (!t) (star v) := by
    funext p
    rw [Pi.star_apply, pulse, pulse, WKB.wave, WKB.wave, star_smul]
    cases t <;> simp [carrier, freq, lot, ← Complex.exp_conj]
  simp only [e]
  exact h.quiet b

variable {u : ℋ k.Field}

theorem Quiet.add (fu : q.Quiet t u) (fv : q.Quiet t v) (hu : q.Air r u) (hv : q.Air r v) :
    q.Quiet t (u+v) :=
  fun _ _ _ _ e => ((fu e).add (fv e)).congr ((add_reading hu hv e.test).mono Eq.symm)

theorem Quiet.smul (fu : q.Quiet t u) {z : ℋ ℂ} (hz : K.Modt z) :
    q.Quiet t (z • u) := by
  intro _ _ _ _ e
  simp only [smul_reading]
  exact hz.mul_negl (fu e)

namespace Mono

variable (hu : q.Mono r t u)
include hu

theorem widen {r'} (hr : r ≤ r') : q.Mono r' t u :=
  ⟨hu.toSignal.widen hr, hu.same, hu.opposite⟩

theorem add (hv : q.Mono r t v) : q.Mono r t (u+v) :=
  ⟨hu.toSignal.add hv.toSignal, hu.same.add hv.same hu.toAir hv.toAir,
    by simp only [star_add]; exact hu.opposite.add hv.opposite hu.toAir.star hv.toAir.star⟩

theorem smul {z : ℋ ℂ} (hz : K.Modt z) : q.Mono r t (z • u) := by
  refine ⟨hu.toSignal.smul hz, hu.same.smul hz, ?_⟩
  simp only [star_smul]
  obtain ⟨_, b⟩ := hz
  exact hu.opposite.smul ⟨_, b.mono_left (Ev.all (by intro; rw [norm_star]))⟩

theorem star : q.Mono r (!t) (star u) :=
  ⟨hu.toSignal.star, hu.opposite, by simpa using hu.same⟩

theorem neg : q.Mono r t (-u) := by
  simpa using hu.smul (K.const_bd (-1:ℂ)).modt

theorem sub (hv : q.Mono r t v) : q.Mono r t (u-v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

end Mono

section
variable {I : ℋ Type} [∀ [Cur], Nonempty I] {s : ℋ (Finset I)}
  {f : ℋ (I → k.Field)} (hs : K.Modt (s.card : ℋ ℝ))
include hs

theorem quiet_sum
    (h : ∀ i : ℋ I, Ev (i ∈ s) → q.Air r (f i))
    (g : ∀ i : ℋ I, Ev (i ∈ s) → q.Quiet t (f i)) :
    q.Quiet t (∑ i ∈ s, f i) := by
  intro _ _ _ _ e
  refine Scale.Negl.congr ?_ ((sum_reading e.test h).mono Eq.symm)
  exact Scale.Negl.dhsum hs (fun i hi => g i hi e)

theorem mono_sum (h : ∀ i : ℋ I, Ev (i ∈ s) → q.Mono r t (f i)) :
    q.Mono r t (∑ i ∈ s, f i) := by
  refine ⟨signal_sum hs (fun i hi => (h i hi).toSignal),
    quiet_sum hs (fun i hi => (h i hi).toAir) (fun i hi => (h i hi).same), ?_⟩
  simp only [star_sum]
  exact quiet_sum hs (fun i hi => (h i hi).toAir.star) (fun i hi => (h i hi).opposite)

end

/-! ## Reading tile coefficients -/

/-- Displacement coefficient of a single-sign component as a projection
of the original source. Only need to resolve a tile on the testing side. -/
theorem High.projects (h : q.High a r m) (hm : R.base ≤ m)
    (hu : q.Start u) (hv : q.Mono 8 false v)
    (w : q.collar.Band 0 (R.base/2) c (u - (v + star v))) :
    Projects q.c q.x q.f a (coeff (q.D v) a) := by
  obtain ⟨p, g⟩ := h.resolve Ink.zero h.ink_stencil.neg
  let z : ℋ k.Field := q.pulse a true false p.1
  let y : ℋ k.Field := q.pulse a true true p.2
  have ep : q.Ear a r m false p.1 := ⟨h, h.test g.pos, g.pos.1⟩
  have en : q.Ear a r m true p.2 := ⟨h, h.test g.neg, g.neg.1⟩

  -- Extract the displacement coefficient using the adjoint two-ray resolution.
  have ex : K.Negl (q.reading v (z+y) - coeff (q.D v) a) :=
    hv.toSignal.extract_disp (ep.test.add en.test) (by norm_num) g.disp g.velo
  have i : K.Negl (q.reading v z) := hv.same ep

  -- In the remaining reading we can restore the full solution.
  have j : K.Negl (q.reading (star v) y) := hv.opposite en
  have vs := hv.toSignal.add hv.toSignal.star
  have l : K.Negl (q.reading (u - (v + star v)) y) :=
    en.muted (((hu.toSignal.widen (by norm_num)).sub vs).toAir) w
      (by price only [q.cash]) (by price only [q.cash, hm])
  have n : K.Negl (q.reading u y - ∫ p, pair (q.f p) (y p)) := hu.reading_source en.test

  refine ⟨_, (g.neg.1.clm Green.flip).weaken (by price only [q.cash]),
    ((((i.sub ex).sub j).sub l).add n).congr ?_⟩
  have tz : q.Test z := ep.test
  have ty : q.Test y := en.test
  evt [reading_add hv.toAir tz ty, add_reading hv.toAir hv.toAir.star ty,
    sub_reading hu.toAir vs.toAir ty] with r s t
  have e (x : X 4) : WKB.wave a.φ (-a.M) (fun x => Green.flip (p.2 x)) x =
      Green.flip (y x) :=
    (flip_smul _ _).symm
  rw [r, t, s]
  simp only [e, pair]
  abel

/-- One sign and low-frequency displacement suffice to conclude the
solution is low (up to a buffer). To see this: subtract a low lift to
zero out displacement, then we can read off the high velocity
coefficients by ears of the same sign. -/
theorem Mono.low (hu : q.Mono 12 false u)
    (hd : (View.all K (X 3)).Band 0 R.base c (q.D u))
    (hv : (View.all K (X 3)).Band 0 (2*q.x) c (q.N u)) :
    q.collar.Band 0 (slow R) (c + 50*q.x) u := by
  have hx : R.mesh ≤ R.base := by price only [q.cash]
  have hy : R.base ≤ slow R := by unfold slow; price only [q.cash]
  obtain ⟨w, g, b, d, n⟩ := q.lift hx hd hu.toAir.smooth_D (hu.toAir.near.mono (·.1))
  have l := (hu.toSignal.widen (by norm_num)).sub g
  have dv : Ev (q.D (u-w) = 0) := by
    evt [d]
    change q.D u - q.D w = 0
    rw [d, sub_self]
  have nv : Ev (q.N (u-w) = q.N u) := by
    evt [hu.toAir.N_sub g.toAir, n] with e n
    rw [e, n, sub_zero]

  have high (a : ℋ (Atom R k)) (ha : Ev (a ∈ q.frame 20 (slow R) (3*q.x))) :
      K.Negl (coeff (q.N u) a) := by
    obtain ⟨m, hm, h⟩ := frame_high ha le_rfl (by price only [q.cash, hy]) le_rfl
    obtain ⟨v, test, amp, disp⟩ := h.probe
    have e : q.Ear a 20 m false v := ⟨h, test, amp⟩
    have i := l.extract_velocity test (by norm_num) dv disp
    have j := hu.same e
    have k := e.muted g.toAir (b.restrict q.collar_sub) hx
      (by unfold slow at hm; price only [hm, q.cash])
    refine ((j.sub k).sub i).congr ?_
    evt [nv, sub_reading hu.toAir g.toAir test] with nv s
    rw [nv, s]
    abel

  have vel := q.frame_detect (by price only [q.cash]) (by norm_num) (by norm_num)
    (hx.trans hy) (by constructor <;> price only [q.cash]) hv (hu.toAir.near.mono (·.2)) high
  exact (hu.toSignal.estimate (hx.trans hy) (by norm_num)
    ((hd.widen hy).grow (by price only [q.cash])) vel).grow (by unfold slow; price only [q.cash])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Desk
