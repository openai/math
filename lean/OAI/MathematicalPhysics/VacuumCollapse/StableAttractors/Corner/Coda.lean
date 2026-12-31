module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Motion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Phys.PhysRates -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Optics -- internal
import Mathlib.Topology.Algebra.Polynomial -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Physical correction at a column

Return to physical inner variables; use the optical correction and band
calculus to solve the remaining rapid error exactly, and read back the new
outgoing radiation.

[V] K3. Outline:

* Poly: spatial polynomials.
* Inactivity: on idle slabs the physical residual is slow and polynomial.
  It thus vanishes if all non-decaying terms vanish.
* Chord: band limitation; swept through the equation.
* Desk.band: inductive band limitation by the outgoing correction.
* Amended: correction in demodulated representation.
* Desk.work: specification of this edit (including caps and emission).

API at end: `inactive`, `after`, `after_good`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false
noncomputable section

-- begin internal

section
open scoped Accelerate
set_option synthInstance.maxSize 512

section
namespace Phys
open scoped Price
open ER Veil Focus Focus.Rows Filter Topology Quartic

/-! ## Cartesian spatial polynomials

These are generated on a time slab by coordinates and functions of time.
We use them to reason both about inactive times and frequency bands.
-/

inductive Poly (S : Set ℝ) : W → Prop where
  | coord (i : Fin 4) : Poly S (fun x => x i)
  | time (a : ℝ → ℂ) : COn ⊤ a S → Poly S (fun x => a (x 0))
  | add {u v} : Poly S u → Poly S v → Poly S (u+v)
  | mul {u v} : Poly S u → Poly S v → Poly S (u*v)
  | congr {u v} : Poly S u → Set.EqOn u v (cyl S) → Poly S v

variable {S T : Set ℝ} {h : Hub} {z : Tick} {i j t : Tone}

namespace Poly
variable {u : W}

theorem slab (o : IsOpen S) : IsOpen (cyl S) :=
  o.preimage (continuous_apply 0)

theorem const (a : ℂ) : Poly S (fun _ => a) :=
  time _ (fun _ _ => contDiffAt_const)

theorem zero : Poly S 0 := const 0

theorem sum {ι : Type*} {s : Finset ι} {f : ι → W} (hf : ∀ i ∈ s, Poly S (f i)) :
    Poly S (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero hf

theorem mono (p : Poly S u) (sub : T ⊆ S) : Poly T u := by
  induction p with
  | coord => exact .coord _
  | time _ a => exact .time _ fun x hx => a x (sub hx)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | congr _ e a => exact a.congr (fun _ hx => e (sub hx))

theorem smooth (p : Poly S u) (o : IsOpen S) {x : Pt} (hx : x ∈ cyl S) : CAt ⊤ u x := by
  induction p with
  | coord j => exact (Complex.ofRealCLM.comp (Axes.coord j)).contDiff.contDiffAt
  | time _ a => exact (a _ hx).chain (x := x) (Axes.coord 0).contDiff.contDiffAt
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | congr _ e a => exact a.congr_of_eventuallyEq (eq_germ e (slab o) hx).symm

theorem deriv (p : Poly S u) (o : IsOpen S) (s : Fin 4) : Poly S (pd s u) := by
  induction p with
  | coord j =>
    let L : Pt →L[ℝ] ℂ := Complex.ofRealCLM.comp (Axes.coord j)
    exact (const _).congr fun _ _ => (pd_of s L.hasFDerivAt).symm
  | time a sm =>
    let L : Pt →L[ℝ] ℝ := Axes.coord 0
    refine (time (fun y => fderiv ℝ a y (L (axis Pt s))) (fun y hy =>
      ((sm y hy).fderiv_right (by simp)).clm_apply contDiffAt_const)).congr ?_
    exact fun x hx => (pd_of s
      (((sm (L x) hx).diff le_top).hasFDerivAt.comp _ L.hasFDerivAt)).symm
  | add p q a b =>
    exact (a.add b).congr fun _ hx =>
      (pd_add s ((p.smooth o hx).diff le_top) ((q.smooth o hx).diff le_top)).symm
  | mul p q a b =>
    exact ((a.mul q).add (p.mul b)).congr fun _ hx =>
      (pd_mul s ((p.smooth o hx).diff le_top) ((q.smooth o hx).diff le_top)).symm
  | congr _ e a => exact a.congr fun _ hx => pd_congr s (eq_germ e (slab o) hx)

theorem band (p : Poly S u) (o : IsOpen S) {b : ℝ} (hb : 0 ≤ b) (d : X 3) :
    HyperBand S d b 0 u := by
  induction p with
  | coord => exact .coord _
  | time _ sm => exact .time _ (.all sm)
  | add _ _ a c => exact a.add c
  | mul _ _ a c => simpa using a.mul c o hb (by simp)
  | congr _ e a => exact a.congr o (Ev.const_iff.mpr e)

theorem hyper {d : X 3} {b : ℝ} {v : ℋ W} (p : Ev (Poly S v))
    (o : IsOpen S) (hb : 0 ≤ b) : HyperBand S d b 0 v :=
  fun ε h => p.mono fun a => Ev.const_iff.mp (a.band o hb d ε h)

private theorem ray (p : Poly S u) {x : Pt} (hx : x ∈ cyl S) :
    ∃ f : Polynomial ℂ, ∀ s : ℝ, u (dilate s x) = f.eval (s : ℂ) := by
  induction p with
  | coord i =>
    cases i using Fin.cases with
    | zero => exact ⟨Polynomial.C (x 0), by simp [dilate]⟩
    | succ i =>
      exact ⟨Polynomial.X * Polynomial.C (X.tail x i : ℂ), by simp [dilate, -Polynomial.X_mul_C]⟩
  | time a => exact ⟨Polynomial.C (a (x 0)), by simp [dilate]⟩
  | add _ _ a b => exact a.elim fun f e => b.elim fun g h => ⟨f+g, by simp [e, h]⟩
  | mul _ _ a b => exact a.elim fun f e => b.elim fun g h => ⟨f*g, by simp [e, h]⟩
  | congr _ h a =>
    exact a.elim fun f e => ⟨f, fun s => (h (by simpa [cyl, dilate] using hx)).symm.trans (e s)⟩

theorem fade (p : Poly S u) {x : Pt} (hx : x ∈ cyl S)
    (lim : Tendsto (fun s => u (dilate s x)) atTop (𝓝 0)) :
    ∀ s, u (dilate s x) = 0 := by
  obtain ⟨f, e⟩ := p.ray hx
  simp_rw [e] at lim ⊢
  rcases lt_or_ge 0 f.degree with h | h
  · have a : Tendsto (fun s : ℝ => ‖(s : ℂ)‖) atTop atTop := by
      exact tendsto_atTop_mono (f := id) (fun _ => by simpa using le_abs_self _) tendsto_id
    exact False.elim (not_tendsto_atTop_of_tendsto_nhds lim.norm (f.tendsto_norm_atTop h a))
  rw [Polynomial.eq_C_of_degree_le_zero h] at lim ⊢
  simp_rw [Polynomial.eval_C] at lim ⊢
  exact fun _ => tendsto_nhds_unique tendsto_const_nhds lim

theorem taylor (p : Regular ordinary h.dom u) (n : ℕ) :
    Poly h.times (spatial n u) := by
  induction n generalizing u with
  | zero =>
    refine time (fun s => u (X.cons s 0)) fun s hs => ?_
    have a : X.cons s 0 ∈ h.dom := by simpa [Hub.dom, rad, Hub.times] using hs
    apply (Ev.const_iff.mp p.cOn _ a).chain (f := fun y => X.cons y 0)
    exact ((X.consEquiv _).toContinuousLinearEquiv.contDiff.comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt
  | succ n ih =>
    have a (i : Fin 3) := (coord i.succ).mul (ih (p.meanD i))
    exact (sum (s := Finset.univ) (fun i _ => a i)).congr fun _ _ => by
      simp [spatial, Finset.sum_apply, Complex.real_smul]

theorem inset_poly {v : Sheet} (p : Tame h.dom z v) (hi : i.tick ≤ z) :
    Poly h.times (coef i (inset v)) := by
  rw [inset, coef_mk]
  exact sum fun _ _ => taylor (Silk.cellwise p (down hi (Nat.sub_le ..))) _

theorem jac (hh : h.Good) (j : Fin 3) (s : Fin 4) (i : Tone) :
    Poly h.times (coef i (Face.inner.B h j s)) := by
  refine inset_poly (v := C (h.jacField j.succ s)) (fun t _ => ?_) le_rfl
  rw [coef_C]
  split
  · exact hh.jac_reg j.succ s
  · exact .zero

end Poly

theorem polySweep (hh : h.Good) (o : IsOpen S) (sub : S ⊆ h.times) :
    Sweep h (fun _ (u : Unit → W) => Poly S (u ())) where
  zero := .zero
  const _ _ _ := .const _
  jac j s i := (Poly.jac hh j s i).mono sub
  add := Poly.add
  mul _ := Poly.mul
  pd' p := p.deriv o

/-! ## Inactivity -/

variable {e : ℝ} {x : Pt} {c : Coil}

def hours (h : Hub) (e : ℝ) := {s ∈ h.times | e < |s-h.t|}

theorem open_hours : IsOpen (hours h e) :=
  h.open_times.inter (isOpen_lt continuous_const (continuous_id'.sub continuous_const).abs)

theorem late {u : W} {n : ℕ}
    (hh : h.Good) (p : Plain h .inner n u) (early : ∀ j ≤ n, term h .inner n u j = 0) :
    Rate ordinary h .inner (1/2) u := by
  have a : below (n+1) (term h .inner n u) = 0 :=
    Finset.sum_eq_zero fun _ hj => early _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  simpa only [a, sub_zero] using Expansion.tail p hh (n+1)
    (e := 1/2) (by push_cast; price)

theorem dry_eq (a : Active h e z c) (hi : i.tick ≤ z) (hx : x ∈ Idle h e) (l : IdS) :
    coef i (c.innerWave h l) x = coef i (c.read h .inner (.wave l)) x :=
  dry_wave (fun j hj l => (a j (hj.trans hi) l).2 x hx) l

theorem det_dilate (h : Hub) (x : Pt) (s : ℝ) :
    h.innerDet (dilate s x) = h.innerDet x := rfl

theorem fade_ray (hh : h.Good) {u v : W} (p : Poly (hours h e) u)
    (d : Rate ordinary h .inner (1/2) v)
    (scale : ∀ y ∈ Idle h e, v y = h.innerDet y * R y^2 * u y)
    (hx : x ∈ Idle h e) (pos : 0 < rad x) :
    ∀ s, u (dilate s x) = 0 := by
  have cx : x ∈ h.cone := ⟨hx.1, pos⟩
  apply p.fade hx
  rw [Metric.tendsto_nhds]
  intro ε he
  have hn : 0 < ‖h.innerDet x‖ := norm_pos_iff.mpr (hh.innerDet_ne hx.1)
  change ∀ᶠ s in Face.inner.tip, _
  filter_upwards [Face.eventually_rim (f := .inner) cx, d.small_on_ray cx
    (e := 0) (by norm_num) (ε := ε/2*‖h.innerDet x‖) (by positivity)] with s far small
  have one : 1 ≤ ‖R (dilate s x)‖ := by
    rw [R, (rho_germ far.2).self_of_nhds, Complex.norm_real, Real.norm_of_nonneg (rad_nonneg _)]
    exact far.2
  rw [scale (dilate s x) hx, det_dilate, norm_mul, norm_mul, norm_pow, mul_zero, Real.rpow_zero, mul_one] at small
  rw [dist_zero_right]
  price only [he, hn, small, one]

theorem fade_idle (hh : h.Good) {u v : W} (p : Poly (hours h e) u)
    (d : Rate ordinary h .inner (1/2) v)
    (scale : ∀ y ∈ Idle h e, v y = h.innerDet y * R y^2 * u y)
    (hx : x ∈ Idle h e) : v x = 0 := by
  rw [scale x hx]
  suffices u x = 0 from by rw [this, mul_zero]
  rcases (rad_nonneg x).lt_or_eq with pos | eq
  · simpa [dilate_one] using fade_ray hh p d scale hx pos 1
  let y := X.cons (x 0) h.d
  have pos : 0 < rad y := by simp [y, rad, show len h.d = 1 from hh.label]
  have e : dilate 0 y = x := by
    simp [dilate, y, ← len_eq_zero.mp eq.symm]
  rw [← e]
  exact fade_ray hh p d scale (x := y) hx pos 0

namespace Setup
variable (s : Setup h z c)
include s

theorem feed_poly (hi : i.tick ≤ z) (l : Port) : Poly h.times (coef i (feed c l)) :=
  Poly.inset_poly (s.bg (.port l)) hi

variable (a : Active h e z c)
include a

theorem idle_mute (hi : i.tick ≤ z) (l : IdS) :
    Suppress high (Idle h e) i (coef i (c.physical h l)) :=
  fun k x hx => s.silent hi k hx.1 fun j hj => (a j (hj.trans hi) l).2 x hx

theorem idle_poly (hi : i.tick ≤ z) (l : IdS) :
    Poly (hours h e) (coef i (c.physical h l)) := by
  by_cases k : i.k = 0
  · refine ((Poly.inset_poly (s.bg (.bulk l)) hi).mono (fun _ hx => hx.1)).congr ?_
    intro x hx
    rw [s.mean hi k l hx.1, Coil.slow, coef_add, Pi.add_apply, (a i hi l).1 x hx, add_zero]
    rfl
  exact Poly.zero.congr (s.idle_mute a hi l k).symm

theorem inactive (lo : SolvedBefore h z c) (hi : i.tick ≤ z) (l : IdS)
    (early : ∀ j ≤ i.n, term h .inner i.n (coef i (c.read h .inner (.wave l))) j = 0) :
    Vanishes (Idle h e) (c.read h .inner (.wave l)) i := by
  intro x hx
  by_cases k : i.k = 0
  · have p := (polySweep s.good (open_hours (h := h) (e := e)) (fun _ hx => hx.1)).full
      (c := fun _ => c)
      (fun l _ hj => s.idle_poly a hj l)
      (fun l _ hj => (s.feed_poly hj l).mono fun _ hy => hy.1)
      l i hi
    refine fade_idle s.good p (late s.good (s.read s.good _ i hi) early) (fun y hy => ?_) hx
    simpa [dry_eq a hi hy l, turn, k] using s.bridge lo hi l hy.1
  · have o : IsOpen (Idle h e) := Poly.slab open_hours
    have mute := (muteSweep s.good highLaw o (fun _ hx => hx.1)).full
      (c := fun _ => c)
      (fun l _ hj => s.idle_mute a hj l)
      (fun l _ hj k _ hy => s.feed_mute hj l k hy.1)
      l i hi k hx
    simpa [dry_eq a hi hx l, mute] using s.bridge lo hi l hx.1

theorem fault_idle (lo : SolvedBefore h z c) (hi : i.tick ≤ z) (l : IdS)
    (d : Blank h .inner i.n (coef i (c.read h .inner (.wave l)))) :
    Set.EqOn (fault h c i l) 0 (Idle h e) := by
  intro x hx
  rw [Pi.zero_apply, s.exact lo hi l hx.1, reinst_zero, dry_eq a hi hx]
  exact s.inactive a lo hi l (fun j _ => congrFun d j) x hx

end Setup

/-- helm4 support in the slow time variable. -/
theorem helm_zero {t k : ℝ} {f : W} (h : ∀ x, x 0 = t → f x = 0)
    {x : Pt} (hx : x 0 = t) : helm4 k f x = 0 := by
  have v (y : X 3) : f (X.cons (x 0) y) = 0 := h _ (by simp [hx])
  simp [helm4, helm, v]

theorem helm_idle {f : W} {e : ℝ} (hf : Set.EqOn f 0 (Idle h e)) (k : ℝ) :
    Set.EqOn (helm4 k f) 0 (Idle h e) := by
  intro x hx
  refine helm_zero (fun y hy => hf ?_) rfl
  simpa [Idle, Hub.cyl, hy] using hx

/-! ## Hyper-frequency bands

When b=0, the vanishing requirement below is void. For b>0,
it makes the band radius compatible with multiplication.
-/

def phantom (h : Hub) (i : Tone) := h.b ≠ 0 ∧ i.δ = false ∧ high i

theorem phantomLaw : MaskLaw (phantom h) where
  excited a := Or.inl a.2.2
  split mix a := (highLaw.split mix a.2.2).imp
    (fun hi => ⟨a.1, pure_left _ mix.le_left a.2.1, hi⟩)
    (fun hj => ⟨a.1, pure_left _ mix.le_right a.2.1, hj⟩)

abbrev BandAt (h : Hub) (i : Tone) (u : ℋ W) :=
  HyperBand h.times h.d h.b i.k u

structure Chord (h : Hub) (i : Tone) (u : ℋ W) : Prop where
  mute : Ev (Suppress (phantom h) h.cyl i u)
  band : BandAt h i u

variable {u v : ℋ W}

theorem band_zero (p : Ev (Set.EqOn u 0 h.cyl)) : BandAt h i u :=
  HyperBand.zero.congr h.open_times (p.mono fun a => a.symm)

namespace Chord

theorem zero : Chord h i (0 : ℋ W) :=
  ⟨.all (fun _ _ _ => rfl), HyperBand.zero⟩

theorem poly (hh : h.Good) (p : Ev (Poly h.times u))
    (q : Ev (Suppress high h.cyl i u)) : Chord h i u := by
  refine ⟨q.mono (fun a b => a b.2.2), ?_⟩
  by_cases e : i.k = 0
  · rw [BandAt, e, Int.cast_zero]
    exact Poly.hyper p h.open_times hh.b_nonneg
  · exact band_zero (q.mono fun a => a e)

theorem add (a : Chord h i u) (b : Chord h i v) : Chord h i (u+v) :=
  ⟨(a.mute.and b.mute).mono fun p => p.1.add p.2,
    HyperBand.add a.band b.band⟩

theorem pd' (a : Chord h i u) (s : Fin 4) : Chord h i (pd s u) :=
  ⟨a.mute.mono fun p => p.diff h.open_cyl s, HyperBand.pd a.band s⟩

theorem mul (hh : h.Good) (mix : Tone.Mix i j t) (a : Chord h i u) (b : Chord h j v) :
    Chord h t (u*v) := by
  refine ⟨(a.mute.and b.mute).mono (fun p => Suppress.mul phantomLaw mix p.1 p.2), ?_⟩
  by_cases ok : h.b = 0 ∨ i.k = 0 ∨ j.k = 0
  · rw [BandAt, ← mix.k, Int.cast_add]
    refine HyperBand.mul a.band b.band h.open_times hh.b_nonneg (ok.imp_right ?_)
    rintro (e | e) <;> simp [e]
  push Not at ok
  apply band_zero
  evt [a.mute, b.mute] with p q
  intro x hx
  rcases primal_either mix with d | d
  · simp [p ⟨ok.1, d, ok.2.1⟩ hx]
  · simp [q ⟨ok.1, d, ok.2.2⟩ hx]

end Chord

theorem bandSweep (hh : h.Good) : Sweep h (@Chord h) where
  zero := .zero
  const hk _ _ := .poly hh (.all (.const _)) (.all fun k => (k hk).elim)
  jac j s i := .poly hh (.all (Poly.jac hh j s i))
    (.all (Suppress.jac hh highLaw Set.Subset.rfl _ _))
  add := @Chord.add _
  mul mix := @Chord.mul _ _ _ _ _ _ hh mix
  pd' := @Chord.pd' _

theorem Setup.zero_poly (s : Setup h z c) (l : IdS) :
    Poly h.times (coef 0 (c.physical h l)) := by
  refine (Poly.inset_poly (s.bg (.bulk l)) (i := 0) bot_le).congr fun x hx => ?_
  rw [s.mean bot_le rfl l hx, Coil.slow, coef_add, Pi.add_apply, s.sing0 l hx, Pi.zero_apply, add_zero]
  rfl

namespace Desk
variable {K : Scale} {d : ℋ Coil}
variable (D : Desk h K z d)
include D

theorem band_feed (hi : i.tick ≤ z) (l : Port) : Chord h i (coef i (feed d l)) :=
  .poly D.good (D.setup.mono fun s => s.feed_poly hi l) (D.setup.mono fun s => s.feed_mute hi l)

theorem mute (hi : i.tick < z) (l : IdS) :
    Ev (Suppress (phantom h) h.cyl i (coef i (d.physical h l))) := by
  by_cases p : phantom h i
  · have a : Ev (∀ j : Tone, j.tick ≤ i.tick → Vanishes h.cyl (d.amp .inner l) j) :=
      gather fun j hj => D.can.resolve_left p.1 j (hj.trans_lt hi)
        (pure_left _ hj p.2.1) l
    evt [D.setup, a] with s a
    exact fun _ x hx => s.silent hi.le p.2.2 hx fun j hj => a j hj x hx
  · exact .all fun q => (p q).elim

theorem band_initial (l : IdS) :
    BandAt h 0 (coef 0 (d.physical h l)) := by
  simp only [BandAt, Tone.k_zero, Int.cast_zero]
  exact Poly.hyper (D.setup.mono fun s => s.zero_poly l) h.open_times D.good.b_nonneg

section
variable (hi : i.tick ≤ z) (ne : i ≠ 0)
  (low : ∀ j : Tone, j.tick < i.tick → ∀ l, BandAt h j (coef j (d.physical h l)))
include hi low

theorem band_force (l : IdS) :
    BandAt h i (force h d i l) :=
  ((bandSweep D.good).force_ok (c := @d)
    (fun l j hj => ⟨D.mute (hj.trans_le hi) l, low j hj l⟩)
    (fun l => (bandSweep D.good).ports (c := @d) l fun _ hj => D.band_feed (hj.trans hi) l) l).band

include ne

theorem band_source (l : IdS) :
    BandAt h i (hel4 i.k (coef i (d.physical h l)) + fault h d i l) := by
  have a := (HyperBand.mul (D.band_force hi low l)
    (HyperBand.time h.pitch (D.good.pitch_reg K.g).cOn)
    h.open_times D.good.b_nonneg (.inr (by simp))).neg
  rw [add_zero] at a
  exact a.congr h.open_times (D.setup.mono fun s _ hx => (s.source hi ne l hx).symm)

theorem correct (l : IdS) :
    ∃ a : ℋ (Sky → ℂ),
      Correction K.g h.times h.d h.b i.k (coef i (d.physical h l)) (fault h d i l) a :=
  ErrorData.correct ⟨D.rapid hi l, D.rapid_std hi l, D.conic hi l, D.band_source hi ne low l⟩
    h.open_times D.good.label D.good.b_nonneg (by price only [D.good.b_small, D.good.small])

end

/-- Below the new tick there is no error to correct. Thus the band property
provided by correction belongs to the physical column itself. -/
theorem band (i : Tone) (hi : i.tick < z) (l : IdS) :
    BandAt h i (coef i (d.physical h l)) := by
  induction i using (InvImage.wf Tone.tick wellFounded_lt).induction generalizing l with
  | h i ih =>
    by_cases e : i = 0
    · subst i; exact D.band_initial l
    obtain ⟨_, p⟩ := D.correct hi.le e (fun j hj => ih j hj (hj.trans hi)) l
    apply p.band.congr h.open_times
    evt [D.setup, D.lower] with s lo
    intro x hx
    have v := s.low lo hi l
    have a : helm4 i.k (fault h d i l) x = 0 :=
      helm_zero (fun _ hy => v (show _ ∈ h.times by rw [hy]; exact hx)) rfl
    rw [Pi.add_apply, a, add_zero]

theorem correction (i : Tone) (hi : i.tick = z) (l : IdS) :
    ∃ a : ℋ (Sky → ℂ),
      Correction K.g h.times h.d h.b i.k (coef i (d.physical h l)) (fault h d i l) a := by
  have ne : i ≠ 0 := by
    rintro rfl
    exact (show 0 < (0 : Tone).tick.n from hi.symm ▸ D.positive).false
  exact D.correct hi.le ne (fun j hj => D.band j (hj.trans_le hi.le)) l

theorem time_fault (e : ℝ) (he : h.b < e) (i : Tone) (hi : i.tick = z) (l : IdS) :
    Ev (Set.EqOn (fault h d i l) 0 (Idle h e)) := by
  evt [D.setup, D.active e he, D.lower, D.wave i hi l] with s a lo w
  exact s.fault_idle a lo hi.le l w

end Desk

end Phys
end

namespace Phys
open ER Focus Focus.Rows Filter Topology Quartic

/-! ## The outgoing edit -/

variable {h : Hub} {i : Tone} {z : Tick} {c : Coil} {x : Pt}

def patch (h : Hub) (c : Coil) (i : Tone) (l : IdS) : W :=
  lower i.k (base h c) (helm4 i.k (fault h c i l))

def returnData (h : Hub) (z : Tick) (c : Coil) : After where
  delta := patch h c
  tip k x l := term h .inner 0 (patch h c (Tone.ofNK z.n k z.δ) l) 0 x

def amended (h : Hub) (z : Tick) (c : Coil) :=
  addAfter c z (returnData h z c)

theorem emission (hi : i.tick = z) (l : IdS) (x : Pt) :
    (returnData h z c).tip i.k x l = term h .inner 0 (patch h c i l) 0 x := by
  simp [returnData, ← hi]

namespace Amended

theorem early (hi : i.tick < z) (s : Strand) :
    coef i (amended h z c s) = coef i (c s) := by
  simp [amended, addAfter, Coil.editFace, Coil.coef_edit, hi.ne]

theorem bg (b : BG) : amended h z c (.bg b) = c (.bg b) := by
  ext i
  simp [amended, addAfter, Coil.editFace, Coil.coef_edit]

theorem port : (amended h z c).physicalPorts = c.physicalPorts := by
  simp [Coil.physicalPorts, Coil.port, bg]

theorem chi (B : Veil.Branch) :
    amended h z c (.front .inner (.chi B)) = c (.front .inner (.chi B)) := by
  ext i
  simp [amended, addAfter, Coil.editFace, Coil.coef_edit]

theorem sing (l : IdS) :
    coef i (amended h z c (.front .inner (.sing l))) =
      coef i (c (.front .inner (.sing l))) +
        if i.tick = z ∧ i.k = 0 then patch h c i l else 0 := by
  simp [amended, addAfter, Coil.editFace, Coil.coef_edit, returnData, ite_and]

theorem amp (l : IdS) :
    coef i (amended h z c (.front .inner (.amp l))) =
      coef i (c (.front .inner (.amp l))) +
        if i.tick = z ∧ i.k ≠ 0 then patch h c i l else 0 := by
  simp [amended, addAfter, Coil.editFace, Coil.coef_edit, returnData, ite_and]

theorem set (hz : z ≠ 0) (s : Setup h z c)
    (p : ∀ i : Tone, i.tick = z → ∀ l, Plain h .inner 0 (patch h c i l)) :
    Setup h z (amended h z c) where
  good := s.good
  bg l := bg _ ▸ s.bg l
  front l i hi := by
    have a (eq : i.tick = z) (l) : Plain h .inner i.n (patch h c i l) := by
      simpa using ((p i eq l).series.delay s.good i.n).std.plain
    cases l with
    | sing l =>
      rw [sing]
      apply (s.front (.sing l) i hi).add
      split
      · rename_i e; exact a e.1 l
      · exact .zero
    | amp l =>
      rw [amp]
      apply (s.front (.amp l) i hi).add
      split
      · rename_i e; exact a e.1 l
      · exact .zero
    | chi B =>
      rw [chi]; exact s.front (.chi B) i hi
  bhush l := by rw [bg]; exact s.bhush l
  shush l i hi k x hx := by
    change i.k ≠ 0 at k
    rw [Coil.sing, sing, ite_eq_right (by simp [k]), add_zero]
    exact s.shush l i hi k x hx
  chush B := by rw [Coil.chi, chi]; exact s.chush B
  ahush l i hi k x hx := by
    rw [Coil.amp, amp, ite_eq_right (by simp [k]), add_zero]
    exact s.ahush l i hi k x hx
  bg0 l := by rw [bg]; exact s.bg0 l
  sing0 l := by rw [Coil.sing, sing, ite_eq_right (by simp [Ne.symm hz]), add_zero]; exact s.sing0 l
  phase0 B := by rw [Coil.chi, chi]; exact s.phase0 B

theorem before (lo : SolvedBefore h z c) : SolvedBefore h z (amended h z c) := by
  intro i hi
  have e : Alike h .inner i.tick (amended h z c) c :=
    ⟨fun l => by rw [bg]; exact .refl,
     fun l j hj => by rw [early (lt_of_le_of_lt hj hi)]; exact fun _ _ => rfl⟩
  intro l x hx
  exact (e.read (.reinst l) i le_rfl hx).trans (lo i hi l x hx)

theorem sig_delta (hi : i.tick ≤ z) (l : IdS) :
    signal h (amended h z c) i l - signal h c i l =
      if i.tick = z ∧ i.k ≠ 0 then patch h c i l else 0 := by
  have g : gleam h (amended h z c) i = gleam h c i := by
    simp [gleam, base, Coil.offset, Coil.mix, Coil.chi, chi]
  rw [signal, signal, g, ← coef_sub, ← mul_sub, mul_comm, coef_mul_of_vanish]
  · simp [coef_gleam, Coil.amp, amp]
  intro j hj
  rw [coef_sub, Coil.amp, early (hj.trans_le hi)]
  exact sub_self _

theorem increase (s : Setup h z c) (t : Setup h z (amended h z c))
    (hi : i.tick ≤ z) (l : IdS) (hx : x ∈ h.cyl) :
    coef i ((amended h z c).physical h l) x - coef i (c.physical h l) x =
      if i.tick = z then helm4 i.k (fault h c i l) x else 0 := by
  by_cases hk : i.k = 0
  · rw [s.mean hi hk l hx, t.mean hi hk l hx]
    simp only [Coil.slow, Coil.bulk, bg, Coil.sing, coef_add, Pi.add_apply, sing,
      add_sub_add_left_eq_sub, add_sub_cancel_left]
    simp [hk, patch, lower]
    split <;> rfl
  have b : base h (amended h z c) = base h c := by
    simp [base, Coil.offset, Coil.mix, Coil.chi, chi]
  rw [s.fast hi hk l hx, t.fast hi hk l hx, b, ← Pi.sub_apply, ← mul_sub,
    ← mul_sub, sig_delta hi]
  by_cases e : i.tick = z
  · simp [e, hk, patch, lower]
    field_simp
    rw [mul_comm (ri x), R_ri, one_mul]
  · simp [e]

theorem solved (s : Setup h z c) (lo : SolvedBefore h z c)
    (t : Setup h z (amended h z c)) (hz : z ≠ 0) (hi : i.tick = z)
    (l : IdS) (hx : x ∈ h.cyl)
    (sol : hel4 i.k (helm4 i.k (fault h c i l)) x = fault h c i l x) :
    coef i ((amended h z c).read h .inner (.reinst l)) x = 0 := by
  have m l : Change h.cyl i (c.physical h l) ((amended h z c).physical h l)
      (h.innerMetric l) (helm4 i.k (fault h c i l)) := by
    refine ⟨fun j hj => s.smooth l j (hj.trans hi.le),
      fun j hj => t.smooth l j (hj.trans hi.le), ?_, t.constant l, ?_⟩
    · intro j lt x hx
      have ltz := lt.trans_le hi.le
      exact (sub_eq_zero.mp ((increase s t ltz.le l hx).trans (ite_eq_right ltz.ne))).symm
    · intro x hx
      exact (increase s t hi.le l hx).trans (ite_eq_left hi)
  apply (t.exact (before lo) hi.le l hx).mp
  have n : i ≠ 0 := by rintro rfl; exact hz hi.symm
  have gain : fault h c i l x - fault h (amended h z c) i l x =
      hel4 i.k (helm4 i.k (fault h c i l)) x := by
    rw [fault, fault, neg_sub_neg, ← sub_mul, Coil.physicalWave, Coil.physicalWave, port]
    exact field_diagonal s.good n m (s.ports hi.le) l hx
  exact sub_eq_self.mp (gain.trans sol)

end Amended

namespace Desk
variable {K : Scale} {d : ℋ Coil} (D : Desk h K z d)
include D

theorem time_zero (hi : i.tick = z) (l : IdS) {e : ℝ} (he : h.b < e) :
    Ev (Set.EqOn (patch h d i l) 0 (Idle h e)) := by
  evt [D.time_fault e he i hi l] with a
  intro x hx
  unfold patch lower
  split <;> simp [show helm4 i.k _ x = 0 from helm_idle a _ hx]

theorem tail (hi : i.tick = z) (l : IdS) :
    Terminal K.g h i.k (patch h d i l) :=
  let ⟨_, p⟩ := D.correction i hi l
  terminal D.good D.origin p

theorem cap (hi : i.tick = z) (l : IdS) {e : ℝ} (he : h.b < e) :
    Ev (∀ x ∈ h.unit, term h .inner 0 (patch h d i l) 0 x ≠ 0 → x ∈ h.cap e) := by
  by_cases hk : (i.k : ℝ) = 0
  · evt [(D.tail hi l).mean hk] with a
    intro x hx ne
    exact (ne (a x ⟨hx.1, by rw [hx.2]; norm_num⟩)).elim
  evt [(D.tail hi l).caps hk e he, (D.tail hi l).ph.full, D.time_zero hi l he] with c p t
  intro x hx ne
  have r : x ∈ h.cone := ⟨hx.1, by rw [hx.2]; norm_num⟩
  have a : h.aperture .outgoing x ≤ e := le_of_not_gt fun h => ne (c x r h 0)
  have b : edge .outgoing x = x := by
    simp [edge, Veil.Branch.sgn, dilate_one, hat_of_unit hx.2]
  rw [← b, Hub.cap_edge _ r]
  refine ⟨le_of_not_gt fun h => ne (p.ray_zero r ?_ 0), a⟩
  exact .of_forall fun _ => t ⟨Hub.dilate_cyl.mpr hx.1, by simpa [dilate_time]⟩

theorem work : After.Good h K z d (returnData h z d) where
  ph _ hi l := (D.tail hi l).ph
  time _ he _ hi l := D.time_zero hi l he
  dark e he i hi hk l := by
    evt [(D.tail hi l).caps (by exact_mod_cast hk) e he] with c
    intro x hx
    exact c x hx.1 (lt_of_not_ge fun a => hx.2 (Hub.angles_ap.mpr ⟨_, a⟩))
  trace i hi := by
    constructor
    · apply Regular.pi
      intro l; simp_rw [emission hi]; exact (D.tail hi l).reg
    · intro e he
      evt [Ev.forall_finite.mpr (fun l => D.cap hi l he)] with c
      intro x hx ne
      by_contra n
      refine ne (funext fun l => ?_)
      rw [emission hi]
      exact not_ne_iff.mp (fun o => n (c l x hx o))
  zero i hi hk := by
    evt [Ev.forall_finite.mpr fun l => (D.tail hi l).mean (by simp [hk])] with m
    intro x hx
    funext l
    rw [← hk, emission hi]
    exact m l x ⟨hx.1, by rw [hx.2]; norm_num⟩
  leading i hi l := by
    evt [(D.tail hi l).lead] with a
    intro x hx
    rw [emission hi, edge, Veil.Branch.sgn, dilate_one]
    exact a x hx
  solved i hi := by
    have ne : z ≠ 0 := by
      have p := D.positive
      rintro rfl; simp at p
    apply Ev.forall_finite.mpr
    intro l
    obtain ⟨_, p⟩ := D.correction i hi l
    evt [D.setup, D.lower, Ev.forall_finite.mpr (fun j : z.tones =>
      Ev.forall_finite.mpr fun l => (D.tail (Tick.mem_tones.mp j.2) l).ph.plain),
      p.solved] with s lo f e
    intro x hx
    exact Amended.solved s lo
      (Amended.set ne s fun j a => f ⟨j, Tick.mem_tones.mpr a⟩) ne hi l hx (e x hx)

end Desk
end Phys
end

-- end internal

/-! ## API -/

public section

open ER Veil Focus Focus.Rows

variable {h : Hub} {z : Tick}

/-- On an inactive time interval, if the deleted wave residual has zero
non-decaying terms then it is exactly zero. -/
theorem inactive (hh : h.Good) {c : Coil} {e : ℝ}
    (p : Sharp h .inner z c) (a : Active h e z c) (lo : SolvedBefore h z c)
    {i : Tone} (hi : i.tick = z)
    (early : ∀ l j, j ≤ i.n → term h .inner i.n (coef i (c.read h .inner (.wave l))) j = 0) :
    ∀ l, Vanishes (Idle h e) (c.read h .inner (.wave l)) i := /-impl-/
  fun l => Phys.Setup.inactive ⟨p, hh⟩ a lo hi.le l (early l)

def after (h : Hub) (z : Tick) (c : Coil) : After := /-impl-/
  Phys.returnData h z c

theorem after_good (hh : h.Good) {K : Scale} {c : ℋ Coil} (hz : 0 < z.n)
    (hc : Draft h K z c) : After.Good h K z c (after h z c) := /-impl-/
  Phys.Desk.work ⟨hc, hh, hz⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
