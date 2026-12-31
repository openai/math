module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthResetImprint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import Mathlib.MeasureTheory.Group.Integral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack

/-!
# Triple contour collapse and scalar oscillatory cancellation

Three unchirped transfers on pinned data. We evaluate one needle at
a time, following a contour with given final label. Each transfer needs
only a pointwise integral law through the claimed accuracy.

Everything here is pure scalar kinematics. `Wisp` tracks tiny line
shifts for testing against a needle; `Drizzle` asks for Plot response
to such shifts. `Promise` is an integral approximation; `Sweep` the
one-step transfer hypothesis. The triple lemma is `Contour.collapse`.

Also: a half-period averaging argument to eliminate an oscillatory
term under an integral, `Promise.cancel`; used to prepare inputs for
the triple lemma in the detector calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Accelerate FastAdditive

section
namespace Scale

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {K : Scale}
  {a b : ℝ} {x x' y y' z : ℋ E}

/-- Agreement to an upper exponent. -/
def Fx (K : Scale) (b : ℝ) (x y : ℋ E) : Prop := K.Bd b (x - y)

namespace Fx

theorem bd (h : K.Fx b x y) : K.Bd b (x - y) := h

theorem mono (h : K.Fx a x y) (hab : a ≤ b) : K.Fx b x y :=
  h.bd.mono hab

theorem eq (h : Ev (x = y)) : K.Fx b x y :=
  (Bd.zero (b := b)).congr (by evt [h]; rw [h, sub_self])

theorem symm (h : K.Fx b x y) : K.Fx b y x :=
  h.bd.neg.congr (by evt []; rw [neg_sub])

theorem trans (h : K.Fx b x y) (h' : K.Fx b y z) : K.Fx b x z :=
  (h.bd.add h'.bd).congr (by evt []; rw [sub_add_sub_cancel])

theorem rew (h : K.Fx b x y) (e : Ev (y = z)) : K.Fx b x z :=
  h.trans (.eq e)

theorem rew_left (h : K.Fx b x y) (e : Ev (x = z)) : K.Fx b z y :=
  (h.symm.rew e).symm

theorem bound (h : K.Fx b x y) (hy : K.Bd b y) : K.Bd b x :=
  (h.bd.add hy).congr (by evt []; rw [sub_add_cancel])

theorem add (h : K.Fx b x y) (h' : K.Fx b x' y') :
    K.Fx b (x+x') (y+y') :=
  (h.bd.add h'.bd).congr (by evt []; abel)

theorem smul [NormedSpace ℝ E] (h : K.Fx b x y)
    {c : ℋ ℝ} (hc : K.Bd a c) :
    K.Fx (a+b) (c • x) (c • y) :=
  (hc.smul h.bd).congr (by evt []; rw [smul_sub])

variable {x y z : ℋ ℂ}

theorem star (h : K.Fx b x y) : K.Fx b (star x) (star y) :=
  h.bd.mono_left (by evt []; rw [← star_sub, norm_star])

theorem mul_left (h : K.Fx b x y) (hz : K.Bd a z) :
    K.Fx (a+b) (z*x) (z*y) :=
  (hz.mul h.bd).congr (by evt []; rw [mul_sub])

theorem mul₀ (h : K.Fx b x y) (hz : K.Bd 0 z) :
    K.Fx b (z*x) (z*y) :=
  (h.mul_left hz).mono (zero_add b).le

end Fx

open MeasureTheory

variable {r : ℝ}

/-- An honest integral representative with negligible tails.
Ask also for small translates so we can recenter. -/
def Feathery (K : Scale) (g : ℋ (ℝ → ℂ)) : Prop :=
  Ev (Integrable g) ∧
    ∀ t s : ℋ ℝ, ¬ K.Bd 0 t → K.Bd 0 s → K.Negl ((1+|t|)^2 • g (s+t))

/-- “x is the integral of f”, with error exponent b, in powers.
  Defined via an honest representative so f itself need be understood
  only at subpower points, through the same accuracy, and need not even
  be measurable. -/
def Promise (K : Scale) (b : ℝ) (x : ℋ ℂ) (f : ℋ (ℝ → ℂ)) : Prop :=
  ∃ g : ℋ (ℝ → ℂ), K.Feathery g ∧ K.Fx b x (∫ t, g t) ∧
    ∀ t : ℋ ℝ, K.Bd 0 t → K.Fx b (g t) (f t)

namespace Feathery

variable {g : ℋ (ℝ → ℂ)}

theorem shift (h : K.Feathery g) {s : ℋ ℝ} (hs : K.Bd 0 s) :
    K.Feathery (fun t => g (s+t)) := by
  refine ⟨?_, fun t u ht hu => (h.2 t _ ht (hs.add hu)).congr (by evt []; rw [add_assoc])⟩
  evt [h.1] with hi
  exact hi.comp_add_left s

end Feathery

namespace Promise

variable {f : ℋ (ℝ → ℂ)} {z : ℋ ℂ}

theorem shift (h : K.Promise b z f) {s : ℋ ℝ} (hs : K.Bd 0 s) :
    K.Promise b z (fun t => f (s+t)) := by
  obtain ⟨g, hg, hz, hf⟩ := h
  exact ⟨_, hg.shift hs, hz.rew (by evt []; rw [integral_add_left_eq_self]),
    fun _ ht => hf _ (hs.add ht)⟩

theorem collapse (h : K.Promise b z f)
    (hr : 0 ≤ r) (a : ℋ (ℝ → ℂ))
    (ha : K.Plot .arc (fun t => a (K.val ^ (-r) * t)))
    (he : ∀ t : ℋ ℝ, K.Bd 0 t → K.Fx b (f t) (K.needle r t • a t)) :
    K.Fx b z (a 0) := by
  obtain ⟨g, hg, hz, hf⟩ := h
  apply hz.trans
  apply (K.needle_isNeedle hr).test hg.1 _ a ha (fun t ht => (hf t ht).trans (he t ht))
  intro t ht
  simpa only [zero_add] using (hg.2 t 0 ht .zero) b

end Promise

/-! ## Wisp paths -/

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

def Wisp (K : Scale) (r : ℝ) (p : ℋ (ℝ → E)) : Prop :=
  ∃ x v : ℋ E, K.Bd 0 x ∧ K.Bd (-r) v ∧ Ev (p = fun t => x + t • v)

namespace Wisp

theorem const (hx : K.Bd 0 x) : K.Wisp r (fun _ => x) :=
  ⟨_, _, hx, .zero, by evt []; simp⟩

theorem ray {s : ℋ ℝ} (hs : K.Bd 0 s) :
    K.Wisp r (fun t => s + K.val ^ (-r) * t) :=
  ⟨_, _, hs, (K.pow_mag _).bd, by evt []; simp [mul_comm]⟩

theorem mv {m n : ℕ} {A : ℋ (Mat m n)} {p : ℋ (ℝ → X n)}
    (hp : K.Wisp r p) (hA : K.Bd 0 A) :
    K.Wisp r (fun t => A.mv (p t)) := by
  obtain ⟨x, v, hx, hv, e⟩ := hp
  refine ⟨_, _, hA.mv₀ hx, hA.mv₀ hv, ?_⟩
  evt [e]
  funext t
  rw [e, Mat.mv_add, Mat.mv_smul]

variable {p : ℋ (ℝ → X 3)}

theorem back {m : ℋ Tx} (hp : K.Wisp r p) (hm : Tx.Reg K m) :
    K.Wisp r (fun t => m.back (p t)) := by
  obtain ⟨x, v, hx, hv, e⟩ := hp
  refine ⟨_, _, hm.back hx, hm.inverse.mv₀ hv, ?_⟩
  evt [e]
  funext t
  rw [e, Tx.back_add, Mat.mv_smul]

theorem rayAt {q : ℋ (ℝ → ℝ)} {l : ℋ Label}
    (hp : K.Wisp r p) (hq : K.Wisp r q) (hl : Label.Reg K l) :
    K.Wisp r (fun t => l.rayAt (p t) (q t)) := by
  obtain ⟨x, v, hx, hv, e⟩ := hp
  obtain ⟨s, u, hs, hu, e'⟩ := hq
  refine ⟨_, _, hl.rayAt hx hs, hl.rayAt hv hu, ?_⟩
  evt [e, e']
  funext t
  rw [e, e', Label.rayAt_add]
  simp only [Label.rayAt, Mat.mv_smul, smul_add, smul_assoc]

end Wisp

/-- Smooth test on all tiny lines in the subpower region. -/
def Drizzle (K : Scale) (r : ℝ) (f : ℋ (E → F)) : Prop :=
  ∀ ⦃p : ℋ (ℝ → E)⦄, K.Wisp r p → K.Plot .arc (fun t => f (p t))

theorem Drizzle.of_sym {ι : Type} [Axes E ι] [Finite ι] {d : ℝ} {f : ℋ (E → F)}
    (h : ∀ x : ℋ E, K.Bd 0 x → K.Sym d b f x)
    (hd : 0 ≤ d) (hr : d < r) :
    K.Drizzle r f := by
  rintro p ⟨x, v, hx, hv, e⟩
  have hloc (y : ℋ E) (hy : K.Fine d (y-x)) : K.Sym d b f y :=
    h y (((hy.bd.mono (neg_nonpos.mpr hd)).add hx).congr (by evt []; rw [sub_add_cancel]))
  exact (plot_shift hloc (hv.fine (neg_lt_neg hr))).congr (by intro _ _; evt [e]; rw [e])

end Scale
end

namespace Fifth.Bus.Contour

open Ep (K)
open Far

abbrev Scalar := X 3 → ℂ
abbrev Weight := X 4 → ℂ

def hit (s : Step) (m : Tx) (y : X 3) (t : ℝ) : X 4 :=
  s.plus.rayAt (m.back y) t

def back (s : Step) (m : Tx) (y : X 3) (t : ℝ) : X 3 :=
  s.minus.proj.mv (hit s m y t)

def tip (s : Step) (m : Tx) (w : Weight) (u : Scalar) (y : X 3) (t : ℝ) : ℂ :=
  w (hit s m y t) * star (u (back s m y t))

def advance (s : Step) (m : Tx) (w : Weight) (u : Scalar) (c : ℝ) : Scalar :=
  fun y => tip s m w u y c

/-- One step through receipt. `w` includes the two token factors. -/
structure Sweep (b r : ℝ) (s : ℋ Step) (m : ℋ Tx) (w : ℋ Weight)
    (u v : ℋ Scalar) : Prop where
  step : Step.Reg K s
  tx : Tx.Reg K m
  tx_zero : Ev (m.back 0 = 0)
  smooth : K.Drizzle r w
  bd (z : ℋ (X 4)) : K.Bd 0 z → K.Bd 0 (w z)
  promise (y : ℋ (X 3)) : K.Bd 0 y → K.Promise b (v y) (tip s m w u y)

variable {b r : ℝ} {s : ℋ Step} {m : ℋ Tx} {w : ℋ Weight} {u v A : ℋ Scalar}
  {y : ℋ (X 3)} {c : ℋ ℝ}

namespace Sweep

variable (h : Sweep b r s m w u v)
include h

theorem hit_bd (hy : K.Bd 0 y) (hc : K.Bd 0 c) : K.Bd 0 (hit s m y c) :=
  h.step.plus.rayAt (h.tx.back hy) hc

theorem back_bd (hy : K.Bd 0 y) (hc : K.Bd 0 c) : K.Bd 0 (back s m y c) :=
  h.step.minus.proj.mv₀ (h.hit_bd hy hc)

theorem w_bd (hy : K.Bd 0 y) (hc : K.Bd 0 c) : K.Bd 0 (w (hit s m y c)) :=
  h.bd _ (h.hit_bd hy hc)

theorem tip_drizzle (ha : K.Drizzle r A)
    {p : ℋ (ℝ → X 3)} {q : ℋ (ℝ → ℝ)} (hp : K.Wisp r p) (hq : K.Wisp r q) :
    K.Plot .arc (fun t => tip s m w A (p t) (q t)) := by
  have hx : K.Wisp r (fun t => hit s m (p t) (q t)) :=
    (hp.back h.tx).rayAt hq h.step.plus
  exact (h.smooth hx).mul (ha (hx.mv h.step.minus.proj)).star

theorem drizzle (ha : K.Drizzle r A) (hc : K.Bd 0 c) :
    K.Drizzle r (advance s m w A c) :=
  fun _ hp => h.tip_drizzle ha hp (.const hc)

theorem peel (hr : 0 ≤ r) (ha : K.Drizzle r A) (hy : K.Bd 0 y) (hc : K.Bd 0 c)
    {z : ℋ ℝ} (hz : K.Modt z)
    (hpin : ∀ t : ℋ ℝ, K.Bd 0 t →
      K.Fx b (u (back s m y (c+t))) (K.needle r t • z • A (back s m y (c+t)))) :
    K.Fx b (v y) (z • advance s m w A c y) := by
  have hp := (h.promise y hy).shift hc
  refine (hp.collapse hr (fun t => z • tip s m w A y (c+t)) ?_ ?_).rew
    (by evt []; rw [add_zero]; rfl)
  · exact (Scale.Plot.const hz).smul (h.tip_drizzle ha (.const hy) (.ray hc))
  · intro t ht
    refine ((hpin t ht).star.mul₀ (h.w_bd hy (hc.add ht))).rew ?_
    evt []
    simp only [Complex.real_smul, star_mul', RCLike.star_def, Complex.conj_ofReal, tip]
    ac_rfl

theorem advance_bd {d : ℝ} (hy : K.Bd 0 y) (hc : K.Bd 0 c)
    (ha : K.Bd d (A (back s m y c))) :
    K.Bd d (advance s m w A c y) := by
  have hstar : K.Bd d (star (A (back s m y c))) :=
    ha.mono_left (by evt []; rw [norm_star])
  exact ((h.w_bd hy hc).mul hstar).mono (zero_add _).le

end Sweep

/-- Product in backwards order including conjugation. -/
def chain (p q r : ℂ) : ℂ := r * star q * p

/-- A pinned input through subpower labels, where the rest of the amplitude
is tested only on needle lines. -/
structure Pinned (b r : ℝ) (T : ℋ Triple) (u A : ℋ Scalar) : Prop where
  drizzle : K.Drizzle r A
  fx (y : ℋ (X 3)) : K.Bd 0 y → K.Fx b (u y) (Imprint.pin r T y • A y)

/-- Arrival law, based only on the initial amplitude at 0. -/
structure Arrival (b : ℝ) (u : ℋ Scalar) (ratio center : ℋ ℂ) : Prop where
  bd {d : ℝ} (h : b ≤ d) (hc : K.Bd d center)
    (y : ℋ (X 3)) (hy : K.Bd 0 y) : K.Bd d (u y)
  at_zero : K.Fx b (u 0) (ratio * star center)

variable {T : ℋ Triple} {wp wq wr : ℋ Weight} {u₀ u₁ u₂ u₃ : ℋ Scalar}

variable (hp : Sweep b r T.p T.pq wp u₀ u₁)
  (hq : Sweep b r T.q T.qr wq u₁ u₂)
  (hr : Sweep b r T.r m wr u₂ u₃)
  (h0 : 0 ≤ r) (hT : Triple.Reg K T) (ha : Pinned b r T u₀ A)

include hp hq hr h0 hT ha

-- Along the contour: with final y fixed, the three integration times yielding
-- initial label zero are c. Offsets in those times give exactly the triple's
-- B-inverse coordinates of the initial label.

private theorem contour_fx (hy : K.Bd 0 y) {c : ℋ (X 3)} (hc : K.Bd 0 c)
    (hcenter : Ev (T.back (m.back y) c = 0)) :
    K.Fx b (u₃ y)
      (advance T.r m wr
        (advance T.q T.qr wq
          (advance T.p T.pq wp A (c 0))
          (c 1)) (c 2) y) := by
  have hpD := hp.drizzle ha.drizzle (hc.coord 0)
  have hqD := hq.drizzle hpD (hc.coord 1)
  refine (hr.peel h0 hqD hy (hc.coord 2) (K.const_bd (1 : ℝ)).modt ?_).rew
    (by evt []; rw [one_smul])
  intro t ht
  have hn := K.needle_isNeedle h0
  have hyr := hr.back_bd hy ((hc.coord 2).add ht)
  refine (hq.peel h0 hpD hyr (hc.coord 1) (hn.size t).modt ?_).rew (by evt []; rw [one_smul])
  intro s hs
  have hyq := hq.back_bd hyr ((hc.coord 1).add hs)
  refine (hp.peel h0 ha.drizzle hyq (hc.coord 0) ((hn.size s).mul (hn.size t)).modt ?_).rew
    (by evt []; rw [mul_smul])
  intro a hb
  refine (ha.fx _ (hp.back_bd hyq ((hc.coord 0).add hb))).rew ?_
  evt [hT.ok, hcenter] with hT0 hc0
  have hk := T.back_add (m.back y) 0 c ![a, s, t]
  rw [add_zero, Mat.mv_zero, zero_add, hc0, zero_add] at hk
  have he : Imprint.pin r T (T.back (m.back y) (c + ![a, s, t])) =
      K.needle r a * (K.needle r s * K.needle r t) := by
    rw [hk, Imprint.pin, Mat.inv_mv_mv hT0.det_ne, ← mul_assoc]
    rfl
  rw [← mul_smul]
  exact congrArg (· • _) he

/-- Triple contour collapse of pinned input (Bus.4–6). -/
theorem collapse :
    Arrival b u₃ (chain (wp 0) (wq 0) (wr 0)) (A 0) := by
  have hz : Ev (T.back 0 0 = 0) := by
    evt [hp.tx_zero, hq.tx_zero] with p q
    simp [Triple.back, Step.back, Label.rayAt, p, q]
  constructor
  · intro d hd hA y hy
    let c : ℋ (X 3) := T.adjust (m.back y)
    have hc : K.Bd 0 c := hT.adjust (hr.tx.back hy)
    have he : Ev (T.back (m.back y) c = 0) := by
      evt [hT.ok, hz] with hT hz
      simpa only [zero_add, hz] using hT.back_adjust 0 (m.back y) 0
    apply ((contour_fx hp hq hr h0 hT ha hy hc he).mono hd).bound
    have hyr := hr.back_bd hy (hc.coord 2)
    apply hr.advance_bd hy (hc.coord 2)
    apply hq.advance_bd hyr (hc.coord 1)
    apply hp.advance_bd (hq.back_bd hyr (hc.coord 1)) (hc.coord 0)
    exact hA.congr (by evt [he]; exact congrArg A he.symm)
  · refine (contour_fx hp hq hr h0 hT ha .zero .zero ?_).rew ?_
    · evt [hr.tx_zero, hz] with he hz
      rw [he, hz]
    evt [hp.tx_zero, hq.tx_zero, hr.tx_zero] with p q r
    simp [advance, tip, back, hit, Label.rayAt, p, q, r, chain, mul_assoc]

end Fifth.Bus.Contour

end
end

noncomputable section
open scoped Accelerate FastAdditive
namespace Scale.Promise
open scoped Price Sat.Tactic

/-! ## Oscillatory cancellation in presence of a resonant term

A promised integral splits pointwise as a resonant integrand plus an
oscillating term. We can drop the latter when the amplitudes are slower
than the inverse oscillation period. Uses translation, not differentiation.
Half-period averaging reduces the oscillating term to its slow difference;
on the slow unmodulated term this averaging can be inverted by finite
series.

Used for the doubled phase in detector insertion.
-/

/-- Scalar with a core bound and plottable on small arcs. -/
structure Ripple (K : Scale) (r c : ℝ) (u : ℋ (ℝ → ℂ)) : Prop where
  drizzle : K.Drizzle r u
  bd {x : ℋ ℝ} : K.Bd 0 x → K.Bd c (u x)

variable {K : Scale} {r a b c : ℝ}
variable {u v : ℋ (ℝ → ℂ)} {x y : ℋ ℂ}

lemma ripple (h : K.Drizzle r u) : ∃ c, Ripple K r c u := by
  have hm (x : ℋ ℝ) (hx : K.Bd 0 x) : K.Modt (u x) :=
    (h (.const hx)).modt (show K.Bd 0 (0 : ℋ ℝ) from .zero)
  obtain ⟨c, hc⟩ := Modt.uniform (by sati) hm
  exact ⟨c, h, fun hx => Bd.of_le (hc _ hx)⟩

lemma Ripple.shift (h : Ripple K r c u) {s : ℋ ℝ} (hs : K.Bd 0 s) :
    Ripple K r c (fun x => u (s+x)) := by
  refine ⟨?_, fun hx => h.bd (hs.add hx)⟩
  rintro p hp
  apply h.drizzle (p := fun t => s + p t)
  obtain ⟨x, v, hx, hv, e⟩ := hp
  refine ⟨_, _, hs.add hx, hv, ?_⟩
  evt [e]; simp [e, add_assoc]

open MeasureTheory

lemma replace (h : K.Promise b x u)
    (he : ∀ t : ℋ ℝ, K.Bd 0 t → K.Fx b (u t) (v t)) :
    K.Promise b x v :=
  let ⟨_, a, c, d⟩ := h
  ⟨_, a, c, fun t ht => (d t ht).trans (he t ht)⟩

lemma add (h : K.Promise b x u) (k : K.Promise b y v) :
    K.Promise b (x+y) (fun t => u t + v t) := by
  obtain ⟨f, hf, a, c⟩ := h
  obtain ⟨g, hg, d, e⟩ := k
  refine ⟨fun t => f t + g t, ⟨?_, ?_⟩, (a.add d).rew ?_,
    fun t ht => (c t ht).add (e t ht)⟩
  · evt [hf.1, hg.1] with p q
    exact p.add q
  · intro t s ht hs
    simp_rw [smul_add]
    exact (hf.2 t s ht hs).add (hg.2 t s ht hs)
  · evt [hf.1, hg.1] with p q
    exact (integral_add p q).symm

lemma mul (h : K.Promise b x u) (z : ℂ) :
    K.Promise b (z*x) (fun t => z * u t) := by
  obtain ⟨f, hf, a, c⟩ := h
  refine ⟨fun t => z * f t, ⟨?_, ?_⟩, (a.mul₀ (K.const_bd z)).rew ?_,
    fun t ht => (c t ht).mul₀ (K.const_bd z)⟩
  · evt [hf.1] with p
    exact p.const_mul _
  · intro t s ht hs
    apply ((hf.2 t s ht hs).mul_modt (K.const_bd z).modt).congr
    evt []; simp only [Complex.real_smul]; ring
  · evt []; exact (integral_const_mul _ _).symm

def even (s : ℝ) (u : ℝ → ℂ) (t : ℝ) := 2⁻¹ * (u t + u (s+t))
def odd (s : ℝ) (u : ℝ → ℂ) (t : ℝ) := 2⁻¹ * (u t - u (s+t))

variable {s : ℋ ℝ}

lemma even_rep (h : K.Promise b x u) (hs : K.Bd 0 s) : K.Promise b x (even s u) := by
  have k := mul (add h (h.shift hs)) 2⁻¹
  simp only [← two_mul, inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)] at k
  exact k

lemma odd_rep (h : K.Promise b x u) (hs : K.Bd 0 s) : K.Promise b 0 (odd s u) := by
  have k := mul (add h (mul (h.shift hs) (-1))) 2⁻¹
  simp only [neg_one_mul, add_neg_cancel, mul_zero, ← sub_eq_add_neg] at k
  exact k

lemma even_slow (hs : K.Bd 0 s) (h : Ripple K r c u) : Ripple K r c (even s u) := by
  have k := h.shift hs
  have hz := K.const_bd (2⁻¹ : ℂ)
  exact ⟨fun _ hp => (.const hz.modt : K.Plot _ _).mul ((h.drizzle hp).add (k.drizzle hp)),
    fun hx => (hz.mul ((h.bd hx).add (k.bd hx))).mono (by price)⟩

lemma odd_gain (hr : 0 ≤ r) (ha : r < a) (hs : K.Bd (-a) s) (h : Ripple K r c u) :
    Ripple K r (c-(a-r)) (odd s u) := by
  have k := h.shift (hs.mono (by price))
  have hz := K.const_bd (2⁻¹ : ℂ)
  refine ⟨fun _ hp => (.const hz.modt : K.Plot _ _).mul ((h.drizzle hp).sub (k.drizzle hp)), ?_⟩
  intro t ht
  let z : ℋ ℝ := s / (K.val ^ (-r))
  have b : K.Bd (-(a-r)) z := (hs.div (K.pow_mag _).lo).mono (by price)
  have p := h.drizzle (.ray ht)
  have v := p.lip (fun t' ht' => h.bd (ht.add (((K.pow_mag _).bd.mul ht').mono (by price))))
    Bd.zero (b.mono (by price)) (Bd.zero.sub b)
  have m : K.Bd (c+ -(a-r)) (u t - u (s+t)) := by
    apply v.congr
    evt []
    rw [mul_zero, add_zero, mul_div_cancel₀ _ (Real.rpow_pos_of_pos K.pos _).ne', add_comm t s]
  exact (hz.mul m).mono (by price)

/-- Invert half-step averaging on slow functions. -/
lemma invert (hr : 0 ≤ r) (ha : r < a) (hs : K.Bd (-a) s)
    (hu : Ripple K r c u) (h : K.Promise b x (even s u)) :
    K.Promise b x u := by
  have hs0 := hs.mono (by price : -a ≤ 0)
  induction c using arch_ind (sub_pos.mpr ha) b generalizing u x with
  | base c hc =>
    refine replace h fun t ht => ?_
    exact (((even_slow hs0 hu).bd ht).sub (hu.bd ht)).mono hc
  | step c ih =>
    have k : K.Promise b 0 (even s (odd s u)) := by
      -- Commute the odd operator through even.
      refine replace (odd_rep h hs0) fun _ _ => Scale.Fx.eq ?_
      evt []; simp only [even, odd]; ring
    have w := add h (ih (odd_gain hr ha hs hu) k)
    simp only [add_zero] at w
    refine replace w fun _ _ => Scale.Fx.eq ?_
    evt []; simp only [even, odd]; ring

/-- Remove a fast counterterm by half-period averaging. If u and v are slow,
w oscillatory, and x is the integral (in powers, through b) of u + w⋅v,
then x is the integral of u through b. -/
public lemma cancel (hr : 0 ≤ r) (ha : r < a) (hs : K.Bd (-a) s)
    (hu : K.Drizzle r u) (hv : K.Drizzle r v)
    {w : ℋ (ℝ → ℂ)} (hw : ∀ t : ℋ ℝ, K.Bd 0 (w t)) (flip : Ev (∀ t, w (s+t) = -w t))
    (h : K.Promise b x (fun t => u t + w t * v t)) :
    K.Promise b x u := by
  obtain ⟨_, U⟩ := ripple hu
  obtain ⟨c, V⟩ := ripple hv
  clear hu hv
  have hs0 := hs.mono (by price : -a ≤ 0)
  induction c using arch_ind (sub_pos.mpr ha) b generalizing v u with
  | base c hc =>
    refine replace h fun t ht => ?_
    simp only [Scale.Fx, add_sub_cancel_left]
    exact ((hw t).mul (V.bd ht)).mono (by simpa)
  | step c ih =>
    -- Average over a half-shift. On the v term this acts by odd,
    -- so by the IH we may discard that term entirely, obtaining the
    -- even average of u; allowed because we can invert that averaging.
    refine invert hr ha hs U (ih ?_ (even_slow hs0 U) (odd_gain hr ha hs V))
    refine replace (even_rep h hs0) fun _ _ => Scale.Fx.eq ?_
    evt [flip]; simp only [even, odd, flip]; ring

end Scale.Promise

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
