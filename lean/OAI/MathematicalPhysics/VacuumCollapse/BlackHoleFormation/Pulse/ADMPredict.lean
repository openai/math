module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.RestSky
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADMCharge
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADMOffset
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Strength
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Tank

/-!
# Predicting spatial charges from observations

`Bridge.predict` computes the final charge (AP shear and Weyl₂) from
integrated news and angular energy. On the Schwarzschild line this
relationship goes both ways; we express comparisons along this line
using the positive smooth coefficient `price` in the news frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open AP AP.Scri Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise ComplexConjugate
sb_fix_matrix

namespace AP.Scri.Bridge
open ADM

variable (B : Bridge)

def finish (f : News) (q : Q) : ℂ :=
  let N := n q
  B.baseShear q +
    pack q ((B.jac N)ᵀ * f.memory (B.turn N) * B.jac N) / (2 * B.R * B.ratio N : ℝ)

def balance (f : News) (q : Q) : ℝ :=
  B.baseMass q + B.ratio (n q)^3 / B.R * f.energy (B.turn (n q))

def predict (f : News) : Charge :=
  fun q => (B.finish f q, conj (eth (eth (B.finish f)) q) + B.balance f q)

def restSky : RestSky :=
  ⟨B.turn, B.ratio, fun N => B.R * B.decode 0 N⟩

def price (N : V 3) : ℝ :=
  B.R / B.ratio (B.ray (tx 0 N)) ^ 3

lemma predict_congr {f g : News} (hm : f.memory = g.memory) (he : f.energy = g.energy) :
    B.predict f = B.predict g := by
  unfold predict finish balance
  rw [hm, he]

/-- Predicted ADM four-vector in physical units (frame at spatial infinity
related to AP-inertial coordinates, not boosted to the early marking). -/
def four (w : Voltmeter) (f : News) : V 4 :=
  B.R • w.read (B.predict f)

lemma four_sch {f : News} {m : ℝ} (h : (B.predict f).Sch m) (w : Voltmeter) :
    B.four w f = tx (B.R * m) 0 := by
  rw [four, w.sch h, ← tx_smul]
  simp

end AP.Scri.Bridge

namespace ADM

/-- Total news whose AP signal from the cut onward is known. The early
part `x` obeys the balance law up to the cut; `y` adds only later news. -/
structure Reading (B : Bridge) (T L : Tilt) (a : ℝ) (bill : Q → Bill)
    (x y : Notice) (f : News) (S : Beam) : Prop where
  bridge : B.Good
  inertial : B.Inertial
  sweep : Sweep T L
  start : T a = straight a
  early : x.Good
  ancient : B.Ancient x a bill
  late : y.Late B a
  good : y.Good
  news : Notice.f (x + y) = f
  schwartz : f.Schwartz
  aim (p : Sky) : a ≤ p.1 → p.2 ≠ 0 →
    S p = B.aimed (Notice.σ (x + y)) T p

structure Prediction (B : Bridge) : Prop where
  price_pos (N) : N ∈ News.sky → 0 < B.price N
  price_cd (N) : N ∈ News.sky → ContDiffAt ℝ ∞ B.price N

  memory {f g : News} {m r : ℝ} (hf : f.Schwartz) (hg : g.Schwartz)
    (h : (B.predict f).Sch m) (k : (B.predict g).Sch r) :
    f.memory = g.memory

  energy {f g : News} {m : ℝ} (hf : f.Schwartz) (hg : g.Schwartz)
    (h : (B.predict f).Sch m) (k : (B.predict g).Sch m) :
    f.energy = g.energy

  shift {f g : News} {m r : ℝ} (h : (B.predict f).Sch m)
    (hm : g.memory = f.memory)
    (he : ∀ N ∈ News.sky, g.energy N = f.energy N + B.price N * r) :
    (B.predict g).Sch (m + r)

class PredictionAPI : Prop where
  rest {B : Bridge} : B.Good →
    ∀ {f : News} {m : ℝ}, f.Smooth → (B.predict f).Sch m → B.restSky.Matches f (B.R * m)

  facts {B : Bridge} : B.Good → Prediction B

  of_flux {B : Bridge} {T L : Tilt} {a b : ℝ} {bill : Q → Bill} {x y : Notice}
    {f : News} {S : Beam} (h : Reading B T L a bill x y f S)
    (hlive : Live L S (Ici a))
    (hab : a ≤ b) (hend : ∀ v ≥ b, ∀ q : Q, q ≠ 0 → S (v,q) = 0)
    (m : ℝ)
    (hm : ∀ q : Q, q ≠ 0 → (bill q).mass + (∫ v in a..b, flux L S (v,q)) = m) :
    (B.predict f).Sch m

  matches_tank {B : Bridge} {T : Tilt} {k : ℕ} {i : Inlet}
    {t : Tank} {c : Param → Chest} {A : ℝ}
    (hA : 1 ≤ A) (hr : t.Runs k (7*A) i c)
    {z : Param} (hz : z ∈ params) {x y : Notice} {f : News}
    (h : Reading B T t.L t.a i.bill x y f (c z).S) :
    ∀ q : Q, q ≠ 0 → (c z).finalCharge A q = B.predict f q

  strength {B : Bridge} (hB : B.Good)
    {f : Param → News} (hf : PulseFamily univ f)
    {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m)
    (pos : ∀ b ∈ Icc (-2) 2, 0 < m b) (inc : ∀ b ∈ Icc (-2) 2, 0 < deriv m b)
    (sch : ∀ z ∈ params, (B.predict (f z)).Sch (m z.1))
    (w : Voltmeter) :
    ∀ᶠ s in newsSmall, ∀ z ∈ params,
      StrengthAt (fun t => f (t,z.2) + s) (fun t => B.four w (f (t,z.2) + s)) z.1

end ADM

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
