module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.Sale
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Climate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.PicardRelabeling


open OAI.Analysis.AsymptoticField AnalyticBall
open AnalyticDisc SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Motor

open Analysis.AsymptoticField StressInverse MovingDomain Set
open scoped FastCol FastMatrix Repinning.Fast StressInverse.Fast Matrix Matrix.Norms.Elementwise

/-- Slack for halving, via an exponential unit. -/
lemma le_half {a b : ℝ} (ha : 0 ≤ a) (h : a * Real.exp 1 ≤ b) : a ≤ b / 2 :=
  (le_div_iff₀ zero_lt_two).mpr <| by
    rw [← one_add_one_eq_two]
    exact (mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) ha).trans h

variable [Scale] [Params] {d : ProbeBudget}

/-! ## Receipt algebra -/

theorem read_eq (d : ProbeBudget) (f τ p) : d.read f τ p = d.raw f + (0, τ, p) := by
  rw [ProbeBudget.raw, ProbeBudget.read, ProbeBudget.read, Prod.mk_add_mk, add_zero,
    Prod.mk_add_mk, zero_add, zero_add]

theorem exchange (d : ProbeBudget) (f S T X p) :
    d.σ (f, S, T, X, p) =
      d.raw f + (0, X, p) + d.stress (S + X • d.circleS) + d.stress T := by
  rw [← read_eq]; rfl

variable [HarmonicTransfer.Return.Baseline] {r s : ℝ} {R Q : Receipt}

/-- Entry cost at one point. -/
def Covered (d : ProbeBudget) (R : Receipt) (r : ℝ) : Prop :=
  ∃ e, d.Cost e r ∧ R = d.σ e

namespace Covered

theorem mono (hd : d.Office) (hr : Covered d R r) (hrs : r ≤ s) : Covered d R s :=
  hr.elim fun e he => ⟨e, hd.defect.mono he.1 hrs, he.2⟩

theorem zero (hd : d.Office) (hr : 0 ≤ r) : Covered d 0 r :=
  ⟨0, hd.defect.toLaws.zero' hr, hd.σ_zero.symm⟩

theorem add (hd : d.Office) (hr : Covered d R r) (ht : Covered d Q r) :
    Covered d (R + Q) r := by
  obtain ⟨e, he, rfl⟩ := hr
  obtain ⟨f, hf, rfl⟩ := ht
  exact ⟨_, hd.defect.add he hf, (hd.σ_add (hd.spec he) (hd.spec hf)).symm⟩

end Covered

/-! ## Paying with individual currencies -/

theorem exchange_raw (o : d.Office) (f) : d.σ (f, 0) = d.raw f := by
  change d.raw f + d.stress (0 + (0 : 𝓡) • d.circleS) + d.stress 0 = _
  rw [zero_smul, add_zero, o.stress_zero, add_zero, add_zero]

theorem cost_raw (o : d.Office) {f r} (h : d.Raw f r) : d.Cost (f, 0) r :=
  { o.defect.toLaws.zero' h.loan.nonneg with raw := h }

theorem plot_raw (o : d.Office) {f} (h : Pulse d.D f) :
    d.DefectPlot (fun z => (f z, 0)) :=
  { o.defect.plot_const 0 with f := h }

theorem exchange_circle (hd : d.Office) (S X) :
    d.σ (0, S, 0, X, 0) = (0, X, 0) + d.stress (S + X • d.circleS) := by
  rw [exchange, hd.raw_zero, zero_add, hd.stress_zero, add_zero]

theorem cost_circle (hd : d.Office) {S X} (h : d.Rough S X r) : d.Cost (0, S, 0, X, 0) r :=
  { hd.defect.toLaws.zero' h.loan.nonneg with rough := h }

theorem exchange_bill (hd : d.Office) (p) : d.σ (0, 0, 0, 0, p) = (0, 0, p) := by
  rw [exchange, zero_smul, add_zero, hd.stress_zero, add_zero, add_zero, hd.raw_zero, zero_add]

namespace Covered

/-- Pay by raw force. -/
theorem raw (hd : d.Office) {f} (h : d.Raw f r) : Covered d (d.raw f) r :=
  ⟨_, cost_raw hd h, (exchange_raw hd _).symm⟩

/-- Pay by body stress. -/
theorem body (hd : d.Office) {T} (h : d.Body T r) : Covered d (d.stress T) r := by
  have h0 := hd.defect.toLaws.zero' h.loan.nonneg
  refine ⟨(0, 0, T, 0), { h0 with body := h }, ?_⟩
  change d.stress T = d.raw 0 + d.stress (0 + (0 : 𝓡) • d.circleS) + d.stress T
  rw [zero_smul, add_zero, hd.stress_zero, hd.raw_zero, add_zero, zero_add]

/-- Pay by rough stress and circle coefficient. -/
theorem circle (hd : d.Office) {S X} (h : d.Rough S X r) :
    Covered d ((0, X, 0) + d.stress (S + X • d.circleS)) r :=
  ⟨_, cost_circle hd h, (exchange_circle hd _ _).symm⟩

/-- Pay by rough stress alone. -/
theorem rough (hd : d.Office) {S} (h : d.Rough S 0 r) : Covered d (d.stress S) r := by
  simpa only [zero_smul, add_zero, show ((0, 0, 0) : Receipt) = 0 from rfl, zero_add]
    using circle hd h

/-- Pay a pin and bill. -/
theorem fee (hd : d.Office) {p} (hr : 0 ≤ r)
    (h : Repinning.Fee d.dial p (d.tier.repin * r) r r) :
    Covered d (0, 0, p) r := by
  have h0 := hd.defect.toLaws.zero' hr
  refine ⟨(0, 0, 0, 0, p), { h0 with fee := h }, ?_⟩
  exact (exchange_bill hd _).symm

theorem cash (hd : d.Office) {b} (hr : 0 ≤ r) (h : Repinning.Cash d.dial b r) :
    Covered d (0, 0, 0, b) r :=
  fee hd hr ⟨(hd.defect.toLaws.zero' hr).fee.r, h⟩

end Covered

/-! ## Paying with dials -/

section

/-- Command carried by a given stress. We may also supply a pose
(RQ's sliced commands); and are allowed a cheap refund. -/
def Carry (d : ProbeBudget) (R : Receipt) (T : Stress) : Prop :=
  RegularOn T d.D ∧
  ∃ y, d.Money y 1 ∧ Covered d (d.stress T - (R + d.ρ y)) (1 / 2)

variable {S T : Stress}

theorem Carry.covered (hd : d.Office)
    (hT : RegularOn T d.D)
    (h : Covered d (d.stress T - R) (1 / 2)) :
    Carry d R T :=
  ⟨hT, 0, hd.pose.toLaws.zero' zero_le_one, by rw [hd.ρ_zero, add_zero]; exact h⟩

theorem Carry.dev (hd : d.Office)
    (hT : RegularOn T d.D) (hS : RegularOn S d.D)
    (h : Covered d (d.stress (deviator ∘ (T - S))) (1 / 2)) :
    Carry d (d.stress S) T := by
  rw [hd.stress_dev (show RegularOn (T - S) _ from hT.sub hS), hd.stress_sub hT hS] at h
  exact Carry.covered hd hT h

theorem Carry.zero (hd : d.Office) : Carry d 0 0 := by
  refine Carry.covered hd (.const _) ?_
  rw [hd.stress_zero, sub_self]; exact .zero hd (by norm_num)

theorem Carry.add (hd : d.Office) (h : Carry d R S) (h' : Carry d Q T) :
    Carry d (R + Q) (S + T) := by
  obtain ⟨hr, x, hx, he⟩ := h
  obtain ⟨ht, y, hy, he'⟩ := h'
  refine ⟨hr.add ht, _, hd.pose.add hx hy, ?_⟩
  rw [hd.stress_add hr ht, hd.ρ_add hx.valid hy.valid, add_add_add_comm R, add_sub_add_comm]
  exact .add hd he he'

theorem Carry.trans (hd : d.Office) (h : Carry d R S) (h' : Carry d (d.stress S) T) :
    Carry d R T := by
  obtain ⟨_, x, hx, he⟩ := h
  obtain ⟨ht, y, hy, he'⟩ := h'
  refine ⟨ht, _, hd.pose.add hx hy, ?_⟩
  rw [hd.ρ_add hx.valid hy.valid]
  convert Covered.add hd he he' using 1
  abel

end

variable {A : Type} [AddCommGroup A] [Module 𝓡 A]

/-- A leading-stress transaction. `R` typically the
receipt of a commanded stress. Carried by `T`, the exact change
in the leader `L` obtained by turning the dial. More precisely,
this direction (`η`) works linearly throughout a ball of dials. -/
def Deal (d : ProbeBudget) (pu : AnalyticGauge A) (a₀ : A) (r : ℝ) (L : A → Stress)
    (R : Receipt) : Prop :=
  ∃ η T, pu.B η 1 ∧ Carry d R T ∧
    ∀ a, pu.B (a - a₀) r → ∀ s : 𝓡, ‖s‖ ≤ r →
      L (a + s • η) = L a + s • T

/-- Deals available for all commands with these masks. -/
def Broker (d : ProbeBudget) (M : Masks) (pu : AnalyticGauge A) (a₀ : A) (r : ℝ)
    (L : A → Stress) : Prop :=
  ∀ S w, d.Slow S → d.Fast w →
    Deal d pu a₀ r L (d.stress S + d.stress (broadcast M w))

/-- Combine a slow and a fast transaction. -/
theorem Deal.add {pu : AnalyticGauge A} {a₀ : A} {L : A → Stress}
    (hd : d.Office) (hp : pu.Good)
    (hR : Deal d pu a₀ r L R) (hT : Deal d pu a₀ r L Q) : Deal d pu a₀ r L (R + Q) := by
  obtain ⟨i, _, hi, hR, hi'⟩ := hR
  obtain ⟨j, _, hj, hT, hj'⟩ := hT
  refine ⟨_, _, hp.add hi hj, hR.add hd hT, ?_⟩
  intro a ha s hs
  have ha' : pu.B (a + s • i - a₀) r := by
    rw [add_sub_right_comm]
    exact hp.add ha (hp.mono (hp.smul hi s) ((mul_one _).trans_le hs))
  rw [smul_add, ← add_assoc, hj' _ ha' s hs, hi' _ ha s hs, smul_add, ← add_assoc]

/-! ## The trading ball -/

/-- Velocity etc. (a pose), plus launch-design variables (dials). -/
abbrev Candidate (A : Type) := Pose × A

/-- One trading ball. -/
structure Account (d : ProbeBudget) (A : Type) where
  dial : AnalyticGauge A
  center : Candidate A
  radius : ℝ

namespace Account

variable (c : Account d A)

/-- Budget for candidate increments. -/
def budget : AnalyticGauge (Candidate A) := d.pose.prod c.dial

/-- Around the center. -/
def Here (x : Candidate A) : Prop := c.budget.B (x - c.center) c.radius

/-- A candidate family varying well throughout the unit disc. -/
structure Plot (X : 𝓡 → Candidate A) : Prop where
  plot : c.budget.Plot X
  here : ∀ z, ‖z‖ < 1 → c.Here (X z)

/-- Viability: the desk conditions, purse laws, and a valid center. -/
structure OK : Prop where
  radius : 0 < c.radius
  dial : c.dial.Good
  center : d.Valid c.center.1
  climate : d.Climate
  office : d.Office

/-- Lipschitz bound with factor 1/2. -/
def Gains (e : Candidate A → Defect) : Prop :=
  ∀ ⦃x y r⦄, c.Here x → c.Here y → 0 ≤ r → c.budget.B (x - y) r →
    d.Cost (e x - e y) (r / 2)

/-- Lipschitz pricing: a defect accounts for differences of a field of
receipts. For analytic solves the coupon should respect plots too. -/
def Coupon (analytic : Prop) (F : Candidate A → Receipt) : Prop :=
  ∃ e : Candidate A → Defect, c.Gains e ∧
    (∀ ⦃x y⦄, c.Here x → c.Here y → F x - F y = d.σ (e x - e y)) ∧
    (analytic → ∀ X, c.Plot X → d.DefectPlot (e ∘ X))

/-- External analytic disturbance of receipts (zero at parameter 0).
May depend also on candidate; differences must be cheap. -/
def Disturbance (D : 𝓡 → Candidate A → Receipt) : Prop :=
  ∃ e : 𝓡 → Candidate A → Defect,
    (∀ z, ‖z‖ < 1 → c.Gains (e z)) ∧
    (∀ z, ‖z‖ < 1 → ∀ x, c.Here x → D z x = d.σ (e z x) ∧ d.Cost (e z x) c.radius) ∧
    (∀ X, c.Plot X → d.DefectPlot (fun z => e z (X z))) ∧
    (∀ x, c.Here x → e 0 x = 0)

/-- A bounded pulse-preserving stress field. -/
structure Listed (L : Candidate A → Stress) : Prop where
  bound : ∃ C, ∀ x, c.Here x → MovingDomain.LineExtensionBound d.L (L x) C
  pulse : ∀ X, c.Plot X → Pulse d.D (L ∘ X)

/-- The sale, covering all the commands from RI, and regularity of the leader. -/
structure Market (L : A → Stress) : Prop extends c.OK where
  sales : d.Sale
  broker : ∃ M, d.Masked M ∧ Broker d M c.dial c.center.2 c.radius L
  listed : c.Listed (fun x => L x.2)

/-- All standing hypotheses for clearing. -/
structure Ready (analytic : Prop) (L : A → Stress) (F : Candidate A → Receipt) :
    Prop extends c.Market L where
  price : c.Coupon analytic (fun x => F x - d.stress (L x.2))

/-! ## Pricing toolkit -/

variable {c} {x y : Candidate A} {X : 𝓡 → Candidate A}

section

omit [Module 𝓡 A]

theorem Here.money (hx : c.Here x) : d.Money (x.1 - c.center.1) c.radius := hx.1

theorem Here.dial (hx : c.Here x) : c.dial.B (x.2 - c.center.2) c.radius := hx.2

theorem Plot.pose (h : c.Plot X) : d.PosePlot (fun z => (X z).1) := h.plot.1

theorem Plot.dial (h : c.Plot X) : c.dial.Plot (fun z => (X z).2) := h.plot.2

end

theorem OK.budget (hc : c.OK) : c.budget.Good := hc.office.pose.prod hc.dial

theorem OK.here (hc : c.OK) : c.Here c.center := hc.budget.toLaws.refl hc.radius.le

theorem Here.valid (hc : c.OK) (hx : c.Here x) : d.Valid x.1 := by
  simpa only [sub_add_cancel] using hc.office.add hx.money.valid hc.center

theorem Here.sub (hc : c.OK) (hx : c.Here x) (hy : c.Here y) :
    c.budget.B (x - y) c.radius :=
  hc.budget.toLaws.trans hx (hc.budget.toLaws.symm hy)

variable {e e' : Candidate A → Defect} {F G : Candidate A → Receipt} {analytic : Prop}

theorem Gains.cost (hc : c.OK) (he : c.Gains e) (hx : c.Here x) (hy : c.Here y) :
    d.Cost (e x - e y) (c.radius / 2) :=
  he hx hy hc.radius.le (hx.sub hc hy)

theorem Gains.add (hc : c.OK) (he : c.Gains e) (he' : c.Gains e') :
    c.Gains (fun x => e x + e' x) := by
  intro x y t hx hy ht h
  rw [add_sub_add_comm]
  exact hc.office.defect.add (he hx hy ht h) (he' hx hy ht h)

theorem Gains.const (hc : c.OK) (i : Defect) : c.Gains (fun _ => i) :=
  fun _ _ _ _ _ ht _ => hc.office.defect.toLaws.refl (by positivity)

/-- Lipschitz pricing by an absolute small error. -/
theorem Gains.of_small (hc : c.OK)
    (he : ∀ X, c.Plot X → d.DefectPlot (e ∘ X))
    (hb : ∀ x, c.Here x → d.Cost (e x) (c.radius / 2)) :
    c.Gains e := by
  intro x y t hx hy ht h
  rw [div_eq_inv_mul]
  exact AnalyticGauge.plot_lip hc.budget hc.office.defect hc.radius (by positivity)
    (fun _ h h' => he _ ⟨h, h'⟩) (by rw [← div_eq_inv_mul]; exact hb) hx hy ht h

theorem Coupon.add (hc : c.OK) (hf : c.Coupon analytic F) (hg : c.Coupon analytic G) :
    c.Coupon analytic (fun x => F x + G x) := by
  obtain ⟨e, he, hf, p⟩ := hf
  obtain ⟨e', he', hg, p'⟩ := hg
  refine ⟨_, he.add hc he', ?_, fun ha X hX => hc.office.defect.plot_add (p ha X hX) (p' ha X hX)⟩
  intro x y hx hy
  rw [add_sub_add_comm, add_sub_add_comm (e x), hf hx hy, hg hx hy, hc.office.σ_add
    (hc.office.spec (he.cost hc hx hy)) (hc.office.spec (he'.cost hc hx hy))]

section

omit [Module 𝓡 A]

theorem Coupon.replace (hf : c.Coupon analytic F)
    (h : ∀ ⦃x y⦄, c.Here x → c.Here y → G x - G y = F x - F y) :
    c.Coupon analytic G :=
  let ⟨e, b, s, p⟩ := hf
  ⟨e, b, fun _ _ hx hy => (h hx hy).trans (s hx hy), p⟩

theorem Coupon.congr (hf : c.Coupon analytic F)
    (h : ∀ x, c.Here x → F x = G x) : c.Coupon analytic G :=
  hf.replace fun _ _ hx hy => by rw [h _ hx, h _ hy]

theorem Coupon.forget (hf : c.Coupon True F) : c.Coupon analytic F :=
  let ⟨e, b, s, p⟩ := hf
  ⟨e, b, s, fun _ => p trivial⟩

end

theorem Coupon.of_small (hc : c.OK)
    (he : ∀ X, c.Plot X → d.DefectPlot (e ∘ X))
    (hb : ∀ x, c.Here x → d.Cost (e x) (c.radius / 2))
    (hs : ∀ x, c.Here x → F x = d.σ (e x)) :
    c.Coupon analytic F := by
  refine ⟨e, .of_small hc he hb, ?_, fun _ => he⟩
  intro x y hx hy
  rw [hs _ hx, hs _ hy, hc.office.σ_sub (hc.office.spec (hb _ hx)) (hc.office.spec (hb _ hy))]

/-- Cash coupon. -/
theorem Coupon.cash (hc : c.OK) {b : Candidate A → Repinning.Bill}
    (hb : ∀ x, c.Here x → Repinning.Cash d.dial (b x) (c.radius / 2))
    (hp : ∀ X, c.Plot X → Repinning.Bill.Plot (b ∘ X)) :
    c.Coupon analytic (fun x => (0, 0, 0, b x)) := by
  refine .of_small (e := fun x => (0, 0, 0, 0, 0, b x)) hc ?_ ?_
    (fun _ _ => (exchange_bill hc.office _).symm)
  · intro X hx
    have h0 : d.DefectPlot (fun _ => 0) := hc.office.defect.plot_const _
    exact {h0 with b := ⟨h0.b.r, hp X hx⟩}
  · intro x hx
    have h0 := hc.office.defect.toLaws.zero' (half_pos hc.radius).le
    exact {h0 with fee := ⟨h0.fee.r, hb x hx⟩}

theorem Coupon.const (hc : c.OK) (R : Receipt) : c.Coupon analytic (fun _ => R) := by
  refine ⟨_, Gains.const hc 0, ?_, fun _ _ _ => hc.office.defect.plot_const _⟩
  intro x y _ _
  rw [sub_self, sub_self, hc.office.σ_zero]

theorem Ready.add_const {L F} (h : c.Ready analytic L F) (R : Receipt) :
    c.Ready analytic L (fun x => F x + R) := by
  refine ⟨h.toMarket, h.price.replace ?_⟩
  intro x y _ _
  rw [add_sub_right_comm, add_sub_right_comm (F y), add_sub_add_right_eq_sub]

variable {D E : 𝓡 → Candidate A → Receipt}

theorem Disturbance.of_small (hc : c.OK) {e : 𝓡 → Candidate A → Defect}
    (cost : ∀ z, ‖z‖ < 1 → ∀ x, c.Here x → d.Cost (e z x) (c.radius / 2))
    (eq : ∀ z x, d.σ (e z x) = D z x)
    (h : ∀ Z, Disc Z → (∀ z, ‖z‖ < 1 → ‖Z z‖ < 1) → ∀ P, c.Plot P →
      d.DefectPlot (fun z => e (Z z) (P z)))
    (zero : ∀ x, c.Here x → e 0 x = 0) :
    c.Disturbance D :=
  ⟨e, fun z hz => .of_small hc (h _ (.const z) (fun _ _ => hz)) (cost z hz),
    fun z hz x hx => ⟨(eq z x).symm,
      hc.office.defect.mono (cost z hz x hx) (half_le_self hc.radius.le)⟩,
    h _ Disc.id (fun _ hz => hz), zero⟩

theorem Disturbance.add (hc : c.OK) (h : c.Disturbance D) (h' : c.Disturbance E) :
    c.Disturbance (fun z x => D z x + E z x) := by
  obtain ⟨e, b, s, p, q⟩ := h
  obtain ⟨e', b', s', p', q'⟩ := h'
  refine ⟨fun z x => e z x + e' z x, fun z hz => (b _ hz).add hc (b' _ hz), ?_,
    fun X hX => hc.office.defect.plot_add (p X hX) (p' X hX),
    fun x hx => by dsimp only; rw [q x hx, q' x hx, add_zero]⟩
  intro z hz x hx
  obtain ⟨hd, hb⟩ := s z hz x hx
  obtain ⟨hd', hb'⟩ := s' z hz x hx
  dsimp only
  rw [hd, hd', hc.office.σ_add (hc.office.spec hb) (hc.office.spec hb')]
  exact ⟨rfl, hc.office.defect.add hb hb'⟩

/-- A linear appeal, independent of candidate. -/
theorem Disturbance.signal (hc : c.OK) (h : Covered d R c.radius) :
    c.Disturbance (fun z _ => z • R) := by
  obtain ⟨e, b, rfl⟩ := h
  refine ⟨fun z _ => z • e, fun _ _ => .const hc _,
    fun z hz _ _ => ⟨(hc.office.σ_smul z (hc.office.spec b)).symm,
      hc.office.defect.mono (hc.office.defect.smul b z)
        (mul_le_of_le_one_left hc.radius.le hz.le)⟩,
    fun _ _ => hc.office.defect.plot_smul .id (hc.office.defect.plot_const _),
    fun _ _ => zero_smul ..⟩

/-! ## Changing radii and centers -/

variable {g : Account d A}

/-- Account inclusion. Same budget, potentially narrower or recentered. -/
structure Within (c g : Account d A) : Prop where
  radius : c.radius ≤ g.radius
  center : g.Here c.center
  dial : c.dial = g.dial

def resize (c : Account d A) (r : ℝ) : Account d A := {c with radius := r}

theorem OK.resize (hc : c.OK) (hr : 0 < r) : (c.resize r).OK :=
  ⟨hr, hc.dial, hc.center, hc.climate, hc.office⟩

theorem OK.within_resize (hc : c.OK) (hr : c.radius ≤ r) : c.Within (c.resize r) :=
  ⟨hr, (hc.resize (hc.radius.trans_le hr)).here, rfl⟩

omit [Module 𝓡 A] in
theorem Within.budget (h : c.Within g) : c.budget = g.budget :=
  congrArg (AnalyticGauge.prod d.pose) h.dial

theorem Within.here (h : c.Within g) (hc : c.OK) (hx : c.Here x) : g.Here x := by
  have h' := h.center
  unfold Here at h' ⊢
  rw [← h.budget] at h' ⊢
  exact hc.budget.toLaws.trans (hc.budget.mono hx h.radius) h'

theorem Within.plot (h : c.Within g) (hc : c.OK) (hX : c.Plot X) : g.Plot X :=
  ⟨h.budget ▸ hX.plot, fun z hz => h.here hc (hX.here z hz)⟩

theorem Coupon.within (hf : g.Coupon analytic F) (hc : c.OK) (h : c.Within g) :
    c.Coupon analytic F :=
  let ⟨e, b, s, p⟩ := hf
  ⟨e, fun _ _ _ hx hy ht h' => b (h.here hc hx) (h.here hc hy) ht (h.budget ▸ h'),
    fun _ _ hx hy => s (h.here hc hx) (h.here hc hy),
    fun ha X hX => p ha X (h.plot hc hX)⟩

theorem Listed.within {L} (hl : g.Listed L) (hc : c.OK) (h : c.Within g) : c.Listed L :=
  let ⟨C, b⟩ := hl.bound
  ⟨⟨C, fun x hx => b x (h.here hc hx)⟩, fun X hX => hl.pulse X (h.plot hc hX)⟩

end Account

end PressureFeedback.Motor

end

end OAI.MathematicalPhysics.NavierStokes
