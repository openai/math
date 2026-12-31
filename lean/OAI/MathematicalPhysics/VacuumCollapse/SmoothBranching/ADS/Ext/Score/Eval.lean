module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Price

/-!
# From the formal solver to actual estimates

Evaluate a score by summing through some total degree. We can read it
directly against bills; see `Audit`. The trick is that elimination rules
only require approximate solutions: through the high expense set by
the certificate. Formal closure, prices and width estimates ensure
the truncation errors are high-priced enough at a large enough degree.
We can then reuse bills regardless of the formal series that realized
a particular solution.

We allow a variation in which there is *no* single choice of tariff that
both works well against the price of all the bed terms and covers the
costs at all steps. (E.g., we may be changing beds in an inner region
with very cheap terms, while taking advantage of a good width there.)
Then we can do a width audit in pieces; here we consume the estimate on
the waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set ZoomCalc Raw

variable [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ]

/-! ## Notations for evaluated quantities -/

section
variable (s : Score t) (k : Ink t σ) (m : ℕ)

def Ink.base : MF :=
  k.bed.eval m

def Ink.offer (a : t.Note) (θ : Clocks t.key) : MP (t.key a) :=
  Clocks.focus a ((k.seed a).eval m) θ

def metric (u : Set t.Note) (θ : Clocks t.key) : MF :=
  freeze ((s.h k u).eval m) θ

def eff (u : Set t.Note) (θ : Clocks t.key) : MF :=
  freeze ((s.e k u).eval m) θ

def action (u : Set t.Note) (θ : Clocks t.key) : OH :=
  freeze ((s.ham k u).eval m) θ

def response (a : t.Note) (θ : Clocks t.key) : MP (t.key a) :=
  Clocks.focus a ((s.wave k a).eval m) θ

def focusedEff (a : t.Note) (θ : Clocks t.key) : MP (t.key a) :=
  Clocks.focus a ((s.e k (Iio a)).eval m) θ

def focusedAction (a : t.Note) (θ : Clocks t.key) : OP (t.key a) :=
  Clocks.focus a ((s.ham k (Iio a)).eval m) θ

def passage (a : t.Note) (θ : Clocks t.key) : Avg.Passage (t.key a) :=
  s.rig.passage m (principal (s.fabric k)) a θ

theorem freeze_focusedEff (a θ z) :
    freeze (s.focusedEff k m a θ) z = s.eff k m (Iio a) (Function.update θ a z) :=
  rfl

theorem freeze_focusedAction (a θ z) :
    freeze (s.focusedAction k m a θ) z = s.action k m (Iio a) (Function.update θ a z) :=
  rfl

@[simp] theorem passage_cap (a θ) :
    (s.passage k m a θ).cap = m :=
  rfl

theorem Stable.passage_G {s : Score t} (hs : s.Stable) (a θ ℓ) :
    (s.passage k m a θ).G ℓ =
      if ℓ < m then Clocks.focus a ((s.generator k a ℓ).eval m) θ else 0 := by
  change (if ℓ < m then (s.focusedGen k a θ ℓ).eval m else 0) = _
  split
  · funext ⟨z,x⟩
    simp only [Series.eval, Clocks.focus, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact congrFun (hs.focus_generator k a ℓ n θ).symm (z,x)
  · rfl

theorem passage_V (a θ ℓ) :
    (s.passage k m a θ).V ℓ =
      if ℓ < m then freeze ((s.flux k a ℓ).eval m) θ else 0 := by
  change (if ℓ < m then (Avg.flux (s.focusedHam k a θ) (s.focusedGen k a θ) ℓ).eval m
    else 0) = _
  split
  · funext x
    simp only [Series.eval, freeze, Finset.sum_apply]
    rfl
  · rfl

end

/-! ## Elementary properties -/

section
variable (s : Score t) (k : Ink t σ) (m : ℕ)

theorem eval_h (u) :
    (s.h k u).eval m = Clocks.before u ((s.fabric k).eval m) := by
  simp only [Series.eval, Clocks.before_sum]
  rfl

theorem eval_e (u) :
    (s.e k u).eval m = Clocks.before u ((s.dens k).eval m) := by
  simp only [Series.eval, Clocks.before_sum]
  rfl

theorem mean_focusedEff (a θ) :
    Clock.mean (s.focusedEff k m a θ) = s.eff k m (Iic a) θ := by
  rw [focusedEff, eval_e, eff, eval_e, Clocks.before_Iic]
  rfl

theorem metric_eq {u} {θ θ' : Clocks t.key} (he : ∀ a ∉ u, θ a = θ' a) :
    s.metric k m u θ = s.metric k m u θ' := by
  rw [metric, metric, eval_h]
  exact (Clocks.free_before _ _).eq he

theorem eff_eq {u} {θ θ' : Clocks t.key} (he : ∀ a ∉ u, θ a = θ' a) :
    s.eff k m u θ = s.eff k m u θ' := by
  rw [eff, eff, eval_e]
  exact (Clocks.free_before _ _).eq he

theorem Stable.action_eq {s : Score t} (hs : s.Stable)
    {u} (hu : IsLowerSet u) {θ θ' : Clocks t.key} (he : ∀ a ∉ u, θ a = θ' a) :
    s.action k m u θ = s.action k m u θ' :=
  (Clocks.Free.sum (t := MI.cap _) fun n _ => hs.ham_free k hu n).eq he

end

/-! ## Audits -/

/-- A reading of an evaluation through the costs set by a world, with
witnesses literally given by the evaluation algorithm. -/
structure Audit (s : Score t) (k : Ink t σ) (m : ℕ) (r : Receipts t) (W : World) : Prop where
  ok : W.OK
  lambda : W.Λ = s.Λ
  stable : s.Stable
  pipe (a θ) : (r a θ).pilot.toPipe = s.pipe a θ
  accepts (a θ) : (r a θ).Accepts W (k.offer m a θ)

  bare (θ) : bare W.Λ univ W.Ω Q W.e (s.metric k m ∅ θ) (s.eff k m ∅ θ) (s.action k m ∅ θ)
  terminal (θ) : s.metric k m univ θ = k.base m
  patch {u} : IsLowerSet u → ∀ θ x, Patch W.w (s.metric k m u θ) x
  uniform_h {u} : IsLowerSet u → UniformZ W.w ((s.h k u).eval m)
  uniform_e {u} : IsLowerSet u → UniformZ W.w ((s.e k u).eval m)
  symm {u} : IsLowerSet u → ∀ θ x, (s.eff k m u θ x).IsSymm
  well {u} : IsLowerSet u → Avg.Well W.w (Avg.over W.Ω) ((s.ham k u).eval m)
  price {u} : IsLowerSet u → ∀ θ, PriceOn W.Ω W.r (s.action k m u θ - Q (s.metric k m u θ))

  metric_step (a θ z) : s.metric k m (Iio a) (Function.update θ a z) =
    s.metric k m (Iic a) θ + freeze (s.response k m a θ) z
  vac (a θ) : (r a θ).Vac W (s.metric k m (Iic a) θ) (s.response k m a θ)
    (Clock.osc (s.focusedEff k m a θ))
  opt (a θ) : (r a θ).Opt W (s.metric k m (Iic a) θ) (s.focusedAction k m a θ) (s.action k m (Iic a) θ)
  fp (a θ) :
    s.response k m a θ = k.offer m a θ + (s.pipe a θ).ops.C (s.response k m a θ)
      - (s.pipe a θ).ops.T (Clock.osc (s.focusedEff k m a θ))
  claim (a θ) : (r a θ).Claim W (s.passage k m a θ)
    (s.focusedAction k m a θ) (s.action k m (Iic a) θ)

namespace Audit

variable {s : Score t} {k : Ink t σ} {m : ℕ} {r : Receipts t} {W V : World}
variable (h : s.Audit k m r W)
include h

variable [RawTheory]

theorem weaken (hv : V.OK) (l : W.Refines V) : s.Audit k m r V where
  ok := hv
  lambda := l.lambda.symm.trans h.lambda
  stable := h.stable
  pipe := h.pipe
  accepts a θ := (h.accepts a θ).weaken l
  bare θ := by
    rw [← l.lambda]
    exact bare_le Subset.rfl l.sub l.e _ _ _ (h.bare θ)
  terminal := h.terminal
  patch hu θ x := (h.patch hu θ x).mono l.w
  uniform_h hu := (h.uniform_h hu).mono l.w
  uniform_e hu := (h.uniform_e hu).mono l.w
  symm := h.symm
  well hu := (h.well hu).restrict (fun _ hz => l.sub hz) l.w
  price hu θ := ((h.price hu θ).subset l.sub).mono l.r
  metric_step := h.metric_step
  vac a θ := (h.vac a θ).weaken l
  opt a θ := (h.opt a θ).weaken l
  fp := h.fp
  claim a θ := (h.claim a θ).weaken (h.opt a θ).shrinks l

private theorem passAux (a θ)
    (ih : ∀ θ, (r.bill (Iio a) θ).layer W
      (s.metric k m (Iio a) θ) (s.eff k m (Iio a) θ) (s.action k m (Iio a) θ)) :
    Bill.Pass (r a θ) (fun z => r.bill (Iio a) (Function.update θ a z)) W
      (s.metric k m (Iic a) θ) (s.eff k m (Iic a) θ) (s.action k m (Iic a) θ)
      (s.response k m a θ) (s.focusedEff k m a θ) (s.focusedAction k m a θ) where
  regularY := ⟨_, (h.vac a θ).uniform_Y⟩
  regularA := ⟨_, (h.uniform_e (isLowerSet_Iio a)).focus a θ⟩
  mean_zero := (h.vac a θ).mean_Y
  mean := mean_focusedEff ..
  vac := h.vac a θ
  opt := h.opt a θ
  peel z := by
    rw [← h.metric_step]
    exact ih _

theorem layer {u} (hu : IsLowerSet u) (θ) :
    (r.bill u θ).layer W (s.metric k m u θ) (s.eff k m u θ) (s.action k m u θ) := by
  induction u, hu using Clocks.cutInduction generalizing θ with
  | empty =>
    rw [Receipts.bill_empty, Bill.layer_base]
    exact h.bare θ
  | step a ih =>
    rw [Receipts.bill_Iic]
    exact (h.passAux a θ ih).layer

theorem pass (a θ) :
    Bill.Pass (r a θ) (fun z => r.bill (Iio a) (Function.update θ a z)) W
      (s.metric k m (Iic a) θ) (s.eff k m (Iic a) θ) (s.action k m (Iic a) θ)
      (s.response k m a θ) (s.focusedEff k m a θ) (s.focusedAction k m a θ) :=
  h.passAux a θ (h.layer (isLowerSet_Iio _))

theorem layer_terminal (θ) :
    (r.bill univ θ).layer W (k.base m) (s.eff k m univ θ) (s.action k m univ θ) := by
  rw [← h.terminal θ]
  exact h.layer isLowerSet_univ θ

/-! ### Recovery -/

variable {U : Set K4} {p : ℝ} {θ : Clocks t.key}

theorem recover_step {a} (c : (r.bill (Iic a) θ).Clean W U)
    (hp : p ≤ W.e - W.w)
    (f : PriceOn U p (s.eff k m (Iic a) θ)) :
    Above U p (s.focusedEff k m a θ) := by
  rw [Receipts.bill_Iic] at c
  obtain ⟨hr, hb⟩ := Bill.all_push.mp c
  rw [← min_eq_left hp]
  exact (h.pass a θ).price_A (Receipt.Clean.recovers hr h.ok)
    (fun z => Bill.Clean.recovers (hb z) h.ok) f

/-- Recover the equation after peeling oscillations back in. -/
theorem recover {u v} (hu : IsLowerSet u) (hv : IsLowerSet v) (sub : v ⊆ u)
    (c : (r.bill u θ).Clean W U) (hp : p ≤ W.e - W.w)
    (f : PriceOn U p (s.eff k m u θ))
    {θ' : Clocks t.key} (he : ∀ a ∉ u, θ' a = θ a) :
    PriceOn U p (s.eff k m v θ') := by
  induction u, hu using Clocks.cutInduction generalizing θ with
  | empty =>
    rw [sub.antisymm (empty_subset _), s.eff_eq _ _ he]
    exact f
  | step a ih =>
    by_cases ha : a ∈ v
    · rw [sub.antisymm (fun _ hb => hv hb ha), s.eff_eq _ _ he]
      exact f
    have hA := h.recover_step c hp f
    rw [Receipts.bill_Iic] at c
    apply ih _ ((Bill.all_push.mp c).2 (θ' a)) (fun x hx => hA (θ' a, x) hx)
    · intro b hb
      rcases eq_or_ne b a with rfl | hne
      · rw [Function.update_self]
      rw [Function.update_of_ne hne]
      exact he b (fun hl => hb (lt_of_le_of_ne hl hne))
    · exact fun b hb => lt_of_le_of_ne (sub hb) (fun e : b = a => ha (e ▸ hb))

end Audit

/-! ## Conditions for auditing -/

/-- Set the aperture and cover the costs of the hall. -/
structure World.Represents (W : World) (H : Hall σ β ρ) (b : Cases β ρ) : Prop where
  ok : W.OK
  lambda : W.Λ = H.Λ b
  aperture : W.Ω = H.Ω b
  vac : H.w ≤ W.w
  opt : H.ow ≤ W.w

/-- Truncate far enough to beat the world expense with slope `c`. -/
structure World.Far (W : World) (m : ℕ) (c : ℝ) : Prop where
  slope : 0 ≤ c
  bound : 100 * (max W.r W.e + 10^12 * W.w) ≤ c * ((m : ℝ) + 1)

structure Receipts.Fit (r : Receipts t) (L : Lines t σ β ρ) (b : Cases β ρ) (k : Ink t σ)
    (m : ℕ) (W : World) : Prop where
  pilot (a θ) : (r a θ).pilot = (L a).pilot b θ
  accepts (a θ) : (r a θ).Accepts W (k.offer m a θ)

/-- Ordinary price conditions. -/
structure Ink.Ordinary (k : Ink t σ) (W : World) (m : ℕ) (c : ℝ) : Prop where
  bed {n : MI σ} : n.size ≤ m → n ≠ 0 → Price (c*n.size + W.r + 10^13*W.w) (k.bed n)
  seed {n : MI σ} : n.size ≤ m → n ≠ 0 → ∀ a, Price (c*n.size + W.r + 10^13*W.w) (k.seed a n)

/-- Mixed-width variation. Each spacetime point can have its own width,
and we take a wave estimate as a separate hypothesis. We still use single
prices for optics; the aperture can be localized in spacetime. -/
structure Hall.Mixed (H : Hall σ β ρ) (L : Lines t σ β ρ) (b : Cases β ρ)
    (k : Ink t σ) (W : World) (m : ℕ) (c : ℝ) : Prop where
  wave {n : MI σ} : n.size ≤ m → n ≠ 0 → ∀ a,
    Price (c*n.size + W.r + 10^12*W.w) ((H.score L b).wave k a n)
  disc (x : K4) : ∃ v, 0 < v ∧ v ≤ H.w ∧ Price (-v) W.Λ ∧
    (∀ y ∈ disc v x, Logic.Background v (k.lead y)) ∧
    (∀ n : MI σ, n.size ≤ m → n ≠ 0 → PriceOn (disc v x) (c*n.size + 10^9*v) (k.bed n)) ∧
    (∀ n : MI σ, n.size ≤ m → ∀ θ, Hol (freeze ((H.score L b).fabric k n) θ) (disc v x))
  refresh (a θ) : ((L a).pilot b θ).Safe H.w (k.base m)
  view {n : MI σ} : n.size ≤ m → n ≠ 0 →
    PriceOn (H.view b) (c*n.size + W.r + 10^12*W.w) (k.bed n)

/-- Two-width pricing hypothesis with per-tag weights.
Useful for analyzing effects in particular degrees. -/
structure Hall.Weights (H : Hall σ β ρ) (L : Lines t σ β ρ) (b : Cases β ρ)
    (k : Ink t σ) (D : Set (MI σ)) (f : σ → ℝ) (w : ℝ) : Prop where
  vac : H.w ≤ w
  opt : H.ow ≤ w
  down : MI.Down D
  through : D ⊆ H.D
  wave {n} : n ∈ D → n ≠ 0 → ∀ a,
    Price (MI.weight f n + 10^9*w) ((H.score L b).wave k a n)
  disc (x : K4) : ∃ v, 0 < v ∧ v ≤ H.w ∧ Price (-v) (H.Λ b) ∧
    (∀ y ∈ disc v x, Logic.Background v (k.lead y)) ∧
    (∀ n ∈ D, n ≠ 0 → PriceOn (disc v x) (MI.weight f n + 10^9*v) (k.bed n)) ∧
    (∀ n ∈ D, ∀ θ, Hol (freeze ((H.score L b).fabric k n) θ) (disc v x))
  view {n} : n ∈ D → n ≠ 0 →
    PriceOn (H.view b) (MI.weight f n + 10^9*w) (k.bed n)

class EvalTheory : Prop where
  weights [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
    {k : Inputs t σ β ρ} {b : Cases β ρ} {D f w}
    (h : H.Played L G k) (p : H.Weights L b (k b) D f w)
    {n u} (hn : n ∈ D) (hn0 : n ≠ 0) (hu : IsLowerSet u) :
    Price (MI.weight f n) ((H.score L b).h (k b) u n) ∧
    Price (MI.weight f n) ((H.score L b).e (k b) u n) ∧
    Above (H.Ω b) (MI.weight f n) ((H.score L b).ham (k b) u n)
  mixed [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
    {k : Inputs t σ β ρ} {b : Cases β ρ} {m} {W : World} {c : ℝ}
    (h : H.Played L G k) (cap : ∀ n : MI σ, n.size ≤ m → n ∈ H.D)
    (sym : (k b).Symmetric H.D)
    (rep : W.Represents H b) (far : W.Far m c)
    (ord : (k b).Ordinary W m c) :
    H.Mixed L b (k b) W m c
  audit_mixed [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
    {k : Inputs t σ β ρ} {b : Cases β ρ} {m} {W : World} {c : ℝ}
    (h : H.Played L G k) (cap : ∀ n : MI σ, n.size ≤ m → n ∈ H.D)
    (sym : (k b).Symmetric H.D)
    (rep : W.Represents H b) (far : W.Far m c)
    (mx : H.Mixed L b (k b) W m c)
    {r : Receipts t} (hr : r.Fit L b (k b) m W) :
    (H.score L b).Audit (k b) m r W

namespace Hall.Played
export EvalTheory (weights mixed audit_mixed)

theorem audit [EvalTheory] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
    {k : Inputs t σ β ρ} {b : Cases β ρ} {m} {W : World} {c : ℝ}
    (h : H.Played L G k) (cap : ∀ n : MI σ, n.size ≤ m → n ∈ H.D)
    (sym : (k b).Symmetric H.D)
    (rep : W.Represents H b) (far : W.Far m c)
    (ord : (k b).Ordinary W m c)
    {r : Receipts t} (hr : r.Fit L b (k b) m W) :
    (H.score L b).Audit (k b) m r W :=
  h.audit_mixed cap sym rep far (h.mixed cap sym rep far ord) hr

end Hall.Played

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score
