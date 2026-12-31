module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.PacketAlgebra
import OAI.Analysis.NormEstimates.Triangle
import OAI.Algebra.BigOperators.SumPair
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Soft ball

Elementary operations. This ball is a finite-sum predicate, indexed
by an order `k` and a loss slot `s`. In particular there are no
closedness claims; rough (exponentially small) errors directly enter.
The basic projections are `Ball.good`, `Ball.nonneg`, `Ball.strong`.
Assumptions may include
`hc : c.Ok`, `hs : s.Ok`, `hk : k ≤ 400`.

Also the price calculations for changing slots and degrees,
and the corresponding elementary operations on `PlusBall`.
Next, see Algebra (products and derivatives) and Soften
(interpolation and parameter integrals).
-/

open OAI.Algebra.BigOperators OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PressureFeedback.ChamberPackets
open scoped FastNormed FastVector FastPacket

variable {p : CostBounds} {c : Camera p} {s s' : Slot}

/-! ## Prices -/

namespace Slot

@[simp] theorem loss_zero : (0 : Slot).loss = 0 := rfl
@[simp] theorem tier_zero : (0 : Slot).tier = 0 := rfl
@[simp] theorem ok_zero : (0 : Slot).Ok := ⟨le_rfl, zero_le_one⟩

theorem Ok.zero_le (hs : s.Ok) : 0 ≤ s := ⟨Fin.zero_le _, hs.1⟩

theorem wide_mono (hc : c.FlatOk) (h : s ≤ s') : s.wide c ⊆ s'.wide c :=
  hc.W.mono (add_le_add (le_refl 100) h.2)

theorem core_anti (hc : c.FlatOk) (h : s ≤ s') : s'.core c ⊆ s.core c :=
  hc.C.mono (sub_le_sub (le_refl 100) h.2)

theorem Ok.core_level (hs : s.Ok) : 100 - s.loss ∈ levels :=
  ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem Ok.wide_level (hs : s.Ok) : 100 + s.loss ∈ levels :=
  ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem Ok.subset_core (hs : s.Ok) (hc : c.FlatOk) : c.C 0 ⊆ s.core c :=
  hc.C.mono hs.core_level.1

theorem Ok.past (hs : s.Ok) (p : CostBounds) [p.Ready] :
    100 - s.loss + p.tick ≤ 200 :=
  p.tick_room (by linarith [hs.1])

theorem Ok.buffer [p.Ready] (hs : s.Ok) (hc : c.FlatOk) {x} (hx : x ∈ s.core c) :
    c.C 200 ∈ 𝓝 x :=
  mem_of_superset (hc.C.margin_mem hs.core_level hx) (hc.C.mono (hs.past p))

variable {a b : ℝ}

open Trop

theorem eps_pos (s : Slot) (p : CostBounds) : 0 < s.eps p := Real.exp_pos _

theorem discount_pos (s : Slot) (a) : 0 < s.discount a := Real.exp_pos _

@[trop_rule pay]
theorem eps_trop (s : Slot) (p : CostBounds) : Trigger (s.eps p) (0 < s.eps p) :=
  s.eps_pos p

@[trop_rule pay]
theorem discount_trop (s : Slot) (a) : Trigger (s.discount a) (0 < s.discount a) :=
  s.discount_pos a

theorem price_anti (h : s.tier ≤ s'.tier) : s'.price ≤ s.price :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem price_drop (h : s.tier < s'.tier) : s'.price ≤ s.price * 0.00001 := by
  unfold price
  rw [← pow_succ]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

@[trop_rule pay]
theorem price_bounds (s : Slot) : Trigger s.price (1e-25 ≤ s.price ∧ s.price ≤ 1) := by
  unfold Trigger price
  constructor
  · have h : s.tier.val ≤ 5 := by omega
    rw [show (1e-25 : ℝ) = 0.00001 ^ 5 by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  · exact pow_le_one₀ (by norm_num) (by norm_num)

theorem price_pos (s : Slot) : 0 < s.price := by spend []

@[simp] theorem discount_zero (s : Slot) : s.discount 0 = 1 := by simp [discount]

theorem discount_anti (s : Slot) : Antitone s.discount := fun _ _ h =>
  Real.exp_monotone (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr s.price_pos.le))

theorem discount_le_one (s : Slot) (ha : 0 ≤ a) : s.discount a ≤ 1 :=
  s.discount_zero ▸ s.discount_anti ha

theorem discount_mono (h : s ≤ s') (ha : 0 ≤ a) : s.discount a ≤ s'.discount a :=
  Real.exp_monotone (mul_le_mul_of_nonneg_right (neg_le_neg (price_anti h.1)) ha)

theorem discount_add (s : Slot) (a b) :
    s.discount (a + b) = s.discount a * s.discount b := by
  rw [discount, mul_add, Real.exp_add]
  rfl

theorem discount_one (s : Slot) : 1 / 4 ≤ s.discount 1 := by
  have h := (Real.exp_le_exp.mpr s.price_bounds.2).trans Real.exp_one_lt_three.le
  rw [discount, mul_one, Real.exp_neg]
  spend [h, Real.exp_pos s.price]

/-- Penalty of raising degree by one is minor (≤4). Use
together with `CostBounds.infl_step` to unlock substantial QC budget. -/
theorem discount_step (s : Slot) (a) : s.discount a ≤ 4 * s.discount (a + 1) := by
  rw [discount_add]
  spend [s.discount_one]

variable [p.Ready]

theorem eps_mono (h : s ≤ s') : s.eps p ≤ s'.eps p :=
  Real.exp_monotone (neg_le_neg
    (mul_le_mul_of_nonneg_right (sub_le_sub (le_refl 2) h.2) (by spend [])))

theorem Ok.eps_le (hs : s.Ok) (p : CostBounds) [p.Ready] :
    s.eps p ≤ (p.x 1.13)⁻¹ := by
  rw [eps, CostBounds.Ready.x_eq, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]
  push_cast
  spend [show 1 ≤ 2 - s.loss by linarith [hs.2]]

theorem Ok.eps_le_one (hs : s.Ok) (p : CostBounds) [p.Ready] : s.eps p ≤ 1 := by
  spend [hs.eps_le p]

theorem Ok.le_eps (hs : s.Ok) (p : CostBounds) [p.Ready] :
    (p.x 1.131)⁻¹ ≤ s.eps p := by
  rw [eps, CostBounds.Ready.x_eq, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]
  push_cast
  spend [show 2 - s.loss ≤ 2 by linarith [hs.1]]

/-- One loss increment releases raw error. -/
theorem eps_jump (h : (p.S ^ (1.129 : ℝ))⁻¹ ≤ s'.loss - s.loss) :
    s.eps p * p.x 0.001 ≤ s'.eps p := by
  rw [eps, eps, CostBounds.Ready.x_eq, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  have h' : p.S ^ (0.001 : ℝ) ≤ (s'.loss - s.loss) * p.S ^ (1.13 : ℝ) := by spend [h]
  linarith

/-- Discounts for expensive degrees (and moderate ones). -/
theorem discount_high (s : Slot) (ha : p.S ^ 3 ≤ a) :
    s.discount a ≤ (p.x 2.99)⁻¹ := by
  rw [discount, CostBounds.Ready.x_eq, ← Real.exp_neg, Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  push_cast
  spend [ha]

theorem discount_low (s : Slot) (ha : a ≤ p.S ^ 3) :
    (p.x 3)⁻¹ ≤ s.discount a := by
  refine le_trans ?_ (s.discount_anti ha)
  rw [discount, CostBounds.Ready.x_eq, ← Real.exp_neg, Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  push_cast
  spend []

end Slot

namespace CostBounds

open Trop

theorem infl_pos (p : CostBounds) (a) : 0 < p.infl a := Real.exp_pos _

@[trop_rule pay]
theorem infl_trop (p : CostBounds) (a) : Trigger (p.infl a) (0 < p.infl a) := p.infl_pos a

theorem infl_mul (p : CostBounds) (a b) : p.infl a * p.infl b = p.infl (a + b + 1) := by
  rw [infl, infl, infl, ← Real.exp_add]
  ring_nf

variable (p) [p.Ready] {a : ℝ}

theorem infl_mono : Monotone p.infl := fun _ _ h =>
  Real.exp_monotone (mul_le_mul_of_nonneg_right (add_le_add h le_rfl) (by spend []))

theorem infl_zero : p.infl 0 = p.x 10 := by
  rw [infl, Ready.x_eq]
  norm_num

theorem infl_low (ha : 0 ≤ a) : p.x 10 ≤ p.infl a := by
  rw [← p.infl_zero]
  exact p.infl_mono ha

theorem one_le_infl (ha : 0 ≤ a) : 1 ≤ p.infl a := by spend [p.infl_low ha]

theorem infl_step (a) : p.infl (a + 1) = p.infl a * p.x 10 := by
  rw [← p.infl_zero, infl_mul, add_zero]

/-- For moderate degrees: QC budget moderate. -/
theorem infl_upper (ha : a ≤ p.S ^ 3) : p.infl a ≤ p.x 17 := by
  refine (p.infl_mono ha).trans ?_
  rw [infl, Ready.x_eq, Real.exp_le_exp]
  push_cast
  spend []

end CostBounds

/-! ## Ball operations -/

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {k : ℕ} {f g : ℝ → R3 → E} {A B : ℝ}

/-- Nonnegative price of a bad atom (compare `Packet.cash` for core). -/
theorem Strong.cash (hf : Strong p k f (s.eps p * A)) : 0 ≤ A :=
  nonneg_of_mul_nonneg_right hf.nonneg (s.eps_pos p)

theorem Packet.cash {g : ℝ → World → E} {N : ℕ} {w : Weight} {a : ℝ}
    (hg : Packet c k w N g (s.discount a * B) A) : 0 ≤ B :=
  nonneg_of_mul_nonneg_right hg.nonneg (s.discount_pos _)

/-- Pushed slice (any offset) controls E at moderate cost
from sharp Packet cost, independent of the QC budget. -/
theorem Packet.bank [p.Ready] [CompleteSpace E] {g : ℝ → World → E}
    {N : ℕ} {w : Weight}
    (hg : Packet c k w N g B A) (hc : c.Ok) (hk : k ≤ 400)
    (hw : Subrate w) (hN : N ≤ 1000 * p.M) (b) :
    Strong p k (fun t => c.push (slice (g t) b)) (p.a 880.11 * B) := by
  refine ((hg.strong p.V_pos hw b).push hc.toChartOk hk).weaken ?_
  have h := (Nat.cast_le (α := ℝ)).mpr hN
  push_cast at h
  spend [hg.nonneg, h]

namespace Ball

theorem nonneg (hf : Ball c k s f A) : 0 ≤ A := by
  induction hf with
  | bad hf => exact hf.cash
  | ext hf => exact hf.nonneg
  | core _ _ hg => exact hg.cash
  | add _ _ ih ih' => exact add_nonneg ih ih'

theorem congr (hf : Ball c k s f A) (he : ∀ t x, g t x = f t x) :
    Ball c k s g A :=
  (funext fun t => funext (he t) : g = f) ▸ hf

theorem zero' (ha : 0 ≤ A) : Ball c k s (0 : ℝ → R3 → E) A :=
  .bad (Strong.zero.weaken (mul_nonneg (s.eps_pos p).le ha))

theorem zero : Ball c k s (0 : ℝ → R3 → E) 0 := zero' le_rfl

theorem weaken (hf : Ball c k s f A) (ha : A ≤ B) : Ball c k s f B := by
  have hm := hf.add (zero' (sub_nonneg.mpr ha))
  simpa only [Pi.zero_apply, add_zero, add_sub_cancel] using hm

theorem order (hf : Ball c k s f A) {j} (hj : j ≤ k) : Ball c j s f A := by
  induction hf with
  | bad hf => exact .bad (hf.order hj)
  | ext hf hv => exact .ext (hf.order hj) hv
  | core a ha hg hl hz => exact .core a ha (hg.order hj) hl hz
  | add _ _ ih ih' => exact .add ih ih'

/-- Weaken slot (pointwise in both coordinates). -/
theorem slot [p.Ready] (hf : Ball c k s f A) (hc : c.Ok) (h : s ≤ s') :
    Ball c k s' f A := by
  induction hf with
  | bad hf =>
    exact .bad (hf.weaken (mul_le_mul_of_nonneg_right (Slot.eps_mono h) hf.cash))
  | ext hf hv => exact .ext hf fun x hx => hv _ (Slot.core_anti hc.toFlatOk h hx)
  | core a ha hg hl hz =>
    refine .core a ha ?_ hl (fun t => (hz t).mono (Slot.wide_mono hc.toFlatOk h))
    exact (hg.lower_rate (hc.weights.law _) (hc.weights.weaken h.1)).weaken (hc.weights.law _)
      (mul_le_mul_of_nonneg_right (Slot.discount_mono h ha) hg.cash) le_rfl
  | add _ _ ih ih' => exact .add ih ih'

theorem add' (hf : Ball c k s f A) (hg : Ball c k s g B) :
    Ball c k s (f + g) (A + B) := .add hf hg

variable [CompleteSpace E]

theorem good (hf : Ball c k s f A) (hc : c.Ok) : Good f := by
  induction hf with
  | bad hf => exact hf.good
  | ext hf => exact hf.good
  | core _ _ hg => exact (hg.good.slice 0).push hc.toChartOk
  | add _ _ ih ih' => exact ih.add ih'

theorem diff (hf : Ball c k s f A) (hc : c.Ok) (t) : Differentiable ℝ (f t) :=
  ((hf.good hc).smooth t).differentiable (by simp)

section
variable [p.Ready]

/-- Ball cost controls E at moderate cost. -/
theorem strong (hf : Ball c k s f A) (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400) :
    Strong p k f (p.a 880.11 * A) := by
  induction hf with
  | bad hf =>
    refine hf.weaken ?_
    spend [hs.eps_le_one p, hf.cash]
  | ext hf => exact hf.weaken (by spend [hf.nonneg])
  | core a ha hg =>
    exact (hg.bank hc hk (hc.weights.law _) (by omega) 0).weaken
      (by spend [hg.cash, s.discount_le_one ha])
  | add _ _ ih ih' =>
    rw [mul_add]
    exact ih.add ih'

/-- Induction principle truncating large degrees as bad.
To use, e.g. `induction hf using Ball.casesSmall (E := E) hc hs hk`. -/
@[elab_as_elim]
theorem casesSmall (hc : c.Ok) (hs : s.Ok) (hk : k ≤ 400)
    {motive : ∀ f B, Ball c k s f B → Prop}
    (bad : ∀ {f B} (hf : Strong p k f (s.eps p * B)), motive f B (.bad hf))
    (ext : ∀ {f B} (hf : Strong p k f B)
      (hv : ∀ x ∈ s.core c, ∀ᶠ y in 𝓝 (c.e x), ∀ t, f t y = 0),
      motive f B (.ext hf hv))
    (core : ∀ {g : ℝ → World → E} {B} (a) (ha : 0 ≤ a) (_ : a ≤ p.S ^ 3)
      (hg : Packet c k (c.w s.tier) p.M g (s.discount a * B) (p.infl a * B))
      (hl : ∀ t, Lives (g t) (c.C 200)) (hz : ∀ t, Zoned (g t) (s.wide c)),
      motive _ _ (.core a ha hg hl hz))
    (add : ∀ {f g A B} (hf : Ball c k s f A) (hg : Ball c k s g B),
      motive f A hf → motive g B hg → motive _ _ (.add hf hg))
    {f A} (hf : Ball c k s f A) : motive f A hf := by
  induction hf with
  | bad hf => exact bad hf
  | ext hf hv => exact ext hf hv
  | core a ha hg hl hz =>
    rcases le_total a (p.S ^ 3) with hb | hb
    · exact core a ha hb hg hl hz
    · exact bad ((hg.bank hc hk (hc.weights.law _) (by omega) 0).weaken
        (by spend [s.discount_high hb, hs.le_eps p, hg.cash]))
  | add hf hg ih ih' => exact add hf hg ih ih'
end

theorem map [CompleteSpace F] (L : E →L[ℝ] F) (hf : Ball c k s f A) :
    Ball c k s (fun t x => L (f t x)) (‖L‖ * A) := by
  induction hf with
  | bad hf =>
    apply bad
    rw [mul_left_comm]
    exact hf.map L
  | ext hf hv =>
    refine .ext (hf.map L) fun x hx => ?_
    filter_upwards [hv x hx] with y hy t using by simp only [hy, map_zero]
  | @core g B a ha hg hl hz =>
    have h := hg.map L
    rw [mul_left_comm ‖L‖ (s.discount a), mul_left_comm ‖L‖ (p.infl a)] at h
    refine (core a ha h (fun t => (hl t).map L) (fun t => (hz t).map L)).congr ?_
    simp [Camera.push, slice]
  | add _ _ ih ih' =>
    rw [mul_add]
    exact (ih.add ih').congr fun _ _ => map_add L _ _

theorem map_le [CompleteSpace F] (L : E →L[ℝ] F) (hf : Ball c k s f A) {r} (hr : ‖L‖ ≤ r) :
    Ball c k s (fun t x => L (f t x)) (r * A) :=
  (hf.map L).weaken (mul_le_mul_of_nonneg_right hr hf.nonneg)

theorem map_one [CompleteSpace F] (L : E →L[ℝ] F) (hf : Ball c k s f A) (hr : ‖L‖ ≤ 1) :
    Ball c k s (fun t x => L (f t x)) A := by
  simpa only [one_mul] using hf.map_le L hr

theorem const_smul (hf : Ball c k s f A) (a : ℝ) :
    Ball c k s (a • f) (|a| * A) :=
  hf.map_le (ContinuousLinearMap.lsmul ℝ ℝ a) (ContinuousLinearMap.opNorm_lsmul_apply_le _)

theorem neg (hf : Ball c k s f A) : Ball c k s (-f) A := by
  simpa using hf.const_smul (-1)

theorem sub (hf : Ball c k s f A) (hg : Ball c k s g B) :
    Ball c k s (f - g) (A + B) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Time primitive: integrate each component of a decomposition.
This works because of a key design choice: not "for each time,
a decomposition" but "a decomposition in spacetime". -/
theorem prim (hf : Ball c k s f A) (hc : c.Ok) {a b} (hab : a ≤ b) :
    Ball c k s (prim a b f) ((b - a) * A) := by
  induction hf with
  | bad hf =>
    apply bad
    rw [mul_left_comm]
    exact hf.prim hab
  | ext hf hv =>
    refine .ext (hf.prim hab) fun x hx => ?_
    filter_upwards [hv x hx] with y hy t using by simp [ChamberPackets.prim, hy]
  | core d hd hg hl hz =>
    have h := hg.prim (hc.weights.law _) hab
    rw [mul_left_comm (b - a) (s.discount d), mul_left_comm (b - a) (p.infl d)] at h
    refine (core d hd h (lives_prim hl a b) (zoned_prim hz a b)).congr ?_
    simp [Camera.push, slice, ChamberPackets.prim, intervalIntegral.integral_smul]
  | @add f g A B hf hg ih ih' =>
    change Ball _ _ _ (ChamberPackets.prim a b (f + g)) _
    rw [(hf.good hc).prim_add (hg.good hc), mul_add]
    exact ih.add ih'

omit [CompleteSpace E]

/-- Reparameterize time when this does not worsen probe weights. -/
theorem time_of (hf : Ball c k s f A) (hc : c.Ok)
    {τ : ℝ → ℝ} (hτ : ContinuousOnR τ univ) (hm : Monotone τ)
    (hw : ∀ t z m, c.w s.tier t z m ≤ c.w s.tier (τ t) z m) :
    Ball c k s (fun t => f (τ t)) A := by
  induction hf with
  | bad hf => exact .bad (hf.time hτ hm)
  | ext hf hv =>
    refine .ext (hf.time hτ hm) fun x hx => ?_
    filter_upwards [hv x hx] with y hy t using hy _
  | @core g B d hd hg hl hz =>
    exact core (g := fun t => g (τ t)) d hd {
      nonneg := hg.nonneg
      good := hg.good.time hτ hm
      cyclic := fun _ => hg.cyclic _
      through := fun _ => hg.through _
      ultra := fun _ => hg.ultra _
      priced := fun t => (hg.priced _).lower_rate hg.nonneg (hw t) fun _ _ =>
        zero_lt_one.trans_le ((hc.weights.law _).one_le ..)
    } (fun _ => hl _) (fun _ => hz _)
  | add _ _ ih ih' => exact ih.add ih'

theorem time (hf : Ball c k s f A) (hc : c.Ok)
    {τ : ℝ → ℝ} (hτ : ContinuousOnR τ univ) (hm : Monotone τ) (ht : ∀ t, τ t ≤ t) :
    Ball c k s (fun t => f (τ t)) A :=
  hf.time_of hc hτ hm (fun t => (hc.weights.law _).time (ht t))

/-- Can set field to zero at all times before a threshold. -/
theorem gate (hf : Ball c k s f A) (hc : c.Ok) (a : ℝ) :
    Ball c k s (gate a f) A := by
  induction hf with
  | bad hf => exact .bad (hf.gate a)
  | ext hf hv =>
    refine .ext (hf.gate a) fun x hx => ?_
    filter_upwards [hv x hx] with y hy t using by unfold ChamberPackets.gate; split <;> simp [hy]
  | core d hd hg hl hz =>
    refine (core d hd (hg.gate (hc.weights.law _) a) (fun t => ?_) (fun t => ?_)).congr ?_
    · unfold ChamberPackets.gate
      split
      · exact hl t
      · exact fun _ _ _ => rfl
    · unfold ChamberPackets.gate
      split
      · exact hz t
      · exact fun _ _ _ _ => rfl
    · intro t x
      unfold ChamberPackets.gate
      split <;> simp [Camera.push, slice]
  | add _ _ ih ih' =>
    refine (ih.add ih').congr fun t x => ?_
    unfold ChamberPackets.gate
    split
    · rfl
    · simp

/-- Can make a step function with one jump, sampling the field there
and freezing that value into the future. Useful for restarts. -/
theorem step (hf : Ball c k s f A) (hc : c.Ok) (a : ℝ) :
    Ball c k s (step a f) A := by
  have hτ : ContinuousOnR (fun t => min t a) univ :=
    continuousOnR_of_continuousOn (continuous_id.min continuous_const).continuousOn
  have g := hf.time hc hτ (fun _ _ h => min_le_min h le_rfl) (fun _ => min_le_left ..)
  refine (g.gate hc a).congr fun t x => ?_
  unfold ChamberPackets.step ChamberPackets.gate
  split
  · simp only [min_eq_right (by assumption : a ≤ t)]
  · rfl

end Ball

/-! ## Plus-ball counterparts -/

namespace PlusBall

theorem ball (hf : PlusBall c k s f A) : Ball c k s f A :=
  hf.scaled.order (by omega)

theorem nonneg (hf : PlusBall c k s f A) : 0 ≤ A := hf.scaled.nonneg

theorem congr (hf : PlusBall c k s f A) (he : ∀ t x, g t x = f t x) :
    PlusBall c k s g A :=
  (funext fun t => funext (he t) : g = f) ▸ hf

theorem weaken (hf : PlusBall c k s f A) (ha : A ≤ B) :
    PlusBall c k s f B :=
  ⟨hf.scaled.weaken ha, hf.grad.weaken ha⟩

theorem zero : PlusBall c k s (0 : ℝ → R3 → E) 0 :=
  ⟨.zero, Ball.zero.congr (by simp)⟩

theorem order (hf : PlusBall c k s f A) {j} (hj : j ≤ k) :
    PlusBall c j s f A :=
  ⟨hf.scaled.order (by omega), hf.grad.order hj⟩

theorem slot [p.Ready] (hf : PlusBall c k s f A) (hc : c.Ok) (h : s ≤ s') :
    PlusBall c k s' f A :=
  ⟨hf.scaled.slot hc h, hf.grad.slot hc h⟩

theorem step (hf : PlusBall c k s f A) (hc : c.Ok) (a : ℝ) :
    PlusBall c k s (step a f) A :=
  ⟨hf.scaled.step hc a, (hf.grad.step hc a).congr (by
    intro t x
    unfold ChamberPackets.step ChamberPackets.gate
    split
    · rfl
    · simp)⟩

variable [CompleteSpace E]

theorem good (hf : PlusBall c k s f A) (hc : c.Ok) : Good f :=
  hf.scaled.good hc

theorem diff (hf : PlusBall c k s f A) (hc : c.Ok) (t) : Differentiable ℝ (f t) :=
  hf.scaled.diff hc t

theorem add (hf : PlusBall c k s f A) (hg : PlusBall c k s g B) (hc : c.Ok) :
    PlusBall c k s (f + g) (A + B) :=
  ⟨hf.scaled.add hg.scaled,
    (hf.grad.add hg.grad).congr fun _ _ => fderiv_add (hf.diff hc _ _) (hg.diff hc _ _)⟩

theorem sum_apply {ι : Type*} {I : Finset ι} {f : ι → ℝ → R3 → E} {A : ι → ℝ}
    (hc : c.Ok) (hf : ∀ i ∈ I, PlusBall c k s (f i) (A i)) :
    PlusBall c k s (fun t x => ∑ i ∈ I, f i t x) (∑ i ∈ I, A i) :=
  (sum_induction₂ (PlusBall c k s) zero (fun hf hg => hf.add hg hc) hf).congr (by simp)

theorem map [CompleteSpace F] (L : E →L[ℝ] F) (hf : PlusBall c k s f A) (hc : c.Ok) :
    PlusBall c k s (fun t x => L (f t x)) (‖L‖ * A) := by
  have h := shrinks_norm (ContinuousLinearMap.norm_compL_le ℝ R3 E F) L
  refine ⟨hf.scaled.map L, (hf.grad.map_le _ h).congr fun t x => ?_⟩
  rw [ContinuousLinearMap.compL_apply]
  exact (L.hasFDerivAt.comp x (hf.diff hc t x).hasFDerivAt).fderiv

theorem map_le [CompleteSpace F] (L : E →L[ℝ] F) (hf : PlusBall c k s f A)
    {r} (hr : ‖L‖ ≤ r) (hc : c.Ok) :
    PlusBall c k s (fun t x => L (f t x)) (r * A) :=
  (hf.map L hc).weaken (mul_le_mul_of_nonneg_right hr hf.nonneg)

theorem map_one [CompleteSpace F] (L : E →L[ℝ] F) (hf : PlusBall c k s f A)
    (hr : ‖L‖ ≤ 1) (hc : c.Ok) :
    PlusBall c k s (fun t x => L (f t x)) A := by
  simpa only [one_mul] using hf.map_le L hr hc

theorem const_smul (hf : PlusBall c k s f A) (a : ℝ) (hc : c.Ok) :
    PlusBall c k s (a • f) (|a| * A) :=
  hf.map_le (ContinuousLinearMap.lsmul ℝ ℝ a) (ContinuousLinearMap.opNorm_lsmul_apply_le _) hc

theorem neg (hf : PlusBall c k s f A) (hc : c.Ok) : PlusBall c k s (-f) A := by
  simpa using hf.const_smul (-1) hc

theorem sub (hf : PlusBall c k s f A) (hg : PlusBall c k s g B) (hc : c.Ok) :
    PlusBall c k s (f - g) (A + B) := by
  rw [sub_eq_add_neg]
  exact hf.add (hg.neg hc) hc

theorem prim (hf : PlusBall c k s f A) (hc : c.Ok) {a b} (hab : a ≤ b) :
    PlusBall c k s (prim a b f) ((b - a) * A) :=
  ⟨hf.scaled.prim hc hab, (hf.grad.prim hc hab).congr fun _ _ =>
    congrFun ((hf.good hc).fderiv_prim ..) _⟩

end PlusBall

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
