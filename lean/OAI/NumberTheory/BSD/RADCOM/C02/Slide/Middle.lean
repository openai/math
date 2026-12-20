module
public import OAI.NumberTheory.BSD.RADCOM.C02.Slide.Setup
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.BoxPrice

/-!
# Middle slide valuation

Here we calculate the endpoint quote, and control both excesses for
long via middle via short. In particular we exhibit bounds for each
excess which do not depend on p.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits NumberField MeasureTheory
open OAI.NumberTheory.RankCircuits.Momentum
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.BSD.RADCOM.CT.Slide
open Fan Dusk Rostrum

variable (a : Slide)

/-- Middle holder. Branch profile restricted to window only. -/
def middle (s : ℝ) : Span Base :=
  ⟨s • a.site 1, s • a.site a.κ, arrow a.window (s • a.f), 0⟩

/-- Endpoint without bias. -/
def endpoint (s t : ℝ) : Span Base :=
  ⟨s • a.site t, s • a.site t, a.depth s t, a.depth s t⟩

/-- Endpoint with added stamp at center for calibration. -/
def calibrate (s t : ℝ) : Span Base :=
  ⟨s • a.site t, s • harbor a.u, a.depth s t, 0⟩

def charge : ℝ :=
  a.m * ∫ q, (a.J q - a.J₂ q)⁺ ∂Λ Base

variable (p : Nat.Primes)

lemma ok_middle (s) : (a.middle s).OK (a.shell p) :=
  ⟨a.window_licit _, Licit.zero, a.window_within p _, Within.zero _⟩

lemma ok_endpoint (s t) : (a.endpoint s t).OK (a.shell p) :=
  ⟨a.depth_licit .., a.depth_licit .., a.depth_within .., a.depth_within ..⟩

lemma ok_calibrate (s t) : (a.calibrate s t).OK (a.shell p) :=
  ⟨a.depth_licit .., Licit.zero, a.depth_within .., Within.zero _⟩

variable {s t : ℝ}

private lemma pos_mul {x y : ℝ} (h : 0 ≤ x) : (x * y)⁺ = x * y⁺ := by
  rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ h, mul_zero]

lemma site_scaled (s t : ℝ) (q : Base) :
    ⟪s • a.site t,q⟫ = ⟪s • harbor a.u,q⟫ + s * (t * a.H q) := by
  rw [real_inner_smul_left, site_inner, mul_add, real_inner_smul_left]

lemma endpoint_h (s t) (q : Base) :
    (a.endpoint s t).h q = ⟪s • harbor a.u,q⟫ + s * (t * a.H q) := by
  simp only [Span.h, endpoint, max_self, site_scaled]

lemma middle_h (hs : 0 < s) (q : Base) :
    (a.middle s).h q = ⟪s • harbor a.u,q⟫ + s * a.H₂ q := by
  simp only [Span.h, middle, site_scaled, one_mul, H₂, mul_max_of_nonneg _ _ hs.le, add_max]

lemma middle_j (hs : 0 < s) (q : Base) :
    (a.middle s).j q = ⟪s • harbor a.u,q⟫ + s * a.J₂ q := by
  have e : arrow a.window (s • a.f) q = s * arrow a.window a.f q := by
    rw [arrow, arrow]
    by_cases h : q ∈ a.window
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, real_inner_smul_left]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  have e' : a.J₂ q =
      max (a.H q + (arrow a.window a.f q)⁺) (a.κ * a.H q) := by
    rw [J₂, H₂, posPart_def, add_max, add_zero, max_comm _ (a.H q), max_right_comm]
  simp only [Span.j, middle, site_scaled, one_mul, Pi.zero_apply, posPart_zero, add_zero, e,
    pos_mul hs.le, e', mul_max_of_nonneg _ _ hs.le]
  rw [mul_add, add_max, add_assoc]

private lemma scale_max (x y : ℝ) (hs : 0 < s) (ht : 0 < t) :
    max (x + s * (t * y)) x = x + (s*t) * y⁺ := by
  rw [posPart_def, mul_max_of_nonneg _ _ (mul_nonneg hs.le ht.le), add_max, mul_zero,
    add_zero, mul_assoc]

lemma calibrate_h (hs : 0 < s) (ht : 0 < t) (q : Base) :
    (a.calibrate s t).h q = ⟪s • harbor a.u,q⟫ + (s*t) * (a.H q)⁺ := by
  simp only [Span.h, calibrate, site_scaled]
  exact scale_max _ _ hs ht

namespace Valid
variable {a} (ha : a.Valid)
include ha

private lemma with_depth (hs : 0 < s) (ht : 0 < t) (q : Base) :
    ⟪s • a.site t,q⟫ + (a.depth s t q)⁺ =
      ⟪s • harbor a.u,q⟫ + s * (t * a.J q) := by
  rw [posPart_eq_self.mpr (ha.depth_nonneg hs ht q), site_scaled, J, depth]
  ring

lemma endpoint_j (hs : 0 < s) (ht : 0 < t) (q : Base) :
    (a.endpoint s t).j q = ⟪s • harbor a.u,q⟫ + s * (t * a.J q) := by
  simp only [Span.j, endpoint, max_self]
  exact ha.with_depth hs ht q

lemma calibrate_j (hs : 0 < s) (ht : 0 < t) (q : Base) :
    (a.calibrate s t).j q = ⟪s • harbor a.u,q⟫ + (s*t) * (a.J q)⁺ := by
  simp only [Span.j, calibrate, ha.with_depth hs ht, Pi.zero_apply, posPart_zero, add_zero]
  exact scale_max _ _ hs ht

private lemma calib_dist (hs : 0 < s) (ht : 0 < t) :
    dist (a.calibrate s t).x (a.calibrate s t).y = s * t * a.d := by
  change dist (s • a.site t) (s • harbor a.u) = _
  rw [dist_eq_norm, ← smul_sub, site, sub_sub_cancel_left, norm_smul, norm_neg,
    norm_smul, norm_z, mul_one, Real.norm_of_nonneg hs.le,
    Real.norm_of_nonneg (mul_nonneg ht.le ha.d.le), mul_assoc]

variable (K : Type) [Field K] [NumberField K]

lemma calibrate_quote (hs : 0 < s) (ht : 0 < t) :
    (a.calibrate s t).quote p K a.side a.m (a.shell p) = s * t * a.bias K := by
  have e : (fun q => (a.calibrate s t).j q - (a.calibrate s t).h q) =
      fun q => (s*t) * ((a.J q)⁺ - (a.H q)⁺) := by
    funext q
    rw [ha.calibrate_j hs ht, a.calibrate_h hs ht, add_sub_add_left_eq_sub, mul_sub]
  rw [(a.ok_calibrate p s t).quote_eq _ _ _ (a.isShell p), ha.calib_dist hs ht, e,
    integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · change _ = s * t * (Module.finrank ℚ K * Real.log a.side * a.d +
      a.m * ∫ q, (a.J q)⁺ - (a.H q)⁺ ∂Λ Base)
    ring
  · intro q hq
    rw [a.J_off (fun g => hq (a.zone_sub p g)), sub_self]

end Valid

private def due (c : ℝ) (x y : Span Base) (q : Base) : ℝ :=
  c * (y.h q - x.h q)⁺ + a.m * (y.j q - x.j q)⁺

private lemma due_int (c : ℝ) {x y : Span Base} (hx : x.OK (a.shell p)) (hy : y.OK (a.shell p)) :
    IntegrableOn (a.due c x y) (a.shell p) (Λ Base) :=
  let sh := a.isShell p
  (((y.integrable_h sh).sub (x.integrable_h sh)).pos_part.const_mul _).add
    (((hy.integrable_j sh).sub (hx.integrable_j sh)).pos_part.const_mul _)

private def anchor (c s : ℝ) (q : Base) : ℝ :=
  (c * (a.calibrate s 1).h q + a.m * (a.calibrate s 1).j q) -
    (c + a.m) * ⟪s • harbor a.u,q⟫

private lemma split_int (c s : ℝ) :
    IntegrableOn (a.anchor c s) (a.shell p) (Λ Base) ∧
    (∫ q in a.shell p, a.anchor c s q ∂Λ Base) =
      ∫ q in a.shell p,
        c * (a.calibrate s 1).h q + a.m * (a.calibrate s 1).j q ∂Λ Base := by
  have sh := a.isShell p
  have i : Integrable (fun q => c * (a.calibrate s 1).h q + a.m * (a.calibrate s 1).j q)
      ((Λ Base).restrict (a.shell p)) :=
    (((a.calibrate s 1).integrable_h sh).const_mul c).add
      (((a.ok_calibrate p s 1).integrable_j sh).const_mul (a.m : ℝ))
  have j := (sh.inner_int (s • harbor a.u)).const_mul (c + a.m)
  refine ⟨i.sub j, ?_⟩
  unfold anchor
  rw [integral_sub i j, integral_const_mul, sh.inner_zero, mul_zero, sub_zero]

private lemma posdiff (hs : 0 < s) (b x y : ℝ) :
    (b + s*x - (b + s*y))⁺ = s * (x-y)⁺ := by
  rw [add_sub_add_left_eq_sub, ← mul_sub, pos_mul hs.le]

namespace Valid
variable {a} (ha : a.Valid)
include ha

private lemma due_long (hs : 0 < s) (c : ℝ) (q : Base) :
    a.due c (a.middle s) (a.endpoint s 1) q =
      (s*a.m) * (a.J q - a.J₂ q)⁺ := by
  rw [due, endpoint_h, a.middle_h hs, ha.endpoint_j hs zero_lt_one, a.middle_j hs,
    posdiff hs, posdiff hs, one_mul, one_mul]
  have h : a.H q - a.H₂ q ≤ 0 := sub_nonpos.mpr (le_max_left ..)
  rw [posPart_eq_zero.mpr h]
  ring

private lemma due_sum (hs : 0 < s) (c : ℝ) (q : Base) :
    a.due c (a.middle s) (a.endpoint s 1) q +
      a.due c (a.endpoint s a.κ) (a.middle s) q ≤
    (1-a.κ) * a.anchor c s q + (s*a.m) * a.err q := by
  simp only [due, endpoint_h, a.middle_h hs, ha.endpoint_j hs zero_lt_one,
    ha.endpoint_j hs a.k_pos, a.middle_j hs, posdiff hs, one_mul]
  rw [anchor, a.calibrate_h hs zero_lt_one, ha.calibrate_j hs zero_lt_one, mul_one]
  have sm : 0 ≤ s * a.m := by positivity
  linear_combination (s*c) * a.H₂_gap q + (s*a.m) * ha.J₂_gap q

variable (K : Type) [Field K] [NumberField K]

lemma extra_long (hs : 0 < s) :
    (a.middle s).extra (a.endpoint s 1) p K a.side a.m (a.shell p) = s * a.charge := by
  change (∫ q in a.shell p,
    a.due (gamma p K a.side a.m) (a.middle s) (a.endpoint s 1) q ∂Λ Base) = _
  simp only [ha.due_long hs]
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [charge, mul_assoc]
  · intro q h
    rw [a.J_off (fun g => h (a.zone_sub p g))]
    exact posPart_eq_zero.mpr (sub_nonpos.mpr
      ((le_max_left ..).trans (le_max_left ..)))

lemma extra_sum [Density] (hs : 0 < s) :
    s * a.charge + (a.endpoint s a.κ).extra (a.middle s) p K a.side a.m (a.shell p) ≤
      (1-a.κ) * (s * a.bias K) + s * a.loss := by
  let c := gamma p K a.side a.m
  rw [← ha.extra_long p K hs]
  let μ := (Λ Base).restrict (a.shell p)
  change (∫ q, a.due c (a.middle s) (a.endpoint s 1) q ∂μ) +
    (∫ q, a.due c (a.endpoint s a.κ) (a.middle s) q ∂μ) ≤ _
  have i := a.due_int p c (a.ok_middle p s) (a.ok_endpoint p s 1)
  have j := a.due_int p c (a.ok_endpoint p s a.κ) (a.ok_middle p s)
  obtain ⟨k, ek⟩ := a.split_int p c s
  have bk : (∫ q, a.anchor c s q ∂μ) = s * a.bias K :=
    ek.trans ((ha.calibrate_quote p K hs zero_lt_one).trans (by rw [mul_one]))
  obtain ⟨l, bl⟩ := ha.err_bound p
  have k' := k.const_mul (1-a.κ)
  have l' : Integrable (fun q => (s*a.m) * a.err q) μ :=
    (l.integrableOn).const_mul _
  rw [← integral_add i j]
  calc
    _ ≤ ∫ q, (1-a.κ) * a.anchor c s q + (s*a.m) * a.err q ∂μ :=
      integral_mono (i.add j) (k'.add l') (ha.due_sum hs c)
    _ ≤ _ := by
      rw [integral_add k' l', integral_const_mul, integral_const_mul, bk,
        mul_assoc s (a.m : ℝ)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bl hs.le)

end Valid

/-! ### Ledger comparisons with the middle -/

variable {p} {K : Type} [Field K] (D : Deck) {α : Type}

/-- Middle ledger N (no bias). -/
abbrev holder (σ : K →+* Cp p) (s : ℝ) (x : α → 𝓞 K) :=
  (a.middle s).tag D.frm σ a.m x

variable [NumberField K]

private lemma leg_tag (σ : K →+* Cp p) (s t) (x : α → 𝓞 K) :
    a.leg D σ s t x =
      (a.endpoint s t).tag D.frm σ a.m x + cash (-(s*t*a.bias K)) := by
  simp only [leg, Span.tag, endpoint, token_sq]

variable [IsGalois ℚ K] [Finite α] [Nonempty α]

lemma holder_eq [BranchAPI] (σ : K →+* Cp p) (s : ℝ) (x : α → 𝓞 K) :
    a.holder D σ s x =
      branch D.frm σ (s • a.site 1) x a.m (arrow a.window (s • a.f)) +
      stamp D.S p (D.a.site (s • a.site a.κ)) x :=
  congrArg (_ + ·) ((branchLaw D.frm σ).zero _ x a.m)

namespace Valid
variable {a} (ha : a.Valid) [BoxPriceAPI]
include ha

lemma long_ledger (σ : K →+* Cp p) (dvd : p.val ^ a.m ∣ a.side) (hs : 0 < s)
    {x : α → 𝓞 K} (hx : Fits a.side x) :
    a.leg D σ s 1 x ≤ a.holder D σ s x + cash (s * (a.charge - a.bias K)) := by
  rw [leg_tag, cash_move, neg_neg, mul_one, add_assoc, ← map_add, mul_sub, sub_add_cancel,
    ← ha.extra_long p K hs]
  exact (le_add_of_nonneg_left (token_nn _)).trans
    (tag_extra D.frm σ dvd hx (a.isShell p) (a.ok_middle p s) (a.ok_endpoint p s 1))

lemma short_ledger [Density] (σ : K →+* Cp p) (dvd : p.val ^ a.m ∣ a.side) (hs : 0 < s)
    {x : α → 𝓞 K} (hx : Fits a.side x) :
    a.holder D σ s x ≤ a.leg D σ s a.κ x + cash (s * (a.loss + a.bias K - a.charge)) := by
  rw [leg_tag, add_assoc, ← map_add]
  have h := tag_extra D.frm σ dvd hx (a.isShell p) (a.ok_endpoint p s a.κ) (a.ok_middle p s)
  refine (le_add_of_nonneg_left (token_nn _)).trans (h.trans (add_le_add le_rfl (cash_le_cash ?_)))
  linear_combination ha.extra_sum p K hs

lemma leg_price [BranchAPI] (σ : K →+* Cp p) (dvd : p.val ^ a.m ∣ a.side) (d : Day D.S p)
    (hs : 0 < s) (ht : 0 < t) :
    cost d (a.leg D σ s t (OAI.NumberTheory.HeckeWeil.Tile.read : OAI.NumberTheory.HeckeWeil.Tile.Box K a.side → _) +
      stamp D.S p (D.a.site (s • harbor a.u)) id) = 0 := by
  have e : branch D.frm σ (s • harbor a.u) (OAI.NumberTheory.HeckeWeil.Tile.read : OAI.NumberTheory.HeckeWeil.Tile.Box K a.side → _) a.m 0 =
      stamp D.S p (D.a.site (s • harbor a.u)) id :=
    ((branchLaw D.frm σ).zero ..).trans (stamp_congr _ _ _ (fun _ _ => OAI.NumberTheory.HeckeWeil.Tile.read_inj.eq_iff))
  rw [leg, ← e, add_right_comm, cost_cash]
  change cost d ((a.calibrate s t).tag D.frm σ a.m (OAI.NumberTheory.HeckeWeil.Tile.read : OAI.NumberTheory.HeckeWeil.Tile.Box K a.side → _))
    + _ = _
  rw [cost_tag D.frm σ d dvd (a.isShell p) (a.ok_calibrate p s t),
    ha.calibrate_quote p K hs ht, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

end Valid
end OAI.NumberTheory.BSD.RADCOM.CT.Slide
