module

public import OAI.NumberTheory.BSD.C14.Second.Rebate
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Fee
import OAI.NumberTheory.BSD.C03.Sat
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14.Second

/-! ### Box-mass estimates -/

section

/-- Our constant K (after absorbing uniform costs). -/
@[expose] public def cushion (C : ℝ) : ℝ := 1e15 * (C + 1)

variable {C : ℝ}

public lemma cushion_nonneg (hC : 0 ≤ C) : 0 ≤ cushion C := by cash unfold [cushion]

open C07

/-- Target threshold top end. -/
@[expose] public def cap (b : ℝ) : ℝ := 0.001000001 * b

/-- Length of target interval. -/
@[expose] public def span (b : ℝ) : ℝ := 1e-9 * b

variable {p : Nat.Primes} {B : Box} {b : ℝ}

namespace Fit

variable (hf : Fit B b p)
include hf

public lemma cap_le :
    cap b ≤ min (B.band.lower * 1) b / 8 := by
  rw [hf.lower, mul_one, min_self]
  cash only [hf.pos] unfold [cap]

public lemma duration : span b ∈ Set.Ioc 0 (cap b) := by
  constructor <;> cash only [hf.pos] unfold [cap, span]

omit hf in
public lemma threshold {e} (he : e ∈ Set.Ioo (cap b - span b) (cap b)) :
    Threshold b e := by
  constructor <;> cash only [he.1, he.2] unfold [cap, span]

public lemma single (hC : 0 ≤ C) :
    1 * B.band.upper + C * singleFee B 1 b (span b) ≤ cushion C * b := by
  have log_le : 1 + Real.log ((b + b) / span b) ≤ 2e9 := by
    rw [show (b + b) / span b = 2e9 from
      (div_eq_iff hf.duration.1.ne').mpr (by cash unfold [span])]
    cash only [Real.log_le_sub_one_of_pos (show 0 < 2e9 by cash)]
  have part : b * B.h / B.band.ell + span b ≤ 2 * b := by
    rw [← le_sub_iff_add_le, div_le_iff₀ B.band.ell_pos]
    cash only [hf.pos, hf.band, hf.age] unfold [span, ell]
  have slack : coneSlack B (span b) (b + b) ≤ (2 * b) * 2e9 := by
    rw [coneSlack, hf.lower, mul_comm, mul_comm (2 * b)]
    exact mul_le_mul log_le part
      (add_nonneg (div_nonneg (mul_nonneg hf.pos.le B.pos.le)
        B.band.ell_pos.le) hf.duration.1.le)
      (by cash)
  rw [singleFee, hf.lower, mul_one, mul_div_cancel_right₀ _ hf.pos.ne']
  cash only [hC, hf.pos, hf.upper', slack] unfold [cushion]

lemma area : B.M ≤ 2 * b * B.m := by
  cash only [hf.upper, hf.lower, hf.band, B.pos] unfold [Box.m, Box.M, ell]

lemma budget (hC : 0 ≤ C) :
    B.budget C B.m ≤ B.m * (cushion C * b) := by
  have h : B.h * Real.log (2 / B.band.ell) ≤ 2 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (show (0:ℝ) < 2 by cash) B.band.ell_pos)
    have hh := mul_le_mul_of_nonneg_left hlog B.pos.le
    have : B.h * (2 / B.band.ell) ≤ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ B.band.ell_pos]
      cash only [hf.band, hf.age]
    cash only [this, hh, B.pos]
  calc
    _ ≤ B.M * (1 + C * 2) := mul_le_mul_of_nonneg_left
      (by cash only [hf.mass_small, h, hC]) B.M_pos.le
    _ ≤ _ := by
      cash only [hf.pos, B.m_pos, hC, hf.area] unfold [cushion]

end Fit
end

variable {A : AC}

section

public lemma fee_depth [SharpAPI] {B C : A.Bundle} {f : B ⟶ᵦ C}
    {v : A.BarePlace} {lo hi : ℝ} (h : f.Depth v lo hi)
    {U : B.DCut} {V : C.DCut} (hu : B.DGood U)
    (e : f.fiber.dmap V = U) :
    C.DGood V ∧
    C.fee V ≤ B.fee U + v.n * hi * len V := by
  have inj := Hom.injective_dapply.mpr h.bijective.2
  have gen : f.fiber.map (ofDual U) = ofDual V :=
    congrArg ofDual (show f.fiber.dcomap U = V by
      rw [← e, Hom.dcomap_dmap_of_injective inj])
  refine ⟨?_, ?_⟩
  · rw [AC.Bundle.DGood, ← gen, f.good_map_iff h.bijective.1]
    exact hu
  · have g := (h.gain_sub_gain_bounds hu.good B.good_top le_top).2
    rw [AC.Bundle.Hom.gain, AC.Bundle.Hom.gain, Hom.map_top,
      Hom.range_eq_top.mpr h.bijective.2, gen, AC.Bundle.price_top,
      AC.Bundle.price_top, show len (⊤ : B.Cut) = B.fiber.vol from rfl] at g
    rw [← Hom.len_dmap_of_injective inj, e, DCut.len_def]
    cash only [g] unfold [AC.Bundle.fee]

variable [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
  {p : pr} {B : Box} {b K R : ℝ} {E : RDiag A pr}

namespace Fit

variable (hf : Fit B b p) (hl : Large K R) (h : E.Pre V)
include hf hl h

variable [SlotAPI]

/-- The floor for the widened slot. Applied after tensoring the restriction
family by the horizontal factor. -/
public lemma floor :
    Floor (E.slot B (w R)) (floorRate * (dOne R * b)) :=
  fun U hu => (mul_le_mul_of_nonneg_right (hf.price_lower hl) (DCut.len_nonneg U)).trans
    (h.slot_quot_lower p (hf.tape_width hl.one) hu.good)

/-- Fee control for the widened matched cone. -/
public lemma raised [SharpAPI] [A.TorsionComplete]
    {U : (E.slot B B.m).DCut} {W : (E.slot B (w R)).DCut}
    (hu : (E.slot B B.m).DGood U)
    (cheap : (E.slot B B.m).fee U ≤ (E.slot B B.m).rank * (K * b))
    (he : (E.srad B p (hf.tape_width hl.one)).fiber.dmap W = U) :
    (E.slot B (w R)).DGood W ∧
    (E.slot B (w R)).fee W ≤
      floorRate * (dOne R * b) * len W + dOne R * b * 1e-90 * (E.slot B (w R)).rank := by
  obtain ⟨good, fee⟩ := fee_depth (h.depth B p _) hu he
  refine ⟨good, fee.trans ?_⟩
  rw [V.wt_one, one_mul, mul_comm _ (len W)]
  rw [h.slot_rank, ← h.slot_rank B (w R)] at cheap
  refine (add_le_add cheap le_rfl).trans
    (hf.price_upper hl (DCut.len_nonneg W) ?_)
  exact DCut.len_le_vol _

omit hl in
/-- Similar fee control for the whole slot itself. -/
public lemma mass [SharpAPI] [A.TorsionComplete]
    {C : ℝ} (hC : 0 ≤ C) (budget : E.DegreeBound C) (large : Large (cushion C) R) :
    (E.slot B (w R)).mass ≤
      floorRate * (dOne R * b) * (E.slot B (w R)).rank +
      dOne R * b * 1e-90 * (E.slot B (w R)).rank := by
  have gain := (h.depth B p (hf.tape_width large.one)).bounds.2
  rw [V.wt_one, one_mul, mul_comm, h.slot_rank, ← h.slot_rank B (w R), sub_le_iff_le_add'] at gain
  have cheap : (E.slot B B.m).mass ≤ (E.slot B (w R)).rank * (cushion C * b) := by
    rw [h.slot_rank, mul_assoc]
    exact (budget B _).trans (mul_le_mul_of_nonneg_left (hf.budget hC) E.rho_nonneg)
  exact gain.trans ((add_le_add cheap le_rfl).trans
    (hf.price_upper large (E.slot B (w R)).rank_nonneg le_rfl))

end Fit
end

/-! ### The fixed test -/

variable [A.Tensor] {pr : Set Nat.Primes}

/-- A tape test. `packet` gives the vertical origin packet at width `w R`.
The reception condition here is on raw reduction. -/
public structure TapeTest (V : PlaceEnv A pr) (p : pr) (R : ℝ) (E : RDiag A pr)
    (packet : (B : Box) → (E.slot B (w R)).DCut)
    (N : (E.tape (w R)).DCut) : Prop where
  clear : (E.tape (w R)).DClear N
  recv {B b} (hf : Fit B b p) :
    let v := V.place p
    let t := dOne R * b
    ((E.eval B (w R)).red v t).dmap (toDual (v.spec t _ (ofDual (packet B)))) ≤
      toDual (v.spec t _ (ofDual N))
  bound {B b} (hf : Fit B b p) :
    len ((E.eval B (w R)).fiber.dcomap N) ≤ 0.001001 * (E.slot B (w R)).rank

/-- Test threshold for comparison at q. -/
public structure Cleared (R : ℝ) (E : RDiag A pr)
    (N : (E.tape (w R)).DCut) (B : Box) (q : Nat.Primes) (d : ℝ) : Prop where
  cross : CrossAt q 1 d B (high B q)
  cap (P : A.Point) (r : Rebate P d) :
    len (preimage P (E.eval B (w R)) N) ≤ 0.001002 * (E.slot B (w R)).rank

variable {V : PlaceEnv A pr} {p : pr} {B : Box} {R b : ℝ} {E : RDiag A pr}
  {packet : (B : Box) → (E.slot B (w R)).DCut} {N : (E.tape (w R)).DCut}

public theorem TapeTest.clearance (t : TapeTest V p R E packet N)
    (hf : Fit B b p) (h : E.Pre V) (pos : 0 < E.rho) :
    ∃ ρ : ℚ, 0 < ρ ∧ ρ < 0.0001 ∧
      ∀ᶠ q in cofinite, Cleared R E N B q ((ρ : ℝ) * logp q) := by
  have small : len ((E.eval B (w R)).fiber.dcomap N) <
      0.001002 * (E.slot B (w R)).rank := by
    refine (t.bound hf).trans_lt ?_
    rw [h.slot_rank]
    exact mul_lt_mul_of_pos_right (by cash) (mul_pos pos B.m_pos)
  obtain ⟨c,hc⟩ := preimage_small _ (E.slot B _).good_bot t.clear.dgood small
  obtain ⟨ρ,hρ,hρ',cross⟩ := exists_cross_rate B
  refine ⟨ρ,hρ,hρ',?_⟩
  have val : Tendsto (fun q : Nat.Primes => q.val) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite
  have lim : Tendsto (fun q => (ρ : ℝ) * logp q) cofinite atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp val)).const_mul_atTop
      (by exact_mod_cast hρ)
  filter_upwards [lim.eventually (eventually_ge_atTop c)] with q hq
  exact ⟨⟨by simp [high], high_lt _ _, cross q⟩, hc _ hq⟩

end OAI.NumberTheory.BSD.C14.Second
