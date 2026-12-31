module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# FEAS and growth estimates

Two interfaces:

1. The growth budget `P.poly` associated to a plan. Connection of
   `Modest`, `Neglig` and `Comp` to pointwise asymptotics.
2. `[CPU.Session]`, the scales used in applications (CPU and station
   verification). There are two precisions:
   low (Reader level), high (YY level). The I/O model is common. With a
   session, at each point we have a scale (CPU wavelength model).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Ultra.Grow

section
namespace Feas
open scoped FilterAll

open Ultra

/-- The moderate growth budget. -/
abbrev Plan.poly (P : Plan) [Point] : Budget :=
  Budget.poly P.k P.base

variable {M : Model} {P : Plan} {U W : Work}

/-! ## Scales -/

theorem across_iff {p : Var Prop} : Across p ↔ ∀ [Point], Ev p :=
  ev_forall'

alias ⟨Across.ev, Across.of⟩ := across_iff

namespace Model
variable (M) [Point]

theorem huge_index : Huge M.stage M.index :=
  huge_natCast_iff.mpr (not_std_iff.mpr fun _ h => Across.ev (M.late _ h))

theorem huge_base : Huge M.stage M.base :=
  huge_natCast_iff.mpr (not_std_iff.mpr fun _ h => (M.lt_base h).ev)

theorem huge_D : Huge M.stage M.D :=
  M.huge_base.mono (.of_forall (Nat.cast_le.mpr Nat.lt_two_pow_self.le))

end Model

namespace Plan
variable (P) [Point]

theorem huge : Huge P.k P.base :=
  P.huge_base.of_level P.early.le

theorem powers : P.poly.StdPowers P.k :=
  Budget.poly_powers ..

theorem stage_le_poly : Budget.level P.stage ≤ P.poly :=
  (Budget.level_le_subpow P.stage P.base).trans
    ((P.huge_base.subpow_anti P.early.le).trans (Budget.subpow_le_poly ..))

theorem same_base : ↑P.base ≐[P.poly] 1 :=
  P.huge.same_poly

theorem same_pow {m : Hy ℕ} (hm : Std P.k m) :
    (P.base : ℝ) ^ m ≐[P.poly] 1 := by
  simpa only [Real.rpow_natCast] using P.huge.same_poly_rpow (hm.map Nat.cast)

theorem same_index : ↑P.index ≐[P.poly] 1 := by
  have : Ev ((P.index : ℝ) ≤ P.base) := .of_forall (Nat.cast_le.mpr Nat.lt_two_pow_self.le)
  ugrow [this, P.huge_index.one_lt, P.same_base]

variable {x : Hy ℝ}

theorem bound_one :
    x ≲[P.poly] 1 ↔ ∃ m : Hy ℕ, Std P.k m ∧ Ev (|x| ≤ (P.base : ℝ) ^ m) := by
  rw [Budget.bound_one, P.huge.poly_ok_iff]
  constructor
  · rintro ⟨d, hd, he⟩
    refine ⟨⌈d⌉₊, hd.map _, ?_⟩
    exact filter_all _ => (¡he).trans (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ¡P.one_le_base (Nat.le_ceil _))
  · rintro ⟨m, hm, he⟩
    exact ⟨m, hm.map _, filter_all _ => by simpa only [Real.rpow_natCast] using ¡he⟩

theorem strict_one :
    x ≺[P.poly] 1 ↔ ∀ m : Hy ℕ, Std P.k m → Ev (|x| ≤ ((P.base : ℝ) ^ m)⁻¹) := by
  rw [P.huge.strict_poly_iff]
  constructor
  · intro h m hm
    filter_upwards [h m (hm.map _), P.huge.pos] with i e p
    rw [Real.rpow_natCast, abs_one] at e
    rw [inv_eq_one_div]
    exact (le_div_iff₀' (pow_pos p _)).mpr e.le
  · intro h d hd
    filter_upwards [h ⌈d + 1⌉₊ (hd.map (fun x => ⌈x + 1⌉₊)), P.huge.one_lt] with i e l
    rw [abs_one]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (Real.rpow_nonneg (by positivity) _)) ?_
    rw [← Real.rpow_natCast]
    rw [mul_inv_lt_iff₀ (Real.rpow_pos_of_pos (one_pos.trans l) _), one_mul]
    exact Real.rpow_lt_rpow_of_exponent_lt l ((lt_add_one d).trans_le (Nat.le_ceil _))

theorem strict_invD : (P.D : ℝ)⁻¹ ≺[P.poly] 1 := by
  exact P.strict_one.mpr fun m hm => filter_all _ => by
    have e : (P.base : ℝ) ^ m ≤ P.D := by
      exact_mod_cast (¡(P.base_pow_lt_D (hm.mono P.early.le))).le
    rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ (pow_pos ¡P.huge.pos _) e

theorem strict_D : 1 ≺[P.poly] P.D := by
  ugrow [P.strict_invD, P.huge_D.pos]

end Plan

/-! ## Estimates on every active row -/

variable {x : Var ℝ}

theorem modest_iff : Modest P W x ↔ ∀ [Point], Active W → x ≲[P.poly] 1 := by
  constructor
  · rintro ⟨m, hm, e⟩ _ a
    exact P.bound_one.mpr ⟨m, hm, e.ev a⟩
  · intro h
    let p : Hy (ℕ → ℕ → Prop) := fun m n =>
      letI : Query inferInstance := ⟨n⟩
      W.active → |x| ≤ (P.base : ℝ) ^ m
    obtain ⟨m, hm, e⟩ := std_uniformize (k := P.k) p
      (filter_all _ => by
        intro n a b hab h w
        let : Query inferInstance := ⟨n⟩
        exact (h w).trans (pow_le_pow_right₀ ¡P.one_le_base hab)) (by
          intro n
          let : Point := ⟨n⟩
          by_cases a : Active W
          · obtain ⟨m, hm, e⟩ := P.bound_one.mp (h a)
            exact ⟨m, hm, filter_all _ => fun _ => ¡e⟩
          exact ⟨0, .const _, ev_imp.mpr (a.elim)⟩)
    exact ⟨m, hm, filter_all _ => (¡e) row⟩

theorem neglig_iff : Neglig P W x ↔ ∀ [Point], Active W → x ≺[P.poly] 1 :=
  ⟨fun h _ a => P.strict_one.mpr fun _ hm => (h _ hm).ev a,
   fun g _ hm => .of fun a => (P.strict_one.mp (g a)) _ hm⟩

alias ⟨Modest.bound, Modest.of⟩ := modest_iff
alias ⟨Neglig.strict, Neglig.of⟩ := neglig_iff

theorem Neglig.modest (h : Neglig P W x) : Modest P W x :=
  .of fun a => (h.strict a).bound

theorem Comp.bound (h : Comp P W x) [Point] (a : Active W) :
    x ≲[P.poly] 1 :=
  h.modest.bound a

variable {y : Var ℝ}

theorem Comp.close_real (h : Comp P W x)
    (e : ∀ [Point], Active W → y - x ≺[P.poly] 1) :
    Comp P W y := by
  obtain ⟨z, hz, ne⟩ := h.approx
  refine comp_real.mpr ⟨.of fun a => ?_, z, hz, .of fun a => ?_⟩
  · ugrow [e a, h.bound a]
  · have : Ev (y - z = (y - x) + (x - z)) := .of_forall (sub_add_sub_cancel _ _ _).symm
    ugrow [e a, ne.strict a, this]

namespace Comp
variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E] {v w : Vars E}

theorem bound_norm (h : Comp P W v) [Point] (a : Active W) :
    ‖v‖ ≲[P.poly] 1 := by
  let i : [UIdx] → Option (Coords.Index E) := (CoordSpace.exists_bound v).choose
  have e : Ev (‖v‖ ≤ 2 * |coord0 v i|) := .of_forall (CoordSpace.exists_bound v).choose_spec
  ugrow [e, (h.coord i).bound a]

theorem modest_norm (h : Comp P W v) : Modest P W ‖v‖ :=
  .of h.bound_norm

/-- Insensitivity to negligible changes of output. -/
theorem close (h : Comp P W v)
    (e : ∀ [Point], Active W → ‖w - v‖ ≺[P.poly] 1) :
    Comp P W w :=
  of_coord fun i => (h.coord i).close_real fun a => by
    have : Ev (|coord0 w i - coord0 v i| ≤ ‖w - v‖) :=
      filter_all _ => (CoordSpace.coord0_sub w v i) ▸ CoordSpace.coord0_le (w - v) i
    ugrow [this, e a]

theorem tiny (e : ∀ [Point], Active W → ‖w‖ ≺[P.poly] 1) :
    Comp P W w :=
  Comp.zero.close fun a => by simpa only [sub_zero] using e a

end Comp

/-! ## Lowering precision -/

section
variable {k l : ℕ} {hk : k < M.stage} {hl : l < M.stage}

theorem Neglig.weaken (h : Neglig ⟨M, k, hk⟩ W x) (e : l ≤ k) :
    Neglig ⟨M, l, hl⟩ W x :=
  fun _ hm => h _ (hm.mono e)

theorem Computed.weaken (h : Computed ⟨M, k, hk⟩ W x) (e : l ≤ k)
    (m : Modest ⟨M, l, hl⟩ W x) :
    Computed ⟨M, l, hl⟩ W x :=
  let ⟨y, r, d⟩ := h.2
  ⟨m, y, r, d.weaken e⟩

theorem Comp.weaken {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]
    {v : Vars E} (h : Comp ⟨M, k, hk⟩ W v) (e : l ≤ k)
    (m : ∀ [Point], Active W → ‖v‖ ≲[Budget.poly l M.base] 1) :
    Comp ⟨M, l, hl⟩ W v :=
  fun i => (h i).weaken e (.of fun a => by
    have : Ev (|coord0 v i| ≤ ‖v‖) := .of_forall (CoordSpace.coord0_le v i)
    ugrow [this, m a])

end

/-! ## Full mode over a single problem scale -/

def Model.Full (M : Model) : Prop :=
  M.full = true ∧ ∃ i : Hy ℕ, Across (M.index = i)

end Feas
end

section
namespace CPU
open Ultra Param Feas

/-! ## Session, wave, precision -/

/-- Context for a calculation. A scale at each row, and a mode of
execution. The year-size parameter `Session.index` is chosen so that
the wavelength scale is like 2^(-256*index). -/
class Session where
  index : Var ℕ
  full : Bool
  late : ∀ c : Hy ℕ, Std TicketLvl c → Ev (∀ [Query inferInstance], c < index)
  wave : Var ℝ
  valid_wave : ∀ [Point],
    Ev (0 < wave) ∧
    wave ≐[Budget.level YY] (((2 ^ index : ℕ) : ℝ) ^ 256)⁻¹

variable [Session]

abbrev model : Model where
  stage := TicketLvl
  full := Session.full
  index := Session.index
  late := Session.late

/-- Every instance (row) of a calculation has a wavelength model. -/
instance (priority := low) sessionScale [Point] : Scale where
  hh := Session.wave

inductive Precision
  /-- Working precision in the execution. -/
  | low
  /-- Higher precision (for coherence, or internally in the execution
  of the station search). -/
  | high

abbrev Precision.level : Precision → ℕ
  | .low => ReaderLvl
  | .high => YY

omit [Session] in
theorem Precision.min (p : Precision) : ReaderLvl ≤ p.level := by cases p <;> decide

omit [Session] in
theorem Precision.max (p : Precision) : p.level ≤ YY := by cases p <;> decide

abbrev plan (p : Precision) : Plan where
  toModel := model
  k := p.level
  early := lt_of_le_of_lt p.max (by decide : YY < TicketLvl)

/-- The intended uses for a precision when assembling the calculation:
high only for coherence, i.e. in full mode over a single scale. -/
def Precision.Enabled (p : Precision) : Prop :=
  p = .high → model.Full

theorem Precision.low_enabled : low.Enabled := nofun

variable [Point]

theorem hh_session_pos : Ev (0 < hh) := Session.valid_wave.1

theorem hh_session : hh ≐[Budget.level YY] ((model.base : ℝ) ^ 256)⁻¹ :=
  Session.valid_wave.2

private theorem hh_session_inv :
    hh⁻¹ ≐[Budget.level YY] (model.base : ℝ) ^ 256 := by
  simpa only [Real.rpow_neg_one, inv_inv] using
    hh_session.rpow (Budget.level_powers YY) (.const (-1)) hh_session_pos
      (model.huge_base.pos.mono fun h => inv_pos.mpr (pow_pos h _))

private theorem budget_same (k : ℕ) (hk : k ≤ TicketLvl) :
    Huge k hh⁻¹ ∧ Budget.poly k hh⁻¹ = Budget.poly k model.base := by
  have h : Huge TicketLvl model.base := model.huge_base
  have e : Huge k ((model.base : ℝ) ^ 256) ∧
      Budget.poly k ((model.base : ℝ) ^ 256) = Budget.poly k model.base ∧
      Budget.subpow k ((model.base : ℝ) ^ 256) = Budget.subpow k model.base := by
    simpa only [Real.rpow_ofNat] using
      (h.of_level hk).scale_eq_rpow (.const 256) (.of_forall (by norm_num))
  have le : Budget.level YY ≤ Budget.subpow k ((model.base : ℝ) ^ 256) :=
    e.2.2.symm ▸ (Budget.level_mono YY_le_TicketLvl).trans
      ((Budget.level_le_subpow ..).trans (h.subpow_anti hk))
  obtain ⟨f, g, -⟩ := e.1.scale_eq_of_same (hh_session_pos.mono inv_pos.mpr)
    ⟨hh_session_inv.1.mono le, hh_session_inv.2.mono le⟩
  exact ⟨f, g.trans e.2.1⟩

theorem session_huge : Huge TicketLvl hh⁻¹ :=
  (budget_same _ le_rfl).1

theorem session_ok : Scale.Ok :=
  session_huge.of_level YY_le_TicketLvl

theorem session_ticket_le_sub : Budget.level TicketLvl ≤ sub :=
  (Budget.level_le_subpow ..).trans (session_huge.subpow_anti YY_le_TicketLvl)

namespace Precision
variable (p : Precision)

/-- `(plan p).poly` is the FEAS precision budget. Identify with a
wavelength budget. -/
theorem poly_eq : (plan p).poly = Budget.poly p.level hh⁻¹ :=
  (budget_same _ (p.max.trans YY_le_TicketLvl)).2.symm

theorem high_poly : (plan .high).poly = powb :=
  high.poly_eq

theorem sub_le : sub ≤ (plan p).poly := by
  rw [p.poly_eq]
  exact (session_ok.huge.subpow_anti p.max).trans (Budget.subpow_le_poly ..)

theorem le_powb : (plan p).poly ≤ powb := by
  rw [p.poly_eq]
  exact Budget.poly_mono p.max _

theorem hh_rpow {a : Hy ℝ} (ha : Std p.level a) :
    hh ^ a ≐[(plan p).poly] 1 := by
  rw [p.poly_eq]
  simpa only [Real.rpow_neg_eq_inv_rpow, inv_inv] using
    (session_ok.huge.of_level p.max).same_poly_rpow (ha.map (-·))

theorem hh_same : hh ≐[(plan p).poly] 1 := by
  simpa only [Real.rpow_one] using p.hh_rpow (.const 1)

variable {x : Hy ℝ}

/-- Moderate iff some cost at the precision level. -/
theorem moderate_iff :
    x ≲[(plan p).poly] 1 ↔ ∃ a : Hy ℝ, Std p.level a ∧ x ≲[sub] hh ^ a := by
  constructor
  · rw [p.poly_eq, Budget.bound_one, (session_ok.huge.of_level p.max).poly_ok_iff]
    rintro ⟨a, ha, h⟩
    have : Ev (|x| ≤ hh ^ (-a)) := by
      simpa only [Real.rpow_neg_eq_inv_rpow] using h
    exact ⟨-a, ha.map _, by ugrow [this]⟩
  · rintro ⟨a, ha, h⟩
    exact (h.mono p.sub_le).trans (p.hh_rpow ha).1

/-- Negligible iff every cost at the precision level. -/
theorem negligible_iff :
    x ≺[(plan p).poly] 1 ↔ ∀ a : Hy ℝ, Std p.level a → x ≲[sub] hh ^ a := by
  constructor
  · intro h a ha
    ugrow [h, p.sub_le, p.hh_rpow ha]
  · intro h
    rw [p.poly_eq, (session_ok.huge.of_level p.max).strict_poly_iff]
    intro a ha
    have s := h _ (ha.map (· + 1))
    suffices Ev (hh ^ (-a) * |x| < |(1 : ℝ)|) by
      simpa only [Real.rpow_neg_eq_inv_rpow] using this
    ugrow [s, session_ok.strict, hh_session_pos]

end Precision

end CPU
end

namespace Feas.Comp
open Ultra CPU

variable [Session] {W : Work}

/-- Lower the precision: only need moderate size at the lower level. -/
theorem demote {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]
    {v : Vars E} (h : Comp (plan .high) W v) (p : Precision)
    (m : ∀ [Point], Active W → ‖v‖ ≲[(plan p).poly] 1) :
    Comp (plan p) W v :=
  h.weaken p.max m

theorem demote_real {x : Var ℝ}
    (h : Comp (plan .high) W x) (p : Precision)
    (m : ∀ [Point], Active W → x ≲[(plan p).poly] 1) :
    Comp (plan p) W x :=
  comp_real.mpr ((comp_real.mp h).weaken p.max (.of m))

end Feas.Comp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
