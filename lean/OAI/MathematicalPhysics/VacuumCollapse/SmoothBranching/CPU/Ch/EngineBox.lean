module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChEngineDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# The chain engine: hypotheses and phase-space strings

For long logarithmic-time products (`Ch`), the engine works on **one window**.
Its hypotheses are local in the short time step. The sharp hypothesis additionally
looks at products of *matrices*, not kernels, along strings of limited duration.

`Engine` is an external (scale) assertion about the single symbol on this window;
`Sharp` is an optional additional hypothesis. The strings themselves
(`Walk`, `WalkOK`) are internal, with an explicit per-step tolerance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix FilterAll

open Bichar Ultra Param
open scoped FastInstances FastInstances.Normed
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

/-! ### Time grid geometry -/

/-- Engine window. `top` bounds frequency exponents. -/
structure Studio where
  lo : ℝ
  hi : ℝ
  step : ℝ
  top : ℝ

def Studio.Slot (C : Studio) (s t : ℝ) : Prop :=
  C.lo ≤ s ∧ s ≤ t ∧ t ≤ C.hi ∧ t-s ≤ C.step

structure Studio.Valid [Scale] (C : Hy Studio) : Prop where
  ok : Scale.Ok
  near : NearTime C.lo C.hi
  small : Lim C.step
  std_top : Std YY C.top
  one_le : Ev (1 ≤ C.top)

namespace Studio.Valid

variable [Scale] {C : Hy Studio} (h : Valid C) {s t : Hy ℝ}
include h

theorem near_of (hs : Ev (s ∈ Set.Icc C.lo C.hi)) : NearTime C.lo s :=
  Budget.Bound.trans (.of_le (hs.mono fun h => sub_nonneg.mpr h.1)
    (hs.mono fun h => sub_le_sub_right h.2 _)) h.near

theorem near_start (hw : Ev (C.Slot s t)) : NearTime C.lo s :=
  h.near_of (hw.mono fun h => ⟨h.1, h.2.1.trans h.2.2.1⟩)

theorem near_stop (hw : Ev (C.Slot s t)) : NearTime C.lo t :=
  h.near_of (hw.mono fun h => ⟨h.1.trans h.2.1, h.2.2.1⟩)

theorem short (hw : Ev (C.Slot s t)) : Lim (t-s) :=
  Budget.Bound.trans (.of_le (hw.mono fun h => sub_nonneg.mpr h.2.1)
    (hw.mono fun h => h.2.2.2)) h.small

end Studio.Valid

namespace Grid

def Fits (G : Grid) (C : Studio) : Prop :=
  G.lo < G.hi ∧ ∀ i ∈ G.steps, C.Slot (G.time i) (G.time (i+1))

/-- A nonempty consecutive subchain. -/
def Piece (G : Grid) (i j : ℕ) : Prop :=
  G.lo ≤ i ∧ i < j ∧ j ≤ G.hi

/-- No clustering of unboundedly many steps per unit time. -/
def Sparse (G : Hy Grid) : Prop :=
  ∀ i j : Hy ℕ, Ev (G.lo ≤ i ∧ i ≤ j ∧ j ≤ G.hi) →
    ↑(j-i) ≲[Budget.level YY] G.time j - G.time i + 1

structure Good (G : Hy Grid) (C : Hy Studio) : Prop where
  fits : Ev (G.Fits C)
  sparse : Sparse G

namespace Fits

variable {G : Grid} {C : Studio} (h : G.Fits C) {i j : ℕ}
include h

theorem lo_mem : G.lo ∈ G.steps := G.mem_steps.mpr ⟨le_rfl, h.1⟩

theorem last_mem : G.hi-1 ∈ G.steps := G.mem_steps.mpr (by have := h.1; omega)

theorem mono (hi : G.lo ≤ i) (hle : i ≤ j) (hj : j ≤ G.hi) : G.time i ≤ G.time j := by
  induction j, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (ih (by omega)).trans (h.2 j (G.mem_steps.mpr ⟨hi.trans hij, hj⟩)).2.1

theorem start_le_stop : G.start ≤ G.stop := h.mono le_rfl h.1.le le_rfl

theorem lo_le : C.lo ≤ G.start := (h.2 _ h.lo_mem).1

theorem le_hi : G.stop ≤ C.hi := by
  have he := (h.2 _ h.last_mem).2.2.1
  rwa [show G.hi-1+1 = G.hi by have := h.1; omega] at he

theorem span_nonneg : 0 ≤ G.span := sub_nonneg.mpr h.start_le_stop

theorem span_le : G.span ≤ C.hi - C.lo := sub_le_sub h.le_hi h.lo_le

theorem time_mem (hi : G.lo ≤ i) (he : i ≤ G.hi) : G.time i ∈ Set.Icc C.lo C.hi :=
  ⟨h.lo_le.trans (h.mono le_rfl hi he), (h.mono hi he le_rfl).trans h.le_hi⟩

theorem sub (hp : G.Piece i j) : (G.sub i j).Fits C :=
  ⟨hp.2.1, fun k hk => h.2 k (G.sub_steps_mono _ _ hp.1 hp.2.2 hk)⟩

theorem span_sub (hp : G.Piece i j) : (G.sub i j).span ≤ G.span :=
  sub_le_sub (h.mono (hp.1.trans hp.2.1.le) hp.2.2 le_rfl)
    (h.mono le_rfl hp.1 (hp.2.1.le.trans hp.2.2))

theorem time_bound (hi : G.lo ≤ i) (hle : i ≤ j) (hj : j ≤ G.hi) :
    G.time j - G.time i ≤ ↑(j-i) * C.step := by
  induction j, hle using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hw := (h.2 j (G.mem_steps.mpr ⟨hi.trans hij, hj⟩)).2.2.2
    rw [Nat.succ_sub hij, Nat.cast_succ, add_mul, one_mul]
    calc
      _ = (G.time j - G.time i) + (G.time (j+1) - G.time j) := by
        rw [add_comm (_ - _), sub_add_sub_cancel]
      _ ≤ _ := add_le_add (ih (by omega)) hw

theorem span_bound : G.span ≤ ↑(G.hi-G.lo) * C.step :=
  h.time_bound le_rfl h.1.le le_rfl

end Fits

namespace Good

variable {G : Hy Grid} {C : Hy Studio} (h : Good G C) {i j : Hy ℕ}
include h

theorem lt : Ev (G.lo < G.hi) := h.fits.mono (·.1)

theorem slot (hi : Ev (i ∈ G.steps)) : Ev (C.Slot (G.time i) (G.time (i+1))) :=
  filter_all _ => (¡h.fits).2 i ¡hi

theorem span_nonneg : Ev (0 ≤ G.span) := h.fits.mono Fits.span_nonneg

theorem sub (hp : Ev (G.Piece i j)) : Good (G.sub i j) C where
  fits := filter_all _ => (¡h.fits).sub ¡hp
  sparse k l hk := h.sparse k l (filter_all _ =>
    ⟨(¡hp).1.trans (¡hk).1, (¡hk).2.1, (¡hk).2.2.trans (¡hp).2.2⟩)

theorem steps_bound : ↑(G.hi-G.lo) ≲[Budget.level YY] G.span + 1 :=
  h.sparse _ _ (h.lt.mono fun h => ⟨le_rfl, h.le, le_rfl⟩)

variable [Scale]

theorem span_bound (hv : Studio.Valid C) : G.span ≲[Budget.level YY] L :=
  Budget.Bound.trans (.of_le h.span_nonneg (h.fits.mono Fits.span_le)) hv.near

theorem length_bound (hv : Studio.Valid C) : ↑(G.hi-G.lo) ≲[Budget.level YY] L :=
  h.steps_bound.trans ((h.span_bound hv).add hv.ok.one_strict_L.bound)

theorem short_iff (hv : Studio.Valid C) : Lim G.span ↔ Lim ↑(G.hi-G.lo) :=
  ⟨fun hs => h.steps_bound.trans (Budget.Bound.add hs .rfl), fun hs =>
    Budget.Bound.trans (.of_le h.span_nonneg (h.fits.mono Fits.span_bound))
      (Budget.Bound.mul_right hs hv.small)⟩

end Good

/-- Replacing endpoints preserves spacing if the new grid fits; the
old endpoints need not be valid. -/
theorem Sparse.good_ends {G : Hy Grid} {C : Hy Studio} (h : Sparse G)
    {s t : Hy ℝ} (hw : Ev ((G.ends s t).Fits C)) : Good (G.ends s t) C := by
  refine ⟨hw, fun i j hij => ?_⟩
  let H : Hy Grid := G.ends s t
  change ↑(j-i) ≲[Budget.level YY] H.time j - H.time i + 1
  change Ev (G.lo ≤ i ∧ i ≤ j ∧ j ≤ G.hi) at hij
  have hlo : 1 ≲[Budget.level YY] H.time j - H.time i + 1 := by
    refine .of_le (.of_forall zero_le_one) ?_
    filter_upwards [hw, hij] with r hw hij
    exact le_add_of_nonneg_left (sub_nonneg.mpr (hw.mono hij.1 hij.2.1 hij.2.2))
  by_cases he : Ev (i+1 < j)
  · have hsm : Ev (G.lo < i+1 ∧ i+1 ≤ j-1 ∧ j-1 < G.hi) := by
      filter_upwards [hij, he] with _ hij he
      omega
    have hc := h (i+1) (j-1) (hsm.mono fun h => ⟨h.1.le, h.2.1, h.2.2.le⟩)
    have hb : G.time (j-1) - G.time (i+1) + 1
        ≲[Budget.level YY] H.time j - H.time i + 1 := by
      apply Budget.Bound.of_abs_le
      filter_upwards [hw, hsm, hij] with r hw hsm hij
      have htime (k : ℕ) (hl : G.lo < k) (hh : k < G.hi) : G.time k = H.time k := by
        unfold H
        rw [ends_time, ite_eq_right hl.ne', ite_eq_right hh.ne]
      rw [htime (j-1) (by omega) (by omega), htime (i+1) (by omega) (by omega)]
      have hpos : 0 ≤ H.time (j-1) - H.time (i+1) :=
        sub_nonneg.mpr (hw.mono hsm.1.le hsm.2.1 hsm.2.2.le)
      rw [abs_of_nonneg (add_nonneg hpos zero_le_one)]
      exact le_trans (add_le_add (sub_le_sub
        (hw.mono (hsm.1.le.trans hsm.2.1) (Nat.sub_le ..) hij.2.2)
        (hw.mono hij.1 (Nat.le_succ _) (hsm.2.1.trans hsm.2.2.le))) le_rfl)
        (le_abs_self _)
    refine Budget.Bound.trans ?_ ((hc.trans hb).add ((Budget.Bound.const 2).trans hlo))
    refine .of_ev_eq ?_
    filter_upwards [he] with _ he
    exact_mod_cast (show j-i = j-1-(i+1)+2 by omega)
  · refine Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _)) ?_) hlo
    filter_upwards [ev_not.mpr he] with _ he
    exact_mod_cast (show j-i ≤ 1 by omega)

theorem good_short {G : Hy Grid} {C : Hy Studio}
    (h : Ev (G.Fits C)) (hl : Lim ↑(G.hi-G.lo)) : Good G C := by
  refine ⟨h, fun i j hij => ?_⟩
  refine Budget.Bound.trans (Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _)) ?_)
    hl) (.of_le (.of_forall zero_le_one) ?_)
  · filter_upwards [hij] with _ hij
    exact Nat.cast_le.mpr (by omega)
  · exact filter_all _ => le_add_of_nonneg_left (sub_nonneg.mpr
      ((¡h).mono (¡hij).1 (¡hij).2.1 (¡hij).2.2))

theorem continuous_ends_time (G : Grid) (i : ℕ) :
    Continuous (fun z : ℝ × ℝ => (G.ends z.1 z.2).time i) := by
  simp only [ends_time]
  split_ifs
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_const

theorem closed_fits (G : Grid) (C : Studio) :
    IsClosed {z : ℝ × ℝ | (G.ends z.1 z.2).Fits C} := by
  simp only [Fits, ends_lo, ends_hi, ends_steps, Studio.Slot, Set.ofPred_and,
    Set.ofPred_forall]
  have hc : IsClosed {_z : ℝ × ℝ | G.lo < G.hi} := by
    by_cases h : G.lo < G.hi <;> simp [h]
  refine hc.inter (isClosed_iInter fun i => isClosed_iInter fun _ => ?_)
  have ha := G.continuous_ends_time i
  have hb := G.continuous_ends_time (i+1)
  exact (isClosed_le continuous_const ha).inter ((isClosed_le ha hb).inter
    ((isClosed_le hb continuous_const).inter (isClosed_le (hb.sub ha) continuous_const)))

end Grid

/-! ### Frequency band -/

namespace Studio
open scoped Ultra.Grow

variable [Scale]

structure Range (C : Hy Studio) (K e : Hy ℝ) : Prop where
  freq : Freq K e
  pos : Ev (0 < K)
  lo : Ev (b / 10 ≤ e)
  hi : Ev (e ≤ C.top)

namespace Range

variable {C : Hy Studio} {K e : Hy ℝ} (h : Range C K e)
include h

theorem std : Std YY e := h.freq.1
theorem epos : Ev (0 < e) := h.lo.mono fun h => lt_of_lt_of_le (by unfold b; positivity) h

theorem huge (hok : Scale.Ok) : 1 ≺[sub] K := by
  have hp := hok.strict_rpow h.std h.epos
  have hf := h.freq.2
  simp only [Real.norm_eq_abs] at hf
  ugrow [hp, hf, hok.pos]

theorem scale (hok : Scale.Ok) : K ≐[sub] hh ^ (-e) := by
  have hf := h.freq.2
  simp only [Real.norm_eq_abs] at hf
  ugrow [hf, h.huge hok]

theorem of_same (hok : Scale.Ok) {q : Hy ℝ} (hq : Ev (0 < q)) (hs : q ≐[sub] K) :
    Range C q e := by
  refine ⟨⟨h.std, ?_⟩, hq, h.lo, h.hi⟩
  simp only [Real.norm_eq_abs]
  ugrow [hs, h.huge hok, h.scale hok]

theorem moderate (hok : Scale.Ok) : K ≐[powb] 1 := by
  ugrow [h.scale hok, hok.powb_rpow (h.std.map (-·)), sub_le_powb]

theorem upper (hok : Scale.Ok) : K ≲[sub] hh ^ (-C.top) :=
  (h.scale hok).1.trans (hok.rpow_le (h.hi.mono neg_le_neg))

end Range

/-- A test point in short-time, compact-space, normalised-frequency coordinates.
`u` represents frequency `K • u`. -/
structure Test (C : Hy Studio) (K e s t : Hy ℝ) (x u : Hy (V 3)) : Prop where
  rng : Range C K e
  slot : Ev (C.Slot s t)
  space : Ev (‖x‖ ≤ 1)
  norm : ‖u‖ ≐[Budget.level YY] 1

namespace Test

variable {C : Hy Studio} {K e s t : Hy ℝ} {x u : Hy (V 3)}
  (h : Test C K e s t x u)
include h

theorem norm_freq : ‖K • u‖ ≐[Budget.level YY] K := by
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [h.norm]

theorem range (hok : Scale.Ok) : Range C ‖K • u‖ e :=
  h.rng.of_same hok (by ugrow [h.norm_freq, h.rng.pos])
    ⟨h.norm_freq.1.mono level_le_sub, h.norm_freq.2.mono level_le_sub⟩

end Test
end Studio

/-! ### Generating relations -/

abbrev Args := ℝ × ℝ × V 3 × V 3

/-- Pull back a symbol to normalised coordinates. -/
def onScale {E : Type} (K : ℝ) (f : ℝ → ℝ → V 3 → V 3 → E) : Args → E :=
  fun z => f z.1 z.2.1 z.2.2.1 (K • z.2.2.2)

def phScale (K : ℝ) (S : Band) : Args → ℝ :=
  fun z => onScale K S z / K

namespace Band

variable (S : Band) (s t : ℝ) (x k : V 3)

/-- Input position. -/
def y : V 3 :=
  fun j => pd j (S s t x) k

/-- Output momentum. -/
def p : V 3 :=
  fun j => pd j (fun z => S s t z k) x

def J : ℝ :=
  Real.sqrt |(fderiv ℝ (fun z => S.y s t z k) x).det|

end Band

structure Band.Generates (S : Band) (g : Met) (s t : ℝ) (x k : V 3) : Prop where
  arrival : ray g s (S.y s t x k, k) t = (x, S.p s t x k)
  start : deriv (fun u => S u t x k) s = -cov g s (S.y s t x k, k) 0
  stop : deriv (fun v => S s v x k) t = cov g t (x, S.p s t x k) 0

/-! ### Strings -/

/-- A step may pass this phase point. -/
structure Sym.Gate (F : Sym) (m : Band) (imp : Bool) (s t : ℝ) (x k : V 3) : Prop where
  amp : F.a imp s t x k ≠ 0
  mask : m s t x k ≠ 0
  aperture : F.χ x ≠ 0

/-- Input states indexed by step. -/
abbrev Walk := ℕ → Phase

def Walk.arrival (r : Walk) (g : Met) (G : Grid) (i : ℕ) : Phase :=
  ray g (G.time i) (r i) (G.time (i+1))

def Walk.first (r : Walk) (G : Grid) : Phase := r G.lo

def Walk.last (r : Walk) (g : Met) (G : Grid) : Phase :=
  r.arrival g G (G.hi-1)

/-- A string of exact short rays through the amplitudes, with permitted
phase-space jumps between consecutive steps. -/
structure Spun (R : ℝ) (g : Met) (F : Sym) (M : Masks) (imp : Bool)
    (G : Grid) (r : Walk) : Prop where
  gate : ∀ i ∈ G.steps, F.Gate (M i) (G.pulse imp i) (G.time i) (G.time (i+1))
    (r.arrival g G i).1 (r i).2
  pos : ∀ i ∈ G.steps, (r i).1 =
    F.S.y (G.time i) (G.time (i+1)) (r.arrival g G i).1 (r i).2
  mom : ∀ i ∈ G.steps, (r.arrival g G i).2 =
    F.S.p (G.time i) (G.time (i+1)) (r.arrival g G i).1 (r i).2
  gap : ∀ i ∈ G.steps, i+1 < G.hi →
    phaseErr ‖(r i).2‖ (r.arrival g G i) (r (i+1)) ≤ ‖(r i).2‖ ^ (-R)

/-- The tolerance delivered to applications. -/
abbrev WalkOK := Spun 0.45

namespace Spun

variable {R : ℝ} {g : Met} {F : Sym} {M : Masks} {imp : Bool}
  {G : Grid} {r : Walk} (h : Spun R g F M imp G r)
include h

theorem change_mask (N : Masks) (hN : ∀ i ∈ G.steps,
    N i (G.time i) (G.time (i+1)) (r.arrival g G i).1 (r i).2 ≠ 0) :
    Spun R g F N imp G r :=
  ⟨fun i hi => ⟨(h.gate i hi).amp, hN i hi, (h.gate i hi).aperture⟩, h.pos, h.mom, h.gap⟩

theorem one : Spun R g F 1 imp G r :=
  h.change_mask _ (fun _ _ => one_ne_zero)

theorem sub {i j : ℕ} (hp : G.Piece i j) :
    Spun R g F M (G.pulse imp i) (G.sub i j) r := by
  have hs := G.sub_steps_mono _ _ hp.1 hp.2.2
  refine ⟨fun k hk => ?_, fun k hk => h.pos k (hs hk), fun k hk => h.mom k (hs hk),
    fun k hk hlt => h.gap k (hs hk) (hlt.trans_le hp.2.2)⟩
  rw [G.sub_pulse imp _ _ hp.1 hk]
  exact h.gate k (hs hk)

end Spun

/-! ### Ordered products -/

section
variable {A : Type} [Monoid A]

/-- Product over the steps, first step on the right. Empty product = 1. -/
def liftProd (f : ℕ → A) (lo : ℕ) : ℕ → A
  | 0 => 1
  | j+1 => if lo ≤ j then f j * liftProd f lo j else 1

variable (f : ℕ → A)

theorem liftProd_last {i j : ℕ} (h : i ≤ j) :
    liftProd f i (j+1) = f j * liftProd f i j := by rw [liftProd, ite_eq_left h]

theorem liftProd_empty {i j : ℕ} (h : j ≤ i) : liftProd f i j = 1 := by
  cases j with
  | zero => rw [liftProd]
  | succ j => rw [liftProd, ite_eq_right (by omega)]

@[simp] theorem liftProd_self (i : ℕ) : liftProd f i i = 1 := liftProd_empty _ le_rfl

theorem liftProd_join {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) :
    liftProd f i k = liftProd f j k * liftProd f i j := by
  induction k, g using Nat.le_induction with
  | base => rw [liftProd_self, one_mul]
  | succ k g ih => rw [liftProd_last f (h.trans g), liftProd_last f g, ih, mul_assoc]

theorem liftProd_congr (f' : ℕ → A) (i j : ℕ)
    (h : ∀ k ∈ Finset.Ico i j, f k = f' k) :
    liftProd f i j = liftProd f' i j := by
  induction j with
  | zero => rw [liftProd, liftProd]
  | succ j ih =>
    rw [liftProd, liftProd]
    split
    · rw [h j (by simp; omega), ih]
      exact fun k hk => h k (by simp only [Finset.mem_Ico] at *; omega)
    · rfl

end

def Sym.factor (F : Sym) (imp : Bool) (s t : ℝ) (x k : V 3) : Mtx :=
  (F.S.J s t x k)⁻¹ • F.a imp s t x k

namespace Walk

variable (r : Walk) (g : Met) (F : Sym) (imp : Bool) (G : Grid)

def factor (i : ℕ) : Mtx :=
  F.factor (G.pulse imp i) (G.time i) (G.time (i+1)) (r.arrival g G i).1 (r i).2

def prod : Mtx :=
  liftProd (r.factor g F imp G) G.lo G.hi

theorem prod_sub {i j : ℕ} (hp : G.Piece i j) :
    r.prod g F (G.pulse imp i) (G.sub i j) = liftProd (r.factor g F imp G) i j := by
  refine liftProd_congr _ _ i j (fun k hk => ?_)
  rw [factor, G.sub_pulse imp i j hp.1 hk]
  rfl

end Walk

/-! ### Masks -/

variable [Scale]

namespace Band

/-- Absolute-value restriction on the tested region. -/
def Bounded (C : Hy Studio) (m : Hy Band) : Prop :=
  ∀ ⦃K e s t : Hy ℝ⦄ ⦃x u : Hy (V 3)⦄, Studio.Test C K e s t x u →
    Ev (|m s t x (K • u)| ≤ 1)

/-- Allowed differentiation fee `p` relative to frequency. -/
structure MaskAt (p : Hy ℝ) (C : Hy Studio) (m : Hy Band) : Prop where
  bounded : Bounded C m
  typed {K e s t : Hy ℝ} {x u : Hy (V 3)} : Studio.Test C K e s t x u →
    Typed (p*e) 0 (onScale K m) (s,t,x,u)

/-- Admissible real mask: bounded with fee `0.41`. -/
abbrev Mask := MaskAt 0.41

end Band

def AllowsAt (p : Hy ℝ) (C : Hy Studio) (M : Hy Masks) (G : Hy Grid) : Prop :=
  ∀ i : Hy ℕ, Ev (i ∈ G.steps) → Band.MaskAt p C (M i)

abbrev Allows := AllowsAt 0.41

namespace Band.MaskAt

variable {p q : Hy ℝ} {C : Hy Studio} {m n : Hy Band} (h : MaskAt p C m)
include h

theorem congr (he : Ev (m = n)) : MaskAt p C n := by
  constructor
  · intro _ _ _ _ _ _ ht
    filter_upwards [he, h.bounded ht] with _ he hb
    rwa [← he]
  · intro _ _ _ _ _ _ ht k hk
    obtain ⟨hc, hd⟩ := h.typed ht k hk
    refine ⟨?_, fun j hj => ?_⟩
    · filter_upwards [he, hc] with _ he hc
      rwa [← he]
    · refine Budget.Bound.trans (.of_ev_eq ?_) (hd j hj)
      filter_upwards [he] with _ he
      rw [he]

theorem mono (hok : Scale.Ok) (hle : Ev (p ≤ q)) : MaskAt q C m := by
  refine ⟨h.bounded, ?_⟩
  intro K e s t x u ht k hk
  obtain ⟨hc, hd⟩ := h.typed ht k hk
  refine ⟨hc, fun j hj => (hd j hj).trans (hok.rpow_le ?_)⟩
  filter_upwards [hle, ht.rng.epos] with _ hle he
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hle he.le) (Nat.cast_nonneg j)) _

end Band.MaskAt

theorem Band.MaskAt.const {p : Hy ℝ} {C : Hy Studio}
    (c : Hy ℝ) (hc : Ev (|c| ≤ 1)) :
    Band.MaskAt p C (fun _ _ _ _ => c) := by
  refine ⟨fun _ _ _ _ _ _ _ => hc, ?_⟩
  intro K e s t x u _ k _
  change Jet k (p*e) 0 (fun _ => c) (s,t,x,u)
  refine ⟨.of_forall contDiffAt_const, fun j _ => ?_⟩
  refine .of_abs_le ?_
  filter_upwards [hc] with _ hc
  by_cases hz : j = 0
  · rw [hz, norm_iteratedFDeriv_zero, abs_norm, Real.norm_eq_abs, Nat.cast_zero,
      zero_mul, sub_self, Real.rpow_zero, abs_one]
    exact hc
  · rw [iteratedFDeriv_const_of_ne hz, Pi.zero_apply, norm_zero, abs_zero]
    exact abs_nonneg _

theorem Band.MaskAt.one {p : Hy ℝ} {C : Hy Studio} : Band.MaskAt p C 1 :=
  Band.MaskAt.const 1 (.of_forall abs_one.le)

namespace AllowsAt

variable {p q : Hy ℝ} {C : Hy Studio} {G : Hy Grid} {M N : Hy Masks}

theorem one : AllowsAt p C 1 G := fun _ _ => Band.MaskAt.one

variable (h : AllowsAt p C M G)
include h

theorem mono (hok : Scale.Ok) (hle : Ev (p ≤ q)) : AllowsAt q C M G :=
  fun i hi => (h i hi).mono hok hle

theorem ends (s t : Hy ℝ) : AllowsAt p C M (G.ends s t) := h

theorem sub {i j : Hy ℕ} (hp : Ev (G.Piece i j)) : AllowsAt p C M (G.sub i j) :=
  fun k hk => h k (filter_all _ => G.sub_steps_mono _ _ (¡hp).1 (¡hp).2.2 ¡hk)

theorem congr (he : Ev (∀ i ∈ G.steps, M i = N i)) : AllowsAt p C N G :=
  fun i hi => (h i hi).congr (filter_all _ => (¡he) i ¡hi)

theorem put (i : Hy ℕ) {m : Hy Band} (hm : Band.MaskAt p C m) :
    AllowsAt p C (M.put i m) G := by
  intro j hj
  by_cases e : Ev (j = i)
  · refine hm.congr ?_
    filter_upwards [e] with _ e
    rw [e, Masks.put_eq]
  · exact (h j hj).congr ((ev_not.mpr e).mono fun e => (M.put_ne _ _ e).symm)

theorem splice (hN : AllowsAt p C N G) (i : Hy ℕ) : AllowsAt p C (M.splice N i) G := by
  intro j hj
  by_cases e : Ev (j < i)
  · exact (h j hj).congr (e.mono fun e => (ite_eq_left e).symm)
  · exact (hN j hj).congr ((ev_not.mpr e).mono fun e => (ite_eq_right e).symm)

end AllowsAt

/-! ### Engine hypotheses -/

/-- The short-time estimates at one test point. -/
structure Tested (g : Hy Met) (F : Hy Sym)
    (K e s t : Hy ℝ) (x u : Hy (V 3)) : Prop where
  phase : Typed (0.001 * e) 0 (phScale K F.S) (s,t,x,u)
  low : Lim (jnorm 3 (phScale K F.S) (s,t,x,u))
  amp (imp : Hy Bool) : Typed (0.01 * e) 0 (onScale K (F.a imp)) (s,t,x,u)
  bounded (imp : Hy Bool) : Lim ‖F.a imp s t x (K • u)‖
  generates : Ev (F.S.Generates g s t x (K • u))
  jac : F.S.J s t x (K • u) ≐[Budget.level YY] 1

/-- All-symbol short-time hypotheses on one engine window. -/
structure Engine (C : Hy Studio) (g : Hy Met) (F : Hy Sym) : Prop where
  valid : Studio.Valid C
  medium : Medium C.lo g
  χ_bound : Ev (∀ x, |F.χ x| ≤ 1)
  χ_supp : Ev (∀ x, F.χ x ≠ 0 → ‖x‖ ≤ 0.5)
  χ_typed (x : Hy (V 3)) : Typed 0 0 F.χ x
  band {imp : Hy Bool} {s t : Hy ℝ} {x k : Hy (V 3)} :
    Ev (F.a imp s t x k ≠ 0) → ∃ e : Hy ℝ, Studio.Range C ‖k‖ e
  test {K e s t : Hy ℝ} {x u : Hy (V 3)} :
    Studio.Test C K e s t x u → Tested g F K e s t x u

namespace Engine

variable {C : Hy Studio} {g : Hy Met} {F : Hy Sym} (h : Engine C g F)
include h

theorem ok : Scale.Ok := h.valid.ok

theorem walk_band {R : Hy ℝ} {M : Hy Masks} {imp : Hy Bool} {G : Hy Grid}
    {r : Hy Walk} (hw : Ev (Spun R g F M imp G r)) {i : Hy ℕ} (hi : Ev (i ∈ G.steps)) :
    ∃ e : Hy ℝ, Studio.Range C ‖(r i).2‖ e :=
  h.band (imp := G.pulse imp i) (s := G.time i) (t := G.time (i+1))
    (x := (r.arrival g G i).1)
    (filter_all _ => ((¡hw).gate i ¡hi).amp)

end Engine

/-- The matrix budget `B` works uniformly for subgrids of limited span. -/
def BlockBound (g : Hy Met) (F : Hy Sym) (rate : Hy ℝ) (G : Hy Grid) (B : Hy ℝ) : Prop :=
  ∀ i j : Hy ℕ, Ev (G.Piece i j) → Lim (G.sub i j).span →
    ∀ (imp : Hy Bool) (r : Hy Walk), Ev (WalkOK g F 1 imp (G.sub i j) r) →
      Ev (‖r.prod g F imp (G.sub i j)‖ ≤ B * Real.exp (rate * (G.sub i j).span))

/-- Optional additional hypothesis for sharp chain costs. -/
structure Sharp (C : Hy Studio) (g : Hy Met) (F : Hy Sym) (rate : Hy ℝ) : Prop where
  std : Std YY rate
  pos : Ev (0 < rate)
  bound (G : Hy Grid) : Grid.Good G C →
    ∃ B : Hy ℝ, Lim B ∧ Ev (0 < B) ∧ BlockBound g F rate G B

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch
