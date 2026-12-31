module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep.Climb
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
public import Mathlib.Data.Set.Finite.List
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

/-!
# Commuted system

With a fixed energy through order J (packaged in a `Scene`), use weighted derivatives.
Commute through the PDE and prove the error estimate `Scene.residual` using one of two
triangularities (`τ_exchange` and `principal_exchange`, explaining the weights).
The time-derivative identities for weights are deferred to Current.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep

set_option autoImplicit false

open scoped Dominance Est

open Gauge
open scoped Accelerate EstAuto

variable {ι : Type} {D : Deep ι}

section
variable {t : ℋ ℝ} [Fintype ι]

/-! ## One fixed estimate -/

def words (k : ℕ) : Finset Word := (List.finite_length_le _ k).toFinset

@[simp] theorem mem_words {I : Word} {k : ℕ} : I ∈ words k ↔ I.length ≤ k := by
  simp [words]

/-- Parameters and hypotheses for an energy estimate through order J. -/
structure Scene (D : Deep ι) where
  J : ℕ
  ε : ℋ ℝ
  slack : D.Slack ε
  ok : D.Ok
  wave : D.Wave
  field : D.Field
  weak : D.Weak J

/-! ## Frame and weights -/

section Frame

omit [Fintype ι]
variable (D)

/-- Log derivative of frame scales. -/
def bend : X 4 := X.cons 0 (X.cons 0 fun i => D.rate i * D.b.κ)

@[simp] theorem bend_t : D.bend 0 = 0 := rfl
@[simp] theorem bend_z : D.bend 1 = 0 := rfl
@[simp] theorem bend_y (i) : D.bend (tr i) = D.rate i * D.b.κ := by
  simp [tr, bend, X.cons]

section
variable [Cur]

theorem s_exp (t) (a : Fin 4) : D.s t a = Real.exp (D.bend a * (t-D.c)) := by
  cases a using slots with
  | t | z => simp
  | y i =>
    rw [s_y, bend_y]
    unfold d depth
    rw [← Real.exp_mul]
    congr 1
    ring

/-- Log derivative for the letter weights (`Scene.letter`). -/
def pitch (t : ℝ) (a : Fin 4) : ℝ :=
  D.s t a * D.bend a / (D.s t a + |D.R * D.l|)

/-- Log derivative for a whole word. -/
def τ (I : Word) (t : ℝ) : ℝ := (I.map (D.pitch t)).sum

theorem τ_cons (a I t) : D.τ (a :: I) t = D.pitch t a + D.τ I t := rfl

end

theorem τ_dom (t : ℋ ℝ) (I : Word) : D.G.Dom (D.τ I t) 1 := by
  unfold τ
  refine Dom.list_sum _ fun a _ => ?_
  unfold pitch
  dominance only [D.sp t a]

end Frame

namespace Scene
open scoped EvRW
variable (S : Scene D)

theorem ep : Ev (0 < S.ε) := S.slack.pos

theorem gap : ¬ D.G.Dom (1 : ℋ ℝ) S.ε := S.slack.small

theorem rise (ht : D.Time t) : D.G.Dom (D.rise t) (S.ε ^ 1000) :=
  S.slack.rise S.ok ht

section Letter
variable [Cur]

/-- Weight per letter. On transverse slots ε²⁰⁰(s/R + l); written with absolute
value so `pitch` works even at slices where sign hypotheses might not hold. -/
def letter (t : ℝ) : X 4 :=
  X.cons (S.ε^300 / D.R) (X.cons (S.ε^100 / D.R)
    fun i => S.ε^200 / D.R * (D.s t (tr i) + |D.R * D.l|))

def wt (I : Word) (t : ℝ) : ℝ := (I.map (S.letter t)).prod

theorem letter_t (t : ℝ) : S.letter t 0 = S.ε^300/D.R := rfl
theorem letter_z (t : ℝ) : S.letter t 1 = S.ε^100/D.R := rfl
theorem letter_y (t : ℝ) (i) :
    S.letter t (tr i) = S.ε^200 / D.R * (D.s t (tr i) + |D.R * D.l|) := by
  simp [letter, tr, X.cons]

theorem wt_cons (a I t) : S.wt (a :: I) t = S.letter t a * S.wt I t := rfl

theorem pitch_letter (t : ℝ) (a) :
    D.pitch t a * S.letter t a =
      S.ε^200 / D.R * (D.s t a * D.bend a) := by
  unfold pitch
  cases a using slots with
  | t | z => simp
  | y i =>
    have pos : 0 < D.s t (tr i) + |D.R * D.l| :=
      add_pos_of_pos_of_nonneg (D.s_pos ..) (abs_nonneg _)
    rw [letter_y, mul_left_comm, div_mul_cancel₀ _ pos.ne']

end Letter

theorem letter_bounds (t : ℋ ℝ) (a) :
    D.G.Dom (S.ε^300) (S.letter t a * D.costs t a) ∧
    D.G.Dom (S.letter t a * D.costs t a) (S.ε^100) := by
  have hs := D.sp t a
  cases a using slots <;>
    simp only [letter_t, costs_t, letter_z, costs_z, letter_y, costs_y] <;>
    constructor <;> dominance only [S.ok.Rp, S.ok.l, S.gap, hs]

theorem wt_bounds (t : ℋ ℝ) (I : Word) :
    D.G.Dom (S.ε^(300*I.length)) (S.wt I t * D.bill I t) ∧
    D.G.Dom (S.wt I t * D.bill I t) 1 := by
  induction I with
  | nil => simp [wt, Dom.refl]
  | cons a I ih =>
    simp only [List.length_cons, wt_cons, bill_cons]
    constructor <;> dominance only [ih, S.letter_bounds t a, S.gap]

theorem wt_plain (ht : D.Time t) (I : Word) : D.G.Dom (S.wt I t) 1 := by
  dominance! only [(S.wt_bounds t I).2, S.ok.bill_lo ht I, S.ok.R]

theorem letter_plain (ht : D.Time t) (a) :
    D.G.Dom (S.letter t a) (S.ε^100 / D.R) := by
  dominance only [(S.letter_bounds t a).2, S.ok.cost_lo ht a, S.ok.R]

/-! ## Weighted jets and bulk scale -/

abbrev across {α : Type} (f : Fin 4 → α) : Fin 2 → α := fun i => f (tr i)

section
variable [Cur]

/-- Weight times field derivative. -/
def U (I : Word) (x : X 4) : ι → ℝ :=
  S.wt I (x 0) • pds I D.u x

/-- Weight times scaled gradient. -/
def V (I : Word) (x : X 4) (a : Fin 4) : ι → ℝ :=
  (S.wt I (x 0) * D.s (x 0) a) • pds (a :: I) D.u x

/-- A lower bound targeted for one bulk summand. -/
def charge (I : Word) (x : X 4) : ℝ :=
  S.ε^32 * ‖S.U I x‖^2 + ‖S.V I x 1‖^2/2 +
  S.ε^6 * ‖across (S.V I x)‖^2 + S.ε^14 * ‖S.V I x 0‖^2

theorem charge_nonneg (I) (x) : 0 ≤ S.charge I x := by unfold charge; positivity

/-- Pointwise majorant. -/
def bulk (x : X 4) : ℝ :=
  √((D.size D.n 0 (x 0))^2 / S.ε^40 + ∑ I ∈ words S.J, S.charge I x)

theorem bulk_sq (x : X 4) : S.bulk x ^ 2 =
    (D.size D.n 0 (x 0))^2 / S.ε^40 + ∑ I ∈ words S.J, S.charge I x :=
  Real.sq_sqrt (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => S.charge_nonneg ..))

end

variable (x : ℋ (X 4)) {I : Word}

theorem bulk_rhs :
    D.G.Dom (D.size D.n 0 (x 0)) (S.ε^20 * S.bulk x) := by
  have h : Ev ((D.size D.n 0 (x 0))^2 / S.ε^40 ≤ S.bulk x ^ 2) := by
    evt []
    rw [bulk_sq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => S.charge_nonneg ..)
  dominance only [h, S.ep]

theorem bulk_jets (h : I.length ≤ S.J) :
    D.G.Dom (S.U I x) (S.bulk x / S.ε^16) ∧
    D.G.Dom (S.V I x 1) (S.bulk x) ∧
    D.G.Dom (across (S.V I x)) (S.bulk x / S.ε^3) ∧
    D.G.Dom (S.V I x 0) (S.bulk x / S.ε^7) := by
  have h : Ev (S.charge I x ≤ S.bulk x ^ 2) := by
    evt []
    rw [bulk_sq]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact Finset.single_le_sum (f := fun I => S.charge I x)
      (fun _ _ => S.charge_nonneg ..) (mem_words.mpr h)
  unfold charge at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dominance! only [h, S.ep]

theorem bulk_V (h : I.length ≤ S.J) (a) :
    D.G.Dom (S.V I x a) (S.bulk x / S.ε^7) := by
  obtain ⟨-, hz, hy, ht⟩ := S.bulk_jets x h
  cases a using slots with
  | t => exact ht
  | z => exact hz.trans (by dominance only [S.gap, S.ep])
  | y i => exact (hy.coord i).trans (by dominance only [S.gap])

variable {x}

/-- Second triangularity. For the time-weight term on the energetic component,
exchange the varying letter with z; its weight variation carries transverse scale
to precisely compensate transferring a gradient onto this letter. -/
theorem τ_exchange (hx : D.Region x) (h : I.length ≤ S.J) :
    D.G.Dom (D.τ I (x 0) • S.V I x 1) (S.ε^90 * S.bulk x) := by
  simp only [τ, List.sum_smul, List.map_map, Function.comp_def]
  apply Dom.list_sum
  intro a ha
  obtain ⟨L, hL⟩ : ∃ L, I.Perm (a :: L) := ⟨_, List.perm_cons_erase ha⟩
  have bound := S.bulk_V x (I := 1 :: L) (by simpa [hL.length_eq] using h) a
  have perm : (1 :: I).Perm (a :: 1 :: L) :=
    (hL.cons _).trans (.swap ..)
  have pu : Ev (pds (1 :: I) D.u x = pds (a :: 1 :: L) D.u x) :=
    (S.field.uc hx _ le_top).mono fun h => pds_perm perm h
  have pw : Ev (S.wt I (x 0) = S.wt (a :: L) (x 0)) :=
    .all (hL.map _).prod_eq
  unfold V
  evrw [pu, pw]
  simp only [wt_cons, s_z]
  simp only [V, wt_cons, letter_z] at bound
  have e : Ev (D.pitch (x 0) a * S.letter (x 0) a = _) := .all (S.pitch_letter ..)
  dominance! only [e, bound, S.gap, S.ep, S.ok.Rp]

theorem weak_jet (hx : D.Region x) (h : I.length ≤ S.J) :
    D.G.Dom (S.U I x) (D.size (D.N+5) 5 (x 0)) ∧
    D.G.Dom (S.V I x) (D.size (D.N+5) 5 (x 0)) := by
  have bd (L : Word) (hl : L.length ≤ S.J+2) :
      D.G.Dom (pds L D.u x) (D.size (D.N+5) 4 (x 0) * D.bill L (x 0)) :=
    (S.weak _ hx).bound L (by exact_mod_cast hl)
  refine ⟨?_, Dom.pi fun a => ?_⟩
  · unfold U
    exact (Dom.refl.smul (bd I (by omega))).trans
      (by unfold size; dominance! only [(S.wt_bounds (x 0) I).2, S.ok.R])
  · unfold V
    refine (Dom.refl.smul (bd (a :: I) (by rw [List.length_cons]; omega))).trans ?_
    simp only [bill_cons, size]
    dominance! only [(S.wt_bounds (x 0) I).2, S.ok.cost_hi (t := x 0) a]

end Scene
end

/-! ## Model sparsity -/

/-- Frame principal model. -/
def flat (A : Mat 2) : Mat 4 := (ShellOp.model A (0 : Unit → Unit → ℝ)).1

section
variable (A : Mat 2) (i j : Fin 2)
@[simp] theorem flat_tt : flat A 0 0 = 0 := rfl
@[simp] theorem flat_zz : flat A 1 1 = 0 := rfl
@[simp] theorem flat_tz : flat A 0 1 = 1/2 := rfl
@[simp] theorem flat_zt : flat A 1 0 = 1/2 := rfl
@[simp] theorem flat_ty : flat A 0 (tr i) = 0 := by fin_cases i <;> rfl
@[simp] theorem flat_zy : flat A 1 (tr i) = 0 := by fin_cases i <;> rfl
@[simp] theorem flat_yt : flat A (tr i) 0 = 0 := by fin_cases i <;> rfl
@[simp] theorem flat_yz : flat A (tr i) 1 = 0 := by fin_cases i <;> rfl
@[simp] theorem flat_yy : flat A (tr i) (tr j) = -A i j := by fin_cases i <;> fin_cases j <;> rfl

theorem sum_slots {E : Type} [AddCommMonoid E] (f : Fin 4 → E) :
    ∑ a, f a = f 0 + (f 1 + ∑ i, f (tr i)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

@[simp] theorem tr_ne_t : tr i ≠ 0 := by fin_cases i <;> decide
@[simp] theorem tr_ne_z : tr i ≠ 1 := by fin_cases i <;> decide
end

variable {x : ℋ (X 4)}

/-- dt. Also a cost vector for time-only functions. -/
def clock : X 4 := fun a => if a = 0 then 1 else 0

theorem clock_drift (G : Gauge) :
    G.Drift ⊤ (fun y => y 0) x clock 1 :=
  Drift.coord_self 0 (by simp [clock, Dom.refl])

theorem clock_fit (G : Gauge) :
    G.Fits ⊤ (fun y => y 0) x clock 1 :=
  (clock_drift _).fits_one

open scoped SymbolEst.Linear in
theorem s_clock (D : Deep ι) (a) :
    D.G.Sym ⊤ (fun y => D.s (y 0) a) x clock (D.s (x 0) a) := by
  simp only [s_exp]
  refine Drift.exp ?_ .refl
  est [clock_drift (x := x) D.G]

theorem s_sym (D : Deep ι) (a) :
    D.G.Sym ⊤ (fun y => D.s (y 0) a) x 1 (D.s (x 0) a) :=
  (D.s_clock a).cost fun _ => .const _

/-- Actual frame principal. -/
def h (D : Deep ι) [Cur] (x : X 4) : Mat 4 := (D.a x).1

theorem h_symm [Fintype ι] (hw : D.Wave) (hx : D.Region x) :
    Ev (D.h x).Symm :=
  (hw.principal hx).mono (·.1)

/-- Actual coordinate second-order coefficient. -/
def second (D : Deep ι) (a b : Fin 4) [Cur] (x : X 4) : ℝ :=
  D.s (x 0) a * D.s (x 0) b * D.h x a b

private def free (D : Deep ι) (a b : Fin 4) [Cur] (x : X 4) : ℝ :=
  D.s (x 0) a * D.s (x 0) b * flat (D.A (x 0)) a b

/-- Which principal variations are potentially expensive. -/
def Active (a b k : Fin 4) := (∃ i, a = tr i) ∧ (∃ i, b = tr i) ∧ k = 0

namespace Wave
variable [Fintype ι] (hw : D.Wave) (hx : D.Region x)
include hw hx

theorem h_diff :
    D.G.Sym ⊤ (fun y => D.h y - flat (D.A (y 0))) x 1 (D.rise (x 0)^2) :=
  (hw.a hx).fst

theorem model_sym :
    D.G.Sym ⊤ D.model x clock 1 := by
  have ht := clock_fit (x := x) D.G
  refine Sym.prodMk (f := fun y : X 4 => flat (D.A (y 0))) ?_ (Sym.pi fun c => ?_)
  · refine Sym.pi fun a => Sym.pi fun b => ?_
    cases a using slots <;> cases b using slots <;> simp only [flat_tt, flat_zz, flat_tz,
      flat_zt, flat_ty, flat_zy, flat_yt, flat_yz, flat_yy] <;> try exact .fixed _
    exact ((((hw.A hx.time).comp (x := x) (f := fun y => y 0) ht).apply _).apply _).neg
  · by_cases h : c = some 1
    · simpa [h] using ((hw.M hx.time).comp (x := x) (f := fun y => y 0) ht).neg
    · simp only [h, ite_false]
      exact .fixed _

theorem sym (ho : D.Ok) :
    D.G.Sym ⊤ D.a x 1 1 := by
  simpa using ((hw.a hx).mono (by dominance only [ho.rise_small hx.time])).add
    ((hw.model_sym hx).cost fun _ => .const _)

theorem h_sym (ho : D.Ok) : D.G.Sym ⊤ D.h x 1 1 := (hw.sym hx ho).fst

theorem second_sym (ho : D.Ok) (a b) :
    D.G.Sym ⊤ (D.second a b) x 1 (D.s (x 0) a * D.s (x 0) b) := by
  simpa only [mul_one] using!
    ((D.s_sym a).mul (D.s_sym b)).mul (((hw.h_sym hx ho).apply a).apply b)

private theorem free_clock (a b) :
    D.G.Sym ⊤ (D.free a b) x clock (D.s (x 0) a * D.s (x 0) b) := by
  simpa only [mul_one] using!
    ((D.s_clock a).mul (D.s_clock b)).mul (((hw.model_sym hx).fst.apply a).apply b)

/-- Unless active, every derivative containing k sees only the error.
Here use the first letter. -/
private theorem free_zero {a b k} (h : ¬ Active a b k) (L : Word) :
    Ev (pds (k :: L) (D.free a b) x = 0) := by
  by_cases h0 : k = 0
  · have c : ∃ c : ℝ, ∀ [Cur] y, D.free a b y = c := by
      cases a using slots <;> cases b using slots <;>
        simp only [free, s_t, s_z, flat_tt, flat_zz, flat_tz, flat_zt, flat_ty, flat_zy,
          flat_yt, flat_yz, mul_zero] <;>
        try exact ⟨_, fun _ => rfl⟩
      exact (h ⟨⟨_, rfl⟩, ⟨_, rfl⟩, h0⟩).elim
    obtain ⟨c, hc⟩ := c
    evt []
    rw [funext hc]
    exact pds_const_of_ne_nil _ (by simp) _
  · have bd := (hw.free_clock hx a b).bound (k :: L) le_top
    simp only [List.map_cons, clock, h0, ↓reduceIte, List.prod_cons, zero_mul, mul_zero] at bd
    dominance only [bd]

theorem second_small (ho : D.Ok) {a b k} (h : ¬ Active a b k) (L : Word) :
    D.G.Dom (pds (k :: L) (D.second a b) x) (D.s (x 0) a * D.s (x 0) b * D.rise (x 0)^2) := by
  have err : D.G.Sym ⊤ (fun y => D.second a b y - D.free a b y) x 1
      (D.s (x 0) a * D.s (x 0) b * D.rise (x 0)^2) := by
    simp_rw [second, free, ← mul_sub]
    exact ((D.s_sym _).mul (D.s_sym _)).mul (((hw.h_diff hx).apply a).apply b)
  refine (err.bound_one (k :: L) le_top).congr ?_
  evt [(hw.second_sym hx ho a b).uc (k :: L).length le_top,
    (hw.free_clock hx a b).uc (k :: L).length le_top, hw.free_zero hx h L] with hc hf hz
  rw [pds_sub _ hc hf, hz, sub_zero]

end Wave

/-! ## Bookkeeping for commutation -/

variable [Fintype ι]

namespace Scene

variable (S : Scene D)

/-- Applying `wt I · ∂_I` to the term agrees with m modulo ε²⁰ times bulk. -/
structure Reads (x : ℋ (X 4)) (I : Word) (f : ℋ (X 4 → ℝ)) (m : ℋ ℝ) : Prop where
  reg : Ev (CAt I.length f x)
  err : D.G.Dom (S.wt I (x 0) * pds I f x - m) (S.ε^20 * S.bulk x)

variable {S} {I : Word} {f g : ℋ (X 4 → ℝ)} {m n : ℋ ℝ}

theorem Reads.add (hf : S.Reads x I f m) (hg : S.Reads x I g n) :
    S.Reads x I (fun y => f y + g y) (m + n) := by
  constructor
  · exact (hf.reg.and hg.reg).mono fun h => h.1.add h.2
  refine (hf.err.add hg.err).congr ?_
  evt [hf.reg, hg.reg] with hf' hg'
  rw [pds_add _ hf' hg', mul_add]
  abel

theorem Reads.replace (hf : S.Reads x I f m) (h : D.G.Dom (m - n) (S.ε^20 * S.bulk x)) :
    S.Reads x I f n :=
  ⟨hf.reg, (hf.err.add h).congr (.all (by intro; abel))⟩

theorem Reads.congr (hf : S.Reads x I f m) (h : Ev (m = n)) : S.Reads x I f n :=
  hf.replace (Dom.zero.congr (h.mono fun h => by rw [h, sub_self]))

theorem Reads.sum {α : Type} [Fintype α] {f : ℋ (α → X 4 → ℝ)} {m : ℋ (α → ℝ)}
    (hf : ∀ i, S.Reads x I (f i) (m i)) :
    S.Reads x I (fun y => ∑ i, f i y) (∑ i, m i) := by
  rw [← sum_fn₂, ← Finset.sum_fn]
  suffices S.Reads x I (fun _ => 0) 0 from sum_induction₂ _ Reads.add this (fun i _ => hf i)
  refine ⟨.all contDiffAt_const, ?_⟩
  simp only [pds_zero, mul_zero, sub_zero]
  exact .zero

variable (S) (hx : D.Region x)
include S hx

private theorem jet_reg (K : Word) (i : ι) (n : ℕ) :
    Ev (CAt n (fun y => pds K D.u y i) x) :=
  ((S.field.uc hx).pds K (l := ⊤) le_top n le_top).mono fun h => h.clm (ContinuousLinearMap.proj i)

private theorem commute_jet (K L : Word) (i : ι) :
    Ev (pds L (fun y => pds K D.u y i) x = pds (K ++ L) D.u x i) := by
  evt [S.field.uc hx (L ++ K).length le_top,
       ((S.field.uc hx).pds K (l := ⊤) le_top L.length le_top)] with h hc
  rw [pds_apply _ hc, ← pds_append, pds_perm List.perm_append_comm h]

variable (hI : I.length ≤ S.J)

include hI in
/-- To read coefficient times a derivative K, keep the coefficient undifferentiated,
and pay all unshuffle errors with ≥1 derivative on the coefficient. -/
private theorem through (K : Word) (i : ι) (hf : Ev (CAt I.length f x))
    (he : ∀ (L R : Word) (k : Fin 4), L.length < S.J →
      D.G.Dom
        ((S.wt (k :: R) (x 0) * pds (k :: R) f x) *
          (S.wt L (x 0) * pds (K ++ L) D.u x i))
        (S.ε^20 * S.bulk x)) :
    S.Reads x I (fun y => f y * pds K D.u y i)
      (S.wt I (x 0) * (f x * pds (K ++ I) D.u x i)) := by
  let g : ℋ (X 4 → ℝ) := fun y => pds K D.u y i
  have hg : Ev (CAt I.length g x) := S.jet_reg hx K i _
  refine ⟨(hf.and hg).mono fun h => h.1.mul h.2, ?_⟩
  -- Bound the tail: split weight using the permutation, field word shorter than J.
  have bd : D.G.Dom (((splits I).tail.map fun p =>
      S.wt I (x 0) * (pds p.1 g x * pds p.2 f x)).sum)
      (S.ε^20 * S.bulk x) := by
    refine Dom.list_sum _ ?_
    rintro ⟨L, R⟩ hm
    obtain ⟨hp, hne⟩ := splits_tail hm
    cases R with
    | nil => exact (hne rfl).elim
    | cons k R =>
      change (L ++ k :: R).Perm I at hp
      have hl := hp.length_eq
      simp only [List.length_append, List.length_cons] at hl
      refine (he L R k (by omega)).congr ?_
      evt [S.commute_jet hx K L i] with ej
      dsimp only [g]
      unfold wt
      rw [ej, ← (hp.map _).prod_eq, List.map_append, List.prod_append]
      ring
  -- Leibniz: the head reads off the claimed value exactly.
  refine bd.congr ?_
  evt [hf, hg, S.commute_jet hx K I i] with hf hg ej
  change pds I g x = _ at ej
  rw [show (fun y => f y * pds K D.u y i) = (fun y => g y * f y) from
      funext fun _ => mul_comm .., pds_mul _ hg hf]
  conv_rhs => rw [splits_head I, List.map_cons, List.sum_cons]
  rw [ej, mul_add]
  simp only [pds_nil]
  rw [mul_comm (f x), add_sub_cancel_left]
  rw [← smul_eq_mul, List.smul_sum, List.map_map]
  rfl

/-! ## Principal commutator smallness -/

/-- The key exchange estimate for commuting the principal part. After losing
letter k onto the coefficient, put b into the energy word instead. -/
theorem principal_exchange (a b k : Fin 4) (L : Word) :
    D.G.Dom (S.wt (k :: L) (x 0) * pds (k :: L) (D.second a b) x)
      (S.ε^100 * D.s (x 0) a * S.letter (x 0) b) := by
  simp only [wt_cons]
  by_cases h : Active a b k
  · have d := (S.wave.second_sym hx S.ok a b).bound_one (k :: L) le_top
    obtain ⟨-, ⟨i, rfl⟩, rfl⟩ := h
    simp only [letter_t, letter_y]
    dominance! only [d, S.wt_plain hx.time L, D.sp (x 0) (tr i), S.ok.l, S.ok.Rp]
  · have d := S.wave.second_small hx S.ok h L
    dominance! only [d, S.wt_plain hx.time L, S.letter_plain hx.time k, (S.letter_bounds (x 0) b).1,
      S.ok.cost_hi (t := x 0) b, S.ok.Rp, S.gap, S.ep, S.rise hx.time]

include hI

/-- Weight times scaled Hessian (not differentiating frame factors). -/
def Hess [Cur] (I : Word) (x : X 4) (a b : Fin 4) : ι → ℝ :=
  (S.wt I (x 0) * D.s (x 0) a * D.s (x 0) b) • pds (a :: b :: I) D.u x

private theorem through_second (a b : Fin 4) (i : ι) :
    S.Reads x I (fun y => D.second a b y * pds [a, b] D.u y i)
      (D.h x a b * S.Hess I x a b i) := by
  refine (S.through hx hI [a, b] i ((S.wave.second_sym hx S.ok a b).uc _ le_top)
    (fun L R k hl => ?_)).congr ?_
  · have low := (S.bulk_V x (I := b :: L) hl a).coord i
    simp only [V, wt_cons, Pi.smul_apply, smul_eq_mul] at low
    simp only [List.cons_append, List.nil_append]
    dominance! only [low, S.principal_exchange hx a b k R, S.gap, S.ep]
  · evt []
    simp only [second, Hess, List.cons_append, List.nil_append, Pi.smul_apply, smul_eq_mul]
    ring

/-! ## Lower-order terms -/

/-- Either lower-order term: scale `p`, slot `c`, field derivative `K`. -/
private theorem through_lower (c : Option (Fin 4)) (i j : ι)
    (K : Word) {p : ℋ (X 4 → ℝ)} (hp : D.G.Sym ⊤ p x 1 (p x))
    (hu : ∀ L : Word, L.length ≤ S.J →
      D.G.Dom (S.wt L (x 0) * p x * pds (K ++ L) D.u x j) (S.bulk x / S.ε^16)) :
    S.Reads x I (fun y => (D.a y).2 c i j * p y * pds K D.u y j)
      ((D.model x).2 c i j * (S.wt I (x 0) * p x * pds (K ++ I) D.u x j)) := by
  have hf := ((((S.wave.sym hx S.ok).snd.apply c).apply i).apply j).mul hp
  refine (S.through hx hI K j (hf.uc _ le_top) (fun L R k hl => ?_)).replace ?_
  · simp only [wt_cons]
    -- At least one tiny letter weight on the coefficient, matching derivative in hu.
    dominance! only [hu L hl.le, hf.bound_one (k :: R) le_top, S.wt_plain hx.time R,
      S.letter_plain hx.time k, S.ok.R, S.gap, S.ep]
  · have err : D.G.Dom ((D.a x).2 c i j - (D.model x).2 c i j) (D.rise (x 0)^2) :=
      ((((S.wave.a hx).snd.apply c).apply i).apply j).val
    -- Also on the read-off term we can afford replacing coefficient by model.
    refine ((err.mul (hu I hI)).congr (.all (by intro; ring))).trans ?_
    dominance! only [S.rise hx.time, S.gap, S.ep]

private theorem through_first (a : Fin 4) (i j : ι) :
    S.Reads x I (fun y => (D.a y).2 (some a) i j * D.s (y 0) a * pd a D.u y j)
      ((D.model x).2 (some a) i j * S.V I x a j) :=
  S.through_lower hx hI _ i j [a] (D.s_sym a) fun _ hl =>
    ((S.bulk_V x hl a).coord j).trans (by dominance! only [S.gap])

private theorem through_zeroth (i j : ι) :
    S.Reads x I (fun y => (D.a y).2 none i j * D.u y j)
      ((D.model x).2 none i j * S.U I x j) := by
  have r := S.through_lower hx hI none i j [] (p := fun _ => 1) (.fixed _) fun _ hl => by
    simp only [mul_one]; exact (S.bulk_jets x hl).1.coord j
  simp only [mul_one] at r
  exact r

/-! ## The commuted system -/

/-- Frame Hessian contracted against frame principal. -/
def traceH [Cur] (I : Word) (x : X 4) (i : ι) : ℝ :=
  ∑ a, ∑ b, D.h x a b * S.Hess I x a b i

private theorem left (i : ι) :
    S.Reads x I (fun y => D.lhs y i)
      (S.traceH I x i - matOp (D.M (x 0)) (S.V I x 1) i) := by
  have r := (Reads.sum fun a => Reads.sum fun b => S.through_second hx hI a b i).add
    ((Reads.sum fun a => Reads.sum fun j => S.through_first hx hI a i j).add
      (Reads.sum fun j => S.through_zeroth hx hI i j))
  simp only [lhs, ShellOp.apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine r.congr ?_
  evt []
  rw [matOp_apply]
  simp [traceH, model, ShellOp.model, sub_eq_add_neg, ite_apply, ite_mul, Finset.sum_ite_irrel]

/-- Main commuted system error bound. -/
theorem residual :
    D.G.Dom (S.traceH I x - matOp (D.M (x 0)) (S.V I x 1)) (S.ε^20 * S.bulk x) := by
  refine Dom.pi fun i => ?_
  have right : D.G.Dom (S.wt I (x 0) * pds I (fun y => D.lhs y i) x)
      (S.ε^20 * S.bulk x) := by
    have rhs := (S.field.rhs S.J hx (S.weak _ hx)).apply i
    refine (Dom.refl.mul (rhs.bound I (by exact_mod_cast hI))).trans ?_
    change D.G.Dom (S.wt I (x 0) * (D.size D.n 0 (x 0) * D.bill I (x 0))) _
    dominance! only [(S.wt_bounds (x 0) I).2, S.bulk_rhs x]
  simpa only [Pi.sub_apply, sub_sub_cancel] using right.sub (S.left hx hI i).err

end Scene

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep
