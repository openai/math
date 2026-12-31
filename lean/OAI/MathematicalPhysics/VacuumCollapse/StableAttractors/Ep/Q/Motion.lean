module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Gain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord

/-!
# Solving and estimating probe profiles

Internal to probes; continuation of `Ground`. Comoving profiles along
a `Route` use two key operators: `diff` (time derivative conjugated by
profile-to-field) and `act` (stencil action from a spacetime symbol,
by instantaneous `T`). A `Tracks` profile is symbolic (slope `cap`)
throughout our tube, and it satisfies the positive branch equation:
`diff = act gen`, up to negligible terms.

`make_solver` and `solve`: `Route.solve` gives such profiles; works
also with plots. This uses the Picard solver with the comoving gain
and the gentleness of the central matrix propagator.

`Tested` and `TestedOn`: for stability of such profiles on any flight
segment. We track profiles for the full equation or a diagonal block,
allowing errors up to exponent `n`. `TestedOn.full`, `.phys`, `.gauge`
etc.: stability by slice test (compare with leading matrix propagator;
profile error contracts thanks to *slice* gain and interpolation).
`Tracks.sync`: in particular profiles synchronize on segments where
the action matches.

`Filtered`: near clean backgrounds we can use the approximate triangular
structure. With sufficiently quiet initial constraint row, that row stays
small through detection; the physical row evolves as in its own block;
if the raw initial data are also quiet in that block, the *whole* solution
is quiet at detection (gauge row by damping). `Tracks.recharge` then also
gives that budget throughout the tail after detection.

As a first application we study `back` (propagate a seed a short time
backward with the nominal generator) and the payloads at launch. They
are profiles bounded at exponent 0, negligible in the outer region.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

open scoped Price VDom

open Set PS Packet ER Fifth
open scoped Matrix.Norms.Elementwise
open scoped Accelerate EstAuto MatrixEst MatrixEntries Auto

attribute [-instance] instTopologicalSpaceMatrix -- see Ground

variable [Epoch] {P : Probe} {s t r : ℋ ℝ} {m n ℓ : ℝ}
variable {D : Labels} {y : ℋ (X 3)}
variable {ι μ : Type} [Fintype ι] [Fintype μ]

/-! ## Central propagators -/

open Ode

section
omit [Epoch]

private lemma complex_coeff {M : ℝ → Matrix ι ι ℝ} {s t : ℝ} (h : MatCoeff M s t) :
    Coeff (fun t => rowsL (M t)) s t :=
  fun r hr => (rowsL (ι := ι) (κ := ι)).contDiff.comp_contDiffAt r (h r hr)

lemma complex_prop [DecidableEq ι] {M : ℝ → Matrix ι ι ℝ}
    {s t : ℝ} (h : MatCoeff M s t) :
    prop (fun t => rowsL (M t)) s t = rowsL (matProp M s t) := by
  have hc := complex_coeff h
  apply ContinuousLinearMap.ext; intro x
  have := h.duhamelC (f := fun t => prop (fun r => rowsL (M r)) s t x)
    (g := fun _ => 0) (intervalIntegrable_const) (fun r hr => by
      rw [add_zero]
      exact ((hc.mono left_mem_uIcc hr).hasDerivAt_apply x).hasDerivWithinAt)
  simpa using! this

lemma bd_prop [DecidableEq ι] {M : ℋ (ℝ → Matrix ι ι ℝ)}
    (hc : Ev (MatCoeff M s t))
    (h : K.Bd m (matProp M s t)) : K.Bd m (prop (fun r => rowsL (M r)) s t) :=
  (h.fixL rowsL).congr (hc.mono fun hc => (complex_prop hc).symm)

lemma left_ev : Ev (s ∈ uIcc s t) := Ev.all left_mem_uIcc

lemma right_ev : Ev (t ∈ uIcc s t) := Ev.all right_mem_uIcc

end

section
open scoped Est
variable [Ground]

lemma damped (hs : Safe P s) (ht : Safe P t) : Damped nominal (route P).pole s t :=
  FlightFilm.probe_damped 0 P hs.int ht.int

lemma gentle (hs : Safe P s) (ht : Safe P t) : Gentle (route P).M s t :=
  (damped hs ht).gentle

lemma Safe.M_ord (ht : Safe P t) : ordinary.Dom ((route P).M t) 1 :=
  (damped ht ht).ordinary_bound _ left_ev

lemma coeff (hs : Safe P s) (ht : Safe P t) : Ev (MatCoeff (route P).M s t) :=
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr ((gentle hs ht).continuity _)

lemma Leg.prop (h : Leg P s t) : K.Bd 0 (matProp (route P).M s t) := by
  have g := gentle h.start h.stop
  rcases h.len with h | h
  · exact g.forward s t left_ev right_ev h
  · exact g.short s t left_ev right_ev (by vdom [h])

lemma Leg.A (h : Leg P s t) : K.Bd 0 (Ode.prop (route P).A s t) :=
  bd_prop (coeff h.start h.stop) h.prop

variable [Ladder]

lemma Safe.central (ht : Safe P t) : K.Sym cap cap (route P).M t := by
  obtain ⟨ℓ, st⟩ := ht.station
  have hx : K.Sym slack 0 (fun t => X.cons t ((route P).center t).1) t := by
    estonly [ht.reg.centerX, ht.reg.time]
  have h := sym_phase_pull (d := cap)
    (xp := fun t => X.cons t ((route P).center t).1)
    (ξ := fun t => ((route P).center t).2)
    (st.seal_of st.base.sym_turn _ Cell.center)
    (hx.drift.kpay (by price) (by price)) (ht.reg.centerP.drift.kpay (by price) (by price))
  exact (h.kmono (show z ≤ cap by price)).sub (by est)

lemma Safe.A (ht : Safe P t) : K.Sym cap cap (route P).A t :=
  ht.central.clm rowsL

lemma lead (P : Probe) (prev : Bool) :
    (hours P).Lead (timeQ prev) (route P).A where
  lower := by price
  upper := by price
  start := (launch P prev).safe
  width ht := (damped (launch P prev).safe ht).width
  star ht := (launch P prev).safe.segment ht
  sym _ ht := Safe.A ht
  bd ht hr := ((Leg.launch ht prev).right hr).A

end

/-! ## Differential on profiles -/

namespace Route
omit [Epoch]

variable (B : Route)

variable {u v : Profile ι} {w : ZY}

lemma diff_add (hu : DifferentiableAt ℝ u w) (hv : DifferentiableAt ℝ v w) :
    B.diff (u + v) w = B.diff u w + B.diff v w := by
  simp [diff, fderiv_add hu hv, smul_add]
  abel

lemma diff_sub (hu : DifferentiableAt ℝ u w) (hv : DifferentiableAt ℝ v w) :
    B.diff (u - v) w = B.diff u w - B.diff v w := by
  simp [diff, fderiv_sub hu hv, smul_sub]
  abel

lemma diff_smul (hu : DifferentiableAt ℝ u w) (c : ℝ) :
    B.diff (c • u) w = c • B.diff u w := by
  simp [diff, fderiv_const_smul hu, smul_comm (B.loss w) c, smul_add]

end Route

open Filter Topology

variable {u v : ℋ (Profile ι)}

lemma Joint.reg (h : Joint D t m u) (hy : D.has y) :
    Ev (DifferentiableAt ℝ u (t, y)) :=
  (h _ hy).uc.diff le_top

section
variable [Ground] [Ladder]

lemma Safe.timeDir (ht : Safe P t) (hy : Y.has y) :
    K.Sym cap (2*slack) (route P).timeDir (t, y) := by
  unfold Route.timeDir
  estonly [of_time ht.reg.inv y, (ht.phase hy).dx]

lemma Safe.loss (ht : Safe P t) (hy : Y.has y) :
    K.Sym cap q (route P).loss (t, y) := by
  unfold Route.loss
  estonly [of_time ht.reg.rate y, (ht.phase hy).τ]

lemma Joint.diff (h : Joint D t m u) (ht : Safe P t) :
    Joint D t (m + q) ((route P).diff u) := by
  intro y hy
  unfold Route.diff
  simp only [fderiv_eq_sum]
  estonly [ht.timeDir (D.incl hy), ht.loss (D.incl hy), h y hy]

lemma Zone.Family.plot_diff {u : ℋ (ℝ → Profile ι)} (h : (region P).Family m u)
    {w : ℋ ZY} (hw : (region P).has w) :
    K.Plot .arc (fun r => (route P).diff (u r) w) := by
  have ht : Safe P w.1 := hw.1
  simp only [Route.diff, fderiv_eq_sum]
  have hp (j) : K.Plot .arc (fun r => StableAttractors.pd j (u r) w) := (h.pd j).plot _ hw
  estonly [(ht.timeDir hw.2).kval, (ht.loss hw.2).kval, h.plot _ hw, hp]

end

namespace Route

variable [Cur] (B : Route) (a : Symbol ι ι)

omit [Epoch] [Fintype ι] [Cur] in
lemma part_add (u v : Profile ι) (t) :
    part (u + v) t = part u t + part v t := rfl

omit [Epoch] [Fintype ι] [Cur] in
lemma part_sub (u v : Profile ι) (t) :
    part (u - v) t = part u t - part v t := rfl

lemma act_add (a : Symbol μ ι) (u v : Profile ι) :
    B.act a (u + v) = B.act a u + B.act a v := by
  funext w; simp only [Pi.add_apply, act, part_add, T_add]

lemma act_sub (a : Symbol μ ι) (u v : Profile ι) :
    B.act a (u - v) = B.act a u - B.act a v := by
  funext w; simp only [Pi.sub_apply, act, part_sub, T_sub]

variable {u v : Profile ι} {w : ZY}

lemma defect_add (hu : DifferentiableAt ℝ u w) (hv : DifferentiableAt ℝ v w) :
    B.defect a (u + v) w = B.defect a u w + B.defect a v w := by
  simp only [defect, diff_add _ hu hv, act_add, Pi.add_apply]
  abel

lemma defect_sub (hu : DifferentiableAt ℝ u w) (hv : DifferentiableAt ℝ v w) :
    B.defect a (u - v) w = B.defect a u w - B.defect a v w := by
  simp only [defect, diff_sub _ hu hv, act_sub, Pi.sub_apply]
  abel

variable (G : Glass) {u v : Profile BIndex}

lemma error_sub (hu : DifferentiableAt ℝ u w) (hv : DifferentiableAt ℝ v w) :
    B.error G (u - v) w = B.error G u w - B.error G v w := by
  unfold error
  rw [defect_sub _ _ hu hv, Pi.sub_apply, map_sub,
      show pd _ (u - v) w = _ from pd_sub _ hu hv]
  abel

end Route

/-! ## Picard construction -/

section
variable [Ground] [Ladder]
variable {u : ℋ (Profile BIndex)} (i : ℋ ℤ)

/-- The gain, upgraded from pointwise to joint symbol estimates. -/
lemma Zone.On.error (hu : (region P).On m u) {f : ℋ LF} (hf : Good f) :
    (region P).On (m - 0.10*q) ((route P).error (current i f) u) := by
  have h : (region P).On (m + q) ((route P).error (current i f) u) := by
    intro w hw
    have ht : Safe P w.1 := hw.1
    obtain ⟨ℓ, st⟩ := ht.station
    unfold Route.error Route.defect
    have hu' := hu.joint ht
    estonly [hu w hw, hu'.diff ht _ hw.2, hu'.act (st.seal_gen i hf) ht _ hw.2,
      st.upper, of_time ht.A w.2]
  exact h.renew fun _ hw =>
    gain hw.1 i hf (hu.joint hw.1) (hu.joint hw.1).part.sup hw.2

variable {f : ℋ (ℝ → LF)}

lemma Zone.Family.error {u : ℋ (ℝ → Profile BIndex)}
    (hu : (region P).Family m u) (hf : Drive f) :
    (region P).Family (m - 0.10*q) (fun r => (route P).error (current i (f r)) (u r)) where
  on_ r hr := (hu.on_ r hr).error i (hf.good r hr)
  plot w hw := by
    have ht : Safe P w.1 := hw.1
    obtain ⟨ℓ, st⟩ := ht.station
    have ha : K.Plot .arc (fun r => (route P).act (gen i (f r)) (u r) w) := by
      simp only [Route.act]
      exact plot_T ht (fun _ h => st.plot_gen i hf h)
        (fun _ h => hu.plot _ ⟨ht, h⟩) hw.2
    exact (((hu.pd (.inl ())).plot w hw).sub ((hu.plot_diff hw).sub ha)).sub
      (by estonly [ht.A.kval, hu.plot w hw])

/-- Crude common cost ceiling for all our probe profiles. -/
@[price_unfold] def budget : ℝ := 100000

/-- `Route.solve` works, including with arc plots through the entire solution. -/
lemma make_solver (P : Probe) (prev : Bool) (hf : Drive f)
    {data : ℋ (ℝ → PlaneV BIndex)} (hd : Y.Family budget data) :
    (hours P).Sol Y.toZone (timeQ prev) (route P).A budget data
      (fun u r => (route P).error (current i (f r)) (u r))
      (fun r => (route P).solve (current i (f r)) (timeQ prev) (data r)) := by
  have h : (hours P).Problem Y.toZone (timeQ prev) (route P).A budget (0.10*q) data
      (fun u r => (route P).error (current i (f r)) (u r)) := by
    refine { lead P prev with
      initial := hd
      positive := by price
      seed := ((Zone.Family.zero (m := budget)).error i hf).mono (by price)
      step := ?_ }
    intro u v e hu hv he
    have coarse := (hu.error i hf).sub (hv.error i hf)
    refine coarse.renew (fun r hr w hw => ?_)
    refine (((he.error i hf).on_ r hr).bd hw).congr ?_
    evt [((hu.on_ r hr).joint hw.1).reg hw.2, ((hv.on_ r hr).joint hw.1).reg hw.2] with h₁ h₂
    exact Route.error_sub _ _ h₁ h₂
  exact h.picard (fun n r => (route P).iter (current i (f r)) (timeQ prev) (data r) n)
    rfl (fun _ _ => rfl)

end

variable {i : ℋ ℤ} {f : ℋ LF}

/-- Solve the branch equation (up to negligible) along the entire flight. -/
structure Tracks [Ladder] (P : Probe) (i : ℋ ℤ) (f : ℋ LF) (u : ℋ (Profile BIndex)) :
    Prop where
  good : Good f
  reg : (region P).On budget u
  eqn {t : ℋ ℝ} (ht : Safe P t) {y : ℋ (X 3)} (hy : Y.has y) :
    K.Negl ((route P).defect (gen i f) u (t, y))

def Silent (D : Labels) (u : ℋ (PlaneV ι)) : Prop :=
  ∀ y : ℋ (X 3), D.has y → K.Negl (u y)

variable {prev : Bool}

theorem solve [Ground] [Ladder] (P : Probe) (prev : Bool) (i : ℋ ℤ) (hf : Good f)
    {data : ℋ (PlaneV BIndex)} (hd : Y.On budget data) :
    let u : ℋ (Profile BIndex) := (route P).solve (current i f) (timeQ prev) data
    Tracks P i f u ∧ Silent Y (part u (timeQ prev) - data) := by
  intro u
  have h := make_solver i P prev (.const hf) (.const hd)
  have h0 := h.on_ 0 .zero
  refine ⟨⟨hf, h0, ?_⟩, h.initial (r := 0) .zero⟩
  intro t ht y hy
  refine (h.evolves (r := 0) .zero (t, y) ⟨ht, hy⟩).congr ?_
  evt []
  unfold Route.error
  unfold gen
  abel

/-! ## Row and column operations -/

variable (ρ : ι → BIndex) (κ : μ → BIndex)

section
omit [Epoch]

/-- Select rows, e.g., take the physical part with `ρ := .y`. -/
def row : BV →L[ℂ] Vec ι :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (ρ j)

/-- Inject into the indicated slots (assuming distinct). -/
def col : Vec ι →L[ℂ] BV :=
  ∑ j, (ContinuousLinearMap.single ℂ _ (ρ j)).comp (ContinuousLinearMap.proj j)

def sel {W : Type} (u : W → BV) : W → Vec ι := fun w => row ρ (u w)

def block {W A : Type} (u : W → Matrix BIndex BIndex A) : W → Matrix ι μ A :=
  fun w => (u w).submatrix ρ κ

omit [Fintype ι] in
lemma row_apply (v : BV) (j) : row ρ v j = v (ρ j) := rfl

lemma col_apply (v : Vec ι) (j) :
    col ρ v j = ∑ k, if j = ρ k then v k else 0 := by
  simp [col, Pi.single_apply]

lemma row_col (h : Function.Injective ρ) (v : Vec ι) :
    row ρ (col ρ v) = v := by
  classical
  funext j
  simp [row_apply, col_apply, h.eq_iff]

omit [Fintype ι] in
lemma row_miss (h : ∀ i j, ρ i ≠ κ j) (v : Vec μ) :
    row ρ (col κ v) = 0 := by
  funext j
  simp [row_apply, col_apply, h]

omit [Fintype ι] in
lemma mat_col (M : Matrix BIndex BIndex ℂ) (v : Vec μ) :
    row ρ (M.mulVec (col κ v)) = (M.submatrix ρ κ).mulVec v := by
  funext j
  simp only [row_apply, Matrix.mulVec, dotProduct, col_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

lemma split_vector (v : BV) :
    col .c (row .c v) + col .y (row .y v) + col .x (row .x v) = v := by
  funext j; rcases j with j | j | j <;>
    simp [col_apply, row_apply, BIndex.c, BIndex.x, BIndex.y]

lemma inj_c : Function.Injective BIndex.c := Sum.inl_injective
lemma inj_y : Function.Injective BIndex.y := Sum.inr_injective.comp Sum.inl_injective
lemma inj_x : Function.Injective BIndex.x := Sum.inr_injective.comp Sum.inr_injective

namespace Route

lemma diff_clm (B : Route) {u : Profile μ} {w} (L : Vec μ →L[ℂ] Vec ι)
    (hu : DifferentiableAt ℝ u w) :
    B.diff (fun w => L (u w)) w = L (B.diff u w) := by
  rw [diff, diff, map_add, map_smul, show fderiv ℝ (fun w => L (u w)) w = _ from
    ((L.restrictScalars ℝ).hasFDerivAt.comp w hu.hasFDerivAt).fderiv]
  rfl

end Route

end

namespace Route
variable [Cur] (B : Route) (t : ℝ)

section
omit [Fintype ι]

lemma row_T (a : Sym3 BIndex μ) (u : PlaneV μ) (y) :
    row ρ (B.T t a u y) = B.T t (fun z => (a z).submatrix ρ id) u y := by
  simp only [T, Plan.prod, map_sum, map_smul]
  rfl

lemma row_act_col (a : Symbol BIndex BIndex) (u : Profile μ) (w) :
    row ρ (B.act a (fun w => col κ (u w)) w) = B.act (block ρ κ a) u w := by
  simp only [act, T, Plan.prod, pad, part, map_sum, map_smul]
  refine Finset.sum_congr rfl fun _ _ => congrArg (_ • ·) ?_
  rw [← map_smul]
  exact mat_col ρ κ _ _

end

lemma defect_sel (a : Symbol BIndex BIndex) {u : Profile BIndex} {w}
    (hu : DifferentiableAt ℝ u w) :
    B.diff (sel ρ u) w - (B.act (block ρ .c a) (sel .c u) w +
      B.act (block ρ .y a) (sel .y u) w + B.act (block ρ .x a) (sel .x u) w) =
      row ρ (B.defect a u w) := by
  rw [defect, map_sub, ← diff_clm _ _ hu]
  simp only [← row_act_col, ← map_add, ← Pi.add_apply, ← act_add]
  exact congrArg (fun v => _ - row ρ (B.act a v w)) (funext fun _ => split_vector _)

lemma error_col (i : ℤ) (f : LF) {u : Profile μ} {w} (hu : DifferentiableAt ℝ u w) :
    row ρ (B.error (current i f) (fun w => col κ (u w)) w) =
      row ρ (col κ (pd (.inl ()) u w - B.diff u w)) +
        B.act (block ρ κ (gen i f)) u w -
        rowsL (block ρ κ B.M w.1) (u w) := by
  rw [error, defect, ← sub_add, map_sub, map_add, row_act_col]
  refine congrArg₂ (· - ·) (congrArg (fun v => row ρ v + _) ?_)
    (mat_col ρ κ (cx (B.M w.1)) (u w))
  rw [diff_clm _ _ hu, map_sub]
  exact congrArg (· - _) (pd_clm _ ((col κ).restrictScalars ℝ) hu)

end Route

/-! ## Slice gains for blocks -/

lemma Joint.sel {u : ℋ (Profile BIndex)} (hu : Joint D t m u) :
    Joint D t m (sel ρ u) :=
  fun _ hy => (hu _ hy).clm ((row ρ).restrictScalars ℝ)

section
omit [Epoch]

lemma bd_row {v : ℋ BV} (h : K.Bd m v) : K.Bd m (row ρ v) :=
  h.fixL ((row ρ).restrictScalars ℝ)

lemma bd_col {v : ℋ (Vec ι)} (h : K.Bd m v) : K.Bd m (col ρ v) :=
  h.fixL ((col ρ).restrictScalars ℝ)

lemma bd_rows {v : ℋ BV} (hc : K.Bd m (row .c v))
    (hy : K.Bd m (row .y v)) (hx : K.Bd m (row .x v)) : K.Bd m v :=
  (((bd_col _ hc).add (bd_col _ hy)).add (bd_col _ hx)).congr
    (by evt []; exact split_vector _)

def submatrixL {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {i j : Type}
    [Fintype i] [Fintype j] (ρ : ι → i) (κ : μ → j) :
    Matrix i j E →L[ℝ] Matrix ι μ E where
  toFun M := M.submatrix ρ κ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.matrix_submatrix _ _

end

lemma Seal.block {a : ℋ (Symbol BIndex BIndex)} (h : Seal P t m a) :
    Seal P t m (block ρ κ a) :=
  fun _ hw => (h _ hw).clm (submatrixL ρ κ)

abbrev diagonal [Cur] (i : ℤ) (f : LF) : Symbol ι ι :=
  block ρ ρ (gen i f)

abbrev centerM [Cur] (P : Probe) := block ρ ρ (route P).M

/-- Block version of `gain`, by injecting into the column, reading back the row,
and using the formula `Route.error_col` (scalar part compressed by `row ∘ col`).
Used for diagonal blocks (`Tested.residual`) and also to bound the
off-diagonal action (`Tracks.separate`). -/
lemma cross [Ground] [Ladder] (i : ℋ ℤ) (ht : Safe P t) (hf : Good f)
    {u : ℋ (Profile μ)} (hu : Joint D t n u) (hs : Sup D m (part u t)) (hy : D.has y) :
    K.Bd (m - 0.10*q) (
      row ρ (col κ (pd (.inl ()) u (t, y) - (route P).diff u (t, y))) +
        (route P).act (block ρ κ (gen i f)) u (t, y) -
        rowsL (block ρ κ (route P).M t) (u (t, y))) := by
  have h : Joint D t n (fun w => col κ (u w)) :=
    fun _ hy => (hu _ hy).clm ((col κ).restrictScalars ℝ)
  refine (bd_row ρ (gain ht i hf h (fun _ hy => bd_col _ (hs _ hy)) hy)).congr ?_
  evt [hu.reg hy] with d
  exact Route.error_col _ _ _ _ _ d

/-! ## Stability

`Tested` specifies a profile at a slice, with defect budget `n`.
Stability is by the comoving error contraction with spatial interpolation,
and leading matrix propagator bounds.
-/

structure Tested (P : Probe) (D : Labels) (i : ℋ ℤ) (f : ℋ LF)
    (n : ℝ) (t : ℋ ℝ) (u : ℋ (Profile ι)) : Prop where
  safe : Safe P t
  good : Good f
  joint : Joint D t budget u
  defect : Sup D n (part ((route P).defect (diagonal ρ i f) u) t)

variable {ρ κ} {e : ℝ}

namespace Tested

/-- Treat the difference from central block evolution as additive source.
It is controlled at the target cost as soon as the profile cost comes
within one gain (even from slice sup control). -/
lemma residual [Ground] [Ladder] (h : Tested ρ P D i f n t u)
    (hi : Function.Injective ρ) (he : n ≤ e)
    (hu : Sup D (e + 0.10*q) (part u t)) (hy : D.has y) :
    K.Bd e (pd (.inl ()) u (t, y) - rowsL (centerM ρ P t) (u (t, y))) := by
  have hgain := cross ρ ρ i h.safe h.good h.joint hu hy
  simp only [row_col ρ hi, add_sub_cancel_right] at hgain
  refine (((h.defect _ hy).mono he).add hgain).congr ?_
  evt []
  unfold part Route.defect diagonal centerM
  abel

lemma mono (h : Tested ρ P D i f n t u) (le : n ≤ e) :
    Tested ρ P D i f e t u :=
  { h with defect := fun _ hy => (h.defect _ hy).mono le }

end Tested

variable (ρ)

def TestedOn (P : Probe) (D : Labels) (i : ℋ ℤ) (f : ℋ LF)
    (n : ℝ) (s t : ℋ ℝ) (u : ℋ (Profile ι)) : Prop :=
  ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Tested ρ P D i f n r u

lemma coeff_minor [Ground] (hs : Safe P s) (ht : Safe P t) :
    Ev (MatCoeff (centerM ρ P) s t) :=
  (coeff hs ht).mono fun h r hr =>
    (submatrixL (E := ℝ) ρ ρ).contDiff.comp_contDiffAt r (h r hr)

namespace TestedOn
open StableAttractors.Extensions
variable {ρ}

lemma start (h : TestedOn ρ P D i f n s t u) :
    Tested ρ P D i f n s u := h _ left_ev

lemma stop (h : TestedOn ρ P D i f n s t u) :
    Tested ρ P D i f n t u := h _ right_ev

omit [Epoch] in
/-- Variation of constants, priced by an external function. -/
private lemma walk {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℋ (ℝ → E →L[ℝ] E)} {X V : ℋ (ℝ → E)}
    (p : (ℋ ℝ) → ℝ)
    (coeff : Ev (Coeff A s t)) (width : K.Bd 0 (t - s))
    (hp : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → K.Bd (p t - p r) (prop A r t))
    (step : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      Ev (HasDerivAt X (V r) r) ∧ K.Bd (p r) (V r - A r (X r)))
    (init : K.Bd (p s) (X s)) :
    K.Bd (p t) (X t) := by
  let x : ℋ (ℝ → E) := fun r => prop A r t (X r)
  have hx : K.Bd (p t) (x s) := by unfold x; estonly [hp s left_ev, init]
  have move : K.Bd (p t) (x t - x s) := by
    refine (width.mvt_gap ?_).mono (zero_add _).le
    intro r hr
    refine ⟨prop A r t (V r - A r (X r)), ?_, ?_⟩
    · evt [coeff, hr, (step _ hr).1] with c h d
      simpa only [neg_apply, ContinuousLinearMap.comp_apply, map_sub,
        neg_add_eq_sub] using (c.mono h right_mem_uIcc).hasDerivAt_left.clm_apply d
    · estonly [hp _ hr, (step _ hr).2]
  simpa only [sub_add_cancel, x, prop_self, ContinuousLinearMap.id_apply] using move.add hx

variable [Ground] [Ladder]

/-- One gain rung along a single label. -/
lemma rung [DecidableEq ι] (h : TestedOn ρ P D i f n s t u)
    (hi : Function.Injective ρ)
    (p : (ℋ ℝ) → ℝ) (floor : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → n ≤ p r)
    (hp : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → K.Bd (p t - p r) (matProp (centerM ρ P) r t))
    (coarse : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Sup D (p r + 0.10*q) (part u r))
    (hy : D.has y) (init : K.Bd (p s) (u (s, y))) :
    K.Bd (p t) (u (t, y)) := by
  have hc := coeff_minor ρ h.start.safe h.stop.safe
  refine walk (X := fun r => u (r, y)) (V := fun r => pd (.inl ()) u (r, y)) p
    (hc.mono complex_coeff) (damped h.start.safe h.stop.safe).width
    (fun r hr => bd_prop (coeff_minor _ (h r hr).safe h.stop.safe) (hp r hr)) ?_ init
  intro r hr
  exact ⟨((h r hr).joint.reg hy).mono DifferentiableAt.along_left,
    (h r hr).residual hi (floor _ hr) (coarse _ hr) hy⟩

/-- Stability. Cost `p` allowed to vary: to use the damping of the gauge
block we want to allow higher cost early on. -/
lemma reach [DecidableEq ι] (h : TestedOn ρ P D i f n s t u)
    (hi : Function.Injective ρ)
    (p : (ℋ ℝ) → ℝ) (floor : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → n ≤ p r)
    (hp : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ v : ℋ ℝ, Ev (v ∈ uIcc s r) →
      K.Bd (p r - p v) (matProp (centerM ρ P) v r))
    (init : Sup D (p s) (part u s)) :
    Sup D (p t) (part u t) := by
  -- Descend in excess cost. `Try` budgets every slice of the segment.
  let Try (b : ℝ) := ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Sup D (p r + b) (part u r)
  suffices done : Try 0 by simpa using done _ right_ev
  refine arch_back Try (d := 0.10*q) (by price) (budget - n) ?_ ?_
  · exact fun b hb r hr _ hy =>
      ((h r hr).joint.part.bd hy).mono (by linarith only [floor r hr, hb])
  intro b hb ih r hr y hy
  have sub (v : ℋ ℝ) (hv : Ev (v ∈ uIcc s r)) : Ev (v ∈ uIcc s t) := by
    evt [hr, hv]
    exact uIcc_subset_uIcc_left hr hv
  exact rung (fun v hv => h _ (sub v hv)) hi (fun v => p v + b)
    (fun v hv => (floor v (sub v hv)).trans (le_add_of_nonneg_right hb))
    (fun v hv => by simpa using hp r hr v hv)
    (fun v hv => by simpa only [add_assoc] using ih v (sub v hv))
    hy ((init _ hy).mono (le_add_of_nonneg_right hb))

/-- Constant-price case. -/
lemma steady [DecidableEq ι] (h : TestedOn ρ P D i f n s t u)
    (hi : Function.Injective ρ)
    (hp : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ v : ℋ ℝ, Ev (v ∈ uIcc s r) →
      K.Bd 0 (matProp (centerM ρ P) v r))
    (init : Sup D n (part u s)) :
    Sup D n (part u t) :=
  h.reach hi (fun _ => n) (fun _ _ => le_rfl) (by simpa only [sub_self] using hp) init

lemma full {u : ℋ (Profile BIndex)} (h : TestedOn id P D i f n s t u)
    (leg : Leg P s t) (init : Sup D n (part u s)) :
    Sup D n (part u t) :=
  h.steady Function.injective_id (fun _ hr _ hv => ((leg.left hr).right hv).prop) init

omit [Ladder] in
private lemma prop_y (hs : Safe P s) (ht : Safe P t) :
    K.Bd 0 (matProp (centerM .y P) s t) :=
  (gentle hs ht).phys s t left_ev right_ev

section
variable {u : ℋ (Profile (Fin 2))}

/-- Physical block stability even on long backward segments. -/
lemma phys (h : TestedOn .y P D i f n s t u) (init : Sup D n (part u s)) :
    Sup D n (part u t) :=
  h.steady inj_y (fun _ hr _ hv =>
    prop_y (h.start.safe.segment (h _ hr).safe hv) (h _ hr).safe) init

/-- Similar, for improving by one rung along just one label. -/
lemma phys_along (h : TestedOn .y P D i f n s t u)
    (hb : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Sup D e (part u r))
    (he : e - 0.10*q ≤ n) (hy : D.has y)
    (init : K.Bd n (u (s, y))) :
    K.Bd n (u (t, y)) :=
  h.rung inj_y (fun _ => n) (fun _ _ => le_rfl)
    (fun _ hr => by simpa using prop_y (h _ hr).safe h.stop.safe)
    (fun _ hr _ hy => (hb _ hr _ hy).mono (sub_le_iff_le_add.mp he))
    hy init

end

omit [Ladder] in
private lemma prop_c (h : Leg P s t) : K.Bd 0 (matProp (centerM .c P) s t) := by
  rcases h.len with le | short
  · refine Scale.Bd.zero_iff.mpr
      (((gentle h.start h.stop).constraint s t left_ev right_ev le).trans (.of_le ?_))
    evt [le]
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_one, Real.exp_le_one_iff]
    linarith only [le]
  · exact Damping.short_matrix short (coeff_minor _ h.start h.stop)
      (fun _ hr => (h.atSeg hr).M_ord.clm (submatrixL .c .c))

variable {u : ℋ (Profile (Fin 4))}

lemma constr (h : TestedOn .c P D i f n s t u)
    (leg : Leg P s t) (init : Sup D n (part u s)) :
    Sup D n (part u t) :=
  h.steady inj_c (fun _ hr _ hv => prop_c ((leg.left hr).right hv)) init

/-- Damped block. No data assumption beyond the built-in profile budget;
long flight. -/
lemma gauge (h : TestedOn .x P D i f n 0 probeEnd u) (hn : -2*b ≤ n) :
    Sup D n (part u probeEnd) := by
  have le := ((flight P).late 0).mono fun h => h.le
  -- Attach to each point the rate of exp(90t).
  have rate (r : ℋ ℝ) (hr : Safe P r) :
      ∃ e, K.Mag e (Real.exp r ^ 90) := by
    obtain ⟨ℓ, st⟩ := hr.station
    exact ⟨_, st.exp.pow 90⟩
  choose! e he using rate
  have start := he 0 h.start.safe
  have stop := he probeEnd h.stop.safe
  have e0 : e 0 = 0 := start.unique (by simpa using K.const_mag (one_ne_zero (α := ℝ)))
  have eT := stop.unique ((terminal P).exp.pow 90)
  -- Cost n at detection; grant extra cost at each earlier time.
  let p (r : ℋ ℝ) := n + e probeEnd - e r
  have floor (r : ℋ ℝ) (hr : Ev (r ∈ uIcc 0 probeEnd)) : n ≤ p r := by
    have heT : e r ≤ e probeEnd := (he r (h _ hr).safe).lo.le
      (stop.bd.mono_left (by
        evt [le, hr]
        rw [uIcc_of_le le] at hr
        simp only [norm_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        gcongr; exact hr.2))
    unfold p
    linarith only [heT]
  have hp0 : budget ≤ p 0 := by
    unfold p
    rw [e0, eT]
    price [hn]
  suffices ht : Sup D (p probeEnd) (part u probeEnd) by simpa [p] using ht
  refine h.reach inj_x p floor ?_ (fun _ hy => (h.start.joint.part.bd hy).mono hp0)
  intro r hr v hv
  have hvr : Ev (v ≤ r) := by
    evt [le, hr, hv]
    rw [uIcc_of_le le] at hr
    rw [uIcc_of_le hr.1] at hv
    exact hv.2
  have sr := (h r hr).safe
  have sv := h.start.safe.segment sr hv
  refine Scale.Bd.of_dom (((gentle sv sr).gauge _ _ left_ev right_ev hvr).trans ?_)
  rw [show p r - p v = e v - e r by unfold p; ring]
  refine (((he v sv).div (he r sr)).bd.congr (Ev.all ?_)).dom
  intro
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
  congr 1
  push_cast
  ring

end TestedOn

/-! ## Silences and synchronization -/

def Blank (P : Probe) (t : ℋ ℝ) (a : ℋ (Sym3 ι μ)) : Prop :=
  ∀ w : ℋ Z3, Cell P t w → K.Negl (a w)

section
variable {a : ℋ (Sym3 ι μ)} {u v w' : ℋ (PlaneV μ)}

lemma Sup.add (hu : Sup D m u) (hv : Sup D m v) :
    Sup D m (u + v) := fun _ hy => (hu _ hy).add (hv _ hy)

lemma Sup.mono (hu : Sup D m u) (le : m ≤ n) : Sup D n u := fun _ hy => (hu _ hy).mono le

lemma Sup.congr (hu : Sup D m u) (he : Ev (u = v)) : Sup D m v :=
  fun _ hy => (hu _ hy).congr (he.mono fun h => congrFun h _)

lemma Sup.trans (hu : Sup D m (u - v)) (hv : Sup D m (v - w')) : Sup D m (u - w') := by
  simpa only [sub_add_sub_cancel] using hu.add hv

lemma Sup.strip (h : Sup D m (u - v)) (hv : Sup D m v) : Sup D m u := by
  simpa only [sub_add_cancel] using h.add hv

lemma Silent.sup (hu : Silent D u) : Sup D m u := fun _ hy => hu _ hy m

lemma silent (hu : ∀ m, Sup D m u) : Silent D u := fun _ hy m => hu m _ hy

lemma Silent.add (hu : Silent D u) (hv : Silent D v) :
    Silent D (u + v) := silent fun _ => hu.sup.add hv.sup

lemma Silent.symm (h : Silent D (u - v)) : Silent D (v - u) := by
  simpa only [neg_sub] using (show Silent D (-(u - v)) from fun _ hy => (h _ hy).neg)

lemma Silent.trans (h : Silent D (u - v)) (h' : Silent D (v - w')) : Silent D (u - w') :=
  silent fun _ => h.sup.trans h'.sup

lemma Silent.strip (h : Silent D (u - v)) (hv : Silent D v) : Silent D u :=
  silent fun _ => h.sup.strip hv.sup

lemma Blank.bound (ha : Blank P t a) : Bound P t m a := fun _ hw => ha _ hw m

variable [Ladder]

lemma Silent.restrict (hu : Silent Y u) : Silent D u := fun _ hy => hu _ (D.incl hy)

variable [Ground]

lemma Silent.T (hu : Silent D u) (ha : Bound P t m a) (ht : Safe P t) :
    Silent D ((route P).T t a u) :=
  silent fun d => ((hu.sup (m := d - m)).T ha ht).mono (by linarith)

lemma Blank.T (ha : Blank P t a) (hu : Sup D m u) (ht : Safe P t) :
    Silent D ((route P).T t a u) :=
  silent fun d => (hu.T (ha.bound (m := d - m)) ht).mono (by linarith)

lemma silent_T {b' : ℋ (Sym3 ι μ)}
    (hu : Sup D m u) (huv : Silent D (u - v))
    (hb : Bound P t n b') (hab : Blank P t (a - b')) (ht : Safe P t) :
    Silent D ((route P).T t a u - (route P).T t b' v) := by
  simpa only [Route.T_sub_left, Route.T_sub, sub_add_sub_cancel]
    using (hab.T hu ht).add (huv.T hb ht)

end

lemma Sup.sel {u : ℋ (PlaneV BIndex)} (hu : Sup D m u) :
    Sup D m (sel ρ u) := fun _ hy => bd_row _ (hu _ hy)

lemma Silent.sel {u : ℋ (PlaneV BIndex)} (hu : Silent D u) :
    Silent D (sel ρ u) := silent fun _ => hu.sup.sel ρ

lemma Joint.sub (hu : Joint D t m u) (hv : Joint D t m v) :
    Joint D t m (u - v) := fun _ hy => (hu _ hy).sub (hv _ hy)

variable {ρ}

lemma Tested.sub (hu : Tested ρ P D i f n t u) (hv : Tested ρ P D i f n t v) :
    Tested ρ P D i f n t (u - v) := by
  refine ⟨hu.safe, hu.good, hu.joint.sub hv.joint, fun y hy =>
    ((hu.defect _ hy).sub (hv.defect _ hy)).congr ?_⟩
  evt [hu.joint.reg hy, hv.joint.reg hy] with h₁ h₂
  exact (Route.defect_sub _ _ h₁ h₂).symm

variable [Ladder]

namespace Tracks

variable {u v : ℋ (Profile BIndex)} (h : Tracks P i f u)
include h

lemma joint (ht : Safe P t) : Joint Y t budget u := h.reg.joint ht

lemma partOn (ht : Safe P t) : Y.On budget (part u t) := (h.joint ht).part

lemma add (hv : Tracks P i f v) : Tracks P i f (u + v) := by
  refine ⟨h.good, h.reg.add hv.reg, ?_⟩
  intro t ht y hy
  refine ((h.eqn ht hy).add (hv.eqn ht hy)).congr ?_
  evt [(h.joint ht).reg hy, (hv.joint ht).reg hy] with h₁ h₂
  exact (Route.defect_add _ _ h₁ h₂).symm

lemma test (ht : Safe P t) : Tested id P D i f n t u where
  safe := ht
  good := h.good
  joint _ hy := h.joint ht _ (D.incl hy)
  defect _ hy := h.eqn ht (D.incl hy) n

variable [Ground]

/-- Cost at start recharges even the full profile jets at destination:
apply slice stability throughout a zone, then interpolation. -/
lemma recharge (leg : Leg P s t) (init : Sup D n (part u s)) :
    Joint D t n u := by
  let future : Zone K cap ℝ :=
    ⟨Leg P s, fun h hr => h.move (hr.mono (by price))⟩
  have hu : (future.prod D.toZone).On budget u :=
    fun _ hw => h.reg _ ⟨hw.1.stop, D.incl hw.2⟩
  have full {r : ℋ ℝ} (leg : Leg P s r) : Sup D n (part u r) :=
    TestedOn.full (fun _ hr => h.test (leg.atSeg hr)) leg init
  have on_ := hu.renew (n := n) (fun _ hw => full hw.1 _ hw.2)
  exact fun _ hy => on_ _ ⟨leg, hy⟩

lemma negl (leg : Leg P s t) (init : Silent D (part u s)) :
    Silent D (part u t) :=
  silent fun _ => (h.recharge leg init.sup).part.sup

variable {i' : ℋ ℤ} {g : ℋ LF}

lemma also (ht : Safe P t) (hg : Good g)
    (he : Blank P t (slice (gen i f) t - slice (gen i' g) t)) :
    Tested id P Y i' g n t u := by
  refine ⟨ht, hg, h.joint ht, fun y hy => ?_⟩
  refine ((h.eqn ht hy n).add ((he.T (h.partOn ht).sup ht).sup y hy)).congr ?_
  evt []
  change (route P).defect _ _ (t, y) + (route P).T t _ _ y =
    (route P).defect (gen i' g) u (t, y)
  simp only [Route.defect, Route.act, Route.T_sub_left, Pi.sub_apply]
  abel

/-- Synchronization when generators agree on the cells of the leg
(modulo negligible terms). -/
lemma sync (hv : Tracks P i' g v) (leg : Leg P s t)
    (he : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      Blank P r (slice (gen i f) r - slice (gen i' g) r))
    (init : Silent Y (part u s - part v s)) :
    Silent Y (part u t - part v t) :=
  silent fun n => by
    have d : TestedOn id P Y i' g n s t (u - v) :=
      fun _ hr => (h.also (leg.atSeg hr) hv.good (he _ hr)).sub (hv.test (leg.atSeg hr))
    exact d.full leg init.sup

end Tracks

/-! ## Clean cascade -/

/-- Constraint leakage is small enough at target exponent `n`. -/
def Filters (f : ℋ LF) (n : ℝ) : Prop :=
  ∃ m, EulerClean 20 m f ∧ m + 100*q + budget ≤ n

/-- A tracking solution with constraints already small through the core. -/
structure Filtered (P : Probe) (i : ℋ ℤ) (f : ℋ LF) (u : ℋ (Profile BIndex)) (n : ℝ) :
    Prop extends Tracks P i f u where
  filters : Filters f n
  small {t : ℋ ℝ} : Safe P t → Core t → Sup Y n (part (sel .c u) t)

variable {u v : ℋ (Profile BIndex)}

-- Couplings

def between [Cur] (P : Probe) (ρ : ι → BIndex) (κ : μ → BIndex) (i : ℤ) (f : LF)
    (u : Profile BIndex) (t : ℝ) : PlaneV ι :=
  part ((route P).act (block ρ κ (gen i f)) (sel κ u)) t

namespace Tracks
variable (ρ κ) (h : Tracks P i f u)
include h

/-- A diagonal block of a true solution: to control its defect,
it suffices to control off-diagonal inputs. -/
lemma off (ht : Safe P t)
    (hoff : Sup Y n (between P ρ .c i f u t + between P ρ .y i f u t +
      between P ρ .x i f u t - between P ρ ρ i f u t)) :
    Tested ρ P Y i f n t (sel ρ u) := by
  refine ⟨ht, h.good, (h.joint ht).sel _, fun y hy =>
    ((bd_row ρ (h.eqn ht hy n)).add (hoff _ hy)).congr ?_⟩
  evt [(h.joint ht).reg hy] with d
  simp only [← Route.defect_sel _ _ _ d, Pi.add_apply, Pi.sub_apply, between, part,
    sub_add_sub_cancel]
  rfl

variable [Ground]

/-- Off-diagonal couplings do not increase cost. -/
lemma separate (ht : Safe P t) (hne : ∀ i j, ρ i ≠ κ j)
    (hκ : Sup Y n (part (sel κ u) t)) :
    Sup Y n (between P ρ κ i f u t) := by
  intro y hy
  have hb : K.Bd 0 (rowsL (block ρ κ (route P).M t)) :=
    Scale.Bd.zero_iff.mpr ((ht.M_ord.clm (submatrixL ρ κ)).clm rowsL).of_ordinary
  have hc := cross ρ κ i ht h.good ((h.joint ht).sel κ) hκ hy
  simp only [row_miss ρ κ hne, zero_add] at hc
  have hb' : K.Bd n (rowsL (block ρ κ (route P).M t) (part (sel κ u) t y)) := by
    estonly [hb, hκ _ hy]
  exact ((hc.mono (by price)).add hb').congr (Ev.all (sub_add_cancel ..))

/-- Upper off-diagonal blocks are small by branch leakage. -/
lemma leak (hf : Filters f n) (ht : Safe P t) (hc : Core t)
    (bound : ∀ {m} {R : Patch qScope}, R.Fits (current i f) → R.Clean m (current i f) →
      K.Bd (m + 100*q) (block ρ κ (gen i f) R.z)) :
    Sup Y n (between P ρ κ i f u t) := by
  obtain ⟨m, hf, le⟩ := hf
  obtain ⟨ℓ, st⟩ := ht.station
  have hb : Bound P t (m + 100*q) (slice (block ρ κ (gen i f)) t) :=
    fun _ hw => bound (R := st.patch.atBox (st.box hw)) ((st.fits i h.good).atBox (st.box hw))
      ((st.clean i hc h.good hf).atBox (st.box hw))
  exact (((h.joint ht).sel κ).part.sup.T hb ht).mono le

lemma test_c (hf : Filters f n) (ht : Safe P t) (hc : Core t) :
    Tested .c P Y i f n t (sel .c u) := by
  apply h.off _ ht
  simp only [add_assoc, add_sub_cancel_left]
  exact (h.leak .c .y hf ht hc (fun a b => a.leak_cy b)).add
    (h.leak .c .x hf ht hc (fun a b => a.leak_cx b))

/-- A small constraint input stays small. -/
lemma filtered (hf : Filters f n) (init : Sup Y n (part (sel .c u) (timeQ prev))) :
    Filtered P i f u n where
  toTracks := h
  filters := hf
  small ht hc := by
    have leg := Leg.launch ht prev
    exact TestedOn.constr (fun _ hr =>
      h.test_c hf (leg.atSeg hr) ((Core.launch prev).segment hc hr)) leg init

end Tracks

namespace Filtered

variable (h : Filtered P i f u n)
include h

lemma add (hv : Filtered P i f v n) : Filtered P i f (u + v) n where
  toTracks := h.toTracks.add hv.toTracks
  filters := h.filters
  small ht hc := (h.small ht hc).add (hv.small ht hc)

variable [Ground]

/-- Filtered physical row solves its own equation, to the same tolerance
as constraint quietness. -/
lemma test_y (ht : Safe P t) (hc : Core t) : Tested .y P Y i f n t (sel .y u) := by
  apply h.off _ ht
  simp only [add_sub_right_comm (_ + _), add_sub_cancel_right]
  exact (h.separate .y .c ht (by intro _ _ h; cases h) (h.small ht hc)).add
    (h.leak .y .x h.filters ht hc (fun a b => a.leak_yx b))

lemma physical (le : n ≤ e)
    (init : Sup Y e (part (sel .y u) (timeQ prev))) (ht : Safe P t) (hc : Core t) :
    Sup Y e (part (sel .y u) t) :=
  TestedOn.phys (fun _ hr => (h.test_y ((launch P prev).safe.segment ht hr)
    ((Core.launch prev).segment hc hr)).mono le) init

lemma test_x (le : n ≤ e) (ht : Safe P t) (hc : Core t)
    (hy : Sup Y e (part (sel .y u) t)) :
    Tested .x P Y i f e t (sel .x u) := by
  apply h.off _ ht
  simp only [add_sub_cancel_right]
  exact (h.separate .x .c ht (by intro _ _ h; cases h) ((h.small ht hc).mono le)).add
    (h.separate .x .y ht (by intro _ _ h; cases h) hy)

/-- If additionally the physical row is quiet on the reference slice (`timeQ false`),
then all rows are quiet at detection. -/
lemma detect (le : n ≤ e) (he : -2*b ≤ e)
    (init : Sup Y e (part (sel .y u) (timeQ false))) :
    Sup Y e (part u probeEnd) := by
  have ht := (terminal P).safe
  have hc : Core probeEnd := .through (by evt []; exact le_rfl)
  have tx : TestedOn .x P Y i f e (timeQ false) probeEnd (sel .x u) := by
    intro r hr
    have a := (launch P false).safe.segment ht hr
    have c := (Core.launch false).segment hc hr
    exact h.test_x le a c (h.physical le init a c)
  have hx := tx.gauge he
  intro y hy
  exact bd_rows ((h.small ht hc y hy).mono le) (h.physical le init ht hc y hy) (hx y hy)

end Filtered

/-! ## Static profiles -/

section
omit [Epoch] [Ladder]

lemma button_dormant {y : X 3} (hy : 2 < ‖y‖) : button y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [← len_sq_dot]
  nlinarith only [hy.trans_le (norm_le_len y)]

lemma button_sleeps (hy : ¬ K.Bd (-m) y) :
    Ev ((fun y => button (K.val ^ m • y)) =ᶠ[𝓝 y] 0) := by
  apply Patch.ev_nhds (K := K) (b := -m)
  intro z hz
  have h : ¬ Ev (‖K.val ^ m • z‖ ≤ 2) := fun h => hy (by vdom [h, hz])
  exact (Ev.not_iff.mpr h).mono fun h => button_dormant (not_le.mp h)

lemma button_sym (m : ℝ) (y : ℋ (X 3)) :
    K.Sym m 0 (fun y => button (K.val ^ m • y)) y := by
  by_cases hy : K.Bd (-m) y
  · simp only [Scale.Sym, Real.rpow_zero]
    unfold button dotProduct
    exact Gauge.Drift.smoothTransition (by estonly [hy])
  · exact Gauge.Sym.zero.congr (button_sleeps hy)

end

/-- Outer region. Payloads and solutions negligible here; strictly
inside, `clip` is identically one locally. -/
def Away : Labels where
  has y := Y.has y ∧ ¬ K.Bd (-0.42*q) y
  move h hd := ⟨Y.move h.1 hd, fun hy => h.2 (by vdom [hd, hy])⟩
  size h := h.1

omit [Ladder] in
lemma clip_sym (y : ℋ (X 3)) : K.Sym (0.415*q) 0 clip y :=
  button_sym ..

lemma clip_outer (hy : ¬ Y.has y) : Ev (clip =ᶠ[𝓝 y] 0) :=
  button_sleeps (fun h => hy (h.mono (by price)))

lemma clip_inner (hy : K.Bd (-0.42*q) y) : Ev (clip y = 1) := by
  let d : ℋ ℝ := (K.val ^ (0.415*q) • y) ⬝ᵥ (K.val ^ (0.415*q) • y)
  have hd : K.Bd (-0.01*q) d := by unfold d dotProduct; estonly [hy]
  have h : Ev (1 ≤ 2 - d) := by vdom [hd]
  exact h.mono fun h => Real.smoothTransition.one_of_one_le h

lemma clip_close {v : ℋ (Vec ι)} (hy : Y.has y) (hv : Away.has y → K.Negl v) :
    K.Negl (clip y • v - v) := by
  by_cases h : K.Bd (-0.42*q) y
  · exact Scale.Negl.zero.congr ((clip_inner h).mono fun e => by rw [e, one_smul, sub_self])
  · have hv := hv ⟨hy, h⟩
    exact ((clip_sym y).kval.modt.smul_negl hv).sub hv

lemma seed_on (P : Probe) : Y.On 0 (seedP P) := by
  intro y _
  unfold seedP seed
  estonly [button_sym (0.42*q) y]

lemma seed_outer (hy : Away.has y) : Ev (seed y = 0) := by
  refine (button_sleeps (m := 0.42*q) (y := y) ?_).mono fun h => h.self_of_nhds
  exact fun h => hy.2 (h.mono (by price))

lemma seed_silent (P : Probe) : Silent Away (seedP P) := by
  intro y hy
  refine Scale.Negl.zero.congr ?_
  evt [seed_outer hy] with e
  simp [seedP, e]

omit [Ladder] in
lemma seed_origin [Cur] : seed 0 = 1 := by
  simp [seed, button]

omit [Epoch] [Ladder] in
lemma yOnly_eq (p : Pol) : yOnly p = col .y p := by
  funext i; rcases i with i | i | i <;> simp [col_apply, yOnly, BIndex.y]

def backSeed [Cur] (P : Probe) (y : X 3) := yOnly (seedP P y)

lemma backSeed_on (P : Probe) : Y.On 0 (backSeed P) := by
  unfold backSeed
  simp only [yOnly_eq]
  exact fun _ hy => (seed_on P _ hy).clm ((col .y).restrictScalars ℝ)

lemma backSeed_silent (P : Probe) : Silent Away (backSeed P) := by
  intro y hy
  unfold backSeed
  simp only [yOnly_eq]
  exact fun e => bd_col _ (seed_silent P y hy e)

namespace Back
variable [Ground] (P : Probe)

private lemma pair :
    Tracks P 0 0 (back P) ∧ Silent Y (part (back P) 0 - backSeed P) :=
  solve P false 0 zero_good ((backSeed_on P).mono (by price))

lemma tracks : Tracks P 0 0 (back P) := (pair P).1
lemma init : Silent Y (part (back P) 0 - backSeed P) := (pair P).2

lemma silent (ht : Safe P t) : Silent Away (part (back P) t) :=
  (tracks P).negl (Leg.launch ht false) ((init P).restrict.strip (backSeed_silent P))

lemma reg : (region P).On 0 (back P) :=
  fun _ hw =>
    (tracks P).recharge (Leg.launch hw.1 false)
      ((init P).sup.strip (backSeed_on P).sup) _ hw.2

lemma phys (ht : Safe P t) : Y.On 0 (part (sel .y (back P)) t) :=
  (((reg P).joint ht).sel _).part

lemma phys_init : Silent Y (part (sel .y (back P)) 0 - seedP P) :=
  (init P).sel .y

lemma filtered (hf : Filters 0 n) : Filtered P 0 0 (back P) n := by
  refine (tracks P).filtered (prev := false) hf (fun y hy => ?_)
  refine (bd_row BIndex.c (init P _ hy n)).congr ?_
  evt []
  funext j
  change row .c _ j = (back P (0, y)) (.c j)
  simp [row_apply, part, backSeed, yOnly, BIndex.c]

end Back

section
variable [Ground]

lemma payload_on (P : Probe) (prev : Bool) : Y.On 0 (payload P prev) := by
  cases prev <;> by_cases h : P.trip <;> simp only [payload, h, ↓reduceIte]
  · exact seed_on P
  · exact fun _ hy => (seed_on P _ hy).neg
  · exact .zero
  · exact Back.phys P (launch P true).safe

lemma payload_silent (P : Probe) (prev : Bool) : Silent Away (payload P prev) := by
  cases prev <;> by_cases h : P.trip <;> simp only [payload, h, ↓reduceIte]
  · exact seed_silent P
  · exact fun _ hy => (seed_silent P _ hy).neg
  · exact fun _ _ => .zero
  · exact (Back.silent P (launch P true).safe).sel .y

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q
