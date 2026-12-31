module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate

/-!
# Bootstrap and slack

First of the internal modules proving `Wedge.Deep.energy`.

Aim for the two-cost estimate at order j. The energy proof at this step may
exploit the estimate below j. We interpolate **up** from those lower orders:
crude estimates are given to arbitrary order, with worse costs. Using still
worse costs, a few extra derivatives are then available with a controlled
power loss in d per derivative. This suffices to start the energy argument
(including its initial face at a remote time) for this step.

`finish_of_step` is this reduction, allowing also some slack ε in the step.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep

set_option autoImplicit false

open scoped Dominance EvRW Price

open Gauge
open scoped Accelerate EstAuto

variable {ι : Type} {D : Deep ι}

/-! ## Basic scale facts -/

/-- Transverse slots. -/
def tr (i : Fin 2) : Fin 4 := i.succ.succ

@[elab_as_elim]
theorem slots {motive : Fin 4 → Prop} (t : motive 0) (z : motive 1)
    (y : ∀ i, motive (tr i)) : ∀ a, motive a :=
  Fin.cases t (Fin.cases z y)

def rate (D : Deep ι) (i : Fin 2) : ℝ := 1/2 - αs D.b i

section
variable (D) [Cur] (t : ℝ) (i : Fin 2)

@[simp] theorem s_t : D.s t 0 = 1 := rfl
@[simp] theorem s_z : D.s t 1 = 1 := rfl

theorem s_y : D.s t (tr i) = D.d t ^ D.rate i := by
  simp [s, tr, sVec, X.cons, tVec, rate]

@[simp] theorem costs_t : D.costs t 0 = D.R := rfl
@[simp] theorem costs_z : D.costs t 1 = D.R := rfl

theorem costs_y : D.costs t (tr i) = min (D.R / D.s t (tr i)) D.l⁻¹ := by
  simp [s, tr, sVec, X.cons, costs, twoCap]

theorem d_pos : 0 < D.d t := Real.exp_pos _

theorem s_pos (a : Fin 4) : 0 < D.s t a := by
  cases a using slots
  · exact one_pos
  · exact one_pos
  · rw [s_y]
    exact Real.rpow_pos_of_pos (D.d_pos _) _

end

variable {t r : ℋ ℝ}

theorem Time.mono (h : D.Time t) (le : Ev (r ≤ t)) : D.Time r :=
  (le.and h).mono fun h => h.1.trans h.2

section
variable (D) (t r : ℋ ℝ)

theorem dp : Ev (0 < D.d t) := .all (D.d_pos _)
theorem sp (a) : Ev (0 < D.s t a) := .all (D.s_pos ..)
theorem rise_pos : Ev (0 < D.rise t) := .all (Real.rpow_pos_of_pos (D.d_pos _) _)

theorem d_split : Ev (D.d t = D.d r * Real.exp (D.b.κ * (t-r))) := by
  evt []
  unfold d depth
  rw [← Real.exp_add]
  congr 1
  ring

end

namespace Ok
variable (ho : D.Ok)
include ho

theorem Rp : Ev (0 < D.R) := ho.R.mono (one_pos.trans_le ·)

theorem barrier : 0 < barrierExp D.b ∧ barrierExp D.b < 1/100 := by
  unfold barrierExp
  constructor
  · exact div_pos (ho.rates 0).1 (by norm_num)
  · linarith only [(ho.rates 0).2]

theorem rate_bd (i) : 1/5 ≤ D.rate i := by
  unfold rate
  price only [(ho.rates i).2]

theorem d_mono (le : Ev (r ≤ t)) : Ev (D.d r ≤ D.d t) := by
  evt [le]
  exact Real.exp_le_exp.mpr (by price only [le, ho.κ])

theorem dt (ht : D.Time t) : ¬ D.G.Dom (1 : ℋ ℝ) (D.d t) := by
  dominance only [ho.deep, D.dp t, ho.d_mono ht]

theorem rise_small (ht : D.Time t) : ¬ D.G.Dom (1 : ℋ ℝ) (D.rise t) := by
  unfold rise
  dominance only [ho.dt ht, D.dp t, ho.barrier.1]

theorem y_small (ht : D.Time t) (i) :
    D.G.Dom (D.s t (tr i)) (D.rise t) := by
  simp_rw [s_y, rise]
  dominance only [ho.dt ht, D.dp t, ho.barrier.2, ho.rate_bd i]

theorem s_bd (ht : D.Time t) (a) : D.G.Dom (D.s t a) 1 := by
  cases a using slots
  · exact .refl
  · exact .refl
  · exact (ho.y_small ht _).trans (by dominance only [ho.rise_small ht])

theorem cost_lo (ht : D.Time t) (a) : D.G.Dom D.R (D.costs t a) := by
  cases a using slots with
  | t | z => exact .refl
  | y i =>
    simp_rw [costs_y]
    dominance only [ho.Rp, ho.l, ho.width, D.sp t (tr i), ho.s_bd ht (tr i)]

theorem cost_hi (a) : D.G.Dom (D.s t a * D.costs t a) D.R := by
  cases a using slots with
  | t | z => simpa using (show D.G.Dom D.R D.R from .refl)
  | y i =>
    simp_rw [costs_y]
    dominance only [ho.Rp, ho.l, D.sp t (tr i)]

theorem size_mono (ht : D.Time t) {a b : ℝ} {p q : ℕ} (hab : b ≤ a) (hpq : p ≤ q) :
    D.G.Dom (D.size a p t) (D.size b q t) := by
  unfold size
  dominance only [ho.dt ht, D.dp t, ho.R, hab, hpq]

theorem short_d (hle : Ev (t-r ≤ 1)) : D.G.Dom (D.d t) (D.d r) := by
  evrw [D.d_split t r]
  have h : Ev (Real.exp (D.b.κ * (t-r)) ≤ Real.exp D.b.κ) := by
    evt [hle]
    apply Real.exp_le_exp.mpr
    price only [ho.κ, hle]
  dominance only [h]

theorem short_cost (hle : Ev (t-r ≤ 1)) (a) :
    D.G.Dom (D.costs r a) (D.costs t a) := by
  cases a using slots with
  | t | z => simpa using (show D.G.Dom D.R D.R from .refl)
  | y i =>
    simp_rw [costs_y, s_y]
    dominance only [ho.Rp, ho.l, D.dp t, D.dp r, ho.short_d hle, ho.rate_bd i]

theorem short_size (ht : D.Time t) (le : Ev (r ≤ t)) (hle : Ev (t-r ≤ 1)) (a p) :
    D.G.Dom (D.size a p r) (D.size a p t) := by
  have hw := ho.past ht le
  unfold size
  dominance only [D.dp t, D.dp r, hw, D.d_split t r, ho.short_d hle, ho.d_mono le]

end Ok

theorem Near.move {y z : ℋ (X 2)} (h : D.Near y)
    (h' : ¬ D.G.Dom (1 : ℋ ℝ) ‖z-y‖) : D.Near z := by
  unfold Near at *
  have e : Ev (z-D.y = (z-y) + (y-D.y)) := .all (by intro; abel)
  evrw [e]
  dominance only [h, h']

theorem Ok.graph_lip (ho : D.Ok)
    (ht : D.Time t) {y : ℋ (X 2)} (hy : D.Near y)
    {s : ℋ ℝ} (hs : Ev (s ≤ 0))
    {v : ℋ (X 2)} (hv : ¬ D.G.Dom (1 : ℋ ℝ) ‖v‖) :
    D.G.Dom (D.graph (t+s, y+v) - D.graph (t, y)) ‖(s, v)‖ := by
  have hb : D.G.Box (fun _ => 1) (s, v) ‖(s, v)‖ := by
    apply (Box.iso (.all one_ne_zero)).mpr
    dominance only
  have h : D.G.Dom (D.graph ((t, y)+(s, v)) - radPoly 1 D.graph (t, y) (s, v))
      (1 * ‖(s, v)‖ ^ 1) := by
    refine TopBound.taylor (fun p hp => ?_) hb
    have ht' : D.Time (t+p*s) := ht.mono (by
      evt [hp, hs]
      price only [hp.1, hs])
    have hy' : D.Near (y+p • v) := by
      refine hy.move ?_
      simp only [add_sub_cancel_left]
      dominance only [hv, hp.mono (fun h => h.1), hp.mono (fun h => h.2)]
    exact ((ho.graph ht' hy').lower le_top).topBound
  simpa [radPoly] using h

/-! ## Weak bootstrap -/

/-- Inward displacement, with ambiguity encoding all directions. -/
def inward (D : Deep ι) (t : ℝ) [Cur] (u : X 4) : X 4 :=
  (-(D.d t ^ 3 / D.R)) • axis (X 4) 1 - (D.d t ^ 4 / D.R) • u

theorem Ok.inward_bd (ho : D.Ok) (ht : D.Time t) (u : X 4) :
    D.G.Dom (D.inward t u) (D.d t ^ 3 / D.R) := by
  unfold inward
  dominance only [ho.dt ht]

variable {x : ℋ (X 4)}

abbrev ang (x : X 4) := X.tail (X.tail x)

/-- The dominant downward z movement pays for any decrease of the graph. -/
theorem Ok.inward_region (ho : D.Ok) (hx : D.Region x) (u : X 4) (hu : ∀ i, 0 ≤ u i)
    {p : ℋ ℝ} (hp : Ev (p ∈ Set.Icc 0 1)) :
    let x' : ℋ (X 4) := x + p • D.inward (x 0) u
    D.Region x' ∧ Ev (x' 0 ≤ x 0) ∧ Ev (x 0 - x' 0 ≤ 1) := by
  let v : ℋ (X 4) := p • D.inward (x 0) u
  have hd := ho.dt hx.time
  let r : ℋ ℝ := p * (D.d (x 0)^3 / D.R)
  have hp : Ev (0 ≤ p) ∧ Ev (p ≤ 1) := Ev.and_iff.mp hp
  have hr : D.G.Dom r 1 := by unfold r; dominance only [hp, hd, ho.R]
  have nn : Ev (0 ≤ r) := by unfold r; dominance only [hp, D.dp (x 0), ho.R]
  have step [Cur] (i) :
      v i = (if i = 1 then -r else 0) - r * D.d (x 0) * u i := by
    simp only [v, inward, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, axis_apply, r]
    split <;> ring
  have back (i) : Ev (v i ≤ if i = 1 then -r else 0) := by
    evt [nn, D.dp (x 0)] with nn hd
    rw [step]
    exact sub_le_self _ (mul_nonneg (by positivity) (hu i))
  have h (i) (hne : i ≠ 1) : D.G.Dom (v i) (r * D.d (x 0)) := by
    simp only [step, ite_eq_right hne]
    dominance only
  have ht := h 0 (by decide)
  have hy : D.G.Dom (ang v) (r * D.d (x 0)) :=
    Dom.pi fun i => h (tr i) (by fin_cases i <;> decide)
  have hn : ¬ D.G.Dom (1 : ℋ ℝ) ‖ang v‖ := by dominance only [hy, hr, hd]
  have h0 : Ev (v 0 ≤ 0) := back 0
  have le : Ev (x 0 + v 0 ≤ x 0) := h0.mono fun h => add_le_of_nonpos_right h
  refine ⟨⟨hx.time.mono le, ?_, ?_, ?_⟩, le, ?_⟩
  · change D.Near (ang x + ang v)
    apply hx.near.move
    simpa only [add_sub_cancel_left]
  · change D.G.Dom (x 1 + v 1) 1
    simp only [step, ite_true]
    dominance only [hx.z, hr, hd]
  · have bd : Ev (-(D.graph (x 0 + v 0, ang x + ang v) - D.graph (x 0, ang x)) ≤ r) := by
      dominance only [nn, hd, ht, hy,
        ho.graph_lip hx.time (show D.Near (ang x) from hx.near) h0 hn]
    have dz : Ev (v 1 ≤ -r) := back 1
    change Ev (x 1 + v 1 ≤ D.graph (x 0 + v 0, ang x + ang v))
    evt [bd, dz, hx.below] with bd dz bl
    exact (add_le_add bl dz).trans (by linear_combination bd)
  · change Ev (x 0 - (x 0 + v 0) ≤ 1)
    simp only [sub_add_cancel_left]
    dominance only [ht, hr, hd]

abbrev Word := List (Fin 4)

/-- Product of costs for a word. -/
def bill (D : Deep ι) (I : Word) : ℋ (ℝ → ℝ) :=
  fun t => (I.map (D.costs t)).prod

@[simp] theorem bill_nil [Cur] (t : ℝ) : D.bill [] t = 1 := rfl

@[simp] theorem bill_cons [Cur] (a : Fin 4) (I : Word) (t : ℝ) :
    D.bill (a :: I) t = D.costs t a * D.bill I t := rfl

theorem Ok.bill_lo (ho : D.Ok) (ht : D.Time t) (I : Word) :
    D.G.Dom (D.R ^ I.length) (D.bill I t) := by
  simpa [bill] using Dom.list_prod I (fun i _ => ho.cost_lo ht i)

variable [Fintype ι]

/-- Single derivative estimate at all points. -/
def Bound (D : Deep ι) (m : ℝ) (I : Word) : Prop :=
  ∀ x : ℋ (X 4), D.Region x →
    D.G.Dom (pds I D.u x) (D.size m 4 (x 0) * D.bill I (x 0))

/-- Pass a bound to an inward directional derivative, via Taylor
interpolation between order zero and a high order. -/
private theorem ray_deriv (ho : D.Ok) (hf : D.Field) {I : Word} {m : ℝ}
    (h : D.Bound m I) (hx : D.Region x)
    (u : X 4) (hu : ∀ i, 0 ≤ u i) :
    D.G.Dom (fderiv ℝ (pds I D.u) x (D.inward (x 0) u)) (D.size m 4 (x 0) * D.bill I (x 0)) := by
  obtain ⟨C, hc⟩ := hf.crude
  obtain ⟨n, hn⟩ := exists_nat_gt (m-C + 2*I.length)
  have hb : D.G.Box (fun _ => D.R / D.d (x 0)^3) (D.inward (x 0) u) 1 := by
    refine (Box.iso (by dominance only [ho.Rp, D.dp (x 0)])).mpr ?_
    exact (ho.inward_bd hx.time u).trans (by dominance only)
  suffices h' : D.G.Dom (iteratedFDeriv ℝ 1 (pds I D.u) x (fun _ => D.inward (x 0) u))
      (D.size m 4 (x 0) * D.bill I (x 0)) by simpa using h'
  refine iter_ray hb (fun p hp => ?_) 1 (Nat.succ_pos n)
  let y : ℋ (X 4) := x + p • D.inward (x 0) u
  obtain ⟨hy, le, short⟩ : D.Region y ∧ Ev (y 0 ≤ x 0) ∧ Ev (x 0-y 0 ≤ 1) :=
    ho.inward_region hx u hu hp
  refine ⟨?_, (h y hy).trans ((ho.short_size hx.time le short _ _).mul
    (Dom.list_prod I fun i _ => ho.short_cost short i))⟩
  -- Top derivative from crude. Its worse d-power is paid by the order n+1,
  -- since our box cost R/d³ has one more d-loss than crude.
  have top := ((hc y hy).pds I (l := (n.succ : ℕ∞)) le_top).topBound
  refine ⟨top.reg, fun w hw => (top.bound w hw).trans ?_⟩
  simp only [List.map_const', List.prod_replicate, hw]
  refine (Dom.mul ((ho.short_size hx.time le short _ _).mul .refl) .refl).trans ?_
  unfold size
  dominance only [ho.short_d short, D.dp (x 0), D.dp (y 0), ho.dt hx.time, ho.R, hn,
    ho.bill_lo hx.time I]

/-- Take the difference of two inward derivatives: climb at cost R/d⁴. -/
theorem Bound.step (ho : D.Ok) (hf : D.Field) {I : Word} {m : ℝ}
    (h : D.Bound m I) (a : Fin 4) : D.Bound (m-4) (a :: I) := by
  intro x hx
  have ha (i) : 0 ≤ axis (X 4) a i := by rw [axis_apply]; split <;> norm_num
  have hd := (ray_deriv ho hf h hx 0 (fun _ => le_rfl)).sub (ray_deriv ho hf h hx _ ha)
  simp only [← map_sub] at hd
  simp only [inward, smul_zero, sub_zero, sub_sub_cancel, map_smul] at hd
  simp only [pds_cons, pd, bill_cons, size]
  unfold size at hd
  dominance! only [hd, ho.cost_lo hx.time a, D.dp (x 0), ho.R]

theorem Bound.mono (ho : D.Ok) {I : Word} {m m' : ℝ}
    (h : D.Bound m I) (hle : m' ≤ m) : D.Bound m' I :=
  fun x hx => (h x hx).trans ((ho.size_mono hx.time hle le_rfl).mul_right _)

theorem Field.uc (hf : D.Field) (hx : D.Region x) : UCAt ⊤ D.u x :=
  (hf.crude.choose_spec x hx).uc

/-- Bounds through J+2 sufficient to start an energy estimate through J.
`Field.rhs` then gives all the needed forcing estimates. -/
def Weak (D : Deep ι) (J : ℕ) : Prop :=
  ∀ x : ℋ (X 4), D.Region x →
    D.G.Sym (J+2) D.u x (D.costs (x 0)) (D.size (D.N+5) 4 (x 0))

/-- Climb from order j−1 to j+5. -/
theorem weak_of_lower (ho : D.Ok) (hf : D.Field) (j : ℕ)
    (ih : ∀ I : Word, I.length < j → D.Bound D.n I) : D.Weak (j+3) := by
  have climb (I : Word) (i : ℕ) (h : I.length ≤ j-1+i) :
      D.Bound (D.N+30 - 4*i) I := by
    induction I generalizing i with
    | nil =>
      intro x hx
      simp only [bill_nil, mul_one]
      exact (hf.low hx).trans (ho.size_mono hx.time (by price only) (by decide))
    | cons a I step =>
      cases i with
      | zero => simpa using (ih (a :: I) (by rw [List.length_cons] at h ⊢; omega)).mono ho ho.n
      | succ i =>
        have prev := step i (by rw [List.length_cons] at h; omega)
        exact (prev.step ho hf a).mono ho (by price only)
  intro x hx
  refine ⟨(hf.uc hx).lower le_top, fun I h _ => ?_⟩
  have h : I.length ≤ j+3+2 := by exact_mod_cast h
  exact (climb I 6 (by omega)).mono ho (show D.N+5 ≤ _ by price only) x hx

/-! ## Slack removal -/

structure Slack (D : Deep ι) (ε : ℋ ℝ) : Prop where
  pos : Ev (0 < ε)
  small : ¬ D.G.Dom (1 : ℋ ℝ) ε
  floor : D.G.Dom (D.rise D.e) (ε^1000)

omit [Fintype ι] in
theorem Slack.rise {ε : ℋ ℝ} (h : D.Slack ε) (ho : D.Ok) (ht : D.Time t) :
    D.G.Dom (D.rise t) (ε^1000) := by
  refine Dom.trans ?_ h.floor
  unfold Deep.rise
  dominance only [ho.d_mono ht, D.dp t, D.dp D.e, ho.barrier.1]

omit [Fintype ι] in
/-- A polynomial loss in a free slack variable is removable. -/
theorem Ok.remove {E : Type} [NormedAddCommGroup E] {x : ℋ E} {y : ℋ ℝ}
    (ho : D.Ok) (p : ℕ)
    (h : ∀ (ε : ℋ ℝ), D.Slack ε → D.G.Dom x (y / ε^p)) :
    D.G.Dom x y := by
  by_contra bad
  let z : ℋ ℝ := D.rise D.e + |y|/‖x‖
  have rz : Ev (z = D.rise D.e + |y|/‖x‖) := .all rfl
  have pos : Ev (0 < z) :=
    (D.rise_pos D.e).mono (fun hr => add_pos_of_pos_of_nonneg hr (by positivity))
  have hz : ¬ D.G.Dom (1 : ℋ ℝ) z := by
    dominance only [rz, ho.rise_small (t := D.e) (.all le_rfl), bad]
  let a : ℝ := (p+1001 : ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : 1000*a ≤ 1 := by unfold a; price only
  have ha₂ : (p : ℝ)*a < 1 := by unfold a; price only
  have sl : D.Slack (z^a) := by
    refine ⟨pos.mono fun h => Real.rpow_pos_of_pos h _, ?_, ?_⟩
    · dominance only [ha, hz, pos]
    · dominance only [rz, D.rise_pos D.e, hz, pos, ha₁]
  dominance only [rz, D.rise_pos D.e, bad, hz, pos, ha₂, h _ sl]

/-- Reduction: target one word, assuming the weak bound and allowing some slack. -/
theorem finish_of_step (ho : D.Ok) (hf : D.Field)
    (step : ∀ (I : Word) (ε : ℋ ℝ), D.Slack ε → D.Weak (I.length+3) →
      ∀ (x : ℋ (X 4)), D.Region x →
      D.G.Dom (pds I D.u x)
        (D.size D.n 4 (x 0) * D.bill I (x 0) / ε^(2000*(I.length+1))))
    (hx : D.Region x) :
    D.G.Sym ⊤ D.u x (D.costs (x 0)) (D.size D.n 4 (x 0)) := by
  have h (j : ℕ) (I : Word) (hj : I.length = j) : D.Bound D.n I := by
    induction j using Nat.strong_induction_on generalizing I with
    | h j ih =>
      subst j
      have weak := weak_of_lower ho hf I.length (fun I' h => ih _ h _ rfl)
      exact fun x hx => ho.remove _ fun ε hε => step I ε hε weak x hx
  exact ⟨hf.uc hx, fun I _ _ => h _ I rfl x hx⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep
