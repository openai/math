module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram.Stage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveResidual

/-!
# Recovering conormal convergence by transport

Result: `Stage.Cove.conormal`. On the ramified slab we obtained
convergence in high finite differentiability, not necessarily high
enough to divide out the `weight` on ψ₄ (its vanishing order could
be even higher). Instead recover ψ₄ by transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Convergence by transport

Recovery of convergence at the end of a characteristic. The transport
law may have a source term depending on the value of the unknown.

We pull back the final point along the base flow to the initial time,
then lift to the graph of the solution and follow the extended flow
forward. The base flow can have its domain restricted so that this lift
is always legitimate. Smooth dependence of both flows is used only
on the single reference characteristic.
-/

structure Transport (E F : Type*) where
  velocity : E → E
  source : E × F → F
  value : E → F

namespace Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {l : Filter ι} {k : ℕ∞ω} {s t : ℝ}
    (B : Transport E F) {A : ι → Transport E F}

structure Ok (x : E) : Prop where
  diff : DifferentiableAt ℝ B.value x
  law : fderiv ℝ B.value x (B.velocity x) = B.source (x, B.value x)
  cd : ContDiffAt ℝ 1 B.velocity x
  lift : ContDiffAt ℝ 1 B.source (x, B.value x)

/-- Conditions along a reference characteristic. No convergence
of the solutions themselves is assumed here. -/
structure Near (B : Transport E F) (k : ℕ∞ω) (l : Filter ι)
    (A : ι → Transport E F) (x : E) : Prop where
  ok : ∀ᶠ y in 𝓝 x, B.Ok y
  oks : ∀ᶠ z in l ×ˢ 𝓝 x, (A z.1).Ok z.2
  base : TendsCAt k l (fun i => (A i).velocity) B.velocity x
  source : TendsCAt k l (fun i => (A i).source) B.source (x, B.value x)

abbrev base : Evolution E :=
  ode (Prod.snd ⁻¹' interior {x | B.Ok x}) (fun p => B.velocity p.2)

def both (p : ℝ × E × F) := (B.velocity p.2.1, B.source p.2)

abbrev lifted := odeC B.both

def graph (x : E) := (x, B.value x)

lemma on_graph {γ : ℝ → E} {I} (h : B.base.Sol γ I) :
    B.lifted.Sol (fun u => B.graph (γ u)) I := by
  intro u hu
  obtain ⟨d, c⟩ := h u hu
  have o : B.Ok (γ u) := interior_subset d
  refine ⟨(o.cd.comp (u, B.graph (γ u)) (f := fun x : ℝ × E × F => x.2.1) contDiffAt_snd.fst).prodMk
      (o.lift.comp (u, B.graph (γ u)) (f := Prod.snd) contDiffAt_snd),
    HasDerivWithinAt.prodMk c ?_⟩
  change HasDerivWithinAt _ (B.source (γ u, B.value (γ u))) _ _
  rw [← o.law]
  exact o.diff.hasFDerivAt.comp_hasDerivWithinAt _ c

lemma good [CompleteSpace E] : B.base.Good :=
  ode_good_of_contDiffOn (isOpen_interior.preimage continuous_snd) fun p hp =>
    ((show B.Ok p.2 from interior_subset hp).cd.comp _ contDiffAt_snd).contDiffWithinAt

variable {B}

lemma formula [CompleteSpace E] [CompleteSpace F] {x}
    (h : B.base.Lives t x s) :
    (B.lifted.flow s (B.graph (B.base.flow t x s)) t).2 = B.value x := by
  obtain ⟨γ, p, rfl, e⟩ := h.exists_sol
  rw [← e]
  exact congrArg Prod.snd ((odeC_good _).eq_of_sol isPreconnected_uIcc (B.on_graph p)
    right_mem_uIcc left_mem_uIcc)

lemma endpoint [CompleteSpace E] {D : Set (ℝ × E)} {v}
    {D' : ι → Set (ℝ × E)} {w} {γ : ℝ → E} (hk : 1 ≤ k) (fin : k ≠ ω)
    (h : (ode D v).Good) (hi : ∀ i, (ode (D' i) (w i)).Good)
    (sol : (ode D v).Sol γ (uIcc s t))
    (near : ∀ u ∈ uIcc s t,
      (∀ᶠ z in l ×ˢ 𝓝 (u, γ u), z.2 ∈ D' z.1) ∧ TendsCAt k l w v (u, γ u)) :
    TendsCAt k l (fun i x => (ode (D' i) (w i)).flow s x t)
      (fun x => (ode D v).flow s x t) (γ s) ∧
      (∀ᶠ z in l ×ˢ 𝓝 (γ s), (ode (D' z.1) (w z.1)).Lives s z.2 t) ∧
      (∀ᶠ x in 𝓝 (γ s), (ode D v).Lives s x t) := by
  have e u (hu : u ∈ uIcc s t) := h.eq_of_sol isPreconnected_uIcc sol left_mem_uIcc hu
  have lives : (ode D v).Lives s (γ s) t := ⟨_, sol, rfl⟩
  obtain ⟨flow, op⟩ := h.tendsCAt_flowMap lives (l := l) (.of_forall hi) hk fin
    (fun u hu => by rw [e u hu]; exact (near u hu).1)
    (fun u hu => by rw [e u hu]; exact (near u hu).2)
  have f : ContDiffAt ℝ k (fun x => (s, x, t)) (γ s) :=
    contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
  have c := f.continuousAt.tendsto
  exact ⟨f.tendsCAt.andThen flow,
    (tendsto_fst.prodMk (c.comp tendsto_snd)).eventually op,
    c.eventually (h.isOpen_flowSet.mem_nhds lives)⟩

lemma recover [CompleteSpace E] [CompleteSpace F] {γ : ℝ → E}
    (hk : 1 ≤ k) (fin : k ≠ ω)
    (path : ∀ u ∈ uIcc s t, B.Near k l A (γ u) ∧ HasDerivAt γ (B.velocity (γ u)) u)
    (start : TendsCAt k l (fun i => (A i).value) B.value (γ s)) :
    TendsCAt k l (fun i => (A i).value) B.value (γ t) := by
  have sol : B.base.Sol γ (uIcc s t) := fun u hu =>
    ⟨mem_interior_iff_mem_nhds.mpr (path u hu).1.ok, (path u hu).2.hasDerivWithinAt⟩
  obtain ⟨fw, -⟩ := endpoint (l := l) hk fin (odeC_good _) (fun i => odeC_good (A i).both)
    (B.on_graph sol) (by
      intro u hu
      have n := (path u hu).1
      have i := contDiffAt_snd.tendsCAt (n := k) (l := l) (x := (u, B.graph (γ u)))
      have c := (i.fst.andThen n.base).prodMk (i.andThen n.source)
      exact ⟨c.eventually_contDiffAt hk (by decide), c⟩)
  -- Backward flow of the base field from the final point.
  have rev : B.base.Sol γ (uIcc t s) := by rwa [uIcc_comm]
  obtain ⟨back, lives, lives₀⟩ := endpoint (l := l) hk fin B.good (fun i => (A i).good) rev (by
    rw [uIcc_comm]
    intro u hu
    have n := (path u hu).1
    refine ⟨?_, contDiffAt_snd.tendsCAt.andThen n.base⟩
    obtain ⟨S, hS, U, hU, sub⟩ := mem_prod_iff.mp n.oks
    filter_upwards [tendsto_fst.eventually hS, tendsto_snd.snd_nhds.eventually
      (eventually_eventually_nhds.mpr hU)] with z hz hz'
    exact mem_interior_iff_mem_nhds.mpr (hz'.mono fun x hx => @sub (z.1, x) ⟨hz, hx⟩))
  have e := B.good.eq_of_sol isPreconnected_uIcc rev left_mem_uIcc right_mem_uIcc
  -- Forward flow from the graph after this backward flow.
  have up : TendsCAt k l
      (fun i x => ((A i).lifted.flow s ((A i).graph x) t).2)
      (fun x => (B.lifted.flow s (B.graph x) t).2)
      (B.base.flow t (γ t) s) := by
    rw [e]
    exact ((tendsCAt_id.prodMk start).andThen fw).snd
  exact (back.andThen up).congr (lives.mono fun _ => formula) (lives₀.mono fun _ => formula)

end Transport

/-!
## Recovering convergence of ψ₄

Use the last row as a conormal transport equation: in the derivative
of ψ₄ in the Y direction we can avoid *any* derivatives of ψ₄
on the right. The Y direction itself does not use ψ₄ either.
We do the calculation after a ramification by any positive
integral power.

Concretely, write A for a tangential matrix and μ for its (real)
last diagonal entry; then μ I − tip A annihilates the unknown
last component. Thus one obtains a transport equation for
the whole field with a source given just by derivatives of the
core, plus lower order terms. In the normal term
`core+w*conRad` only the second summand contributes to the
last row; so we may take A equal to conRad and assign the w to
the derivative itself.
-/

open Function (uncurry)

public lemma power_cd (m : ℕ) {n : ℕ∞ω} : ContDiff ℝ n (Pt.power m) :=
  (contDiff_fst.fst.prodMk (contDiff_fst.snd.pow _)).prodMk contDiff_snd

@[expose] public def up {Y : Type} (m : ℕ) (s : Y → Pt → State) (x : Y × Pt) :=
  s x.1 (x.2.power m)

namespace Ride

section
variable (i : Fin 4) (w l : ℝ) (u v : State)

def principal :=
  if i = 3 then u.conRad w l else u.symbol w l (coLeg 1 i)

def μ :=
  if i = 3 then (u.Yw w l).re else (pair (coLeg 1 i) (u.Y w l)).re

lemma μ_core : μ i w l (core u) = μ i w l u := by
  unfold μ; rw [(core_frame u).Yw, (core_frame u).Y]

lemma block_tip (a b : ℝ) (z : ℂ) :
    tip (State.symBlock a b z (tip v)) = b • tip v := by
  have c (x) : (tip x).conn = 0 := by simp [tip_apply, core_conn]
  have low (x) (j : ℕ) (h : j < 4) : (tip x).ψ j = 0 := by simp [tip_apply, core_ψ, h]
  have top (x) : (tip x).ψ 4 = x.ψ 4 := by simp [tip_apply, core_ψ]
  refine State.ext_ψ (by simp [c]) fun j hj => ?_
  by_cases h : j < 4
  · simp [low _ _ h]
  · obtain rfl : j = 4 := by omega
    rw [top, State.symBlock_ψ _ _ _ _ hj]
    simp [Complex.real_smul, low]

lemma tip_principal : tip (principal i w l u (tip v)) = μ i w l u • tip v := by
  unfold principal μ
  split <;> exact block_tip ..

def term :=
  μ i w l u • v - tip (principal i w l u v)

lemma term_core : term i w l u (core v) = term i w l u v := by
  have e : core v = v - tip v := by rw [tip_apply, sub_sub_cancel]
  rw [e, term, term, smul_sub, map_sub, map_sub, tip_principal, sub_sub_sub_cancel_right]

def factor := if i = 3 then w else (1 : ℝ)

lemma row :
    tip (principal i w l u (factor i w • v)) = tip (u.symbol w l (coLeg 1 i) v) := by
  unfold principal factor
  by_cases h : i = 3
  · subst i
    rw [← apLaw_A, apLaw_A3, ← core_matrix]
    simp [tip_core]
  · rw [ite_eq_right h, ite_eq_right h, one_smul]

end

lemma algebra {w l : ℝ} {u : State} {d j f : Fin 4 → State}
    (hd : ∀ i, d i = factor i w • f i)
    (hj : ∀ i, j i = core (d i))
    (eqn : (∑ i, u.symbol w l (coLeg 1 i) (f i)) + u.lower w l = 0) :
    ∑ i, μ i w l (core u) • d i =
      (∑ i, term i w l u (j i)) - tip (u.lower w l) := by
  simp_rw [μ_core, hj, term_core, term, hd, row]
  rw [Finset.sum_sub_distrib, ← map_sum, sub_sub, ← map_add, eqn, map_zero, sub_zero]

/-! ### Directions -/

def dir (m : ℕ) (p : Pt) (i : Fin 4) : Pt :=
  if i = 3 then (p.w / m) • dw else leg p i

lemma push_dir {m : ℕ} (hm : 0 < m) (p : Pt) (i : Fin 4) :
    HasTan p (dir m p i) (Pt.power m)
      (factor i (p.power m).w • leg (p.power m) i) := by
  let v := dir m p i
  have t := HasTan.id p v
  have he : factor i (p.power m).w • leg (p.power m) i =
      ((v.v, m * p.w ^ (m - 1) * v.w), v.u) := by
    unfold factor v dir
    by_cases h : i = 3
    · subst i
      simp [leg, dw, Pt.v, Pt.w, Pt.u, Pt.power]
      cases m with
      | zero => exact (hm.false).elim
      | succ n =>
        rw [pow_succ, Nat.succ_sub_one, mul_comm (n.succ : ℝ), mul_assoc,
          mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne']
    · rw [ite_eq_right h, ite_eq_right h, one_smul]
      have e : (leg p i).w = 0 := by fin_cases i <;> first | rfl | contradiction
      rw [e, mul_zero, ← e]; rfl
  rw [he]
  exact (t.fst.fst.prod (t.fst.snd.pow m)).prod t.snd

lemma μ_initial (u : State) (l : ℝ) (h : u.z 0 0 = 0) {i : Fin 4} (hi : i ≠ 3) :
    μ i 0 l u = if i = 0 then l⁻¹ else 0 := by
  rw [μ, ite_eq_right hi]
  have y j : u.Y 0 l j = basis 0 j / l := by simp [State.Y, h]
  simp [pair, y, basis, coLeg, covector, ← Complex.ofReal_inv]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {m : ℕ}

def D (m : ℕ) (x : Y × Pt) (i : Fin 4) : Y × Pt := (0, dir m x.2 i)

lemma cd_D {n : ℕ∞ω} (x : Y × Pt) (i) :
    ContDiffAt ℝ n (fun z => D m z i) x := by
  refine contDiffAt_const.prodMk ?_
  unfold dir
  by_cases h : i = 3
  · simp only [ite_eq_left h]
    exact (contDiffAt_snd.fst.snd.div_const _).smul contDiffAt_const
  · simp only [ite_eq_right h]
    exact (contDiffAt_leg i).comp _ contDiffAt_snd

/-! ### The transport equation -/

def pack (m : ℕ) (L : Pt → ℝ) (s : Y → Pt → State) : Transport (Y × Pt) State where
  value := up m s
  velocity x :=
    let p := x.2.power m
    L p • ∑ i, μ i p.w (L p) (core (up m s x)) • D m x i
  source z :=
    let p := z.1.2.power m
    L p • ((∑ i, term i p.w (L p) z.2
      (fderiv ℝ (fun x => core (up m s x)) z.1 (D m z.1 i))) - tip (z.2.lower p.w (L p)))

structure Ready (m : ℕ) (L : Pt → ℝ) (s : Y → Pt → State) (x : Y × Pt) : Prop where
  lapse : ContDiffAt ℝ 1 L (x.2.power m)
  cd : ContDiffAt ℝ 2 (uncurry s) (x.1, x.2.power m)
  reduced : ReducedAt 1 L (s x.1) (x.2.power m)

variable {L : Pt → ℝ} {s : Y → Pt → State} {x : Y × Pt}

lemma Ready.up_cd (h : Ready m L s x) : ContDiffAt ℝ 2 (up m s) x :=
  h.cd.comp x (contDiffAt_fst.prodMk ((power_cd m).contDiffAt.comp _ contDiffAt_snd))

lemma Ready.law (h : Ready m L s x) (hm : 0 < m) :
    fderiv ℝ ((pack m L s).value) x ((pack m L s).velocity x) =
      (pack m L s).source
      (x, (pack m L s).value x) := by
  have c := h.up_cd.differentiableAt (by decide)
  let p := x.2.power m
  let f := s x.1
  have df : DifferentiableAt ℝ f p :=
    (h.cd.differentiableAt (by decide)).comp p
      (f := fun q => (x.1, q)) ((differentiableAt_const _).prodMk differentiableAt_id)
  simp only [pack, map_smul, map_sum]
  have e := h.reduced.res
  rw [apRes_eq, apPrincipal, show s x.1 (x.2.power m) = up m s x from rfl] at e
  refine congrArg (_ • ·) (algebra ?_ (fun i => ((HasTan.of_diff c).clm core).eq) e)
  intro i
  have t := (HasTan.const x.2 (dir m x.2 i) x.1).prod (HasTan.id x.2 (dir m x.2 i))
  rw [← map_smul]
  exact (t.comp (.of_diff c)).eq.symm.trans ((push_dir hm x.2 i).comp (.of_diff df)).eq

lemma velocity_initial (l : ℝ) (hl : 0 < l) (u : State) (g : u.z 0 0 = 0)
    (hx : x.2.w = 0) :
    l • ∑ i, μ i 0 l (core u) • D m x i = (0, dv) := by
  simp_rw [μ_core]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [μ_initial _ _ g (by decide), ite_eq_left rfl, smul_smul,
      mul_inv_cancel₀ hl.ne', one_smul]; rfl
  · intro i _ hi
    rcases eq_or_ne i 3 with rfl | e
    · have : D m x 3 = 0 := by simp [D, dir, hx]
      rw [this, smul_zero]
    · rw [μ_initial _ _ g e, ite_eq_right hi, zero_smul]

lemma Ready.velocity (h : Ready m L s x) (hx : x.2.w = 0)
    (hm : 0 < m) (g : (up m s x).z 0 0 = 0) :
    (pack m L s).velocity x = (0, dv) := by
  simp only [pack, Pt.power_w, hx, zero_pow hm.ne']
  exact velocity_initial _ h.reduced.good.1 _ g hx

/-! ### Convergence of coefficients -/

variable {n : ℕ∞ω} {l : Filter ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
  {u v : ℕ → E → State} {a b : E → State} {w r : E → ℝ}
  (hw : TendsCAt n l (fun _ => w) w z) (hr : TendsCAt n l (fun _ => r) r z)
  (hu : TendsCAt n l u a z) (good : (a z).Good (w z) (r z))
include hw hr hu good

lemma tends_μ (i) :
    TendsCAt n l (fun j x => μ i (w x) (r x) (u j x)) (fun x => μ i (w x) (r x) (a x)) z := by
  by_cases h : i = 3
  · simp only [μ, ite_eq_left h]; exact (hu.ap_Yw hw hr good).clm Complex.reCLM
  · simp only [μ, ite_eq_right h]
    exact (contDiffAt_const.tendsCAt.ap_pair (hu.state_Y hw hr good)).clm Complex.reCLM

lemma tends_principal (i) :
    TendsCAt n l (fun j x => principal i (w x) (r x) (u j x))
      (fun x => principal i (w x) (r x) (a x)) z := by
  by_cases h : i = 3
  · simp only [principal, ite_eq_left h]; exact hu.ap_conRad hw hr good
  · simp only [principal, ite_eq_right h]
    exact hu.ap_symbol hw hr contDiffAt_const.tendsCAt good

lemma tends_term (i) (hv : TendsCAt n l v b z) :
    TendsCAt n l (fun j x => term i (w x) (r x) (u j x) (v j x))
      (fun x => term i (w x) (r x) (a x) (b x)) z :=
  ((tends_μ hw hr hu good i).smul hv).sub
    (((tends_principal hw hr hu good i).clm_apply hv).clm tip)

end

variable {u : ℕ → Y → Pt → State}

lemma Ready.tends (h : Ready m L s x) (hl : ContDiffAt ℝ n L (x.2.power m))
    (t : TendsCAt (n + 1) l (fun i y => core (up m (u i) y)) (fun y => core (up m s y)) x) :
    TendsCAt n l (fun i => (pack m L (u i)).velocity) (pack m L s).velocity x ∧
    TendsCAt n l (fun i => (pack m L (u i)).source) (pack m L s).source (x, (pack m L s).value x) := by
  have p : ContDiffAt ℝ n _ x := (power_cd m).contDiffAt.fun_comp x contDiffAt_snd
  have r := (hl.fun_comp x p).tendsCAt (l := l)
  have wp : ContDiffAt ℝ n (fun z => (z.2.power m).w) x := p.fst.snd
  have w := wp.tendsCAt (l := l)
  have d i := (cd_D (m := m) (n := n) x i).tendsCAt (l := l)
  have g : (up m s x).Good (x.2.power m).w (L (x.2.power m)) := h.reduced.good
  constructor
  · have gc : (core (up m s x)).Good _ _ := ((core_frame _).good).symm ▸ g
    exact r.smul (TendsCAt.sum fun i _ =>
      (tends_μ w r (t.of_le (le_self_add ..)) gc i).smul (d i))
  · have j := tendsCAt_id (l := l) (n := n) (x := (x, up m s x))
    have w' := j.fst.andThen w
    have r' := j.fst.andThen r
    refine r'.smul ((TendsCAt.sum ?_).sub ((j.snd.ap_lower w' r' g).clm tip))
    intro i _
    exact tends_term w' r' j.snd g i (j.fst.andThen ((t.fderiv_right le_rfl).clm_apply (d i)))

lemma Ready.ok (h : Ready m L s x) (hm : 0 < m) :
    (pack m L s).Ok x := by
  obtain ⟨cv, cf⟩ := h.tends (l := atTop) (u := fun _ => s) h.lapse (h.up_cd.tendsCAt.clm core)
  exact ⟨h.up_cd.differentiableAt (by decide), h.law hm, cv.contDiffAt, cf.contDiffAt⟩

/-! ### Endpoint result -/

/-- Conditions along scri. -/
structure Point (n : ℕ∞ω) (m : ℕ) (L : Pt → ℝ)
    (s : Y → Pt → State) (u : ℕ → Y → Pt → State) (x : Y × Pt) : Prop where
  ref : ∀ᶠ y in 𝓝 x, Ready m L s y
  perturb : ∀ᶠ z in atTop ×ˢ 𝓝 x, Ready m L (u z.1) z.2
  cd : ContDiffAt ℝ n L (x.2.power m)
  gauge : (up m s x).z 0 0 = 0
  tends : TendsCAt (n + 1) atTop (fun i y => core (up m (u i) y)) (fun y => core (up m s y)) x

lemma recover [CompleteSpace Y] {a b : ℝ} {y : Y} {q : Q}
    (hn : 1 ≤ n) (fin : n ≠ ω) (hm : 0 < m) (ab : a ≤ b)
    (pts : ∀ v ∈ Icc a b, Point n m L s u (y, (v, 0), q))
    (start : TendsCAt n atTop (fun i => up m (u i)) (up m s) (y, (a, 0), q)) :
    TendsCAt n atTop (fun i => up m (u i)) (up m s) (y, (b, 0), q) := by
  refine Transport.recover (B := pack m L s) (A := fun i => pack m L (u i))
    (γ := fun v => (y, (v, 0), q)) hn fin ?_ start
  rw [uIcc_of_le ab]
  intro v hv
  have p := pts v hv
  have h := p.ref.self_of_nhds
  obtain ⟨V, S⟩ := h.tends p.cd p.tends
  refine ⟨⟨p.ref.mono fun _ e => e.ok hm, p.perturb.mono fun _ e => e.ok hm, V, S⟩, ?_⟩
  rw [h.velocity rfl hm p.gauge]
  exact (hasDerivAt_const v y).prodMk
    (((hasDerivAt_id' v).prodMk (hasDerivAt_const v (0 : ℝ))).prodMk (hasDerivAt_const v q))

end Ride

/-!
## Conormal convergence in the cove

* After an extra squaring to stay on the physical side,
  convergence of the core follows from the slab construction.
* Recover the remaining component by transport from the
  little corner rectangle.
-/

namespace Stage

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : Stage Y)

@[expose] public def power : ℕ := 2 * degree T.N

public lemma power_pos : 0 < T.power := Nat.mul_pos (by decide) (degree_pos _)
public lemma even_power : Even T.power := even_two.mul_right _

variable {T} {k j : ℕ} {x : Y × Pt}

def sqMap (x : Y × Pt) := (x.1, x.2.power 2)

lemma sq_fold (T : Stage Y) (x : Y × Pt) :
    fold T.N (sqMap x).2 = ram T.N (sqMap x).2 := fold_eq_ram _ (sq_nonneg _)

lemma sq_ram (T : Stage Y) (x : Y × Pt) :
    ram T.N (sqMap x).2 = x.2.power T.power :=
  Prod.ext (Prod.ext rfl (pow_mul x.2.w 2 (degree T.N)).symm) rfl

namespace Cove
variable (C : T.Cove k)

/-- Scri point strictly after the left endpoint. -/
structure Toe (T : Stage Y) (x : Y × Pt) : Prop where
  param : x.1 ∈ T.K
  time : x.2.v ∈ Ioc T.a T.b
  zero : x.2.w = 0
  punct : x.2.u ≠ 0

namespace Toe
variable (p : Toe T x)
include p

lemma fixed : x.2.power T.power = x.2 :=
  Prod.ext (Prod.ext rfl (show x.2.w ^ T.power = x.2.w by simp [p.zero, T.power_pos.ne'])) rfl

lemma sq_fixed : sqMap x = x :=
  Prod.ext rfl (Prod.ext (Prod.ext rfl (show x.2.w ^ 2 = x.2.w by simp [p.zero])) rfl)

lemma sq_tends {n : ℕ∞ω} {f : ℕ → Y × Pt → State} {g}
    (h : TendsCAt n atTop f g x) :
    TendsCAt n atTop (fun i z => f i (sqMap z)) (fun z => g (sqMap z)) x :=
  have c : ContDiffAt ℝ n sqMap x :=
    contDiffAt_fst.prodMk ((power_cd 2).contDiffAt.comp _ contDiffAt_snd)
  c.tendsCAt.andThen (by rwa [p.sq_fixed])

lemma pair_tends :
    Tendsto (fun z : ℕ × Y × Pt => (z.1, z.2.1)) (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝ˢ T.K) :=
  tendsto_fst.prodMk (tendsto_snd.fst_nhds.mono_right (nhds_le_nhdsSet p.param))

lemma near : ∀ᶠ y in 𝓝 x, y.2.power T.power ∈ C.basin.set := by
  have v : x.2.v ∈ Ioo T.a (T.b + C.h) :=
    ⟨p.time.1, p.time.2.trans_lt (lt_add_of_pos_right _ C.cover.band.1)⟩
  have t := (show ContinuousAt (fun y => y.2.v) x from continuousAt_snd.fst.fst).tendsto
  have w : ContinuousAt (fun y => (y.2.power T.power).w) x :=
    continuousAt_snd.fst.snd.pow _
  have f := (C.good.tidy.cont_top (Ioo_subset_Icc_self v)).tendsto
  have h : (x.2.power T.power).w < C.f x.2.v := by
    rw [p.fixed, p.zero]
    exact C.good.depth _ (Ioo_subset_Icc_self v)
  filter_upwards [t.eventually (Icc_mem_nhds v.1 v.2),
    w.tendsto.eventually_lt (f.comp t) h, continuousAt_snd.snd.eventually_ne p.punct]
    with y hv hw hu using ⟨hv, ⟨T.even_power.pow_nonneg _, hw.le⟩, hu⟩

lemma core_tends :
    TendsCAt k atTop (fun i y => core (up T.power (C.u i) y))
      (fun y => core (up T.power T.s y)) x := by
  have m : ∀ᶠ y in 𝓝 x, (sqMap y).2 ∈ T.sheet C.h := by
    filter_upwards [p.near C] with y hy
    change ram T.N (sqMap y).2 ∈ (T.slab C.h).set
    rw [sq_ram]
    exact C.sub hy
  have hx := m.self_of_nhds
  rw [p.sq_fixed] at hx
  refine ((p.sq_tends (C.cover.strong x ⟨p.param, hx⟩).self_of_nhds).clm core).congr ?_ ?_
  · filter_upwards [p.pair_tends.eventually C.lifts, tendsto_snd.eventually m] with z l hz
    change core (C.r z.1 z.2.1 (sqMap z.2).2) = _
    rw [← l.pull_eq _ hz, pull, core_scale, sq_ram]; rfl
  · refine .of_forall fun y => ?_
    change core (T.model y.1 (sqMap y).2) = _
    rw [model, double_eq (show 0 ≤ (sqMap y).2.w from sq_nonneg _),
      pull, core_scale, sq_ram]
    rfl

lemma initial (early : x.2.v < T.a + T.δ) :
    TendsCAt T.n atTop (fun i => up T.power (C.u i)) (up T.power T.s) x := by
  have hx : x.2 ∈ T.square.base :=
    ⟨⟨⟨p.time.1.le, early.le⟩, ⟨p.zero.ge, p.zero.le.trans T.pos.le⟩, p.punct⟩, p.zero⟩
  have v : ∀ᶠ y in 𝓝 x, y.2.v < T.a + T.δ :=
    continuousAt_snd.fst.fst.eventually (gt_mem_nhds early)
  refine (p.sq_tends (T.folded x ⟨p.param, hx⟩).self_of_nhds).congr ?_ ?_
  · filter_upwards [p.pair_tends.eventually C.valid, tendsto_snd.eventually (p.near C),
      tendsto_snd.eventually v] with z h m hv
    rw [sq_fold, sq_ram]
    exact (h.initial _ m hv.le).symm
  · filter_upwards [continuousAt_fst.eventually (T.near_U p.param), p.near C, v] with y hy m hv
    rw [sq_fold, sq_ram]
    exact (T.agree _ hy ⟨⟨m.1.1, hv.le⟩,
      Icc_subset_Icc le_rfl C.cover.band.2.le (C.sub m).2.1, m.2.2⟩).symm

lemma point (hj : 1 ≤ j) (jk : j + 1 ≤ k) (jn : j ≤ T.n) :
    Ride.Point j T.power T.l T.s C.u x := by
  have near := p.near C
  have m := C.bulk near.self_of_nhds
  have two : (2 : ℕ∞ω) ≤ T.n := by exact_mod_cast T.two
  have one : (1 : ℕ∞ω) ≤ T.n := (by decide : (1 : ℕ∞ω) ≤ 2).trans two
  refine ⟨?_, ?_, (T.base.lapse _ m).1.of_le (by exact_mod_cast jn), ?_,
    (p.core_tends C).of_le (by exact_mod_cast jk)⟩
  · filter_upwards [continuousAt_fst.eventually (T.near_U p.param), near] with y hy m
    have s := (T.base.sol _ hy).of_le two
    have b := C.bulk m
    exact ⟨(T.base.lapse _ b).1.of_le one,
      (T.base.cd (y.1, y.2.power T.power) ⟨hy, b⟩).of_le two,
      (s.onSet _ b).full.reduced ((s.cd _ b).differentiableAt (by decide))⟩
  · filter_upwards [p.pair_tends.eventually C.valid, tendsto_snd.eventually near] with z h m
    have tk : (2 : ℕ∞ω) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have s := h.sol.of_le tk
    exact ⟨(T.base.lapse _ (C.bulk m)).1.of_le one, (h.cd _ m).of_le tk,
      (s.onSet _ m).full.reduced ((s.cd _ m).differentiableAt (by decide))⟩
  · have z : (x.2.power T.power).w = 0 := by rw [p.fixed, p.zero]
    have b := T.base.subset p.param
    have g := (T.base.ref.scri _ b _ ⟨m, z⟩).gauge
    rw [z] at g
    rw [up, ((T.base.sol _ b).onSet _ m).bot z]
    exact g

end Toe

public lemma conormal [CompleteSpace Y]
    (hj : 1 ≤ j) (jk : j + 1 ≤ k) (jn : j ≤ T.n)
    (hy : x.1 ∈ T.K) (time : x.2.v ∈ Ioc T.a T.b) (w : x.2.w = 0) (q : x.2.u ≠ 0) :
    TendsCAt j atTop (fun i => up T.power (C.u i)) (up T.power T.s) x := by
  rcases x with ⟨y, ⟨v, depth⟩, u⟩
  change depth = 0 at w
  subst depth
  change v ∈ Ioc T.a T.b at time
  obtain ⟨a, av₀, av⟩ := exists_between (lt_min time.1 (lt_add_of_pos_right T.a T.pos))
  obtain ⟨av, early⟩ := lt_min_iff.mp av
  have p t (ht : t ∈ Icc a v) : Toe T (y, (t, 0), u) :=
    ⟨hy, ⟨av₀.trans_le ht.1, ht.2.trans time.2⟩, rfl, q⟩
  exact Ride.recover (L := T.l) (by exact_mod_cast hj) (by simp) T.power_pos av.le
    (fun _ ht => (p _ ht).point C hj jk jn)
    (((p _ (left_mem_Icc.mpr av.le)).initial C early).of_le (by exact_mod_cast jn))

end Cove

end Stage

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram
