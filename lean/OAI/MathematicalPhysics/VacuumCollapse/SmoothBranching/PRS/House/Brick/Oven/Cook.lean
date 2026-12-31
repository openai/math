module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Oven.Cart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Plate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveSmoothAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Axis-local solves and macro solver assembly

The only remaining input in `Cart` is a local wave solve for two
operators in each of two chambers. The exact solution is needed in
a small interior part (the cell) of one period.

* `Step.exists_radius`: given a reference operator, for nearby
  smooth operators and small forcing we can solve with a unit
  bound, in a box containing the whole period.
* `Step.Incoming.solve`: apply this around the raw operator. Pay
  subpower cost, through all ordinary orders; the solution itself
  is internally smooth.
* `Window`, `Wrap`: window the input and periodize in space;
  window the output and periodize in time with a twist.
* `baked`: final theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Oven

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Cyl Filter Set WJ PDE
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

namespace Step
open SmoothBranching.Extensions

variable {I : Type} [Fintype I]

abbrev Vec (I : Type) := I → ℝ
abbrev Law (I : Type) := V 4 → LC I ℝ
abbrev Signal (I : Type) := V 4 → Vec I

def sym (A : Mat 4 4) := (2:ℝ)⁻¹ • (A + Aᵀ)

theorem sym_self {A : Mat 4 4} (h : Lorentz A) : sym A = A := by
  rw [sym, h.isSymm.eq, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]

def domain : Set (Mat 4 4) := {A | Lorentz (sym A) ∧ sym A 0 0 < 0}

private theorem sym_cd : ContDiff ℝ ∞ sym :=
  (contDiff_const (c := (2:ℝ)⁻¹)).smul
    (contDiff_id.add (transposeL : Mat 4 4 →L[ℝ] Mat 4 4).contDiff)

theorem domain_open : IsOpen domain := by
  refine isOpen_iff_mem_nhds.mpr fun A h => ?_
  have c := sym_cd.continuous.continuousAt (x := A)
  have t := c.tendsto.eventually_lorentz h.1 (.of_forall (fun _ => by
    simp [sym, Matrix.IsSymm, add_comm]))
  exact t.and ((c.matrix_elem 0 0).eventually_lt continuousAt_const h.2)

/-- Package the linear system as a quasilinear form (with opposite sign
convention on residuals). -/
def form : Wave (LC I ℝ) (Vec I) where
  dom := {p | p.1.a ∈ domain}
  g p := (sym p.1.a)⁻¹
  F p := p.1.1.resid ((p.1.2, p.2), 0)
  open_dom := domain_open.preimage continuous_fst.fst
  smooth_g := fun _ h =>
    ((sym_cd.comp contDiff_fst.fst).contDiffAt.matrix_inv h.1.det_ne).contDiffWithinAt
  smooth_F := (LC.resid_cd.comp (contDiff_fst.fst.prodMk
    ((contDiff_fst.snd.prodMk contDiff_snd).prodMk contDiff_const))).contDiffOn
  sliced := fun _ h => ⟨h.1.inv, by rw [h.1.inv_inv]; exact h.2⟩

def Sound (p : Law I) : Prop := ∀ y, GoodA (p y).a

theorem sound_dom {p : Law I} (h : Sound p) (y v) : (p y, v) ∈ form.dom := by
  change Lorentz (sym (p y).a) ∧ sym (p y).a 0 0 < 0
  rw [sym_self (h y).1, (h y).2]
  exact ⟨(h y).1, by norm_num⟩

theorem resid {p : Law I} (h : Sound p) (u) (y) :
    form.resid p u y = -(p y).resid (j2 u y) := by
  dsimp only [Wave.resid, Wave.metric, form]
  rw [sym_self (h y).1, (h y).1.inv_inv]
  have z : boxJet (E := Vec I) (p y).a 0 = 0 := by simp [boxJet]
  simp only [LC.resid, z, zero_add, sub_neg_eq_add, neg_neg]
  rfl

theorem resid_zero {p : Law I} (h : Sound p) : form.resid p 0 = 0 := by
  funext y
  rw [resid h, Stab.Laser.j2_zero]
  simp [LC.resid, LC.lower, boxJet]

def Region (P : ℝ) (y : V 4) : Prop :=
  ‖y‖ ≤ P+1

/-- There is no boundary condition in this problem. -/
def Job (P : ℝ) (p : Law I) (f u : Signal I) (k : ℕ) (M : ℝ) : Prop :=
  ∀ y, Region P y →
    ContDiffAt ℝ ∞ u y ∧ jnorm k u y ≤ M ∧ (p y).resid (j2 u y) = f y

def Admits (P : ℝ) (k n : ℕ) (p₀ : Law I) (δ : ℝ) : Prop :=
  ∀ (p : Law I) (f : Signal I),
    Sound p → PerOn univ p → ContDiff ℝ ∞ p →
    PerOn univ f → ContDiff ℝ ∞ f →
    (∀ y, jnorm n (p-p₀) y ≤ δ) → (∀ y, jnorm n f y ≤ δ) →
    ∃ u, Job P p f u k 1

private theorem seq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : ℕ → V 4 → E} {g : V 4 → E} (hg : ContDiff ℝ k g)
    (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (h : ∀ n y, jnorm k (f n-g) y ≤ 1/((n : ℝ)+1)) (s) :
    TendsCOn k atTop f g s := by
  intro y _
  refine .of_tendsto_jnorm_sub hg.contDiffAt
    (.of_forall fun z => ((hf z.1).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) ?_
  exact squeeze_zero' (.of_forall fun z => jnorm_nonneg ..) (.of_forall fun z => h z.1 z.2)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst)

open Topology

/-- Small perturbative radius for linear wave solving: apply wave
stability on a larger slab to a putative contradicting sequence.
Use zero as approximate solution. -/
theorem exists_radius [WaveSmoothAPI] {P : ℝ} (hp : 0 < P)
    {p₀ : Law I} (hs : Sound p₀) {k : ℕ} (hk : 10 ≤ k)
    (hc : ContDiff ℝ (↑(k+10)) p₀) :
    ∃ δ > 0, Admits P k (k+10) p₀ δ := by
  by_contra! h
  unfold Admits at h
  push Not at h
  choose p f s pp cp pf cf small tiny bad using
    fun (n : ℕ) => h (1/((n:ℝ)+1)) (by positivity)
  have tp : TendsCOn ((k : ℕ∞ω)+10) atTop p p₀ (slab univ) := by
    simpa using seq hc cp small _
  have tf : TendsCOn ((k : ℕ∞ω)+10) atTop (fun i => -f i) 0 (slab univ) := by
    have nh (n y) : jnorm (k+10) (-f n - 0) y ≤ 1/((n:ℝ)+1) := by
      simpa [jnorm_neg] using tiny n y
    simpa using! seq contDiff_const (fun n => (cf n).neg) nh _
  let R := P+2
  have z : (0 : ℝ) ∈ Ioo (-R) R := by constructor <;> dsimp [R] <;> linarith
  have d : TendsCOn ((k:ℕ∞ω)+10) (atTop (α := ℕ)) (fun _ => 0) (0 : V 3 → Vec I) univ :=
    fun _ _ => contDiffAt_const.tendsCAt
  have pdz : pd 0 (0 : Signal I) = 0 := funext fun _ => pd_zero
  have sliceZ : slice (0 : Signal I) 0 = 0 := rfl
  obtain ⟨u, smallU, hu⟩ := WaveSmoothAPI.solve form
    (n := k) (by exact_mod_cast hk) (WithTop.coe_le_coe.mpr le_top) (.inl rfl)
    isOpen_univ (subset_univ _) z tp (v := fun _ => 0) (v₀ := 0)
    (r := fun i => -f i) (d := fun _ => 0) (e := fun _ => 0) (t := fun _ => 1)
    (fun _ _ => contDiffAt_const.tendsCAt) (fun _ _ => sound_dom hs ..)
    (.of_forall fun _ => ⟨one_ne_zero, le_rfl⟩)
    (by simpa [sliceZ] using d) (by simpa [sliceZ, pdz] using d)
    (by simpa [resid_zero (s _)] using tf)
    (.of_forall fun i => ⟨pp i, .const _, (pf i).neg,
      fun _ _ => rfl, fun _ _ => rfl, (cp i).contDiffOn, (cf i).neg.contDiffOn,
      contDiff_const, contDiff_const⟩)
  simp only [sub_zero, inv_one, one_smul] at smallU
  have sub {y} (h : Region P y) : y ∈ slab (Ioo (-R) R) :=
    abs_lt.mp ((norm_le_pi_norm y 0).trans_lt
      (lt_of_le_of_lt h (by dsimp [R]; linarith)))
  have comp : IsCompact {y | Region P y} := by
    simpa [Metric.closedBall, Region] using isCompact_closedBall (0 : V 4) (P+1)
  have ht : TendsCOn k atTop u 0 {y | Region P y} := fun _ hy => smallU _ (sub hy)
  have ht := (ht.tendsto_jnorm_sub comp le_rfl).eventually_le_const zero_lt_one
  obtain ⟨a, ha, b, hb, h⟩ := eventually_prod_iff.mp ht
  obtain ⟨i, ⟨_, hc, _, _, _, eqn⟩, hi⟩ := (hu.and ha).exists
  apply bad i (u i)
  intro y hy
  refine ⟨hc.contDiffAt ((isOpen_Ioo.preimage (continuous_apply 0)).mem_nhds (sub hy)),
    ?_, ?_⟩
  · simpa using h hi (subset_of_mem_nhdsSet hb hy)
  · simpa only [resid (s i), Pi.neg_apply, neg_inj] using eqn (sub hy)

theorem Admits.large {P : ℝ} {k n : ℕ} {p p₀ : Law I} {δ : ℝ} (a : Admits P k n p₀ δ)
    {f : Signal I} (s : Sound p) (pp : PerOn univ p) (cp : ContDiff ℝ ∞ p)
    (pf : PerOn univ f) (cf : ContDiff ℝ ∞ f) (hp : ∀ y, jnorm n (p-p₀) y ≤ δ)
    {M : ℝ} (hm : 0 < M) (hf : ∀ y, jnorm n f y ≤ δ*M) :
    ∃ u, Job P p f u k M := by
  have b (y) : jnorm n (M⁻¹ • f) y ≤ δ := by
    rw [jnorm_const_smul _ ((cf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt),
      Real.norm_of_nonneg (inv_pos.mpr hm).le, inv_mul_le_iff₀ hm, mul_comm]
    exact hf y
  obtain ⟨u, hu⟩ := a p (M⁻¹ • f) s pp cp (pf.comp (M⁻¹ • ·)) (cf.const_smul M⁻¹) hp b
  refine ⟨M • u, fun y hy => ?_⟩
  obtain ⟨c, b, e⟩ := hu y hy
  refine ⟨c.const_smul M, ?_, ?_⟩
  · rw [jnorm_const_smul _ (c.of_le (WithTop.coe_le_coe.mpr le_top)),
      Real.norm_of_nonneg hm.le]
    exact mul_le_of_le_one_right hm.le b
  · rw [EAlg.j2_smul, LC.resid_smul, e, Pi.smul_apply, smul_inv_smul₀ hm.ne']

open Ultra

/-! ### Passing to all orders -/

theorem pos (J : Site) : Ev (0 < J.D.P) :=
  J.raw.two_le_p.mono fun h => shift_pos (Int.natCast_pos.mpr (lt_of_lt_of_le (by decide) h))

theorem standard (J : Site) : Std 1 J.D.P := J.raw.p_std.map (fun p => shift p)

def cost (K : ℝ) (n : ℕ) := K ^ ((n : ℝ)+1)⁻¹

theorem cheap (J : Site) {n : Hy ℕ} (hn : Near atTop n) :
    cost J.D.K n ≲[J.low] 1 := by
  refine (Budget.bound_one _).mpr (J.huge.subpow_ok_iff.mpr fun ε hs hp => ?_)
  obtain ⟨e, he⟩ := std_zero_iff.mp hs
  have pos : 0 < e := ev_const.mp ((hp.and he).mono fun h => h.1.trans_eq h.2)
  obtain ⟨N, hN⟩ := exists_nat_gt e⁻¹
  filter_upwards [near_atTop.mp hn N, he, J.huge.one_lt] with _ hn he hk
  rw [cost, he, abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hk).le _)]
  exact Real.rpow_le_rpow_of_exponent_le hk.le
    ((inv_le_comm₀ (by positivity) pos).mpr ((hN.le.trans (Nat.cast_le.mpr hn)).trans
      (le_add_of_nonneg_right zero_le_one)))

/-- The operator is smooth, spatially periodic, and close through
ordinary orders to a level-one standard operator on all spacetime. -/
structure Incoming (p₀ p : Hy (Law I)) : Prop where
  standard : Std 1 p₀
  sound₀ : Ev (Sound p₀)
  sound : Ev (Sound p)
  cd₀ (k : ℕ) : Ev (ContDiff ℝ k p₀)
  cd : Ev (ContDiff ℝ ∞ p)
  per : Ev (PerOn univ p)
  close (k : ℕ) (y : Hy (V 4)) : jnorm k (p-p₀) y ≺[Budget.level 1] 1

structure Driver (J : Site) (f : Hy (Signal I)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ f)
  per : Ev (PerOn univ f)
  jets (y : Hy (V 4)) : AllJetAt J.low 1 f y

namespace Incoming

variable [WaveSmoothAPI] {J : Site} {p₀ p : Hy (Law I)} {f : Hy (Signal I)}

/-- At any ordinary order, we can afford a bound `cost` — a
small positive power (the exponent decreases with order).
Indeed that power dominates both the forcing (subpower)
and losses depending on the raw operator (standard at level one).
Thus `Admits.large` works precisely with this bound. -/
theorem finite (w : Incoming p₀ p) (d : Driver J f) (n : ℕ) :
    Ev (∃ u, Job J.D.P p f u (10+n) (cost J.D.K n)) := by
  choose! rad posRad hsol using fun (P : ℝ) (q : Law I) hp hs =>
    exists_radius (P := P) hp (p₀ := q) hs (show 10 ≤ 10+n by omega)
  let δ : Hy ℝ := rad J.D.P p₀
  have P := Step.pos J
  have c := w.cd₀ (10+n+10)
  have t : Std 1 δ := (Step.standard J).map₂ w.standard rad
  have r : Ev (0 < δ) := filter_all _ => posRad _ _ ¡P ¡w.sound₀ ¡c
  have lower := ((NearStd.refl t).order_one (r.mono fun h => h.ne')).2

  let M : Hy ℝ := cost J.D.K n
  have posM : Ev (0 < M) := J.huge.rpow_pos _
  have grow : 1 ≺[J.low] M := J.huge.one_strict_rpow (.const _) (ev_const.mpr (by positivity))
  have grow' : 1 ≺[J.low] δ*M :=
    grow.trans_bound (by simpa only [one_mul] using (lower.mono J.low_ok).mul (.refl M))

  have fsmall : Ev (∀ y, jnorm (10+n+10) f y ≤ δ*M) := by
    refine ev_forall.mpr fun y => ?_
    have a := ((d.jets y (10+n+10)).bound.trans_strict grow').strict.lt
    exact filter_all _ => (le_abs_self _).trans ((¡a).le.trans_eq (abs_of_pos (mul_pos ¡r ¡posM)))
  have psmall : Ev (∀ y, jnorm (10+n+10) (p-p₀) y ≤ δ) := by
    refine ev_forall.mpr fun y => ?_
    have a := ((w.close (10+n+10) y).trans_bound lower).strict.lt
    exact filter_all _ => (le_abs_self _).trans ((¡a).le.trans_eq (abs_of_pos ¡r))

  exact filter_all _ => (hsol _ _ ¡P ¡w.sound₀ ¡c).large ¡w.sound ¡w.per ¡w.cd
    ¡d.per ¡d.smooth ¡psmall ¡posM ¡fsmall

theorem solve (w : Incoming p₀ p) (d : Driver J f) :
    ∃ u : Hy (Signal I),
      Ev (∀ y, Region J.D.P y →
        ContDiffAt ℝ ∞ u y ∧ (p y).resid (j2 u y) = f y) ∧
      ∀ y : Hy (V 4), Ev (Region J.D.P y) → AllJetAt J.low 1 u y := by
  obtain ⟨n, hn, e⟩ := overspill _ (w.finite d)
  obtain ⟨u, hu⟩ := ev_exists.mp e
  refine ⟨u, hu.mono (fun h y hy => ⟨(h y hy).1, (h y hy).2.2⟩), fun y hy k => ⟨?_, ?_⟩⟩
  · exact filter_all _ => ((¡hu) y ¡hy).1.of_le (WithTop.coe_le_coe.mpr le_top)
  · refine Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_) (cheap J hn)
    filter_upwards [near_atTop.mp hn k, hu, hy] with _ hk h hy
    exact (jnorm_mono (hk.trans (Nat.le_add_left ..))).trans (h y hy).2.1

end Incoming
end Step

/-! ## Windowing

We design one mask `stencil` in spacetime for both uses. Its cost
is controlled because any point where the mask is not identically
zero nearby must be limited at level one. -/

open Step Ultra Boiler

namespace Window

def apron : Apron 0.001 0.10 :=
  (Apron.nonempty (by norm_num) (by norm_num)).some

private theorem gate_exists : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
    (∀ t, 0.01 ≤ t → ∀ᶠ s in 𝓝 t, g s = 1) ∧
    (∀ t, t ≤ 0.005 → ∀ᶠ s in 𝓝 t, g s = 0) := by
  obtain ⟨g, c, _, i, o⟩ := exists_contDiff_cutoff_of_isClosed
    (isClosed_Ici (a := (0.01:ℝ))) (isClosed_Iic (a := 0.005))
    (disjoint_left.mpr fun x h h' => (not_le.mpr (by norm_num))
      ((show 0.01 ≤ x from h).trans (show x ≤ 0.005 from h')))
  exact ⟨g, c, fun t (h : t ∈ Ici 0.01) => i.filter_mono (nhds_le_nhdsSet h),
    fun t (h : t ∈ Iic 0.005) => o.filter_mono (nhds_le_nhdsSet h)⟩

def gate := gate_exists.choose
def frame (P : ℝ) (y : V 4) := gate (y 0) * gate (P - y 0)
def stencil (P : ℝ) (y : V 4) := apron.mask (sp y) * frame P y

def Live (P : ℝ) (y : V 4) : Prop :=
  rad (sp y) < 0.10 ∧ 0.005 < y 0 ∧ y 0 < P - 0.005

theorem joint : ContDiff ℝ ∞ (Function.uncurry stencil) := by
  have h : ContDiff ℝ ∞ gate := gate_exists.choose_spec.1
  have t : ContDiff ℝ ∞ (fun p : ℝ × V 4 => p.2 0) := by fun_prop
  exact (apron.smooth_mask.comp contDiff_snd).mul ((h.comp t).mul (h.comp (contDiff_fst.sub t)))

variable {P : ℝ} {y : V 4}

theorem interior (h : Cell P y) : Live P y :=
  ⟨lt_of_le_of_lt h.1 (by norm_num), lt_of_lt_of_le (by norm_num) h.2.1,
    lt_of_le_of_lt h.2.2 (by linarith)⟩

theorem Live.time (h : Live P y) : y 0 ∈ Ioo 0 P :=
  ⟨lt_trans (by norm_num) h.2.1, lt_trans h.2.2 (by linarith)⟩

theorem Live.region (h : Live P y) : Region P y := by
  have hp := lt_trans h.time.1 h.time.2
  have t : ‖y 0‖ ≤ P := by simpa [abs_of_pos h.time.1] using h.time.2.le
  have r : ‖sp y‖ ≤ 1 := (norm_le_rad _).trans (h.1.le.trans (by norm_num))
  rw [Region, ← tx_sp y, norm_tx]
  exact max_le (t.trans (by linarith)) (r.trans (by linarith))

theorem one (h : Cell P y) : ∀ᶠ z in 𝓝 y, stencil P z = 1 := by
  have c := (continuous_apply 0).continuousAt (x := y)
  have d := c.const_sub P
  have g := gate_exists.choose_spec.2.1
  filter_upwards [continuous_sp.continuousAt.eventually (apron.inner h.1),
    c.eventually (g _ h.2.1), d.eventually (g (P-y 0) (by linarith [h.2.2]))] with z m l r
  rw [stencil, frame, gate, l, r, m, mul_one, mul_one]

theorem zero (h : ¬ Live P y) : ∀ᶠ z in 𝓝 y, stencil P z = 0 := by
  rcases lt_or_ge (rad (sp y)) 0.10 with r | r
  case inr =>
    filter_upwards [continuous_sp.continuousAt.eventually (apron.outer r)] with z m
    rw [stencil, m, zero_mul]
  have c := (continuous_apply 0).continuousAt (x := y)
  have g := gate_exists.choose_spec.2.2
  rcases le_or_gt (y 0) 0.005 with t | t
  · filter_upwards [c.eventually (g _ t)] with z l
    rw [stencil, frame, gate, l, zero_mul, mul_zero]
  · have b : P - y 0 ≤ 0.005 :=
      le_of_not_gt fun hb => h ⟨r, t, by linarith⟩
    filter_upwards [(c.const_sub P).eventually (g _ b)] with z e
    rw [stencil, frame, gate, e, mul_zero, mul_zero]

theorem price (J : Site) {y : Hy (V 4)} (h : Ev (Live J.D.P y)) :
    AllJetAt J.low 1 (stencil J.D.P) y := by
  have hp := NearStd.refl (standard J)
  obtain ⟨_, hn⟩ := NearStd.of_bounded
    (Budget.Bound.norm_of_le (h.mono fun h => h.region) (hp.bound.add .rfl))
  have j : AllJetAt J.low 1 (fun z => (J.D.P, z)) y :=
    (AllJetAt.const (hp.bound_norm.mono J.low_ok)).prodMk (.id (hn.bound_norm.mono J.low_ok))
  exact j.comp_left (J.nearJets (hp.prod hn) (.of_forall joint.contDiffAt))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def crop (P : ℝ) (u : V 4 → E) := stencil P • u

theorem crop_zero (u : V 4 → E) (h : ¬ Live P y) : crop P u =ᶠ[𝓝 y] 0 := by
  filter_upwards [zero h] with z hz
  simp [crop, hz]

theorem crop_one (u : V 4 → E) (h : Cell P y) : crop P u =ᶠ[𝓝 y] u := by
  filter_upwards [one h] with z hz
  simp [crop, hz]

end Window

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth and priced. -/
structure Primed (J : Site) (u : Hy (V 4 → E)) (y : Hy (V 4)) : Prop where
  smooth : Ev (ContDiffAt ℝ ∞ u y)
  jets : AllJetAt J.low 1 u y

namespace Primed

open Window

variable {J : Site} {u v : Hy (V 4 → E)} {y : Hy (V 4)}

theorem cd (h : ∀ y : Hy (V 4), Primed J u y) : Ev (ContDiff ℝ ∞ u) :=
  (ev_forall.mpr fun y => (h y).smooth).mono fun h => contDiff_iff_contDiffAt.mpr h

theorem congr (hu : Primed J u y) (he : Ev (v =ᶠ[𝓝 y] u)) : Primed J v y :=
  ⟨filter_all _ => (¡hu.smooth).congr_of_eventuallyEq ¡he, hu.jets.congr he⟩

theorem zero : Primed J (fun _ => (0 : E)) y := ⟨.of_forall contDiffAt_const, .zero⟩

theorem translate (a : Hy (V 4)) (h : Primed J u (a+y)) : Primed J (fun z => u (a+z)) y :=
  ⟨h.smooth.mono fun h => h.comp y (contDiffAt_const.add contDiffAt_id),
    h.jets.comp_add_left a⟩

theorem add (hu : Primed J u y) (hv : Primed J v y) : Primed J (u + v) y :=
  ⟨filter_all _ => (¡hu.smooth).add ¡hv.smooth, hu.jets.add hv.jets⟩

theorem smul (hu : Primed J u y) {r : Hy ℝ} (hr : r ≲[J.low] 1) : Primed J (r • u) y :=
  ⟨hu.smooth.mono fun h => h.const_smul r, by simpa using! hu.jets.const_smul hr⟩

theorem cropped (hu : Ev (Live J.D.P y) → Primed J u y) : Primed J (crop J.D.P u) y := by
  by_cases h : Ev (Live J.D.P y)
  · constructor
    · have c (P : ℝ) : ContDiff ℝ ∞ (stencil P) :=
        joint.comp (contDiff_const.prodMk contDiff_id)
      exact (hu h).smooth.mono fun s => (c _).contDiffAt.smul s
    · simpa using! (price J h).smul (hu h).jets
  · exact zero.congr ((ev_not.mpr h).mono fun h => crop_zero _ h)

end Primed
end

namespace Window

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def insertDisk (P : ℝ) (u : V 4 → E) (y : V 4) (t : ℝ) :=
  (t * frame P y) • u y

def load (P : ℝ) (u : V 4 → E) :=
  apron.extend (insertDisk P u)

theorem load_eq (u : V 4 → E) {P : ℝ} {y : V 4} (h : Cell P y) :
    load P u y = u y := by
  have hs := ((norm_le_rad _).trans h.1).trans_lt (by norm_num : (0.001 : ℝ) < 1/2)
  exact ((apron.center (insertDisk P u) hs).trans (crop_one u h)).eq_of_nhds

theorem loader {J : Site} {u : Hy (V 4 → E)} (hu : Priced J True u) (y : Hy (V 4)) :
    Primed J (load J.D.P u) y := by
  obtain ⟨n, hn⟩ := ev_exists.mp (.of_forall (exists_reduce4 y))
  have h : Primed J (crop J.D.P u) (latt4 n + y) := by
    refine .cropped fun live => ?_
    have v : Desk.fieldOfView (latt4 n + y) := live.mono fun h => h.1.le.trans (by norm_num)
    exact ⟨hu.smooth trivial _ v, hu.jets _ v⟩
  refine (h.translate _).congr ?_
  filter_upwards [hn] with _ e
  have z (x) : insertDisk J.D.P u x 0 = 0 := by simp [insertDisk]
  filter_upwards [apron.shifted z e] with x hx
  rw [add_comm]; exact hx

theorem driver {I : Type} [Fintype I] {J : Site} {f : Hy (Signal I)} (hf : Priced J True f) :
    Driver J (load J.D.P f) where
  per := .of_forall (apron.per _)
  smooth := Primed.cd (loader hf)
  jets y := (loader hf y).jets

end Window

/-! ## Wrapping an output in time

We ultimately use the output on the fundamental cell only. However
the assembly benefits from genuine globally twisting fields. We crop
the field first, leaving a gap at each end; then wrap by the twist. -/

namespace Wrap

open Window

def shiftBack (P : ℝ) (n : ℤ) : V 4 := -tx ((n : ℝ)*P) 0

def lap (P : ℝ) (y : V 4) : ℤ := ⌊y 0 / P⌋

/-- Allow slightly widened phases. -/
def Fits (P : ℝ) (y : V 4) (n : ℤ) : Prop :=
  (shiftBack P n + y) 0 ∈ Ioo (-0.005) (P+0.005)

variable {P : ℝ} {y : V 4} {n m : ℤ}

private theorem clock (P : ℝ) (y : V 4) (n : ℤ) :
    (shiftBack P n + y) 0 = -((n:ℝ)*P) + y 0 := rfl

theorem lap_fits (hp : 0 < P) (y) : Fits P y (lap P y) := by
  have h : (lap P y : ℝ) ≤ y 0 / P ∧ y 0 / P < (lap P y : ℝ) + 1 :=
    Int.floor_eq_iff.mp rfl
  rw [le_div_iff₀ hp, div_lt_iff₀ hp] at h
  rw [Fits, clock]; constructor <;> linarith

theorem Fits.near (h : Fits P y n) : ∀ᶠ z in 𝓝 y, Fits P z n :=
  ((continuous_apply 0).comp (continuous_const.add continuous_id)).continuousAt
    (isOpen_Ioo.mem_nhds h)

/-- Two different phases can only occur in the gaps. -/
theorem Fits.dead (h : Fits P y n) (hp : 0 < P) (ne : n ≠ m) :
    ¬Live P (shiftBack P m + y) := by
  rw [Fits, clock] at h
  rw [Live, clock]
  rintro ⟨_, lo, hi⟩
  rcases lt_or_gt_of_ne ne with e | e
  · have e' : (n:ℝ)+1 ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr e
    linarith [h.2, mul_le_mul_of_nonneg_right e' hp.le]
  · have e' : (m:ℝ)+1 ≤ n := by exact_mod_cast Int.add_one_le_iff.mpr e
    linarith [h.1, mul_le_mul_of_nonneg_right e' hp.le]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def roll (P : ℝ) (z : Circle) (u : Pair E) (n : ℤ) (y : V 4) : Fin 2 → E :=
  cscale (z^n : Circle) (fun i => crop P (u i) (shiftBack P n + y))

def wrap (P : ℝ) (z : Circle) (u : Pair E) : Pair E :=
  fun i y => roll P z u (lap P y) y i

variable (hp : 0 < P) (z : Circle) (u : Pair E)

theorem roll_zero (h : ¬Live P (shiftBack P n + y)) : roll P z u n y = 0 :=
  (congrArg (cscale _) (funext (fun i => (crop_zero (u i) h).eq_of_nhds))).trans (map_zero _)

theorem inside (P) : Inside (wrap P z u) := by
  intro y hy i
  have h : ¬Live P (shiftBack P (lap P y) + y) := by
    intro h
    exact hy.not_gt (by simpa [sp_add, shiftBack, sp_neg] using h.1)
  exact congrFun (roll_zero z u h) i

include hp

theorem match_roll (h : Fits P y n) (i) : wrap P z u i y = roll P z u n y i := by
  rw [wrap]
  by_cases e : n = lap P y
  · rw [e]
  · rw [roll_zero z u (h.dead hp e),
      roll_zero z u ((lap_fits hp y).dead hp (Ne.symm e))]

theorem turns : Turn P z (wrap P z u) := by
  intro y i
  have m : lap P (y + tx P 0) = lap P y + 1 := by
    change ⌊(y 0 + P) / P⌋ = _
    rw [add_div, div_self hp.ne', Int.floor_add_one]
    rfl
  have s (n : ℤ) : shiftBack P (n+1) + (y + tx P 0) = shiftBack P n + y := by
    rw [shiftBack, Int.cast_add, Int.cast_one, add_mul, one_mul]
    rw [show tx ((n:ℝ)*P + P) 0 = tx ((n:ℝ)*P) 0 + tx P 0 by rw [← tx_add, add_zero]]
    unfold shiftBack; abel
  rw [wrap, m, roll, s, zpow_add_one, mul_comm, Circle.coe_mul, cscale_mul]
  rfl

theorem cell (h : Cell P y) (i) : wrap P z u i =ᶠ[𝓝 y] u i := by
  have f : Fits P y 0 := by
    simp [Fits, shiftBack]; constructor <;> linarith [h.2.1, h.2.2]
  filter_upwards [f.near, crop_one (u i) h] with x fx ex
  rw [match_roll hp z u fx, roll]
  simpa [shiftBack] using ex

omit hp

theorem prime {J : Site} {a : Hy (Pair E)}
    (ha : ∀ (j : Fin 2) (x : Hy (V 4)), Ev (Live J.D.P x) → Primed J (a j) x)
    (i : Fin 2) (x : Hy (V 4)) :
    Primed J (wrap J.D.P J.z a i) x := by
  let N : Hy ℤ := lap J.D.P x
  let c : Hy Circle := J.z ^ N
  have k (j : Fin 2) : cscaleMat c i j ≲[J.low] 1 := by
    apply Budget.Bound.of_abs_le
    apply Eventually.of_forall
    intro _
    simpa using abs_cscaleMat_le c i j
  have t (j : Fin 2) := ((Primed.cropped (ha j _)).translate (shiftBack J.D.P N)
    (y := x)).smul (k j)
  refine ((t 0).add (t 1)).congr ?_
  filter_upwards [pos J] with _ hp
  filter_upwards [(lap_fits hp x).near] with y fy
  rw [match_roll hp _ _ fy, roll, cscale_apply, Fin.sum_univ_two]
  rfl

end Wrap

/-! ## Applying in the two chambers -/

open Window Wrap

variable [WaveSmoothAPI]

theorem local_solve {I : Type} [Fintype I] {p₀ p : Hy (Law I)}
    (h : Incoming p₀ p) (J : Site) : Local J p := by
  intro f hf
  choose u s t using fun i => h.solve (driver (hf.price i))
  have hu := eventually_all.mpr s
  let a : Hy (Pair (Vec I)) := fun i => u i
  have ha (i : Fin 2) (x : Hy (V 4)) (hx : Ev (Live J.D.P x)) : Primed J (a i) x := by
    have r := hx.mono fun h => h.region
    exact ⟨filter_all _ => ((¡hu) i x ¡r).1, t i x r⟩
  have hv := prime ha
  refine ⟨wrap J.D.P J.z a, ?_, .of_forall (inside J.z a _),
    eventually_all.mpr (fun i => Primed.cd (hv i)), ?_⟩
  · refine ⟨fun i => ⟨fun x _ => (hv i x).jets, fun _ x _ => (hv i x).smooth⟩, ?_⟩
    exact (pos J).mono fun hp => turns hp J.z a
  · filter_upwards [pos J, hu] with _ hp hu y hy i
    rw [j2_congr (cell hp _ _ hy i)]
    exact (hu i y (interior hy).region).2.trans (load_eq _ hy)

variable [PlateAPI]

theorem interior_site (J : Site) : Interior J := by
  have r := PlateAPI.pantry J.raw
  constructor
  · intro b
    refine local_solve (p₀ := Pof b J.D.raw J.D.dRaw) ?_ J
    exact {
      standard := J.raw.raw_std.map₂ J.raw.dRaw_std (Pof b)
      sound₀ := (r.raw.pan b 0).mono fun h => h.good
      sound := (r.pan b).mono fun h => h.good
      cd₀ k := (r.raw.pan b k).mono fun h => h.pde.cd
      cd := (r.pan b).mono fun h => h.pde.cd
      per := (r.pan b).mono fun h => h.pde.per
      close := (r.base_near.pde b).jets }
  · intro b
    refine local_solve (p₀ := Xof b J.D.raw J.D.dRaw) ?_ J
    exact {
      standard := J.raw.raw_std.map₂ J.raw.dRaw_std (Xof b)
      sound₀ := (r.raw.pan b 0).mono fun h => h.good
      sound := (r.pan b).mono fun h => h.good
      cd₀ k := (r.raw.pan b k).mono fun h => h.x.cd
      cd := (r.pan b).mono fun h => h.x.cd
      per := (r.pan b).mono fun h => h.x.per
      close := (r.base_near.x b).jets }

public theorem baked [WeatherAPI] [CovAPI] [EAlg.GeometryAPI] [EAlg.Reduced.ReducedAPI]
    [Valve] [Sense] [DilationAPI] : API :=
  Site.api (fun J => J.power) (fun J => (interior_site J).axis)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.House.Brick.Oven.baked

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Oven
