module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Supply
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Steps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.ConeCover.SobRRecover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleCut -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Recenter

-- internal

/-!
# Paradifferential propagation on the outflow domain

Prove `Supply.paraOK`: for one polynomial cutoff (the coarse
scale in para), we get polynomial propagation bounds at all
integer levels ≥ 2, and long-term high-pass contraction at
selected levels ≥ 3. This is part of [V] L7.3.

We work on the ambient torus with projections `Q` to represent
restrictions to the domain, and polynomial bounds on projected
states. Strategy:

* `of_energy`: low-level propagation bound for the base system z
  (the one satisfying `Supply`, **raw** evolution here). From
  ordinary first-order energy estimates: at level one the
  projected state norm can be estimated intrinsically.
* Fix cutoff and low-level constant (`Desk`). Consider now one
  period starting in the first period, and an additional negligible
  perturbation of z. `Gig` sets up a convenient extension q as
  guaranteed by `Supply`; we want polynomial operator bounds for
  its para evolution on restriction. This evolution is independent
  of extension in the class here (`Config.change`).
* Low comparison (`Toll`): compare with z raw. To estimate a
  trajectory at level one, pay a small factor on its level-one
  norm (para vs. raw; here we need our cutoff high enough) plus
  negligible times its level-two norm. High comparison (`Tax`):
  compare with a potential-replaced equation (`replacePot q L`);
  the latter has polynomial bounds at all levels of interest
  on the whole torus by `Steps`. At level k pay polynomial
  times norm at k−1.
* `Gig.flat`: to estimate level two, combine both comparisons, with
  absorption on the level-one norm (`Tax.launch`). Then induct
  up using just Tax. The final estimate holds for the original
  perturbation as well; also for arbitrary epochs (`all_epochs`).
* For contraction take very-high input (negligible one level down)
  in the unit ball, iterate the projected period map. Lift the
  iterates to full states with the HF defect relation for L
  (the limiting reference system). For one step (`Gig.hop`)
  evolve the potential-replaced equation (`Steps` provides HF for
  *its* propagator) and put in a correction so the projected output
  matches (`splice`); high comparison makes the correction negligible.
  Then iterate (`Gig.hops`): we have HF on the full time interval.
  `Desk.diesHigh` now gets the bound from the transport contraction
  hypothesis on reference rays.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

-- begin internal

section
namespace Steps

open Set Filter Topology MeasureTheory Wave Wave.HF Torus
open scoped Accelerate

variable {ι : Type} [Fintype ι]

open Aug (Stage)
variable {s : Stage}
open scoped Real

abbrev Q (s : Stage) (t : ℝ) : State ι → State ι := Boundary.out.proj s.cover (s.slice t)

abbrev W (s : Stage) (a : LinearEq ι) (m : Mode) (t p : ℝ) :=
  Q s t ∘ a.U m t p

theorem op_Q (hs : s.Valid) (j : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t, (Y ι).Op j (Y ι) j (Q s t) C := by
  obtain ⟨n, C, _, h⟩ := Boundary.op_proj ι j
  exact ⟨_, (h .out (hs.cover 0)).nonneg, fun t => h .out (hs.cover t)⟩

/-! ### Real-variable bridge -/

section Photo
variable {a : LinearEq ι} {u : X 4 → ι → ℝ} {I : Set ℝ} {t : ℝ} {x : State ι}

abbrev frame (u : X 4 → ι → ℝ) (t : ℝ) (k : Slot) (i : ι) (y : X 3) : ℂ :=
  first u (X.cons t y) k i

/-- Physical slice realizes Fourier state. -/
structure Photo (u : X 4 → ι → ℝ) (t : ℝ) (x : State ι) : Prop where
  ct : Continuous (slice (first u) t)
  fc (k i) : Torus.fc (frame u t k i) = x.jet k i

theorem photo {n} (h : LSol n I a 0 u) (ht : t ∈ I)
    (e : (ydata u t).realState = x) : Photo u t x := by
  have r y : CAt 2 u (X.cons t y) := h.smooth _ (by simpa [Wave.slab])
  constructor
  · exact continuous_iff_continuousAt.mpr fun y =>
      (cAt_slice ((r y).jet (n := 1) ((r y).pd 0 le_rfl))).continuousAt
  · rw [← e]
    rintro (_|j) i
    · rfl
    refine Fin.cases rfl (fun k => ?_) j
    exact fcr_slice_probe (h.path.has t ht).1.per (fun y => (r y).lower (by decide))
      k (ContinuousLinearMap.proj i)

theorem Photo.lp (h : Photo u t x) (k i) : MemLp (frame u t k i) 2 (μ 3) :=
  memLp_μ (Complex.continuous_ofReal.comp (continuous_pi_iff.mp
    (continuous_pi_iff.mp h.ct k) i)) 2

def mass (s : Stage) (u : X 4 → ι → ℝ) (t : ℝ) : ℝ :=
  ∫ y in cell (s.slice t), ‖slice (first u) t y‖^2 ∂μ 3

theorem mass_nn : 0 ≤ mass s u t := integral_nonneg fun _ => sq_nonneg _

theorem mass_eq (hs : s.Valid) : mass s u t = cvol 3 * eSq s.slice t u := by
  have sub : s.slice t ⊆ cube 3 := fun _ hy =>
    mem_cube_of_lt ((Aug.norm_slice hs.small hy).trans_lt (by linarith only [Real.two_le_pi]))
  rw [mass, ← integral_indicator (isOpen_cell _).measurableSet, integral_μ, smul_eq_mul,
    integral_indicator (isOpen_cell _).measurableSet,
    Measure.restrict_restrict (isOpen_cell _).measurableSet, cell_inter_cube sub]
  rfl

lemma intsq {E : Type} [NormedAddCommGroup E] {f : X 3 → E} (h : MemLp f 2 (μ 3)) :
    Integrable (fun y => ‖f y‖^2) (μ 3) := by
  simpa using h.integrable_norm_rpow (by norm_num) (by norm_num)

theorem Photo.int (h : Photo u t x) :
    Integrable (fun y => ‖slice (first u) t y‖^2) (μ 3) :=
  intsq (memLp_μ h.ct 2)

theorem Photo.mass_le (h : Photo u t x) {r : ℝ} (hx : (Y ι).Bd 1 x r) :
    mass s u t ≤ (Fintype.card (Slot × ι)) * r^2 := by
  let f (p : Slot × ι) := frame u t p.1 p.2
  have pt y : ‖slice (first u) t y‖ ^ 2 ≤ ∑ p, ‖f p y‖^2 := by
    refine (Real.le_sqrt (norm_nonneg _) (by positivity)).mp
      ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ?_)
    apply le_trans _ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ (k, i)))
    dsimp only [f, frame, slice]
    rw [Complex.norm_real]
  apply le_trans (setIntegral_le_integral h.int (.of_forall fun _ => sq_nonneg _))
  have hi p : Integrable (fun y => ‖f p y‖^2) (μ 3) := intsq (h.lp _ _)
  apply le_trans (integral_mono h.int (integrable_finsetSum _ fun p _ => hi p) pt)
  rw [integral_finsetSum _ (fun p _ => hi p), ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p _ => (Real.sqrt_le_iff.mp ((bd_fc_iff (h.lp _ _)).mp ?_)).2
  rw [h.fc]
  simpa only [sub_self] using hx.jet p.1 p.2

theorem Photo.localize (h : Photo u t x) (k i) :
    ∃ v, (tor 3).Bd 0 v √(mass s u t) ∧ EqIn v (x.jet k i) (s.slice t) := by
  have hm := (isOpen_cell (s.slice t)).measurableSet
  have hi := h.lp k i
  have hj := hi.indicator hm
  refine ⟨_, (bd_fc_iff hj).mpr (Real.sqrt_le_sqrt ?_), ?_⟩
  · rw [mass, ← integral_indicator hm]
    refine integral_mono (intsq hj) (h.int.indicator hm) (fun y => ?_)
    by_cases hy : y ∈ cell (s.slice t)
    · rw [indicator_of_mem hy, indicator_of_mem hy, frame, Complex.norm_real]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)) 2
    · simp [indicator_of_notMem hy]
  · rw [← h.fc]
    exact (eqIn_fc_iff (hj.integrable (by norm_num)) (hi.integrable (by norm_num))).mpr
      (.of_forall fun _ hy => indicator_of_mem hy _)

open Torus.ConeCover

/-- Projected norm controlled by restricted mass, via an extension estimate. -/
theorem snapshot (hs : s.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} {x : State ι} {u}, Photo u t x → (Y ι).Has 1 x →
      (Y ι).Bd 1 (Q s t x) (C * √(mass s u t)) := by
  let c := recConst 3 1 * s.cover.loss 1 ^ 2
  have hc : 0 ≤ c := mul_nonneg (zero_le_one.trans (one_le_recConst ..)) (sq_nonneg _)
  refine ⟨2 * (Fintype.card ι) * c, by positivity, fun {t x u} h hx => ?_⟩
  rw [mul_assoc]
  apply Y.bd
  · intro i
    have g := (hs.cover t).intrinsic_int (hx.y1 i).slow 1 √(mass s u t) (by
      rintro (_|⟨j, _|⟨_, w⟩⟩) hw
      · exact h.localize none i
      · exact h.localize (some j.succ) i
      · simp at hw)
    rw [Nat.cast_one] at g
    exact g
  · intro i
    have g := (hs.cover t).intrinsic (hx.y2 i).slow 0 1 0 (by norm_num) √(mass s u t) (by
      rintro (_|_) hw
      · exact h.localize (some 0) i
      · simp at hw)
    rw [Nat.cast_zero, zero_add] at g
    rw [sub_self]
    exact g

theorem mass_transfer (hs : s.Valid) {p q B : ℝ} (hi : Icc p q ⊆ I) {n}
    (h : LSol n I a 0 u) (he : Estimate s.slice a p q B) :
    mass s u q ≤ B * mass s u p := by
  have e : ∫ x in spaceTime s.slice (Icc p q), ‖residual a u x‖^2 = 0 := by
    -- pointwise zero on the tube
    refine setIntegral_eq_zero_of_forall_eq_zero ?_
    intro x hx
    change ‖pds [0, 0] u x - (a x).acc u x‖ ^ 2 = 0
    rw [h.eqn _ (hi hx.1)]
    simp
  have g := he u (fun _ hx => h.smooth _ (hi hx.1))
  rw [e, add_zero] at g
  rw [mass_eq hs, mass_eq hs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left g (cvol_nonneg _)

end Photo

open scoped ComplexConjugate

/-- It suffices to estimate on smooth real data. -/
theorem of_real {E : Type} [AddCommGroup E] [Module ℂ E] {S : HScale E} {f : E → E} {d A B : ℝ}
    (hf : S.Op d S d f A) (hB : 0 ≤ B)
    (h : ∀ {x}, S.Fast x → S.bar x = x → S.Bd d (f x) (B * S.norm d x)) :
    S.Op d S d f (2*B) := by
  have bd {x r} (hx : S.Bd d x r) (hr : S.bar x = x) : S.Bd d (f x) (B * r) := by
    have hl : S.Lim d (fun p => S.cut p x) atTop x :=
      ⟨hx.has, .of_forall (hx.has.cut ·), hx.has.tendsto_cut⟩
    refine (hf.has hx.has).bd.mono (le_trans ?_ (mul_le_mul_of_nonneg_left hx.norm_le hB))
    exact le_of_tendsto_of_tendsto' (hf.lim hl).norm (hl.norm.const_mul B) fun p =>
      (h (hx.has.reg.fast_cut p) (by rw [hx.has.bar_cut, hr])).norm_le
  refine ⟨hf.add, hf.smul, fun {x r} hx => ?_⟩
  have hr := bd (hx.add hx.bar) (by rw [S.bar_add, S.bar_bar, add_comm])
  have hi := bd ((hx.sub hx.bar).smul Complex.I) (by
    rw [S.bar_smul, S.bar_sub, S.bar_bar, Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
  rw [hf.smul _ (hx.sub hx.bar).has] at hi
  have hn := hi.smul (-Complex.I)
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, norm_neg, Complex.norm_I, one_mul, one_mul] at hn
  have g := hr.add hn
  rw [← hf.add (hx.add hx.bar).has (hx.sub hx.bar).has,
    show (x + S.bar x) + (x - S.bar x) = x + x by abel, ← two_smul ℂ, hf.smul _ hx.has] at g
  have e := g.smul 2⁻¹
  rw [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0), norm_inv, Complex.norm_ofNat] at e
  exact e.mono (by apply le_of_eq; ring)

/-- Turn energy estimate into projected operator bound by density. -/
theorem of_energy (hs : s.Valid) :
    ∃ D : ℝ, ∀ {a : LinearEq ι} {l r p q B : ℝ},
      l < r → a.Valid .raw (Icc l r) 4 →
      p ∈ Icc l r → q ∈ Icc l r →
      Estimate s.slice a p q B →
      (Y ι).Op 1 (Y ι) 1 (W s a .raw q p) (D * (1+|B|)) := by
  obtain ⟨C, hC, h⟩ := snapshot (ι := ι) hs
  let N : ℝ := Fintype.card (Slot × ι)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨2 * C * √N, ?_⟩
  intro a l r p q B hl hv hp hq he
  have g := hv.lower (t := 1) (by norm_num) (by norm_num)
  obtain ⟨_, op⟩ := g.op_U
  obtain ⟨_, _, opQ⟩ := op_Q (ι := ι) hs 1
  rw [mul_assoc, mul_assoc]
  refine of_real ((opQ q).comp (op q hq p hp)) (by positivity) ?_
  intro x hx hr
  have hv' : a.Valid .raw (Icc l r) (4:ℕ) := by simpa
  obtain ⟨u, hu, eq⟩ := hv'.homogeneous_real hl hp le_rfl (hx _) hr
  have pp := photo hu hp ((eq p hp).trans (g.U_self hp (hx _)))
  refine (h (photo hu hq (eq q hq)) ((op q hq p hp).has (hx _))).mono ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hb : B ≤ (1+|B|)^2 :=
    (le_abs_self _).trans (by nlinarith only [abs_nonneg B])
  refine le_trans (Real.sqrt_le_sqrt
    ((mass_transfer hs (Icc_subset_Icc hp.1 hq.2) hu he).trans
      (mul_le_mul hb (pp.mass_le (hx 1).bd) mass_nn (sq_nonneg _)))) ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hn,
    Real.sqrt_sq ((Y ι).norm_nonneg _ _),
    ← mul_assoc, mul_comm (1+|B|)]

/-! ### Changing epoch -/

abbrev slabAt (s : Stage) (t : ℝ) := Icc t (t+s.L)

theorem valid_one {a : LinearEq ι} {t M} (h : a.Low (slabAt s t) M) :
    a.Valid .raw (slabAt s t) 1 :=
  (h.bounds ordConnected_Icc isCompact_Icc _ (by norm_num) (by norm_num)).valid

abbrev near (K : Scale) (s : Stage) (t : ℋ ℝ) (a p : ℋ (LinearEq ι)) :=
  Nearby K s.slice (slabAt s t) a p

abbrev poly (K : Scale) (s : Stage) (t : ℋ ℝ) (p : ℋ (LinearEq ι)) (n : ℋ ℕ) (d : ℝ) :=
  Poly K s.slice (slabAt s t) s.cover p (.para s.cover n) d

section
open Wave.Recenter
variable {K : Scale} {a : ℋ (LinearEq ι)}

theorem nearby_shift {p : ℋ (LinearEq ι)} {t t' e : ℋ ℝ} (h : near K s t a p)
    (he : Ev (MapsTo (· + e) (slabAt s t') (slabAt s t)))
    (hs : Ev (Function.Periodic s.slice e)) (hp : Ev (Function.Periodic a (X.cons e 0))) :
    near K s t' a (eqShift e p) := by
  have hmap : Ev (MapsTo (plusT e) (region s.slice (slabAt s t'))
      (region s.slice (slabAt s t))) := by
    evt [he, hs] with he hs
    exact fun _ hx => ⟨he hx.1, by simpa [zero_plus, tail_plus, hs _] using hx.2⟩
  have eq : Ev (eqShift e p - a = (p-a) ∘ plusT e) := by
    evt [hp] with hp
    funext x
    simp only [Pi.sub_apply, eqShift, Function.comp_apply, plusT, hp _]
  constructor
  · evt [he, h.valid] with he hv
    obtain ⟨_, hl⟩ := hv.low
    exact valid_one (low_shift he hl)
  · evt [he, hs, h.out] with he hs ho
    exact out_shift he hs ho
  · evt [eq, hmap, h.reg] with eq hm hr
    rw [eq]
    exact fun _ hx => cAt_shift (hr _ (hm hx))
  · intro x hx w hw
    refine (h.close _ ((hmap.and hx).mono fun g => g.1 g.2) _ hw).congr ?_
    evt [eq] with eq
    rw [eq, pds_shift]

theorem all_epochs (hs : s.Valid) (hp : Ev (Function.Periodic a (X.cons s.L 0)))
    {n d} (g : ∀ (t : ℋ ℝ) p, Ev (t ∈ Icc 0 s.L) → near K s t a p → poly K s t p n d)
    (t p) (h : near K s t a p) : poly K s t p n d := by
  let k : ℋ ℤ := (existsUnique_sub_zsmul_mem_Ico hs.pos t 0).choose
  let e : ℋ ℝ := k • s.L
  have ht : Ev (t-e ∈ Icc 0 s.L) := by
    evt []
    have : t-e ∈ Icc 0 (0+s.L) :=
      Ico_subset_Icc_self (existsUnique_sub_zsmul_mem_Ico hs.pos t 0).choose_spec.1
    rwa [zero_add] at this
  have hm : Ev (MapsTo (· + e) (slabAt s (t-e)) (slabAt s t)) := by
    evt []
    rintro u ⟨h₁, h₂⟩
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  have he : Ev (Function.Periodic s.slice e) := Ev.all (hs.echo.zsmul k)
  have h' := nearby_shift h hm he (by
    evt [hp] with hp
    have eq : X.cons e (0 : X 3) = k • X.cons s.L 0 := by
      rw [← Int.cast_smul_eq_zsmul ℝ, ← X.cons_smul, smul_zero]
      dsimp only [e]
      rw [zsmul_eq_mul]
    exact eq ▸ hp.zsmul k)
  obtain ⟨C, hC, op⟩ := g _ _ ht h'
  refine ⟨C, hC, ?_⟩
  evt [op, hm, he, h.valid, h'.valid] with op hm he hv hv'
  have back {u} (hu : u ∈ slabAt s t) : u-e ∈ slabAt s (t-e) :=
    ⟨sub_le_sub_right hu.1 _, by linarith only [hu.2]⟩
  intro u hu v hv0 huv
  refine (op _ (back hu) _ (back hv0) (by gcongr)).congr ?_
  intro x hx
  rw [Function.comp_apply,
    U_shift hm (hv.para ..) (hv'.para ..) (back hu) (back hv0) hx,
    ← he (v-e), sub_add_cancel, sub_add_cancel]
  rfl

end

/-! ### Projected evolution -/

abbrev preset (s : Stage) (n : ℕ) := Mode.para s.cover n

structure Config (s : Stage) (I : Set ℝ) (a : LinearEq ι) (m : Mode) (d : ℝ) : Prop where
  stage : s.Valid
  valid : a.Valid m I d
  out : Outflow a.wp I s.slice
  loc : ∀ t ∈ I, m.Local (s.slice t)

theorem config (hs : s.Valid) {a : LinearEq ι} {I : Set ℝ} (hv : a.Valid .raw I 1)
    (ho : Outflow a.wp I s.slice) (n : ℕ) (d : ℝ) :
    Config s I a (preset s n) d :=
  ⟨hs, hv.para .., ho, fun t _ => (hs.cover t).samples_self⟩

def Flat (s : Stage) (I : Set ℝ) (a : LinearEq ι) (m : Mode) (d C : ℝ) :=
  ∀ p ∈ I, ∀ q ∈ I, p ≤ q → (Y ι).Op d (Y ι) d (W s a m q p) C

namespace Config

variable {a b : LinearEq ι} {I : Set ℝ} {m n : Mode} {p q d : ℝ} {x y : State ι}
  (h : Config s I a m d)
include h

theorem flat : ∃ C, Flat s I a m d C := by
  obtain ⟨_, op⟩ := h.valid.op_U
  obtain ⟨_, _, proj⟩ := op_Q (ι := ι) h.stage d
  exact ⟨_, fun p hp q hq _ => (proj q).comp (op q hq p hp)⟩

theorem sliceHas (hp : p ∈ I) : Torus.Has 5 (slice a p) := by
  obtain ⟨_, hl⟩ := h.valid.low
  exact (hl.bd p hp).has

theorem gen (hp : p ∈ I) (hx : (Y ι).Has d x) : (Y ι).Has (d-1) (a.gen m p x) :=
  (h.valid.op_gen.choose_spec p hp).has hx

theorem gen_eq (hp : p ∈ I) (hx : (Y ι).Has d x) (hy : (Y ι).Has d y)
    (e : x.EqIn y (s.slice p)) :
    (a.gen m p x).EqIn (a.gen m p y) (s.slice p) :=
  LinearEq.local_gen h.valid.level (h.sliceHas hp) (h.sliceHas hp)
    (fun _ _ => rfl) hx hy e (h.loc _ hp)

theorem u (hp : p ∈ I) (hq : q ∈ I) (hx : (Y ι).Has d x) :
    (Y ι).Has d (a.U m q p x) :=
  (h.valid.op_U.choose_spec q hq p hp).has hx

theorem change (g : Config s I b m d)
    (hab : EqOn a b (region s.slice I))
    (hp : p ∈ I) (hq : q ∈ I) (le : p ≤ q) (hx : (Y ι).Has d x) (hy : (Y ι).Has d y)
    (e : x.EqIn y (s.slice p)) :
    W s a m q p x = W s b m q p y := by
  rw [W, W, Function.comp_apply, Function.comp_apply]
  refine (Boundary.out_eq_iff (h.stage.cover q) (h.u hp hq hx).reg (g.u hp hq hy).reg).mpr
    (h.valid.U_out_congr h.out h.loc (fun t _ => ⟨_, h.stage.cover t⟩)
      hp hq le hx hy e g.valid ?_)
  rintro t ht z ⟨k, hk⟩
  rw [← (h.sliceHas ht).per z k, ← (g.sliceHas ht).per z k]
  exact hab ⟨by simpa, by simpa using interior_subset hk⟩

theorem eq (hp : p ∈ I) (hq : q ∈ I) (le : p ≤ q)
    (hx : (Y ι).Has d x) (hy : (Y ι).Has d y) (e : x.EqIn y (s.slice p)) :
    W s a m q p x = W s a m q p y :=
  h.change h (fun _ _ => rfl) hp hq le hx hy e

theorem through (g : Config s I b n d) (hd : 0 ≤ d)
    (hp : p ∈ I) (hq : q ∈ I) (le : p ≤ q)
    (hx : (Y ι).Has d x) (hy : (Y ι).Has d y) (e : x.EqIn y (s.slice p)) :
    W s b n q p (leak a m b n id p x) = W s b n q p (leak a m b n id p y) := by
  have k : Config s I b n (d-1) :=
    {g with valid := g.valid.lower (down _) (by intro; linarith only [hd])}
  have op := k.flat.choose_spec p hp q hq le
  simp only [leak, id_eq]
  rw [op.sub (h.gen hp hx) (g.gen hp hx), op.sub (h.gen hp hy) (g.gen hp hy),
    k.eq hp hq le (h.gen hp hx) (h.gen hp hy) (h.gen_eq hp hx hy e),
    k.eq hp hq le (g.gen hp hx) (g.gen hp hy) (g.gen_eq hp hx hy e)]

/-- Comparison reducing to generator leaks on the *projected*
trajectory: in the Duhamel integral we can project this input
to the leak, by locality (`through`). -/
theorem weigh (g : Config s I b n d) (hd : 0 ≤ d)
    {C} (op : Flat s I b n d C) (hp : p ∈ I) (hq : q ∈ I) (le : p ≤ q)
    (len : q - p ≤ s.L)
    (hx : (Y ι).Has d x) {B : ℝ}
    (hB : ∀ t ∈ I, p ≤ t → (Y ι).Bd d (leak a m b n id t (W s a m t p x)) B) :
    (Y ι).Bd d (W s a m q p x - W s b n q p x) (s.L * (C * B)) := by
  obtain ⟨_, _, proj⟩ := op_Q (ι := ι) h.stage (d-1)
  have hl : |q-p| ≤ s.L := by rwa [abs_of_nonneg (sub_nonneg.mpr le)]
  apply compare h.valid g.valid hd (op_id le_rfl) (op_id le_rfl) (proj q) hp hq hx hl
  rw [uIcc_of_le le]
  intro t ht
  have hi := h.valid.interval.out hp hq ht
  have u := h.u hp hi hx
  have e := Boundary.eqIn_out (h.stage.cover t) u.reg
  change (Y ι).Bd d (W s b n q t _) _
  rw [h.through g hd hi hq ht.2 u ((h.flat.choose_spec p hp t hi ht.1).has hx) e.symm]
  exact (op t hi q hq ht.2).bd (hB t hi ht.1)

end Config

/-! ### The two comparisons -/

section Rates
variable {a b z : LinearEq ι} {τ d C D : ℝ} {m : Mode}

theorem len {p q} (hp : p ∈ slabAt s τ) (hq : q ∈ slabAt s τ) : q-p ≤ s.L := by
  linarith only [hp.1, hq.2]

/-- High level book-keeping: polynomial control of the
potential-replaced system, and order −1 cost of putting the
potential back. -/
structure Tax (s : Stage) (τ : ℝ) (a b : LinearEq ι) (m : Mode) (d C D : ℝ) : Prop where
  src : Config s (slabAt s τ) a m d
  tgt : Config s (slabAt s τ) b m d
  bd : Flat s (slabAt s τ) b m d C
  cost : ∀ t ∈ slabAt s τ, ∀ x R, (Y ι).Bd (d-1) x R →
    (Y ι).Bd d (leak a m b m id t x) (D*R)
  lev : 0 ≤ d

def slope (s : Stage) (C D : ℝ) := s.L*C*D

variable {p q : ℝ} {x : State ι} {R S : ℝ}

theorem Tax.diff (h : Tax s τ a b m d C D)
    (hp : p ∈ slabAt s τ) (hq : q ∈ slabAt s τ) (le : p ≤ q)
    (hx : (Y ι).Has d x)
    (hR : ∀ t ∈ slabAt s τ, p ≤ t → (Y ι).Bd (d-1) (W s a m t p x) R) :
    (Y ι).Bd d (W s a m q p x - W s b m q p x) (slope s C D * R) := by
  rw [slope, mul_assoc, mul_assoc]
  exact h.src.weigh h.tgt h.lev h.bd hp hq le (len hp hq) hx
    (fun t ht hpt => h.cost t ht _ _ (hR t ht hpt))

theorem Tax.step (h : Tax s τ a b m d C D)
    (hp : p ∈ slabAt s τ) (hq : q ∈ slabAt s τ) (le : p ≤ q)
    (hx : (Y ι).Bd d x S)
    (hR : ∀ t ∈ slabAt s τ, p ≤ t → (Y ι).Bd (d-1) (W s a m t p x) R) :
    (Y ι).Bd d (W s a m q p x) (slope s C D * R + C*S) := by
  simpa only [sub_add_cancel] using
    (h.diff hp hq le hx.has hR).add ((h.bd p hp q hq le).bd hx)

theorem Tax.climb (h : Tax s τ a b m d C D)
    (l : Flat s (slabAt s τ) a m (d-1) S) :
    Flat s (slabAt s τ) a m d (slope s C D * S + C) := by
  intro p hp q hq le
  refine { h.src.flat.choose_spec p hp q hq le with bd := ?_ }
  intro x R hx
  rw [add_mul, mul_assoc]
  exact h.step hp hq le hx (fun t ht hpt => (l p hp t ht hpt).bd (hx.lower (down _)))

/-- Low comparison with base raw. `D` and `E` are the
para and system errors. -/
structure Toll (s : Stage) (τ : ℝ) (a z : LinearEq ι) (m : Mode) (A D E : ℝ) : Prop where
  src : Config s (slabAt s τ) a m 1
  tgt : Config s (slabAt s τ) z .raw 1
  bd : Flat s (slabAt s τ) z .raw 1 A
  cost : ∀ t ∈ slabAt s τ, ∀ x R S, (Y ι).Bd 1 x R → (Y ι).Bd 2 x S →
    (Y ι).Bd 1 (leak a m z .raw id t x) (D*R + E*S)

theorem Config.sup (h : Config s (slabAt s τ) a m 1) (hp : p ∈ slabAt s τ)
    (hx : (Y ι).Has 1 x) :
    ∃ B, 0 ≤ B ∧ ∀ S, (∀ t ∈ slabAt s τ, p ≤ t → (Y ι).Bd 1 (W s a m t p x) S) ↔ B ≤ S := by
  let f := fun t => (Y ι).norm 1 (W s a m t p x)
  let F := f '' (slabAt s τ ∩ Ici p)
  obtain ⟨_, op⟩ := h.flat
  have hb : BddAbove F := ⟨_, by rintro _ ⟨t, ⟨ht, hpt⟩, rfl⟩; exact (op p hp t ht hpt).norm_le hx⟩
  have hf : f p ∈ F := ⟨p, ⟨hp, self_mem_Ici⟩, rfl⟩
  refine ⟨_, ((Y ι).norm_nonneg ..).trans (le_csSup hb hf), fun S => ⟨fun g => ?_, fun g t ht hpt => ?_⟩⟩
  · exact csSup_le ⟨_, hf⟩ (by rintro _ ⟨t, ⟨ht, hpt⟩, rfl⟩; exact (g t ht hpt).norm_le)
  · exact ((op p hp t ht hpt).has hx).bd.mono ((le_csSup hb ⟨t, ⟨ht, hpt⟩, rfl⟩).trans g)

/-- Base step: estimate the level-one supremum B by low comparison,
paying also for the level-two supremum, in turn estimated in
terms of B by high comparison. Thus control B by absorption, and
substitute back into the high estimate. -/
theorem Tax.launch {A D' E : ℝ} (h : Tax s τ a b m 2 C D)
    (l : Toll s τ a z m A D' E)
    (small : slope s A D' + slope s A E * slope s C D ≤ 1/2) :
    Flat s (slabAt s τ) a m 2 (slope s C D * (2*(A+slope s A E*C)) + C) := by
  intro p hp q hq le
  refine { h.src.flat.choose_spec p hp q hq le with bd := ?_ }
  intro x R hx
  have hx' := hx.lower (show (1:ℝ) ≤ 2 by norm_num)
  obtain ⟨B, hB, sup⟩ := l.src.sup hp hx'.has
  have hl := (sup B).mpr le_rfl
  have hh t ht hpt := h.step hp (q := t) ht hpt hx (R := B) (by norm_num only; exact hl)
  have g := (sup _).mp (fun t ht hpt => by
    have diff := l.src.weigh l.tgt zero_le_one l.bd hp ht hpt (len hp ht) hx'.has
      (fun u hu hpu => l.cost _ hu _ _ _ (hl u hu hpu) (hh u hu hpu))
    simpa only [sub_add_cancel] using diff.add ((l.bd p hp t ht hpt).bd hx'))
  have bound : B ≤ 2*(A+slope s A E*C)*R := by
    have k := mul_le_mul_of_nonneg_right small hB
    unfold slope at g k ⊢
    linarith only [g, k]
  rw [add_mul, mul_assoc]
  exact h.step hp hq le hx (by norm_num only; exact (sup _).mpr bound)

end Rates

/-! ### Uniform choices of coefficients -/

variable [DecidableEq ι]

/-- Fix a cutoff after seeing the low energy constant and the
coefficient size cap. -/
structure Desk (K : Scale) (s : Stage) (M : ℋ ℝ) (L : LinearEq ι)
    (z : ℋ (LinearEq ι)) (levels : Set ℕ) (n : ℋ ℕ) (A : ℋ ℝ) : Prop
    extends Supply K s M L z levels where
  flat (τ : ℋ ℝ) : Ev (τ ∈ Icc 0 s.L) → Ev (Flat s (slabAt s τ) z .raw 1 A)
  energyFee : K.Modt A
  coarse : K.Modt ((2:ℝ)^n)
  shrink : Cv (cut n * M) 0
  fade : Cv (A * (cut n * M)) 0

variable {K : Scale} {M : ℋ ℝ} {L : LinearEq ι} {z : ℋ (LinearEq ι)} {levels : Set ℕ}

open Scale

theorem cheap (K : Scale) (C : ℝ) : K.Modt C := (K.const_bd C).modt

theorem coarse {x y : ℋ ℝ} (hx : K.Modt x) (hy : K.Modt y) :
    ∃ n : ℋ ℕ, K.Modt ((2:ℝ)^n) ∧ Cv (cut n*x) 0 ∧ Cv (cut n*y) 0 := by
  let b : ℋ ℝ := 1 + ‖x‖ + ‖y‖
  have hb [Cur] : 1 ≤ b := by unfold b; linarith only [norm_nonneg x, norm_nonneg y]
  have g [Cur] := exists_nat_pow_near
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le K.one_lt.le hb) (n := 4))
    (show (1:ℝ) < 2 by norm_num)
  let n : ℋ ℕ := g.choose+1
  have hk : Cv K.val⁻¹ 0 := (tendsto_atTop.mpr K.large).inv_tendsto_atTop
  have tiny (w : ℋ ℝ) (hw : ∀ [Cur], ‖w‖ ≤ b) : Cv (cut n*w) 0 := by
    refine squeeze_zero_norm (fun _ => ?_) hk
    rw [norm_mul, Real.norm_of_nonneg (by unfold cut; positivity : 0 ≤ cut n)]
    have hp : 0 < b := zero_lt_one.trans_le hb
    refine le_trans (mul_le_mul (Real.rpow_le_rpow_of_nonpos (pow_pos (mul_pos K.pos hp) _)
      g.choose_spec.2.le (by norm_num)) hw (norm_nonneg _) (by positivity)) ?_
    rw [← Real.rpow_natCast_mul (mul_nonneg K.pos.le hp.le),
      show ((4:ℕ):ℝ) * -0.25 = -1 by norm_num, Real.rpow_neg_one, mul_inv,
      mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
  refine ⟨n, ?_, tiny x (fun [_] => by unfold b; linarith only [norm_nonneg y]),
    tiny y (fun [_] => by unfold b; linarith only [norm_nonneg x])⟩
  have m : K.Modt b := ((cheap K _).add hx.norm).add hy.norm
  refine (((K.val_mag.bd.modt.mul m).pow 4).mul (cheap K 2)).mono_left ?_
  evt []
  rw [Real.norm_of_nonneg (by positivity)]
  apply le_trans _ (le_abs_self _)
  dsimp only [n]
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right g.choose_spec.1 (by norm_num)

theorem setup (h : Supply K s M L z levels) : ∃ n A, Desk K s M L z levels n A := by
  obtain ⟨B, hB, he⟩ := h.energy
  obtain ⟨D, hd⟩ := of_energy (ι := ι) h.valid
  let A : ℋ ℝ := D * (1+|B|)
  have hA : K.Modt A := (cheap K D).mul ((cheap K 1).add hB.norm)
  obtain ⟨n, hn, shrink, fade⟩ := coarse h.modt (hA.mul h.modt)
  refine ⟨n, A, h, ?_, hA, hn, shrink, fade.congr (fun _ => mul_left_comm ..)⟩
  intro τ hτ
  evt [he, (h.lined τ hτ).low] with he hl
  intro p hp q hq le
  exact hd (l := τ) (r := τ+s.L) (lt_add_of_pos_right _ h.valid.pos)
    ((hl.bounds ordConnected_Icc isCompact_Icc _ (by norm_num) (by norm_num)).valid)
    hp hq (he p q le (by linarith only [len hp hq]))

variable {n : ℋ ℕ} {A : ℋ ℝ}

/-- One epoch τ with a perturbation p and convenient extension q. -/
structure Gig (desk : Desk K s M L z levels n A)
    (τ : ℋ ℝ) (p q : ℋ (LinearEq ι)) : Prop where
  epoch : Ev (τ ∈ Icc 0 s.L)
  near : near K s τ z p
  lined : Lined K s M L (slabAt s τ) q
  agree : Ev (EqOn q p (region s.slice (slabAt s τ)))
  close : ∃ δ : ℋ ℝ, K.Negl δ ∧ Ev (∀ r ∈ slabAt s τ, Torus.Bd 6 (slice (q-z) r) δ)

theorem Desk.gig (desk : Desk K s M L z levels n A)
    {τ : ℋ ℝ} (ht : Ev (τ ∈ Icc 0 s.L)) {p} (hp : near K s τ z p) :
    ∃ q, Gig desk τ p q :=
  let ⟨q, g, e, c⟩ := desk.extend _ _ ht hp
  ⟨q, ht, hp, g, e, c⟩

namespace Gig

variable {desk : Desk K s M L z levels n A}
    {τ : ℋ ℝ} {p q : ℋ (LinearEq ι)} (h : Gig desk τ p q)
include h

theorem cfg (d : ℝ) : Ev (Config s (slabAt s τ) q (preset s n) d) := by
  evt [h.lined.low, h.lined.out] with l o
  exact config desk.valid (valid_one l) o n d

theorem cfg_p (d : ℝ) : Ev (Config s (slabAt s τ) p (preset s n) d) := by
  evt [h.near.valid, h.near.out] with v o
  exact config desk.valid v o n d

theorem cfg_b (d : ℝ) : Ev (Config s (slabAt s τ) (replacePot q L) (preset s n) d) := by
  evt [h.lined.low_replace, h.lined.out] with l o
  exact config desk.valid (valid_one l) o n d

theorem chain : Chain K n (slabAt s τ) (replacePot q L) L M := by
  refine ⟨strong h.lined.singular, desk.modt, ?_, desk.shrink, desk.coarse⟩
  let fst : Coeff ι →L[ℝ] WP := ContinuousLinearMap.fst ..
  have norm : ‖fst‖ ≤ 1 :=
    fst.opNorm_le_bound zero_le_one (fun x => by rw [one_mul]; exact le_max_left ..)
  evt [h.lined.low_replace, h.lined.cap_replace] with l c
  exact fun t ht => ⟨l.bd t ht, ((c t ht).clm fst).mono
    (mul_le_of_le_one_left (c t ht).nonneg norm)⟩

theorem tax {d : ℕ} (hd : 1 ≤ d) :
    ∃ C D : ℋ ℝ, K.Modt C ∧ K.Modt D ∧
      Ev (Tax s τ q (replacePot q L) (preset s n) d C D) := by
  obtain ⟨F, f, op⟩ := (h.chain.travel s.cover d hd).op
  obtain ⟨B, _, proj⟩ := op_Q (ι := ι) desk.valid d
  obtain ⟨D, fee, cost⟩ := lower_bound ι s.cover d
  refine ⟨_, _, (cheap K B).mul f, (fee K n desk.coarse).mul desk.modt, ?_⟩
  evt [op, h.cfg d, h.cfg_b d, h.lined.low, h.lined.low_replace] with op src tgt h₁ h₂
  exact ⟨src, tgt, fun _ hp t ht _ => (proj t).comp (op t ht _ hp),
    fun t ht _ _ hx => cost n (h₁.bd _ ht) (h₂.bd _ ht)
      ⟨fun _ => rfl, fun _ _ => rfl⟩ hx, Nat.cast_nonneg d⟩

theorem toll : ∃ D E : ℋ ℝ, Cv (slope s A D) 0 ∧ K.Negl (slope s A E) ∧
    Ev (Toll s τ q z (preset s n) A D E) := by
  obtain ⟨D, r⟩ := ceiling (ι := ι) s.cover
  obtain ⟨δ, tiny, close⟩ := h.close
  obtain ⟨_, E, _, e⟩ := LinearEq.op_gen_sub ι 2 6 (by norm_num)
  refine ⟨D * (cut n * M), E * δ, ?_,
    ((cheap K s.L).mul desk.energyFee).mul_negl ((cheap K E).mul_negl tiny), ?_⟩
  · have f := desk.fade.const_mul (s.L * D)
    rw [mul_zero] at f
    exact f.congr (fun _ => by unfold slope; ring)
  have line := desk.lined _ h.epoch
  evt [close, h.cfg 1, h.lined.low, h.lined.cap, line.low, line.cap, line.out, desk.flat _ h.epoch]
    with close src lo hi lo' hi' out op
  refine ⟨src, ⟨desk.valid, valid_one lo', out, fun _ _ => trivial⟩, op, ?_⟩
  intro t ht x R S hx hx'
  have o := e .raw (by norm_num) (hi t ht).has (hi' t ht).has (close t ht)
  norm_num [Mode.cost] at o
  have g := ((r (lo.bd t ht) n).bd (hx.lower zero_le_one)).neg.add (o.bd hx')
  rw [neg_sub, sub_add_sub_cancel] at g
  exact g

theorem flat (d : ℕ) (hd : 2 ≤ d) : poly K s τ q n d := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [Nat.cast_ofNat]
    obtain ⟨C, D, c, g, tax⟩ := h.tax (d := 2) (by decide)
    rw [Nat.cast_ofNat] at tax
    obtain ⟨D', E, e, m, toll⟩ := h.toll
    have slopeFee : K.Modt (slope s C D) := ((cheap K _).mul c).mul g
    refine ⟨_, (slopeFee.mul ((cheap K 2).mul (desk.energyFee.add (m.modt.mul c)))).add c, ?_⟩
    have tiny := e.add (m.mul_modt slopeFee).cv
    have small : Ev (slope s A D' + slope s A E * slope s C D ≤ 1/2) :=
      tiny (ge_mem_nhds (by norm_num))
    evt [tax, toll, small] with tax toll small
    exact tax.launch toll small
  | succ d hd ih =>
    obtain ⟨C, D, c, g, tax⟩ := h.tax (d := d+1) (by omega)
    obtain ⟨B, b, low⟩ := ih
    have slopeFee : K.Modt (slope s C D) := ((cheap K _).mul c).mul g
    refine ⟨_, (slopeFee.mul b).add c, ?_⟩
    evt [tax, low] with tax low
    apply tax.climb
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact low

theorem flat_p (d : ℕ) (hd : 2 ≤ d) : poly K s τ p n d := by
  obtain ⟨C, c, f⟩ := h.flat d hd
  refine ⟨C, c, ?_⟩
  evt [f, h.cfg d, h.cfg_p d, h.agree] with f g g' e
  exact fun _ ht _ hu le => (f _ ht _ hu le).congr
    (fun {_} hx => g.change g' e ht hu le hx hx (.refl ..))

end Gig

/-! ### Defect contraction

An ambient representative can be restored after each period
while preserving the full-space defect relation. The projection
cost for estimating the iterate is paid only at the end.
-/

theorem start (hs : s.Valid) : (0:ℝ) ∈ slabAt s 0 :=
  ⟨le_rfl, by linarith only [hs.pos]⟩

theorem stop (hs : s.Valid) : s.L ∈ slabAt s 0 :=
  ⟨hs.pos.le, by simp⟩

omit [DecidableEq ι] in
section
variable {a b : LinearEq ι} {m : Mode} {x : State ι} {d : ℝ}

abbrev P (s : Stage) : State ι → State ι := Q s s.L

theorem seam_eq (hs : s.Valid) :
    seam s.L s.slice s.cover a m = W s a m s.L 0 := by
  unfold seam W Q
  rw [show s.slice s.L = s.slice 0 by simpa using hs.echo 0]

theorem splice (g : Config s (slabAt s 0) a m d)
    (h : Config s (slabAt s 0) b m d) (hx : (Y ι).Has d x) :
    P s (b.U m s.L 0 x + (W s a m s.L 0 x - W s b m s.L 0 x)) =
      W s a m s.L 0 x := by
  have proj : (Y ι).IsProj (P s) := Boundary.isProj _ .out (g.stage.cover _)
  obtain ⟨_, op⟩ := proj.bounded d
  have ha := g.u (start g.stage) (stop g.stage) hx
  have hb := h.u (start g.stage) (stop g.stage) hx
  simp only [W, Function.comp_apply, show Q s s.L = P (ι := ι) s from rfl]
  rw [op.add hb ((op.has ha).sub (op.has hb)), op.sub (op.has ha) (op.has hb),
    proj.fixed ha.reg, proj.fixed hb.reg, add_sub_cancel]

theorem W_proj (g : Config s (slabAt s 0) a m d) (hx : (Y ι).Has d x) :
    W s a m s.L 0 (P s x) = W s a m s.L 0 x := by
  obtain ⟨_, _, op⟩ := op_Q (ι := ι) g.stage d
  apply g.eq (start g.stage) (stop g.stage) g.stage.pos.le ((op _).has hx) hx
  rw [← show s.slice s.L = s.slice 0 by simpa using g.stage.echo 0]
  exact Boundary.eqIn_out (g.stage.cover _) hx.reg

end

namespace Gig
variable {desk : Desk K s M L z levels n A}
  {p q : ℋ (LinearEq ι)} (h : Gig desk 0 p q)
include h

theorem hop {d : ℕ} (hd : 3 ≤ d) {x : ℋ (State ι)}
    (hx : Weak (Y ι) d x) (hl : K.Negl ((Y ι).norm (d-1) x)) :
    ∃ y : ℋ (State ι), HF L d 0 s.L x y ∧ K.Negl ((Y ι).norm (d-1) y) ∧
      Ev (seam s.L s.slice s.cover p (preset s n) x = P s y) := by
  let m : ℋ Mode := preset s n
  let b : ℋ (LinearEq ι) := replacePot q L
  let v : ℋ (State ι) := b.U m s.L 0 x
  let err : ℋ (State ι) := W s q m s.L 0 x - W s b m s.L 0 x
  have h0 := start desk.valid
  have h1 := stop desk.valid
  have hle := desk.valid.pos.le
  have f : HF L d 0 s.L x v :=
    (h.chain.travel s.cover d (by omega)).defect (Ev.all h0) (Ev.all h1)
      tendsto_const_nhds tendsto_const_nhds hx hl
  have cast : ((d-1 : ℕ):ℝ) = d-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨B, bfee, bop⟩ := (h.chain.travel s.cover (d-1) (by omega)).op
  obtain ⟨E, efee, low⟩ := h.flat (d-1) (by omega)
  rw [cast] at bop low
  obtain ⟨C, D, cfee, dfee, tax⟩ := h.tax (d := d) (by omega)
  let r : ℋ ℝ := (Y ι).norm (d-1) x
  have fee : K.Negl (slope s C D * (E*r)) :=
    (((cheap K _).mul cfee).mul dfee).mul_negl (efee.mul_negl hl)
  have budget : Ev ((Y ι).Bd d err (slope s C D * (E*r))) := by
    evt [hx.has, tax, low] with hx tax low
    exact tax.diff h0 h1 hle hx
      (fun t ht h0t => (low _ h0 t ht h0t).bd (hx.lower (down _)).bd)
  refine ⟨v + err, HF.upgrade f ?_ ?_, ?_, ?_⟩
  · simpa only [sub_self] using Small.zero (Y ι) d
  · simpa only [add_sub_cancel_left] using Small.of_bd budget fee.cv
  · refine ((bfee.mul_negl hl).add fee).mono_norm ?_
    evt [bop, hx.has, budget] with op hx budget
    rw [Real.norm_of_nonneg ((Y ι).norm_nonneg ..)]
    exact (((op _ h1 _ h0).bd (hx.lower (down _)).bd).add (budget.lower (down _))).norm_le
  · evt [hx.has, h.cfg d, h.cfg_p d, h.cfg_b d, h.agree] with hx src orig tgt e
    rw [seam_eq desk.valid, ← src.change orig e h0 h1 hle hx hx (.refl ..)]
    exact (splice src tgt hx).symm

theorem hops {d : ℕ} (hd : 3 ≤ d) {x : ℋ (State ι)}
    (hx : Weak (Y ι) d x) (hl : K.Negl ((Y ι).norm (d-1) x)) (k : ℕ) (hk : 1 ≤ k) :
    ∃ y : ℋ (State ι), HF L d 0 (k * s.L) x y ∧ K.Negl ((Y ι).norm (d-1) y) ∧
      Ev ((seam s.L s.slice s.cover p (preset s n))^[k] x = P s y) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, one_mul]
    exact h.hop hd hx hl
  | succ k _ ih =>
    obtain ⟨u, f, tiny, e⟩ := ih
    obtain ⟨v, g, tiny', e'⟩ := h.hop hd f.right tiny
    have per : Function.Periodic (slice L) s.L := by
      intro t
      funext y
      simpa only [slice, ← X.cons_add, add_zero] using desk.ref_per (X.cons t y)
    refine ⟨v, f.trans ?_, tiny', ?_⟩
    · have j := g.translate (k * s.L) (desk.reference.ready (by decide) _)
        (fun _ _ => per.nat_mul _ _)
      rwa [zero_add, show s.L + k * s.L = (k.succ:ℝ) * s.L by push_cast; ring] at j
    · evt [e, e', f.right.has, h.cfg_p d] with e e' hu cfg
      rw [Function.iterate_succ_apply', e, ← e', seam_eq desk.valid, W_proj cfg hu]

end Gig

theorem Desk.diesHigh (desk : Desk K s M L z levels n A)
    (d : ℕ) (hd : d ∈ levels) :
    DiesHigh K s.L s.slice s.cover z (preset s n) d := by
  obtain ⟨C, hC, proj⟩ := op_Q (ι := ι) desk.valid d
  intro ε hε
  let b := ε / (C+1)
  have hb : 0 < b := by unfold b; positivity
  have hlt : C*b < ε := by
    unfold b
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith only [hε]
  filter_upwards [desk.gain d hd b hb, eventually_ge_atTop 1] with k fee hk
  intro p hp x hx hl
  obtain ⟨q, g⟩ := desk.gig (τ := 0) (Ev.all ⟨le_rfl, desk.valid.pos.le⟩) (p := p)
    (by unfold near slabAt; simpa only [zero_add])
  have wx : Weak (Y ι) d x := ⟨⟨1, hx⟩, hl.cv⟩
  obtain ⟨y, f, _, e⟩ := g.hops (desk.min d hd) wx hl k hk
  have hx' := le_of_tendsto wx.cv_norm (hx.mono fun g => g.norm_le)
  let r : ℋ ℝ := (Y ι).norm d (P s y)
  have hr : std r < ε := by
    have gain : std r ≤ C * b * std ((Y ι).norm d x) := by
      refine f.proj_out hb.le ?_ (Ev.all (desk.valid.cover _)) hC (Ev.all (proj _))
      rw [cluster_const, show s.slice s.L = s.slice 0 by simpa using desk.valid.echo 0]
      exact fee
    exact gain.trans_lt ((mul_le_of_le_one_right (by positivity) hx').trans_lt hlt)
  obtain ⟨B, hB⟩ := f.right.bd
  have cv : Conv r (std r) :=
    cv_compact isCompact_Icc (hB.mono fun g =>
      ⟨(Y ι).norm_nonneg .., ((proj s.L).bd g).norm_le⟩)
  have he : Ev (r ≤ ε) := cv (ge_mem_nhds hr)
  evt [e, he, f.right.has] with e he hy
  rw [e]
  exact ((proj _).has hy).bd.mono he

end Steps
end

-- end internal

open Wave

public theorem Supply.paraOK {ι : Type} [Fintype ι] [DecidableEq ι]
    {K s M} {L : LinearEq ι} {a levels} (h : Supply K s M L a levels) :
    ParaOK K s.L s.slice s.cover a levels := /-impl-/ by
  obtain ⟨n, A, desk⟩ := Steps.setup h
  refine ⟨n, desk.coarse, fun t p hp d hd => ?_, desk.diesHigh⟩
  exact Steps.all_epochs h.valid h.periodic
    (fun _ _ ht g => (desk.gig ht g).choose_spec.flat_p d hd) t p hp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
