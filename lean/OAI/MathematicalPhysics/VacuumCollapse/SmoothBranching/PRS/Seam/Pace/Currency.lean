module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Pace.Trial
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Paying in modes

For each observation, we develop a small additive calculus of payments v:
these are input perturbations (trial units) which for *any* infinitesimal
secant scale and bottom trial yield the desired change of residual there,
to some precision. We only use payments of finite norm. We give a
replacement lemma, in terms of an exponentially fading future seminorm;
and, by the mode test, some exact sinusoidal payments. We derive uniformity:
all requested output amplitudes can be paid with bounded input amplitudes,
on compact frequency intervals.

We also give the sweep argument, blending payments across the compact
stage space. Finally we reduce solvency to local payment of a single
channel.

Part of the proof of `Pace.Solver` (cf. PRS I.D.6–7).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Pace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped RealArith

open Filter Set Topology Ultra
open scoped FastInstances FastInstances.Normed Fast

variable {E : Type} [NormedAddCommGroup E]

variable {x y : Hy E} {e e' : ℝ}

/-- Precision to infinitesimal error. -/
def Fits (x : Hy E) (e : ℝ) : Prop := ∀ r > e, Ev (‖x‖ ≤ r)

lemma Fits.of_le (h : Ev (‖x‖ ≤ e)) : Fits x e :=
  fun _ hr => h.mono fun h => h.trans hr.le

lemma Fits.of_tiny (h : Tiny x) : Fits x 0 := fun _ hr => h.norm.le hr
lemma Fits.zero : Fits (E := E) 0 0 := .of_tiny .zero

lemma Fits.mono (h : Fits x e) (he : e ≤ e') : Fits x e' := fun _ hr => h _ (he.trans_lt hr)

lemma Fits.congr (h : Fits x e) (g : Ev (x = y)) : Fits y e :=
  fun _ hr => ((h _ hr).and g).mono fun h => (congrArg norm h.2.symm).le.trans h.1

lemma Fits.add (h : Fits x e) (g : Fits y e') : Fits (x+y) (e+e') := by
  intro r hr
  obtain ⟨d, hd, hd'⟩ := exists_between (show e < r - e' from by rarith [hr])
  filter_upwards [h _ hd, g (r-d) (by rarith [hd'])] with _ hx hy
  rarith [norm_add_le x y, hx, hy]

lemma Fits.triangle {z : Hy E} (h : Fits (x-y) e) (g : Fits (y-z) e') :
    Fits (x-z) (e+e') :=
  (h.add g).congr (.of_forall (sub_add_sub_cancel ..))

lemma Fits.const {a : E} (h : Fits a e) : ‖a‖ ≤ e :=
  le_of_forall_gt_imp_ge_of_dense fun r hr => ev_const.mp (h r hr)

lemma Fits.flip (h : Fits (x-y) e) : Fits (y-x) e :=
  fun r hr => (h r hr).mono fun h => (norm_sub_rev ..).le.trans h

lemma Fits.scale [NormedSpace ℝ E] (h : Fits x e) {a : ℝ} (ha : 0 < a) :
    Fits (a • x) (a*e) := by
  intro r hr
  rw [mul_comm] at hr
  filter_upwards [h _ ((lt_div_iff₀ ha).mpr hr)] with _ hx
  rw [norm_smul, Real.norm_of_nonneg ha.le, mul_comm]
  exact (le_div_iff₀ ha).mp hx

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-! ## Bills -/

namespace Setup

structure Bill (S : Setup X Y) (s : Hy ℝ) (v : Hy (Path (X × Y))) (y : Hy Y) (e : ℝ) : Prop where
  modest : Modest v
  result (z : Hy (Path (X × Y))) (hz : Tiny z) (d : Hy ℝ) (hd : Faint d) :
    Fits (S.changeG z d v s - y) e

variable {S : Setup X Y} {s : Hy ℝ} {v w : Hy (Path (X × Y))} {y y' : Hy Y}

lemma Bill.zero : S.Bill s 0 0 0 :=
  ⟨Modest.const _, fun _ _ _ _ => Fits.zero.congr (.of_forall (by simp [change_apply]))⟩

lemma Bill.mono (h : S.Bill s v y e) (he : e ≤ e') : S.Bill s v y e' :=
  ⟨h.modest, fun z hz d hd => (h.result z hz d hd).mono he⟩

lemma Bill.aim (h : S.Bill s v y e) (g : Fits (y-y') e') : S.Bill s v y' (e+e') :=
  ⟨h.modest, fun z hz d hd => (h.result z hz d hd).triangle g⟩

lemma Bill.edit (h : S.Bill s v y e) (g : Ev (y = y')) : S.Bill s v y' e :=
  ⟨h.modest, fun z hz d hd => (h.result z hz d hd).congr (g.mono fun h => congrArg (_ - ·) h)⟩

lemma Bill.add (h : S.Bill s v y e) (g : S.Bill s w y' e') : S.Bill s (v+w) (y+y') (e+e') := by
  refine ⟨h.modest.add g.modest, fun z hz d hd => ?_⟩
  refine ((h.result z hz d hd).add (g.result _ (hz.add (hd.tiny.smul h.modest)) d hd)).congr ?_
  apply Ev.of_forall
  intro
  rw [sub_add_sub_comm, change_apply, change_apply, change_apply, ← smul_add,
    add_comm (_ - _) (_ - _), sub_add_sub_cancel, smul_add d, ← add_assoc]

lemma Bill.sum {ι : Type} {V : Hy (ι → Path (X × Y))} {Y₀ : Hy (ι → Y)} {ε : ι → ℝ}
    (I : Finset ι) (h : ∀ i ∈ I, S.Bill s (V i) (Y₀ i) (ε i)) :
    S.Bill s (∑ i ∈ I, V i) (∑ i ∈ I, Y₀ i) (∑ i ∈ I, ε i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Bill.zero (S := S) (s := s))
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Bill.scale (h : S.Bill s v y e) {a : ℝ} (ha : 0 ≤ a) :
    S.Bill s (a • v) (a • y) (a*e) := by
  rcases ha.eq_or_lt with rfl|ha
  · simpa using (Bill.zero (S := S) (s := s))
  refine ⟨(Modest.const a).smul h.modest, fun z hz d hd => ?_⟩
  refine ((h.result z hz _ (hd.mul (.const a) (.of_forall ha))).scale ha).congr ?_
  apply Ev.of_forall
  intro
  rw [smul_sub, change_apply, change_apply, smul_smul a, mul_inv_rev,
    ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_smul]

lemma Bill.unique (h : S.Bill s v y e) (g : S.Bill s v y' e') :
    Fits (y-y') (e+e') :=
  (h.result _ .zero _ S.faint).flip.triangle (g.result _ .zero _ S.faint)

/-- Replace an input up to the cost dictated by the faded future seminorm. -/
lemma Bill.replace (h : S.Bill s v y e) (mw : Modest w) {b : ℝ}
    (g : ∀ r > b, Ev (Future S.rate w v s r)) : S.Bill s w y (e + S.cost*b) := by
  refine ⟨mw, fun z hz d hd => ?_⟩
  rw [add_comm]
  refine Fits.triangle ?_ (h.result z hz d hd)
  intro r hr
  have g := g (r/S.cost) ((lt_div_iff₀ S.cost_pos).mpr ((mul_comm ..).trans_lt hr))
  have gl : Ev (Future S.rate (z + d • w : Path _) (z + d • v : Path _) s (d * (r/S.cost))) := by
    filter_upwards [g, hd.pos] with _ g hd
    intro t ht
    change ‖(z t + d • w t) - (z t + d • v t)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hd.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (g _ ht) hd.le
  have hl := S.lip_at (hz.add (hd.tiny.smul mw)) (hz.add (hd.tiny.smul h.modest)) gl
  filter_upwards [hl, hd.pos] with _ hl hd
  rw [change_apply, change_apply, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hd, inv_mul_le_iff₀ hd]
  rwa [mul_left_comm, mul_div_cancel₀ _ S.cost_pos.ne'] at hl

lemma Bill.swap (h : S.Bill s v y e) (mw : Modest w) {b : ℝ}
    (g : Ev (Future S.rate w v s b)) : S.Bill s w y (e + S.cost*b) :=
  h.replace mw (fun _ hr => g.mono fun g _ ht =>
    (g _ ht).trans (mul_le_mul_of_nonneg_right hr.le (Real.exp_pos _).le))

lemma Bill.localize (h : S.Bill s v y e) (mw : Modest w)
    (g : ∀ t : Hy ℝ, Modest (t-s) → Tiny (w t - v t)) : S.Bill s w y e := by
  rw [← add_zero e, ← mul_zero S.cost]
  refine h.replace mw (fun r hr => ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_)
  by_cases hm : Modest (t-s)
  · filter_upwards [ht, (g t hm).norm.le hr] with _ ht hd
    exact hd.trans (le_mul_of_one_le_right hr.le
      (Real.one_le_exp (mul_nonneg S.rate_pos.le (sub_nonneg.mpr ht))))
  · obtain ⟨C, -, hc⟩ := mw.eval t
    obtain ⟨D, -, hd⟩ := h.modest.eval t
    have gl := near_large hm (ht.mono fun h => sub_nonneg.mpr h)
    filter_upwards [hc, hd, near_atTop.mp gl ((C+D)/(r*S.rate))] with _ hc hd gl
    rarith [norm_sub_le (w t) (v t), hc, hd, (div_le_iff₀ (mul_pos hr S.rate_pos)).mp gl,
      hr, hr*Real.add_one_le_exp (S.rate*(t-s))]

end Setup

/-! ## Carriers -/

def phase (r : ℝ) : ℂ := Complex.exp (r * Complex.I)

lemma phase_cont : Continuous phase := by unfold phase; fun_prop
lemma phase_zero : phase 0 = 1 := by simp [phase]
lemma phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp [phase, add_mul, Complex.exp_add]

lemma phase_norm (r : ℝ) : ‖phase r‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma phase_sub (a b : ℝ) : ‖phase a - phase b‖ ≤ |a-b| := by
  conv_lhs => rw [← sub_add_cancel a b, phase_add]
  rw [← sub_one_mul, norm_mul, phase_norm, mul_one, phase, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable [NormedSpace ℝ E]

/-- Real component after complex multiplication. -/
def proj (x : E × E) (z : ℂ) := z.re • x.1 - z.im • x.2

lemma proj_cont (x : E × E) : Continuous (proj x) := by unfold proj; fun_prop

lemma proj_one (x : E × E) : proj x 1 = x.1 := by simp [proj]
lemma proj_two (x : E × E) : proj x (-Complex.I) = x.2 := by simp [proj]
lemma proj_real (x : E) (z : ℂ) : proj (x, 0) z = z.re • x := by simp [proj]

lemma proj_sub (x : E × E) (z w : ℂ) : proj x (z-w) = proj x z - proj x w := by
  simp only [proj, Complex.sub_re, Complex.sub_im, sub_smul]
  exact sub_sub_sub_comm ..

lemma proj_norm (x : E × E) (z : ℂ) : ‖proj x z‖ ≤ 2 * ‖x‖ * ‖z‖ := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h₁ : ‖x.1‖ ≤ ‖x‖ := le_max_left ..
  have h₂ : ‖x.2‖ ≤ ‖x‖ := le_max_right ..
  rarith [mul_le_mul z.abs_re_le_norm h₁ (norm_nonneg _) (norm_nonneg _),
    mul_le_mul z.abs_im_le_norm h₂ (norm_nonneg _) (norm_nonneg _)]

lemma proj_mul (x : E × E) (z : ℂ) (a : ℝ) : proj x (z*a) = a • proj x z := by
  rw [mul_comm]
  simp [proj, Complex.mul_re, Complex.mul_im, smul_sub, mul_smul]

lemma proj_carrier (x : E × E) (z : ℂ) (t : ℝ) :
    ‖proj x (z*phase t)‖ ≤ 2 * ‖x‖ * ‖z‖ :=
  (proj_norm ..).trans (by rw [norm_mul, phase_norm, mul_one])

def carrier (s ω : ℝ) (x : E × E) (z : ℂ) : Path E :=
  .ofNormedAddCommGroup (fun t => proj x (z * phase (-ω*(t-s))))
    ((proj_cont _).comp (continuous_const.mul (phase_cont.comp (by fun_prop))))
    _ (fun _ => proj_carrier ..)

lemma carrier_norm (s ω : ℝ) (x : E × E) (z : ℂ) :
    ‖carrier s ω x z‖ ≤ 2 * ‖x‖ * ‖z‖ :=
  path_le.mpr fun _ => proj_carrier ..

def frequency (g : Stage) (ω : ℝ) : ℂ := slope g + ω*Complex.I

lemma frequency_re (g : Stage) (ω : ℝ) : (frequency g ω).re = slope g := by simp [frequency]

lemma tilted_wave (g : Stage) (ω : ℝ) (x : E × E) (z : ℂ) (t : ℝ) :
    wave (frequency g ω) x z t =
      Real.exp (-slope g*t) • proj x (z * phase (-ω*t)) := by
  rw [← proj_mul, mul_assoc, Complex.ofReal_exp, phase, ← Complex.exp_add]
  change proj x (z * Complex.exp _) = _
  congr 3
  unfold frequency
  push_cast
  ring

lemma wave_zero (lam : ℂ) (x : E × E) (z : ℂ) : wave lam x z 0 = proj x z := by simp [wave, proj]

lemma modest_carrier (s : Hy ℝ) (ω : ℝ) (x : E × E) {z : Hy ℂ} (hz : Modest z) :
    Modest (carrier s ω x z) := by
  obtain ⟨C, hC, h⟩ := hz
  refine ⟨2*‖x‖*C+1, by positivity, h.mono fun h => (carrier_norm ..).trans ?_⟩
  rarith [(norm_nonneg x)*h]

lemma carrier_near (s : Hy ℝ) (ω : ℝ) (x : E × E) {z : Hy ℂ} {w : ℂ}
    (hz : Near (𝓝 w) z) {t : Hy ℝ} {r : ℝ} (ht : Near (𝓝 r) (t-s)) :
    Near (𝓝 (proj x (w * phase (-ω*r)))) (carrier s ω x z t) :=
  (hz.mul (((Near.const _).mul ht).map_nhds phase_cont.continuousAt)).map_nhds
    (proj_cont _).continuousAt

namespace Setup
variable (S : Setup X Y) {g : Stage} {s d : Hy ℝ}
  {z v : Hy (Path (X × Y))}

lemma cost_test (s : Hy ℝ) (z : Hy (Path (X × Y))) (hd : Faint d) (mv : Modest v) :
    Cost S.c (state S.M S.p (z+d • v)) (state S.M S.p z) s (d * weight S.p s) := by
  obtain ⟨C, hC, mv⟩ := mv
  have f : Ev (Future S.rate (z+d • v : Path _) z s (C*d)) := by
    filter_upwards [hd.pos, mv] with _ hd h
    intro t ht
    change ‖z t + d • v t - z t‖ ≤ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le, mul_comm C]
    refine (mul_le_mul_of_nonneg_left ((v.norm_coe_le_norm t).trans h) hd.le).trans ?_
    exact le_mul_of_one_le_right (mul_nonneg hd.le hC.le)
      (Real.one_le_exp (mul_nonneg S.rate_pos.le (sub_nonneg.mpr ht)))
  intro t ht
  have g := cost_of_future (S.future f) t ht
  simp only [mul_assoc] at g ⊢
  exact g.trans (Bound.rfl.const_mul _)

lemma sec_trial [UIdx] (z v : Path (X × Y)) {d : ℝ} (hd : 0 < d) (s t : ℝ) :
    sec (d*weight S.p s) (state S.M S.p (z+d • v) t).2 (state S.M S.p z t).2 =
      (weight S.p t / weight S.p s) • v t := by
  rw [sec, state, state]
  change _ • ((_ + _ • (z t + d • v t)) - (_ + _)) = _
  rw [add_sub_add_left_eq_sub, ← smul_sub, add_sub_cancel_left, smul_smul, smul_smul]
  congr 1
  field_simp

lemma sec_out (hz : Tiny z) (hd : Faint d) (mv : Modest v) (s : Hy ℝ) :
    Ev (sec (d*weight S.p s) (S.M.residual (state S.M S.p (z+d • v)) s)
      (S.M.residual (state S.M S.p z) s) = S.changeG z d v s) := by
  filter_upwards [S.valid hz, S.valid (hz.add (hd.tiny.smul mv))] with _ h h'
  rw [change_apply, h, h', raw, raw, ← smul_sub, smul_smul, sec, mul_inv]

/-- The symbol test gives exact bills on pure carriers, also with
variable (Modest) amplitudes. -/
lemma mode (hs : At S.p s g) (hg : g.2 ≠ 0) {ω : ℝ}
    {L : ((X × Y) × (X × Y)) →ₗ[ℝ] (Y × Y)}
    (h : S.M.Symbol S.c g.1 (frequency g ω) L)
    (x : (X × Y) × (X × Y)) {a : Hy ℂ} (ma : Modest a) :
    S.Bill s (carrier s ω x a) (proj (L x) a) 0 := by
  have mv := modest_carrier s ω x ma
  obtain ⟨b, n⟩ := ma.near
  refine ⟨mv, fun z hz d hd => Fits.of_tiny ?_⟩
  have hw := S.faint.weighted hd s
  have sy := h _ _ (S.slow (hz.add (hd.tiny.smul mv))) (S.slow hz)
    (.of_forall fun _ => rfl) _ _ hw.pos hw.tiny.strict (S.frozen hz hs)
    (S.cost_test s z hd mv) x b
  rw [wave_zero] at sy
  refine tiny_diff ((sy ?_).congr (S.sec_out hz hd mv s)) (n.map_nhds (proj_cont _).continuousAt)
  intro t r hr
  rw [tilted_wave]
  have ht : Near (𝓝 t) (s+r-s) := by simpa using hr
  exact ((hs.ratio S.faint hg ht).smul (carrier_near s ω x n ht)).congr
    (hd.pos.mono fun hd => (S.sec_trial _ _ hd s _).symm)

lemma modes (hs : At S.p s g) (hg : g.2 ≠ 0) (ω : ℝ) :
    ∃ L, S.M.Symbol S.c g.1 (frequency g ω) L ∧ Function.Surjective L := by
  have sl := hs.slopes hg
  exact S.works.modes g.1 hs.mem.1 _ (by rw [frequency_re]; exact sl.1)
    (by rw [frequency_re]; exact sl.2)

end Setup

/-! ## Bounds for the symbols -/

lemma carrier_bound {c : ℝ} (hc : 0 ≤ c) (s ω : ℝ) (x : E × E) {z : ℂ} (hz : ‖z‖ = 1) :
    Future c 0 (carrier s ω x z) s (2 * ‖x‖) := by
  intro t ht
  rw [Pi.zero_apply, zero_sub, norm_neg]
  refine ((carrier s ω x z).norm_coe_le_norm _).trans ((carrier_norm ..).trans ?_)
  rw [hz]
  exact mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hc (sub_nonneg.mpr ht)))
    (by positivity)

lemma lin_le_exp {c : ℝ} (hc : 0 < c) (u : ℝ) :
    u ≤ c⁻¹ * Real.exp (c*u) := by
  rw [le_inv_mul_iff₀ hc]
  rarith [Real.add_one_le_exp (c*u)]

lemma carrier_diff {c : ℝ} (hc : 0 < c) (s ω ν : ℝ) (x : E × E) {z : ℂ} (hz : ‖z‖ = 1) :
    Future c (carrier s ω x z) (carrier s ν x z) s (2 * ‖x‖ * |ω-ν| * c⁻¹) := by
  intro t ht
  change ‖proj x _ - proj x _‖ ≤ _
  rw [← proj_sub, ← mul_sub]
  refine (proj_norm ..).trans ?_
  rw [norm_mul, hz, one_mul, mul_assoc (_ * _ * _), mul_assoc (2 * _)]
  refine mul_le_mul_of_nonneg_left ((phase_sub ..).trans ?_) (by positivity)
  rw [← sub_mul, show -ω - -ν = -(ω-ν) from by rarith, abs_mul, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr ht)]
  exact mul_le_mul_of_nonneg_left (lin_le_exp hc _) (abs_nonneg _)

namespace Setup
variable (S : Setup X Y) {g : Stage} {s : Hy ℝ} {ω ν : ℝ}
  {L L' : ((X × Y) × (X × Y)) →ₗ[ℝ] (Y × Y)}

lemma symbol_bound (hs : At S.p s g) (hg : g.2 ≠ 0)
    (h : S.M.Symbol S.c g.1 (frequency g ω) L)
    (x : (X × Y) × (X × Y)) : ‖L x‖ ≤ 2 * S.cost * ‖x‖ := by
  have aux (z : ℂ) (hz : ‖z‖ = 1) : ‖proj (L x) z‖ ≤ 2 * S.cost * ‖x‖ := by
    have b := (S.mode hs hg h x (.const z)).swap (w := 0) (.const _)
      (.of_forall (carrier_bound S.rate_pos.le s ω x hz))
    have q := (b.unique Bill.zero).const
    rw [sub_zero] at q
    rarith [q]
  rw [Prod.norm_def, ← proj_one, ← proj_two]
  exact max_le (aux _ (by simp)) (aux _ (by simp))

lemma symbol_diff (hs : At S.p s g) (hg : g.2 ≠ 0)
    (h : S.M.Symbol S.c g.1 (frequency g ω) L)
    (h' : S.M.Symbol S.c g.1 (frequency g ν) L')
    (x : (X × Y) × (X × Y)) :
    ‖L x - L' x‖ ≤ 2 * S.cost * S.rate⁻¹ * |ω-ν| * ‖x‖ := by
  have aux (z : ℂ) (hz : ‖z‖ = 1) :
      ‖proj (L x) z - proj (L' x) z‖ ≤ 2 * S.cost * S.rate⁻¹ * |ω-ν| * ‖x‖ := by
    have b := S.mode hs hg h x (.const z)
    have b' := (S.mode hs hg h' x (.const z)).swap b.modest
      (.of_forall (carrier_diff S.rate_pos s ω ν x hz))
    rarith [(b.unique b').const]
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, ← proj_one, ← proj_one (L' x),
    ← proj_two, ← proj_two (L' x)]
  exact max_le (aux _ (by simp)) (aux _ (by simp))

end Setup

/-! ## Uniform lifts -/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]

lemma lift_near {C : ℝ} (hC : 0 < C) (L M : E →L[ℝ] F)
    (h : ∀ y, ∃ x, L x = y ∧ ‖x‖ ≤ C * ‖y‖)
    (d : ∀ x, C * ‖L x - M x‖ ≤ ‖x‖/2) (y : F) :
    ∃ x, M x = y ∧ ‖x‖ ≤ 2*C*‖y‖ := by
  obtain ⟨x, -, hx, hx'⟩ := descend (fun x => y - M x) isClosed_univ (mem_univ _)
    hC.le le_rfl (continuous_const.sub M.continuous).continuousOn (by
      intro x _ _
      obtain ⟨z, e, g⟩ := h (y - M x)
      refine ⟨x+z, mem_univ _, by simpa, ?_⟩
      rw [map_add, ← sub_sub, ← e]
      refine le_of_mul_le_mul_left ?_ hC
      rw [← e] at g
      rarith [d z, g])
  exact ⟨x, (sub_eq_zero.mp hx').symm, by simpa using hx⟩

lemma lift_uniform [CompleteSpace F] (L : ℝ → E →L[ℝ] F)
    (h : ∀ r, Function.Surjective (L r))
    {D : ℝ} (lip : ∀ r t x, ‖L r x - L t x‖ ≤ D * |r-t| * ‖x‖)
    (K : ℝ) :
    ∃ C > 0, ∀ t, |t| ≤ K → ∀ y, ∃ x, L t x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  obtain ⟨d, hd, b⟩ := castBack (fun d => ∀ t, |t| ≤ K → ∀ y,
    ∃ x, L t x = y ∧ ‖x‖ ≤ d⁻¹ * ‖y‖) (by
      intro d hd
      refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
      obtain ⟨r, n⟩ := exists_near_of_norm_le (x := t) ht
      obtain ⟨C, hC, p⟩ := (L r).exists_preimage_norm_le (h r)
      filter_upwards [hd.pos, (hd.tiny.const_mul (2*C)).le zero_lt_one,
        ((tiny_diff (.const r) n).norm.const_mul (C*D)).le (by norm_num : (0:ℝ)<1/2)]
        with _ hd hdc hn
      intro y
      obtain ⟨x, e, g⟩ := lift_near hC (L r) (L t) p (fun x => by
        change C*D*|r-t| ≤ _ at hn
        rarith [hC*(lip r t x), hn*(norm_nonneg x)]) y
      rw [← one_div]
      exact ⟨x, e, g.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ hd).mpr hdc) (norm_nonneg y))⟩)
  exact ⟨d⁻¹, inv_pos.mpr hd, ev_const.mp b⟩
end

namespace Setup
variable (S : Setup X Y)

/-- A bank of paid carriers for a bounded band. -/
lemma bank [CompleteSpace X] [CompleteSpace Y] {g : Stage} (hg : g.2 ≠ 0) (y : Y) (K : ℝ) :
    ∃ B > 0, ∀ ω, |ω| ≤ K → ∃ x : (X × Y) × (X × Y), ‖x‖ ≤ B ∧
      ∀ s : Hy ℝ, At S.p s g → ∀ a : Hy ℂ, Modest a →
        S.Bill s (carrier s ω x a) (a.re • y) 0 := by
  by_cases h : ∃ s : Hy ℝ, At S.p s g
  swap
  · exact ⟨1, zero_lt_one, fun _ _ => ⟨0, by simp, fun _ hs => (h ⟨_, hs⟩).elim⟩⟩
  obtain ⟨s, hs⟩ := h
  choose L sym sur using S.modes hs hg
  obtain ⟨C, hC, h⟩ := lift_uniform
    (fun ω => (L ω).mkContinuous _ (S.symbol_bound hs hg (sym ω))) sur
    (fun ω ν => S.symbol_diff hs hg (sym ω) (sym ν)) K
  refine ⟨C*‖(y, (0:Y))‖+1, by positivity, fun ω hω => ?_⟩
  obtain ⟨x, e, g⟩ := h ω hω (y, 0)
  change L ω x = _ at e
  refine ⟨x, g.trans (by rarith), fun t ht a ma => ?_⟩
  have b := S.mode ht hg (sym ω) x ma
  rw [e] at b
  simpa only [proj_real] using b

end Setup

/-! ## Finite partitions for localization -/

variable {A : Type} [MetricSpace A]

structure Cut (A : Type) [MetricSpace A] where
  val : A → ℝ
  cont : Continuous val
  nn : ∀ x, 0 ≤ val x
  le : ∀ x, val x ≤ 1

lemma Cut.bound (c : Cut A) (x : A) : ‖c.val x‖ ≤ 1 :=
  (Real.norm_of_nonneg (c.nn x)).le.trans (c.le x)

/-- Finite partition of unity on K, subordinate to balls, defined on
all of A. -/
lemma blend {K : Set A} (hk : IsCompact K) (r : A → ℝ) (hr : ∀ x, 0 < r x) :
    ∃ I : Finset A, ∃ c : A → Cut A,
      (∀ x ∈ K, ∑ i ∈ I, (c i).val x = 1) ∧
      ∀ i x, (c i).val x ≠ 0 → dist x i < r i := by
  obtain ⟨I, _, h⟩ := hk.elim_nhds_subcover (fun x => Metric.ball x (r x/2)) fun x _ =>
    Metric.ball_mem_nhds x (half_pos (hr x))
  let b (i x : A) := max 0 (2 * (r i - dist x i) / r i)
  let s (x : A) := max 1 (∑ i ∈ I, b i x)
  have bc (i : A) : Continuous (b i) := by unfold b; fun_prop
  have bn (i x : A) : 0 ≤ b i x := le_max_left ..
  have sc : Continuous s := by unfold s; fun_prop
  have sp (x : A) : 0 < s x := zero_lt_one.trans_le (le_max_left ..)
  have single (x i : A) (hi : i ∈ I) : b i x ≤ ∑ j ∈ I, b j x :=
    Finset.single_le_sum (fun j _ => bn j x) hi
  refine ⟨I, fun i => ⟨fun x => min 1 (b i x / s x),
    continuous_const.min ((bc i).div sc (fun x => (sp x).ne')),
    fun x => le_min zero_le_one (div_nonneg (bn i x) (sp x).le),
    fun _ => min_le_left ..⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (h hx)
    have hx := Metric.mem_ball.mp hx
    have low : 1 ≤ b i x := le_max_of_le_right ((le_div_iff₀ (hr i)).mpr (by rarith [hx]))
    have sq : s x = _ := max_eq_right (low.trans (single x i hi))
    calc
      _ = ∑ i ∈ I, b i x / s x := Finset.sum_congr rfl fun j hj =>
        min_eq_right (div_le_one_of_le₀ ((single x j hj).trans sq.ge) (sp x).le)
      _ = _ := by rw [← Finset.sum_div, ← sq, div_self (sp x).ne']
  · intro i x h
    refine lt_of_not_ge fun g => h ?_
    have e : b i x = 0 := max_eq_left ((div_le_iff₀ (hr i)).mpr (by rarith [g]))
    simp [e]

def cut (c : Cut Stage) (p : ℝ) (v : Path E) : Path E :=
  .ofNormedAddCommGroup (fun t => c.val (progress p t) • v t)
    ((c.cont.comp (progress_cont _)).smul v.continuous) ‖v‖
    fun t => (norm_smul_le ..).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) (c.bound _)).trans (v.norm_coe_le_norm t)

lemma Modest.cut {v : Hy (Path E)} (h : Modest v) (c : Cut Stage) (p : Hy ℝ) :
    Modest (cut c p v) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, h.mono fun h => le_trans (path_le.mpr ?_) h⟩
  exact fun t => (norm_smul_le ..).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) (c.bound _)).trans (v.norm_coe_le_norm t)

omit [NormedSpace ℝ E] in
lemma Modest.sum {ι : Type} (I : Finset ι) {f : Hy (ι → E)}
    (h : ∀ i ∈ I, Modest (f i)) : Modest (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Modest.const (0:E)
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

namespace Setup
variable {S : Setup X Y} {s : Hy ℝ} {g : Stage} {v : Hy (Path (X × Y))}

/-- Freeze a cut at the observation stage. -/
lemma freeze (hs : At S.p s g) (mv : Modest v) {y : Hy Y} (c : Cut Stage)
    (h : c.val g ≠ 0 → S.Bill s v y e) :
    S.Bill s (cut c S.p v) (c.val g • y) (c.val g * e) := by
  have h : S.Bill s (c.val g • v) (c.val g • y) (c.val g * e) := by
    by_cases h0 : c.val g = 0
    · simpa [h0] using (Bill.zero (S := S) (s := s))
    · exact (h h0).scale (c.nn g)
  refine h.localize (mv.cut c S.p) (fun t ht => ?_)
  have q := (hs.shift S.faint ht).near.map_nhds c.cont.continuousAt
  exact (((tiny_diff q (.const _)).smul (mv.eval t))).congr
    (.of_forall (sub_smul _ _ _))

variable {f : Hy (Path Y)}

/-- A bill valid on the halo of a stage extends to a standard
neighborhood at any slightly relaxed precision, by saturation. Also
keep a vanishing condition. -/
lemma widen (mv : Modest v)
    (h : ∀ s : Hy ℝ, At S.p s g →
      S.Bill s v (f s) e ∧ Ev (End S.p s → v s = 0))
    (he : e < e') :
    ∃ r > 0, ∀ s : Hy ℝ, Ev (dist (progress S.p s) g < r) →
      S.Bill s v (f s) e' ∧ Ev (End S.p s → v s = 0) := by
  obtain ⟨r, hr, q⟩ := castBack (fun r => ∀ s, dist (progress S.p s) g < r →
      (End S.p s → v s = 0) ∧ ∀ z d, ‖z‖ ≤ r → 0 < d → d ≤ r →
        ‖S.changeG z d v s - f s‖ ≤ e') (by
    intro r hr
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
    have atg : At S.p s g := Tiny.shift
      (hr.tiny.squeeze (hs.mono fun h => (dist_eq_norm ..).ge.trans h.le)) (.const g)
    obtain ⟨b, q⟩ := h s atg
    refine q.and (ev_forall.mpr fun z => ev_forall.mpr fun d =>
      ev_imp.mpr fun hz => ev_imp.mpr fun hd => ev_imp.mpr fun g => ?_)
    have td := hr.tiny.squeeze ((hd.and g).mono fun h => (Real.norm_of_nonneg h.1.le).le.trans h.2)
    exact b.result _ (hr.tiny.squeeze hz) _ ⟨hd, td⟩ _ he)
  refine ⟨r, hr, fun s hs => ?_⟩
  have h := ev_imp.mp (q.all s) hs
  refine ⟨⟨mv, fun z hz d hd => Fits.of_le ?_⟩, h.left⟩
  filter_upwards [h.right, hz.norm.le hr, hd.pos, hd.tiny.le hr] with _ h hz p t
    using h _ _ hz p t

lemma ev_finset {ι : Type} {I : Finset ι} {p : Hy (ι → Prop)}
    (h : ∀ i ∈ I, Ev (p i)) : Ev (∀ i ∈ I, p i) :=
  (eventually_all_finset I (p := fun i j => @p j i)).mpr h

/-- Sweep the compact stage space, blending the payments with
no loss of precision beyond that in the widening lemma. -/
lemma sweep (h : ∀ g : Stage, ∃ v : Hy (Path (X × Y)), Modest v ∧
      ∀ s : Hy ℝ, At S.p s g →
        S.Bill s v (f s) e ∧ Ev (End S.p s → v s = 0))
    (he : e < e') :
    ∃ v : Hy (Path (X × Y)), Modest v ∧ Ev (Ends S.p v) ∧
      ∀ s : Hy ℝ, S.Bill s v (f s) e' := by
  choose v mv h using h
  choose r hr b using fun i => widen (mv i) (h i) he
  obtain ⟨I, c, sum, sub⟩ := blend stages_compact r hr
  refine ⟨∑ i ∈ I, cut (c i) S.p (v i), ?_, ?_, ?_⟩
  · exact Modest.sum _ fun i _ => (mv i).cut _ _
  · refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
    have z : Ev (∀ i ∈ I, cut (c i) S.p (v i) s = 0) := by
      refine ev_finset fun i _ => ?_
      change Ev ((c i).val (progress S.p s) • v i s = 0)
      rcases ev_split ((c i).val (progress S.p s) = 0) with h|h
      · filter_upwards [h] with _ h
        rw [h, zero_smul]
      · filter_upwards [hs, (b i s (h.mono (sub i _))).2] with _ hs hz
        rw [hz hs, smul_zero]
    filter_upwards [z] with _ z
    rw [BoundedContinuousFunction.sum_apply, Finset.sum_eq_zero z]
  · intro s
    obtain ⟨g, hg⟩ := exists_at S.p s
    have bill := Bill.sum I fun i _ => freeze hg (mv i) (c i) fun hi =>
      (b i s ((hg.near.dist (.const i)).ev_lt (.const _) (sub i g hi))).1
    simpa only [← Finset.sum_smul, ← Finset.sum_mul, sum g hg.mem, one_smul, one_mul] using bill

lemma solvent_of_local (S : Setup X Y)
    (h : ∀ f : Hy (Path Y), Target S.p f → ∀ g : Stage, g.2 ≠ 0 →
      ∃ v : Hy (Path (X × Y)), Modest v ∧
        ∀ s : Hy ℝ, At S.p s g → S.Bill s v (f s) (1/4)) :
    S.Solvent := by
  intro f hf
  obtain ⟨v, mv, ve, b⟩ := sweep (S := S) (f := f) (by
    intro g
    by_cases hg : g.2 = 0
    · refine ⟨0, Modest.const _, fun s hs => ⟨?_, .of_forall fun _ => rfl⟩⟩
      have tf := hf.fades hs hg
      exact (Bill.zero.aim (.of_tiny (Tiny.zero.sub tf))).mono (by norm_num)
    · obtain ⟨v, mv, b⟩ := h f hf g hg
      exact ⟨v, mv, fun s hs => ⟨b s hs, ev_imp.mpr fun he => (hg (hs.last S.faint he)).elim⟩⟩)
    (by norm_num : (1:ℝ)/4 < 1/3)
  refine ⟨v, mv, ve, fun z hz d hd => ?_⟩
  have q : Ev (∀ s, ‖S.changeG z d v s - f s‖ ≤ 1/2) :=
    ev_forall.mpr fun s => (b s).result _ hz _ hd _ (by norm_num)
  exact q.mono fun q => path_le.mpr q

end Setup

/-! ## Reduction from compact targets to single-channel payments -/

omit [NormedSpace ℝ E] in
lemma hull_compact {p : Hy ℝ} {f : Hy (Path E)} (hf : Target p f) :
    IsCompact {y | ∃ s : Hy ℝ, Near (𝓝 y) (f s)} := by
  refine IsSeqCompact.isCompact fun u hu => ?_
  obtain ⟨N, n, h⟩ := overspill (fun k => ∃ s, ‖u k - f s‖ ≤ 1 / ((k:ℝ)+1)) (by
    intro k
    obtain ⟨s, h⟩ := hu k
    exact ev_exists.mpr ⟨s, (tiny_diff (.const _) h).norm.le (by positivity)⟩)
  obtain ⟨s, h⟩ := ev_exists.mp h
  obtain ⟨y, ny⟩ := hf.shadow s
  have t : Tiny (1 / ((N:ℝ)+1)) := n.map tendsto_one_div_add_atTop_nhds_zero_nat
  have n' := (t.squeeze h).shift ny
  have cl : MapClusterPt y atTop u :=
    mapClusterPt_iff_frequently.mpr fun _ hg =>
      n.tendsto.frequently (Eventually.frequently (n'.mem hg))
  exact ⟨y, ⟨s, ny⟩, cl.tendsto_subseq⟩

def channel {F : Type} [NormedAddCommGroup F] (c : Cut F) (f : Path F) : Path ℝ :=
  .ofNormedAddCommGroup _ (c.cont.comp f.continuous) 1 (fun _ => c.bound _)

omit [NormedSpace ℝ E] in
lemma channel_uniform {p : Hy ℝ} {f : Hy (Path E)} (hf : Target p f) (c : Cut E) :
    UniformPath (channel c f) := by
  intro s t d
  obtain ⟨y, n⟩ := hf.shadow s
  exact tiny_diff (((hf.uniform s t d).shift n).map_nhds c.cont.continuousAt)
    (n.map_nhds c.cont.continuousAt)

lemma split_target {p : Hy ℝ} {f : Hy (Path E)} (hf : Target p f) (he : 0 < e) :
    ∃ I : Finset E, ∃ c : E → Cut E,
      ∀ s : Hy ℝ, Fits ((∑ i ∈ I, channel (c i) f s • i) - f s) e := by
  obtain ⟨I, c, sum, sub⟩ := blend (hull_compact hf) (fun _ => e) (fun _ => he)
  let q (y : E) := (∑ i ∈ I, (c i).val y • i) - y
  have cont : Continuous q := by
    have h := Cut.cont (A := E)
    unfold q; fun_prop
  refine ⟨I, c, fun s r hr => ?_⟩
  obtain ⟨y, n⟩ := hf.shadow s
  have sy := sum y ⟨s, n⟩
  suffices h : ‖q y‖ ≤ e from
    ((n.map_nhds cont.continuousAt).norm.ev_lt (.const r) (h.trans_lt hr)).mono fun h => h.le
  calc
    _ = ‖∑ i ∈ I, (c i).val y • (i-y)‖ := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sy, one_smul, q]
    _ ≤ ∑ i ∈ I, (c i).val y * e := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_of_nonneg ((c i).nn y)]
      by_cases h : (c i).val y = 0
      · rw [h, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ ((c i).nn y)
      rw [← dist_eq_norm, dist_comm]; exact (sub i y h).le
    _ = e := by rw [← Finset.sum_mul, sy, one_mul]

namespace Setup
variable (S : Setup X Y)

/-- It remains to pay one scalar channel at any finite-tilt stage. -/
def Single : Prop :=
  ∀ (g : Stage), g.2 ≠ 0 → ∀ y : Y, ∀ u : Hy (Path ℝ), Ev (‖u‖ ≤ 1) → UniformPath u →
    ∀ e > 0, ∃ v : Hy (Path (X × Y)), Modest v ∧
      ∀ s : Hy ℝ, At S.p s g → S.Bill s v (u s • y) e

lemma solvent (h : S.Single) : S.Solvent := by
  refine S.solvent_of_local (fun f hf g hg => ?_)
  obtain ⟨I, c, b⟩ := split_target hf (by norm_num : (0:ℝ)<1/8)
  let δ := (1/8) / ((I.card:ℝ)+1)
  choose v mv a using fun i => h g hg i _
    (.of_forall (path_le.mpr fun _ => (c i).bound _))
    (channel_uniform hf (c i)) δ (by unfold δ; positivity)
  refine ⟨∑ i ∈ I, v i, Modest.sum _ (fun i _ => mv i), fun s hs => ?_⟩
  refine ((Bill.sum I (fun i _ => a i s hs)).aim (b s)).mono ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold δ
  field_simp
  rarith

end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Pace
