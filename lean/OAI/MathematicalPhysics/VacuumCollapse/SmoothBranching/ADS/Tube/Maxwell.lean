module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.EvolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Temporal Maxwell

Maxwell solved in the gauge with vanishing time component, a symmetric
hyperbolic system. Energy estimate with positivity at causal boundaries.
For the symbol calculations compare CEFE/Evolution (here specialize
the threading to the vertical direction).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Maxwell

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open MeasureTheory Filter Topology
open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open Size.Extensions
open scoped PolyFamily RealArith VRing

/-! ## Positive flux -/

def rise (a : MaxA) : Pot := CEFE.join 0 a

def leg (m : Mtx) : V 4 := colegs m 0

def put (m : Mtx) (a : MaxA) : Pot := pull₁ m⁻¹ (rise a)

variable {m : Mtx}

lemma leg_time (hm : Thread m 0) : timelike (leg m) := by
  have e : leg m = m *ᵥ CEFE.join 1 0 := by vring
  rw [e]; exact hm.time

lemma put_spec (hm : TimeFrame m) (a : MaxA) :
    contract4 (leg m) (put m a) = 0 := by
  have e (x : Pot) : contract4 (leg m) x = pull₁ m x 0 := by vring
  rw [e, put, ← pull₁_mul, hm.inv_mul, pull₁_one]
  rfl

lemma put_ne (hm : TimeFrame m) {a : MaxA} (h : a ≠ 0) :
    put m a ≠ 0 := by
  have e : tail (pull₁ m (put m a)) = a := by
    rw [put, ← pull₁_mul, hm.inv_mul, pull₁_one]; vring
  intro he
  exact h (by rw [← e, he]; vring)

abbrev Bil := MaxA →L[ℝ] MaxA →L[ℝ] ℝ

def symbol (m : Mtx) (k : V 4) (a : MaxA) :=
  antiAt m (wedgeK k (rise a))

def test (m : Mtx) (a b : MaxA) :=
  dotA a (maxTest (leg m) (put m b))

def press (m : Mtx) : Bil :=
  (show IsBilinearMap ℝ (test m) by poly_fam).toContinuousBilinearMap

def flux (k : V 4) (m : Mtx) : Bil :=
  (press m).comp ((show IsLinearMap ℝ (symbol m k) by poly_fam).tubeCL)

lemma flux_eq (k : V 4) (m : Mtx) (a b : MaxA) :
    flux k m a b = press m (symbol m k a) b := rfl

lemma flux_eq' (k : V 4) (m : Mtx) (a b : MaxA) :
    flux k m a b =
      dotA (maxSymb (pull₁ m⁻¹ k) (put m a)) (maxTest (leg m) (put m b)) := by
  rw [flux_eq,symbol,antiAt_wedgeK]; rfl

lemma flux_sym [MaxwellAPI] (hm : TimeFrame m) (k : V 4) (a b : MaxA) :
    flux k m a b = flux k m b a := by
  rw [flux_eq', flux_eq']
  exact MaxwellAPI.maxTest_sym (put_spec hm _) (put_spec hm _) _

lemma flux_pos [MaxwellAPI] (hm : Thread m 0)
    {k : V 4} (hk : timelike (pull₁ m⁻¹ k))
    {a : MaxA} (ha : a ≠ 0) : 0 < flux k m a a := by
  rw [flux_eq']
  exact MaxwellAPI.maxTest_pos (leg_time hm) hk (put_spec hm.1 _) (put_ne hm.1 ha)

def unit (i : Fin 4) : V 4 := Pi.single i 1

lemma pull₁_unit (m : Mtx) (i : Fin 4) :
    pull₁ m (unit i) = m i := by fin_cases i <;> vring

lemma symbol_zero (m : Mtx) (a : MaxA) :
    symbol m (unit 0) a = antiAt m (a,0) := by
  unfold symbol
  congr 1; vring

lemma flux_lin (k : V 4) (m : Mtx) (a b : MaxA) :
    ∑ i, k i * flux (unit i) m a b = flux k m a b := by
  let f := (show IsLinearMap ℝ (fun p => test m (symbol m p a) b) by poly_fam).tubeCL
  change ∑ i, k i • f (unit i) = f k
  simp only [← map_smul, ← map_sum]
  congr 1
  funext i; simp [unit, Pi.single_apply]

lemma cd_press : ContDiffOn ℝ ∞ press {m | TimeFrame m} := by
  refine contDiffOn_clm_apply.mpr fun a => contDiffOn_clm_apply.mpr fun b m hm => ?_
  suffices h : ContDiffAt ℝ ∞ (fun l => test l a b) m from h.contDiffWithinAt
  poly_fam; exact hm.det

lemma cd_flux (k : V 4) : ContDiffOn ℝ ∞ (flux k) {m | TimeFrame m} := by
  refine contDiffOn_clm_apply.mpr fun a => contDiffOn_clm_apply.mpr fun b m hm => ?_
  suffices h : ContDiffAt ℝ ∞ (fun l => test l (symbol l k a) b) m from h.contDiffWithinAt
  poly_fam; exact hm.det

lemma field_eq (m : Mtx) {v : Fld MaxA} (hv : Fine v) (x : V 4) :
    antiAt m (edge₁ (rise ∘ v) x) =
      ∑ i, symbol m (unit i) (pd i v x) := by
  have e : edge₁ (rise ∘ v) x = ∑ i, wedgeK (unit i) (rise (pd i v x)) := by
    have h i : pd i (rise ∘ v) x = rise (pd i v x) :=
      congrFun (hv.pdMap (plin% rise) i) x
    change d₁ (fun i => pd i (rise ∘ v) x) = _
    simp only [h, Fin.sum_univ_four]
    vring
  rw [e]
  exact map_sum (plin% (antiAt m)).tubeCL _ _

lemma flux_energy [MaxwellAPI] (hm : Thread m 0) :
    PDE.IsEnergy (flux (unit 0) m) :=
  ⟨flux_sym hm.1 _, fun _ ha =>
    flux_pos hm (by rw [pull₁_unit]; exact hm.dt) ha⟩

/-! ## The energy inequality

We allow a nonnegative scalar multiplier b, for example a decreasing
cutoff in time or in the side function. The derivative of b contributes
a flux with good sign; we may exploit a lower bound e on this contribution.
-/

section
variable [Setup]

def mat (i : Fin 4) : Mtx → Bil := blanket port.range (flux (unit i))

lemma mat_eq [MaxwellAPI] (hm : m ∈ port.range) (i : Fin 4) :
    mat i m = flux (unit i) m :=
  (blanket_agree port.compact MaxwellAPI.open_timeFrame (fun _ h => (port_vertical h).1)
    (fun _ h => (cd_flux _).contDiffAt (MaxwellAPI.open_timeFrame.mem_nhds h))
    m hm).self_of_nhds

lemma cd_mat (i : Fin 4) : ContDiff ℝ ∞ (mat i) := blanket_cd

structure Bounds (c B : ℝ) : Prop where
  pos : 0 < c
  bp : 0 < B
  lower (m : Mtx) : m ∈ port.range → ∀ a, c * ‖a‖^2 ≤ mat 0 m a a
  diff (m : Mtx) : m ∈ port.range → ∀ i x, ‖fderiv ℝ (mat i) m x‖ ≤ B * ‖x‖
  rhs (m : Mtx) : m ∈ port.range → ‖press m‖ ≤ B

lemma lower [MaxwellAPI] : ∃ c > 0, ∀ m ∈ port.range, ∀ a, c * ‖a‖^2 ≤ mat 0 m a a := by
  let f (x : Mtx × MaxA) := mat 0 x.1 x.2 x.2
  have cf : Continuous f :=
    (((cd_mat 0).continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have hp : ∀ x ∈ port.range ×ˢ Metric.sphere (0:MaxA) 1, 0 < f x := by
    rintro ⟨m,a⟩ ⟨hm,ha⟩
    change 0 < mat 0 m a a
    rw [mat_eq hm]
    exact (flux_energy (port_vertical hm)).2 a (by intro h; change dist a 0 = 1 at ha; simp [h] at ha)
  obtain ⟨c,hc,h⟩ := (port.compact.prod (isCompact_sphere ..)).exists_forall_le' cf.continuousOn hp
  refine ⟨c,hc,fun m hm a => ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  have hn := (norm_pos_iff.mpr ha).ne'
  let b := ‖a‖⁻¹ • a
  have hb : c ≤ mat 0 m b b := h (m,b) ⟨hm, by
    change dist b 0 = 1
    simp [b,norm_smul,hn]⟩
  conv_rhs => rw [← show ‖a‖ • b = a from smul_inv_smul₀ hn a]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rarith [hb*sq_nonneg ‖a‖]

omit [Setup] in
private lemma compact_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set X} (hk : IsCompact K)
    {g : X → Y} (hg : ContinuousOn g K)
    {f : Fin 4 → X → Y} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ∃ B > 0, (∀ m ∈ K, ‖g m‖ ≤ B) ∧
      ∀ m ∈ K, ∀ i x, ‖fderiv ℝ (f i) m x‖ ≤ B * ‖x‖ := by
  have h : Continuous (fun m i => fderiv ℝ (f i) m) :=
    continuous_pi fun i => (hf i).continuous_fderiv (by simp)
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn hg
  obtain ⟨d,hd⟩ := hk.exists_bound_of_continuousOn h.continuousOn
  refine ⟨max (max 1 b) d, by positivity,
    fun m hm => le_max_of_le_left (le_max_of_le_right (hb m hm)), fun m hm i x =>
      (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_right ((norm_le_pi_norm _ i).trans (hd m hm))) (norm_nonneg _))⟩

lemma get_bounds [MaxwellAPI] : ∃ c B, Bounds c B := by
  obtain ⟨c,hc,hl⟩ := lower
  obtain ⟨B,hB,hp,hd⟩ := compact_bound (g := press) port.compact
    (cd_press.continuousOn.mono fun _ h => (port_vertical h).1)
    cd_mat
  exact ⟨c,B,hc,hB,hl,hd,hp⟩

variable {c B : ℝ}

def current (m : Fld Mtx) (v : Fld MaxA) (i : Fin 4) : Fld ℝ :=
  fun x => mat i (m x) (v x) (v x)

lemma fine_mat {m : Fld Mtx} (hm : Fine m) (i : Fin 4) :
    Fine (mat i ∘ m) :=
  hm.post fun _ => (cd_mat i).contDiffAt

lemma fine_current {m : Fld Mtx} {v : Fld MaxA} (hm : Fine m) (hv : Fine v) (i : Fin 4) :
    Fine (current m v i) :=
  (Fine.bi bi_eval (Fine.bi bi_eval (fine_mat hm i) hv) hv : Fine _)

omit [Setup] in
private lemma pd_bil {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Fld E} {b : Fld (E →L[ℝ] E →L[ℝ] ℝ)} (hb : Fine b) (hu : Fine u)
    (x : V 4) (i : Fin 4) (hs : ∀ a d, b x a d = b x d a) :
    pd i (fun y => b y (u y) (u y)) x =
      pd i b x (u x) (u x) + 2 * b x (pd i u x) (u x) := by
  rw [pd_clm_apply ((hb.diff x).clm_apply (hu.diff x)) (hu.diff x),
    pd_clm_apply (hb.diff x) (hu.diff x), add_apply, hs (u x) (pd i u x)]
  rarith

variable [UIdx]

structure Picture (m : Fld Mtx) (v F : Fld MaxA) : Prop where
  fineM : Fine m
  range : ∀ x ∈ slab, m x ∈ port.range
  fine : Fine v
  init : ∀ x, x 0 = firstTime → v x = 0
  src : Fine F
  eqn : Law m (rise ∘ v) F

def Tall (m : Fld Mtx) (c B Λ : ℝ) : Prop :=
  ∀ x ∈ slab, ∀ i, B * ‖pd i m x‖ ≤ c * Λ / 4

namespace Picture
open Tube.Extensions

variable [MaxwellAPI] {m : Fld Mtx} {v F : Fld MaxA} {Λ : ℝ}

lemma div (P : Picture m v F) (K : Bounds c B) (ht : Tall m c B Λ)
    {x} (hx : x ∈ slab) :
    ∑ i, pd i (current m v i) x ≤
      c * Λ * ‖v x‖^2 + 2 * B * ‖F x‖ * ‖v x‖ := by
  have hm := P.range x hx
  let Q := press (m x)
  let u i := symbol (m x) (unit i) (pd i v x)
  have qu : ∑ i, u i = F x := (field_eq _ P.fine _).symm.trans (P.eqn hx)
  have le i :
      pd i (current m v i) x ≤ (c * Λ / 4) * ‖v x‖^2 + 2 * Q (u i) (v x) := by
    let b := mat i ∘ m
    have be : b x = flux (unit i) (m x) := mat_eq hm i
    have hs a d : b x a d = b x d a := by rw [be]; exact flux_sym (port_vertical hm).1 _ _ _
    have hn : ‖pd i b x‖ ≤ c * Λ / 4 := by
      have he : pd i b x = fderiv ℝ (mat i) (m x) (pd i m x) :=
        pd_comp ((cd_mat i).differentiable (by simp) _) (P.fineM.diff _)
      rw [he]; exact (K.diff _ hm i _).trans (ht x hx i)
    refine (pd_bil (b := b) (fine_mat P.fineM i) P.fine x i hs).le.trans (add_le_add ?_ ?_)
    · rw [sq, ← mul_assoc]
      exact (le_abs_self _).trans ((pd i b x).le_opNorm₂ _ _ |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) (norm_nonneg _)))
    · rw [be]; exact le_rfl
  refine (Finset.sum_le_sum fun i _ => le i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, ← sum_apply,
    ← map_sum, qu, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine add_le_add (by push_cast; rarith) ?_
  have hp := K.rhs _ hm
  have hq : Q (F x) (v x) ≤ B * ‖F x‖ * ‖v x‖ :=
    (le_abs_self _).trans ((Q.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (norm_nonneg _)))
  rarith [hq]

/-- Multiplier inequality. `g` is typically v (or localized v). -/
lemma multiplier (h : Span) (P : Picture m v F) (K : Bounds c B)
    (hΛ : 0 < Λ) (ht : Tall m c B Λ)
    {b : Fld ℝ} (hb : Fine b) (hp : ∀ x, 0 ≤ b x)
    (r : ℝ) {g : Fld MaxA} (hg : Continuous g)
    (fee : ∀ x ∈ slab,
      r * ‖g x‖^2 + ∑ i, pd i b x * current m v i x ≤
        c * Λ * b x * ‖v x‖^2) :
    r * mass Λ g ^ 2 ≤ 2 * B * (mass Λ (fun x => b x • F x) * mass Λ v) := by
  let w (x : V 4) := wt Λ (x 0)^2
  let a i := b * current m v i
  let f x := b x • F x
  have cw : Continuous w := (cont_wt Λ).pow 2
  have cj := fine_current P.fineM P.fine
  have ca i : Fine (a i) := hb.bilin (ContinuousLinearMap.mul ℝ ℝ) (cj i)
  have cf : Continuous f := hb.cont.smul P.src.cont
  have lo x (hx : x ∈ slab) : c * ‖v x‖^2 ≤ current m v 0 x :=
    K.lower _ (P.range x hx) _
  have he := weighted_div_le h Λ ca
    (fun y => by
      dsimp only [a,current,Pi.mul_apply]
      rw [P.init _ (tx_zero ..),map_zero,mul_zero])
    (fun y => mul_nonneg (hp _) ((mul_nonneg K.pos.le (sq_nonneg _)).trans
      (lo _ ⟨h.order.le,le_rfl⟩)))
  have hx x (hx : x ∈ slab) :
      r * ‖g x‖^2 + ∑ i, pd i (a i) x ≤
        2 * Λ * a 0 x + 2 * B * (‖f x‖ * ‖v x‖) := by
    simp only [a,pd_mul (hb.diff x) ((cj _).diff x), Finset.sum_add_distrib,
      ← Finset.mul_sum, Pi.mul_apply, f,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp x)]
    rarith [fee x hx, hp x * (P.div K ht hx), hp x*hΛ*(lo x hx)]
  have hi : r * mass Λ g ^ 2 + ∫ x, w x * ∑ i, pd i (a i) x ∂svol ≤
      2 * Λ * (∫ x, w x * a 0 x ∂svol) +
      2 * B * ∫ x, w x * (‖f x‖ * ‖v x‖) ∂svol := by
    rw [mass_sq, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    have i₁ := (((cont_wt Λ).mul hg.norm).pow 2).integrable_svol.const_mul r
    have i₂ := (cw.mul (continuous_finsetSum Finset.univ
      (fun i _ => ((ca i).pd i).cont))).integrable_svol
    have i₃ := (cw.mul (ca 0).cont).integrable_svol.const_mul (2 * Λ)
    have i₄ := (cw.mul (cf.norm.mul P.fine.cont.norm)).integrable_svol.const_mul (2 * B)
    refine le_trans (integral_add i₁ i₂).ge (le_trans ?_ (integral_add i₃ i₄).le)
    apply integral_mono_ae (i₁.add i₂) (i₃.add i₄)
    filter_upwards [ae_slab] with x hs
    simp only [w,Pi.add_apply,Pi.pow_apply,Pi.mul_apply]
    rarith [hx x hs * sq_nonneg (wt Λ (x 0))]
  change _ ≤ 2 * B * (mass Λ f * _)
  unfold w at hi
  rarith [he,hi,K.bp * integral_cauchy (Λ := Λ) cf P.fine.cont]

lemma bound (h : Span) (P : Picture m v F) (K : Bounds c B)
    (hΛ : 0 < Λ) (ht : Tall m c B Λ) :
    Λ * mass Λ v ≤ (2 * B / c) * mass Λ F := by
  have hi := P.multiplier h K hΛ ht (Fine.const (1 : ℝ)) (fun _ => zero_le_one)
    (c*Λ) P.fine.cont (by intro x _; simp [pd])
  simp only [one_smul] at hi
  rw [div_mul_eq_mul_div, le_div_iff₀ K.pos]
  rcases mass_nonneg (f := v) (Λ := Λ) |>.eq_or_lt with h0|hp
  · rw [← h0,mul_zero,zero_mul]
    exact mul_nonneg (by rarith [K.bp]) mass_nonneg
  exact le_of_mul_le_mul_left (by rarith [hi]) hp

lemma db (P : Picture m v F)
    {φ : Fld ℝ} (hφ : Fine φ)
    {q : ℝ → ℝ} (cq : ContDiff ℝ ∞ q) {x} (hx : x ∈ slab) :
    ∑ i, pd i (q ∘ φ) x * current m v i x =
      deriv q (φ x) * flux (parts φ x) (m x) (v x) (v x) := by
  rw [← flux_lin, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e (r : ℝ) : (fderiv ℝ q (φ x)) r = deriv q (φ x) * r := by
    conv_lhs => arg 2; rw [← mul_one r, ← smul_eq_mul]
    rw [map_smul,fderiv_apply_one_eq_deriv,smul_eq_mul,mul_comm]
  rw [pd_comp (cq.differentiable (by simp) _) (hφ.diff _), e,
    current, mat_eq (P.range _ hx), mul_assoc]
  rfl

omit [MaxwellAPI] in
lemma exists_tall (P : Picture m v F) (K : Bounds c B) :
    ∃ Λ > 0, Tall m c B Λ := by
  obtain ⟨C,hC⟩ := compact_cell.exists_bound_of_continuousOn P.fineM.parts.cont.continuousOn
  have := K.pos
  refine ⟨4 * max (B * C) 1 / c, by positivity, fun x hx i => ?_⟩
  obtain ⟨k,hk⟩ := exists_cell hx
  have h : ‖parts m x‖ ≤ C := by rw [← P.fineM.parts.periodic x k]; exact hC _ hk
  rw [mul_div_cancel₀ _ K.pos.ne']
  have hi : ‖pd i m x‖ ≤ C := (norm_le_pi_norm (parts m x) i).trans h
  rarith [K.bp * hi, le_max_left (B*C) 1]

lemma vanish (h : Span) (P : Picture m v F)
    {φ : Fld ℝ} (hφ : Fine φ) {a R : ℝ} (hR : 0 < R)
    (cone : ∀ x ∈ slab, φ x ∈ Set.Icc (a-R) a →
      timelike (pull₁ (m x)⁻¹ (parts φ x)))
    (back : ∀ x ∈ slab, φ x = a → 0 < fderiv ℝ φ x (tx 1 0))
    (src₀ : ∀ x ∈ slab, φ x ≤ a → F x = 0) :
    ∀ x ∈ slab, φ x ≤ a → v x = 0 := by
  obtain ⟨c,B,K⟩ := get_bounds
  obtain ⟨Λ,hΛ,ht⟩ := P.exists_tall K
  let q (s : ℝ) := Real.smoothTransition ((a-s)/R)
  have cq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  have aq : Antitone q := fun _ _ hab => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left hab _) hR.le)
  have zq s (hs : a < s) : q s = 0 :=
    Real.smoothTransition.zero_of_nonpos (by rw [div_le_iff₀ hR]; rarith [hs])
  have dq s (hs : s ∉ Set.Icc (a-R) a) : deriv q s = 0 := by
    rcases lt_or_ge a s with hl|hl
    · have e : q =ᶠ[𝓝 s] fun _ => 0 := (lt_mem_nhds hl).mono zq
      rw [e.deriv_eq, deriv_const]
    · have hs' : s < a-R := lt_of_not_ge fun he => hs ⟨he,hl⟩
      have e : q =ᶠ[𝓝 s] fun _ => 1 := (gt_mem_nhds hs').mono fun _ ht =>
        Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hR]; rarith [ht])
      rw [e.deriv_eq, deriv_const]
  let b := q ∘ φ
  let g x := b x • v x
  have hb : Fine b := hφ.post (fun _ => cq.contDiffAt)
  have hg : Fine g := hb.bilin (ContinuousLinearMap.lsmul ℝ ℝ) P.fine
  have hp x : 0 ≤ b x := Real.smoothTransition.nonneg _
  have hz : mass Λ (fun x => b x • F x) = 0 := by
    apply (mass_eq_zero_iff h (hb.bilin (ContinuousLinearMap.lsmul ℝ ℝ) P.src)).mpr
    intro x hx
    change q (φ x) • F x = 0
    rcases le_or_gt (φ x) a with ht|ht
    · rw [src₀ _ hx ht,smul_zero]
    · rw [zq _ ht,zero_smul]
  have he : c*Λ * mass Λ g^2 ≤ 0 := by
    refine (P.multiplier h K hΛ ht hb hp (c*Λ) hg.cont ?_).trans (by rw [hz,zero_mul,mul_zero])
    intro x hx
    rw [P.db hφ cq hx]
    refine (add_le_of_nonpos_right ?_).trans ?_
    · by_cases hs : φ x ∈ Set.Icc (a-R) a
      · refine mul_nonpos_of_nonpos_of_nonneg aq.deriv_nonpos ?_
        by_cases hv : v x = 0
        · rw [hv,map_zero]
        · exact (flux_pos (port_vertical (P.range _ hx)) (cone _ hx hs) hv).le
      · rw [dq _ hs,zero_mul]
    · have hl : b x ≤ 1 := Real.smoothTransition.le_one _
      simp only [g,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp x)]
      rarith [K.pos * hΛ * hp x * hl * sq_nonneg ‖v x‖]
  have hem : mass Λ g = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right he (mul_pos K.pos hΛ))
      (sq_nonneg _))
  have vzero x (hx : x ∈ slab) (hs : φ x < a) : v x = 0 :=
    (smul_eq_zero.mp (show b x • v x = 0 from (mass_eq_zero_iff h hg).mp hem hx)).resolve_left
      (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr hs) hR)).ne'
  intro x hx hs
  rcases hs.eq_or_lt with hs|hs
  case inr => exact vzero x hx hs
  rcases hx.1.eq_or_lt with ht|ht
  · exact P.init _ ht.symm
  let y (t : ℝ) := x+t • tx 1 (0:V 3)
  have hy : HasDerivAt y (tx 1 (0:V 3)) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (tx 1 (0:V 3))).const_add x
  have y0 : y 0 = x := by simp [y]
  have hd := (hφ.diff _).hasFDerivAt.comp_hasDerivAt 0 hy
  rw [y0] at hd
  have hc : Tendsto y (𝓝[<] 0) (𝓝 x) := y0 ▸ hy.continuousAt.continuousWithinAt
  apply tendsto_nhds_unique ((P.fine.cont.tendsto _).comp hc)
  apply tendsto_const_nhds.congr'
  have hneg := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr ht), hneg.eventually (lt_mem_nhds (back _ hx hs))]
    with t ht hp
  refine (vzero (y t) ?_ ?_).symm
  · have he : y t 0 = x 0 + t := by simp [y]
    exact ⟨by rarith [he,ht.1],by rarith [he,ht.2,hx.2]⟩
  · rw [slope_def_field,sub_zero,lt_div_iff_of_neg ht.2,zero_mul] at hp
    simpa only [Function.comp_apply,y0,hs,sub_neg] using hp

end Picture
end

def time (x : V 4) : ℝ := x 0

lemma fine_time : Fine time :=
  ⟨contDiff_apply ℝ ℝ (0 : Fin 4),fun x k => by simp [time,lat]⟩

lemma ftime (x : V 4) : fderiv ℝ time x = ContinuousLinearMap.proj 0 :=
  (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.fderiv

lemma dtime (x : V 4) : parts time x = unit 0 := by
  funext i
  change fderiv ℝ time x (Pi.single i 1) = _
  rw [ftime]
  simp [unit,Pi.single_apply,eq_comm]

section
variable [Setup] [UIdx] [MaxwellAPI] {m : Fld Mtx} {v F : Fld MaxA}

lemma Picture.early (h : Span) (P : Picture m v F) {a : ℝ}
    (hF : ∀ x ∈ slab, x 0 ≤ a → F x = 0) :
    ∀ x ∈ slab, x 0 ≤ a → v x = 0 :=
  P.vanish h fine_time one_pos
    (fun x hx _ => by rw [dtime,pull₁_unit]; exact (port_vertical (P.range _ hx)).dt)
    (fun x _ _ => by rw [ftime]; exact one_pos)
    hF

lemma Picture.quiet (h : Span) (P : Picture m v F) (hF : Quiet F) : Quiet v :=
  ⟨P.fine,fun x hx => P.early h (a := rest)
    (fun _ hx ht => hF.still _ ⟨hx.1,ht⟩) x (h.start_rest.sub hx) hx.2⟩

lemma Picture.sector_zero [Load] (h : Sound) (P : Picture m v F)
    (hm : ∀ x ∈ slab, dist (m x) (frame x) ≤ sail)
    {a d : ℝ} (ha : a ∈ Set.Ioc 0 5) (hF : (sector a d).EqOn F 0) :
    (sector a d).EqOn v 0 := by
  rintro x ⟨hx,hx' | hx'⟩
  · refine P.vanish h.toSpan h.sideFine ha.1 ?_ ?_
      (fun _ hy ht => hF ⟨hy,Or.inl ht⟩) x hx hx'
    · rintro y hy ⟨hn,ha'⟩
      rw [sub_self] at hn
      have e (m : Mtx) (k : V 4) : pull₁ m k = k ᵥ* m := by vring
      rw [e]
      exact h.guards y _ hy (hm y hy) ⟨hn,ha'.trans ha.2⟩
    · intro y hy he
      exact h.forward hy (he.symm ▸ ⟨ha.1.le,ha.2⟩) (by rw [norm_zero]; exact sail_pos.le)
  · exact P.early h.toSpan (fun _ hy ht => hF ⟨hy,Or.inr ht⟩) x hx hx'

end

/-! ## Normalization and solution -/

def dom : Set Mtx := {m | Thread m 0}

def stepRaw (k : V 4) (m : Mtx) (a : MaxA) : MaxA :=
  timeSolve m (symbol m k a)

def step (k : V 4) (m : Mtx) : MaxA →L[ℝ] MaxA :=
  (plin% (stepRaw k m)).tubeCL

lemma step_flux (hm : TimeFrame m) (k : V 4) (a b : MaxA) :
    flux (unit 0) m (step k m a) b = flux k m a b := by
  rw [flux_eq,symbol_zero]
  change press m (antiAt m (timeSolve m _,0)) _ = _
  rw [hm.antiAt_timeSolve]; rfl

lemma cd_step (k : V 4) : ContDiffOn ℝ ∞ (step k) dom := by
  refine contDiffOn_clm_apply.mpr fun a m (hm : Thread m 0) => ?_
  have h : ContDiffAt ℝ ∞ (fun l => stepRaw k l a) m := by
    have hp : denA (m⁻¹ 0) ≠ 0 := (mul_pos hm.dt.1 (neg_pos.mpr hm.dt.2)).ne'
    poly_fam <;> first | exact hm.det | exact hp
  exact h.contDiffWithinAt

section
open SmoothBranching.Extensions
variable [MaxwellAPI]

lemma open_dom : IsOpen dom :=
  MaxwellAPI.open_thread.preimage (continuous_id.prodMk continuous_const)

lemma step_sym (hm : Thread m 0) (k : V 4) : PDE.IsSym (flux (unit 0) m) (-step k m) := by
  intro a b
  rw [(flux_energy hm).1 a]
  simp only [neg_apply,map_neg]
  rw [step_flux hm.1,step_flux hm.1,flux_sym hm.1]

def system : PDE.VarSymSystem Mtx MaxA where
  dom := Prod.fst ⁻¹' dom
  A i x := -step (unit i.succ) x.1
  F _ := 0
  B x := flux (unit 0) x.1
  open_dom := open_dom.preimage continuous_fst
  smooth_A _ := ((cd_step _).comp contDiffOn_fst (fun _ h => h)).neg
  smooth_F := contDiffOn_const
  smooth_B := (cd_flux _).comp contDiffOn_fst fun _ h => h.1
  energy _ h := flux_energy h
  sym _ _ h := step_sym h _

-- To avoid costly definitional equality checks through CEFE expressions.

attribute [local irreducible] symbol

attribute [local irreducible] step in
lemma rhs_eq (m : Fld Mtx) (v : Fld MaxA) (x : V 4) :
    system.resid m v x =
      pd 0 v x + ∑ i : Fin 3, step (unit i.succ) (m x) (pd i.succ v x) := by
  simp only [PDE.VarSymSystem.resid,system,neg_apply,Finset.sum_neg_distrib,
    sub_zero, sub_neg_eq_add]

lemma extract {m : Fld Mtx} {x : V 4} (hm : TimeFrame (m x))
    {v : Fld MaxA} (hv : Fine v)
    {a : MaxA} (h : system.resid m v x = timeSolve (m x) a) :
    antiAt (m x) (edge₁ (rise ∘ v) x) = a := by
  have ht : Function.Injective (timeSolve (m x)) :=
    (show Function.LeftInverse (fun b => antiAt (m x) (b,0)) _ from hm.antiAt_timeSolve).injective
  have hs (f : Fin 4 → MaxA) :
      timeSolve (m x) (∑ i, f i) = ∑ i, timeSolve (m x) (f i) :=
    map_sum (MaxwellAPI.linear_timeSolve (m x)).tubeCL f _
  apply ht
  rewrite [field_eq _ hv, hs]
  have e k b : timeSolve (m x) (symbol (m x) k b) = step k (m x) b := rfl
  rewrite [Fin.sum_univ_succ,symbol_zero,MaxwellAPI.timeSolve_antiAt hm]
  simp only [e]
  exact (rhs_eq m v x).symm.trans h

variable [Setup] [UIdx]

lemma margin {m : Fld Mtx} (h : Span) (hm : Fine m)
    (hd : ∀ x ∈ slab, m x ∈ dom) :
    ∃ (I : Set ℝ) (r : ℝ), IsOpen I ∧ 0 < r ∧
      Set.Icc (firstTime-r) (topTime+r) ⊆ I ∧
      ∀ x ∈ PDE.slab I, m x ∈ dom := by
  let K := Metric.closedBall (0 : V 3) (1/2)
  let S := Set.Icc firstTime topTime
  let D := (m ∘ txCLE 3) ⁻¹' dom
  have hs : S ×ˢ K ⊆ D := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    exact hd _ ht
  obtain ⟨I,V,hI,_,hi,hv,hd⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_closedBall ..) (open_dom.preimage (hm.cont.comp (txCLE 3).continuous)) hs
  obtain ⟨r,hr,he⟩ := isCompact_Icc.exists_cthickening_subset_open hI hi
  refine ⟨I,r,hI,hr,?_,?_⟩
  · rintro t ⟨ht,hb⟩
    apply he
    rcases lt_or_ge t firstTime with ht'|ht'
    · exact Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨le_rfl,h.order.le⟩
        (by rw [Real.dist_eq]; exact abs_le.mpr ⟨by rarith [ht], by rarith [ht',hr]⟩)
    rcases lt_or_ge topTime t with hb'|hb'
    · exact Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨h.order.le,le_rfl⟩
        (by rw [Real.dist_eq]; exact abs_le.mpr ⟨by rarith [hb',hr], by rarith [hb]⟩)
    exact Metric.self_subset_cthickening _ ⟨ht',hb'⟩
  · intro x hx
    obtain ⟨n,he⟩ := PDE.exists_reduce4 x
    have eqn : m (PDE.reduce4 x) = m x := he ▸ hm.periodic x n
    rw [← eqn]
    apply @hd (x 0,PDE.reduce (sp x))
    exact ⟨hx,hv (mem_closedBall_zero_iff.mpr (PDE.norm_reduce_le _))⟩

omit [MaxwellAPI] in
lemma extend {r : ℝ} (h : Span) (hr : 0 < r) {u : Fld MaxA}
    (hu : PDE.PerOn (Set.Ioo (firstTime-r) (topTime+r)) u)
    (hc : ContDiffOn ℝ ∞ u (PDE.slab (Set.Ioo (firstTime-r) (topTime+r)))) :
    ∃ v, Fine v ∧ (∀ x ∈ slab, v =ᶠ[𝓝 x] u) := by
  let t := (firstTime+topTime)/2
  let s := (topTime-firstTime)/2
  let I := Set.Ioo (firstTime-r) (topTime+r)
  let b : ContDiffBump t := ⟨s+r/3,s+2*r/3,by unfold s; rarith [h.order,hr], by rarith [hr]⟩
  have ht : tsupport ⇑b ⊆ I := by
    rw [b.tsupport_eq, Real.closedBall_eq_Icc]
    rintro x ⟨hx,hy⟩
    dsimp [b,t,s] at hx hy
    exact ⟨by rarith [hr,hx], by rarith [hr,hy]⟩
  refine ⟨fun x => b (time x) • u x, ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_), ?_⟩, ?_⟩
  · by_cases hx : time x ∈ tsupport ⇑b
    · exact (b.contDiff.comp fine_time.cd).contDiffAt.smul
        (hc.contDiffAt ((PDE.isOpen_slab isOpen_Ioo).mem_nhds (ht hx)))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(fine_time.cont.tendsto x).eventually (notMem_tsupport_iff_eventuallyEq.mp hx)]
        with y hy
      change b _ = 0 at hy
      rw [hy,zero_smul]
  · intro x n
    dsimp only
    rw [fine_time.periodic]
    by_cases hx : time x ∈ tsupport ⇑b
    · exact congrArg _ (hu.add_latt4 (ht hx) n)
    · have e : b (time x) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
      rw [e,zero_smul,zero_smul]
  · intro x hx
    have hm : time x ∈ Metric.ball t b.rIn := by
      rw [Real.ball_eq_Ioo]
      dsimp only [b,t,s,time]
      exact ⟨by rarith [hr,hx.1],by rarith [hr,hx.2]⟩
    filter_upwards [(fine_time.cont.tendsto x).eventually (Metric.isOpen_ball.mem_nhds hm)]
      with y hy
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]

omit [Setup] [UIdx] in
lemma resid_smul (m : Fld Mtx) (u : Fld MaxA) (x : V 4) (s : ℝ) :
    system.resid m (s • u) x = s • system.resid m u x := by
  simp only [rhs_eq,pd_const_smul,map_smul,smul_add,Finset.smul_sum]

omit [Setup] [UIdx] in
lemma resid_eq (m : Fld Mtx) {u v : Fld MaxA} {x : V 4} (h : u =ᶠ[𝓝 x] v) :
    system.resid m u x = system.resid m v x := by
  simp only [rhs_eq,h.pd_eq]

lemma solve [PDE.VarSymAPI] (h : Span) {m : Fld Mtx} {F : Fld MaxA}
    (hm : Fine m) (hr : ∀ x ∈ slab, m x ∈ port.range)
    (hF : Fine F) :
    ∃ v, Picture m v F := by
  obtain ⟨I,r,hI,hrp,hs,hd⟩ := margin h hm (fun x hx => port_vertical (hr x hx))
  have ht : firstTime ∈ Set.Ioo (firstTime-r) (topTime+r) :=
    ⟨by rarith [hrp],by rarith [h.order,hrp]⟩
  have hmper : PDE.PerOn I m := PDE.PerOn.mk (fun x _ => hm.periodic x)
  let g : Fld MaxA := (fun p : Mtx × MaxA => timeSolve p.1 p.2) ∘ (fun x => (m x,F x))
  have hg x (hx : x ∈ PDE.slab I) : ContDiffAt ℝ ∞ g x :=
    (MaxwellAPI.cd_timeSolve _ (m x,F x) (hd _ hx).1).comp x
      (hm.cd.contDiffAt.prodMk hF.cd.contDiffAt)
  have hgper : PDE.PerOn I g :=
    hmper.comp₂ (PDE.PerOn.mk fun x _ => hF.periodic x) timeSolve
  let l := 𝓝[>] (0:ℝ)
  have hle : ((6:ℕ) : ℕ∞ω) + 10 ≤ ∞ := by decide
  have tr : TendsCOn (((6:ℕ):ℕ∞ω)+10) l (fun s => s • g)
      (system.resid m (fun _ => 0)) (PDE.slab I) := by
    have e : system.resid m (fun _ => 0) = fun y => (0:ℝ) • g y := by
      funext x; simp [rhs_eq,pd]
    rw [e]
    have ht : Tendsto (fun s => s) l (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    intro x hx
    exact (tendsCAt_const ht).smul ((hg x hx).of_le hle).tendsCAt
  obtain ⟨V,_,hV⟩ := PDE.VarSymAPI.solve system le_rfl hI hs ht hmper
    (PDE.PerOn.const 0) contDiffOn_const (fun x hx => hd x hx)
    (fun _ _ => ((hm.cd.of_le hle).contDiffAt).tendsCAt)
    (d := fun _ _ => 0) (fun _ _ => contDiffAt_const.tendsCAt)
    tr (Eventually.of_forall (fun s => ⟨hmper,fun _ _ => rfl,hgper.comp (s • ·)⟩))
  have hn : ∀ᶠ s in l, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hper,_,_,hz,he,hc⟩ := (hn.and hV).exists
  obtain ⟨v,hv,hev⟩ := extend h hrp hper (hc hm.cd.contDiffOn contDiff_const
    (fun x hx => (contDiffAt_const.smul (hg x hx)).contDiffWithinAt))
  have hw : Fine (s⁻¹ • v) := hv.lin (s⁻¹ • ContinuousLinearMap.id ℝ MaxA)
  refine ⟨_,hm,hr,hw,?_,hF,?_⟩
  · intro x hx
    have hx' : x ∈ slab := ⟨hx.ge, hx.le.trans h.order.le⟩
    have zz : V s x = 0 := by
      rw [← tx_sp x,hx]; exact congrFun hz _
    rw [Pi.smul_apply,(hev x hx').self_of_nhds,zz,smul_zero]
  · intro x hx
    refine extract (port_vertical (hr _ hx)).1 hw ?_
    have eq : system.resid m (V s) x = s • g x :=
      he ⟨by rarith [hrp,hx.1],by rarith [hrp,hx.2]⟩
    rewrite [resid_smul,resid_eq m (hev x hx),eq,inv_smul_smul₀ hs.ne']
    rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Maxwell
