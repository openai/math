module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Gain
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The two signs

Conclusion of the contact sign argument (V.I4.2). We use positivity,
the high-frequency symbol, and finite differences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

section

open Ultra WJ Ell Stab.Port.Control
open scoped FastComplex FastFD

theorem Sm.pow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {f : E → ℝ}
    (h : Sm f x) (n : ℕ) : Sm (f^n) x :=
  h.mono fun _ g => g.pow n

theorem Test.mul_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s} {a g : E → ℝ} (ha : Test a s) (hg : ∀ x, Sm g x) : Test (g * a) s :=
  ha.smul_left fun x _ => hg x

theorem Test.full {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s} {a : E → ℝ} (ha : Test a s) : Test a univ :=
  ha.mono (subset_univ _)

/-! ## Extending an inequality to tests with high-order vanishing -/

namespace Contact
open scoped Extensions.Matrix RealArith

variable {σ : ℝ} {L : (Desk → ℝ) → ℝ}

section
open Ultra.Extensions
open scoped Ultra.Grow

variable {s : Set Desk} {a g : Desk → ℝ}

open Stab.Laser (Scale)

theorem scale_comp {k : ℕ} (τ : Scale) {x : Hy Desk} {f : Hy (Desk → ℝ)}
    (hf : JetAt .base k τ.K f x) {b : ℝ → ℝ} (hb : Test b univ) :
    JetAt .base k (τ.K ^ k) (b ∘ f) x := by
  have hg := (hb.btest.sjet (f x)).jet k
  refine ⟨(hg.cd.and hf.cd).mono fun p => p.1.comp _ p.2, Budget.bound_base.mpr ?_⟩
  refine (Bound.of_le (.of_forall (jnorm_nonneg _ _ _))
    ((hg.cd.and hf.cd).mono fun p => jnorm_comp p.1 p.2)).trans ?_
  have m : max 1 (jnorm k f x) ≲ τ.K := by
    refine (Bound.of_le (.of_forall ((le_max_left 1 _).trans' zero_le_one))
      (.of_forall (max_le (le_add_of_nonneg_right (jnorm_nonneg _ _ _))
        (le_add_of_nonneg_left zero_le_one)))).trans ?_
    ugrow [τ.K_sub,hf.bound]
  ugrow [hg.bound,m.pow k]

/-- Smooth function with high-order vanishing, times a shrinking
cutoff around its zero locus. -/
def veil (χ : ℝ → ℝ) (g : Desk → ℝ) (m : ℕ) (r : ℝ) (z) :=
  g z ^ m * χ (r * g z)

variable {χ : ℝ → ℝ}

theorem sm_veil (hc : Test χ univ) (hg : ∀ z, Sm g z) (m r z) :
    Sm (veil χ g m r) z :=
  ((hg z).pow m).mul (((Sm.const r).mul (hg z)).into hc.sm)

theorem veil_jet (hc : Test χ univ) {z} {x : Hy Desk} (hx : Near (𝓝 z) x)
    (hg : Sm g z) (τ : Scale) (k : ℕ) :
    JetAt .base k τ.K⁻¹ (veil χ g (k+1) τ.K) x := by
  have hf : JetAt .base k τ.K (fun y => τ.K * g y) x :=
    ((hg.cb.jet hx k).const_smul .rfl).mono (by ugrow [])
  have hb : Test (fun t => t ^ (k+1) * χ t) univ :=
    hc.smul_left (fun _ _ => sm_id.pow _)
  have h := (scale_comp τ hf hb).const_smul (c := (τ.K ^ (k+1))⁻¹) .rfl
  refine (h.mono ?_).congr ?_
  · simp only [pow_succ]
    ugrow []
  · filter_upwards [τ.K_pos] with _ hp
    refine .of_forall fun y => ?_
    simp only [veil, smul_eq_mul, Function.comp_apply, mul_pow]
    rw [mul_assoc _ (g y ^ _),
      inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]

theorem veil_tends {k C} (hb : TestBound L s k C) (hs : IsCompact s)
    (hc : Test χ univ) (hg : ∀ z, Sm g z) (ha : Test a s) :
    Tendsto (fun r => L (veil χ g (k+1) r * a)) atTop (𝓝 0) := by
  refine tendsto_iff_near.mpr fun r hr => ?_
  let τ : Scale := ⟨r,huge_zero_iff.mpr hr⟩
  have b : ‖L (veil χ g (k+1) τ.K * a)‖ ≲[Budget.base] C * (τ.K⁻¹ * 1) := by
    refine bound_of_testBound_on (ev_const.mpr hb)
      (.of_forall (ha.mul_left (sm_veil hc hg _ τ.K))) fun y hy => ?_
    obtain ⟨z,_,hx⟩ := hs.exists_near hy
    exact ((veil_jet hc hx (hg z) τ k).smul (ha.sm.cb.jet hx k) (.const k)).bound
  change Near (𝓝 0) (L (veil χ g (k+1) τ.K * a))
  rw [near_zero_iff]
  ugrow [b,τ.K_sub]

def Vanishes (g : Desk → ℝ) :=
  (∀ z, Sm g z) ∧ (∀ z, 0 ≤ g z) ∧ ∀ z : Desk, z.2 = 0 → g z = 0

/-- Extension across the axis for tests with a high power of a vanishing factor. -/
theorem extend (hL : ContinuousTest L univ) (h : Upper σ L) :
    ∃ m : ℕ, ∃ s ∈ 𝓝 (0 : Desk), ∃ B : ℝ, 0 ≤ B ∧
      ∀ {g a : Desk → ℝ}, Vanishes g → Test a s → (∀ z, 0 ≤ a z) →
        σ * L (g^m * a) ≤ B * ∫ z, (g^m * a) z := by
  obtain ⟨U,hU,B,hB,hu⟩ := h
  obtain ⟨s,⟨hn,hs⟩,sub⟩ := (compact_basis_nhds _).mem_iff.mp hU
  obtain ⟨k,C,hb⟩ := (hL.mono (subset_univ _)).bound_compact hs
  refine ⟨k+1,s,hn,B,hB,fun {g a} hg ha p => ?_⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hc : Test (χ : ℝ → ℝ) univ := ⟨χ.contDiff,χ.hasCompactSupport,subset_univ _⟩
  let b := g^(k+1) * a
  have tb : Test b s := ha.mul_left fun z => (hg.1 z).pow _
  have t := (tendsto_const_nhds (x := L b)).sub (veil_tends hb hs hc hg.1 ha)
  rw [sub_zero] at t
  refine le_of_tendsto (t.const_mul σ) (.of_forall fun r => ?_)
  have tv := ha.mul_left (sm_veil hc hg.1 (k+1) r)
  rw [← hL.sub tb.full tv.full]
  let f := b - veil χ g (k+1) r * a
  have tf : Test f s := tb.sub tv
  have p₀ z : 0 ≤ b z := mul_nonneg (pow_nonneg (hg.2.1 z) _) (p z)
  have eq z : f z = b z - b z * χ (r * g z) :=
    congrArg (fun u => b z - u) (mul_right_comm _ _ _)
  refine (hu f ?_ ?_).trans (mul_le_mul_of_nonneg_left (integral_mono tf.integrable tb.integrable
    (fun z => by rw [eq]; exact sub_le_self _ (mul_nonneg (p₀ z) χ.nonneg))) hB)
  · refine tf.tsupp.mono fun z hz => ⟨sub (tf.support hz), fun e => ?_⟩
    have h : Tendsto (fun y => r * g y) (𝓝 z) (𝓝 0) := by
      simpa [hg.2.2 z e] using (hg.1 z).cd.continuousAt.tendsto.const_mul r
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
    filter_upwards [h.eventually χ.eventuallyEq_one] with y ey
    rw [eq,ey,Pi.one_apply,mul_one,sub_self]
    rfl
  · intro z
    rw [eq]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (p₀ z) χ.le_one)

end

/-! ## Positivity forces finite difference inequalities -/

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

/-- Step for taking finite differences; along the first sky component. -/
def step : V 2 := Pi.single 0 1

/-- The multiplier for taking the (negative) second finite difference
of the asymptotic. -/
def gap (k : ℝ) (z : Desk) := 2 - 2 * beep step k z

theorem gap_vanishes (k : ℝ) : Vanishes (gap k) := by
  refine ⟨fun z => (Sm.const 2).sub ((Sm.const 2).mul (sm_beep ..)), fun z => ?_, fun z h => ?_⟩
  · exact sub_nonneg.mpr (mul_le_of_le_one_right (by norm_num) (Real.cos_le_one _))
  · simp [gap,beep,front,h]

def batch (m : ℕ) (k : ℝ) (p : V 2) (a : Desk → ℝ) :=
  gap k^m * (beep p k * a)

variable {s : Set Desk} {a : Desk → ℝ}

theorem test_batch (ha : Test a s) (m k p) : Test (batch m k p a) s :=
  (ha.mul_left (sm_beep p k)).mul_left fun z => ((gap_vanishes k).1 z).pow m

theorem batch_rec (a : Desk → ℝ) (m k p) :
    batch (m+1) k p a =
      (batch m k p a - batch m k (p-step) a) + (batch m k p a - batch m k (p+step) a) := by
  funext z
  simp only [batch,pow_succ,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,gap,beep,front,
    sub_dotProduct,add_dotProduct,mul_add,mul_sub,Real.cos_add,Real.cos_sub]
  rarith

variable {w : ℝ}

theorem premult_bound (hw : |w| ≤ 1) (k p z) :
    0 ≤ 1 + w * beep p k z ∧ 1 + w * beep p k z ≤ 2 := by
  have h : |w * beep p k z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hw
  obtain ⟨_,_⟩ := abs_le.mp h
  constructor <;> linarith

theorem gap_bound (k z) : gap k z ≤ 4 := by
  unfold gap beep
  linarith [Real.neg_one_le_cos (k * front step z)]

theorem batch_upper (hL : ContinuousTest L univ) (hu : Upper σ L) :
    ∃ m : ℕ, ∃ s ∈ 𝓝 (0 : Desk), ∀ {a}, Test a s → (∀ z, 0 ≤ a z) → ∃ R : ℝ,
      ∀ k p {w : ℝ}, |w| ≤ 1 →
        σ * (L (batch m k 0 a) + w * L (batch m k p a)) ≤ R := by
  obtain ⟨m,s,hs,B,hB,h⟩ := extend hL hu
  refine ⟨m,s,hs,fun {a} ha pos => ⟨B * ((4^m * 2) * ∫ z, a z),fun k p {w} hw => ?_⟩⟩
  let b z := (1 + w * beep p k z) * a z
  have tb : Test b s :=
    ha.smul_left fun _ _ => (Sm.const 1).add ((Sm.const w).mul (sm_beep ..))
  have pb z : 0 ≤ b z := mul_nonneg (premult_bound hw _ _ _).1 (pos z)
  have eq : batch m k 0 a + w • batch m k p a = gap k ^ m * b := by
    funext z
    simp only [batch,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,beep_zero,smul_eq_mul,b]
    rarith
  have t := test_batch ha.full m k p
  rw [← smul_eq_mul w, ← hL.smul t, ← hL.add (test_batch ha.full m k 0) (t.const_smul w), eq]
  have v := gap_vanishes k
  refine (h v tb pb).trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [← integral_const_mul]
  refine integral_mono (tb.mul_left (fun z => (v.1 z).pow m)).integrable
    (ha.integrable.const_mul _) (fun z => ?_)
  simp only [Pi.mul_apply,Pi.pow_apply]
  rw [mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (v.2.1 z) (gap_bound k z) _)
    (mul_le_mul_of_nonneg_right (premult_bound hw k p z).2 (pos z))
    (pb z) (by positivity)

variable {I : Type} [Fintype I] {K : Desk → V 2 → ℝ} {r : Desk → V 2 → Desk}
  (c : Contact I K r) (d : Turner r)

/-- Repeated second finite difference of the symbol. -/
def diffH : ℕ → V 2 → ℝ → ℝ
  | 0 => c.H d
  | m+1 => fun p t =>
    (diffH m p t - diffH m (p-step) t) + (diffH m p t - diffH m (p+step) t)

theorem diff_off (m p t) (ht : c.X 0 t ∉ tsupport c.C) :
    c.diffH d m p t = 0 := by
  induction m generalizing p with
  | zero => rw [diffH,c.H_off d p t ht]
  | succ m ih => simp [diffH,ih]

def readH (m : ℕ) (p : V 2) (a : Desk → ℝ) :=
  ∫ t in c.J, a (c.locus t) * c.diffH d m p t

namespace Global

variable {c} (h : c.Global)
include h

theorem sm_diff (m p t) (ht : t ∈ c.J) : Sm (c.diffH d m p) t := by
  induction m generalizing p with
  | zero => rw [diffH]; exact h.sm_H d p t ht
  | succ m ih => rw [diffH]; exact ((ih p).sub (ih _)).add ((ih p).sub (ih _))

theorem int_diff (ha : Test a s) (m p) :
    IntegrableOn (fun t => a (c.locus t) * c.diffH d m p t) c.J :=
  ContinuousOn.integrableOn_compact c.compact fun t ht =>
    (((h.sm_locus t ht).into ha.sm).mul (h.sm_diff d m p t ht)).cd.continuousAt.continuousWithinAt

theorem read_rec (ha : Test a s) (m p) :
    c.readH d (m+1) p a =
      (c.readH d m p a - c.readH d m (p-step) a) + (c.readH d m p a - c.readH d m (p+step) a) := by
  have i := h.int_diff d ha m
  unfold readH
  rw [← integral_sub (i p) (i _), ← integral_sub (i p) (i _)]
  simp only [diffH, mul_add, mul_sub]
  exact integral_add ((i p).sub (i _)) ((i p).sub (i _))

theorem batch_tends (ha : Test a s) (m p) :
    Tendsto (fun k => k⁻¹^2 * c.gain d (batch m k p a)) atTop (𝓝 (c.readH d m p a)) := by
  induction m generalizing p with
  | zero =>
    simpa only [batch,pow_zero,one_mul,readH,diffH] using h.asymptotic d ha.full p
  | succ m ih =>
    rw [h.read_rec d ha]
    refine (((ih p).sub (ih _)).add ((ih p).sub (ih _))).congr fun k => ?_
    have t := test_batch ha.full m k
    have cont := c.continuous_gain d
    rw [batch_rec, cont.add ((t p).sub (t _)) ((t p).sub (t _)),
      cont.sub (t p) (t _), cont.sub (t p) (t _), mul_add, mul_sub, mul_sub]

theorem isolate {F : ℝ → ℝ} (hs : s ∈ 𝓝 (0 : Desk))
    (hf : ∀ t ∈ c.J, Sm F t)
    (off : ∀ t, c.X 0 t ∉ tsupport c.C → F t = 0)
    (neg : ∀ a : Desk → ℝ, Test a s → (∀ z, 0 ≤ a z) →
      (∫ t in c.J, a (c.locus t) * F t) ≤ 0) :
    F c.t₀ ≤ 0 := by
  by_contra! hp
  have good : ∀ᶠ z in 𝓝 (0 : Desk), ∀ t ∈ c.J, c.locus t = z → 0 ≤ F t := by
    refine c.compact.eventually_forall_of_forall_eventually fun t ht => ?_
    by_cases hx : c.X 0 t ∈ tsupport c.C
    · by_cases hz : c.locus t = 0
      · obtain rfl := (c.shape t ht hx).2 hz
        exact (continuousAt_snd.tendsto.eventually
          ((hf _ ht).cd.continuousAt.eventually (le_mem_nhds hp))).mono fun _ h _ => h
      have tend : Tendsto (fun z : Desk × ℝ => (c.locus z.2,z.1))
          (𝓝 (0,t)) (𝓝 (c.locus t,0)) :=
        ((h.sm_locus _ ht).cd.continuousAt.tendsto.comp
          (show ContinuousAt Prod.snd ((0:Desk),t) from continuousAt_snd)).prodMk_nhds continuousAt_fst
      have e : ∀ᶠ z : Desk × ℝ in 𝓝 (0,t), c.locus z.2 ≠ z.1 :=
        tend.eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hz)
      exact e.mono fun _ ne eq => (ne eq).elim
    · exact (continuousAt_snd.tendsto.eventually
        ((c.sm_X _ ht).right_var.cd.continuousAt.eventually
          ((isClosed_tsupport _).isOpen_compl.mem_nhds hx))).mono fun _ n _ =>
            (off _ n).ge
  obtain ⟨a,ha,he⟩ := exists_bump (inter_mem hs good)
  have b := ha.mul_left (fun _ => ha.sm)
  specialize neg _ (b.mono inter_subset_left) (fun _ => mul_self_nonneg _)
  let f t := (a * a) (c.locus t) * F t
  have sm t (ht : t ∈ c.J) : Sm f t :=
    ((h.sm_locus _ ht).into b.sm).mul (hf _ ht)
  have pos : 0 < f c.t₀ := by
    simpa only [f,locus,c.center,Pi.mul_apply,he.self_of_nhds,Pi.one_apply,one_mul]
  have i : IntegrableOn f c.J :=
    ContinuousOn.integrableOn_compact c.compact fun t ht =>
      (sm _ ht).cd.continuousAt.continuousWithinAt
  apply not_lt_of_ge neg
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ i).mpr ?_
  · refine (ae_restrict_mem c.compact.measurableSet).mono fun t ht => ?_
    change 0 ≤ (a * a) _ * _
    by_cases hz : (a*a) (c.locus t) = 0
    · rw [hz,zero_mul]
    exact mul_nonneg (mul_self_nonneg _) ((b.support (subset_tsupport _ hz)).2 _ ht rfl)
  · exact Measure.measure_pos_of_mem_nhds _ (inter_mem
      ((sm _ c.t_mem).cd.continuousAt.eventually (eventually_ne_nhds pos.ne')) c.mem)

/-- A one-sided bound off the axis forces inequalities on finite differences
at the center. -/
theorem forced (hu : Upper σ (c.gain d)) :
    ∃ m, ∀ p {w : ℝ}, |w| ≤ 1 →
      σ * (c.diffH d m 0 c.t₀ + w * c.diffH d m p c.t₀) ≤ 0 := by
  obtain ⟨m,s,hs,hb⟩ := batch_upper (c.continuous_gain d) hu
  refine ⟨m,fun p {w} hw => ?_⟩
  refine h.isolate (F := fun t => σ * (c.diffH d m 0 t + w * c.diffH d m p t)) hs
    (fun t ht => (Sm.const σ).mul ((h.sm_diff d m 0 t ht).add
      ((Sm.const w).mul (h.sm_diff d m p t ht)))) ?_ (fun a ha pos => ?_)
  · intro t ht
    simp [c.diff_off d m _ t ht]
  obtain ⟨R,hR⟩ := hb ha pos
  have lim := ((h.batch_tends d ha m 0).add ((h.batch_tends d ha m p).const_mul w)).const_mul σ
  have g := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).mul_const R
  rw [show (0:ℝ)^2 = 0 by norm_num, zero_mul] at g
  have e := le_of_tendsto_of_tendsto' lim g fun k => by
    convert mul_le_mul_of_nonneg_left (hR k p hw) (sq_nonneg k⁻¹) using 1
    rarith
  refine le_of_eq_of_le ?_ e
  unfold readH
  rw [← integral_const_mul w, ← integral_add (h.int_diff d ha m 0)
    ((h.int_diff d ha m p).const_mul w), ← integral_const_mul]
  exact setIntegral_congr_fun c.compact.measurableSet (fun _ _ => by rarith)

end Global

/-! ## Shape of the symbol at the center -/

section

variable {n : ℕ}

def cot (f : V n → V 2) (x : V n) : V 2 →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => dotDual.symm ((dotDual p).comp (fderiv ℝ f x))
      map_add' := fun _ _ => by rw [map_add,ContinuousLinearMap.add_comp,map_add]
      map_smul' := fun _ _ => by rw [map_smul,ContinuousLinearMap.smul_comp,map_smul]; rfl }

variable {f : V n → V 2} {x : V n}

theorem cot_dot (p v) :
    cot f x p ⬝ᵥ v = p ⬝ᵥ fderiv ℝ f x v :=
  DFunLike.congr_fun (dotDual.apply_symm_apply _) v

theorem cot_apply (p i) :
    cot f x p i = p ⬝ᵥ fderiv ℝ f x (Pi.single i 1) := by
  rw [← cot_dot,dotProduct_single,mul_one]

theorem pd_cot (hf : Sm f x) (p i) :
    pd i (fun y => p ⬝ᵥ f y) x = cot f x p i := by
  rw [cot_apply]
  exact DFunLike.congr_fun ((dotDual p).hasFDerivAt.comp x hf.diff.hasFDerivAt).fderiv _

theorem cot_inj (h : Function.Surjective (fderiv ℝ f x)) :
    Function.Injective (cot f x) := by
  intro p q e
  apply dotDual.injective
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨v,rfl⟩ := h w
  rw [dotDual_apply,dotDual_apply,← cot_dot,← cot_dot,e]

end

def centerX := c.X 0 c.t₀
def xi := cot (fun x => (c.Z x).2) c.centerX
def twist := cot (fun y => (c.Z (c.X y c.t₀)).2) 0
def Q (p : V 2) := c.xi p ⬝ᵥ ((c.l c.centerX).a *ᵥ c.xi p)
def charge := c.C c.centerX ⬝ᵥ c.D 0 c.t₀
def ratio (p : V 2) :=
  c.charge * (c.twist p 0 * c.twist p 1) * (c.Q p)⁻¹

theorem twist_surj : Function.Surjective c.twist :=
  LinearMap.surjective_of_injective (f := c.twist.toLinearMap) (cot_inj c.cross)

theorem psym_center (p) : psym c.l (c.pulse p) (c.X 0 c.t₀) = c.Q p := by
  have e : grad (c.pulse p) (c.X 0 c.t₀) = c.xi p :=
    funext (pd_cot (c.sm_Z _ c.x_mem).snd p)
  rw [psym,e]
  rfl

theorem Q_ne {p} (hp : p ≠ 0) : c.Q p ≠ 0 :=
  c.psym_center p ▸ (show psym c.l (c.pulse p) (c.X 0 c.t₀) ≠ 0 from c.elliptic _ c.x_mem p hp)

theorem recv_center (p) :
    c.ray.creaseX (c.pulse p) c.t₀ = c.twist p 0 * c.twist p 1 :=
  congrArg₂ (· * ·)
    (pd_cot ((c.sm_X _ c.t_mem).left_var.into (c.sm_Z _ c.x_mem).snd) p 0)
    (pd_cot ((c.sm_X _ c.t_mem).left_var.into (c.sm_Z _ c.x_mem).snd) p 1)

include c in
theorem send_center (p) :
    d.creased (front p) 0 = p 0 * p 1 := by
  have h : Sm (d.W 0) 0 := (d.sm (0,0)).right_var
  have f (v) : fderiv ℝ (fun q => (d.W 0 q).2) 0 v = -v :=
    (DFunLike.congr_fun h.diff.hasFDerivAt.snd.fderiv v).trans (d.center_deriv c.turn_center v)
  have e (i) : pd i (front p ∘ d.W 0) 0 = -p i := by
    refine (pd_cot h.snd p i).trans ?_
    rw [cot_apply, f, dotProduct_neg, dotProduct_single,mul_one]
  rw [Turner.creased,crease,e,e,neg_mul_neg]

theorem shape_symbol (p) :
    c.H d p c.t₀ = (p 0 * p 1) * c.ratio p := by
  rw [H_eq,locus,c.center,c.send_center d,c.recv_center,c.psym_center,ratio,charge,centerX]
  rarith

theorem ratio_deg {s : ℝ} (hs : s ≠ 0) (p : V 2) :
    c.ratio (s • p) = c.ratio p := by
  simp only [ratio,Q,map_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    Pi.smul_apply,smul_eq_mul,mul_inv]
  calc
    _ = ((s * s⁻¹) * (s * s⁻¹)) *
        (c.charge * (c.twist p 0 * c.twist p 1) *
          (c.xi p ⬝ᵥ ((c.l c.centerX).a *ᵥ c.xi p))⁻¹) := by rarith
    _ = _ := by rw [mul_inv_cancel₀ hs, mul_one,one_mul]

theorem sm_ratio {p} (hp : p ≠ 0) : Sm c.ratio p := by
  have x : Sm (fun q => c.xi q) p := sm_id.clm _
  have q : Sm c.Q p :=
    x.dot (x.clm (c.l c.centerX).a.mulVecLin.toContinuousLinearMap)
  have t i : Sm (fun q => c.twist q i) p :=
    (sm_id.clm c.twist).clm (ContinuousLinearMap.proj i)
  exact ((Sm.const c.charge).mul ((t 0).mul (t 1))).mul (q.inv (c.Q_ne hp))

@[simp] theorem step_zero : step 0 = 1 := by simp [step]
@[simp] theorem step_one : step 1 = 0 := by simp [step]
theorem step_ne : step ≠ 0 := fun h => one_ne_zero (step_zero.symm.trans (congrFun h 0))

theorem ratio_nonconstant (C : ℝ) : ¬ ∀ p ≠ 0, c.ratio p = C := by
  intro h
  obtain ⟨p,e⟩ := c.twist_surj step
  have hp : p ≠ 0 := by rintro rfl; rw [map_zero] at e; exact step_ne e.symm
  have hC : C = 0 := by rw [← h p hp,ratio,e]; simp
  obtain ⟨q,f⟩ := c.twist_surj 1
  have hq : q ≠ 0 := by rintro rfl; rw [map_zero] at f; exact zero_ne_one (congrFun f 0)
  have e := (h q hq).trans hC
  rw [ratio,f,Pi.one_apply,Pi.one_apply,one_mul,mul_one] at e
  exact mul_ne_zero (show c.charge ≠ 0 from c.couples) (inv_ne_zero (c.Q_ne hq)) e

theorem diff_first_zero (m : ℕ) {p : V 2} (hp : p 1 = 0) : c.diffH d m p c.t₀ = 0 := by
  induction m generalizing p with
  | zero => rw [diffH,shape_symbol,hp,mul_zero,zero_mul]
  | succ m ih =>
    simp only [diffH,ih hp,ih (p := p-step) (by simp [hp]), ih (p := p+step) (by simp [hp])]
    norm_num

theorem Global.diff_vanish {c : Contact I K r} (h : c.Global) (hu : Upper σ (c.gain d))
    (hσ : σ ≠ 0) :
    ∃ m, ∀ p, c.diffH d m p c.t₀ = 0 := by
  obtain ⟨m,hm⟩ := h.forced d hu
  refine ⟨m,fun p => ?_⟩
  have a := hm p (w := 1) (by simp)
  have b := hm p (w := -1) (by simp)
  rw [c.diff_first_zero d m (p := 0) rfl] at a b
  exact (mul_eq_zero.mp (show σ * c.diffH d m p c.t₀ = 0 by linarith)).resolve_left hσ

/-! ## Finite-difference rigidity -/

def second (f : ℝ → ℝ) (x) := (f x - f (x - 1)) + (f x - f (x + 1))

section

variable {f : ℝ → ℝ} {b : ℝ}

theorem periodic_limit (ht : Tendsto f atTop (𝓝 b))
    (hp : ∀ x, f (x+1) = f x) (x) : f x = b := by
  have e (n : ℕ) : f (x+n) = f x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← add_assoc,hp,ih]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (e n).symm)
    (ht.comp (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop))

theorem second_limit (ht : Tendsto f atTop (𝓝 b))
    (hz : ∀ x, second f x = 0) : ∀ x, f x = b := by
  have t := (ht.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub ht
  rw [sub_self] at t
  refine periodic_limit ht fun x => sub_eq_zero.mp (periodic_limit t ?_ x)
  intro y
  have h := hz (y+1)
  rw [second,add_sub_cancel_right] at h
  change f (y+1+1) - f (y+1) = f (y+1) - f y
  linarith

theorem tendsto_second (ht : Tendsto f atTop (𝓝 b)) :
    Tendsto (second f) atTop (𝓝 0) := by
  have g (j) := ht.comp (tendsto_atTop_add_const_right _ j tendsto_id)
  have t := (ht.sub (g (-1))).add (ht.sub (g 1))
  rw [sub_self,zero_add] at t
  unfold second
  simpa [Function.comp_def,sub_eq_add_neg] using t

variable {u : ℕ → ℝ → ℝ} {m : ℕ}

theorem second_decay (hu : ∀ n, second (u n) = u (n+1))
    (ht : Tendsto (u 0) atTop (𝓝 0)) (hz : ∀ x, u m x = 0) : ∀ x, u 0 x = 0 := by
  induction m generalizing u with
  | zero => exact hz
  | succ m ih =>
    have g := tendsto_second ht
    rw [hu] at g
    have h : ∀ x, u 1 x = 0 :=
      ih (u := fun n => u (n+1)) (fun n => hu (n+1)) g hz
    exact second_limit ht (by rwa [hu])

/-- If a high enough difference vanishes, an affine asymptote must be exact. -/
theorem second_asymptote {r : ℝ} (hu : ∀ n, second (u n) = u (n+1))
    (ht : Tendsto (fun x => u 0 x - x * r) atTop (𝓝 b)) (hz : ∀ x, u m x = 0) :
    ∀ x, u 0 x - x * r = b := by
  have e : second (fun x => u 0 x - x * r) = u 1 :=
    (show _ = second (u 0) by funext; unfold second; rarith).trans (hu 0)
  have g := tendsto_second ht
  rw [e] at g
  have v (x) : u (m+1) x = 0 := by rw [← hu]; simp [second,hz]
  apply second_limit ht
  rw [e]
  exact second_decay (u := fun n => u (n+1)) (fun n => hu (n+1)) g (m := m) v

end

theorem ratio_limit (p : V 2) :
    ∃ b, Tendsto (fun x : ℝ => x * (c.ratio (p + x • step) - c.ratio step)) atTop (𝓝 b) := by
  let f (x : ℝ) := c.ratio (x • p + step)
  have sf : Sm f 0 :=
    ((sm_id.smul (Sm.const p)).add (Sm.const step)).into (c.sm_ratio (by simpa using step_ne))
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_gt_atTop _).mono fun _ h => inv_ne_zero h.ne'⟩
  refine ⟨_, ((hasDerivAt_iff_tendsto_slope_zero.mp sf.diff.hasDerivAt).comp hi).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply,inv_inv,zero_add,smul_eq_mul,f,zero_smul]
  rw [← c.ratio_deg hx.ne' (_ + step),smul_add,smul_inv_smul₀ hx.ne']

theorem ratio_line {m} (hz : ∀ p, c.diffH d m p c.t₀ = 0)
    {p : V 2} (hp : p 0 = 0) (hn : p 1 ≠ 0) :
    ∀ x : ℝ, c.ratio (p + x • step) = c.ratio step := by
  let u (n : ℕ) (x : ℝ) := c.diffH d n (p + x • step) c.t₀
  have hu n : second (u n) = u (n+1) := by
    funext x
    simp only [u,diffH,second,sub_smul,add_smul,one_smul,← add_assoc,← add_sub_assoc]
  obtain ⟨b,t⟩ := c.ratio_limit p
  have e x :
      u 0 x - x * (p 1 * c.ratio step) =
        p 1 * (x * (c.ratio (p + x • step) - c.ratio step)) := by
    simp [u,diffH,c.shape_symbol d,hp]
    rarith
  have k := second_asymptote hu ((t.const_mul (p 1)).congr fun x => (e x).symm) (m := m)
    (fun _ => hz _)
  simp only [e] at k
  have g := k 0
  rw [zero_mul,mul_zero] at g
  have eq (x : ℝ) (hx : x ≠ 0) : c.ratio (p + x • step) = c.ratio step :=
    sub_eq_zero.mp (mul_eq_zero.mp ((mul_eq_zero.mp ((k x).trans g.symm)).resolve_left hn)
      |>.resolve_left hx)
  intro x
  obtain rfl | hx := eq_or_ne x 0
  · have v : p + (0:ℝ) • step ≠ 0 := by simpa using (show p ≠ 0 from fun h => hn (congrFun h 1))
    have w : Sm (fun x : ℝ => c.ratio (p + x • step)) 0 :=
      ((Sm.const p).add (sm_id.smul (Sm.const step))).into (c.sm_ratio v)
    exact tendsto_nhds_unique (l := 𝓝[≠] (0:ℝ))
      w.cd.continuousAt.continuousWithinAt
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x hx => (eq x hx).symm))
  · exact eq x hx

/-- Thus no finite difference (in our chosen direction) can vanish identically. -/
theorem diff_nonzero (m) : ¬ ∀ p, c.diffH d m p c.t₀ = 0 := by
  intro hz
  refine c.ratio_nonconstant (c.ratio step) fun p hp => ?_
  by_cases h : p 1 = 0
  · have e : p 0 • step = p := by funext i; fin_cases i <;> simp [h]
    have n : p 0 ≠ 0 := by
      intro g
      rw [g,zero_smul] at e
      exact hp e.symm
    simpa only [e] using c.ratio_deg n step
  have g := c.ratio_line d hz (p := p - p 0 • step) (by simp) (by simpa using h) (p 0)
  rwa [sub_add_cancel] at g

end Contact

/-- Contact gains of either sign. -/
theorem contact_signs : ContactSigns where
  signs c _ hU _ hσ M := by
    by_contra! h
    obtain ⟨d⟩ := Turner.nonempty c.sm_turn c.turn_zero
    obtain ⟨b,g⟩ := c.globalize
    have hu := b.upper_of d (Filter.eventually_of_mem hU h)
    obtain ⟨m,e⟩ := g.diff_vanish d hu hσ
    exact b.diff_nonzero d m e

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Distr.contact_signs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
