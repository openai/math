module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMOpticOsc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Billing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral

/-!
# Comparing phase flows

An elementary ODE estimate we use for many of the optical tests.
Compare a family of curves to a very smooth model by integrating
errors along their own central trajectory. Also compare oscillations
of the families (jets in the parameters). Allow a decreasing weight
on momentum variations, for approaching a strong pulse site.
See `Route.compare`, `Routes.compare`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Optic

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow

open Bichar Zoom Billing Ultra Filter Set Topology
open scoped FastInstances FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ}

@[elab_without_expected_type]
lemma Extensions.ContDiffAt.opticThen {k : WithTop ℕ∞} {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x)) :
    ContDiffAt ℝ k (fun y => g (f y)) x :=
  hg.comp _ hf

/-! ## FTC for oscillation jets -/

lemma cont_jnorm_slice {f : F → E → G} {t : F} {x : E}
    (hf : ContDiffAt ℝ k (Function.uncurry f) (t,x)) :
    ContinuousAt (fun s => jnorm k (f s) x) t := by
  induction k generalizing G with
  | zero =>
    simp only [jnorm_zero]
    exact (hf.continuousAt.comp (f := fun s => (s,x)) (continuousAt_id.prodMk continuousAt_const)).norm
  | succ k ih =>
    simp_rw [jnorm_succ']
    have h : ContinuousAt (fun s => ‖f s x‖) t :=
      (hf.continuousAt.comp (f := fun s => (s,x)) (continuousAt_id.prodMk continuousAt_const)).norm
    refine h.max (ih ?_)
    exact ContDiffAt.fderiv (f := fun p : F × E => f p.1)
      (hf.comp ((t,x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd (by simp)

lemma cont_osc_slice {f : F → E → G} {t : F} {x : E}
    (hf : ContDiffAt ℝ k (Function.uncurry f) (t,x)) :
    ContinuousAt (fun s => osc k (f s) x) t :=
  cont_jnorm_slice (f := fun s y => f s y - f s x)
    (hf.sub (hf.comp (t,x) (f := fun p => (p.1,x)) (contDiffAt_fst.prodMk contDiffAt_const)))

open Optic.Extensions

section FTC

open MeasureTheory

structure Evol (k : ℕ) (x : E) (f g : ℝ → E → G) (t : ℝ) : Prop where
  cd : ContDiffAt ℝ k (Function.uncurry f) (t,x)
  cd' : ContDiffAt ℝ k (Function.uncurry g) (t,x)
  diff : ∀ᶠ p in 𝓝 (t,x), HasDerivAt (fun u => f u p.2) (g p.1 p.2) p.1

variable {a b t : ℝ} {x : E} {f g : ℝ → E → G}

lemma Evol.slice (h : Evol k x f g t) : ContDiffAt ℝ k (f t) x :=
  h.cd.comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma Evol.sub {f₀ g₀ : ℝ → E → G} (h : Evol k x f g t) (h₀ : Evol k x f₀ g₀ t) :
    Evol k x (fun t y => f t y - f₀ t y) (fun t y => g t y - g₀ t y) t :=
  ⟨h.cd.sub h₀.cd, h.cd'.sub h₀.cd', h.diff.mp (h₀.diff.mono fun _ d₀ d => d.sub d₀)⟩

variable [CompleteSpace G]

lemma Evol.ftc (h : ∀ t ∈ uIcc a b, Evol k x f g t) :
    ∀ᶠ y in 𝓝 x, ∫ t in a..b, g t y = f b y - f a y := by
  have e : ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc a b,
      HasDerivAt (fun u => f u y) (g t y) t ∧ ContinuousAt (Function.uncurry g) (t,y) := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht => ?_
    exact (continuous_swap.tendsto (x,t)).eventually ((h t ht).diff.and
      (((h t ht).cd'.eventually (by simp)).mono fun _ h => h.continuousAt))
  filter_upwards [e] with y hy
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => (hy t ht).1)
    (ContinuousOn.intervalIntegrable fun t ht => ((hy t ht).2.comp (f := fun u => (u,y))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt)

lemma Evol.jnorm_ftc (h : ∀ t ∈ uIcc a b, Evol k x f g t) :
    jnorm k (fun y => f b y - f a y) x ≤ charge a b (fun t => jnorm k (g t) x) := by
  rw [← jnorm_congr (Evol.ftc h)]
  have e : jnorm k (fun y => ∫ t in a..b, g t y) x =
      jnorm k (fun y => ∫ t in uIcc a b, g t y) x := by
    rcases le_total a b with hl | hl
    · simp_rw [uIcc_of_le hl, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hl]
    · simp_rw [uIcc_of_ge hl, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_ge hl]
      exact jnorm_neg
  rw [e]
  refine jnorm_le_iff.mpr fun i hi => ?_
  rw [iteratedFDeriv_setIntegral_compact (f := fun y t => g t y) isCompact_uIcc (fun t ht =>
    ((h t ht).cd'.comp (x,t) (f := Prod.swap)
      (contDiffAt_snd.prodMk contDiffAt_fst)).of_le (by exact_mod_cast hi))]
  exact norm_integral_le_of_norm_le
    (ContinuousOn.integrableOn_Icc fun t ht => (cont_jnorm_slice (h t ht).cd').continuousWithinAt)
    (.of_forall fun _ => iteratedFDeriv_le_jnorm hi)

omit [CompleteSpace G] in
lemma Evol.center (h : Evol k x f g t) :
    Evol k x (fun t y => f t y - f t x) (fun t y => g t y - g t x) t := by
  have hj : ContDiffAt ℝ k (fun p : ℝ × E => (p.1,x)) (t,x) :=
    contDiffAt_fst.prodMk contDiffAt_const
  exact h.sub ⟨hj.opticThen h.cd,hj.opticThen h.cd',hj.continuousAt.eventually h.diff⟩

lemma Evol.estimate (h : ∀ t ∈ uIcc a b, Evol k x f g t) :
    osc k (f b) x ≤ osc k (f a) x + charge a b (fun t => osc k (g t) x) := by
  unfold osc
  have ha := (h a left_mem_uIcc).center.slice
  have hb := (h b right_mem_uIcc).center.slice
  have w := jnorm_add ha (show ContDiffAt ℝ k (_ - _) x from hb.sub ha)
  rw [add_sub_cancel] at w
  apply w.trans
  have d := Evol.jnorm_ftc (fun t ht => (h t ht).center)
  exact add_le_add le_rfl d

lemma Evol.runs (h : ∀ t ∈ uIcc a b, Evol k x f g t) :
    Runs a b (osc k (f a) x) (fun t => osc k (f t) x) (fun t => osc k (g t) x) :=
  ⟨⟨fun t ht => (cont_osc_slice (h t ht).cd).continuousWithinAt, fun _ _ => osc_nonneg ..⟩,
    ⟨fun t ht => (cont_osc_slice (h t ht).cd').continuousWithinAt, fun _ _ => osc_nonneg ..⟩,
    fun _ ht => estimate (fun s hs => h s (uIcc_subset_uIcc_left ht hs))⟩

end FTC

/-! ## Prices and weights -/

def price (w : ℝ) (z : Phase) : ℝ := ‖z.1‖ + w * ‖z.2‖

def fee (w : ℝ) (k : ℕ) (f : E → Phase) (x : E) : ℝ :=
  osc k (fun y => (f y).1) x + w * osc k (fun y => (f y).2) x

structure Down (a b : ℝ) (w : ℝ → ℝ) : Prop where
  cont : ContinuousOn w (uIcc a b)
  val : ∀ t ∈ uIcc a b, w t ∈ Ioc 0 1
  dec : ∀ t ∈ uIcc a b, ∀ s ∈ uIcc a t, w t ≤ w s

namespace Down

variable {a b : ℝ} {w : ℝ → ℝ}

lemma rate (hw : Down a b w) : Rate a b w :=
  ⟨hw.cont, fun t ht => (hw.val t ht).1.le⟩

lemma pair {h₁ h₂ f₁ f₂ : ℝ → ℝ} (hw : Down a b w)
    (h : Runs a b (h₁ a) h₁ f₁) (h' : Runs a b (h₂ a) h₂ f₂) :
    Runs a b (h₁ a + w a * h₂ a) (fun t => h₁ t + w t * h₂ t) (fun t => f₁ t + w t * f₂ t) := by
  have hr := hw.rate.mul h'.source
  refine ⟨h.state.add (hw.rate.mul h'.state), h.source.add hr, fun t ht => ?_⟩
  have rt := hr.part left_mem_uIcc ht
  rw [charge_add (h.first ht).source.cont rt.cont, add_add_add_comm]
  refine add_le_add (h.estimate t ht)
    ((mul_le_mul_of_nonneg_left (h'.estimate t ht) (hw.rate.nn t ht)).trans ?_)
  rw [mul_add, ← charge_mul]
  have sf := (h'.first ht).source
  exact add_le_add
    (mul_le_mul_of_nonneg_right (hw.dec t ht _ left_mem_uIcc) (h'.state.nn a left_mem_uIcc))
    (((Rate.const _ _ (hw.rate.nn t ht)).mul sf).mono rt fun s hs =>
      mul_le_mul_of_nonneg_right (hw.dec t ht s hs) (sf.nn s hs))

lemma runs_norm [CompleteSpace E] {f g : ℝ → E}
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (g t) t) (hg : ContinuousOn g (uIcc a b)) :
    Runs a b ‖f a‖ (fun t => ‖f t‖) (fun t => ‖g t‖) :=
  ⟨.norm fun t ht => (hf t ht).continuousAt.continuousWithinAt, .norm hg, fun t ht =>
    calc ‖f t‖
      _ ≤ ‖f a‖ + ‖f t - f a‖ := by simpa using norm_add_le (f a) (f t - f a)
      _ ≤ _ := add_le_add le_rfl (norm_sub_le_charge
        (fun s hs => hf s (uIcc_subset_uIcc_left ht hs)) (hg.mono (uIcc_subset_uIcc_left ht)))⟩

lemma rate_price {g : ℝ → Phase} (hw : Down a b w) (hg : ContinuousOn g (uIcc a b)) :
    Rate a b (fun t => price (w t) (g t)) :=
  (Rate.norm hg.fst).add (hw.rate.mul (.norm hg.snd))

lemma runs_price {f g : ℝ → Phase} (hw : Down a b w)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (g t) t) (hg : ContinuousOn g (uIcc a b)) :
    Runs a b (price (w a) (f a)) (fun t => price (w t) (f t)) (fun t => price (w t) (g t)) :=
  hw.pair (h₁ := fun t => ‖(f t).1‖) (h₂ := fun t => ‖(f t).2‖)
    (f₁ := fun t => ‖(g t).1‖) (f₂ := fun t => ‖(g t).2‖)
    (runs_norm (f := fun t => (f t).1) (fun t ht => (hf t ht).fst) hg.fst)
    (runs_norm (f := fun t => (f t).2) (fun t ht => (hf t ht).snd) hg.snd)

lemma runs_fee {f g : ℝ → E → Phase} {x : E} (hw : Down a b w)
    (h : ∀ t ∈ uIcc a b, Evol k x f g t) :
    Runs a b (fee (w a) k (f a) x)
      (fun t => fee (w t) k (f t) x) (fun t => fee (w t) k (g t) x) := by
  unfold fee
  refine hw.pair (h₁ := fun t => osc k (fun y => (f t y).1) x)
    (h₂ := fun t => osc k (fun y => (f t y).2) x)
    (f₁ := fun t => osc k (fun y => (g t y).1) x)
    (f₂ := fun t => osc k (fun y => (g t y).2) x)
    (Evol.runs (f := fun t y => (f t y).1) fun t ht => ?_)
    (Evol.runs (f := fun t y => (f t y).2) fun t ht => ?_)
  · exact ⟨(h t ht).cd.fst, (h t ht).cd'.fst, (h t ht).diff.mono fun _ h => h.fst⟩
  · exact ⟨(h t ht).cd.snd, (h t ht).cd'.snd, (h t ht).diff.mono fun _ h => h.snd⟩

end Down

variable {β : Budget} {A R w : Hy ℝ} {f g : Hy (E → Phase)} {x : Hy E}

lemma price_nn (hw : Ev (0 < w ∧ w ≤ 1)) (z : Hy Phase) : Ev (0 ≤ price w z) :=
  hw.mono fun h => add_nonneg (norm_nonneg _) (mul_nonneg h.1.le (norm_nonneg _))

lemma price_iff (hw : Ev (0 < w ∧ w ≤ 1)) {z : Hy Phase} :
    price w z ≲[β] A ↔ ‖z.1‖ ≲[β] A ∧ ‖z.2‖ ≲[β] A/w := by
  unfold price
  constructor
  · intro h; ugrow [h,hw]
  · rintro ⟨h,g⟩; ugrow [h,g,hw]

lemma price_le (hw : Ev (0 < w ∧ w ≤ 1)) (z : Hy Phase) :
    price w z ≲[β] ‖z‖ := by
  unfold price
  have e : Ev (‖z.1‖ ≤ ‖z‖ ∧ ‖z.2‖ ≤ ‖z‖) :=
    .of_forall ⟨le_max_left .., le_max_right ..⟩
  ugrow [hw,e]

lemma le_price (hw : Ev (0 < w ∧ w ≤ 1)) (z : Hy Phase) :
    ‖z‖ ≲[β] price w z / w := by
  unfold price
  have e : Ev (‖z‖ ≤ ‖z.1‖ + ‖z.2‖) :=
    .of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))
  ugrow [hw,e]

lemma price_split (hw : Ev (0 < w ∧ w ≤ 1)) (z z' z'' : Hy Phase) :
    price w (z-z'') ≲[β] price w (z-z') ∨ price w (z-z'') ≲[β] price w (z'-z'') := by
  have e : Ev (price w (z-z'') ≤ price w (z-z') + price w (z'-z'')) :=
    hw.mono fun h => by
      unfold price
      rw [add_add_add_comm, ←mul_add]
      exact add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _)
        (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) h.1.le)
  ugrow [price_nn hw (z-z''), e]

/-- Weighted oscillation bound; `w` positive in applications. -/
structure Fee (β : Budget) (k : ℕ) (A w : Hy ℝ) (f : Hy (E → Phase)) (x : Hy E) : Prop where
  fst : OJet β k A (fun y => (f y).1) x
  snd : OJet β k (A/w) (fun y => (f y).2) x

lemma fee_nn (hw : Ev (0 < w ∧ w ≤ 1)) (k : ℕ) (f : Hy (E → Phase)) (x : Hy E) :
    Ev (0 ≤ fee w k f x) :=
  hw.mono fun h => add_nonneg (osc_nonneg ..) (mul_nonneg h.1.le (osc_nonneg ..))

namespace Fee

lemma cd (h : Fee β k A w f x) : Ev (ContDiffAt ℝ k f x) :=
  filter_all _ => (¡(h.fst.cd)).prodMk ¡(h.snd.cd)

lemma cost (h : Fee β k A w f x) : fee w k f x ≲[β] A := by
  unfold fee
  ugrow [h.fst.cost,h.snd.cost]

lemma of_cost (hc : Ev (ContDiffAt ℝ k f x)) (hw : Ev (0 < w ∧ w ≤ 1))
    (h : fee w k f x ≲[β] A) : Fee β k A w f x := by
  have e : Ev (0 ≤ osc k (fun y => (f y).1) x ∧ 0 ≤ osc k (fun y => (f y).2) x) :=
    .of_forall ⟨osc_nonneg .., osc_nonneg ..⟩
  unfold fee at h
  exact ⟨⟨hc.mono (·.fst),by ugrow [h,e,hw]⟩,
    ⟨hc.mono (·.snd),by ugrow [h,e,hw]⟩⟩

lemma exact_cost (β : Budget) (hc : Ev (ContDiffAt ℝ k f x)) (hw : Ev (0 < w ∧ w ≤ 1)) :
    Fee β k (fee w k f x) w f x :=
  of_cost hc hw .rfl

lemma osc (h : Fee β k A w f x) (hw : Ev (0 < w ∧ w ≤ 1)) : OJet β k (A/w) f x :=
  (h.fst.mono (by ugrow [hw])).prodMk h.snd

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Optic.OJet.fee (h : OJet β k A f x) (hw : Ev (0 < w ∧ w ≤ 1)) :
    Fee β k A w f x :=
  ⟨h.fst,h.snd.mono (by ugrow [hw])⟩

lemma mono (h : Fee β k A w f x) (h' : A ≲[β] R) : Fee β k R w f x :=
  ⟨h.fst.mono h', h.snd.mono (by ugrow [h'])⟩

lemma add (hf : Fee β k A w f x) (hg : Fee β k A w g x) :
    Fee β k A w (fun y => f y + g y) x :=
  ⟨hf.fst.add hg.fst,hf.snd.add hg.snd⟩

lemma congr (hf : Fee β k A w f x) (h : Ev (g =ᶠ[𝓝 x] f)) : Fee β k A w g x :=
  ⟨hf.fst.congr (h.mono (·.fun_comp Prod.fst)),
    hf.snd.congr (h.mono (·.fun_comp Prod.snd))⟩

end Fee

lemma fee_split (hw : Ev (0 < w ∧ w ≤ 1)) {j : Hy (E → Phase)}
    (hf : Ev (ContDiffAt ℝ k (fun y => f y - g y) x))
    (hg : Ev (ContDiffAt ℝ k (fun y => g y - j y) x)) :
    fee w k (fun y => f y - j y) x ≲[β] fee w k (fun y => f y - g y) x ∨
    fee w k (fun y => f y - j y) x ≲[β] fee w k (fun y => g y - j y) x := by
  have h := Fee.exact_cost β hf hw
  have h' := Fee.exact_cost β hg hw
  by_cases e : fee w k (fun y => f y - g y) x ≲[β] fee w k (fun y => g y - j y) x
  · right; simpa using ((h.mono e).add h').cost
  · left; simpa using (h.add (h'.mono (by ugrow [e]))).cost

/-- Boost in phase at position scale `R` and momentum scale `R/w`. -/
def pad (R w : ℝ) (z v : Phase) : Phase :=
  (z.1 + R • v.1, z.2 + (R/w) • v.2)

lemma pad_zero (R w : ℝ) (z : Phase) : pad R w z 0 = z := by simp [pad]

lemma Fee.pad (z : Hy Phase) : Fee β k R w (pad R w z) 0 := by
  have h := OJet.id (E := Phase) (x := 0) (β := β) (k := k)
  constructor
  · exact (OJet.const z.1).add ((h.fst.const_smul (c := R) .rfl).mono (by ugrow []))
  · exact (OJet.const z.2).add ((h.snd.const_smul (c := R/w) .rfl).mono (by ugrow []))

@[elab_without_expected_type]
lemma Fee.plot {d : Hy (Phase → Phase)}
    (h : Fee β k R w f x) (hd : Fee β k A w (fun v => d (Optic.pad R w (f x) v)) 0)
    (hp : Ev (R ≠ 0 ∧ w ≠ 0)) :
    Fee β k A w (fun y => d (f y)) x := by
  let e : Hy (E → Phase) := fun y =>
    (R⁻¹ • ((f y).1 - (f x).1), (R/w)⁻¹ • ((f y).2 - (f x).2))
  have jet : OJet β k 1 e x :=
    (h.fst.relative_center.prodMk h.snd.relative_center).osc
  have eq : Ev (0 = e x) := by simp [e]; exact .of_forall rfl
  have j : Fee β k A w (fun y => d (Optic.pad R w (f x) (e y))) x :=
    ⟨jet.thenOsc (hd.fst.congr_point eq),jet.thenOsc (hd.snd.congr_point eq)⟩
  exact j.congr (hp.mono fun p => .of_forall fun _ => by
    simp only [Optic.pad,e,smul_inv_smul₀ p.1,smul_inv_smul₀ (div_ne_zero p.1 p.2),
      add_sub_cancel,Prod.mk.eta])

structure Weight (a b : Hy ℝ) (W : Hy (ℝ → ℝ)) : Prop where
  down : Ev (Down a b W)
  bill : Bill mac 1 a b (fun t => (W t)⁻¹)

variable {a b s t : Hy ℝ} {W : Hy (ℝ → ℝ)}

lemma mac_exp (h : A ≲[mac] 1) : Real.exp A ≲[mac] 1 :=
  let ⟨C,hC,h⟩ := mac.bound_one.mp h
  mac.bound_one.mpr ⟨Real.exp C,hC.map _, h.mono fun h => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans h)⟩

lemma mac_coeff {u : Hy (ℝ → ℝ)} (hb : mac ≤ β) (h : Bill mac 1 a b u) :
    Coeff mac β a b u :=
  ⟨h.rate, fun _ _ hC => (mac_exp (by ugrow [hC,h.bound])).mono hb⟩

namespace Weight

lemma val (hw : Weight a b W) (ht : Stop a b t) : Ev (0 < W t ∧ W t ≤ 1) :=
  filter_all _ => (¡(hw.down)).val _ ¡ht

lemma length (hw : Weight a b W) : b - a ≲[mac] 1 := by
  have h : Bill mac 1 a b (fun _ => 1) :=
    hw.bill.of_bound (.of_forall (.const _ _ zero_le_one)) fun _ ht => by ugrow [hw.val ht]
  have h' := h.bound
  simp only [charge_const,mul_one] at h'
  ugrow [h']

lemma coeff (hw : Weight a b W) (hb : mac ≤ β) :
    Coeff mac β a b (fun t => (W t)⁻¹) :=
  mac_coeff hb hw.bill

lemma const (hw : Ev (0 < w ∧ w ≤ 1)) (hl : b - a ≲[mac] w) :
    Weight a b (fun _ => w) :=
  ⟨hw.mono fun h => ⟨continuousOn_const, fun _ _ => h, fun _ _ _ _ => le_rfl⟩,
    .const (by ugrow [hw]) (by ugrow [hl,hw])⟩

lemma one (hl : b - a ≲[mac] 1) : Weight a b (fun _ => 1) :=
  .const (.of_forall ⟨one_pos,le_rfl⟩) hl

end Weight

/-- To show a bill is affordable; the consumer verifies that the proposed
rate is continuous nonnegative. -/
def Settles (β : Budget) (A a b : Hy ℝ) (u : Hy (ℝ → ℝ)) : Prop :=
  Ev (Rate a b u) → Bill β A a b u

lemma bill_zero : Bill β A a b (fun _ => 0) :=
  .const (.of_forall le_rfl) (by ugrow [])

lemma around {p : Hy (ℝ → Prop)}
    (h : ∀ t : Hy ℝ, Stop a b t → Ev (p t)) : Ev (∀ t ∈ uIcc a b, p t) :=
  ev_forall.mpr fun t => ev_imp.mpr (h t)

omit [NormedSpace ℝ E] in
lemma on_route {u : Hy (ℝ → E)}
    (h : ∀ t : Hy ℝ, Stop a b t → Ev (ContinuousAt u t)) :
    Ev (ContinuousOn u (uIcc a b)) := by
  unfold ContinuousOn
  exact around fun t ht => (h t ht).mono (·.continuousWithinAt)

/-! ## Routes and their comparison -/

abbrev Drift := ℝ → Phase → Phase

structure Route (a b : Hy ℝ) (D : Hy Drift) (z : Hy (ℝ → Phase)) : Prop where
  field {t : Hy ℝ} : Stop a b t → ∀ k : ℕ, Ev (ContDiffAt ℝ k (Function.uncurry D) (t,z t))
  diff {t : Hy ℝ} : Stop a b t → Ev (HasDerivAt z (D t (z t)) t)

structure Routes (a b : Hy ℝ) (D : Hy Drift) (Z : Hy (ℝ → E → Phase)) (x : Hy E) : Prop where
  field {t : Hy ℝ} : Stop a b t → ∀ k : ℕ, Ev (ContDiffAt ℝ k (Function.uncurry D) (t,Z t x))
  cd {t : Hy ℝ} : Stop a b t → ∀ k : ℕ, Ev (ContDiffAt ℝ k (Function.uncurry Z) (t,x))
  diff {t : Hy ℝ} : Stop a b t →
    Ev (∀ᶠ p in 𝓝 (t,x), HasDerivAt (fun u => Z u p.2) (D p.1 (Z p.1 p.2)) p.1)

variable {D D₀ : Hy Drift} {z z₀ : Hy (ℝ → Phase)} {Z Z₀ : Hy (ℝ → E → Phase)}

abbrev Easy (D : Hy Drift) (t : Hy ℝ) (p : Hy Phase) :=
  AllJetAt mac 1 (Function.uncurry D) (t,p)

def Bridge (D : Hy Drift) (t : Hy ℝ) (p q : Hy Phase) : Prop :=
  ∀ u : Hy Phase, Ev (u ∈ segment ℝ p q) → Easy D t u

lemma lip_bridge [CompleteSpace F] {f : Hy (E → F)} {y : Hy E}
    (h : ∀ u : Hy E, Ev (u ∈ segment ℝ x y) → AllJetAt β A f u) :
    ‖f x - f y‖ ≲[β] A * ‖x - y‖ :=
  (AllJetAt.comp_sub_centered (f := fun _ => x) (g := fun _ => y) (x := x)
    (.const .rfl) (AllOsc.const x).center (AllOsc.const y).center h).val

variable {p q : Hy Phase}

lemma Easy.slice (h : Easy D t p) : AllJetAt mac 1 (D t) p :=
  h.after ((AllOsc.const t).prodMk .id)

lemma Bridge.left (h : Bridge D t p q) : Easy D t p :=
  h _ (.of_forall (left_mem_segment ..))

lemma Bridge.right (h : Bridge D t p q) : Easy D t q :=
  h _ (.of_forall (right_mem_segment ..))

lemma Bridge.lip (h : Bridge D t p q) : ‖D t p - D t q‖ ≲[mac] ‖p-q‖ := by
  simpa only [one_mul] using lip_bridge fun _ hu => (h _ hu).slice

namespace Route

lemma cts (hz : Route a b D z) (ht : Stop a b t) : Ev (ContinuousAt z t) :=
  (hz.diff ht).mono (·.continuousAt)

lemma velocity (hz : Route a b D z) : Ev (ContinuousOn (fun t => D t (z t)) (uIcc a b)) :=
  on_route fun _ ht => filter_all _ =>
    (¡(hz.field ht 0)).continuousAt.comp (f := fun t => (t,z t))
      (continuousAt_id.prodMk ¡(hz.cts ht))

lemma derivs (hz : Route a b D z) : Ev (∀ t ∈ uIcc a b, HasDerivAt z (D t (z t)) t) :=
  around fun _ ht => hz.diff ht

/-- Zeroth-order comparison. -/
@[elab_without_expected_type]
lemma compare (hb : mac ≤ β) (hw : Weight a b W)
    (hz : Route a b D z) (hz₀ : Route a b D₀ z₀)
    (model : ∀ t : Hy ℝ, Stop a b t → Bridge D₀ t (z t) (z₀ t))
    (hi : price (W a) (z a - z₀ a) ≲[β] A)
    (error : Settles β A a b (fun t => price (W t) (D t (z t) - D₀ t (z t))))
    (ht : Stop a b t) :
    price (W t) (z t - z₀ t) ≲[β] A := by
  have cont : Ev (ContinuousOn (fun t => D₀ t (z t)) (uIcc a b)) :=
    on_route fun _ h => filter_all _ =>
      (¡(((model _ h).left 0).cd)).continuousAt.comp (f := fun t => (t,z t))
        (continuousAt_id.prodMk ¡(hz.cts h))
  have bill := error (filter_all _ => (¡(hw.down)).rate_price ((¡(hz.velocity)).sub ¡cont))
  have run : Ev (Runs a b (price (W a) (z a - z₀ a)) (fun t => price (W t) (z t - z₀ t))
      (fun t => price (W t) (D t (z t) - D₀ t (z₀ t)))) :=
    filter_all _ => (¡(hw.down)).runs_price (f := fun t => z t - z₀ t)
      (fun _ h => ((¡(hz.derivs)) _ h).sub ((¡(hz₀.derivs)) _ h))
      ((¡(hz.velocity)).sub ¡(hz₀.velocity))
  refine (gronwall_bound run hi (hw.coeff hb) bill ?_ ht : _)
  intro s hs
  have pos := hw.val hs
  rcases price_split (β := mac) pos (D s (z s)) (D₀ s (z s)) (D₀ s (z₀ s)) with h|h
  · exact .inr (h.mono hb)
  · exact .inl (h.trans ((price_le pos _).trans ((model s hs).lip.trans
      (by simpa only [div_eq_inv_mul] using le_price (β := mac) pos (z s - z₀ s)))))

end Route

namespace Routes

lemma route (hz : Routes a b D Z x) : Route a b D (fun t => Z t x) :=
  ⟨hz.field, fun ht => (hz.diff ht).mono fun d => d.self_of_nhds⟩

lemma slice (hz : Routes a b D Z x) (ht : Stop a b t) (k : ℕ) :
    Ev (ContDiffAt ℝ k (Z t) x) :=
  (hz.cd ht k).mono fun h => (contDiffAt_const.prodMk contDiffAt_id).opticThen h

lemma evol (hz : Routes a b D Z x) (ht : Stop a b t) (k : ℕ) :
    Ev (Evol k x Z (fun t y => D t (Z t y)) t) :=
  filter_all _ =>
    ⟨¡(hz.cd ht k), (contDiffAt_fst.prodMk ¡(hz.cd ht k)).opticThen ¡(hz.field ht k), ¡(hz.diff ht)⟩

@[elab_without_expected_type]
lemma plot {y : Hy F} {p : Hy (F → E)}
    (hz : Routes a b D Z x) (hp : ∀ k : ℕ, Ev (ContDiffAt ℝ k p y))
    (he : Ev (p y = x)) :
    Routes a b D (fun t w => Z t (p w)) y := by
  constructor
  · intro _ ht k
    filter_upwards [hz.field ht k,he] with i h e using by rwa [e]
  · intro t ht k
    filter_upwards [hz.cd ht k,hp k,he] with i h hp e
    rw [← e] at h
    have hc : ContDiffAt ℝ k (fun z => (z.1,p z.2)) (t,y) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.opticThen hp)
    exact hc.opticThen h
  · intro t ht
    filter_upwards [hz.diff ht,hp 0,he] with i h hp e
    rw [← e] at h
    have hc : ContDiffAt ℝ ↑(0 : ℕ) (fun z => (z.1,p z.2)) (t,y) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.opticThen hp)
    exact hc.continuousAt.eventually h

end Routes

private def shrink (x : E) (s : ℝ) (y : E) := x + s • (y-x)

private lemma shrink_x (x : E) (s : ℝ) : shrink x s x = x := by simp [shrink]

private lemma shrink_jet (s : Hy ℝ) : OJet mac k s (shrink x s) x := by
  have h := ((OJet.id (x := x) (k := k) (β := mac)).sub (.const x)).const_smul (c := s) .rfl
  exact (OJet.const x).add (h.mono (by ugrow []))

private lemma shrink_hit {x : E} {f : E → F} (hf : ContDiffAt ℝ k f x)
    (h : 1 ≤ osc k f x) :
    ∃ s ∈ Icc (0:ℝ) 1, osc k (fun y => f (shrink x s y)) x = 1 := by
  let g s := osc k (fun y => f (shrink x s y)) x
  have hc : ContinuousOn g (Icc 0 1) := by
    intro s _
    have j : ContDiffAt ℝ k (fun p => shrink x p.1 p.2) (s,x) := by unfold shrink; fun_prop
    exact (cont_osc_slice (f := fun s y => f (shrink x s y))
      (j.opticThen (by rwa [shrink_x]))).continuousWithinAt
  apply intermediate_value_Icc zero_le_one hc
  constructor
  · simp [g,osc,shrink,jnorm_const]
  · simpa [g,shrink]

lemma Easy.cost (h : Easy D t (f x)) (hf : OJet mac k 1 f x) :
    OJet mac k (osc k f x) (fun y => D t (f y)) x :=
  ((OJet.exact_cost mac hf.cd).chain (h.slice k).osc hf.cost).mono (by ugrow [])

namespace Routes

private lemma tiny (hz : Routes a b D Z x)
    (model : ∀ t : Hy ℝ, Stop a b t → Easy D t (Z t x))
    (hl : b-a ≲[mac] 1) (hi : OJet mac k A (Z a) x) (ha : A ≺[mac] 1)
    (ht : Stop a b t) :
    osc k (Z t) x ≲[mac] A := by
  have run := (around fun _ h => hz.evol h k).mono fun h => Evol.runs h
  refine (gronwall_bootstrap run hi.cost ((Weight.one hl).coeff le_rfl)
    bill_zero (.of_forall one_pos) ha ?_ ht : _)
  intro s hs h
  left
  have j : OJet mac k 1 (Z s) x := ⟨hz.slice hs k, by
    have n : Ev (0 ≤ osc k (Z s) x) := .of_forall (osc_nonneg ..)
    ugrow [h,n]⟩
  simpa only [inv_one,one_mul] using ((model s hs).cost j).cost

/-- Oscillation propagates with macro cost along a smooth model.
To avoid bootstrapping at large jets, rescale in the parameters. -/
@[elab_without_expected_type]
lemma easy (hz : Routes a b D Z x)
    (model : ∀ t : Hy ℝ, Stop a b t → Easy D t (Z t x))
    (hl : b-a ≲[mac] 1) (hi : OJet mac k 1 (Z a) x)
    (ht : Stop a b t) :
    OJet mac k 1 (Z t) x := by
  have cd := hz.slice ht k
  refine ⟨cd, ?_⟩
  by_contra bad
  have nn : Ev (0 ≤ osc k (Z t) x) := .of_forall (osc_nonneg ..)
  have large : Ev (1 ≤ osc k (Z t) x) := by ugrow [bad, nn]
  obtain ⟨s,hit⟩ := ev_exists.mp ((cd.and large).mono fun h => shrink_hit h.1 h.2)
  have hs : Ev (0 ≤ s ∧ s ≤ 1) := hit.left
  have eq := hit.right
  have center (v : Hy ℝ) : Ev (x = shrink x v x) := .of_forall (shrink_x x v).symm
  have hz' := hz.plot (fun _ => (shrink_jet s).cd) ((center s).mono Eq.symm)
  have big : 1 ≲[mac] s := by
    by_contra small
    have h' := hz'.tiny (by simp only [shrink_x]; exact model) hl
      (((shrink_jet s).chain (hi.congr_point (center s)) (by ugrow [hs])).mono
        (by ugrow [])) small ht
    exact small (by ugrow [eq,h'])
  have ne : Ev (s ≠ 0) := by ugrow [big]
  have j : OJet mac k 1 (fun y => Z t (shrink x s y)) x :=
    ⟨hz'.slice ht k, by ugrow [eq]⟩
  have back : OJet mac k 1 (Z t) x := by
    refine (((shrink_jet s⁻¹).mono (by ugrow [big])).thenOsc
      (j.congr_point (center _))).congr ?_
    exact ne.mono fun h => .of_forall fun _ => by
      simp [shrink,smul_inv_smul₀ h]
  exact bad back.cost

@[elab_without_expected_type]
lemma easy_fee (hb : mac ≤ β) (hw : Weight a b W)
    (hz : Routes a b D Z x)
    (model : ∀ t : Hy ℝ, Stop a b t → Easy D t (Z t x))
    (hi : OJet mac k 1 (Z a) x) (hi' : Fee β k A (W a) (Z a) x)
    (ht : Stop a b t) :
    Fee β k A (W t) (Z t) x := by
  have run := (hw.down.and (around fun _ h => hz.evol h k)).mono fun h => h.1.runs_fee h.2
  refine Fee.of_cost (hz.slice ht _) (hw.val ht)
    (gronwall_bound run hi'.cost (hw.coeff hb) bill_zero ?_ ht : _)
  intro s hs
  left
  have j := hz.easy model hw.length hi hs
  have pos := hw.val hs
  exact (((model s hs).cost j).fee pos).cost.trans
    (((Fee.exact_cost mac j.cd pos).osc pos).cost.trans (by ugrow []))

end Routes

/-- Fee rate of a drift error along a curve, testing with boosted
increments at its state. -/
def tariff (k : ℕ) (R : ℝ) (W : ℝ → ℝ) (H : Drift) (z : ℝ → Phase) (t : ℝ) : ℝ :=
  fee (W t) k (fun v => H t (pad R (W t) (z t) v)) 0

lemma cd_pad {H : Drift} {p : ℝ × ℝ × Phase}
    (h : ContDiffAt ℝ k (Function.uncurry H) (p.1,p.2.2)) (hw : p.2.1 ≠ 0) (R : ℝ) :
    ContDiffAt ℝ k (fun q : (ℝ × ℝ × Phase) × Phase =>
      H q.1.1 (pad R q.1.2.1 q.1.2.2 q.2)) (p,0) := by
  have j : ContDiffAt ℝ k (fun q : (ℝ × ℝ × Phase) × Phase =>
      (q.1.1,pad R q.1.2.1 q.1.2.2 q.2)) (p,0) := by
    unfold pad; fun_prop (disch := exact hw)
  exact j.opticThen (g := Function.uncurry H) (by rwa [pad_zero])

lemma rate_tariff {a b : ℝ} {W : ℝ → ℝ} {z : ℝ → Phase} {H : Drift}
    (hw : Down a b W) (hz : ContinuousOn z (uIcc a b))
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ k (Function.uncurry H) (t,z t)) (R : ℝ) :
    Rate a b (tariff k R W H z) := by
  unfold tariff fee
  refine ⟨fun t ht => ?_, fun t ht =>
    add_nonneg (osc_nonneg ..) (mul_nonneg (hw.val t ht).1.le (osc_nonneg ..))⟩
  let f (p : ℝ × ℝ × Phase) v := H p.1 (pad R p.2.1 p.2.2 v)
  have j := cd_pad (p := (t,W t,z t)) (h t ht) (hw.val t ht).1.ne' R
  have c : ContinuousAt (fun p => fee p.2.1 k (f p) 0) (t,W t,z t) :=
    (cont_osc_slice (f := fun p v => (f p v).1) j.fst).add
      (continuousAt_snd.fst.mul (cont_osc_slice (f := fun p v => (f p v).2) j.snd))
  have hc : Tendsto (fun s => (s,W s,z s)) (𝓝[uIcc a b] t) (𝓝 (t,W t,z t)) :=
    continuousWithinAt_id.prodMk ((hw.cont t ht).prodMk (hz t ht))
  exact (c.tendsto.comp hc : _)

variable {c : Hy ℝ} {H : Hy Drift}

@[elab_without_expected_type]
lemma tariff_plot (h : Ev (ContDiffAt ℝ k (Function.uncurry H) (t,f x)))
    (hw : Ev (0 < w ∧ w ≤ 1)) (hf : Fee β k R w f x)
    (hp : Ev (0 < R)) :
    Fee β k (fee w k (fun v => H t (pad R w (f x) v)) 0) w (fun y => H t (f y)) x := by
  refine hf.plot (Fee.exact_cost β ?_ hw) (by ugrow [hp,hw])
  filter_upwards [h,hw] with i h hw
  have j := cd_pad (p := (t,w,f x)) h hw.1.ne' R
  exact j.comp 0 (contDiffAt_const.prodMk contDiffAt_id)

private lemma model_split
    (hw : Ev (0 < w ∧ w ≤ 1))
    (hm : Bridge D₀ t (f x) (g x))
    (hf : OJet mac k 1 f x) (hg : OJet mac k 1 g x) :
    fee w k (fun y => D₀ t (f y) - D₀ t (g y)) x ≲[mac]
      w⁻¹ * fee w k (fun y => f y - g y) x ∨
    fee w k (fun y => D₀ t (f y) - D₀ t (g y)) x ≲[mac]
      osc k g x * ‖f x - g x‖ := by
  have cmp := osc_diff hf hg (fun _ h => ((hm _ h).slice _).osc)
  have cd := ((hm.left.cost hf).mono hf.cost).sub ((hm.right.cost hg).mono hg.cost)
  have cmp' := (((OJet.exact_cost mac cd.cd).fee hw).cost).trans cmp
  have back := ((Fee.exact_cost mac (hf.sub hg).cd hw).osc hw).cost
  ugrow [cmp',back]

private lemma pay_fee
    (hb : mac ≤ β) (hw : Ev (0 < w ∧ w ≤ 1))
    (hp : Ev (0 < R ∧ 0 < c)) (hc : c ≺[β] 1) (hscale : R ≲[β] w)
    (hf : Ev (ContDiffAt ℝ k f x))
    (hg : OJet mac k 1 g x) (hg' : Fee β k R w g x)
    (hm : Bridge D₀ t (f x) (g x))
    (hd : Ev (ContDiffAt ℝ k (Function.uncurry (D-D₀)) (t,f x)))
    (hclos : ‖f x - g x‖ ≲[β] c)
    (cap : Ev (fee w k (fun y => f y - g y) x ≤ R * Real.sqrt c)) :
    fee w k (fun y => D t (f y) - D₀ t (g y)) x ≲[mac]
      w⁻¹ * fee w k (fun y => f y - g y) x ∨
    fee w k (fun y => D t (f y) - D₀ t (g y)) x ≲[β]
      (fee w k (fun v => (D-D₀) t (pad R w (f x) v)) 0 + (R*c)*w⁻¹) := by
  have cd : Ev (ContDiffAt ℝ k (fun y => f y - g y) x) :=
    filter_all _ => (¡hf).sub ¡(hg.cd)
  have nn := fee_nn hw k (fun y => f y - g y) x
  have j : OJet mac k 1 f x := by
    have h : OJet mac k 1 (fun y => f y - g y) x :=
      ((Fee.exact_cost mac cd hw).osc hw).mono (by ugrow [cap,nn,hscale,hp,hc,hb])
    simpa using h.add hg
  have j' : Fee β k R w f x := by
    have h : Fee β k R w (fun y => f y - g y) x := .of_cost cd hw (by ugrow [cap,nn,hc])
    simpa using h.add hg'
  have left : Fee β k _ w (fun y => D t (f y) - D₀ t (f y)) x :=
    tariff_plot hd hw j' hp.left
  have right := ((hm.left.cost j).mono j.cost).sub ((hm.right.cost hg).mono hg.cost)
  have nn' := fee_nn hw k (fun v => (D-D₀) t (pad R w (f x) v)) 0
  rcases fee_split (β := mac) hw left.cd right.cd with hl|hr
  · exact .inr ((hl.mono hb).trans (left.cost.trans (by ugrow [nn',hp,hw])))
  rcases model_split hw hm j hg with h|h
  · exact .inl (hr.trans h)
  · right
    exact ((hr.trans h).mono hb).trans (by ugrow [(hg'.osc hw).cost,hclos,nn',hp,hw])

/-- Propagation of the weighted oscillation bound on the difference.
`R` is a position variation scale and `c` the desired relative accuracy. The
input error hypothesis integrates fees testing the drift difference at
boosts of scale `(R,R/W)`. We require separately an unweighted C⁰ comparison
to accuracy `c` (not `R*c`). -/
@[elab_without_expected_type]
lemma Routes.compare
    (hb : mac ≤ β) (hw : Weight a b W)
    (hp : Ev (0 < R ∧ 0 < c)) (hc : c ≺[β] 1)
    (hscale : ∀ t : Hy ℝ, Stop a b t → R ≲[β] W t)
    (hz : Routes a b D Z x) (hz₀ : Routes a b D₀ Z₀ x)
    (model : ∀ t : Hy ℝ, Stop a b t → Bridge D₀ t (Z t x) (Z₀ t x))
    (close : ∀ t : Hy ℝ, Stop a b t → ‖Z t x - Z₀ t x‖ ≲[β] c)
    (hi : OJet mac k 1 (Z₀ a) x)
    (hi' : Fee β k R (W a) (Z₀ a) x)
    (hi_diff : Fee β k (R*c) (W a) (fun y => Z a y - Z₀ a y) x)
    (error : Settles β (R*c) a b (tariff k R W (D-D₀) (fun t => Z t x)))
    (ht : Stop a b t) :
    Fee β k (R*c) (W t) (fun y => Z t y - Z₀ t y) x := by
  have hd (s : Hy ℝ) (hs : Stop a b s) :
      Ev (ContDiffAt ℝ k (Function.uncurry (D-D₀)) (s,Z s x)) :=
    filter_all _ => (¡(hz.field hs k)).sub ¡(((model s hs).left k).cd)
  have bill := error (filter_all _ => rate_tariff ¡(hw.down)
    ¡(on_route fun _ hs => hz.route.cts hs) ¡(around hd) R)
  have both := bill.add (((hw.bill.mono_budget hb).mul (x := R*c) (by ugrow [hp])).mono (by ugrow []))
  have diff (s : Hy ℝ) (hs : Stop a b s) :
      Ev (Evol k x (fun t y => Z t y - Z₀ t y)
        (fun t y => D t (Z t y) - D₀ t (Z₀ t y)) s) :=
    filter_all _ => (¡(hz.evol hs k)).sub ¡(hz₀.evol hs k)
  have run := (hw.down.and (around diff)).mono fun h => h.1.runs_fee h.2
  refine Fee.of_cost ((diff t ht).mono (·.slice)) (hw.val ht)
    (gronwall_bootstrap (M := R * Real.sqrt c) run hi_diff.cost (hw.coeff hb) both
      (by ugrow [hp]) (by ugrow [hp,hc]) ?_ ht : _)
  intro s hs cap
  exact (pay_fee hb (hw.val hs) hp hc (hscale s hs) (hz.slice hs k)
    (hz₀.easy (fun _ h => (model _ h).right) hw.length hi hs)
    (hz₀.easy_fee hb hw (fun _ h => (model _ h).right) hi hi' hs)
    (model s hs) (hd s hs) (close s hs) cap : _)

/-! ## Unweighted versions -/

lemma light_one : Ev (0 < (1:ℝ) ∧ (1:ℝ) ≤ 1) := .of_forall ⟨one_pos,le_rfl⟩

lemma price_one : price 1 p ≲[β] A ↔ ‖p‖ ≲[β] A := by
  constructor
  · intro h
    apply (le_price light_one p).trans
    simpa only [div_one]
  · exact (price_le light_one p).trans

lemma fee_one : Fee β k A 1 f x ↔ OJet β k A f x :=
  ⟨fun h => by simpa only [div_one] using h.osc light_one, fun h => h.fee light_one⟩

@[elab_without_expected_type]
lemma Route.unweighted
    (hb : mac ≤ β) (hl : b-a ≲[mac] 1)
    (hz : Route a b D z) (hz₀ : Route a b D₀ z₀)
    (model : ∀ t : Hy ℝ, Stop a b t → Bridge D₀ t (z t) (z₀ t))
    (hi : ‖z a - z₀ a‖ ≲[β] A)
    (error : Settles β A a b (fun t => price 1 (D t (z t) - D₀ t (z t))))
    (ht : Stop a b t) :
    ‖z t - z₀ t‖ ≲[β] A :=
  price_one.mp (hz.compare hb (.one hl) hz₀ model (price_one.mpr hi) error ht)

@[elab_without_expected_type]
lemma Routes.unweighted
    (hb : mac ≤ β) (hl : b-a ≲[mac] 1)
    (hp : Ev (0 < R ∧ 0 < c)) (hR : R ≺[β] 1) (hc : c ≺[β] 1)
    (hz : Routes a b D Z x) (hz₀ : Routes a b D₀ Z₀ x)
    (model : ∀ t : Hy ℝ, Stop a b t → Bridge D₀ t (Z t x) (Z₀ t x))
    (close : ∀ t : Hy ℝ, Stop a b t → ‖Z t x - Z₀ t x‖ ≲[β] c)
    (hi : OJet β k R (Z₀ a) x)
    (hi_diff : OJet β k (R*c) (fun y => Z a y - Z₀ a y) x)
    (error : Settles β (R*c) a b (tariff k R (fun _ => 1) (D-D₀) (fun t => Z t x)))
    (ht : Stop a b t) :
    OJet β k (R*c) (fun y => Z t y - Z₀ t y) x :=
  fee_one.mp (hz.compare hb (.one hl) hp hc (fun _ _ => by ugrow [hR]) hz₀ model close
    ⟨hi.cd, by ugrow [hb,hR,hi.cost]⟩ (fee_one.mpr hi) (fee_one.mpr hi_diff) error ht)

lemma tariff_one (h : OJet β k A (probe R (H t) (z t)) 0) :
    tariff k R (fun _ => 1) H z t ≲[β] A := by
  unfold tariff pad
  simp only [div_one]
  exact (fee_one.mpr h).cost

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Optic
