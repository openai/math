module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI.FifthPurifyEnergyDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI.Balance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom -- internal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Spacetime FBI energy identity in powers

For a system with scalar real principal part (divergence form).
Multiplier A is real symmetric, not necessarily positive.
This ingredient of purification is used on short backwards-reachable
sets in phase space. We state the consequence that exploits the
structure of energy errors: to any accuracy the errors are localized
to the multiplier region and estimated by its weight.

* Result: `Energy.balance` below; assumptions.
In particular
  `Quality.source/target` are two ways of evaluating `expansion`:
  a source integral (testing Pu against u), versus the energy form
  on windowed u at each phase point. We compare these via `Rel` below.
* Main estimate: `rel_jet`. This uses the diagonalization of an
  amplitude of given `Order` via `reduce`. For each application,
  `lower_ord` improves the order of the remaining amplitude. After
  enough steps, we pay even for a `crude` bound on the whole remaining
  integral, not caring about pointwise weights.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI

set_option autoImplicit false
open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

variable {d : ℕ} {ι : Type}

-- begin internal

namespace Balance
open scoped Dominance Est Price
open scoped Accelerate FastAdditive
open scoped ComplexConjugate EstAuto SymbolEst.Linear
open Complex (I)

/-! ## Weighted amplitude calculus -/

section
variable {E ι' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι'] [Fintype ι']

lemma mean_sym {f : ℋ (E → ℂ)} {p : ℋ (E × E)} {s : ℋ ℝ} {k : Scale} {γ : ℝ} (i : ι')
    (h : ∀ t : ℋ ℝ,
      k.g.Sym ⊤ f (p.1 + t • (p.2-p.1)) (fun _ => k.val ^ γ) s) :
    k.g.Sym ⊤ (mean i f) p (fun _ => k.val ^ γ) (s * k.val ^ γ) := by
  have hd (t : ℋ ℝ) := (h t).pd i (l := ⊤) le_top
  refine (Gauge.sym_intervalIntegral (r := s * k.val ^ γ)
    (f := fun p : E × E => fun t => pd i f (p.1 + t • (p.2-p.1)))
    ?_ ?_).mono ?_
  · intro t _ n _
    evt [(hd t).uc n le_top] with h
    unfold CAt Function.uncurry
    exact h.comp (p, t) (f := fun w : (E × E) × ℝ => w.1.1 + w.2 • (w.1.2-w.1.1)) (by fun_prop)
  · intro t ht
    have : k.g.Dom t 1 := by
      simp only [Set.uIcc_of_le zero_le_one, Set.mem_Icc, Ev.and_iff] at ht
      dominance
    refine (hd t).comp (x := p) (f := fun p : E × E => p.1 + t • (p.2-p.1)) ?_
    est
  · dominance

end

variable {e : Energy d ι}

def wt (e : Energy d ι) : ℋ (Phase d → ℝ) :=
  e.ball.indicator e.weight

lemma wt_in {z : ℋ (Phase d)} (hz : Ev (z ∈ e.ball)) : Ev (wt e z = e.weight z) := by
  evt [hz]; exact Set.indicator_of_mem hz _

lemma wt_out {z : ℋ (Phase d)} (hz : Ev (z ∉ e.ball)) : Ev (wt e z = 0) := by
  evt [hz]; exact Set.indicator_of_notMem hz _

/-- The weighted symbol class. Using weight truncated to the phase ball also
encodes support. -/
def Order (e : Energy d ι) (b : ℝ) (C : ℋ (Amp d)) : Prop :=
  ∀ w : ℋ (W d), e.K.g.Sym ⊤ C w (fun _ => e.K.val ^ e.γ) (e.K.val ^ b * wt e w.1)

lemma cd_of_uc {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)}
    (h : ∀ x : ℋ E, UCAt ⊤ f x) (n : ℕ) :
    Ev (ContDiff ℝ n f) := by
  simp only [contDiff_iff_contDiffAt, Ev.forall_iff]
  intro x
  simpa [CAt] using h x n le_top

namespace Order
variable {b : ℝ} {C : ℋ (Amp d)} (h : Order e b C)
include h

lemma mono {a : ℝ} (ha : b ≤ a) : Order e a C :=
  fun w => (h w).mono (by dominance)

lemma support : Ev (∀ w : W d, w.1 ∉ e.ball → C w = 0) := by
  refine Ev.forall_iff.mpr fun w => Ev.imp_iff.mpr fun hw => ?_
  dominance only [(h w).val, wt_out hw]

lemma nice (n : ℕ) : Ev (Nice n C) := by
  evt [cd_of_uc (fun w => (h w).uc) n, h.support] with hc hs
  exact ⟨hc, e.ball, isCompact_closedBall .., fun w hw => of_not_not fun hn => hw (hs w hn)⟩

lemma add {B : ℋ (Amp d)} (h' : Order e b B) : Order e b (C+B) :=
  fun w => (h w).add (h' w)

lemma phase (i : Id2 d) : Order e (b+e.γ) (phaseL i C) := by
  intro w
  cases i <;> dsimp only [phaseL] <;> est [h w]

lemma raise (i : Slot d) :
    Order e (b+e.γ) (raiseL i C) ∧ Order e (b+e.γ) (raiseR i C) := by
  cases i with
  | none => exact ⟨fun _ => .zero, fun _ => .zero⟩
  | some i =>
    have hp i w := h.phase i w
    constructor <;> intro w <;> dsimp only [raiseL, raiseR] <;> est [h w]

lemma slope_ord (i : Id2 d) : Order e (b+e.γ) (slope C i) := by
  intro w
  have hm := mean_sym (f := C) (p := (diag w.1, w)) (s := e.K.val ^ b * wt e w.1)
    (k := e.K) (γ := e.γ) (.inr i)
    (fun t => by simpa [diag] using h (diag w.1 + t • (w-diag w.1)))
  refine (hm.comp (x := w) (f := fun w => (diag w.1, w))
    (c := fun _ => e.K.val ^ e.γ) ?_).mono ?_
  · unfold diag
    est
  · dominance

variable [Fintype ι] (H : e.Sound)
include H

lemma scaled : Order e (b-(3*e.γ + 0.013)) ((e.r : ℂ)⁻¹ • C) := by
  intro w
  est [h w, H.lo]

/-- In `reduce`: pay for two derivatives, recover factor 1/r. -/
lemma lower_ord : Order e (b-e.γ-0.013) (lower e.r C) := by
  have g : Order e (b+e.γ+e.γ) (-(∑ i, phaseL i (slope C i))) := by
    intro w
    apply Gauge.Sym.neg
    simp only [Finset.sum_fn]
    exact Gauge.Sym.sum _ fun i _ => (h.slope_ord i).phase i w
  exact (g.scaled H).mono (by price)

lemma frequency (i : Slot d) : Order e (b+0.0001) (freqAmp i * C) := by
  intro w
  by_cases hw : Ev (w.1 ∈ e.ball)
  · have hk : e.K.g.Sym ⊤ (fun w : W d => w.1.2) w
        (fun _ => e.K.val ^ e.γ) (e.K.val ^ (0.0001 : ℝ)) := by
      refine Gauge.Drift.sym ?_ (Gauge.Dom.of_le ?_)
      · est [H.gap]
      · evt [hw]
        simp only [Energy.ball, Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, max_le_iff] at hw
        exact hw.2.trans (le_abs_self _)
    cases i <;> unfold freqAmp <;> dsimp [freq] <;> est [h w]
  · rw [← Ev.not_iff] at hw
    refine Gauge.Sym.zero.congr ?_
    evt [hw, h.support] with hx hs
    filter_upwards [(Metric.isClosed_closedBall.preimage continuous_fst).isOpen_compl.mem_nhds
      (show w ∈ (Prod.fst ⁻¹' e.ball)ᶜ from hx)] with y hy
    exact mul_eq_zero_of_right _ (hs y hy)

end Order

/-! ### The amplitudes in the commutator -/

variable [Fintype ι]

variable (H : e.Sound)
include H

lemma sym_A (α β : ι) (z : ℋ (Phase d)) :
    e.K.g.Sym ⊤ (entry e.A α β) z (fun _ => e.K.val ^ e.γ)
      (e.K.val ^ (0.0005 : ℝ) * wt e z) := by
  by_cases hz : Ev (z ∈ e.ball)
  · exact ((H.A z).clm (entryL α β)).mono (by dominance only [wt_in hz])
  · rw [← Ev.not_iff] at hz
    refine Gauge.Sym.zero.congr ?_
    evt [hz, H.support] with hz hs
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
      (show z ∈ e.ballᶜ from hz)] with y hy
    have : e.A y = 0 := of_not_not fun hn => hy (hs hn)
    simp [entry, this]

lemma sym_a (i j : Slot d) (x : ℋ (X d)) :
    e.K.g.Sym ⊤ (coeA e.P i j) x (fun _ => e.K.val ^ (0.004 : ℝ))
      (e.K.val ^ (0.0005 : ℝ)) :=
  (H.a i j x).clm Complex.ofRealCLM

/-- The three amplitudes from `comm`, used in `princ`. -/
lemma ord_princ (α β : ι) (i j : Slot d) :
    let A : ℋ (Phase d → ℂ) := entry e.A α β
    let a : ℋ (Field d) := coeA e.P i j
    Order e (e.γ + 0.005) (pair (dx i A) (a ∘ Prod.snd)) ∧
    (∀ k, Order e (e.γ + 0.005) (pair (-pd (.inr k) A) (mean k a))) ∧
    Order e (e.γ + 0.005) (pair (dx j A) (a ∘ Prod.fst)) := by
  dsimp only
  have hA := sym_A H α β
  have ha := sym_a H i j
  have hx (k : Slot d) (z : ℋ (Phase d)) :
      e.K.g.Sym ⊤ (dx k (entry e.A α β)) z (fun _ => e.K.val ^ e.γ)
        (e.K.val ^ (e.γ + 0.0005) * wt e z) := by
    cases k with
    | none => exact .zero
    | some k =>
      change e.K.g.Sym _ (pd (.inl k) (entry e.A α β)) _ _ _
      est
  have hm k (y : ℋ (Y d)) := mean_sym (p := y) k (fun _ => ha _)
  refine ⟨fun w => ?_, fun k w => ?_, fun w => ?_⟩
  all_goals
    unfold pair
    dsimp only [Function.comp_apply]
    est [H.gap]

lemma ord_low (α β γ : ι) {B : ℋ (X d → Matrix ι ι ℝ)} {q r : ℝ}
    (h : ∀ x : ℋ (X d), e.K.g.Sym ⊤ B x (fun _ => e.K.val ^ (0.004 : ℝ)) (e.K.val ^ q))
    (hq : q + 0.0005 ≤ r) :
    Order e r (pair (entry e.A α β) (entry B β γ ∘ Prod.snd)) := by
  intro w
  have hb (x : ℋ (X d)) : e.K.g.Sym ⊤ (entry B β γ) x _ _ := (h x).clm (entryL β γ)
  unfold pair Function.comp
  est [sym_A H α β, H.gap]

lemma qual : Ev (Quality e.r e.P e.A e.u) := by
  have ha : Ev (∀ i j, ContDiff ℝ 2 (e.P.a i j)) := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    simpa [Ev] using cd_of_uc (fun x => (H.a i j x).uc) 2
  have hb : Ev (∀ i, ContDiff ℝ 1 (e.P.b i)) := by
    refine Filter.eventually_all.mpr fun i => ?_
    simpa [Ev] using cd_of_uc (fun x => (H.b i x).uc) 1
  evt [H.pos, ha, H.s_a, hb, cd_of_uc (fun x => (H.c x).uc) 1,
    cd_of_uc (fun z => (H.A z).uc) 1, H.support, H.transpose, H.uc, H.us]
    with hr ha sa hb hc hm hs ht hu hus
  refine ⟨hr, ha, sa, hb, by simpa using hc, ⟨hm, ?_⟩, ht, ⟨?_, ?_⟩⟩
  · exact .of_support_subset_isCompact (isCompact_closedBall ..) hs
  · simpa [CAt] using contDiff_iff_contDiffAt.mpr hu
  · exact .of_support_subset_isCompact (isCompact_closedBall ..) hus

lemma cs (α : ι) : Ev (CS 2 (component e.u α)) := by
  evt [qual H] with h; exact h.hu.componentCS _

/-! ### Very low order terms: crude bound on the integral -/

omit H in
lemma kernel_small {r : ℝ} (hr : 0 < r) (z : Phase d) (y : X d) :
    ‖kernel r z y‖ ≤ 1 := by
  have : 0 ≤ (y-z.1) ⬝ᵥ (y-z.1) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simpa [kernel, Complex.norm_exp, Real.exp_le_one_iff] using
    (mul_nonneg hr.le (div_nonneg this (by norm_num : (0 : ℝ) ≤ 2)))

lemma K_small (w : ℋ (W d)) : e.K.g.Dom (K e.r w) 1 := by
  refine Gauge.Dom.of_le ?_
  evt [H.pos] with h
  simpa [K] using (mul_le_of_le_one_left (norm_nonneg _) (kernel_small h w.1 w.2.1)).trans
    (kernel_small h w.1 w.2.2)

omit [Fintype ι] in
def box (e : Energy d ι) : ℋ (Set (W d)) :=
  Metric.closedBall ((e.center, 0), e.center, e.center) (e.K.val ^ (0.0001 : ℝ))

attribute [local instance] W_haar

omit H [Fintype ι] in
lemma box_bd (e : Energy d ι) :
    e.K.Bd (Module.finrank ℝ (W d) * 0.0001) (volume.real (box e)) := by
  simp (disch := exact Real.rpow_nonneg e.K.pos.le _) only [box, Measure.addHaar_real_closedBall]
  est
  rw [add_zero, mul_comm]

omit H [Fintype ι] in
lemma wt_dom (z : ℋ (Phase d)) : e.K.g.Dom (wt e z) (e.weight z) :=
  Gauge.Dom.of_le (by evt []; exact norm_indicator_le_norm_self ..)

lemma wt_bd (z : ℋ (Phase d)) :
    e.K.g.Dom (wt e z) 1 := by
  apply (wt_dom z).trans
  have h : Ev (0 ≤ e.weight z ∧ e.weight z ≤ 1) := Ev.forall_iff.mp H.range z
  rw [Ev.and_iff] at h
  dominance

def plain (e : Energy d ι) (α β : ι) : ℋ (Amp d → ℂ) :=
  J e.r (component e.u α) (component e.u β)

lemma crude (α β : ι) : ∃ N : ℝ, ∀ {b : ℝ} {C : ℋ (Amp d)},
    Order e b C → e.K.Bd (b+N) (plain e α β C) := by
  obtain ⟨B, hB⟩ := H.ub
  refine ⟨2*B + Module.finrank ℝ (W d) * 0.0001, ?_⟩
  intro b C h
  let f : ℋ (Amp d) := density e.r (component e.u α) (component e.u β) C
  have hu (α : ι) (x : ℋ (X d)) : e.K.g.Dom (component e.u α x) (e.K.val ^ B) := by
    refine Gauge.Dom.of_le ?_
    evt [hB]; exact (norm_le_pi_norm _ α).trans ((hB x).trans (le_abs_self _))
  have hi : Ev (Integrable f) := by
    evt [h.nice 2, cs H α, cs H β] with hc hu hv
    exact (hc.density hu hv).int
  have ht (w : ℋ (W d)) : e.K.g.Dom (f w) (e.K.val ^ (b+2*B)) := by
    unfold f density
    dominance only [(h w).val, wt_bd H w.1, K_small H w, hu α w.2.1, hu β w.2.2]
  have hs : Ev (Function.support f ⊆ box e) := by
    evt [H.us, h.support] with us hs
    intro w hw
    simp only [box, Metric.mem_closedBall]
    rw [Prod.dist_eq, max_le_iff, Prod.dist_eq (x := w.2), max_le_iff]
    refine ⟨?_, us ?_, us ?_⟩
    · exact of_not_not fun hh => hw (by simp [f, density, hs w hh])
    · intro he; exact hw (by simp [f, density, component, he])
    · intro he; exact hw (by simp [f, density, component, he])
  have hint := (Gauge.MassDom.of_support
    (by evt []; exact measurableSet_closedBall)
    (by evt []; exact measure_closedBall_lt_top.ne)
    (by evt [hi]; exact hi.aestronglyMeasurable)
    hs (μ := volume) (fun w _ => ht w)).dom
  have he : Ev (plain e α β C = ∫ w, f w) := by
    evt [hi]; exact FIO.integralLin_eq hi
  dominance only [hint, box_bd e, he]

omit H

/-! ## A bookkeeping relation

`Rel e b a f`: the actual number `a` is approximated by the integral of
the principal density `f`. We allow an error in the *density* at order
−0.004 against the weight and windowed energy, and error in the
*integral* at arbitrary order `b`.
-/

def U (e : Energy d ι) : ℋ (Phase d → ι → ℂ) :=
  window e.r e.u

def err (e : Energy d ι) : ℋ (Phase d → ℝ) :=
  fun z => e.K.val ^ (-0.004 : ℝ) * e.weight z * ‖U e z‖ ^ 2

def Rel (e : Energy d ι) (b : ℝ) (a : ℋ ℂ) (f : ℋ (Phase d → ℂ)) : Prop :=
  ∃ g : ℋ (Phase d → ℂ),
    Ev (Integrable g) ∧ Ev (Function.support g ⊆ e.ball) ∧
    e.K.Bd b ((∫ z, g z)-a) ∧
    (∀ z : ℋ (Phase d), e.K.g.Dom (g z - f z) (err e z))

namespace Rel

variable {b : ℝ} {a a' : ℋ ℂ} {f f' : ℋ (Phase d → ℂ)}

lemma small (h : e.K.Bd b a) : Rel e b a 0 := by
  refine ⟨0, ?_, ?_, ?_, ?_⟩
  · evt []; exact integrable_zero ..
  · evt []; simp
  · simpa using h.neg
  · intro z; simp only [Pi.zero_apply, sub_self]; exact .zero

lemma zero : Rel e b 0 0 :=
  small (by dominance)

lemma congr_left (h : Rel e b a f) (he : Ev (a' = a)) : Rel e b a' f := by
  obtain ⟨g, i, s, h, p⟩ := h
  exact ⟨g, i, s, h.congr (by evt [he]; rw [he]), p⟩

lemma add (h : Rel e b a f) (h' : Rel e b a' f') :
    Rel e b (a+a') (fun z => f z + f' z) := by
  obtain ⟨g, i, s, h, p⟩ := h
  obtain ⟨g', i', s', h', p'⟩ := h'
  refine ⟨fun z => g z + g' z, ?_, ?_, ?_, fun z => ?_⟩
  · evt [i, i']; exact i.add i'
  · evt [s, s']; exact (Function.support_add ..).trans (Set.union_subset s s')
  · refine (h.add h').congr ?_
    evt [i, i']; rw [integral_add i i']; ring
  · exact ((p z).add (p' z)).congr (by evt []; ring)

lemma plus_zero (h : Rel e b a f) (h' : Rel e b a' 0) : Rel e b (a+a') f := by
  simpa using h.add h'

lemma times (c : ℂ) (h : Rel e b a f) :
    Rel e b (c*a) (fun z => c*f z) := by
  obtain ⟨g, i, s, h, p⟩ := h
  refine ⟨fun z => c*g z, ?_, ?_, ?_, fun z => ?_⟩
  · evt [i]; exact i.const_mul _
  · evt [s]; exact fun z hz => s fun he => hz (by simp [he])
  · simp only [integral_const_mul, ← mul_sub]
    est
  · simp only [← mul_sub]; dominance only [p z]

lemma sum {κ : Type} [Fintype κ] {a : ℋ (κ → ℂ)} {f : ℋ (Phase d → κ → ℂ)}
    (h : ∀ i : κ, Rel e b (a i) (fun z => f z i)) :
    Rel e b (∑ i, a i) (fun z => ∑ i, f z i) := by
  classical
  induction Finset.univ (α := κ) using Finset.induction_on with
  | empty => simpa using! (zero (e := e) (b := b))
  | @insert i s hi ih => simpa [hi] using (h i).add ih

lemma sum_zero {κ : Type} [Fintype κ] {a : ℋ (κ → ℂ)}
    (h : ∀ i : κ, Rel e b (a i) 0) :
    Rel e b (∑ i, a i) 0 := by
  simpa using! sum (f := fun _ _ => 0) h

end Rel

/-! ## Diagonalization -/

def mainTerm (e : Energy d ι) (α β : ι) : ℋ (Amp d → Phase d → ℂ) :=
  fun C z => C (diag z) * (conj (U e z α) * U e z β)

include H
variable (α β : ι) (b : ℝ) {C : ℋ (Amp d)} {q : ℝ}

lemma lift_int (h : Order e q C) :
    Ev (Integrable (mainTerm e α β C) ∧
      Function.support (mainTerm e α β C) ⊆ e.ball ∧
      plain e α β (liftA (C ∘ diag)) = ∫ z, mainTerm e α β C z) := by
  evt [qual H, h.support, h.nice 0] with g hs hc
  have hd : CS 0 (C ∘ diag) := by
    refine ⟨hc.cd.comp (by unfold diag; fun_prop),
      .of_support_subset_isCompact (K := e.ball) (isCompact_closedBall ..) ?_⟩
    exact fun z hz => of_not_not fun hn => hz (hs (diag z) hn)
  have hu (i : ι) := (g.hu.lower (Nat.zero_le _)).componentCS i
  have hj := J_lift e.r (hu α) (hu β) hd
  simp only [window_apply hu] at hj
  refine ⟨hj.1, fun z hz => of_not_not fun hn => hz ?_, hj.2⟩
  simp [mainTerm, hs (diag z) hn]

lemma rel_step {f : ℋ (Phase d → ℂ)} (h : Order e q C)
    (herr : ∀ z : ℋ (Phase d), e.K.g.Dom (mainTerm e α β C z - f z) (err e z))
    (hl : Rel e b (plain e α β (lower e.r C)) 0) :
    Rel e b (plain e α β C) f := by
  have hd : Rel e b (plain e α β (liftA (C ∘ diag))) f := by
    obtain ⟨hi, hs, he⟩ : _ ∧ _ ∧ _ := by
      simpa only [Ev.and_iff] using lift_int H α β h
    exact ⟨mainTerm e α β C, hi, hs,
      Scale.Bd.zero.congr (by evt [he]; rw [he, sub_self]), herr⟩
  apply (hd.plus_zero hl).congr_left
  have hs : Ev (∀ i, Nice 1 (slope C i)) :=
    Filter.eventually_all.mpr fun i => (h.slope_ord i).nice 1
  evt [H.pos, cs H α, cs H β, h.nice 1, hs] with hr hu hv hc hs
  exact reduce hr (hu.lower (by decide)) (hv.lower (by decide)) (by simpa using hc.cd) hs

omit H in
lemma slot_norm (e : Energy d ι) (α : ι) (u : ℋ (ι → ℂ)) :
    e.K.g.Dom (u α) ‖u‖ := by
  apply Gauge.Dom.of_le
  evt []; exact (norm_le_pi_norm u α).trans (le_abs_self _)

omit H in
lemma main_small (h : Order e (-0.004) C) (z : ℋ (Phase d)) :
    e.K.g.Dom (mainTerm e α β C z - 0) (err e z) := by
  unfold mainTerm err
  have hv := (h (diag z)).val
  simp only [sub_zero]
  change e.K.g.Dom (C (diag z)) (e.K.val ^ (-0.004 : ℝ) * wt e z) at hv
  dominance only [wt_dom (e := e) z, hv, slot_norm e α (U e z), slot_norm e β (U e z)]

/-- Repeatedly reduce an already small order. Every diagonal term makes
a density error. Choose number of steps n to drive the order low enough
that the final remainder makes a negligible integral. -/
lemma rel_small (h : Order e (-0.004) C) :
    Rel e b (plain e α β C) 0 := by
  obtain ⟨N, hN⟩ := crude H α β
  suffices ∀ n : ℕ, ∀ {q : ℝ} {C : ℋ (Amp d)}, Order e q C →
      q ≤ -0.004 → q+N-b ≤ n * 0.01 → Rel e b (plain e α β C) 0 by
    obtain ⟨n, hn⟩ := exists_nat_gt ((-0.004+N-b) * 100)
    exact this n h le_rfl (by price)
  intro n
  induction n with
  | zero =>
    intro q C h _ hq
    exact .small ((hN h).mono (by price))
  | succ n ih =>
    intro q C h hq hn
    refine rel_step H α β b h (main_small α β (h.mono hq)) ?_
    exact ih (h.lower_ord H) (by price [H.gap]) (by price [H.gap])

/-- Reduce a larger amplitude. First diagonal term is kept; the rest
already has small order. -/
lemma rel_plain (h : Order e (e.γ+0.006) C) :
    Rel e b (plain e α β C) (mainTerm e α β C) := by
  refine rel_step H α β b h (fun z => ?_) ?_
  · simp only [sub_self]; exact .zero
  · exact rel_small H α β b ((h.lower_ord H).mono (by price))

/-- Pairing under derivatives: relate to the diagonal evaluation.

Use `remove_diff` twice. This first gives amplitude B replacing C and
without right derivative; then the pairing on undifferentiated fields
with amplitude

  κᵢ κⱼ C + κᵢ R + L.

Here R and L are the derivative-removal remainders, sufficiently low
order to count entirely as errors. -/
lemma rel_jet (h : Order e (e.γ+0.005) C) (i j : Slot d) :
    Rel e b (exactEval e.r e.u α β i j C)
      (fun z => diagEval z (U e z) α β i j C) := by
  let R : ℋ (Amp d) := (e.r : ℂ)⁻¹ • raiseR j C
  let B : ℋ (Amp d) := freqAmp j * C + R
  let L : ℋ (Amp d) := (e.r : ℂ)⁻¹ • raiseL i B
  have hr : Order e (-0.006) R := ((h.raise j).2.scaled H).mono (by price [H.gap])
  have hb : Order e (e.γ + 0.005 + 0.0001) B :=
    (h.frequency H j).add (hr.mono (by price [H.gap]))
  have hl : Order e (-0.004) L := ((hb.raise i).1.scaled H).mono (by price [H.gap])
  have he : Rel e b (plain e α β (freqAmp i * (freqAmp j * C)))
      (fun z => diagEval z (U e z) α β i j C) := by
    convert rel_plain H α β b (((h.frequency H j).frequency H i).mono (by price)) using 1
    funext _ z; simp only [mainTerm, diagEval, Pi.mul_apply, freqAmp, diag]; ring
  have h₁ := he.plus_zero (rel_small H α β b ((hr.frequency H i).mono (by price)))
  apply (h₁.plus_zero (rel_small H α β b hl)).congr_left
  evt [H.pos, cs H α, cs H β, h.nice 1, hb.nice 1] with hp hu hv hc hb
  unfold exactEval plain
  have hu1 := hu.lower (m := 1) (by decide)
  have hv1 := hv.lower (m := 1) (by decide)
  refine (remove_diff (hu.differentiate _ _) hv1 hc hp j).2.trans ?_
  refine (remove_diff hu1 hv1 hb hp i).1.trans ?_
  rw [← map_add, ← map_add, ← mul_add]

lemma rel_principal :
    Rel e b (principal (exactEval e.r e.u) e.P (entry e.A α β) α β)
      (fun z => principal (diagEval z (U e z)) e.P (entry e.A α β) α β) := by
  unfold principal princ
  refine Rel.sum fun i => Rel.sum fun j => ?_
  obtain ⟨h₁, h₂, h₃⟩ := ord_princ H α β i j
  exact ((rel_jet H α β b h₁ none j).add
    (Rel.sum fun k => rel_jet H α β b (h₂ k) i j)).add
    (rel_jet H α β b h₃ i none)

lemma rel_drift :
    Rel e b (drift (exactEval e.r e.u) e.P (entry e.A α β) α β)
      (fun z => drift (diagEval z (U e z)) e.P (entry e.A α β) α β) := by
  unfold drift low
  exact Rel.sum fun i => Rel.sum fun γ =>
    rel_jet H α γ b (ord_low H α β γ (H.b i) (by price [H.gap])) none i

lemma rel_pot :
    Rel e b (pot (exactEval e.r e.u) e.P (entry e.A α β) α β) 0 := by
  unfold pot low
  exact Rel.sum_zero fun γ => rel_small H α γ b (ord_low H α β γ H.c (by price))

def actual (e : Energy d ι) : ℋ ℂ :=
  expansion (exactEval e.r e.u) e.P e.A true

def target (e : Energy d ι) : ℋ (Phase d → ℂ) :=
  fun z => expansion (diagEval z (U e z)) e.P e.A false

/-- Hence the full source integral and energy form correspond, by
additivity (taking real parts later). -/
lemma rel_expansion : Rel e b (actual e) (target e) := by
  unfold actual target expansion
  refine Rel.sum fun α => Rel.sum fun β => ?_
  simpa using ((rel_principal H α β b).add ((rel_drift H α β b).times 2)).add
    ((rel_pot H α β b).times (-I * 2))

/-! ### Finish: subtract source -/

def F (e : Energy d ι) : ℋ (Phase d → ι → ℂ) :=
  window e.r (e.P.apply e.r e.u)

def src (e : Energy d ι) : ℋ (Phase d → ℝ) :=
  source e.r e.P e.A e.u

lemma src_supp : Ev (Function.support (src e) ⊆ e.ball) := by
  evt [H.support] with hs
  exact fun z hz => hs fun he => hz (by simp [src, source, entry, he])

lemma src_bd (z : ℋ (Phase d)) :
    e.K.g.Dom (src e z)
      (e.K.val ^ (0.0005 : ℝ) * e.weight z * ‖U e z‖ * ‖F e z‖) := by
  have hs : e.K.g.Dom
      (∑ α, ∑ β, entry e.A α β z * (conj (U e z α) * F e z β))
      (e.K.val ^ (0.0005 : ℝ) * e.weight z * ‖U e z‖ * ‖F e z‖) := by
    refine Gauge.Dom.sum _ fun α _ => Gauge.Dom.sum _ fun β _ => ?_
    have hm : e.K.g.Dom (entry e.A α β z)
        (e.K.val ^ (0.0005 : ℝ) * e.weight z) :=
      ((H.A z).clm (entryL α β)).val
    dominance only [hm, slot_norm e α (U e z), slot_norm e β (F e z)]
  exact (hs.clm Complex.imCLM).const_mul _

lemma point (z : ℋ (Phase d)) (w : ℋ ℂ) (h : e.K.g.Dom (w-target e z) (err e z)) :
    Ev (w.re - src e z ≤ e.P.cform e.A z (U e z) +
      e.K.val ^ (-0.002 : ℝ) * e.weight z * ‖U e z‖^2 +
      e.K.val ^ (0.002 : ℝ) * e.weight z * ‖U e z‖ * ‖F e z‖) := by
  have hw : Ev (0 ≤ e.weight z) := by evt [H.range] with hw; exact (hw z).1
  unfold err at h
  have hp : Ev (‖w-target e z‖ ≤ e.K.val ^ (-0.002 : ℝ) * e.weight z * ‖U e z‖^2) := by
    dominance only [hw, h]
  have hq : Ev (- src e z ≤ e.K.val ^ (0.002 : ℝ) * e.weight z * ‖U e z‖ * ‖F e z‖) := by
    dominance only [hw, src_bd H z]
  evt [hp, hq, qual H] with hp hq g
  rw [sub_eq_add_neg]
  refine add_le_add ?_ hq
  have hs := (Complex.re_le_norm _).trans hp
  rwa [Complex.sub_re, target, g.target, sub_le_iff_le_add'] at hs

end Balance
open Balance

-- end internal

namespace Energy
variable [Fintype ι] (e : Energy d ι)

/-- FBI energy inequality. To any power accuracy b, find an integrable density
whose integral vanishes to that accuracy. The density is bounded above by the energy
form plus two localized errors (quadratic with a gain; mixed field/source). Thus,
heuristically, there can't be a net negative contribution from the form (to that
accuracy) except as balanced by the errors. -/
public theorem balance (h : e.Sound) (b : ℝ) :
    ∃ g : ℋ (Ray.Phase d → ℝ),
      Ev (Integrable g) ∧ Ev (Function.support g ⊆ e.ball) ∧
      e.K.Bd b (∫ z, g z) ∧
      Ev (∀ z,
        let U := window e.r e.u z
        let F := window e.r (e.P.apply e.r e.u) z
        g z ≤ e.P.cform e.A z U + e.K.val ^ (-0.002 : ℝ) * e.weight z * ‖U‖^2 +
          e.K.val ^ (0.002 : ℝ) * e.weight z * ‖U‖ * ‖F‖) := /-impl-/ by
  obtain ⟨g, i, s, hb, p⟩ := rel_expansion h b
  refine ⟨fun z => (g z).re - src e z, ?_, ?_, ?_, Ev.forall_iff.mpr fun z => point h z _ (p z)⟩
  · evt [qual h, i] with q i
    exact i.re.sub q.source.1
  · evt [src_supp h, s] with hs s
    intro z hz
    by_contra he
    have hx : g z = 0 := of_not_not fun h => he (s h)
    have hy : src e z = 0 := of_not_not fun h => he (hs h)
    exact hz (by simp [hx, hy])
  · apply hb.mono_left
    evt [qual h, i] with q i
    have he : (∫ z, (g z).re) = (∫ z, g z).re := integral_re i
    unfold src actual
    have hi : Integrable (fun z => (g z).re) := i.re
    rw [integral_sub hi q.source.1, he, ← q.source.2, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _

end Energy

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI
