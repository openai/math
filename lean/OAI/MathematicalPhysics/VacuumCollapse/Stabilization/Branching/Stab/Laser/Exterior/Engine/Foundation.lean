module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.PlateauScreen
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Engine.API

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Engine

/-!
# Exterior engine: ordinary and raw-input lemmas

In the exterior recursion, we extract the order n trace of defects of ordinary
histories; underlying Taylor and interpolation lemmas. Then we obtain chart
representations of the histories needed (including "lifted" histories with log
as independent variable). Finally `Rig.Runs.readout` (trace extraction with quantitative estimates)
and lemmas toward eligibility.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances

/-! ## Ordinary Taylor lemmas -/

section ordinary
open Asymptotics

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {m n d : ℕ}

def lead (n : ℕ) (f : ℝ → E) : E :=
  (n.factorial : ℝ)⁻¹ • iteratedDeriv n f 0

lemma castInf (n : ℕ) : (n : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)

lemma segmentBall {r : ℝ} {x : E} (hx : x ∈ Metric.ball 0 r) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    t • x ∈ Metric.ball 0 r := by
  rw [Metric.mem_ball, dist_zero_right] at *
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hx

variable {f g : ℝ → E}

def Flat (n : ℕ) (f : ℝ → E) : Prop :=
  ∀ k < n, iteratedDeriv k f 0 = 0

lemma Flat.it (h : Flat n f) {k : ℕ} (hk : k < n) : iteratedFDeriv ℝ k f 0 = 0 := by
  rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, h k hk, norm_zero]

lemma Flat.weak (h : Flat n f) (hf : ContDiffAt ℝ ∞ f 0) : Weak n f := by
  let M := ‖iteratedFDeriv ℝ n f 0‖ + 1
  have hn : (n : ℕ∞ω) < ∞ := castInf n
  obtain ⟨r, hr, a⟩ := Metric.mem_nhds_iff.mp (((hf.of_le hn.le).eventually hn.ne).and
    ((hf.continuousAt_iteratedFDeriv hn.le).norm.eventually (ge_mem_nhds (lt_add_one _))))
  refine ⟨0, IsBigO.of_bound (M / n.factorial) ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hr)] with x hx
  rw [pow_zero, mul_one, norm_pow, norm_norm, div_mul_eq_mul_div]
  exact Taylor.norm_le_flat (fun _ ht => (a (segmentBall hx ht)).1)
    (fun _ ht => (a (segmentBall hx ht)).2) fun _ => h.it

lemma factNe (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n

lemma Flat.trace (h : Flat n f) (hf : ContDiffAt ℝ ∞ f 0) :
    Trace n f (fun _ => lead n f) := by
  let p : ℝ → E := fun y => y ^ n • lead n f
  have s : ContDiffAt ℝ ∞ (fun y : ℝ => y ^ n) 0 := contDiffAt_id.pow _
  have t : ContDiffAt ℝ ∞ p 0 := s.smul contDiffAt_const
  refine ⟨⟨0, .const _⟩, Flat.weak (f := f - p) (fun k hk => ?_) (hf.sub t)⟩
  rw [iteratedDeriv_sub (hf.of_le (castInf k).le) (t.of_le (castInf k).le),
    iteratedDeriv_smul_const (s.of_le (castInf k).le), iteratedDeriv_pow]
  rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with h'|rfl
  · rw [h k h', zero_pow (Nat.sub_pos_of_lt h').ne', mul_zero, zero_smul, sub_self]
  rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self, lead,
    smul_inv_smul₀ (factNe k), sub_self]

lemma Flat.succ (h : Flat n f) (h' : lead n f = 0) : Flat (n+1) f := by
  intro i hi
  rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with a|rfl
  · exact h _ a
  exact (smul_eq_zero.mp h').resolve_left (inv_ne_zero (factNe i))

lemma Flat.vacuous : Flat 0 f := fun k hk => (Nat.not_lt_zero k hk).elim

lemma smoothWeak (hf : ContDiffAt ℝ ∞ f 0) (hz : f 0 = 0) : Weak 1 f :=
  (Flat.vacuous.succ (by simp [lead, hz])).weak hf

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : (ι → ℝ) → F}

lemma cutError (hp : ContDiffAt ℝ ∞ p 0) {x : ℝ → ι → ℝ} (hx : Weak 1 x) (m : ℕ) :
    Weak m (fun b => p (x b) - Taylor.cut m p (x b)) :=
  ((hx.norm.pow m).mono (Nat.le_of_eq (Nat.mul_one _).symm)).of_isBigO
    ((Taylor.isLittleO_sub_cut (hp.of_le (castInf m).le)).isBigO.comp_tendsto hx.tendsto)

lemma cutP1 {x : ℝ → ι → ℝ} (hx : P1 d x) :
    P1 (m*d) (fun r => Taylor.cut m p (x r)) := by
  have h (s : Multiset ι) : P1 (s.card*d) (fun r => Taylor.powMon s (x r)) := by
    induction s using Multiset.induction_on with
    | empty => exact .const 1
    | cons i s ih =>
      simp only [Multiset.card_cons, Nat.succ_mul, Taylor.powMon_cons]
      rw [Nat.add_comm]
      exact (hx.apply i).mul ih
  simp only [Taylor.cut_apply]
  refine .sum fun s hs => ?_
  exact (((h s).const_smul (Taylor.fact s : ℝ)⁻¹).mono
    (Nat.mul_le_mul_right d (Taylor.mem_through.mp hs))).smul_const _

lemma cutTrig {x : ℝ → ι → ℝ} (hx : Trig d x) :
    Trig (m*d) (fun r => Taylor.cut m p (x r)) := by
  have h (s : Multiset ι) : Trig (s.card*d) (fun r => Taylor.powMon s (x r)) := by
    induction s using Multiset.induction_on with
    | empty => exact .const 1
    | cons i s ih =>
      simp only [Multiset.card_cons, Nat.succ_mul, Taylor.powMon_cons]
      rw [Nat.add_comm]
      exact (hx.eval i).mul ih
  simp only [Taylor.cut_apply]
  refine .sum fun s hs => ?_
  exact (((h s).const_smul (Taylor.fact s : ℝ)⁻¹).mono
    (Nat.mul_le_mul_right d (Taylor.mem_through.mp hs))).smul_const _

/-! ## Interpolation of trace coefficients -/

variable {u : ℝ → ℝ → E} {c : ℝ → E}

/-- Linear identities transfer from a set of functions to constant traces. -/
lemma traceRel {I : Type} [Fintype I] (ht : ∀ r, Trace n (u r) (fun _ => c r))
    (w a : I → ℝ) (r : ℝ)
    (e : (fun b => ∑ i, w i • u (a i) b) =ᶠ[𝓝[≠] 0] u r) :
    ∑ i, w i • c (a i) = c r :=
  congrFun (((Trace.sum (fun i _ => (ht (a i)).const_smul (w i))).congr e).unique (ht r)) 0

lemma traceTrig (ht : ∀ r, Trace n (u r) (fun _ => c r))
    (h : ∀ᶠ b in 𝓝[≠] 0, Trig d (fun r => u r b)) : Trig d c :=
  .of_reconstruct fun r => traceRel ht _ _ _ (h.mono fun _ hu => hu.reconstruct r)

lemma tracePoly (ht : ∀ r, Trace n (u r) (fun _ => c r))
    (h : ∀ b, P1 d (fun r => u r b)) :
    P1 d c ∧ Trace n (fun b => u (Real.log b) b) c := by
  have e (r : ℝ) : pmix (fun i : Fin (d+1) => c i.val) r = c r :=
    traceRel ht _ _ _ (.of_forall fun b => pmix_eq (h b) r)
  exact ⟨(pmix_poly _).congr e, (trace_logmix (fun i : Fin (d+1) => ht i.val)).congr'
    (fun b => pmix_eq (h b) _) e⟩

/-- Extraction with a second, polynomial variable (the free log).
Proof: If on every vertical line (r fixed) flat to order k in b, there is a
constant trace given by the kth derivative on that line. It is the same for p or
its Taylor truncation; for that truncation we can interpolate from a grid of r
values to get a polynomial trace on the diagonal, compatible with those vertical
traces. Weakness on the diagonal thus implies vanishing also on the verticals
(at order k < n), so we can bootstrap. -/
lemma extract {x : ℝ → ℝ → ι → ℝ} (hp : ContDiffAt ℝ ∞ p 0)
    (hz : ∀ r, x r 0 = 0) (hx : ∀ r, ContDiffAt ℝ ∞ (x r) 0)
    (poly : ∀ b, P1 d (fun r => x r b))
    (hw : Weak n (fun b => p (x (Real.log b) b))) :
    (∀ r, Flat n (p ∘ x r)) ∧
    P1 ((n+1)*d) (fun r => lead n (p ∘ x r)) ∧
    Trace n (fun b => p (x (Real.log b) b)) (fun r => lead n (p ∘ x r)) := by
  have h1 r := smoothWeak (hx r) (hz r)
  have h2 := (weak_logmix (fun i : Fin (d+1) => h1 i.val)).congr'
    (g := fun b => x (Real.log b) b) fun b => pmix_eq (poly b) _
  let c k r := lead k (p ∘ x r)
  have step (k) (fl : ∀ r, Flat k (p ∘ x r)) :
      P1 ((k+1)*d) (c k) ∧ Trace k (fun b => p (x (Real.log b) b)) (c k) := by
    have t r : Trace k (Taylor.cut (k+1) p ∘ x r) (fun _ => c k r) :=
      ((fl r).trace (ContDiffAt.comp _ (hz r ▸ hp) (hx r))).of_sub
        ((cutError hp (h1 r) (k+1)).neg.congr' fun _ => neg_sub ..)
    obtain ⟨a, b⟩ := tracePoly t fun b => cutP1 (poly b)
    exact ⟨a, b.of_sub (cutError hp h2 _)⟩
  suffices fl : ∀ r, Flat n (p ∘ x r) from ⟨fl, step _ fl⟩
  induction n with
  | zero => exact fun _ => .vacuous
  | succ n ih =>
    have fl := ih (hw.mono (Nat.le_succ n))
    exact fun r => (fl r).succ (congrFun ((step n fl).2.eq_zero_iff.mpr hw) r)

open MeasureTheory Real

lemma meanZero {w : ℝ → ℝ → E}
    (h : ∀ θ, ContDiffAt ℝ ∞ (Function.uncurry w) (0, θ))
    (hz : ∀ᶠ y in 𝓝 0, circleMean (w y) = 0) (n : ℕ) :
    circleMean (fun θ => iteratedDeriv n (fun y => w y θ) 0) = 0 := by
  let K := Set.Icc 0 (2 * π)
  have hp : 0 < 2 * π := by positivity
  have e (f : ℝ → E) : circleMean f = 0 ↔ ∫ θ in K, f θ = 0 := by
    rw [circleMean, intervalIntegral.integral_of_le hp.le, ← integral_Icc_eq_integral_Ioc,
        smul_eq_zero, or_iff_right (inv_ne_zero hp.ne')]
  have a : (fun y => ∫ θ in K, w y θ) =ᶠ[𝓝 0] 0 := hz.mono fun _ => (e _).mp
  let L := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) E).symm.toContinuousLinearEquiv
  rw [e]
  change ∫ θ in K, L (iteratedFDeriv ℝ n (fun y => w y θ) 0) = 0
  rw [L.integral_comp_comm, ← iteratedFDeriv_setIntegral_compact isCompact_Icc
    (fun θ _ => (h θ).of_le (castInf n).le)]
  exact (a.iteratedDeriv_eq n).trans (by simp)

/-- A similar interpolation, for a gated dependence on angle. -/
lemma Rig.Shape.trig {w : ℝ → ℝ → Ten ℝ}
    (h : Rig.Shape d w) (hz : ∀ θ, Flat n (fun y => w y θ)) :
    Trig ((n+1)*d) (fun θ => iteratedDeriv n (fun y => w y θ) 0) := by
  suffices a : Trig ((n+1)*d) (fun θ => lead n (fun y => w y θ)) from
    (a.const_smul (n.factorial : ℝ)).congr fun _ => smul_inv_smul₀ (factNe _) _
  obtain ⟨G, _, _, _, g, f, m, z, hf, hg, e⟩ := h.gated
  let L := (Module.finBasis ℝ G).equivFun.toContinuousLinearEquiv
  let x θ y := L (g y θ - z)
  let p r := f (L.symm r + z)
  have hp : ContDiffAt ℝ ∞ p 0 :=
    ContDiffAt.comp _ (by simpa) (L.symm.contDiff.contDiffAt.add contDiffAt_const)
  let u θ y := Taylor.cut (n+1) p (x θ y) + m y
  refine traceTrig (n := n) (u := u) (fun θ => ?_) ?_
  · have hx : Weak 1 (x θ) :=
      smoothWeak (L.contDiff.contDiffAt.comp _ ((hg θ).2.sub contDiffAt_const))
        (by simp [x, (hg θ).1])
    refine ((hz θ).trace ((h.smooth θ).comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const))).of_sub
      ((cutError hp hx (n+1)).neg.congr ?_)
    filter_upwards [e.filter_mono nhdsWithin_le_nhds] with y hy
    have eq : p (x θ y) = f (g y θ) := by simp [p, x]
    unfold u
    rw [hy.2 θ, neg_sub, eq, add_sub_add_right_eq_sub]
  · exact (e.filter_mono nhdsWithin_le_nhds).mono fun y hy =>
      (cutTrig ((hy.1.sub (.const z)).clm L.toContinuousLinearMap)).add (.const _)

lemma dilate (c : ℝ) (n : ℕ) :
    iteratedDeriv n (fun y => f (c * y)) 0 = c^n • iteratedDeriv n f 0 := by
  have h : iteratedDeriv n (fun y => f (c * y)) =
      c^n • (fun y => iteratedDeriv n f (c * y)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      funext y
      rw [iteratedDeriv_succ, ih, deriv_const_smul_field, deriv_comp_mul_left, Pi.smul_apply,
        iteratedDeriv_succ, smul_smul, pow_succ]
  rw [h, Pi.smul_apply, mul_zero]

lemma Flat.dilate (h : Flat n f) (c : ℝ) : Flat n (fun y => f (c * y)) := by
  intro k hk
  rw [Engine.dilate, h k hk, smul_zero]

/-- Secant estimate about a weak curve. -/
lemma secant {x v : ℝ → E} (hx : Weak 1 x) (hv : Weak n v) (hn : 1 ≤ n)
    {g : E → F} (hg : ContDiffAt ℝ ∞ g 0) :
    Weak (n+n) (fun b => g (x b + v b) - g (x b) - fderiv ℝ g (x b) (v b)) := by
  obtain ⟨C, s, hs, hC⟩ :=
    (hg.fderiv_right (m := 1) (by exact_mod_cast (castInf (1+1)).le)).exists_lipschitzOnWith
  have he := (hg.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)
  obtain ⟨r, hr, a⟩ := Metric.mem_nhds_iff.mp (inter_mem he hs)
  refine (hv.norm.mul hv.norm).of_isBigO (IsBigO.of_bound C ?_)
  filter_upwards [(((hv.mono hn).norm.add hx.norm).tendsto.eventually (gt_mem_nhds hr))] with b h
  let B := Metric.closedBall (x b) ‖v b‖
  have sub : B ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball' (by rwa [dist_zero_right])
  have xB : x b ∈ B := Metric.mem_closedBall_self (norm_nonneg _)
  have vB : x b + v b ∈ B := by
    unfold B
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have bound y (hy : y ∈ B) : ‖fderiv ℝ g y - fderiv ℝ g (x b)‖ ≤ C * ‖v b‖ := by
    refine (hC.norm_sub_le (a (sub hy)).2 (a (sub xB)).2).trans
      (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    rwa [← dist_eq_norm]
  rw [norm_mul, norm_norm, ← mul_assoc]
  simpa only [add_sub_cancel_left] using
    (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le'
      (fun _ hy => (show ContDiffAt ℝ 1 g _ from (a (sub hy)).1).differentiableAt
        one_ne_zero) bound xB vB

end ordinary

/-! ## Bookkeeping for raw histories -/

variable {w : Scale} {β γ : Budget} {M N : Hy ℝ}

/-- Shared reference infinitesimal in the slim unit class. -/
def dust (w : Scale) : Hy ℝ := (Real.log w.K)⁻¹

lemma dustPos (w : Scale) : Ev (0 < dust w) := w.log_pos.mono fun h => inv_pos.mpr h

lemma dusty (w : Scale) : dust w ≺ 1 := by
  have h : 1 ≺ Real.log w.K := w.huge.log.one_strict.strict
  unfold dust
  ugrow [h]

lemma dustyUnit (w : Scale) : 1 ≲[w.slim] dust w := by
  unfold dust
  ugrow [w.log_slim]

lemma logSlim (w : Scale) : Real.log w.a ≲[w.slim] 1 := by
  have h : Ev (Real.log w.a = (-1/4) * Real.log w.K) :=
    w.K_pos.mono fun h => Real.log_rpow h _
  ugrow [h, w.log_slim]

variable {n m d : ℕ} {q : ℝ → ℝ}

lemma powMono (h : M ≲[β] 1) (e : n ≤ m) : M ^ m ≲[β] M ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e
  simpa only [← pow_add, one_pow, mul_one] using (Budget.Bound.refl (b := β)
    (fun [UIdx] => M ^ n)).mul (h.pow k)

lemma polyBound (h : P1 d q) (hm : M ≲[β] 1) : q M ≲[β] 1 := by
  obtain ⟨c, hc⟩ := h
  simp only [hc]
  generalize Finset.range (d+1) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((show M ^ i ≲[β] 1 by simpa only [one_pow] using hm.pow i).mul_left (.const _)).add ih

variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
variable {S : Space X} {T : Space Y}

namespace Space

/-- Product for raw inputs. -/
def prod (S : Space X) (T : Space Y) : Space (X × Y) where
  screen := S.screen.prod T.screen
  slow := S.slow.prod T.slow
  mirror := fun x y => S.mirror x.1 y.1 ∧ T.mirror x.2 y.2
  tuned d := fun x => S.tuned d x.1 ∧ T.tuned d x.2

lemma Ok.prod (s : S.Ok) (t : T.Ok) : (S.prod T).Ok where
  valid := s.valid.prod t.valid
  slow := s.slow.prod t.slow
  mirror := by
    filter_upwards [s.mirror, t.mirror] with _ h k
    exact ⟨⟨h.zero, k.zero⟩, fun a b =>
      ⟨h.add (x := (_, _)) (y := (_, _)) a.1 b.1,
       k.add (x := (_, _)) (y := (_, _)) a.2 b.2⟩,
      fun c _ a => ⟨h.smul c (x := (_, _)) a.1, k.smul c (x := (_, _)) a.2⟩⟩
  tuned d := by
    filter_upwards [s.tuned d, t.tuned d] with _ h k
    exact ⟨⟨h.zero, k.zero⟩, fun a b => ⟨h.add a.1 b.1, k.add a.2 b.2⟩,
      fun c _ a => ⟨h.smul c a.1, k.smul c a.2⟩⟩
  mono e := by
    filter_upwards [s.mono e, t.mono e] with _ h k x a
    exact ⟨h _ a.1, k _ a.2⟩

end Space

namespace Rig

namespace Coeff

lemma zero (s : S.Ok) : Coeff S β n 0 where
  ok := s.valid.zero
  parity := s.mirror.mono fun h => by rw [smul_zero]; exact h.zero
  tuned := ⟨0, (s.tuned 0).mono fun h => h.zero⟩

variable {x x' : Hy X} {y : Hy Y}

lemma mono (hx : Coeff S β n x) (s : S.Ok) (e : β ≤ γ) : Coeff S γ n x :=
  ⟨s.valid.mono hx.ok e .rfl, hx.parity, hx.tuned⟩

lemma congr (hx : Coeff S β n x) (s : S.Ok) (e : Ev (x' = x)) : Coeff S β n x' where
  ok := s.valid.congr hx.ok e
  parity := by
    filter_upwards [hx.parity, e] with _ h eq
    rwa [eq]
  tuned := by
    obtain ⟨k, h⟩ := hx.tuned
    refine ⟨k, ?_⟩
    filter_upwards [h, e] with _ h eq
    rwa [eq]

lemma smul (hx : Coeff S β n x) (s : S.Ok) (hm : M ≲[β] 1) :
    Coeff S β n (M • x) where
  ok := s.valid.smul_one hx.ok hm
  parity := by
    filter_upwards [hx.parity, s.mirror] with _ p h
    rw [smul_comm _ M]
    exact h.smul M (x := (_, _)) p
  tuned := by
    obtain ⟨k, h⟩ := hx.tuned
    refine ⟨k, ?_⟩
    filter_upwards [h, s.tuned k] with _ p h using h.smul _ p

lemma prod (hx : Coeff S β n x) (hy : Coeff T β n y) (s : S.Ok) (t : T.Ok) :
    Coeff (S.prod T) β n (x, y) where
  ok := Screen.ok_prod.mpr ⟨hx.ok, hy.ok⟩
  parity := hx.parity.and hy.parity
  tuned := by
    obtain ⟨i, p⟩ := hx.tuned
    obtain ⟨j, q⟩ := hy.tuned
    refine ⟨max i j, ?_⟩
    filter_upwards [p, q, s.mono (le_max_left i j), t.mono (le_max_right i j)] with _ a b h k
    exact ⟨h _ a, k _ b⟩

lemma mon (hx : Coeff S β m x) (e : n ≤ m := by exact le_rfl) :
    Hp S β n (fun b => b^m • x) := by
  simpa only [mul_one] using Hp.atom e hx (P1.const (d := 0) (1 : ℝ))

lemma seed (hx : Coeff S β 1 x) : Hp S β 1 (fun b => b • x) := by
  simpa only [pow_one] using hx.mon le_rfl

end Coeff

namespace Hp

variable {x x' : Hist X}

lemma zero (s : S.Ok) : Hp S β n (fun _ => 0) := by
  simpa only [smul_zero] using (Coeff.zero (β := β) s).mon (le_refl n)

lemma copy (hx : Hp S β n @x) (e : Ev (∀ b, x' b = x b)) : Hp S β n x' :=
  hx.congr (e.mono fun h => funext h)

lemma mono (hx : Hp S β n @x) (e : m ≤ n) : Hp S β m x := by
  induction hx with
  | atom le hx poly => exact .atom (e.trans le) hx poly
  | add _ _ i j => exact .add i j
  | congr _ eq i => exact .congr i eq

lemma smul (hx : Hp S β n @x) (s : S.Ok) (hm : M ≲[β] 1) :
    Hp S β n (fun b => M • x b) := by
  induction hx with
  | atom le hx poly =>
    exact (atom le (hx.smul s hm) poly).copy (.of_forall fun _ => smul_comm ..)
  | add _ _ i j => exact (i.add j).copy (.of_forall fun _ => smul_add ..)
  | congr _ eq i => exact i.copy (eq.mono fun h _ => by dsimp only; rw [h])

lemma qmul (hx : Hp S β n @x) (hq : P1 d q) :
    Hp S β n (fun b => q (Real.log b) • x b) := by
  induction hx with
  | atom le hx poly =>
    refine (atom le hx (poly.mul hq)).copy (.of_forall fun _ => ?_)
    dsimp only
    rw [smul_smul, mul_comm (q _), mul_assoc]
  | add _ _ i j => exact (i.add j).copy (.of_forall fun _ => smul_add ..)
  | congr _ eq i => exact i.copy (eq.mono fun h _ => by dsimp only; rw [h])

lemma sum {I : Type} {l : Finset I} {u : I → Hist X}
    (s : S.Ok) (h : ∀ i, Hp S β n (u i)) :
    Hp S β n (fun b => ∑ i ∈ l, u i b) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero s
  | insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma logmix {u : Fin (d+1) → Hist X} (s : S.Ok) (h : ∀ i, Hp S β n (u i)) :
    Hp S β n (GlobalK.logmix fun i => u i) :=
  sum (l := Finset.univ) s fun i => (h i).qmul (P1.pw_poly (Nat.lt_succ_iff.mp i.isLt))

lemma map (hx : Hp S β n @x) (L : X →ₗ[ℝ] Y)
    (h : ∀ {j : ℕ} {u : Hy X}, Coeff S β j u → Coeff T β j (L u)) :
    Hp T β n (fun b => L (x b)) := by
  induction hx with
  | atom le hx poly =>
    exact (atom le (h hx) poly).copy (.of_forall fun _ => map_smul ..)
  | add _ _ i j => exact (i.add j).copy (.of_forall fun _ => map_add ..)
  | congr _ eq i => exact i.copy (eq.mono fun e _ => by dsimp only; rw [e])

lemma prod (hx : Hp S β n x) {y : Hist Y} (hy : Hp T β n y) (s : S.Ok) (t : T.Ok) :
    Hp (S.prod T) β n (fun b => (x b, y b)) :=
  ((hx.map (LinearMap.inl ..) (fun h => h.prod (.zero t) s t)).add
    (hy.map (LinearMap.inr ..) (fun h => (Coeff.zero s).prod h s t))).copy
    (.of_forall fun _ => Prod.ext (add_zero _).symm (zero_add _).symm)

lemma mirror (hx : Hp S β n @x) (s : S.Ok) :
    Ev (∀ b, S.mirror (x b) (x (-b))) := by
  induction hx with
  | @atom j x q _ _ hx _ =>
    filter_upwards [s.mirror, hx.parity] with _ h p b
    have a := h.smul (b^j * q (Real.log b)) (x := (_, _)) p
    change S.mirror (_ • x) (_ • (_ • x)) at a
    rw [smul_smul, mul_right_comm _ _ ((-1 : ℝ)^j), ← mul_pow, mul_neg_one] at a
    simpa only [Real.log_neg_eq_log] using a
  | add _ _ i j =>
    filter_upwards [s.mirror, i, j] with _ h i j b
    exact h.add (x := (_, _)) (y := (_, _)) (i b) (j b)
  | congr _ eq i =>
    filter_upwards [eq, i] with _ e i
    rw [e]
    exact i

lemma eval (hx : Hp S w.sub n @x) (s : S.Ok) :
    S.screen.Ok w.sub (w.a ^ n) (x w.a) := by
  induction hx with
  | atom le hx poly =>
    have h := (powMono w.a_sub.bound le).mul_right
      ((polyBound poly (logSlim w)).mono w.slim_le)
    simpa only [mul_one] using s.valid.smul hx.ok h
  | add _ _ i j => exact s.valid.add i j
  | congr _ eq i => exact s.valid.congr i (eq.mono fun h => congrFun h _)

end Hp
end Rig

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma familyOne [FiniteDimensional ℝ P] {G : Screen X}
    (v : G.Valid) {x : Hy X} (hx : G.Ok β M x)
    {f : P → ℝ} (hf : ContDiff ℝ ∞ f) {r : ℝ} :
    G.FamilyOk β M (Metric.ball 0 r) (fun p => f p • x) := by
  have test (b : Budget) : Tests (.unit (Metric.ball 0 r)) b 1 f :=
    tests_unit.mpr fun _ h => .of_compact (isCompact_closedBall 0 r)
      (fun _ _ => hf.contDiffAt) (h.mono fun hp => Metric.ball_subset_closedBall hp)
  have twin : Twin (.unit (Metric.ball 0 r)) β 1 f :=
    ⟨test _, .of_forall (test _)⟩
  simpa only [one_mul] using v.fsmul (v.family hx) twin

/-! ## Charts -/

namespace Space

variable (S w)

/-- Base smallness used for chart columns. -/
def Dot (x : Hy X) := S.screen.Ok .base (dust w) x

def Panel (x : Hy (P → X)) :=
  S.screen.FamilyOk .base (dust w) (Metric.ball 0 1) x

/-- Charts indexed by finite sets of columns. -/
abbrev Frame := Finset {x : Hy X // S.Dot w x}

variable {S w}

def chart (i : S.Frame w) : Hy ((i → ℝ) →ₗ[ℝ] X) :=
  ∑ j : i, (LinearMap.proj j).smulRight j.val.val

lemma chart_apply (i : S.Frame w) [UIdx] (v : i → ℝ) :
    chart i v = ∑ j : i, v j • j.val.val := by
  simp [chart, LinearMap.sum_apply]

lemma Ok.panel (s : S.Ok) (i : S.Frame w) : S.Panel w (fun v => chart i v) := by
  unfold Panel
  simp only [chart_apply]
  exact s.valid.fsum fun j _ => familyOne s.valid j.val.property
    (ContinuousLinearMap.proj j : (i → ℝ) →L[ℝ] ℝ).contDiff

/-- A column occurs on every sufficiently inclusive chart. -/
lemma capture {x : Hy X} (h : S.Dot w x) :
    ∀ᶠ i : S.Frame w in atTop, Ev (∃ v, chart i v = x) := by
  classical
  filter_upwards [eventually_finset_mem_atTop (⟨x, h⟩ : {x : Hy X // S.Dot w x})] with i hi
  let j : i := ⟨_, hi⟩
  refine .of_forall ⟨fun k => if k = j then 1 else 0, ?_⟩
  rw [chart_apply]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact rfl

/-- Reach on sufficiently inclusive charts by order ≥ n curves. -/
def Reach (S : Space X) (w : Scale) (n : ℕ) (x : Hist X) : Prop :=
  ∀ᶠ i : S.Frame w in atTop, Ev (∃ v, Weak n v ∧ ∀ b, chart i (v b) = x b)

namespace Reach

variable {x y : Hist X}

lemma mono (hx : S.Reach w n x) (le : m ≤ n) : S.Reach w m x :=
  Eventually.mono hx fun _ h => h.mono fun ⟨v, a, e⟩ => ⟨v, a.mono le, e⟩

lemma congr (hx : S.Reach w n x) (e : Ev (y = x)) : S.Reach w n y := by
  filter_upwards [hx] with _ h
  filter_upwards [h, e] with _ h e
  rwa [e]

lemma add (hx : S.Reach w n x) (hy : S.Reach w n y) : S.Reach w n (x+y) := by
  filter_upwards [hx, hy] with _ h k
  filter_upwards [h, k] with _ ⟨_, a, e⟩ ⟨_, b, f⟩
  exact ⟨_, a.add b, fun _ => by rw [map_add, e, f]; rfl⟩

lemma smul (hx : S.Reach w n x) (h : Weak m q) :
    S.Reach w (m+n) (fun b => q b • x b) := by
  filter_upwards [hx] with _ k
  filter_upwards [k] with _ ⟨_, a, e⟩
  exact ⟨_, h.smul a, fun _ => by rw [map_smul, e]⟩

/-- A reachable order-one history enters the small range as a germ.
Apply a principle stated externally for hyperpoints to prove an internal germ. -/
lemma germ (hx : S.Reach w 1 x) (s : S.Ok) {q p : Hy (ℝ → Prop)}
    (hq : Ev (∀ᶠ b in 𝓝[≠] 0, q b))
    (step : ∀ b : Hy ℝ, Ev (q b) → S.Dot w (x b) → S.Dot w (x (-b)) → Ev (p b)) :
    Ev (∀ᶠ b in 𝓝[≠] 0, p b) := by
  obtain ⟨i, h⟩ := Eventually.exists hx
  obtain ⟨v, hv⟩ := ev_exists.mp h
  have dot (b : Hy ℝ) (hb : Ev (v b ∈ Metric.ball 0 1)) : S.Dot w (x b) :=
    s.valid.congr (s.valid.slice (s.panel i) hb) (hv.mono fun h => (h.2 b).symm)
  have a : Ev (∀ b, q b → v b ∈ Metric.ball 0 1 → v (-b) ∈ Metric.ball 0 1 → p b) :=
    ev_forall.mpr fun b => ev_imp.mpr fun q' => ev_imp.mpr fun e => ev_imp.mpr fun e' =>
      step b q' (dot b e) (dot (-b) e')
  filter_upwards [hq, hv, a] with _ h ⟨w, _⟩ a
  filter_upwards [h, w.tendsto (Metric.ball_mem_nhds _ zero_lt_one),
    w.comp_neg.tendsto (Metric.ball_mem_nhds _ zero_lt_one)] using a

end Reach

end Space

/-- Spend one order to return to base accuracy. -/
lemma pay {G : Screen X} (v : G.Valid) {x : Hy X} (h : G.Ok w.sub M x)
    (gap : M ≺[w.sub] N) : G.Ok β N x := by
  obtain ⟨C, hc, _, a⟩ := v.tight h (wide_sub w).loose
  have h' : C * M ≺[w.sub] N := by ugrow [gap, hc]
  exact v.mono a (Budget.base_le _) (β.of_bound h'.strict.bound)

lemma payDust {G : Screen X} (v : G.Valid) {x : Hy X} (h : G.Ok w.sub w.a x) :
    G.Ok .base (dust w) x :=
  pay v h (by ugrow [w.a_sub, (dustyUnit w).mono w.slim_le])

/-- At sufficiently large scales in the budget. -/
def Later (β : Budget) (p : Hy ℝ → Prop) : Prop :=
  ∃ M : Hy ℝ, M ≲[β] 1 ∧ Ev (1 ≤ M) ∧ ∀ N : Hy ℝ, Ev (M ≤ N) → p N

lemma Later.now {p : Hy ℝ → Prop} (h : Later β p) :
    ∃ M : Hy ℝ, M ≲[β] 1 ∧ Ev (0 < M) ∧ p M := by
  obtain ⟨M, a, b, h⟩ := h
  exact ⟨M, a, b.mono (fun e => lt_of_lt_of_le zero_lt_one e), h M (.of_forall le_rfl)⟩

lemma Later.mono {p q : Hy ℝ → Prop} (hp : Later β p) (h : ∀ x, p x → q x) : Later β q :=
  let ⟨M, a, b, c⟩ := hp
  ⟨M, a, b, fun N e => h N (c N e)⟩

lemma Later.and {p q : Hy ℝ → Prop} (hp : Later β p) (hq : Later β q) :
    Later β (fun x => p x ∧ q x) := by
  obtain ⟨M, a, b, c⟩ := hp
  obtain ⟨N, g, _, h⟩ := hq
  exact ⟨_, a.max g, b.mono (fun e => e.trans (le_max_left ..)), fun x e =>
    ⟨c x (e.mono fun l => (le_max_left ..).trans l),
     h x (e.mono fun l => (le_max_right ..).trans l)⟩⟩

namespace Space

/-- Both sub and slim can be used for lifts. -/
structure LiftFee (w : Scale) (β : Budget) : Prop where
  loose : Screen.Loose β
  slim : w.slim ≤ β

lemma LiftFee.sub : LiftFee w w.sub := ⟨(wide_sub w).loose, w.slim_le⟩

lemma LiftFee.small : LiftFee w w.slim := ⟨(wide_slim w).loose, le_rfl⟩

lemma normalize (s : S.Ok) (fee : LiftFee w β)
    {x : Hy X} (h : S.screen.Ok β 1 x) {j : ℕ} (pos : 1 ≤ j) :
    Later β (fun N => S.Dot w (N⁻¹ ^ j • x)) := by
  obtain ⟨C, hc, pc, k⟩ := s.valid.tight h fee.loose
  have b : C / dust w ≲[β] 1 := by ugrow [hc, (dustyUnit w).mono fee.slim]
  refine ⟨_, (Budget.Bound.const 1).max b, .of_forall (le_max_left ..), fun N hN => ?_⟩
  have one : Ev (1 ≤ N) := hN.mono fun e => (le_max_left ..).trans e
  have r : N⁻¹ ≲[.base] 1 := by ugrow [one]
  refine s.valid.mono (s.valid.smul k (powMono r pos)) le_rfl ?_
  simp only [pow_one, mul_one]
  have c : Ev (C / dust w ≤ N) := hN.mono fun e => (le_max_right ..).trans e
  ugrow [one, c, pc, dustPos w]

lemma captureOk (s : S.Ok) (fee : LiftFee w β) {x : Hy X} (h : S.screen.Ok β 1 x) :
    ∀ᶠ i : S.Frame w in atTop, Ev (∃ v, chart i v = x) := by
  obtain ⟨M, _, p, d⟩ := (normalize s fee h (le_refl 1)).now
  filter_upwards [capture d] with _ a
  filter_upwards [p, a] with _ p ⟨v, e⟩
  exact ⟨M • v, by rw [map_smul, e, pow_one, smul_inv_smul₀ p.ne']⟩

lemma reachOk (s : S.Ok) {x : Hy X} (h : S.screen.Ok w.sub 1 x) :
    S.Reach w 0 (fun _ => x) := by
  filter_upwards [captureOk s .sub h] with _ a
  exact a.mono fun ⟨v, e⟩ => ⟨_, .const v, fun _ => e⟩

/-! ## Free-log lifts -/

/-- A tiny path based at zero with bounded oscillation degree. Compare `Rig.InTune`. -/
structure Song (S : Space X) (w : Scale) (x : Hy (ℝ → X)) : Prop where
  panel : S.Panel w x
  zero : Ev (x 0 = 0)
  tuned : ∃ k, Ev (∀ y, S.tuned k (x y))

variable {x y : Hist X}

lemma Song.congr (hx : S.Song w x) (s : S.Ok) (e : Ev (y = x)) : S.Song w y where
  panel := s.valid.fcongr hx.panel e
  zero := by
    filter_upwards [hx.zero, e] with _ a e
    rwa [e]
  tuned := by
    obtain ⟨k, h⟩ := hx.tuned
    refine ⟨k, ?_⟩
    filter_upwards [h, e] with _ a e
    rwa [e]

lemma Song.add (hx : S.Song w x) (hy : S.Song w y) (s : S.Ok) : S.Song w (x+y) where
  panel := s.valid.fadd hx.panel hy.panel
  zero := by
    filter_upwards [hx.zero, hy.zero] with _ a b
    rw [Pi.add_apply, a, b, add_zero]
  tuned := by
    obtain ⟨i, a⟩ := hx.tuned
    obtain ⟨j, b⟩ := hy.tuned
    refine ⟨max i j, ?_⟩
    filter_upwards [a, b, s.mono (le_max_left i j), s.mono (le_max_right i j), s.tuned (max i j)]
      with _ a b e f h y using h.add (e _ (a y)) (f _ (b y))

/-- Lift of a raw history to chart coordinates, smooth at zero in the vertical
variable, polynomial in the free log variable. Use ordinary smoothness in chart
coordinates for the trace extraction; for the quantitative estimates in a given
budget go *out* of the chart and use smoothness estimates on raw inputs
(panel condition) after an affordable vertical rescaling. -/
structure LiftAt {i : S.Frame w} (β : Budget) (x : Hist X)
    (v : Hy (ℝ → ℝ → i → ℝ)) : Prop where
  diag : Ev (∀ b, x b = chart i (v (Real.log b) b))
  poly : ∃ d, Ev (∀ b, P1 d (fun r => v r b))
  smooth : Ev (∀ r, v r 0 = 0 ∧ ContDiffAt ℝ ∞ (v r) 0)
  song {r : Hy ℝ} : r ≲[β] 1 → Later β (fun N =>
    S.Song w (fun y => chart i (v r (N⁻¹ * y))))

def Lift (S : Space X) (w : Scale) (β : Budget) (x : Hist X) : Prop :=
  ∀ᶠ i : S.Frame w in atTop, ∃ v : Hy (ℝ → ℝ → i → ℝ), LiftAt β x v

lemma Lift.congr (hx : S.Lift w β x) (e : Ev (y = x)) : S.Lift w β y := by
  filter_upwards [hx] with _ ⟨v, h⟩
  refine ⟨v, { h with diag := ?_ }⟩
  filter_upwards [h.diag, e] with _ a e
  rwa [e]

lemma Lift.add (hx : S.Lift w β x) (hy : S.Lift w β y) (s : S.Ok) : S.Lift w β (x+y) := by
  filter_upwards [hx, hy] with _ ⟨u, h⟩ ⟨v, k⟩
  refine ⟨fun r b => u r b + v r b, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.diag, k.diag] with _ a c b
    rw [Pi.add_apply, a, c, map_add]
  · obtain ⟨i, a⟩ := h.poly
    obtain ⟨j, c⟩ := k.poly
    refine ⟨max i j, ?_⟩
    filter_upwards [a, c] with _ a c b
    exact ((a b).mono (le_max_left ..)).add ((c b).mono (le_max_right ..))
  · filter_upwards [h.smooth, k.smooth] with _ a c r
    exact ⟨by rw [(a r).1, (c r).1, add_zero], (a r).2.add (c r).2⟩
  · intro r hr
    exact ((h.song hr).and (k.song hr)).mono fun N hh =>
      (hh.1.add hh.2 s).congr s (.of_forall (funext fun _ => map_add ..))

lemma songAtom (s : S.Ok) (fee : LiftFee w β) {j : ℕ} (pos : 1 ≤ j)
    {x : Hy X} (hx : Rig.Coeff S β j x) :
    Later β (fun N => S.Song w (fun y => (N⁻¹ * y)^j • x)) := by
  refine (normalize s fee hx.ok pos).mono fun N h => ⟨?_, ?_, ?_⟩
  · exact s.valid.fcongr (familyOne s.valid h (contDiff_id.pow j))
      (.of_forall (funext fun y => by rw [mul_pow, mul_comm, mul_smul]; rfl))
  · exact .of_forall (by intro; rw [mul_zero, zero_pow (Nat.ne_zero_of_lt pos), zero_smul])
  · obtain ⟨k, hk⟩ := hx.tuned
    refine ⟨k, ?_⟩
    filter_upwards [hk, s.tuned k] with _ a c y using c.smul _ a

lemma liftAtom (s : S.Ok) (fee : LiftFee w β) {j : ℕ} (pos : 1 ≤ j)
    {x : Hy X} (hx : Rig.Coeff S β j x) (hq : P1 d q) :
    S.Lift w β (fun b => (b^j * q (Real.log b)) • x) := by
  filter_upwards [captureOk s fee hx.ok] with i h
  obtain ⟨v, e⟩ := ev_exists.mp h
  refine ⟨fun r b => (b^j * q r) • v, ?_, ⟨d, ?_⟩, ?_, ?_⟩
  · exact e.mono fun a _ => by rw [map_smul, a]
  · exact .of_forall fun _ => (hq.const_smul _).smul_const _
  · exact .of_forall fun _ =>
      ⟨by dsimp only; rw [zero_pow (Nat.ne_zero_of_lt pos), zero_mul, zero_smul],
       ((contDiffAt_id.pow _).mul contDiffAt_const).smul contDiffAt_const⟩
  · intro r hr
    exact (songAtom s fee pos (hx.smul s (polyBound hq hr))).mono fun N k =>
      k.congr s (e.mono fun a => funext fun _ => by rw [map_smul, a, mul_smul])

end Space

namespace Rig

open Space
variable {x : Hist X}

lemma Hp.lift (hx : Hp S β 1 @x) (s : S.Ok) (fee : LiftFee w β) : S.Lift w β x := by
  induction hx with
  | atom pos h q => exact liftAtom s fee pos h q
  | add _ _ i j => exact i.add j s
  | congr _ e i => exact i.congr e

lemma Hp.reach (hx : Hp S w.sub n @x) (s : S.Ok) : S.Reach w n x := by
  induction hx with
  | atom le h q =>
    exact ((reachOk s h.ok).smul ((Weak.mon _).mul q.weak_log)).mono le
  | add _ _ i j => exact i.add j
  | congr _ e i => exact i.congr e

lemma Hp.diag {s : Space (Duo X)} {x : Hist (Duo X)}
    (hx : Hp s β n @x)
    (h : ∀ {d : Hy (Duo X)}, s.screen.Ok β 1 d → Ev (Diag d)) :
    Ev (∀ b, Diag (x b)) := by
  unfold Diag
  induction hx with
  | atom _ k _ =>
    filter_upwards [h k.ok] with _ a b
    unfold Diag at a
    rw [Pi.smul_apply, Pi.smul_apply, a]
  | add _ _ i j =>
    filter_upwards [i, j] with _ a c b
    simp only [Pi.add_apply, a, c]
  | congr _ e i =>
    filter_upwards [e, i] with _ e i
    rwa [e]

/-! ## Full input space -/

variable {R : Type} (t : Rig R)

abbrev Input (R : Type) := ℝ × Duo R × Duo R

/-- Scalar screen for cost-weighted frequency. -/
def scalar : Screen ℝ :=
  (Screen.window (.unit Set.univ)).pull (fun p (_ : ℝ) => p * t.cost)

def freq : Space ℝ := ⟨t.scalar, t.scalar, fun _ _ => True, fun _ => fun _ => True⟩

def space : Space (Input R) := t.freq.prod (t.bg.prod t.act)

lemma scalarValid : t.scalar.Valid :=
  .pull .window (.of_forall ⟨fun _ _ => funext fun _ => add_mul ..,
    fun _ _ => funext fun _ => mul_assoc ..⟩)

lemma freqOk : t.freq.Ok :=
  ⟨t.scalarValid, t.scalarValid,
   .of_forall ⟨trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩,
   fun _ => .of_forall ⟨trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩,
   fun _ => .of_forall fun _ _ => trivial⟩

lemma scalarOk {p : Hy ℝ} : t.scalar.Ok β M p ↔ p * t.cost ≲[β] M := by
  rw [scalar, Screen.ok_pull, Screen.ok_window]
  constructor
  · intro h
    have a := (tests_unit.mp h.hi 0 (.of_forall trivial)).val
    exact Budget.Bound.trans (.of_abs_le (.of_forall (abs_abs _).ge)) a
  · intro h
    exact ⟨tests_unit.mpr (fun _ _ => .const h.abs),
      .of_forall (tests_unit.mpr fun _ _ => .const (.const _))⟩

lemma scalarPanel {p : Hy (P → ℝ)}
    (h : t.scalar.FamilyOk β M (Metric.ball 0 1) p) :
    Twin (.unit (Metric.ball 0 1)) β M (fun y => p y * t.cost) := by
  have take {b : Budget} {a : Hy ℝ} {u : Hy (P → ℝ)}
      (k : Exterior.Family (.unit Set.univ) b a (Metric.ball 0 1) (fun x (_ : ℝ) => u x)) :
      Tests (.unit (Metric.ball 0 1)) b a u := by
    refine tests_unit.mpr fun x hx => ?_
    have r : ‖x‖ ≲[b] 1 := .of_le (.of_forall (norm_nonneg _)) (hx.mono fun hx => by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact hx.le)
    exact ((AllJetAt.id r).prodMk (AllJetAt.const (c := fun [UIdx] => (0 : ℝ)) (.const _))).comp_left
      (family_unit.mp k x hx 0 (.of_forall trivial))
  rw [scalar, Screen.familyOk_pull, Screen.familyOk_window] at h
  exact ⟨take h.hi, h.lo.mono fun h => take h⟩

lemma spaceDot {x : Hy (Input R)} (h : t.space.Dot w x) : t.Tiny x.1 x.2.1 x.2.2 :=
  ⟨dust w, dustPos w, dusty w,
   Budget.bound_base.mp (t.scalarOk.mp (Screen.ok_prod.mp h).1),
   Screen.ok_prod.mp (Screen.ok_prod.mp h).2⟩

lemma spacePanel {x : Hy (P → Input R)} (h : t.space.Panel w x) :
    t.Path (fun y => (x y).1) (fun y => (x y).2.1) (fun y => (x y).2.2) :=
  ⟨dust w, dustPos w, dusty w, t.scalarPanel (Screen.familyOk_prod.mp h).1,
   Screen.familyOk_prod.mp (Screen.familyOk_prod.mp h).2⟩

lemma spaceSong [AddCommGroup R] {x : Hy (ℝ → Input R)} (h : t.space.Song w x) :
    t.InTune (fun y => (x y).1) (fun y => (x y).2.1) (fun y => (x y).2.2) where
  path := t.spacePanel h.panel
  zero := h.zero.mono fun e => by rw [e]; exact ⟨rfl, rfl, rfl⟩
  tuned := h.tuned.imp fun _ hk => hk.mono fun h y _ => (h y).2

/-! ## Tag readouts -/

namespace Tag

variable {a : Tag} (z : Spot)

lemma all_zero {u : Output} (h : ∀ a z, (a : Tag).get z u = 0) : u = 0 :=
  funext fun j => Prod.ext (funext fun x => h .mean (j, x, 0)) (Prod.ext
    (funext fun x => h .phase (j, x, 0)) (funext fun p => h .wave (j, p)))

lemma ext {u v : Output} (h : ∀ (a : Tag) z, a.get z u = a.get z v) : u = v :=
  sub_eq_zero.mp (all_zero fun a z => by rw [map_sub, h, sub_self])

lemma get_diff (f : ℝ → Output) : a.get z (diff f) = deriv (fun y => a.get z (f y)) 0 := by
  cases a <;> rfl

lemma get_ydiff (f : ℝ → Output) :
    a.get z (ydiff n f) = iteratedDeriv n (fun y => a.get z (f y)) 0 := by
  cases a <;> rfl

lemma poly {f : ℝ → Output} (h : ∀ (a : Tag) z, P1 d (fun y => a.get z (f y))) :
    P1 d f := by
  refine (pmix_poly (fun i : Fin (d+1) => f i.val)).congr fun r => ext fun a z => ?_
  rw [map_pmix]
  exact pmix_eq (h a z) _

lemma slow {x : Output} (h : SlowZero x) (ha : a ≠ .wave) : a.get z x = 0 := by
  cases a with
  | mean => exact congrFun (h z.1).1 _
  | phase => exact congrFun (h z.1).2 _
  | wave => contradiction

lemma wave_zero {x : Output} (h : WaveZero x) : wave.get z x = 0 := congrFun (h z.1) _

lemma slow_zero {x : Output} (h : ∀ (a : Tag) z, a ≠ .wave → a.get z x = 0) :
    SlowZero x :=
  fun j => ⟨funext fun p => h .mean (j, p, 0) (by decide),
    funext fun p => h .phase (j, p, 0) (by decide)⟩

def wt : Tag → Weight → Spot → ℝ
  | .mean, w, z => w.mean z.2.1
  | .phase, w, z => w.phase z.2.1
  | .wave, w, z => w.wave z.2

end Tag

namespace SmoothOutput

variable {W : Hy Weight} {f : Hy (P → Output)}

lemma all (h : SmoothOutput W f) :
    Ev (∀ y ∈ Metric.ball 0 1, ∀ (a : Tag) z, ContDiffAt ℝ ∞ (fun p => a.get z (f p)) y) := by
  filter_upwards [h.smooth] with _ h y hy a z
  obtain ⟨m, p, w⟩ := h y hy z.1
  cases a with
  | mean => exact m _
  | phase => exact p _
  | wave => exact w _

lemma center (h : SmoothOutput W f) :
    Ev (∀ (a : Tag) z, ContDiffAt ℝ ∞ (fun p => a.get z (f p)) 0) :=
  h.all.mono fun h => h 0 (Metric.mem_ball_self zero_lt_one)

lemma jet (h : SmoothOutput W f) (a : Tag) (j : Bool) (z : Hy (V 4 × ℝ)) (y : Hy P)
    (hy : Ev (y ∈ Metric.ball 0 1)) :
    AllJetAt .base (a.wt W (j, z)) (fun p => a.get (j, z) (f p)) y := by
  cases a with
  | mean => exact h.mean _ _ _ hy
  | phase => exact h.phase _ _ _ hy
  | wave => exact h.wave _ _ _ hy

end SmoothOutput

lemma bound_iff {W : Hy Weight} {x : Hy Output} :
    Bound W β M x ↔ ∀ (a : Tag) (j : Bool) (z : Hy (V 4 × ℝ)),
      ‖a.get (j, z) x‖ ≲[β] M * a.wt W (j, z) :=
  ⟨fun h a j z => by cases a; exact h.mean ..; exact h.phase ..; exact h.wave ..,
   fun h => ⟨fun j p => h .mean j (p, 0), fun j p => h .phase j (p, 0), h .wave⟩⟩

lemma flatBound {f : Hy (ℝ → P)} {x : Hy ℝ} (hx : Ev (x ∈ Metric.ball 0 1))
    (h : ∀ y : Hy ℝ, Ev (y ∈ Metric.ball 0 1) → AllJetAt β M f y) (hz : Ev (Flat n f)) :
    ‖f x‖ ≲[β] x^n * M := by
  have cd : Ev (∀ y ∈ Metric.ball 0 1, ContDiffAt ℝ n f y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => (h y hy n).cd
  obtain ⟨C, hc, _, b⟩ := β.uniform (· ∈ Metric.ball (0 : ℝ) 1)
    (fun y => ‖iteratedFDeriv ℝ n f y‖) (fun _ => M)
    fun y hy => (h y hy n).iter (.of_forall le_rfl)
  have a : Ev (‖f x‖ ≤ (n.factorial : ℝ)⁻¹ * (C * (|x^n * M|))) := by
    filter_upwards [cd, b, hx, hz] with _ c h hx hz
    rw [abs_mul, mul_comm |x^n|, ← mul_assoc C, ← div_eq_inv_mul,
        ← Real.norm_eq_abs (x^n), norm_pow]
    exact Taylor.norm_le_flat (fun _ ht => c _ (segmentBall hx ht))
      (fun _ ht => (le_abs_self _).trans (h _ (segmentBall hx ht))) fun _ => hz.it
  exact .trans (.of_le (.of_forall (norm_nonneg _)) a)
    (.mul_left (.const _) (.mul_left (β.bound_one.mpr hc) (.abs .rfl)))

def FlatOut (n : ℕ) (f : ℝ → Output) :=
  ∀ (a : Tag) z, Flat n (fun y => a.get z (f y))

variable {W : Hy Weight} {f : Hy (ℝ → Output)} {u v : Hy Output}

lemma SmoothOutput.bound (h : SmoothOutput W f) (hz : Ev (FlatOut n f))
    (hx : Ev (M ∈ Metric.ball 0 1)) : Bound W .base (M^n) (f M) :=
  bound_iff.mpr fun a j z => flatBound hx (h.jet a j z) (hz.mono fun h => h _ _)

lemma SmoothOutput.bend (h : SmoothOutput W f)
    (hx : Ev (M ∈ Metric.ball 0 1)) : Bound W .base M (f M - f 0) := by
  refine bound_iff.mpr fun a j z => ?_
  let g : Hy (ℝ → a.Type) := fun y => a.get (j, z) (f y)
  have k : ‖g M - g 0‖ ≲[.base] M^1 * a.wt W (j, z) :=
    flatBound (f := fun y => g y - g 0) hx
      (fun y hy => (h.jet a j z y hy).sub (.const
        (h.jet a j z 0 (.of_forall (Metric.mem_ball_self zero_lt_one))).val))
      (.of_forall (Flat.vacuous.succ (by simp [lead])))
  simpa only [pow_one, map_sub] using k

namespace Bound

lemma mono (h : Bound W β M u) (hb : β ≤ γ) (hm : M ≲[γ] N) :
    Bound W γ N u :=
  bound_iff.mpr fun a j z => ((bound_iff.mp h a j z).mono hb).trans (hm.mul .rfl)

lemma congr (h : Bound W β M u) (e : Ev (v = u)) : Bound W β M v :=
  bound_iff.mpr fun a j z => .trans (.of_ev_eq (e.mono fun k => by rw [k])) (bound_iff.mp h a j z)

lemma add (h : Bound W β M u) (k : Bound W β M v) : Bound W β M (u+v) := by
  refine bound_iff.mpr fun a j z => .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((bound_iff.mp h a j z).add (bound_iff.mp k a j z))
  simp only [map_add]
  exact .of_forall (norm_add_le ..)

end Bound

/-! ## Reading lifted histories -/

def Soft (n : ℕ) (f : ℝ → Output) : Prop :=
  ∀ (a : Tag) z, Weak n (fun b => a.get z (f b))

def Record (n : ℕ) (f c : ℝ → Output) : Prop :=
  ∀ (a : Tag) z, Trace n (fun b => a.get z (f b)) (fun r => a.get z (c r))

section
variable {f g c d : ℝ → Output}

lemma Soft.mono (h : Soft n f) (e : m ≤ n) : Soft m f :=
  fun a z => (h a z).mono e

lemma Soft.move (h : Soft n f) (e : Soft n (g - f)) : Soft n g :=
  fun a z => ((e a z).add (h a z)).congr' fun _ => by rw [Pi.sub_apply, map_sub, sub_add_cancel]

lemma Soft.of_zero (e : f =ᶠ[𝓝[≠] 0] 0) : Soft n f :=
  fun a z => Weak.zero.congr (e.mono fun _ h => by dsimp only; rw [h, Pi.zero_apply, map_zero])

namespace Record

lemma unique (h : Record n f c) (k : Record n f d) : c = d :=
  funext fun r => Tag.ext fun a z => congrFun ((h a z).unique (k a z)) r

lemma soft (h : Record n f c) : Soft n f :=
  fun a z => (h a z).weak

lemma congr (h : Record n f c) (e : f =ᶠ[𝓝[≠] 0] g) : Record n g c :=
  fun a z => (h a z).congr (e.mono fun _ k => congrArg _ k)

lemma move (h : Record n f c) (e : Soft (n+1) (g - f)) : Record n g c :=
  fun a z => (h a z).of_sub (by simpa only [Pi.sub_apply, map_sub] using e a z)

lemma mon (n : ℕ) (x : Output) : Record n (fun b => b^n • x) (fun _ => x) :=
  fun a z => (Trace.monomial n (P1.const (d := 0) (a.get z x))).congr'
    (fun _ => (map_smul ..).symm) (fun _ => rfl)
end Record

def leadOut (n : ℕ) (f : ℝ → Output) : Output :=
  (n.factorial : ℝ)⁻¹ • ydiff n f

lemma Tag.get_leadOut (a : Tag) (z : Spot) :
    a.get z (leadOut n f) = lead n (fun y => a.get z (f y)) := by
  rw [leadOut, map_smul, Tag.get_ydiff]; rfl

lemma FlatOut.dilate (h : FlatOut n f) (c : ℝ) : FlatOut n (fun y => f (c*y)) :=
  fun a z => (h a z).dilate c

lemma leadOut_eq {r : ℝ} (hr : r ≠ 0) :
    leadOut n f =
      ((n.factorial : ℝ)⁻¹ * r^n) • ydiff n (fun y => f (r⁻¹ * y)) := by
  refine Tag.ext fun a z => ?_
  rw [Tag.get_leadOut, lead, map_smul, Tag.get_ydiff,
    dilate (f := fun y => a.get z (f y)), inv_pow, mul_smul,
    smul_inv_smul₀ (pow_ne_zero _ hr)]

lemma extractOutput {ι : Type} [Fintype ι] {p : (ι → ℝ) → Output} {x : ℝ → ℝ → ι → ℝ}
    (hp : ∀ (a : Tag) z, ContDiffAt ℝ ∞ (fun y => a.get z (p y)) 0)
    (hx : ∀ r, x r 0 = 0 ∧ ContDiffAt ℝ ∞ (x r) 0)
    {k : ℕ} (poly : ∀ b, P1 k (fun r => x r b))
    (diag : ∀ b, f b = p (x (Real.log b) b)) (h : Soft n f) :
    let c r := leadOut n (p ∘ x r)
    Record n f c ∧ P1 ((n+1)*k) c ∧ ∀ r, FlatOut n (p ∘ x r) := by
  classical
  obtain rfl := funext diag
  have t a z := extract (hp a z) (fun r => (hx r).1) (fun r => (hx r).2) poly (h a z)
  exact ⟨fun a z => (t a z).2.2.congr' (fun _ => rfl) (fun _ => (a.get_leadOut z).symm),
    Tag.poly fun a z => (t a z).2.1.congr fun _ => (a.get_leadOut z).symm,
    fun r a z => (t a z).1 r⟩
end

/-- Defect evaluated. -/
def read : Hy (Input R → Output) := fun x => t.F x.1 x.2.1 x.2.2

def val (x : Hy (P → Input R)) : Hy (P → Output) := fun y => t.read (x y)

variable [AddCommGroup R] [Module ℝ R]

def Origin (w : Scale) (β : Budget) (n : ℕ) (u : Hy Output) : Prop :=
  ∃ (x : Hist (Input R)) (c : Hy ℝ),
    t.space.Song w x ∧ c ≲[β] 1 ∧ Ev (u = c • ydiff n (t.val x)) ∧ Ev (FlatOut n (t.val x))

variable {t}

omit [Module ℝ R] in
lemma Origin.congr (h : t.Origin w β n u) (e : Ev (v = u)) : t.Origin w β n v :=
  let ⟨x, c, a, b, h, f⟩ := h
  ⟨x, c, a, b, (e.and h).mono (fun h => h.1.trans h.2), f⟩

namespace Runs

variable {K : Key} {π : Projection K R} {C : Cast K.count} {B : Badge R} {Γ : Seed K}
  {χ : Exchange K}
variable (run : t.Runs π Γ C B χ)
include run

lemma ok : t.space.Ok := t.freqOk.prod (run.bg.prod run.act)

lemma output [FiniteDimensional ℝ P] {x : Hy (P → Input R)}
    (h : t.space.Panel K.ω x) : SmoothOutput t.wt (t.val x) :=
  run.smooth.output (t.spacePanel h)

lemma smoothChart (i : t.space.Frame K.ω) :
    Ev (∀ (a : Tag) z, ContDiffAt ℝ ∞ (fun y => a.get z (t.read (chart i y))) 0) :=
  (run.output (run.ok.panel i)).center

variable {x : Hist (Input R)}

/-- In a rig, an order-one input history produces a trace once the defect
is weak of order n. The origin clause lets us use all the estimates and exact
relations available on genuine paths. Also the evaluated estimate holds,
despite no uniformity in the `Weak` assumptions. -/
lemma readout (hx : Hp t.space β 1 x) (fee : LiftFee K.ω β)
    (hw : Ev (Soft n (t.val x))) :
    ∃ (c : Hist Output),
      Ev (Record n (t.val x) c) ∧ (∃ d, Ev (P1 d c)) ∧
      (∀ r : ℝ, t.Origin K.ω β n (c r)) ∧
      (β = K.ω.sub → Bound t.wt K.ω.sub (K.ω.a ^ n) (t.val x K.ω.a)) := by
  obtain ⟨i, v, h⟩ := Eventually.exists (hx.lift run.ok fee)
  let y : Hy (ℝ → ℝ → Output) := fun r b => t.read (chart i (v r b))
  let c : Hist Output := fun r => leadOut n (y r)
  obtain ⟨d, poly⟩ := h.poly
  have pack : Ev (Record n (t.val x) c ∧ P1 ((n+1)*d) c ∧ ∀ r, FlatOut n (y r)) := by
    filter_upwards [run.smoothChart i, h.smooth, poly, h.diag, hw] with _ s a b e w
    exact extractOutput s a b (fun r => congrArg _ (e r)) w
  have flat (r N : Hy ℝ) : Ev (FlatOut n (fun b => y r (N⁻¹*b))) :=
    pack.mono fun p => (p.2.2 _).dilate _
  refine ⟨c, pack.left, ⟨_, pack.right.left⟩, fun r => ?_, ?_⟩
  · obtain ⟨N, a, b, s⟩ := (h.song (Budget.Bound.const r)).now
    have ap : N^n ≲[β] 1 := by simpa only [one_pow] using a.pow n
    exact ⟨_, (n.factorial : ℝ)⁻¹ * N^n, s, .mul_left (.const _) ap,
      b.mono (fun b => leadOut_eq b.ne'), flat r N⟩
  · rintro rfl
    let r : Hy ℝ := Real.log K.ω.a
    obtain ⟨N, a, b, s⟩ := (h.song ((logSlim K.ω).mono K.ω.slim_le)).now
    have little : N * K.ω.a ≺[K.ω.sub] 1 := by ugrow [K.ω.a_sub, a]
    have small : Ev (N * K.ω.a ∈ Metric.ball 0 1) := by simpa using little.strict.lt
    have res := (run.output s.panel).bound (flat r N) small
    refine (res.mono (Budget.base_le _) ((a.mul_left .rfl).pow n)).congr ?_
    filter_upwards [h.diag, b] with _ e b
    dsimp only [val]
    rw [e, inv_mul_cancel_left₀ b.ne']

lemma origin (hx : Hp t.space β 1 x) (fee : LiftFee K.ω β)
    {c : Hist Output} (h : Ev (Record n (t.val x) c)) (r : ℝ) :
    t.Origin K.ω β n (c r) := by
  obtain ⟨_, e, _, orig, _⟩ := run.readout hx fee (h.mono fun h => h.soft)
  exact (orig r).congr ((h.and e).mono fun p => congrFun (p.1.unique p.2) r)

lemma bound (hx : Hp t.space K.ω.sub 1 x)
    (hw : Ev (Soft n (t.val x))) :
    Bound t.wt K.ω.sub (K.ω.a ^ n) (t.val x K.ω.a) :=
  let ⟨_, _, _, _, h⟩ := run.readout hx .sub hw
  h rfl

lemma music (h : t.Origin K.ω β n u) (par : Ev (MirrorOutput u (((-1 : ℝ)^n) • u))) :
    ∃ k, Ev (∀ j x, Musical k n (fun θ => (u j).2.2 (x, θ))) := by
  obtain ⟨x, c, s, _, e, f⟩ := h
  obtain ⟨d, q⟩ := run.smooth.shape (t.spaceSong s)
  refine ⟨(n+1)*d, ?_⟩
  filter_upwards [par, e, f, q] with _ par e f q j p
  refine ⟨?_, ?_, fun θ => (par.wave j p θ).symm⟩
  · rw [e]
    exact ((q j p).trig (n := n) fun θ => f .wave (j, p, θ)).const_smul c
  · rw [e]
    exact (circleMean_smul c _).trans (by
      exact smul_eq_zero.mpr (.inr (meanZero (q j p).smooth (q j p).mean n)))

end Runs

/-! ## Reading parity -/

def Tag.flip : Tag → Spot → Spot
  | .wave, z => (z.1, z.2.1, z.2.2 + Real.pi)
  | _, z => z

lemma mirror_iff {u v : Output} :
    MirrorOutput u v ↔ ∀ (a : Tag) z, a.get z v = a.get (a.flip z) u := by
  constructor
  · intro h a z
    cases a with
    | mean => exact congrFun (h.mean z.1) _
    | phase => exact congrFun (h.phase z.1) _
    | wave => exact h.wave ..
  exact fun h => ⟨fun j => funext fun x => h .mean (j, x, 0),
    fun j => funext fun x => h .phase (j, x, 0), fun j x θ => h .wave (j, x, θ)⟩

lemma MirrorOutput.slow {u : Output} (h : MirrorOutput u (((-1 : ℝ)^n) • u)) (hn : Odd n) :
    SlowZero u := by
  refine Tag.slow_zero fun a z ha => ?_
  have e := mirror_iff.mp h a z
  have hz : a.flip z = z := by cases a <;> first | rfl | contradiction
  rw [hz, hn.neg_one_pow, neg_one_smul, map_neg] at e
  have h' : ((-1 : ℝ) - 1) • a.get z u = 0 := by
    rw [sub_smul, neg_one_smul, one_smul, e, sub_self]
  exact (smul_eq_zero.mp h').resolve_left (by norm_num)

lemma diag_iff {u : Output} :
    Diag u ↔ ∀ (a : Tag) z, a.get (true, z) u = a.get (false, z) u := by
  constructor
  · intro h a z
    cases a
    · exact congrArg (fun v : View => v.1 z.1) h
    · exact congrArg (fun v : View => v.2.1 z.1) h
    · exact congrArg (fun v : View => v.2.2 z) h
  exact fun h => Prod.ext (funext fun x => h .mean (x, 0))
    (Prod.ext (funext fun x => h .phase (x, 0)) (funext fun z => h .wave z))

namespace Record

variable {f c : ℝ → Output}

lemma parity (h : Record n f c) (e : ∀ᶠ b in 𝓝[≠] 0, MirrorOutput (f b) (f (-b))) (r : ℝ) :
    MirrorOutput (c r) (((-1 : ℝ)^n) • c r) := by
  refine mirror_iff.mpr fun a z => ?_
  rw [map_smul]
  exact congrFun (((h a z).comp_neg.congr (e.mono fun _ h => mirror_iff.mp h a z)).unique
    (h a (a.flip z))) r

lemma diag (h : Record n f c) (e : ∀ᶠ b in 𝓝[≠] 0, Diag (f b)) (r : ℝ) : Diag (c r) :=
  diag_iff.mpr fun a z => congrFun (((h a (true, z)).congr
    (e.mono fun _ h => diag_iff.mp h a z)).unique (h a (false, z))) r

end Record
end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Engine
