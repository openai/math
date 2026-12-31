module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Spatial jets: abstract steering

[V H4]. At the ray, solve for a vector-valued smooth jet with twist.
We impose two systems on it, wave-type through all orders and
constraint-type for certain jets too; only mild conditions on the
systems (especially their normal symbols) are needed.
`System.solve`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer

set_option autoImplicit false
open scoped Accelerate FastAdditive

/-!
## Calculus of spatial jets on the ray

Preliminaries to the jet steering argument of V H4. Spatial jets are
represented by actual smooth extensions (smoothness *along* the ray
suffices). Mixed derivatives are recovered from time derivatives of
the jet coefficients. Also a Borel lemma `realize`, for the case we
will need: complex jets with twisted-periodic coefficients.
-/

section
open Extensions

open scoped _root_.ContDiff
open _root_.Filter Topology

namespace Key

instance : Zero Key := ⟨⟨0, 0, 0⟩⟩

def V (k : Key) : Key := { k with v := k.v + 1 }
def A (k : Key) : Key := { k with a := k.a + 1 }
def B (k : Key) : Key := { k with b := k.b + 1 }

/-- Increment in spatial direction (do nothing for time). -/
def up (k : Key) : Fin 4 → Key := ![k, k.V, k.A, k.B]

@[simp] lemma length_word (k : Key) : k.word.length = k.deg := by simp [word, deg, add_assoc]
@[simp] lemma deg_zero : deg 0 = 0 := rfl
@[simp] lemma word_zero : word 0 = [] := rfl
@[simp] lemma deg_V (k : Key) : k.V.deg = k.deg + 1 := by simp only [deg, V]; omega
@[simp] lemma deg_A (k : Key) : k.A.deg = k.deg + 1 := by simp only [deg, A]; omega
@[simp] lemma deg_B (k : Key) : k.B.deg = k.deg + 1 := by simp [deg, B, add_assoc]

lemma deg_up (k : Key) {i : Fin 4} (hi : i ≠ 0) : (k.up i).deg = k.deg + 1 := by
  fin_cases i <;> simp [up] at *

lemma perm_up (k : Key) {i : Fin 4} (hi : i ≠ 0) :
    (k.up i).word.Perm (k.word ++ [i]) := by
  refine List.Perm.trans ?_ (List.perm_append_singleton ..).symm
  fin_cases i
  · exact (hi rfl).elim
  · exact List.Perm.refl _
  · exact List.perm_middle.append_right _
  · exact List.perm_middle

@[elab_as_elim, induction_eliminator]
lemma induction {p : Key → Prop} (zero : p 0)
    (step : ∀ (k : Key) (i : Fin 4), i ≠ 0 → p k → p (k.up i)) (k : Key) : p k := by
  rcases k with ⟨v, a, b⟩
  induction v with
  | succ v ih => exact step _ 1 (by decide) ih
  | zero =>
    induction a with
    | succ a ih => exact step _ 2 (by decide) ih
    | zero =>
      induction b with
      | succ b ih => exact step _ 3 (by decide) ih
      | zero => exact zero

end Key

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {o : X 3} {f g : X 4 → E}

namespace Along

lemma of_cd (hf : ContDiff ℝ ∞ f) : Along o f :=
  fun _ => hf.contDiffAt

lemma const (y : E) : Along o (fun _ => y) := of_cd contDiff_const

lemma zero : Along o (0 : X 4 → E) := const _

lemma of_eq (hf : Along o f) (he : ∀ t, f =ᶠ[𝓝 (X.cons t o)] g) : Along o g :=
  fun t => (hf t).congr (he t).symm

lemma add (hf : Along o f) (hg : Along o g) : Along o (f + g) :=
  fun t => (hf t).add (hg t)

lemma sub (hf : Along o f) (hg : Along o g) : Along o (f - g) :=
  fun t => (hf t).sub (hg t)

lemma clm (hf : Along o f) (A : E →L[ℝ] F) : Along o (fun x => A (f x)) :=
  fun t => (hf t).clm _

lemma app {A : X 4 → E →L[ℝ] F} (hA : Along o A) (hf : Along o f) :
    Along o (fun x => A x (f x)) :=
  fun t => (hA t).clm_apply (hf t)

lemma pds (hf : Along o f) (w : List (Fin 4)) : Along o (pds w f) :=
  fun t => (hf t).pds w le_top

lemma pd (hf : Along o f) (i : Fin 4) : Along o (pd i f) :=
  fun t => (hf t).pd i le_top

lemma ev_diff (hf : Along o f) (t : ℝ) :
    ∀ᶠ x in 𝓝 (X.cons t o), DifferentiableAt ℝ f x :=
  ((hf t).lower (l := 1) le_top).ev (by simp) |>.mono fun _ h => h.diff1

lemma cd_jet (hf : Along o f) (k : Key) : ContDiff ℝ ∞ (jet o k f) := by
  rw [contDiff_iff_contDiffAt]
  exact fun t => (hf.pds k.word t).comp t
    (show ContDiff ℝ ∞ (fun t => X.cons t o) by fun_prop).contDiffAt

end Along

@[simp] lemma jet_base (t : ℝ) : jet o 0 f t = f (X.cons t o) := rfl

lemma jet_of_eq (k : Key) (he : ∀ t, f =ᶠ[𝓝 (X.cons t o)] g) :
    jet o k f = jet o k g :=
  funext fun t => pds_congr k.word (he t)

@[simp] lemma jet_zero (k : Key) : jet o k (0 : X 4 → E) = 0 :=
  funext fun _ => pds_zero _

lemma jet_add (hf : Along o f) (hg : Along o g) (k : Key) :
    jet o k (f+g) = jet o k f + jet o k g :=
  funext fun t => pds_add _ ((hf t).lower le_top) ((hg t).lower le_top)

lemma jet_sub (hf : Along o f) (hg : Along o g) (k : Key) :
    jet o k (f-g) = jet o k f - jet o k g :=
  funext fun t => pds_sub _ ((hf t).lower le_top) ((hg t).lower le_top)

lemma jet_clm (hf : Along o f) (A : E →L[ℝ] F) (k : Key) :
    jet o k (fun x => A (f x)) = fun t => A (jet o k f t) :=
  funext fun t => pds_clm A _ ((hf t).lower le_top)

lemma jet_up (hf : Along o f) (k : Key) {i : Fin 4} (hi : i ≠ 0) :
    jet o (k.up i) f = jet o k (pd i f) := by
  funext t
  unfold jet
  rw [pds_perm (k.perm_up hi) ((hf t).lower le_top), pds_append]; rfl

lemma jet_deriv (hf : Along o f) (k : Key) :
    jet o k (pd 0 f) = deriv (jet o k f) := by
  funext t
  unfold jet
  rw [((hf.pds k.word t).diff le_top).along_time.deriv]
  change _ = pds ([0] ++ k.word) f _
  rw [pds_perm List.perm_append_comm ((hf t).lower le_top), pds_append]; rfl

/-- Vanishing to normal degree `n`. -/
structure Vanish (o : X 3) (n : ℕ) (f : X 4 → E) : Prop where
  along : Along o f
  jet_zero : ∀ k, k.deg < n → jet o k f = 0

namespace Vanish

variable {m n : ℕ}

lemma mono (hf : Vanish o n f) (h : m ≤ n) : Vanish o m f :=
  ⟨hf.along, fun k hk => hf.jet_zero k (hk.trans_le h)⟩

lemma zero : Vanish o n (0 : X 4 → E) :=
  ⟨.zero, fun k _ => Steer.jet_zero k⟩

lemma eq_zero (hf : Vanish o n f) {k : Key} (hk : k.deg < n) (t : ℝ) :
    jet o k f t = 0 :=
  congrFun (hf.jet_zero k hk) t

lemma add (hf : Vanish o n f) (hg : Vanish o n g) : Vanish o n (f+g) := by
  refine ⟨hf.along.add hg.along, fun k hk => ?_⟩
  rw [jet_add hf.along hg.along, hf.jet_zero k hk, hg.jet_zero k hk, add_zero]

lemma sub (hf : Vanish o n f) (hg : Vanish o n g) : Vanish o n (f-g) := by
  refine ⟨hf.along.sub hg.along, fun k hk => ?_⟩
  rw [jet_sub hf.along hg.along, hf.jet_zero k hk, hg.jet_zero k hk, sub_zero]

lemma pd_time (hf : Vanish o n f) : Vanish o n (pd 0 f) := by
  refine ⟨hf.along.pd _, fun k hk => ?_⟩
  rw [jet_deriv hf.along, hf.jet_zero k hk]
  ext t
  simp

lemma pd (hf : Vanish o (n+1) f) (i : Fin 4) : Vanish o n (pd i f) := by
  by_cases hi : i = 0
  · subst i
    exact (hf.mono n.le_succ).pd_time
  refine ⟨hf.along.pd _, fun k hk => ?_⟩
  rw [← jet_up hf.along k hi]
  exact hf.jet_zero _ ((k.deg_up hi).trans_lt (by omega))

lemma jet_app {A : X 4 → E →L[ℝ] F} (hf : Vanish o n f) (hA : Along o A)
    (k : Key) (hk : k.deg ≤ n) (t : ℝ) :
    jet o k (fun x => A x (f x)) t = A (X.cons t o) (jet o k f t) := by
  induction k generalizing n A f with
  | zero => rfl
  | step k i hi ih =>
    rw [k.deg_up hi] at hk
    replace hf := hf.mono hk
    rw [jet_up (hA.app hf.along) k hi, jet_up hf.along k hi]
    have he : ∀ t, StableAttractors.pd i (fun x => A x (f x)) =ᶠ[𝓝 (X.cons t o)]
        (fun x => StableAttractors.pd i A x (f x)) + (fun x => A x (StableAttractors.pd i f x)) :=
      fun t => ((hA.ev_diff t).and (hf.along.ev_diff t)).mono fun _ h => pd_eval i h.1 h.2
    rw [jet_of_eq k he, jet_add ((hA.pd _).app hf.along) (hA.app (hf.along.pd _)), Pi.add_apply,
      ih hf (hA.pd _) (Nat.le_succ _), ih (hf.pd i) hA le_rfl,
      hf.eq_zero (Nat.lt_succ_self _), map_zero, zero_add]

lemma app {A : X 4 → E →L[ℝ] F} (hf : Vanish o n f) (hA : Along o A) :
    Vanish o n (fun x => A x (f x)) := by
  refine ⟨hA.app hf.along, fun k hk => ?_⟩
  funext t
  rw [hf.jet_app hA k hk.le, hf.eq_zero hk, map_zero]
  rfl

/-- Full tape vanishes too. -/
lemma pds (hf : Vanish o n f) (w : List (Fin 4)) (hw : w.length < n) (t : ℝ) :
    pds w f (X.cons t o) = 0 := by
  induction w using List.reverseRecOn generalizing n f with
  | nil => exact hf.eq_zero (k := 0) hw t
  | append_singleton w i ih =>
    rw [List.length_append] at hw
    rw [pds_append]
    exact ih ((hf.mono hw).pd i) (Nat.lt_succ_self _)

end Vanish

/-! ## Twists -/

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {L : ℝ} {z : ℂ}

lemma jet_translate (k : Key) (L : ℝ) (y : X 3) (t : ℝ) :
    jet o k (fun x => f (x + X.cons L y)) t = jet (o+y) k f (t+L) := by
  unfold jet
  rw [pds_comp_add_right]
  dsimp only
  rw [← X.cons_add]

lemma jet_shift (k : Key) (L : ℝ) (t : ℝ) :
    jet o k (fun x => f (x + X.cons L 0)) t = jet o k f (t+L) := by
  rw [jet_translate, add_zero]

variable [NormedSpace ℂ E]

namespace SmoothTw

variable {a : T} {u v : T → E}

lemma zero : SmoothTw a z (0 : T → E) :=
  ⟨contDiff_const, fun _ => (smul_zero z).symm⟩

lemma add (hu : SmoothTw a z u) (hv : SmoothTw a z v) : SmoothTw a z (u+v) :=
  ⟨hu.cd.add hv.cd, fun t => by rw [Pi.add_apply, hu.shift, hv.shift, ← smul_add]; rfl⟩

lemma sub (hu : SmoothTw a z u) (hv : SmoothTw a z v) : SmoothTw a z (u-v) :=
  ⟨hu.cd.sub hv.cd, fun t => by rw [Pi.sub_apply, hu.shift, hv.shift, ← smul_sub]; rfl⟩

end SmoothTw

lemma jet_smul (hf : Along o f) (k : Key) (c : ℂ) :
    jet o k (c • f) = c • jet o k f :=
  jet_clm hf (.lsmul ℝ ℂ c) k

lemma Along.tw (hf : Along o f)
    (he : ∀ t, (fun x => f (x + X.cons L 0)) =ᶠ[𝓝 (X.cons t o)] z • f) :
    JetTw o L z f :=
  ⟨hf, fun k t => by rw [← jet_shift, jet_of_eq k he, jet_smul hf]; rfl⟩

lemma SmoothTw.jetTw (hf : SmoothTw (X.cons L 0) z f) : JetTw o L z f :=
  (Along.of_cd hf.cd).tw (fun _ => Eventually.of_forall hf.shift)

lemma JetTw.smooth (hf : JetTw o L z f) (k : Key) : SmoothTw L z (jet o k f) :=
  ⟨hf.along.cd_jet k, hf.shift k⟩

/-! ## Borel realization

For one prescribed coefficient, multiply the corresponding Taylor
monomial by a spatial bump and shrink the bump as far as needed (`shrink`).
Scale estimates and diagonalization ensure the resulting series defines
a smooth function. It inherits any twist of the coefficients.
-/

namespace Realize
section
omit [NormedSpace ℂ E]

private def sep (u : ℝ → E) (p q r : ℝ → ℝ) (x : X 4) : E :=
  (p (x 1) * q (x 2) * r (x 3)) • u (x 0)

private lemma solo {p : ℝ → E} (hp : ContDiff ℝ ∞ p) (x : X 4) (i j : Fin 4) :
    DifferentiableAt ℝ (fun x => p (x j)) x ∧
      pd i (fun x => p (x j)) x = if j = i then deriv p (x j) else 0 := by
  have h : DifferentiableAt ℝ (fun x => x j) x := differentiable_apply _ _
  have hp' := hp.differentiable (by simp) (x j)
  exact ⟨hp'.comp x h, pd_comp_proj i hp'.hasDerivAt⟩

private lemma pd_sep {u : ℝ → E} {p q r : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    {i : Fin 4} (hi : i ≠ 0) :
    pd i (sep u p q r) =
      sep u (if i = 1 then deriv p else p) (if i = 2 then deriv q else q)
        (if i = 3 then deriv r else r) := by
  funext x
  obtain ⟨a, a'⟩ := solo hu x i 0
  obtain ⟨b, b'⟩ := solo hp x i 1
  obtain ⟨c, c'⟩ := solo hq x i 2
  obtain ⟨d, d'⟩ := solo hr x i 3
  unfold sep
  rw [pd_smul _ ((b.fun_mul c).fun_mul d) a, pd_mul _ (b.fun_mul c) d,
    pd_mul _ b c, a', b', c', d']
  fin_cases i <;> simp at hi ⊢

private lemma jet_sep {u : ℝ → E} {p q r : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (k : Key) (t : ℝ) :
    jet (0 : X 3) k (sep u p q r) t =
      (iteratedDeriv k.v p 0 * iteratedDeriv k.a q 0 * iteratedDeriv k.b r 0) • u t := by
  induction k generalizing p q r with
  | zero =>
    change (p 0 * q 0 * r 0) • u t =
      (iteratedDeriv 0 p 0 * iteratedDeriv 0 q 0 * iteratedDeriv 0 r 0) • u t
    simp
  | step k i hi ih =>
    rw [jet_up (.of_cd (by unfold sep; fun_prop)) k hi, pd_sep hu hp hq hr hi]
    fin_cases i
    · exact (hi rfl).elim
    · change jet 0 k (sep u (deriv p) q r) _ = _
      rw [ih ((contDiff_infty_iff_deriv.mp hp).2) hq hr, ← iteratedDeriv_succ']
      rfl
    · change jet 0 k (sep u p (deriv q) r) _ = _
      rw [ih hp ((contDiff_infty_iff_deriv.mp hq).2) hr, ← iteratedDeriv_succ']
      rfl
    · change jet 0 k (sep u p q (deriv r)) _ = _
      rw [ih hp hq ((contDiff_infty_iff_deriv.mp hr).2), ← iteratedDeriv_succ']
      rfl

private def p (n : ℕ) (x : ℝ) := (n.factorial : ℝ)⁻¹ * x ^ n

private lemma cd_p (n : ℕ) : ContDiff ℝ ∞ (p n) := by unfold p; fun_prop

private lemma p_iter (n m : ℕ) :
    iteratedDeriv n (p m) 0 = if n = m then 1 else 0 := by
  unfold p
  rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_fun_pow_zero]
  split
  · exact inv_mul_cancel₀ (by positivity)
  · simp

private def bump : ContDiffBump (0 : X 3) := default

private def term (i : Key) (u : ℝ → E) (x : X 4) :=
  bump x.tail • sep u (p i.v) (p i.a) (p i.b) x

private lemma cd_term (i : Key) {u : ℝ → E} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (term i u) :=
  (bump.contDiff.comp (by fun_prop)).smul (by unfold sep p; fun_prop)

private def scale (s : ℝ) : X 4 →L[ℝ] X 4 where
  toFun x := X.cons (x 0) (s • x.tail)
  map_add' := by simp [smul_add, X.cons_add]
  map_smul' := by simp [smul_comm s, ← X.cons_smul]
  cont := by fun_prop

private lemma scale_norm {s : ℝ} (hs : 1 ≤ s) : ‖scale s‖ ≤ s := by
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hs)
  intro x
  rw [show scale s x = X.cons (x 0) (s • x.tail) from rfl, X.norm_cons,
    norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs)]
  exact max_le ((norm_le_pi_norm x 0).trans (le_mul_of_one_le_left (norm_nonneg _) hs))
    (mul_le_mul_of_nonneg_left (X.norm_tail_le x) (zero_le_one.trans hs))

private def shrink (s : ℝ) (i : Key) (u : ℝ → E) : X 4 → E :=
  ((s^i.deg)⁻¹) • (term i u ∘ scale s)

private lemma shrink_eq {s : ℝ} (hs : 0 < s) (i : Key) (u : ℝ → E) (x : X 4) :
    shrink s i u x =
      bump (s • x.tail) • sep u (p i.v) (p i.a) (p i.b) x := by
  have pm (m : ℕ) (z : ℝ) : p m (s*z) = s^m * p m z := by
    unfold p; rw [mul_pow, mul_left_comm]
  have tail : (scale s x).tail = s • x.tail := X.tail_cons ..
  rw [shrink, Pi.smul_apply, Function.comp_apply, term, tail]
  change _ • _ • (p _ (s * x 1) * p _ (s * x 2) * p _ (s * x 3)) • u (x 0) = _
  rw [pm, pm, pm, sep]
  simp only [smul_smul, Key.deg, pow_add]
  congr 1
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity)]
  ac_rfl

private lemma jet_shrink (k i : Key) {s : ℝ} (hs : 0 < s) {u : ℝ → E}
    (hu : ContDiff ℝ ∞ u) (t : ℝ) :
    jet 0 k (shrink s i u) t = if k = i then u t else 0 := by
  rw [jet_of_eq k (g := sep u (p i.v) (p i.a) (p i.b)),
      jet_sep hu (cd_p _) (cd_p _) (cd_p _), p_iter, p_iter, p_iter]
  · simp only [Key.ext_iff, and_assoc, ite_mul, one_mul, zero_mul, ite_smul, zero_smul,
      one_smul, ← ite_and]
  · intro t'
    have he : Tendsto (fun x => s • x.tail) (𝓝 (X.cons t' (0 : X 3))) (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_const_smul s |>.comp X.continuous_tail).tendsto
        (X.cons t' (0 : X 3))
    filter_upwards [he.eventually bump.eventuallyEq_one] with x hx
    rw [shrink_eq hs, hx, Pi.one_apply, one_smul]

private lemma bound_term (i : Key) {u : ℝ → E} (hu : ContDiff ℝ ∞ u)
    (h : HasCompactSupport u) (n : ℕ) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (term i u) x‖ ≤ C := by
  have hc : HasCompactSupport (term i u) := by
    refine .of_support_subset_isCompact
      ((h.prod bump.hasCompactSupport).image X.continuous_cons) ?_
    intro x (hx : term i u x ≠ 0)
    refine ⟨(x 0, x.tail), ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩, ?_⟩
    · intro (e : u (x 0) = 0)
      simp [term, sep, e] at hx
    · intro (e : bump x.tail = 0)
      simp [term, e] at hx
    · change X.cons (x 0) x.tail = x
      simp
  exact (hc.iteratedFDeriv n).exists_bound_of_continuous
    ((cd_term i hu).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))

private lemma bound_shrink (i : Key) {u : ℝ → E} (hu : ContDiff ℝ ∞ u)
    (n : ℕ) {C : ℝ} (hC : ∀ x, ‖iteratedFDeriv ℝ n (term i u) x‖ ≤ C)
    {s : ℝ} (hs : 1 ≤ s) (x : X 4) :
    ‖iteratedFDeriv ℝ n (shrink s i u) x‖ ≤ C * s^n / s^i.deg := by
  have hn : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [shrink, iteratedFDeriv_const_smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
    (scale s).iteratedFDeriv_comp_right (cd_term i hu) x hn, div_eq_inv_mul]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hC _) (pow_le_pow_left₀ (norm_nonneg _) (scale_norm hs) _)
      (by positivity) ((norm_nonneg _).trans (hC x))
  · exact (((cd_term i hu).comp (scale s).contDiff).of_le hn).contDiffAt

private lemma key_inj : Function.Injective (fun k : Key => (k.v, k.a, k.b)) := by
  intro i j he
  simpa [Key.ext_iff] using he

private lemma high (n : ℕ) : ∀ᶠ i in cofinite, n < Key.deg i := by
  have h := ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).preimage
    key_inj.injOn
  refine eventually_cofinite.mpr (h.subset ?_)
  intro k (hk : ¬ n < k.deg)
  unfold Key.deg at hk
  change k.v ≤ n ∧ k.a ≤ n ∧ k.b ≤ n
  omega

private lemma choose_scales (C : ℕ → ℕ → Key → ℝ) :
    ∃ s : Key → ℝ, (∀ i, 1 ≤ s i) ∧
      ∀ r n, Summable fun i => C r n i * s i ^ n / s i ^ i.deg := by
  have : Countable Key := key_inj.countable
  cases nonempty_encodable Key
  obtain ⟨d, hd, _, hsum, _⟩ := posSumOfEncodable zero_lt_one Key
  have step (i : Key) : ∃ s, 1 ≤ s ∧
      ∀ r ∈ Finset.range i.deg, ∀ n ∈ Finset.range i.deg, ‖C r n i * s ^ n / s ^ i.deg‖ ≤ d i := by
    apply Eventually.exists (Filter.eventually_ge_atTop (α := ℝ) 1 |>.and ?_)
    refine (eventually_all_finset _).mpr fun r _ => (eventually_all_finset _).mpr fun n hn => ?_
    replace hn := Finset.mem_range.mp hn
    have h : Tendsto (fun s => C r n i / s ^ (i.deg - n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
    filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually (Metric.closedBall_mem_nhds _ (hd i))]
      with s hs hs'
    rw [← div_div_eq_mul_div, div_eq_mul_inv (s^_) _, ← pow_sub₀ _ hs.ne' hn.le,
      ← dist_zero_right]
    exact hs'
  choose s hs h using step
  refine ⟨s, hs, fun r n => hsum.summable.of_norm_bounded_eventually ?_⟩
  filter_upwards [high r, high n] with i hr hn
  exact h i r (Finset.mem_range.mpr hr) n (Finset.mem_range.mpr hn)

variable [CompleteSpace E]

private lemma jet_tsum {g : Key → X 4 → E} {b : ℕ → Key → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hb : ∀ n, Summable (b n))
    (h : ∀ n i x, ‖iteratedFDeriv ℝ n (g i) x‖ ≤ b n i) (k : Key) (t : ℝ) :
    jet 0 k (fun x => ∑' i, g i x) t = ∑' i, jet 0 k (g i) t := by
  have hall := contDiff_tsum hg (fun n _ => hb n) (fun n i x _ => h n i x)
  unfold jet
  rw [pds_eq_iter _ (CAt.lower hall.contDiffAt le_top), iteratedFDeriv_tsum_apply hg
    (fun n _ => hb n) (fun n i x _ => h n i x) le_top]
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ => X 4) E
    (fun i => axis (X 4) (k.word.get i))
  have hs : Summable (fun i => iteratedFDeriv ℝ k.word.length (g i) (X.cons t 0)) :=
    (hb _).of_norm_bounded (fun i => h _ i _)
  refine (ev.map_tsum hs).trans (tsum_congr fun i => ?_)
  exact (pds_eq_iter _ (CAt.lower (hg i).contDiffAt le_top)).symm

private def series (s : Key → ℝ) (a : Key → ℝ → E) (x : X 4) :=
  ∑' i, shrink (s i) i (a i) x

-- Borel realization of countably many compact-time jets using one choice of scales.

private lemma compact_realize (a : ℕ → Key → ℝ → E)
    (ha : ∀ r i, ContDiff ℝ ∞ (a r i)) (hc : ∀ r i, HasCompactSupport (a r i)) :
    ∃ s, (∀ i, 0 < s i) ∧
      ∀ r, ContDiff ℝ ∞ (series s (a r)) ∧ ∀ k t, jet 0 k (series s (a r)) t = a r k t := by
  choose C hC using (fun r n i => bound_term i (ha r i) (hc r i) n)
  obtain ⟨s, hs, hs'⟩ := choose_scales C
  have hs0 i : 0 < s i := zero_lt_one.trans_le (hs i)
  refine ⟨s, hs0, fun r => ?_⟩
  have hg i : ContDiff ℝ ∞ (shrink (s i) i (a r i)) :=
    contDiff_const.smul ((cd_term i (ha r i)).comp (scale _).contDiff)
  have h n i x := bound_shrink i (ha r i) n (hC r n i) (hs i) x
  refine ⟨contDiff_tsum hg (fun n _ => hs' r n) (fun n i x _ => h n i x), fun k t => ?_⟩
  unfold series
  rw [jet_tsum hg (hs' r) h]
  simp_rw [jet_shrink k _ (hs0 _) (ha _ _)]
  simp

private lemma unrestricted (a : Key → ℝ → E) (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    ∃ s, (∀ i, 0 < s i) ∧ ContDiff ℝ ∞ (series s a) ∧
      ∀ k t, jet 0 k (series s a) t = a k t := by
  -- Time localization
  let b (r : ℕ) : ContDiffBump (0 : ℝ) :=
    ⟨r+1, r+2, by positivity, add_lt_add_right (by norm_num) _⟩
  let u r i := (b r : ℝ → ℝ) • a i
  obtain ⟨s, hs, H⟩ := compact_realize u (fun r i => (b r).contDiff.smul (ha i))
    (fun r _ => (b r).hasCompactSupport.smul_right)
  have localize (x : X 4) :
      ∃ r, series s a =ᶠ[𝓝 x] series s (u r) ∧ ∀ i, u r i (x 0) = a i (x 0) := by
    obtain ⟨r, hr⟩ := exists_nat_gt (dist (x 0) 0)
    have h := (b r).eventuallyEq_one_of_mem_ball (hr.trans (lt_add_one _))
    refine ⟨r, ?_, fun i => by simp [u, h.self_of_nhds]⟩
    filter_upwards [(continuous_apply 0).continuousAt.eventually h] with y hy
    apply tsum_congr
    intro i
    simp [shrink_eq (hs i), sep, u, hy]
  refine ⟨s, hs, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    obtain ⟨r, h, _⟩ := localize x
    exact (H r).1.contDiffAt.congr_of_eventuallyEq h
  · intro k t
    obtain ⟨r, h, e⟩ := localize (X.cons t 0)
    exact (pds_congr k.word h).trans (((H r).2 k t).trans (e k))

end
end Realize

open Realize

/-- Borel realization, preserving a twist. -/
theorem realize [CompleteSpace E] (o : X 3)
    {a : Key → ℝ → E} (ha : ∀ i, SmoothTw L z (a i)) :
    ∃ f, SmoothTw (X.cons L 0) z f ∧ ∀ k, jet o k f = a k := by
  obtain ⟨s, hs, cd, hj⟩ := unrestricted a (fun i => (ha i).cd)
  refine ⟨fun x => series s a (x + X.cons 0 (-o)), ⟨cd.comp (by fun_prop), ?_⟩, ?_⟩
  · intro x
    rw [add_right_comm]
    generalize x + X.cons 0 (-o) = y
    unfold series
    rw [← tsum_const_smul'']
    refine tsum_congr fun i => ?_
    simp [shrink_eq (hs i), sep, (ha i).shift, smul_comm z,
      show X.cons L (0 : X 3) 1 = 0 from rfl, show X.cons L (0 : X 3) 2 = 0 from rfl,
      show X.cons L (0 : X 3) 3 = 0 from rfl]
  · intro k
    funext t
    rw [jet_translate, add_neg_cancel, add_zero, hj]

end

/-!
## Steering in normal jets

V H4.2. Here we solve the metric equations on spatial jets; frame
equations are handled subsequently. We use an alternative elementary
elimination instead of symbol exactness. Besides the wave residual we
impose gauge equations up to Cauchy data on the transverse hyperplane
normal to the first angular variable. The subsidiary wave equation
will then enforce the other gauge equations in the Jordan application.
-/

open scoped ContDiff
open Filter Topology

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Normal principal action, stated where mixed angular coefficient vanishes. -/
def WaveTop (o : X 3) (P : (X 4 → E) → (X 4 → E)) (a b : ℝ → ℝ) : Prop :=
  ∀ (k : Key) {h}, Vanish o (k.deg+2) h → jet o k.A.B h = 0 →
    ∀ t, jet o k (P h) t = a t • jet o k.A.A h t + b t • jet o k.B.B h t

structure Maps (o : X 3) (L : ℝ) (z : ℂ) [SMul ℂ E] [SMul ℂ F]
    (R : (X 4 → E) → (X 4 → F)) : Prop where
  twist : ∀ {h}, SmoothTw (X.cons L 0) z h → JetTw o L z (R h)
  sub : ∀ {h g}, Along o h → Along o g →
    ∀ k, jet o k (R (h-g)) = jet o k (R h) - jet o k (R g)

structure UnitCoeff (L : ℝ) (a : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ ∞ a
  per : Function.Periodic a L
  ne : ∀ t, a t ≠ 0

/-- Hypotheses for the solver. `v` is the vertical part of the
first-order constraint symbol (i.e., in spatial direction `1`). -/
structure System (o : X 3) (L : ℝ) (z : ℂ) [SMul ℂ E] [SMul ℂ F]
    (P : (X 4 → E) → (X 4 → E)) (Q : (X 4 → E) → (X 4 → F)) where
  pm : Maps o L z P
  qm : Maps o L z Q
  a : ℝ → ℝ
  b : ℝ → ℝ
  v : ℝ → E → F
  aa : UnitCoeff L a
  bb : UnitCoeff L b
  ptop : WaveTop o P a b
  qtop : ∀ (k : Key) {h}, Vanish o (k.deg+1) h → jet o k.A h = 0 → jet o k.B h = 0 →
    ∀ t, jet o k (Q h) t = v t (jet o k.V h t)
  lift : ∀ {f}, SmoothTw L z f → ∃ g, SmoothTw L z g ∧ ∀ t, v t (g t) = f t

end

namespace Elim

/-!
We pivot with the `aa` or `bb` derivative (angular directions A and B).
When no vertical derivative is involved, the two adjacent free coefficients
can be placed anywhere in the row of angular coefficients. This option
will help pulse any requested Hamiltonian monomial.
-/

def center (c v : ℕ) : ℕ := if v = 0 then c else 0

/-- Which metric jet owns the wave equation at `k`. -/
def pivot (c : ℕ) (k : Key) : Key := if center c k.v ≤ k.a then k.A.A else k.B.B

/-- Distance from the center pair. -/
def cost (c : ℕ) (k : Key) : ℕ := (center c k.v - k.a) + (k.a - (center c k.v + 1))

def before (c : ℕ) (i j : Key) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
    (i.deg, i.v, cost c i) (j.deg, j.v, cost c j)

variable {c : ℕ} {k : Key}

lemma wf (c : ℕ) : WellFounded (before c) :=
  (Nat.lt_wfRel.wf.prod_lex (Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf)).onFun

lemma before_deg {i j : Key} (h : i.deg < j.deg) : before c i j :=
  Prod.lex_def.mpr (.inl h)

lemma before_v : before c k.A k.V ∧ before c k.B k.V := by
  constructor <;>
    exact Prod.lex_def.mpr (.inr ⟨by simp, Prod.lex_def.mpr (.inl (Nat.lt_succ_self _))⟩)

lemma via_cost {i j : Key} (h : cost c i < cost c j) (hd : i.deg = j.deg)
    (hv : i.v = j.v) : before c i j :=
  Prod.lex_def.mpr (.inr ⟨hd, Prod.lex_def.mpr (.inr ⟨hv, h⟩)⟩)

lemma before_pivot :
    (center c k.v ≤ k.a → before c k.A.B k.A.A ∧ before c k.B.B k.A.A) ∧
    (¬ center c k.v ≤ k.a → before c k.A.B k.B.B ∧ before c k.A.A k.B.B) := by
  constructor <;> intro h <;> constructor
  all_goals
    refine via_cost ?_ (by simp) rfl
    simp only [cost, Key.A, Key.B]
    omega

lemma pivot_deg : (pivot c k).deg = k.deg + 2 := by
  unfold pivot; split <;> simp [Nat.add_assoc]

lemma inj (c : ℕ) : Function.Injective (pivot c) := by
  rintro ⟨v, a, b⟩ ⟨v', a', b'⟩
  simp only [pivot]
  split <;> split
  all_goals
    simp only [Key.A, Key.B, Key.mk.injEq]
    rintro ⟨rfl, h, h'⟩
    omega

lemma not_pivot {i : Key} (h : i.a = center c i.v ∨ i.a = center c i.v + 1) :
    i ≠ pivot c k := by
  rintro rfl
  unfold pivot at h
  split at h <;> simp only [Key.A, Key.B] at h <;> omega

lemma v_not_pivot {j : Key} (hj : j.a < 2) : j.V ≠ pivot c k := by
  apply not_pivot
  change j.a = 0 ∨ j.a = 1
  omega

lemma v_inj : Function.Injective Key.V := by
  intro i j h
  simpa [Key.ext_iff, Key.V] using h

end Elim

section
open Elim
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {o : X 3} {P : (X 4 → E) → (X 4 → E)} {a b : ℝ → ℝ}

/-- A formally homogeneous wave equation has zero jets given
zero formal Cauchy data in the first angular variable. -/
theorem WaveTop.zero {h : X 4 → E} (hsym : WaveTop o P a b)
    (ha : ∀ t, a t ≠ 0)
    (hh : Along o h) (he : ∀ k, jet o k (P h) = 0)
    (hd : ∀ k, k.a < 2 → jet o k h = 0) :
    ∀ k, jet o k h = 0 := by
  intro k
  induction k using (wf 0).induction with | h k ih =>
  by_cases hk : k.a < 2
  · exact hd k hk
  obtain ⟨j, rfl⟩ : ∃ j : Key, k = j.A.A :=
    ⟨⟨k.v, k.a-2, k.b⟩, Key.ext rfl (by simp only [Key.A]; omega) rfl⟩
  have hv : Vanish o (j.deg+2) h :=
    ⟨hh, fun i hi => ih i (before_deg (by rw [Key.deg_A, Key.deg_A]; exact hi))⟩
  obtain ⟨h1, h2⟩ := before_pivot (k := j) (c := 0) |>.1 (by simp [center])
  funext t
  have hh := hsym j hv (ih _ h1) t
  rw [he, ih _ h2, Pi.zero_apply, smul_zero, add_zero] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_left (ha t)

end

open Elim

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {o : X 3} {L : ℝ} {z : ℂ}

/-- Given earlier values of the jet, we can choose its value at `i`
so that the demand `D` will be satisfied regardless of future choices. -/
private def Can (o : X 3) (L : ℝ) (z : ℂ) (c : ℕ) (i : Key)
    (D : (X 4 → E) → Prop) : Prop :=
  ∀ h, SmoothTw (X.cons L 0) z h →
    ∃ u, SmoothTw L z u ∧
      ∀ g, SmoothTw (X.cons L 0) z g →
        (∀ j, before c j i → jet o j g = jet o j h) →
        jet o i g = u → D g

/-- Well-founded choice of individual jet coefficients. -/
private lemma triangular [CompleteSpace E] (c : ℕ) (D : Key → (X 4 → E) → Prop)
    (hs : ∀ i, Can o L z c i (D i)) :
    ∃ h, SmoothTw (X.cons L 0) z h ∧ ∀ i, D i h := by
  classical
  let U := {u : ℝ → E // SmoothTw L z u}
  have step (i : Key) (a : ∀ j, before c j i → U) :
      ∃ u : U, ∀ g, SmoothTw (X.cons L 0) z g →
        (∀ j (hj : before c j i), jet o j g = (a j hj).val) → jet o i g = u.val → D i g := by
    let e (j : Key) : U := if hj : before c j i then a j hj else ⟨0, .zero⟩
    obtain ⟨h, hh, eh⟩ := realize o (fun j => (e j).property)
    obtain ⟨u, hu, eu⟩ := hs i h hh
    refine ⟨⟨u, hu⟩, fun g hg eg => eu g hg (fun j hj => ?_)⟩
    rw [eg j hj, eh j, show e j = a j hj by simp [e, hj]]
  choose R hR using step
  let s := (wf c).fix (C := fun _ => U) R
  obtain ⟨h, hh, eh⟩ := realize o (fun j => (s j).property)
  refine ⟨h, hh, fun i => hR i (fun j _ => s j) h hh (fun j _ => eh j) ?_⟩
  exact (eh i).trans (congrArg Subtype.val ((wf c).fix_eq (C := fun _ => U) R i))

lemma UnitCoeff.lift {a : ℝ → ℝ} (ha : UnitCoeff L a)
    {u : ℝ → E} (hu : SmoothTw L z u) :
    ∃ v, SmoothTw L z v ∧ ∀ t, a t • v t = u t := by
  refine ⟨fun t => (a t)⁻¹ • u t, ⟨(ha.cd.inv ha.ne).smul hu.cd, ?_⟩,
    fun t => smul_inv_smul₀ (ha.ne _) _⟩
  intro t; rw [ha.per t, hu.shift, smul_comm]

private lemma Can.mono {c : ℕ} {i : Key} {D D' : (X 4 → E) → Prop}
    (hd : Can o L z c i D) (hm : ∀ g, D g → D' g) : Can o L z c i D' := by
  intro h hh
  obtain ⟨u, hu, eu⟩ := hd h hh
  exact ⟨u, hu, fun g hg he he' => hm g (eu g hg he he')⟩

private lemma Can.assign {c : ℕ} {i : Key} {u : ℝ → E} (hu : SmoothTw L z u) :
    Can o L z c i (fun g => jet o i g = u) :=
  fun _ _ => ⟨u, hu, fun _ _ _ => id⟩

private lemma step {c : ℕ} {i k : Key} {R : (X 4 → E) → X 4 → F}
    (hr : Maps o L z R) (A : ℝ → E → F)
    (top : ∀ h, Vanish o i.deg h → (∀ j, before c j i → jet o j h = 0) →
      ∀ t, jet o k (R h) t = A t (jet o i h t))
    (lift : ∀ u, SmoothTw L z u → ∃ v, SmoothTw L z v ∧ ∀ t, A t (v t) = u t)
    {w} (hw : SmoothTw L z w) :
    Can o L z c i (fun g => jet o k (R g) = w) := by
  intro h hh
  obtain ⟨v, hv, ev⟩ := lift _ (hw.sub ((hr.twist hh).smooth k))
  refine ⟨v + jet o i h, hv.add (hh.jetTw.smooth i), fun g hg he he' => ?_⟩
  have h1 := hh.jetTw (o := o) |>.along
  have h2 := hg.jetTw (o := o) |>.along
  have zl (j) (hj : before c j i) : jet o j (g-h) = 0 := by
    rw [jet_sub h2 h1, he j hj, sub_self]
  suffices jet o k (R g) - jet o k (R h) = w - jet o k (R h) from sub_left_inj.mp this
  rw [← hr.sub h2 h1]
  funext t
  rw [top _ ⟨h2.sub h1, fun j hj => zl j (before_deg hj)⟩ zl,
      jet_sub h2 h1, he', add_sub_cancel_right]
  exact ev t

variable {P : (X 4 → E) → X 4 → E} {Q : (X 4 → E) → X 4 → F}

namespace System

variable (s : System o L z P Q) (c : ℕ)
include s

private lemma qstep (k : Key) {w} (hw : SmoothTw L z w) :
    Can o L z c k.V (fun g => jet o k (Q g) = w) :=
  step s.qm s.v
    (fun _ hv hz => s.qtop k (Key.deg_V k ▸ hv) (hz _ before_v.1) (hz _ before_v.2))
    (fun _ => s.lift) hw

private lemma pstep (k : Key) {w} (hw : SmoothTw L z w) :
    Can o L z c (pivot c k) (fun g => jet o k (P g) = w) := by
  unfold pivot
  split
  next hk =>
    obtain ⟨h1, h2⟩ := before_pivot.1 hk
    refine step s.pm (fun t x => s.a t • x) ?_ (fun _ => s.aa.lift) hw
    intro h hv hz t
    rw [Key.deg_A, Key.deg_A] at hv
    rw [s.ptop k hv (hz _ h1), hz _ h2, Pi.zero_apply, smul_zero, add_zero]
  next hk =>
    obtain ⟨h1, h2⟩ := before_pivot.2 hk
    refine step s.pm (fun t x => s.b t • x) ?_ (fun _ => s.bb.lift) hw
    intro h hv hz t
    rw [Key.deg_B, Key.deg_B] at hv
    rw [s.ptop k hv (hz _ h1), hz _ h2, Pi.zero_apply, smul_zero, zero_add]

private lemma v_zero (t : ℝ) : s.v t 0 = 0 := by
  have h := s.qtop 0 .zero (jet_zero _) (jet_zero _) t
  have e := s.qm.sub .zero .zero 0
  rw [sub_self, sub_self] at e
  rw [jet_zero, e] at h
  exact h.symm

/-- Group the demands owned by coefficient `i`. -/
private def Need (o : X 3)
    (P : (X 4 → E) → X 4 → E) (Q : (X 4 → E) → X 4 → F) (c : ℕ)
    (p : Key → ℝ → E) (q : Key → ℝ → F) (u : Key → ℝ → E)
    (i : Key) (g : X 4 → E) : Prop :=
  (∀ k, i = pivot c k → jet o k (P g) = p k) ∧
  (∀ k, i = k.V → k.a < 2 → jet o k (Q g) = q k) ∧
  (i.v = 0 → (i.a = center c i.v ∨ i.a = center c i.v + 1) → jet o i g = u i)

variable {p u : Key → ℝ → E} {q : Key → ℝ → F}

private lemma can (hp : ∀ k, SmoothTw L z (p k)) (hq : ∀ k, SmoothTw L z (q k))
    (hu : ∀ i, SmoothTw L z (u i)) (i : Key) :
    Can o L z c i (Need o P Q c p q u i) := by
  by_cases h : ∃ k, i = pivot c k
  · obtain ⟨k, rfl⟩ := h
    refine (s.pstep c k (hp k)).mono (fun _ he => ⟨fun j hj => ?_,
      fun j hj hj' => (v_not_pivot hj' hj.symm).elim,
      fun _ hf => (not_pivot hf rfl).elim⟩)
    exact (inj c hj) ▸ he
  by_cases h' : ∃ k : Key, i = k.V ∧ k.a < 2
  · obtain ⟨k, rfl, _⟩ := h'
    refine (s.qstep c k (hq k)).mono (fun _ he =>
      ⟨fun j hj => (h ⟨_, hj⟩).elim, fun j hj _ => v_inj hj ▸ he,
        fun hv => (Nat.succ_ne_zero k.v hv).elim⟩)
  refine (Can.assign (hu i)).mono (fun _ he =>
    ⟨fun j hj => (h ⟨_, hj⟩).elim, fun j hj hj' => (h' ⟨_, hj, hj'⟩).elim, fun _ _ => he⟩)

variable [CompleteSpace E]

/-- Solve with perturbation starting in degree `d`. Among the pure
angular coefficients at that degree, we can prescribe two
adjacent ones (those with A exponents c and c+1). -/
theorem solve (d : ℕ)
    (hp : ∀ k, SmoothTw L z (p k)) (hp₀ : ∀ k : Key, k.deg+2 < d → p k = 0)
    (hq : ∀ k, SmoothTw L z (q k)) (hq₀ : ∀ k : Key, k.deg+1 < d → q k = 0)
    (hu : ∀ i, SmoothTw L z (u i)) :
    ∃ h, SmoothTw (X.cons L 0) z h ∧
      (∀ k, jet o k (P h) = p k) ∧
      (∀ k, k.a < 2 → jet o k (Q h) = q k) ∧
      Vanish o d h ∧
      ∀ k : Key, k.deg = d → k.v = 0 → (k.a = c ∨ k.a = c+1) → jet o k h = u k := by
  let D (i : Key) : (X 4 → E) → Prop :=
    if i.deg < d then (fun g => jet o i g = 0)
    else Need o P Q c p q u i
  have hd i : Can o L z c i (D i) := by
    unfold D
    split
    · exact Can.assign .zero
    · exact s.can c hp hq hu i
  obtain ⟨h, hh, eh⟩ := triangular c D hd
  have hv : Vanish o d h := by
    refine ⟨.of_cd hh.cd, fun i hi => ?_⟩
    simpa [D, hi] using eh i
  have need (i : Key) (hi : d ≤ i.deg) :
      Need o P Q c p q u i h := by
    simpa [D, hi.not_gt] using eh i
  refine ⟨h, hh, ?_, ?_, hv, ?_⟩
  · intro k
    by_cases hk : k.deg+2 < d
    · rw [hp₀ k hk]
      funext t
      rw [s.ptop k (hv.mono hk.le) (hv.jet_zero _ (by rw [Key.deg_B, Key.deg_A]; exact hk)),
        hv.eq_zero (k := k.A.A) (by rw [Key.deg_A, Key.deg_A]; exact hk),
        hv.eq_zero (k := k.B.B) (by rw [Key.deg_B, Key.deg_B]; exact hk),
        smul_zero, smul_zero, zero_add]
      rfl
    · exact (need (pivot c k) (by rw [pivot_deg]; exact le_of_not_gt hk)).1 _ rfl
  · intro k hk
    by_cases hk' : k.deg+1 < d
    · rw [hq₀ k hk']
      funext t
      rw [s.qtop k (hv.mono hk'.le) (hv.jet_zero _ (by rw [Key.deg_A]; exact hk'))
            (hv.jet_zero _ (by rw [Key.deg_B]; exact hk')),
          hv.eq_zero (k := k.V) (by rw [Key.deg_V]; exact hk'), s.v_zero]
      rfl
    · exact (need k.V (by rw [Key.deg_V]; exact le_of_not_gt hk')).2.1 _ rfl hk
  · intro k hk hv hc
    refine (need k hk.ge).2.2 hv ?_
    simpa [center, hv] using hc

end System

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer
