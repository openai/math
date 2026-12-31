module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovPlane
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Nodes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcAttain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Asym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.Analysis.Calculus.FDeriv.Mul
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Turning Gaussian moments into richness tests

Internal to `First.Curvature`.

Take an empirical distribution along a continuous path S, all its moments
close to (possibly degenerate) Gaussian moments. Suppose F is a tame
homogeneous polynomial not vanishing identically on the spectral span.
Then F isn't identically zero along S. And if its mean vanishes, F takes both signs.
All of this in an asymptotic setting: vanishing and closeness are up to
power-small errors (`Tiny`), sizes are at most subpower (`K.Bd 0`).

The argument uses the Gaussian moment recurrence in the form of an
integration-by-parts identity. Vanishing propagates along the covariance
range.

The main conclusions `Wick.test`, `Wick.positive`, `Wick.negative` are
abstract (not tied to any particular spectral model).

Then for the `Spectrum` and `HasLine` of `First.Cov.Plane` we show:

* The `Wick` hypothesis follows from the short-line moment test (`of_line`).
* Bright-frequency modes are reachable in the spectral span (`Base.reach`).
* If a quadratic vanishes on spectral modes, then it is mean-zero
  under the empirical distribution (`Base.mean`).
* Even real exponential jet data are reachable, by radial interpolation
  from oscillatory modes (`reach_tone`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Glint

noncomputable section
open scoped Dominance Est
set_option autoImplicit false
open scoped Accelerate FastAdditive

section
open scoped EvRW

open Stat

variable {K : Scale} {ι : Type}

/-! ## Power-small errors -/

section Tiny
variable {V : Type} [SeminormedAddCommGroup V] {x y : ℋ V}

abbrev Tiny (K : Scale) (x : ℋ V) := ¬ K.Lo 0 x

theorem Tiny.zero : Tiny K (V := V) 0 := by dominance

theorem Tiny.bd (h : Tiny K x) : K.Bd 0 x := by dominance

theorem Tiny.add (hx : Tiny K x) (hy : Tiny K y) : Tiny K (x+y) := by dominance

theorem Tiny.sub (hx : Tiny K x) (hy : Tiny K y) : Tiny K (x-y) := by dominance

theorem Tiny.congr (hx : Tiny K x) (e : Ev (x = y)) : Tiny K y := by
  evrw [← e]; exact hx

theorem Tiny.congr' (hx : Tiny K x) (e : ∀ [Cur], x = y) : Tiny K y :=
  hx.congr (.of_forall @e)

theorem Tiny.of_zero (e : Ev (x = 0)) : Tiny K x := by evrw [e]; exact .zero

theorem Tiny.mul {x y : ℋ ℝ} (hx : Tiny K x) (hy : K.Bd 0 y) :
    Tiny K (x*y) := by dominance

theorem Tiny.rmul {x y : ℋ ℝ} (hx : Tiny K y) (hy : K.Bd 0 x) :
    Tiny K (x*y) := by dominance

theorem Tiny.sum {α : Type} {s : Finset α} {x : ℋ (α → V)}
    (h : ∀ i, Tiny K (x i)) : Tiny K (∑ i ∈ s, x i) :=
  seq_sum_induction _ .add .zero (fun i _ => h i)

end Tiny

/-! ## Tame homogeneous polynomials -/

def mn (l : List ι) (z : ι → ℝ) : ℝ := (l.map z).prod

lemma mn_cons (i : ι) (l : List ι) :
    mn (i::l) = (fun z => z i) * mn l := by ext; simp [mn]

/-- Homogeneous polynomial of degree d with tame coefficients.
This presentation makes linearity arguments very simple. -/
inductive Hom (K : Scale) (d : ℕ) : ℋ ((ι → ℝ) → ℝ) → Prop
  | zero : Hom K d 0
  | single (l : List ι) (h : l.length = d) : Hom K d (mn l)
  | add {F G : ℋ ((ι → ℝ) → ℝ)} : Hom K d F → Hom K d G → Hom K d (F + G)
  | smul {c : ℋ ℝ} {F : ℋ ((ι → ℝ) → ℝ)} : K.Bd 0 c → Hom K d F → Hom K d (c • F)

variable {d e : ℕ} {F G : ℋ ((ι → ℝ) → ℝ)}
local notation "V" => (ι → ℝ)

namespace Hom

theorem congr (hf : Hom K d @F) (h : ∀ [Cur] x, F x = G x) :
    Hom K d G := (funext (fun i => funext (@h i)) : @F = @G) ▸ hf

theorem var (i : ι) : Hom K 1 (fun z => z i) :=
  (single [i] rfl).congr (by simp [mn])

theorem one : Hom K 0 (ι := ι) 1 :=
  single [] rfl

theorem sum {α : Type} {s : Finset α} {f : ℋ (α → V → ℝ)}
    (h : ∀ i, Hom K d (f i)) : Hom K d (∑ i ∈ s, f i) :=
  seq_sum_induction _ .add .zero (fun i _ => h i)

theorem fun_sum {α : Type} {s : Finset α} {f : ℋ (α → V → ℝ)}
    (h : ∀ i, Hom K d (f i)) : Hom K d (fun z => ∑ i ∈ s, f i z) :=
  (sum h (s := s)).congr (by simp)

theorem sub (hf : Hom K d @F) (hg : Hom K d @G) : Hom K d (F-G) :=
  (hf.add (smul (c := -1) (by dominance) hg)).congr (by simp [sub_eq_add_neg])

theorem mul (hf : Hom K d @F) (hg : Hom K e @G) : Hom K (d+e) (F*G) := by
  induction hf with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ ih jh => simp only [add_mul]; exact ih.add jh
  | smul hc _ ih => simp only [smul_mul_assoc]; exact smul hc ih
  | single l h =>
    induction hg with
    | zero => simp only [mul_zero]; exact .zero
    | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
    | smul hc _ ih => simp only [mul_smul_comm]; exact smul hc ih
    | single l' h' =>
      exact (single (l++l') (by simp [h, h'])).congr (by simp [mn])

theorem fun_prod {α : Type} {s : Finset α} {f : ℋ (α → V → ℝ)}
    (h : ∀ i, Hom K d (f i)) : Hom K (s.card*d) (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.card_empty, zero_mul]; exact .one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rw [add_comm s.card, add_mul, one_mul]
    exact (h i).mul ih

theorem constant (hf : Hom K 0 @F) : ∀ [Cur] x y, F x = F y := by
  induction hf with
  | zero => intros; rfl
  | single l h => simp only [List.length_eq_zero_iff] at h; subst l; intros; rfl
  | add _ _ hf hg =>
    intro _ x y
    simp only [Pi.add_apply, hf x y, hg x y]
  | smul _ _ hf =>
    intro _ x y
    simp only [Pi.smul_apply, hf x y]

end Hom

variable [Fintype ι] {v : ℋ (ι → ℝ)}

open scoped EstAuto

theorem Hom.bd (hf : Hom K d @F) (hv : K.Bd 0 v) : K.Bd 0 (F v) := by
  induction hf with
  | zero => exact .zero
  | single l h =>
    clear h
    induction l with
    | nil => simp only [mn, List.map_nil, List.prod_nil]; dominance
    | cons i l ih => simp only [mn_cons, Pi.mul_apply]; est
  | add _ _ hf hg => exact hf.add hg
  | smul hc _ ih => simp only [Pi.smul_apply]; dominance

/-! Directional derivatives. Hamel extensions for clean linear maps. -/

local notation "dir" => Hamel.dir (E := V) (F := ℝ) ℝ

lemma diff_mn (l : List ι) : Differentiable ℝ (mn l) := by
  induction l with
  | nil => exact differentiable_const _
  | cons i l ih =>
    rw [mn_cons]; exact (differentiable_apply i).mul ih

theorem Hom.diff (hf : Hom K d @F) : ∀ [Cur], Differentiable ℝ F := by
  induction hf with
  | zero => intro; exact differentiable_const _
  | single l _ => intro; exact diff_mn l
  | add _ _ hf hg => intro; exact hf.add hg
  | smul _ _ hf => intro; exact hf.const_smul _

lemma dir_mul (v : V) {f g : V → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dir v (f*g) = dir v f * g + f * dir v g := by
  ext z
  simp only [Hamel.dir_apply, Pi.add_apply, Pi.mul_apply]
  rw [Hamel.fderiv_eq ℝ ((hf.mul hg) z), Hamel.fderiv_eq ℝ (hf z), Hamel.fderiv_eq ℝ (hg z),
    fderiv_mul (hf z) (hg z)]
  simp [mul_comm, add_comm]

lemma dir_nil (v : V) : dir v (mn []) = 0 := by
  ext z
  change dir v (fun _ => 1) z = 0
  rw [Hamel.dir_apply, Hamel.fderiv_eq ℝ (differentiableAt_const _)]
  simp

lemma dir_var (v : V) (i : ι) : dir v (fun z => z i) = fun _ => v i := by
  ext z
  rw [Hamel.dir_apply, Hamel.fderiv_eq ℝ ((differentiable_apply i) z),
    (hasFDerivAt_apply i z).fderiv]
  rfl

lemma dir_mn (v : V) (l : List ι) :
    dir v (mn l) = ∑ j : Fin l.length, v (l.get j) • mn (l.eraseIdx j) := by
  induction l with
  | nil => simp [dir_nil]
  | cons i l ih =>
    rw [mn_cons, dir_mul v (differentiable_apply _) (diff_mn _), dir_var, ih, Finset.mul_sum]
    conv_rhs => erw [Fin.sum_univ_succ]
    refine congrArg₂ (·+·) rfl ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mn_cons]

lemma euler_mn (v : V) (l : List ι) :
    dir v (mn l) v = l.length * mn l v := by
  induction l with
  | nil => simp [dir_nil]
  | cons i l ih =>
    rw [mn_cons, dir_mul v (differentiable_apply _) (diff_mn _), dir_var]
    simp only [Pi.add_apply, Pi.mul_apply, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

lemma Hom.euler (hf : Hom K d @F) : ∀ [Cur] v, dir v F v = d * F v := by
  induction hf with
  | zero => intros; simp
  | single l h => intros; rw [← h, euler_mn]
  | add _ _ h h' => intros; simp [h, h', mul_add]
  | smul _ _ h => intros; simp [h, mul_left_comm]

lemma Hom.tangent (hf : Hom K d @F) (hv : K.Bd 0 v) :
    Hom K (d - 1) (dir v F) := by
  induction hf with
  | zero => simp only [LinearMap.map_zero]; exact .zero
  | single l h =>
    simp only [dir_mn]
    refine .sum fun j => .smul (by est) (.single _ ?_)
    rw [List.length_eraseIdx_of_lt j.isLt, h]
  | add _ _ ih jh => simp only [map_add]; exact ih.add jh
  | smul hc _ ih => simp only [map_smul]; exact .smul hc ih

/-! ## Empirical distribution -/

open Set MeasureTheory

/-- Empirical mean extended to a linear functional. -/
def emp (S : ℝ → V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  (Hamel.integral (volume.restrict (Ioc 0 1))).comp (LinearMap.funLeft ℝ ℝ S)

omit [Fintype ι] in
theorem emp_eq {S : ℝ → V} (hS : ContinuousOn S (Icc 0 1)) {f : V → ℝ}
    (hf : Continuous f) :
    emp S f = ∫ t in (0 : ℝ)..1, f (S t) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply Hamel.integral_eq
  exact (hf.comp_continuousOn hS).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

variable {S : ℋ (ℝ → ι → ℝ)} {M : ℋ (ι → ι → ℝ)}

omit [Fintype ι] in
lemma emp_value (hS : Ev (ContinuousOn S (Icc 0 1))) (hf : Ev (Continuous F)) :
    ∃ t : ℋ ℝ, Ev (t ∈ Ioo 0 1) ∧ Ev (F (S t) = emp S F) := by
  suffices h : Ev (∃ t ∈ Ioo 0 1, F (S t) = emp S F) from Ev.exists_and.mp h
  evt [hS, hf] with hs hf
  rw [emp_eq hs hf]
  have h := hf.comp_continuousOn hs
  rw [← uIcc_of_le zero_le_one] at h
  simpa [average_eq, measureReal_def, intervalIntegral.integral_of_le zero_le_one] using
    exists_eq_interval_average zero_ne_one h

/-- Continuous sample path with moments matching Gaussian ones up to tiny error. -/
structure Wick (K : Scale) (S : ℋ (ℝ → V)) (M : ℋ (ι → V)) : Prop where
  cts : Ev (ContinuousOn S (Icc 0 1))
  bounded : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) → K.Bd 0 (S t)
  moments : ∀ l, Tiny K (emp S (mn l) - PairMom M l)

lemma Hom.cts (hf : Hom K d F) : Ev (Continuous F) := by evt []; exact hf.diff.continuous

namespace Wick

lemma interior {t : ℋ ℝ} (h : Wick K S M) (ht : Ev (t ∈ Ioo 0 1)) : K.Bd 0 (S t) :=
  h.bounded _ (by evt [ht]; exact Set.Ioo_subset_Icc_self ht)

lemma bd (h : Wick K S M) (hf : Hom K d F) : K.Bd 0 (emp S F) := by
  obtain ⟨t, ht, he⟩ := emp_value h.cts hf.cts
  evrw [← he]
  exact hf.bd (h.interior ht)

lemma covariance (h : Wick K S M) (i j : ι) :
    Tiny K (emp S (mn [i, j]) - M i j) := by
  refine (h.moments [i, j]).congr' ?_
  intro
  rw [PairMom_cons]
  erw [Fin.sum_univ_one]
  simp

lemma coeff (h : Wick K S M) (i j : ι) : K.Bd 0 (M i j) := by
  dominance only [h.covariance i j, h.bd (.single [i, j] rfl)]

lemma row (h : Wick K S M) (i : ι) : K.Bd 0 (M i) := by
  exact .pi (h.coeff i)

local notation "X_" i:max => (fun z : V => z i)

/-- The Gaussian integration by parts identity, up to power-small error. -/
lemma stein (h : Wick K S M) (hf : Hom K d @F) (i : ι) :
    Tiny K (emp S (dir (M i) F) - emp S (X_ i * F)) := by
  induction hf with
  | zero => simp only [LinearMap.map_zero, mul_zero, sub_self]; exact .zero
  | add _ _ ih jh =>
    exact (ih.add jh).congr' (by intro; rw [mul_add]; simp only [map_add]; ring)
  | smul hc _ ih =>
    simp only [mul_smul_comm, map_smul, smul_eq_mul, ← mul_sub]
    exact ih.rmul hc
  | single l _ =>
    simp only [← mn_cons, dir_mn, map_sum, map_smul, smul_eq_mul]
    have hm : Tiny K (∑ j : Fin l.length,
        M i (l.get j) * (emp S (mn (l.eraseIdx j)) - PairMom M (l.eraseIdx j))) :=
      .sum fun j => (h.moments _).rmul (h.coeff _ _)
    simp only [mul_sub, Finset.sum_sub_distrib] at hm
    have hm' := h.moments (i::l)
    simp only [PairMom_cons] at hm'
    exact (hm.sub hm').congr' (by intro; exact sub_sub_sub_cancel_right ..)

end Wick

/-! ## Reachability

This plays the role of membership in the range of the covariance operator.
We use the dual formulation. -/

structure Reach (K : Scale) (M : ℋ (ι → V)) (v : ℋ V) : Prop where
  bd : K.Bd 0 v
  dual : ∀ a : ℋ V, K.Bd 0 a →
    (∀ i, Tiny K (a ⬝ᵥ M i)) → Tiny K (a ⬝ᵥ v)

theorem Reach.congr {w : ℋ V} (hv : Reach K M v) (e : Ev (v = w)) :
    Reach K M w := by evrw [← e]; exact hv

theorem Reach.zero : Reach K M 0 :=
  ⟨.zero, fun _ _ _ => .of_zero (by evt []; simp)⟩

theorem Reach.add {w : ℋ V} (hv : Reach K M v) (hw : Reach K M w) :
    Reach K M (v+w) := by
  refine ⟨hv.bd.add hw.bd, fun a ha hd => ?_⟩
  simp only [dotProduct_add]
  exact .add (hv.dual a ha hd) (hw.dual a ha hd)

theorem Reach.sum {α : Type} {s : Finset α} {v : ℋ (α → V)}
    (h : ∀ i, Reach K M (v i)) : Reach K M (∑ i ∈ s, v i) :=
  seq_sum_induction _ .add .zero (fun i _ => h i)

theorem Reach.smul {a : ℋ ℝ} (ha : K.Bd 0 a) (hv : Reach K M v) :
    Reach K M (a • v) := by
  refine ⟨by dominance only [ha, hv.bd], fun b hb hd => ?_⟩
  simpa only [dotProduct_smul, smul_eq_mul] using (hv.dual b hb hd).rmul ha

/-! ## Vanishing ideal -/

/-- Moment vanishing tested against each tame homogeneous polynomial G. -/
def Van (K : Scale) (S : ℋ (ℝ → V)) (F : ℋ (V → ℝ)) : Prop :=
  ∀ {e : ℕ} {G : ℋ (V → ℝ)}, Hom K e G → Tiny K (emp S (F * G))

lemma Van.of_row (h : Wick K S M) (hf : Hom K d F) (hF : Van K S F) (i : ι) :
    Van K S (dir (M i) F) := by
  intro e G hg
  have h1 := h.stein (hf.mul hg) i
  have h2 := hF ((Hom.var i).mul hg)
  have h3 := hF (hg.tangent (h.row i))
  refine ((h1.add h2).sub h3).congr' ?_
  intro
  rw [dir_mul _ hf.diff hg.diff, map_add, mul_left_comm _ F]
  ring

open Classical in
lemma direction_basis (s : ℝ → V) (f g : V → ℝ) (w : V) :
    ((fun i => emp s (dir (Pi.single i 1) f * g)) ⬝ᵥ w) =
    emp s (dir w f * g) := by
  have e : dir w f = ∑ i, w i • dir (Pi.single i 1) f := by
    ext z
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp only [Hamel.dir_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  rw [dotProduct, e, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]

lemma Van.tangent (h : Wick K S M) (hf : Hom K d F) (hF : Van K S F) (hv : Reach K M v) :
    Van K S (dir v F) := by
  classical
  intro e G hg
  conv => arg 2; ext; rw [← direction_basis]
  apply hv.dual
  · exact .pi fun i => h.bd ((hf.tangent (by est)).mul hg)
  · intro i
    simp only [direction_basis]
    exact hF.of_row h hf i hg

/-- Vanishing propagates to reachable inputs. -/
lemma Van.eval (h : Wick K S M) (hf : Hom K d F) (hF : Van K S F) (hv : Reach K M v) :
    Tiny K (F v) := by
  induction d generalizing F with
  | zero =>
    have h0 := hF .one
    simp only [mul_one] at h0
    obtain ⟨t, _, e⟩ := emp_value h.cts hf.cts
    evrw [← e] at h0
    exact h0.congr' (by intro; exact hf.constant _ _)
  | succ d ih =>
    have hh := ih (hf.tangent hv.bd) (hF.tangent h hf hv)
    have hh : Tiny K ((d.succ : ℝ) * F v) := hh.congr' (by intro; exact hf.euler _)
    dominance only [hh, show (0 : ℝ) < d.succ by positivity]

lemma detects (h : Wick K S M) (hf : Hom K d F) (hv : Reach K M v) (hval : K.Lo 0 (F v)) :
    ∃ e, ∃ G : ℋ (V → ℝ), Hom K e G ∧ K.Lo 0 (emp S (F * G)) := by
  by_contra! hG
  exact Van.eval h hf (fun hg => hG _ _ hg) hv hval

/-! ## Tests along the empirical path -/

/-- Nontriviality at a reachable point gives nontriviality somewhere along the path. -/
theorem Wick.test (h : Wick K S M) (hf : Hom K d F) (hv : Reach K M v)
    (hval : K.Lo 0 (F v)) :
    ∃ t : ℋ ℝ, Ev (t ∈ Ioo 0 1) ∧ K.Lo 0 (F (S t)) := by
  obtain ⟨e, G, hg, hlo⟩ := detects h hf hv hval
  obtain ⟨t, ht, he⟩ := emp_value h.cts (hf.mul hg).cts
  simp only [Pi.mul_apply] at he
  refine ⟨t, ht, ?_⟩
  dominance only [hlo, he, hg.bd (h.interior ht)]

lemma max_bound (h : Wick K S M) (hf : Hom K d F) :
    ∃ c : ℋ ℝ, K.Bd 0 c ∧ Ev (∀ t ∈ Ioo 0 1, |F (S t)| < c) := by
  have he : Ev (∃ t ∈ Icc 0 1, IsMaxOn (fun t => |F (S t)|) (Icc 0 1) t) := by
    evt [h.cts, hf.cts] with hs hf
    exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      (hf.comp_continuousOn hs).abs
  obtain ⟨t, ht, hm⟩ := Ev.exists_and.mp he
  refine ⟨|F (S t)| + 1, by dominance only [hf.bd (h.bounded t ht)], ?_⟩
  evt [hm]
  exact fun _ hu => lt_add_of_le_of_pos (hm (Set.Ioo_subset_Icc_self hu)) zero_lt_one

/-- A sign test via the same argument. Take a correlating test polynomial,
rescale so its correlation is positive, then offset it so the test itself
is positive (possible since F is mean-zero modulo tiny). -/
theorem Wick.positive (h : Wick K S M) (hf : Hom K d F) (hv : Reach K M v)
    (hval : K.Lo 0 (F v)) (hz : Tiny K (emp S F)) :
    ∃ t : ℋ ℝ, Ev (t ∈ Ioo 0 1) ∧ K.Lo 0 (F (S t)) ∧ Ev (0 < F (S t)) := by
  obtain ⟨e, G, hg, hlo⟩ := detects h hf hv hval
  let H : ℋ (V → ℝ) := emp S (F * G) • G
  have hh : Hom K e H := .smul (h.bd (hf.mul hg)) hg
  obtain ⟨c, hc, hmax⟩ := max_bound h hh
  obtain ⟨t, ht, he⟩ := emp_value h.cts (F := F * H + c • F)
    (by evt [hf.cts, hh.cts] with a b; exact (a.mul b).add (a.const_smul _))
  have eq : Ev (F (S t) * (H (S t) + c) = emp S (F * G)^2 + c * emp S F) := by
    evt [he]
    rw [map_add, map_smul, Pi.add_apply, Pi.mul_apply, Pi.smul_apply] at he
    rw [mul_add, mul_comm _ c]
    rw [smul_eq_mul] at he
    rw [he]
    simp only [H, mul_smul_comm, map_smul, smul_eq_mul, sq]
  refine ⟨t, ht, ?_, ?_⟩
  · dominance only [hlo, hc, eq, hz, hh.bd (h.interior ht)]
  · have : Ev (|c * emp S F| < emp S (F * G)^2) := by dominance only [hlo, hz, hc]
    evt [this, eq, hmax, ht]
    exact pos_of_mul_pos_left (by rw [eq]; linarith only [(abs_lt.mp this).1])
      (by linarith only [(abs_lt.mp (hmax _ ht)).1])

theorem Wick.negative (h : Wick K S M) (hf : Hom K d F) (hv : Reach K M v)
    (hval : K.Lo 0 (F v)) (hz : Tiny K (emp S F)) :
    ∃ t : ℋ ℝ, Ev (t ∈ Ioo 0 1) ∧ K.Lo 0 (F (S t)) ∧ Ev (F (S t) < 0) := by
  obtain ⟨t, ht, hlo, hp⟩ := h.positive (F := -F)
    (by simpa using (Hom.sub .zero hf)) hv
    (by simp only [Pi.neg_apply]; dominance only [hval])
    (by simp only [map_neg]; dominance only [hz])
  simp only [Pi.neg_apply] at hlo
  exact ⟨t, ht, by dominance only [hlo], by simpa using hp⟩

/-! Quadratic trace against a spectral measure. -/

variable {σ : ℋ (((ι → ℝ) → ℝ) →ₗ[ℝ] ℝ)}

theorem Wick.quadratic (h : Wick K S M)
    (hσ : Ev (∀ i j, σ (mn [i, j]) = M i j)) (hf : Hom K 2 @F) :
    Tiny K (emp S F - σ F) := by
  induction hf with
  | zero => simp only [LinearMap.map_zero, sub_self]; exact .zero
  | single l hl =>
    obtain ⟨i, j, rfl⟩ := List.length_eq_two.mp hl
    exact (h.covariance i j).congr (by evt [hσ]; rw [hσ])
  | add _ _ ih jh =>
    exact (ih.add jh).congr' (by intro; simp only [map_add]; ring)
  | smul hc _ ih =>
    simp only [map_smul, smul_eq_mul, ← mul_sub]
    exact ih.rmul hc

theorem variance {a : ℋ V} (ha : K.Bd 0 a) (hd : ∀ i, Tiny K (a ⬝ᵥ M i))
    (hσ : Ev (∀ i j, σ (mn [i, j]) = M i j)) :
    Tiny K (σ (fun z => (a ⬝ᵥ z)^2)) := by
  have h : Tiny K (∑ i, a i * (a ⬝ᵥ M i)) := .sum fun i => (hd i).rmul (by est)
  apply h.congr
  evt [hσ]
  have e : (fun z => (a ⬝ᵥ z)^2) = ∑ i, a i • ∑ j, a j • mn [i, j] := by
    ext z
    rw [dotProduct, sq, Finset.sum_mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp [mn, mul_assoc, mul_left_comm]
  rw [e]
  simp only [map_sum, map_smul, hσ, smul_eq_mul, dotProduct]

end

/-! ## The spectral span -/

open Stat Spectrum Set MeasureTheory
open scoped EstAuto

variable {K : Scale}

/-- Overspill to a positive unit (tame both ways). -/
theorem spill {P : (ℋ ℝ) → Prop} (hs : Sat P)
    (h : ∀ δ : ℋ ℝ, Ev (0 < δ) → Tiny K δ → P δ) :
    ∃ δ : ℋ ℝ, Ev (0 < δ) ∧ K.Mag 0 δ ∧ P δ := by
  obtain ⟨δ, hlo, he, hp⟩ := hs.small_unit K (fun a ha =>
    h _ (by dominance) (by dominance))
  obtain ⟨hδ, hle⟩ := Ev.and_iff.mp he
  exact ⟨δ, hδ, ⟨by dominance only [hδ, hle], hlo⟩, hp⟩

theorem jump {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ℋ (X n)} {f : ℋ (X n → E)} {r b : ℋ ℝ}
    (hf : ∀ z : ℋ (X n), Ev (z ∈ segment ℝ x y) → K.g.Sym 1 f z (fun _ => r) b) :
    K.g.Dom (f y - f x) (b * (r * ‖y-x‖)) :=
  Gauge.drift_segment (fun z hz => (hf z hz).drift)
    (fun i => .mul .refl (.clm .self_norm (Axes.coord i)))

theorem seg_bound {n : ℕ} {x y z : ℋ (X n)} (h : Ev (z ∈ segment ℝ x y)) :
    Ev (‖z - x‖ ≤ ‖y - x‖) :=
  h.mono norm_sub_le_of_mem_segment

lemma nudge {f : ℋ (X 3 → ℝ)} {x y : ℋ (X 3)}
    (hf : ∀ z : ℋ (X 3), Tiny K (z-x) → K.g.Sym ⊤ f z (fun _ => 1) 1)
    (h : Tiny K (y-x)) : Tiny K (f y - f x) := by
  dominance only [h, jump (x := x) (y := y)
    (fun z hz => (hf z (by dominance only [h, seg_bound hz])).lower le_top)]

/-! Specific finite variable set: all coordinate probes through order 11.
We split spectral modes into real and imaginary parts. -/

abbrev Slot := TapeIdx (Fin 4) 11 × Fin 4 × Fin 4
abbrev Data := Slot → ℝ

def probe (i : Slot) : JetProbe := ⟨i.1.val, i.2.1, i.2.2⟩

def covar (s : Spectrum) (x : X 4) (i j : Slot) : ℝ :=
  s.cov x (probe i) 0 (probe j) 0

def sample (n : ℝ) (a : X 4 → Mat 4) (x y : X 4) (t : ℝ) : Data :=
  fun i => (probe i).read n a x (t • y)

def phase (b : Bool) (n : ℕ) : ℝ :=
  (if b then Complex.im else Complex.re) (Complex.I^n)

/-- Jet of a real exponential wave. -/
def tone (k : X 4) (p : Mat 4) : Data :=
  fun i => mn i.1.val k * p i.2.1 i.2.2

/-- Jet of a cosine (`false`) or sine (`true`) wave. -/
def chord (k : X 4) (p : Mat 4) (b : Bool) : Data :=
  fun i => phase b i.1.val.length * tone k p i

def noteMode (s : Spectrum) (x : X 4) (a : Polar) (b : Bool) (ξ : X 3) : Data :=
  chord (s.k x ξ) (s.pol x ξ a) b

lemma note_ri (s : Spectrum) (x : X 4) (a : Polar) (ξ : X 3) (i : Slot) :
    (s.mode x ξ a (probe i) 0).re = noteMode s x a false ξ i ∧
    (s.mode x ξ a (probe i) 0).im = noteMode s x a true ξ i := by
  -- Same factorization as Torus.pdsSymbol_eq; direct here.
  have e (l : List (Fin 4)) (k : X 4) : (l.map (fun j => Complex.I * k j)).prod =
      Complex.I^l.length * mn l k := by
    change _ = _ * Complex.ofRealHom (mn l k)
    rw [mn, map_list_prod, List.prod_map_mul]
    simp [Function.comp_def]
  simp [mode, JetProbe.plane, probe, Torus.wave, e, noteMode, chord, tone, phase, mul_assoc]

/-- Spectral weight integrand. -/
def weight (s : Spectrum) (x : X 4) (a : Polar) :
    (Data → ℝ) →ₗ[ℝ] (X 3 → ℝ) where
  toFun f ξ := s.d x ξ * (2 * (f (noteMode s x a false ξ) + f (noteMode s x a true ξ)))
  map_add' := by intros; ext; simp only [Pi.add_apply]; ring
  map_smul' := by intros; ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma weight_eq (s : Spectrum) (x : X 4) (a : Polar) (f : Data → ℝ) (ξ : X 3) :
    weight s x a f ξ = s.d x ξ * (2 * (f (noteMode s x a false ξ) + f (noteMode s x a true ξ))) := rfl

lemma covar_eq (s : Spectrum) (x : X 4) (i j : Slot) :
    covar s x i j = ∑ a, ∫ ξ, weight s x a (mn [i, j]) ξ := by
  simp [covar, cov, note_ri, weight_eq, mn]

/-- Spectral integral. Unneeded outside continuous tests; use a linear extension. -/
def spectral (s : Spectrum) (x : X 4) : (Data → ℝ) →ₗ[ℝ] ℝ :=
  ∑ a, (Hamel.integral volume).comp (weight s x a)

/-- Regularity at the base point. -/
structure Base (K : Scale) (s : ℋ Spectrum) (x : ℋ (X 4)) : Prop where
  reg : Regular K s
  hx : Ev (x ≠ 0)

variable {s : ℋ Spectrum} {x : ℋ (X 4)} {ξ : ℋ (X 3)}
namespace Base
open scoped Sat.Tactic
variable (h : Base K s x)
include h

lemma d_sym : K.g.Sym ⊤ (s.d x) ξ (fun _ => 1) 1 :=
  (h.reg.d_sym x h.hx ξ).curryRight (by intros; trivial)

theorem bright_near (hξ : K.Lo 0 (s.d x ξ)) {η : ℋ (X 3)} (hη : Tiny K (η-ξ)) :
    K.Lo 0 (s.d x η) := by
  dominance only [hξ, nudge (fun _ _ => h.d_sym) hη]

theorem k_sym (hξ : K.Mag 0 ξ) : K.g.Sym ⊤ (s.k x) ξ (fun _ => 1) 1 :=
  (h.reg.k_sym x h.hx ξ hξ).curryRight (by intros; trivial)

theorem pol_sym (hξ : K.Mag 0 ξ) : K.g.Sym ⊤ (s.pol x) ξ (fun _ => 1) 1 :=
  (h.reg.pol_sym x h.hx ξ hξ).curryRight (by intros; trivial)

theorem hard (hξ : K.Lo 0 (s.d x ξ)) : K.Mag 0 ξ :=
  h.reg.d_hard x h.hx ξ hξ.ne_zero

lemma mode_sym (hξ : K.Mag 0 ξ) (a : Polar) (b : Bool) :
    K.g.Sym ⊤ (noteMode s x a b) ξ (fun _ => 1) 1 := by
  have hp := h.pol_sym hξ
  have hm (l : List (Fin 4)) : K.g.Sym ⊤ (fun y => mn l (s.k x y)) ξ (fun _ => 1) 1 := by
    induction l with
    | nil => simp only [mn, List.map_nil, List.prod_nil]; est
    | cons i l ih => simp only [mn_cons, Pi.mul_apply]; est [h.k_sym hξ]
  apply Gauge.Sym.pi
  intro i
  simp only [noteMode, chord, tone]
  est

open Filter Topology

lemma weight_cts (a : Polar) : Ev (∀ f, Continuous f → ContinuousAt (weight s x a f) ξ) := by
  by_cases hξ : K.Mag 0 ξ
  · evt [(h.d_sym (ξ := ξ)).uc.diff le_top, (h.mode_sym hξ a false).uc.diff le_top,
      (h.mode_sym hξ a true).uc.diff le_top] with hd h₁ h₂
    intro f hf
    exact hd.continuousAt.mul (continuousAt_const.mul
      ((hf.continuousAt.comp h₁.continuousAt).add (hf.continuousAt.comp h₂.continuousAt)))
  have : Ev (∀ η, ‖η-ξ‖ < K.val⁻¹ → s.d x η = 0) := by
    refine Ev.forall_imp.mpr fun η he => ?_
    by_contra! hn
    have hm := h.reg.d_hard x h.hx η (Ev.not_iff.mpr hn)
    dominance only [hm, he, hξ]
  evt [this]
  intro f _
  apply (continuousAt_const (y := (0 : ℝ))).congr
  filter_upwards [Metric.ball_mem_nhds ξ (inv_pos.mpr K.pos)] with η hη
  rw [weight_eq, this η (by simpa [Metric.mem_ball, dist_eq_norm] using hη), zero_mul]

lemma integrable : Ev (∀ a f, Continuous f → Integrable (weight s x a f)) := by
  apply eventually_all.mpr
  intro a
  have hd : Ev (∀ ξ, s.d x ξ ≠ 0 → ‖ξ‖ ≤ K.val) := by
    refine Ev.forall_imp.mpr fun ξ hξ => ?_
    dominance only [h.reg.d_hard x h.hx ξ hξ]
  have hc : Ev (∀ ξ f, Continuous f → ContinuousAt (weight s x a f) ξ) :=
    Ev.forall_iff.mpr fun ξ => h.weight_cts a
  evt [hd, hc]
  intro f hf
  apply (continuous_iff_continuousAt.mpr (fun ξ => hc ξ _ hf)).integrable_of_hasCompactSupport
  exact (isCompact_closedBall (0 : X 3) K.val).of_isClosed_subset isClosed_closure
    (closure_minimal (by
      intro ξ hξ
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hd ξ fun e => hξ (by simp [weight_eq, e])) Metric.isClosed_closedBall)

lemma spectral_eq : Ev (∀ f, Continuous f →
    spectral s x f = ∑ a, ∫ ξ, weight s x a f ξ) := by
  evt [h.integrable] with hi
  intro f hf
  simp only [spectral, LinearMap.sum_apply, LinearMap.comp_apply]
  exact Finset.sum_congr rfl fun a _ => Hamel.integral_eq (hi a f hf)

lemma spectral_cov : Ev (∀ i j, spectral s x (mn [i, j]) = covar s x i j) := by
  evt [h.spectral_eq] with eq
  intro i j
  rw [covar_eq, eq _ (diff_mn _).continuous]

/-- On quadratics the empirical mean is the spectral integral up to tiny error.
Here we use it when the spectral integrand vanishes. -/
theorem mean {S : ℋ (ℝ → Data)} (hw : Wick K S (covar s x)) {F : ℋ (Data → ℝ)}
    (hf : Hom K 2 F)
    (hz : Ev (∀ ξ, s.d x ξ ≠ 0 → ∀ a b, F (noteMode s x a b ξ) = 0)) :
    Tiny K (emp S F) := by
  refine (hw.quadratic h.spectral_cov hf).congr ?_
  evt [h.spectral_eq, hz] with eq hz
  have he (a) : weight s x a F = 0 := by
    ext ξ
    by_cases e : s.d x ξ = 0
    · simp [weight_eq, e]
    · simp [weight_eq, hz _ e]
  rw [eq _ hf.diff.continuous]
  simp [he]

omit h in
/-- A nonnegative function with tiny integral is tiny at every regular point.
(The integral can be replaced with any upper bound `t`.) -/
lemma tiny_of_integral {f : ℋ (X 3 → ℝ)} (hn : Ev (∀ ξ, 0 ≤ f ξ)) (hi : Ev (Integrable f))
    (hf : ∀ z : ℋ (X 3), Tiny K (z-ξ) → K.g.Sym ⊤ f z (fun _ => 1) 1)
    {t : ℋ ℝ} (ht : Tiny K t) (hle : Ev ((∫ ξ, f ξ) ≤ t)) : Tiny K (f ξ) := by
  intro hl
  obtain ⟨δ, hδ, hm, hb⟩ := spill (K := K)
    (P := fun δ => Ev (∀ y ∈ Metric.ball ξ δ, δ ≤ f y)) (by sati) (by
      intro r hr ht
      simp only [Metric.mem_ball, dist_eq_norm, Ev.forall_imp]
      intro y hy
      have hfy : Ev (0 ≤ f y) := by evt [hn]; exact hn y
      dominance only [hl, ht, hfy, nudge hf (y := y) (by dominance only [ht, hy])])
  have : Ev ((2*δ)^3 * δ ≤ ∫ ξ, f ξ) := by
    evt [hb, hδ, hi, hn]
    have hb' : IntegrableOn (fun _ => δ) (Metric.ball ξ δ) :=
      integrableOn_const measure_ball_lt_top.ne
    have hle := (setIntegral_mono_on hb' hi.integrableOn measurableSet_ball hb).trans
      (setIntegral_le_integral hi (.of_forall hn))
    rw [setIntegral_const, measureReal_def, Real.volume_pi_ball _ hδ,
      ENNReal.toReal_ofReal (by positivity)] at hle
    simpa using hle
  dominance only [ht, hle, this, hm, hδ]

/-- Spectral modes at a bright frequency are reachable, testing by the
variance in the candidate dual direction p. -/
theorem reach (hξ : K.Lo 0 (s.d x ξ)) (a : Polar) (b : Bool) :
    Reach K (covar s x) (noteMode s x a b ξ) := by
  have hm := h.hard hξ
  refine ⟨by dominance only [(h.mode_sym hm a b).val], fun p hp hd => ?_⟩
  let f : ℋ (Data → ℝ) := fun z => (p ⬝ᵥ z)^2
  have hc : Ev (Continuous f) := by evt []; unfold f dotProduct; fun_prop
  have hσ : Tiny K (spectral s x f) := variance hp hd h.spectral_cov
  have hn : Ev (∀ a η, 0 ≤ weight s x a f η) := by
    evt [h.reg.d_nonneg, h.hx] with hn hx
    intro a η
    rw [weight_eq]
    exact mul_nonneg (hn _ hx η) (mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hw : Tiny K (weight s x a f ξ) := by
    refine tiny_of_integral (by evt [hn]; exact hn a)
      (by evt [h.integrable, hc] with hi hc; exact hi a _ hc) ?_ hσ ?_
    · intro z hz
      have hz' : K.Mag 0 z := by dominance only [hm, hz]
      unfold weight f
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      est [h.d_sym (ξ := z), h.mode_sym hz' a, show K.g.Dom p 1 by dominance only [hp]]
    · evt [h.spectral_eq, hc, hn] with eq hc hn
      rw [eq _ hc]
      apply Finset.single_le_sum _ (Finset.mem_univ a)
      exact fun i _ => integral_nonneg (hn i)
  simp only [weight_eq, f] at hw
  cases b <;> dominance only [hw, hξ]

end Base

/-! ## The Wick hypothesis from the line test -/

lemma pair_map {ι α : Type} (m : α → α → ℝ) (p : ι → α) (l : List ι) :
    PairMom m (l.map p) = PairMom (fun i j => m (p i) (p j)) l := by
  induction l using PairMom.induct with
  | case1 => simp
  | case2 i l ih =>
    rw [List.map_cons, PairMom_cons, PairMom_cons]
    symm
    refine Fintype.sum_equiv (finCongr (List.length_map ..).symm) _ _ ?_
    intro j
    simp [List.eraseIdx_map, ih j]

theorem of_line {a : ℋ (X 4 → Mat 4)} {y : ℋ (X 4)}
    (hx : Ev (x ≠ 0)) (hy : K.Mag 0.001 y) (line : HasLine K s a)
    (hc : Ev (ContinuousOn (sample K.val a x y) (Icc 0 1)))
    (hb : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) → K.Bd 0 (sample K.val a x y t)) :
    Wick K (sample K.val a x y) (covar s x) := by
  refine ⟨hc, hb, ?_⟩
  suffices ∀ (n : ℕ) (p : Fin n → Slot),
      Tiny K (emp (sample K.val a x y) (mn (List.ofFn p)) -
        PairMom (covar s x) (List.ofFn p)) by
    intro l; simpa only [List.ofFn_get] using this _ l.get
  intro n p
  have hl := line (probe ∘ p) x y 0 hx (by dominance) .zero
  have : Tiny K (discrepancy K.val s a x y (probe ∘ p) 0) := by dominance only [hl, hy]
  apply this.congr
  evt [hc]
  rw [emp_eq hc (diff_mn _).continuous, List.ofFn_eq_map, pair_map, ← List.ofFn_eq_map]
  simp [discrepancy, sample, mn, List.prod_ofFn, moment, covar]

/-! ## Real exponential jets by interpolation along frequency rays -/

theorem chord_span {ι : Type} [Fintype ι] (k : X 4) (p : ι → Mat 4) (r : ι → ℝ)
    (b : Bool) : chord k (∑ i, r i • p i) b = ∑ i, r i • chord k (p i) b := by
  ext
  simp [chord, tone, Finset.mul_sum, mul_left_comm]

lemma chord_scale (k : X 4) (p : Mat 4) (t : ℝ) (b : Bool) (i : Slot) :
    chord (t • k) p b i = t^i.1.val.length * chord k p b i := by
  have hm (w : List (Fin 4)) : mn w (t • k) = t^w.length * mn w k := by
    change (w.map fun i => t * k i).prod = _
    simp [mn, List.prod_map_mul]
  unfold chord tone
  rw [hm]; ring

open Poly

lemma chord_poly (k : X 4) (p : Mat 4) (δ : ℝ) (b : Bool) :
    Uni 11 (fun t => chord ((δ*(1+δ*t)) • k) p b) := by
  have h : Uni 11 (fun t => chord (t • k) p b) := by
    apply Uni.pi
    intro i
    simp only [chord_scale]
    exact Uni.mono_pow i.1.property _
  have e : Uni 1 (fun t => δ*(1+δ*t)) :=
    ((Uni.const 1).add (Uni.id.const_smul δ)).const_smul δ
  exact h.comp e

/-- Recover the exponential jet from the degree i coefficients of the cosine/sine jet
as polynomials in frequency multiplier: each coefficient isolates derivative order i;
combine the two phases to undo the powers of the imaginary unit. -/
lemma tone_interp (k : X 4) (p : Mat 4) :
    tone k p = ∑ b, ∑ i, phase b i.val •
      ∑ j, dual (node 11) i j • chord (node 11 j • k) p b := by
  ext s
  let n : Fin (11+1) := ⟨s.1.val.length, Nat.lt_succ_of_le s.1.property⟩
  have e (b i) :
      (∑ j, dual (node 11) i j • chord (node 11 j • k) p b) s =
      if i = n then chord k p b s else 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, chord_scale, ← mul_assoc,
      ← Finset.sum_mul]
    rw [dual_mono (node_injective 11) i n]
    split <;> simp
  have en (n : ℕ) : ∑ b, (phase b n)^2 = 1 := by
    have : Complex.normSq (Complex.I^n) = 1 := by simp
    rw [Complex.normSq_apply] at this
    simpa [phase, sq, add_comm] using this
  rw [Finset.sum_apply]
  conv_rhs => arg 2; ext; rw [Finset.sum_apply]; simp only [Pi.smul_apply, e]
  calc
    _ = ∑ b, phase b n * chord k p b s := by
      simp only [chord, n, ← mul_assoc, ← Finset.sum_mul, ← sq, en, one_mul]
    _ = _ := by simp

/-- Reachability of the real exponential tone.

Use frequencies clustered near δk. These are themselves parametrized by standard
nodes via an invertible affine map with tame inverse; thus we can work with standard
basis polynomials and interpolate to all standard frequency multipliers.
Then apply `tone_interp`. -/
theorem reach_tone {M : ℋ (Slot → Data)} {δ : ℋ ℝ} {k : ℋ (X 4)} {p : ℋ (Mat 4)}
    (hδ : K.Mag 0 δ)
    (hc : ∀ j b, Reach K M (chord ((δ*(1+δ*node 11 j)) • k) p b)) :
    Reach K M (tone k p) := by
  have h (a : ℝ) (b) : Reach K M (chord (a • k) p b) := by
    let t : ℋ ℝ := ((a/δ)-1)/δ
    have ht : K.Bd 0 t := by unfold t; dominance
    have hh : Reach K M (∑ j, Poly.weight (node 11) t j •
        chord ((δ*(1+δ*node 11 j)) • k) p b) :=
      .sum fun j => .smul (weight_tame ht _ _) (hc j b)
    refine hh.congr ?_
    evt [hδ.lo.ne_zero] with hδ
    have e := (chord_poly k p δ b).interp (node_injective 11) t
    have ea : δ*(1+δ*t) = a := by unfold t; field_simp; ring
    rw [ea] at e
    exact e.symm
  simp only [tone_interp]
  exact .sum fun b => .sum fun i => .smul (by dominance)
    (.sum fun j => .smul (by dominance) (h _ b))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Glint
