module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Spot
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Frame.Path
import OAI.LieTheory.Langlands.Ops
import OAI.LieTheory.Langlands.Deriv
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Oscillatory profiles

Three profiles for use in either axis:

* a candidate, with oscillation sin(phase);
* a blocker, penalized by mask * cos(phase);
* a high bar independent of compact coordinate.

All have left derivatives growing at most linearly with frequency.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup
open scoped ContDiff

/-- Oscillation parameters. Frequency may be signed. -/
structure Flicker where
  a : ℝ
  b : ℝ

def Flicker.phase (u : Flicker) (t : ℝ) := u.a*t + u.b

namespace Spot

open LieTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] {F : Frame G}
variable (S : Spot F)

def cos (u : Flicker) (x) := Real.cos (u.phase (S.θ x))

def candidate (u : Flicker) (x) :=
  S.τ x * (0.7 + 0.01 * Real.sin (u.phase (S.θ x)))

def blocker (u : Flicker) (x) :=
  S.τ x * (0.75 + (-0.25) * (S.χ x * S.cos u x))

def bar (x) := S.τ x * 0.71

private structure Family (f : Flicker → TimeGroup G → ℝ) : Prop where
  smooth (u) : Smooth (f u)
  low : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ∀ x ∈ slab G, |f u x| ≤ C
  high : ∃ D : ℝ, 0 ≤ D ∧ ∀ u, ∀ x ∈ slab G, ∀ v,
    |leftD (f u) x v| ≤ D*(1 + |u.a|)*‖v‖

variable [IsMatrixLie G]
variable {f g : Flicker → TimeGroup G → ℝ}

private theorem Family.mul (p : Family f) (q : Family g) :
    Family (fun u x => f u x * g u x) := by
  obtain ⟨a,a0,A⟩ := p.low
  obtain ⟨b,b0,B⟩ := p.high
  obtain ⟨c,c0,C⟩ := q.low
  obtain ⟨d,d0,D⟩ := q.high
  refine ⟨fun u => (p.smooth u).mul (q.smooth u),
    ⟨a*c,by positivity,fun u x hx => by
      rw [abs_mul]
      exact mul_le_mul (A u x hx) (C u x hx) (abs_nonneg _) a0⟩,
    b*c+a*d, by positivity, fun u x hx v => ?_⟩
  rw [differential.mul (p.smooth u) (q.smooth u)]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul (B u x hx v) (C u x hx) (abs_nonneg _) (by positivity))
    (mul_le_mul (A u x hx) (D u x hx v) (abs_nonneg _) a0)).trans
  exact le_of_eq (by ring)

omit [IsMatrixLie G] in
private theorem Family.const_add (p : Family f) (a : ℝ) :
    Family (fun u x => a + f u x) := by
  obtain ⟨b,b0,B⟩ := p.low
  obtain ⟨d,d0,D⟩ := p.high
  refine ⟨fun u => isC_const.add (p.smooth u), ⟨|a|+b,by positivity,fun u x hx =>
    (abs_add_le ..).trans (add_le_add le_rfl (B u x hx))⟩,d,d0,fun u x hx v => ?_⟩
  rw [(differential.path (isC_const.add (p.smooth u)) x v).unique
    ((differential.path (p.smooth u) x v).const_add a)]
  exact D u x hx v

private theorem Family.finish (p : Family f) (h : ∀ u x, f u x ∈ Set.Icc 0 1)
    (k : ∀ u, Function.support (f u) ⊆ slab G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Flicker) A, M*(1+|u.a|) ≤ A → Input A (f u) := by
  obtain ⟨M,m0,b⟩ := p.high
  refine ⟨M,m0,fun u A a => ⟨p.smooth u,h u,k u,fun x => le_trans ?_ a⟩⟩
  by_cases z : f u x = 0
  · rw [differential.min_zero (p.smooth u) (fun y => z.trans_le (h u y).1),norm_zero]
    positivity
  · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (b u x (k u z))

section
variable [CompactSpace G]

omit [Group G] [IsMatrixLie G] in
private theorem bounded {h : TimeGroup G → ℝ} (c : Continuous h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ slab G, h x ≤ M := by
  obtain ⟨b,hb⟩ := (compact_slab.image c).bddAbove
  exact ⟨max b 0,le_max_right ..,fun x hx => (hb (Set.mem_image_of_mem _ hx)).trans (le_max_left ..)⟩

private theorem fixed {h : TimeGroup G → ℝ} (s : Smooth h) : Family (fun _ => h) := by
  obtain ⟨b,b0,B⟩ := bounded s.continuous.abs
  obtain ⟨d,d0,D⟩ := bounded (s.leftD (m := ∞) (by simp)).continuous.norm
  refine ⟨fun _ => s, ⟨b,b0,fun _ => B⟩, d,d0,fun u x hx v => ?_⟩
  exact ((leftD h x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((D x hx).trans (le_mul_of_one_le_right d0 (by simp))) (norm_nonneg _))

private theorem trig (e : ℝ → ℝ) (ce : ContDiff ℝ ∞ e) (be : ∀ x, |e x| ≤ 1)
    (de : ∀ x, |deriv e x| ≤ 1) :
    Family (fun u x => e (u.phase (S.θ x))) := by
  obtain ⟨d,d0,D⟩ := bounded (S.smoothθ.leftD (m := ∞) (by simp)).continuous.norm
  have c (u : Flicker) : ContDiff ℝ ∞ (fun t => e (u.phase t)) :=
    ce.comp (by unfold Flicker.phase; fun_prop)
  refine ⟨fun u => S.smoothθ.postcomp (c u), ⟨1,zero_le_one,fun _ _ _ => be _⟩,
    d,d0,fun u x hx v => ?_⟩
  have dp : HasDerivAt u.phase u.a (S.θ x) := by
    unfold Flicker.phase; simpa only [mul_one] using (((hasDerivAt_id' (S.θ x)).const_mul u.a).add_const u.b)
  rw [differential.post S.smoothθ (c u),
    show deriv (fun t => e (u.phase t)) (S.θ x) = _ from
      (((ce.differentiable (by simp)) _).hasDerivAt.comp _ dp).deriv,
    abs_mul, abs_mul, mul_comm d, mul_assoc (1+|u.a|)]
  exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (de _)).trans
      (le_add_of_nonneg_left zero_le_one))
    (((leftD S.θ x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (D x hx) (norm_nonneg _)))
    (abs_nonneg _) (by positivity)

end

section
omit [IsMatrixLie G]

theorem candidate_bounds (u x) :
    S.τ x * 0.69 ≤ S.candidate u x ∧ S.candidate u x ≤ S.bar x := by
  let y := u.phase (S.θ x)
  have lo : 0.69 ≤ 0.7 + 0.01*Real.sin y := by linarith [Real.neg_one_le_sin y]
  have hi : 0.7 + 0.01*Real.sin y ≤ 0.71 := by linarith [Real.sin_le_one y]
  exact ⟨mul_le_mul_of_nonneg_left lo (S.time x).1,mul_le_mul_of_nonneg_left hi (S.time x).1⟩

theorem bar_bounds (x) : S.bar x ∈ Set.Icc 0 1 :=
  ⟨mul_nonneg (S.time x).1 (by norm_num),
    (mul_le_of_le_one_right (S.time x).1 (by norm_num)).trans (S.time x).2⟩

theorem candidate_win {u x} (pos : 0 < S.candidate u x)
    (win : S.blocker u x ≤ S.candidate u x) :
    0 < S.χ x ∧ 0 < S.cos u x := by
  have p : 0 < S.τ x := lt_of_le_of_ne (S.time x).1 (fun z => by
    simp [candidate,← z] at pos)
  have d := (mul_le_mul_iff_right₀ p).mp (win.trans (S.candidate_bounds u x).2)
  have h : 0 < S.χ x * S.cos u x := by linarith
  have k := pos_of_mul_pos_right h (S.mask x).1
  exact ⟨pos_of_mul_pos_left h k.le,k⟩

theorem blocker_low {u x} (t : S.τ x = 1) (m : S.χ x = 1) (c : 1/2 ≤ S.cos u x) :
    S.blocker u x ≤ 0.625 := by
  rw [blocker,t,m]
  linarith

end

theorem inputs [CompactSpace G] : ∃ M : ℝ, 0 < M ∧ ∀ (u : Flicker) A, M*(1+|u.a|) ≤ A →
    Input A (S.candidate u) ∧ Input A (S.blocker u) ∧ Input A S.bar := by
  have ft := fixed S.smoothτ
  have c : Family S.candidate := ft.mul (((fixed isC_const).mul
    (S.trig _ Real.contDiff_sin Real.abs_sin_le_one
      (fun x => by rw [Real.deriv_sin]; exact Real.abs_cos_le_one _))).const_add _)
  have b : Family S.blocker := ft.mul (((fixed isC_const).mul ((fixed S.smoothχ).mul
    (S.trig _ Real.contDiff_cos Real.abs_cos_le_one
      (fun x => by rw [Real.deriv_cos,abs_neg]; exact Real.abs_sin_le_one _)))).const_add _)
  have k : Family (fun _ => S.bar) := ft.mul (fixed isC_const)
  have cb u x : S.candidate u x ∈ Set.Icc 0 1 :=
    ⟨(mul_nonneg (S.time x).1 (by norm_num : (0:ℝ) ≤ 0.69)).trans (S.candidate_bounds u x).1,
      (S.candidate_bounds u x).2.trans (S.bar_bounds x).2⟩
  have bb u x : S.blocker u x ∈ Set.Icc 0 1 := by
    have e : |S.χ x * S.cos u x| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (S.mask x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (S.mask x).2).trans (Real.abs_cos_le_one _)
    rw [abs_le] at e
    unfold blocker
    exact ⟨mul_nonneg (S.time x).1 (by linarith),
      (mul_le_of_le_one_right (S.time x).1 (show 0.75 + _ ≤ 1 by linarith)).trans (S.time x).2⟩
  obtain ⟨m,p,C⟩ := c.finish cb (fun _ _ h => S.localize (left_ne_zero_of_mul h))
  obtain ⟨n,q,B⟩ := b.finish bb (fun _ _ h => S.localize (left_ne_zero_of_mul h))
  obtain ⟨l,r,K⟩ := k.finish (fun _ => S.bar_bounds) (fun _ _ h => S.localize (left_ne_zero_of_mul h))
  refine ⟨m+n+l+1,by positivity,fun u A h =>
    ⟨C u A (le_trans ?_ h), B u A (le_trans ?_ h), K u A (le_trans ?_ h)⟩⟩
  all_goals gcongr; linarith

omit [IsMatrixLie G] in
private theorem candidate_deriv (u : Flicker) (g : ℝ → TimeGroup G) (x)
    (gx : g 0 = x) (time : ∀ s, S.τ (g s) = S.τ x)
    {d} (hd : HasDerivAt (fun s => S.θ (g s)) d 0) :
    deriv (fun s => S.candidate u (g s)) 0 =
      S.τ x * (0.01 * (S.cos u x * (u.a * d))) := by
  have p : HasDerivAt (fun s => u.phase (S.θ (g s))) (u.a*d) 0 :=
    (hd.const_mul _).add_const _
  unfold candidate cos
  simp_rw [time]
  simpa only [gx] using (((p.sin.const_mul 0.01).const_add 0.7).const_mul (S.τ x)).deriv

theorem candidate_left (j u x) :
    F.left j (S.candidate u) x = S.τ x * (0.01 * (S.cos u x * (u.a * F.left j S.θ x))) :=
  S.candidate_deriv _ _ _ (by simp) (S.time_l j x) (F.left_has S.smoothθ j x)

theorem candidate_right (j u x) :
    F.right j (S.candidate u) x = S.τ x * (0.01 * (S.cos u x * (u.a * F.right j S.θ x))) :=
  S.candidate_deriv _ _ _ (by simp) (S.time_r j x) (F.right_has S.smoothθ j x)

omit [IsMatrixLie G]

theorem bar_left (j x) : F.left j S.bar x = 0 := by simp [Frame.left,bar,S.time_l]

theorem bar_right (j x) : F.right j S.bar x = 0 := by simp [Frame.right,bar,S.time_r]

end Spot
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
