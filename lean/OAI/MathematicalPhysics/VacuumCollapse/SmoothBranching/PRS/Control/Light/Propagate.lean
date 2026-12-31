module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Fiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleOp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Trig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WKB
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransport
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Amplitude along a ray; jet control

For PRS §Focus (tails). Given damping of a matrix propagator, obtain the
same damping for all jets, with subpower losses. Use the variation of
constants identity with the generator frozen at *one* parameter point;
since the change vanishes there, an order is gained on propagator jets.

This file contains general-purpose ODE lemmas. We also give tools for
single-lane ray propagation (framed ODE), angular profiles, and the
single-frame signal equation in chamber coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open Micro.Extensions
open scoped Extensions.Matrix

section

open Ultra Micro Function Set Filter Topology MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "M" => Matrix ι ι ℝ
local notation "seg" => Icc (0 : ℝ) 1

section Amp

variable {I : Set ℝ} {s t : ℝ} {A B : ℝ → Matrix ι ι ℝ}

theorem ftc [CompleteSpace E] {f g : ℝ → E} (hI : IsPreconnected I)
    (hd : ∀ u ∈ I, HasDerivWithinAt f (g u) I u) (hg : ContinuousOn g I)
    (hs : s ∈ I) (ht : t ∈ I) : (∫ r in s..t, g r) = f t - f s := by
  have sub := hI.ordConnected.uIcc_subset hs ht
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun u hu => ((hd u (sub hu)).mono sub).continuousWithinAt) ?_
    (hg.mono sub).intervalIntegrable
  intro u hu
  exact (((hd u (sub (Ioo_subset_Icc_self hu))).mono sub).hasDerivAt
    (Icc_mem_nhds hu.1 hu.2)).hasDerivWithinAt

/-- Derivative with respect to the starting point. -/
theorem amp_start (hI : IsPreconnected I) (hA : ContinuousOn A I)
    (hs : s ∈ I) (ht : t ∈ I) :
    HasDerivWithinAt (fun r => ampAlong A r t) (-(ampAlong A s t * A s)) I s := by
  let L : M →L[ℝ] M →L[ℝ] M := -cmatMulL.flip
  obtain ⟨g, gt, hg⟩ := exists_homogeneous_ode hI (L.continuous.comp_continuousOn hA) ht 1
  change ∀ u ∈ I, HasDerivWithinAt g (-(g u * A u)) I u at hg
  have eq (u : ℝ) (hu : u ∈ I) : ampAlong A u t = g u := by
    -- Combining left and right evolutions.
    have d (r) (hr : r ∈ I) : HasDerivWithinAt (fun r => g r * ampAlong A u r) 0 I r := by
      simpa only [neg_mul, mul_assoc, neg_add_cancel] using
        (hg r hr).cmat_mul (ampAlong_hasDerivWithinAt hI hA hu hr)
    have z := (ftc (g := fun _ => (0 : M)) hI d continuousOn_const hu ht).symm
    rw [intervalIntegral.integral_zero, gt, ampAlong_self, one_mul, mul_one] at z
    exact sub_eq_zero.mp z
  rw [eq s hs]
  exact (hg s hs).congr eq (eq s hs)

/-- Duhamel formula for a change of coefficient. -/
theorem duhamel (hI : IsPreconnected I) (hA : ContinuousOn A I) (hB : ContinuousOn B I)
    (hs : s ∈ I) (ht : t ∈ I) :
    ampAlong B s t = ampAlong A s t +
      ∫ r in s..t, ampAlong A r t * ((B r - A r) * ampAlong B s r) := by
  have dl := fun r hr => amp_start hI hA (s := r) hr ht
  have dr := fun r hr => ampAlong_hasDerivWithinAt hI hB hs (t := r) hr
  have d (r) (hr : r ∈ I) : HasDerivWithinAt (fun r => ampAlong A r t * ampAlong B s r)
      (ampAlong A r t * ((B r - A r) * ampAlong B s r)) I r := by
    rw [sub_mul, mul_sub, sub_eq_neg_add, ← mul_assoc, ← neg_mul]
    exact (dl r hr).cmat_mul (dr r hr)
  rw [ftc hI d _ hs ht, ampAlong_self, ampAlong_self, one_mul, mul_one, add_sub_cancel]
  exact ContinuousOn.mul (fun r hr => (dl r hr).continuousWithinAt)
    ((hB.sub hA).mul (fun r hr => (dr r hr).continuousWithinAt))

end Amp

section Gain

-- A zero of the first factor saves one derivative on the second.

variable {F G H : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] (L : F →L[ℝ] G →L[ℝ] H) {n : ℕ}

private theorem jnorm_gain {x : E} {f : E → F} {g : E → G}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) (hg : ContDiffAt ℝ (n + 1 : ℕ) g x)
    (hz : f x = 0) :
    jnorm (n + 1) (fun y => L (f y) (g y)) x ≤
      ‖L‖ * (2 ^ (n + 1) * jnorm (n + 1) f x * jnorm n g x) := by
  refine jnorm_le_iff.mpr fun j hj => ?_
  have hj' : (j : ℕ∞ω) ≤ (n + 1 : ℕ) := by exact_mod_cast hj
  refine (norm_iteratedFDeriv_bilinear_le L (hf.of_le hj') (hg.of_le hj')).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg L)
  set a := jnorm (n + 1) f x
  set b := jnorm n g x
  have ha : 0 ≤ a := jnorm_nonneg ..
  have hb : 0 ≤ b := jnorm_nonneg ..
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * a * b := by
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h : i = 0
      · subst i
        rw [norm_iteratedFDeriv_zero, hz, norm_zero, mul_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) hb
      · rw [Finset.mem_range] at hi
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (iteratedFDeriv_le_jnorm (by omega)) (Nat.cast_nonneg _))
          (iteratedFDeriv_le_jnorm (by omega)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) ha)
    _ = 2 ^ j * a * b := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
      Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hj) ha) hb

private theorem jet_gain {b : Budget} {a a' : Hy ℝ} {x : Hy E} {f : Hy (E → F)} {g : Hy (E → G)}
    (hf : JetAt b (n + 1) a f x) (hg : JetAt b n a' g x)
    (cd : Ev (ContDiffAt ℝ (n + 1 : ℕ) g x)) (hz : Ev (f x = 0)) :
    JetAt b (n + 1) (a * a') (fun y => L (f y) (g y)) x := by
  refine JetAt.of_bound (.mul_left (.const ‖L‖)
    ((Budget.Bound.mul_left (.const (2 ^ (n + 1))) hf.bound).mul hg.bound)) ?_
  filter_upwards [hf.cd, cd, hz] with i hf cd hz
  exact ⟨(L.contDiff.comp_contDiffAt x hf).clm_apply cd, jnorm_gain L hf cd hz⟩

end Gain

section Unit

variable [CompleteSpace E]

-- Joint regularity of Duhamel integrand.

private def changeKernel (A : E → ℝ → M) (x : E) (t : ℝ) (y : E) (r : ℝ) : M :=
  ampAlong (A x) r t * ((A y r - A x r) * ampAlong (A y) 0 r)

private theorem cd_changeKernel {A : E → ℝ → M} {x : E} {r t : ℝ} (n : ℕ)
    (ht : t ∈ seg) (hr : r ∈ seg)
    (h : ∀ u ∈ seg, ContDiffAt ℝ (n + 1 : ℕ) (uncurry A) (x, u)) :
    ContDiffAt ℝ (n + 1 : ℕ) (uncurry (changeKernel A x t)) (x, r) := by
  unfold uncurry changeKernel
  have sub := isPreconnected_Icc (a := (0 : ℝ)) (b := 1)
  apply ContDiffAt.cmat_mul
  · refine contDiffAt_ampAlong (by simp) (by simp) contDiffAt_snd contDiffAt_const ?_
    exact fun u hu => (h _ (sub.ordConnected.uIcc_subset hr ht hu)).comp
      (f := fun z : (E × ℝ) × ℝ => (x, z.2)) ((x, r), u)
      (contDiffAt_const.prodMk contDiffAt_snd)
  apply ContDiffAt.cmat_mul
  · exact (h _ hr).sub ((h _ hr).comp
      (f := fun z : E × ℝ => (x, z.2)) (x, r) (contDiffAt_const.prodMk contDiffAt_snd))
  · refine contDiffAt_ampAlong (by simp) (by simp) contDiffAt_const contDiffAt_snd ?_
    exact fun u hu => (h _ (sub.ordConnected.uIcc_subset (left_mem_Icc.mpr zero_le_one)
      hr hu)).comp ((x, r), u) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

omit [CompleteSpace E] in
private theorem eq_changeKernel {A : E → ℝ → M} {x : E} {t : ℝ} (n : ℕ)
    (ht : t ∈ seg) (h : ∀ u ∈ seg, ContDiffAt ℝ n (uncurry A) (x, u)) :
    (fun y => ampAlong (A y) 0 t) =ᶠ[𝓝 x] fun y =>
      ampAlong (A x) 0 t + ∫ r in Icc 0 t, changeKernel A x t y r := by
  have ev : ∀ᶠ y in 𝓝 x, ∀ u ∈ seg, ContDiffAt ℝ n (uncurry A) (y, u) :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      fun u hu => (h u hu).eventually (by simp)
  have cont : ∀ᶠ y in 𝓝 x, ContinuousOn (A y) seg := by
    filter_upwards [ev] with y hy u hu
    exact ((hy u hu).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  filter_upwards [cont] with y hy
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
  exact duhamel isPreconnected_Icc cont.self_of_nhds hy (left_mem_Icc.mpr zero_le_one) ht

-- Unit-time jet induction. We only induct on jets in the parameter,
-- not the endpoint t; the integral rule likewise only needs jets in
-- that parameter controlled. Full endpoint jets come later by rescaling.

private theorem jet_unit {b : Budget} {x : Hy E} {A : Hy (E → ℝ → M)}
    {q t : Hy ℝ}
    (hA : ∀ u : Hy ℝ, Ev (u ∈ seg) → AllJetAt b 1 (uncurry A) (x, u))
    (h : ∀ r t : Hy ℝ, Ev (t ∈ seg) → Ev (r ∈ Icc 0 t) →
      ‖ampAlong (A x) r t‖ ≲[b] Real.exp (q * (t - r)))
    (ht : Ev (t ∈ seg)) :
    AllJetAt b (Real.exp (q * t)) (fun y => ampAlong (A y) 0 t) x := by
  have hv (t : Hy ℝ) (ht : Ev (t ∈ seg)) : ‖ampAlong (A x) 0 t‖ ≲[b] Real.exp (q * t) := by
    simpa only [sub_zero] using h 0 t ht (ht.mono fun h => left_mem_Icc.mpr h.1)
  have cd (n : ℕ) : Ev (∀ u ∈ seg, ContDiffAt ℝ n (uncurry A) (x, u)) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => (hA u hu n).cd
  have cdu (n : ℕ) (t : Hy ℝ) (ht : Ev (t ∈ seg)) :
      Ev (ContDiffAt ℝ (n + 1 : ℕ) (fun y => ampAlong (A y) 0 t) x) := by
    filter_upwards [ht, cd (n + 1)] with i ht hh
    refine contDiffAt_ampAlong (by simp) (by simp) contDiffAt_const contDiffAt_const ?_
    exact fun u hu => hh u (isPreconnected_Icc.ordConnected.uIcc_subset
      (left_mem_Icc.mpr zero_le_one) ht hu)
  intro n
  induction n generalizing t with
  | zero =>
    exact JetAt.of_order_zero ((cdu 0 t ht).mono fun h => h.of_le (by simp)) (hv t ht)
  | succ n ih =>
    have sub (r : Hy ℝ) (hr : Ev (r ∈ Icc 0 t)) : Ev (r ∈ seg) := by
      filter_upwards [ht, hr] with i ht hr
      exact ⟨hr.1, hr.2.trans ht.2⟩
    -- Induction step on the Duhamel integrand.
    have point (r : Hy ℝ) (hr : Ev (r ∈ Icc 0 t)) :
        JetAt b (n + 1) (Real.exp (q * t)) (fun y => changeKernel A x t y r) x := by
      have hu := sub r hr
      have ha := (hA r hu (n + 1)).partial_left
      have hd := jet_gain cmatMulL (ha.sub (.const ha.val)) (ih hu) (cdu n r hu)
        (.of_forall (sub_self _))
      have hj := JetAt.bilinear cmatMulL (.const (h r t ht hr)) hd (.const _)
      simpa only [one_mul, ← Real.exp_add, ← mul_add, sub_add_cancel] using! hj
    have volume_small : volume.real (Icc 0 t) ≲[b] 1 := by
      refine .of_le (.of_forall measureReal_nonneg) ?_
      filter_upwards [ht] with i hi
      rw [Real.volume_real_Icc, sub_zero]
      exact max_le hi.2 zero_le_one
    have int : JetAt b (n + 1) (Real.exp (q * t))
        (fun y => ∫ r in Icc 0 t, changeKernel A x t y r) x := by
      refine (JetAt.setIntegral_compact' (.of_forall (by intro; exact isCompact_Icc)) ?_ point).mono
        (.mul_right .rfl volume_small)
      intro r hr
      filter_upwards [ht, sub r hr, cd (n + 1)] with i hi hr hA
      exact cd_changeKernel n hi hr hA
    refine ((JetAt.const (hv t ht)).add int).congr ?_
    filter_upwards [ht, cd n] with i hi hh
    exact eq_changeKernel n hi hh

end Unit

/-! ## Variable endpoints

Convenience for changes of variables (possibly large values). -/

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Change of variables, controlling smoothness plus positive-order jets only. -/
structure Slide (b : Budget) (f : Hy (E → F)) (x : Hy E) : Prop where
  center : SmoothJetAt b 1 (fun y => f y - f x) x

namespace Slide

variable {b : Budget} {x : Hy E} {A : Hy ℝ} {f g : Hy (E → F)}

protected theorem id : Slide b (fun y => y) x := by
  constructor
  simp only [sub_eq_neg_add]
  exact JAt.comp_add_left (-x) (f := fun y => y)
    (.id (by simp only [neg_add_cancel, norm_zero]; exact .zero))

theorem of_jet (hf : SmoothJetAt b 1 f x) : Slide b f x :=
  ⟨hf.sub (.const hf.val)⟩

theorem jet (hf : Slide b f x) (h : ‖f x‖ ≲[b] 1) : SmoothJetAt b 1 f x := by
  simpa only [sub_add_cancel] using hf.center.add (.const h)

theorem sm (hf : Slide b f x) : Ev (ContDiffAt ℝ ∞ f x) := by
  filter_upwards [hf.center.sm] with i h
  simpa only [sub_add_cancel] using h.add (contDiffAt_const (c := f x))

theorem pre {g : Hy (F → G)} (hf : Slide b f x) (hg : SmoothJetAt b A g (f x)) :
    SmoothJetAt b A (fun y => g (f y)) x :=
  hg.comp_centered (f := f) hf.center

theorem thenDo {g : Hy (F → G)} (hf : Slide b f x) (hg : Slide b g (f x)) :
    Slide b (fun y => g (f y)) x :=
  ⟨hf.pre hg.center⟩

theorem pair {g : Hy (E → G)} (hf : Slide b f x) (hg : Slide b g x) :
    Slide b (fun y => (f y, g y)) x :=
  ⟨hf.center.prodMk hg.center⟩

theorem fst {f : Hy (E → F × G)} (hf : Slide b f x) : Slide b (fun y => (f y).1) x :=
  ⟨hf.center.fst⟩

theorem snd {f : Hy (E → F × G)} (hf : Slide b f x) : Slide b (fun y => (f y).2) x :=
  ⟨hf.center.snd⟩

theorem const (c : Hy F) : Slide b (fun _ => c) x := by
  constructor
  simp only [sub_self]
  exact .zero

theorem add (hf : Slide b f x) (hg : Slide b g x) :
    Slide b (fun y => f y + g y) x := by
  constructor
  simpa only [← add_sub_add_comm] using hf.center.add hg.center

theorem sub (hf : Slide b f x) (hg : Slide b g x) :
    Slide b (fun y => f y - g y) x := by
  constructor
  refine (hf.center.sub hg.center).congr ?_
  exact .of_forall (Eventually.of_forall fun _ => sub_sub_sub_comm ..)

end Slide

variable {b : Budget} {x : Hy E}

private def ramp (s t u : ℝ) : ℝ := s + u * (t - s)

private lemma ramp_zero (s t : ℝ) : ramp s t 0 = s := by rw [ramp, zero_mul, add_zero]

private lemma ramp_one (s t : ℝ) : ramp s t 1 = t := by rw [ramp, one_mul, add_sub_cancel]

private lemma ramp_d (s t u : ℝ) : HasDerivAt (ramp s t) (t - s) u := by
  simpa only [one_mul] using! ((hasDerivAt_id' u).mul_const (t - s)).const_add s

private lemma ramp_sub {s t u r : ℝ} (hr : r ∈ Icc 0 u) :
    ramp s t r ∈ uIcc s (ramp s t u) := by
  rw [mem_uIcc]
  rcases le_total 0 (t - s) with h | h
  · exact .inl ⟨le_add_of_nonneg_right (mul_nonneg hr.1 h),
      add_le_add_right (mul_le_mul_of_nonneg_right hr.2 h) _⟩
  · exact .inr ⟨add_le_add_right (mul_le_mul_of_nonpos_right hr.2 h) _,
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr.1 h)⟩

private lemma ramp_map {s t : ℝ} : MapsTo (ramp s t) seg (uIcc s t) := by
  intro u hu
  simpa only [ramp_one] using ramp_sub (s := s) (t := t) hu

private lemma ramp_jet {s t : Hy (E → ℝ)} {r a : Hy ℝ} {f : Hy (E → ℝ → F)}
    (hs : Slide b s x) (ht : Slide b t x) (h : t x - s x ≲[b] 1)
    (hf : ∀ u : Hy ℝ, Ev (u ∈ uIcc (s x) (t x)) → SmoothJetAt b a (uncurry f) (x, u))
    (hr : Ev (r ∈ seg)) :
    SmoothJetAt b a (fun p : E × ℝ =>
      (t p.1 - s p.1) • f p.1 (ramp (s p.1) (t p.1) p.2)) (x, r) := by
  have cr : ‖r‖ ≲[b] 1 := by
    exact (Budget.Bound.of_le (hr.mono fun h => h.1) (hr.mono fun h => h.2)).abs
  have hd := Slide.id (x := (x, r)) (b := b)
  have l := hd.fst.thenDo hs
  have m := ((hd.fst.thenDo ht).sub l).jet h.abs
  have n := (hd.snd.jet cr).mul m
  simp only [one_mul] at n
  have p := hd.fst.pair (l.add (.of_jet n))
  have hq := p.pre (hf (ramp (s x) (t x) r) (hr.mono fun hr => ramp_map hr))
  simpa only [one_mul] using! m.smul hq

private theorem cont_family {A : Hy (E → ℝ → F)} {s t : Hy (E → ℝ)} {a : Hy ℝ}
    (hs : Slide b s x) (ht : Slide b t x)
    (h : ∀ u : Hy ℝ, Ev (u ∈ uIcc (s x) (t x)) → SmoothJetAt b a (uncurry A) (x, u)) :
    Ev (∀ᶠ y in 𝓝 x, ContinuousOn (A y) (uIcc (s y) (t y))) := by
  have cd : Ev (∀ u ∈ uIcc (s x) (t x), ContDiffAt ℝ ∞ (uncurry A) (x, u)) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => (h u hu).sm
  filter_upwards [hs.sm, ht.sm, cd] with i hs ht h
  have ev : ∀ᶠ y in 𝓝 x, ∀ u ∈ uIcc (s y) (t y), ContDiffAt ℝ 0 (uncurry A) (y, u) := by
    refine Evolution.eventually_uIcc hs.continuousAt ht.continuousAt fun u hu => ?_
    rw [← nhds_prod_eq]
    exact ((h u hu).of_le (by simp)).eventually (by simp)
  exact ev.mono fun y h u hu =>
    ((h u hu).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem amp_ramp {A : ℝ → M} {s t u v : ℝ} (h : ContinuousOn A (uIcc s t))
    (hu : u ∈ seg) (hv : v ∈ seg) :
    ampAlong (fun r => (t - s) • A (ramp s t r)) u v =
      ampAlong A (ramp s t u) (ramp s t v) := by
  have c : Continuous (ramp s t) := continuous_iff_continuousAt.mpr
    fun _ => (ramp_d ..).continuousAt
  refine ampAlong_eq isPreconnected_Icc ((continuousOn_const (c := t - s)).smul
    (h.comp c.continuousOn ramp_map)) (g := fun r => ampAlong A _ (ramp s t r))
    ?_ hu (ampAlong_self ..) hv
  intro r hr
  change HasDerivWithinAt _ (((t - s) • A (ramp s t r)) * _) _ _
  rw [smul_mul_assoc]
  exact (ampAlong_hasDerivWithinAt isPreconnected_uIcc h (ramp_map hu)
    (ramp_map hr)).scomp r (ramp_d ..).hasDerivWithinAt ramp_map

/-- Propagator jet bound from zero-order subinterval bounds.
On a segment of moderate length, suppose the generator has controlled
jets, and the propagator (in one direction!) decays with the given rate,
allowing prefactors in the budget. Then all propagator jets have the same
decay. Endpoints needn't be ordered, and the conclusion includes jets for
variations of the endpoints. -/
theorem amp_jet [CompleteSpace E] {s t : Hy (E → ℝ)} {A : Hy (E → ℝ → M)}
    {q : Hy ℝ} (hs : Slide b s x) (ht : Slide b t x) (hlen : t x - s x ≲[b] 1)
    (hA : ∀ u : Hy ℝ, Ev (u ∈ uIcc (s x) (t x)) → SmoothJetAt b 1 (uncurry A) (x, u))
    (h : ∀ r u : Hy ℝ, Ev (u ∈ uIcc (s x) (t x)) → Ev (r ∈ uIcc (s x) u) →
      ‖ampAlong (A x) r u‖ ≲[b] Real.exp (q * (u - r))) :
    SmoothJetAt b (Real.exp (q * (t x - s x))) (fun y => ampAlong (A y) (s y) (t y)) x := by
  let B : Hy (E → ℝ → M) := fun y r => (t y - s y) • A y (ramp (s y) (t y) r)
  have P (r : Hy ℝ) (hr : Ev (r ∈ seg)) : AllJetAt b 1 (uncurry B) (x, r) :=
    (ramp_jet hs ht hlen hA hr).jet
  have hc := cont_family hs ht hA
  have Z (r u : Hy ℝ) (hu : Ev (u ∈ seg)) (hr : Ev (r ∈ Icc 0 u)) :
      ‖ampAlong (B x) r u‖ ≲[b] Real.exp ((q * (t x - s x)) * (u - r)) := by
    obtain ⟨C, hb, hp, hC⟩ := h (ramp (s x) (t x) r) (ramp (s x) (t x) u)
      (hu.mono fun hu => ramp_map hu) (hr.mono fun hr => ramp_sub hr)
    refine ⟨C, hb, hp, ?_⟩
    filter_upwards [hc, hC, hr, hu] with i hc hC hr hu
    have e : ampAlong (B x) r u = _ :=
      amp_ramp hc.self_of_nhds ⟨hr.1, hr.2.trans hu.2⟩ hu
    have d : q * (t x - s x) * (u - r) =
        q * (ramp (s x) (t x) u - ramp (s x) (t x) r) := by unfold ramp; ring
    rwa [e, d]
  constructor
  · have h1 : Ev ((1 : ℝ) ∈ seg) := .of_forall (right_mem_Icc.mpr zero_le_one)
    have j := jet_unit P Z h1
    simp only [mul_one] at j
    refine j.congr ?_
    filter_upwards [hc] with i hc
    filter_upwards [hc] with y hy
    have e := amp_ramp hy (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [ramp_zero, ramp_one] at e
    exact e.symm
  · intro _
    have cd : Ev (∀ u ∈ uIcc (s x) (t x), ContDiffAt ℝ ∞ (uncurry A) (x, u)) :=
      ev_forall.mpr fun u => ev_imp.mpr fun hu => (hA u hu).sm
    filter_upwards [cd, hs.sm, ht.sm] with i cd hs ht
    exact contDiffAt_ampAlong (by simp) (by simp) hs ht cd

private theorem jet_seg {a : Hy ℝ} {f : Hy (E → ℝ → F)}
    (hf : ∀ u : Hy ℝ, Ev (u ∈ seg) → SmoothJetAt b a (uncurry f) (x, u)) :
    SmoothJetAt b a (fun y => ∫ r in seg, f y r) x := by
  constructor
  · have j := AllJetAt.setIntegral_compact (μ := volume) (K := seg) (f := f)
      (.of_forall (by intro; exact isCompact_Icc))
      (fun u hu => (hf u hu).jet)
    simpa only [Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one] using j
  · intro _
    have cd : Ev (∀ u ∈ seg, ContDiffAt ℝ ∞ (uncurry f) (x, u)) :=
      ev_forall.mpr fun u => ev_imp.mpr fun hu => (hf u hu).sm
    filter_upwards [cd] with i cd
    exact contDiffAt_setIntegral_compact isCompact_Icc cd (by simp)

/-- Jet of an interval integral with moving endpoints. -/
theorem integral_jet {s t : Hy (E → ℝ)} {f : Hy (E → ℝ → F)}
    {a : Hy ℝ} (hs : Slide b s x) (ht : Slide b t x) (hlen : t x - s x ≲[b] 1)
    (hf : ∀ u : Hy ℝ, Ev (u ∈ uIcc (s x) (t x)) → SmoothJetAt b a (uncurry f) (x, u)) :
    SmoothJetAt b a (fun y => ∫ r in s y..t y, f y r) x := by
  let g : Hy (E → ℝ → F) := fun y u => (t y - s y) • f y (ramp (s y) (t y) u)
  refine (jet_seg (f := g) fun _ => ramp_jet hs ht hlen hf).congr ?_
  refine .of_forall ?_
  intro
  refine Eventually.of_forall fun y => ?_
  symm
  simp only [g, ramp, mul_comm _ (t y - s y)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_add_mul,
    mul_zero, add_zero, mul_one, add_sub_cancel]

/-! ## Forced transport -/

local notation "V" => (ι → ℝ)

theorem run_self (A : ℝ → M) (f : ℝ → V) (s : ℝ) (v : V) :
    run A f s v s = v := by
  rw [run, ampAlong_self, Matrix.one_mulVec, intervalIntegral.integral_same, add_zero]

section

variable {I : Set ℝ} {s t : ℝ} {A : ℝ → Matrix ι ι ℝ} {f : ℝ → ι → ℝ}

theorem run_unique (hI : IsPreconnected I) (hA : ContinuousOn A I) (hf : ContinuousOn f I)
    {g : ℝ → V} (hg : ∀ r ∈ I, HasDerivWithinAt g (A r *ᵥ g r + f r) I r)
    (hs : s ∈ I) (ht : t ∈ I) :
    run A f s (g s) t = g t := by
  have h := fun r hr => amp_start hI hA (s := r) hr ht
  have d (r) (hr : r ∈ I) : HasDerivWithinAt (fun r => ampAlong A r t *ᵥ g r)
      (ampAlong A r t *ᵥ f r) I r := by
    simpa only [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      neg_add_cancel_left] using (h r hr).cmat_vec (hg r hr)
  rw [run, ftc hI d _ hs ht, ampAlong_self, Matrix.one_mulVec, add_sub_cancel]
  have hc : ContinuousOn (fun r => ampAlong A r t) I :=
    fun r hr => (h r hr).continuousWithinAt
  exact (cmatVecL.continuous.comp_continuousOn hc).clm_apply hf

theorem run_deriv (hI : IsPreconnected I) (hA : ContinuousOn A I) (hf : ContinuousOn f I)
    (v : V) (hs : s ∈ I) (ht : t ∈ I) :
    HasDerivWithinAt (run A f s v) (A t *ᵥ run A f s v t + f t) I t := by
  obtain ⟨g, rfl, hg⟩ := exists_linear_ode hI (cmatVecL.continuous.comp_continuousOn hA) hf hs v
  have eq : EqOn (run A f s (g s)) g I := fun _ => run_unique hI hA hf hg hs
  rw [eq ht]
  exact (hg t ht).congr eq (eq ht)

end

theorem run_jet {s t : Hy (E → ℝ)} {A : Hy (E → ℝ → M)}
    {f : Hy (E → ℝ → V)} {v : Hy (E → V)}
    {p w : Hy (ℝ → ℝ)}
    (hs : Slide b s x) (ht : Slide b t x) (hlen : t x - s x ≲[b] 1)
    (hp : ∀ u : Hy ℝ, Ev (u ∈ uIcc (s x) (t x)) → SmoothJetAt b (p u)
      (fun y : E × ℝ => ampAlong (A y.1) y.2 (t y.1)) (x, u))
    (hw : ∀ u : Hy ℝ, Ev (u ∈ uIcc (s x) (t x)) → p u * w u ≲[b] w (t x))
    (hf : ∀ u : Hy ℝ, Ev (u ∈ uIcc (s x) (t x)) → SmoothJetAt b (w u) (uncurry f) (x, u))
    (hv : SmoothJetAt b (w (s x)) v x) :
    SmoothJetAt b (w (t x)) (fun y => run (A y) (f y) (s y) (v y) (t y)) x := by
  unfold run
  refine JAt.add ?_ (integral_jet hs ht hlen ?_)
  · have h : Ev (s x ∈ uIcc (s x) (t x)) := .of_forall left_mem_uIcc
    exact (((Slide.id.pair hs).pre (hp _ h)).bilinear cmatVecL hv).mono (hw _ h)
  · exact fun u hu => ((hp u hu).bilinear cmatVecL (hf u hu)).mono (hw u hu)

/-! ## Short segments

On shorter segments a cruder bound suffices, for example when
propagating in the negative direction (up a bounded-length leg). -/

/-- Crude control in an exp-closed budget; works in either direction. -/
theorem amp_crude {s t : Hy ℝ} {A : Hy (ℝ → M)}
    (hb : ∀ a : Hy ℝ, a ≲[b] 1 → Real.exp a ≲[b] 1)
    (hlen : t - s ≲[b] 1) (hc : Ev (ContinuousOn A (uIcc s t)))
    (h : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → ‖A u‖ ≲[b] 1) :
    ‖ampAlong A s t‖ ≲[b] 1 := by
  obtain ⟨C, bC, _, hC⟩ := b.uniform (· ∈ uIcc s t) (fun u => ‖A u‖) (fun _ => 1) h
  have bd : C ≲[b] 1 := b.bound_one.mpr bC
  let L : M →L[ℝ] M →L[ℝ] M := cmatMulL
  have bp : Real.exp (‖L‖ * C * |t - s|) ≲[b] 1 :=
    hb _ (.mul_left (.mul_left (.const _) bd) hlen.abs)
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (.mul_left (.const ‖(1 : M)‖) bp)
  filter_upwards [hc, hC] with i hc hC
  rw [← gronwallBound_ε0]
  refine norm_le_gronwall (fun _ => ampAlong_hasDerivWithinAt isPreconnected_uIcc hc
    left_mem_uIcc) (by rw [ampAlong_self]) ?_
  intro u hu
  rw [add_zero]
  have bnd : ‖A u‖ ≤ C := by simpa only [abs_one, mul_one, abs_norm] using hC u hu
  exact (L.le_opNorm₂ (A u) _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bnd (norm_nonneg _)) (norm_nonneg _))

/-- Convert between two propagators whose generators differ by a scalar.
Here `d` is a density satisfying d' = 2 q d, giving the integrating factor
for the amplitude difference. -/
theorem amp_density {I : Set ℝ} {A B : ℝ → M} {d q : ℝ → ℝ} {s t : ℝ}
    (hI : IsPreconnected I) (hA : ContinuousOn A I) (hB : ContinuousOn B I)
    (h : ∀ u ∈ I, A u = B u + q u • 1) (hp : ∀ u ∈ I, 0 < d u)
    (hd : ∀ u ∈ I, HasDerivWithinAt d (2 * q u * d u) I u)
    (hs : s ∈ I) (ht : t ∈ I) :
    ampAlong A s t = (√(d t) / √(d s)) • ampAlong B s t := by
  refine ampAlong_eq hI hA (g := fun u => (√(d u) / √(d s)) • ampAlong B s u) ?_ hs ?_ ht
  · intro u hu
    have e : HasDerivWithinAt (fun r => √(d r)) (q u * √(d u)) I u := by
      have e : (2 * q u * d u) / (2 * √(d u)) = q u * √(d u) := by
        have pos := hp u hu
        rw [div_eq_iff (by positivity), mul_mul_mul_comm, Real.mul_self_sqrt pos.le]
        ring
      rw [← e]
      exact (hd u hu).sqrt (hp u hu).ne'
    rw [h u hu, add_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, ← mul_div_assoc]
    exact (e.div_const _).smul (ampAlong_hasDerivWithinAt hI hB hs hu)
  · rw [ampAlong_self, div_self (Real.sqrt_pos.mpr (hp s hs)).ne', one_smul]

end

/-! ## Signals -/

open scoped Ultra.Grow Ultra.JGrow

open Micro Ultra Stab.Laser WJ
open Set Filter Topology

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {ι : Type} [Fintype ι]

/-- ODE in a chamber frame, with source `f`. -/
def Signal (c : ℝ → Wire ι) (v : ℝ → ι → ℝ) (f : ι → ℝ) (t : ℝ) : Prop :=
  HasDerivAt (fun r => (c r).F *ᵥ v r)
    ((c t).A *ᵥ ((c t).F *ᵥ v t) + (c t).inject f) t

namespace Signal

variable {c : ℝ → Wire ι} {v w : ℝ → ι → ℝ} {f g : ι → ℝ} {t : ℝ}

theorem congr (h : Signal c v f t) (e : w =ᶠ[𝓝 t] v) : Signal c w f t := by
  unfold Signal
  rw [e.self_of_nhds]
  exact h.congr_of_eventuallyEq (e.mono fun _ h' => by simp only [h'])

theorem zero : Signal c 0 0 t := by
  simp only [Signal, Wire.inject, Pi.zero_apply, Matrix.mulVec_zero, smul_zero, add_zero]
  exact hasDerivAt_const _ _

theorem sub (hv : Signal c v f t) (hw : Signal c w g t) :
    Signal c (fun r => v r - w r) (f - g) t := by
  simp only [Signal, Wire.inject, Matrix.mulVec_sub, smul_sub, sub_add_sub_comm]
  exact HasDerivAt.sub hv hw

theorem smul (hv : Signal c v f t) (a : ℝ) :
    Signal c (fun r => a • v r) (a • f) t := by
  simp only [Signal, Wire.inject, Matrix.mulVec_smul]
  rw [smul_comm (c t).q, ← smul_add]
  exact hv.const_smul a

theorem sum {J : Type*} [Fintype J] {v : J → ℝ → ι → ℝ} {f : J → ι → ℝ}
    (hv : ∀ j, Signal c (v j) (f j) t) :
    Signal c (fun r => ∑ j, v j r) (∑ j, f j) t := by
  simp only [Signal, Wire.inject, Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun j _ => hv j)

/-- Echo translation. -/
theorem shift {c' : ℝ → Wire ι} {p : ℝ} (hv : Signal c' v f (t + p))
    (e : ∀ᶠ r in 𝓝 t, c' (r + p) = c r) :
    Signal c (fun r => v (r + p)) f t := by
  unfold Signal at hv ⊢
  have h := hv.scomp t ((hasDerivAt_id' t).add_const p)
  rw [one_smul, e.self_of_nhds] at h
  exact h.congr_of_eventuallyEq (e.mono fun _ h' => by simp only [Function.comp_apply, h'])

end Signal

variable [DecidableEq ι]

structure Network (c : ℝ → Wire ι) (I : Set ℝ) : Prop where
  op : IsOpen I
  conn : IsPreconnected I
  det (t) : t ∈ I → (c t).F.det ≠ 0
  contA : ContinuousOn (fun r => (c r).A) I
  contF : ContinuousOn (fun r => (c r).F) I
  contQ : ContinuousOn (fun r => (c r).q) I

namespace Network

variable {c : ℝ → Wire ι} {I : Set ℝ} {s t : ℝ} {f v w : ℝ → ι → ℝ}

theorem start (h : Network c I) (hs : s ∈ I) (d : ι → ℝ) :
    send c f s d s = d := by
  rw [send, run_self, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (h.det s hs)), Matrix.one_mulVec]

theorem deriv (h : Network c I) (hf : ContinuousOn f I) (d : ι → ℝ)
    (hs : s ∈ I) (ht : t ∈ I) :
    Signal c (send c f s d) (f t) t := by
  have eq r (hr : r ∈ I) : (c r).F *ᵥ send c f s d r =
      run (fun u => (c u).A) (fun u => (c u).inject (f u)) s ((c s).F *ᵥ d) r := by
    rw [send, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (h.det r hr)), Matrix.one_mulVec]
  rw [Signal, eq t ht]
  refine ((run_deriv h.conn h.contA ?_ _ hs ht).hasDerivAt (h.op.mem_nhds ht))
    |>.congr_of_eventuallyEq (eventually_of_mem (h.op.mem_nhds ht) (fun r => eq r))
  exact h.contQ.smul ((cmatVecL.continuous.comp_continuousOn h.contF).clm_apply hf)

/-- Single-segment uniqueness, in particular for comparison on a collar. -/
theorem unique (h : Network c I) (hs : s ∈ I) (ht : t ∈ I)
    (hv : ∀ u ∈ uIcc s t, Signal c v (f u) u)
    (hw : ∀ u ∈ uIcc s t, Signal c w (f u) u)
    (hsync : v s = w s) :
    v t = w t := by
  have hdiff (u) (hu : u ∈ uIcc s t) := (hv u hu).sub (hw u hu)
  simp only [Signal, sub_self, Wire.inject, Matrix.mulVec_zero, smul_zero, add_zero] at hdiff
  have e := ampAlong_mulVec isPreconnected_uIcc
    (h.contA.mono (h.conn.ordConnected.uIcc_subset hs ht))
    (fun u hu => (hdiff u hu).hasDerivWithinAt) left_mem_uIcc right_mem_uIcc
  simp only [hsync, sub_self, Matrix.mulVec_zero] at e
  apply sub_eq_zero.mp
  rw [← Matrix.one_mulVec (v t - w t),
    ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.det t ht)),
    ← Matrix.mulVec_mulVec, ← e, Matrix.mulVec_zero]

theorem zero (h : Network c I) (hs : s ∈ I) (ht : t ∈ I)
    (hv : ∀ u ∈ uIcc s t, Signal c v 0 u)
    (hsync : v s = 0) : v t = 0 :=
  h.unique (f := 0) (w := 0) hs ht hv (fun _ _ => Signal.zero) hsync

theorem music (h : Network c I) (hs : s ∈ I) (ht : t ∈ I) {m n : ℕ}
    {v f : ℝ → ℝ → ι → ℝ} (d : ∀ u ∈ I, ∀ θ, Signal c (v θ) (f u θ) u)
    (df : ∀ u ∈ I, Musical m n (f u))
    (start : Musical m n (fun θ => v θ s)) :
    Musical m n (fun θ => v θ t) := by
  have sub := h.conn.ordConnected.uIcc_subset hs ht
  refine Musical.of_reconstruct fun θ =>
    h.unique (f := fun u => f u θ)
      (v := fun u => ∑ i : Trig.Index m, Musical.wt n i θ • v (Trig.node i) u) hs ht ?_
      (fun u hu => d u (sub hu) θ) (start.reconstruct θ)
  intro u hu
  rw [← (df u (sub hu)).reconstruct θ]
  exact Signal.sum fun i => (d u (sub hu) _).smul _

end Network

/-! ## Jets -/

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : Budget} {W : Hy ℝ} {x : Hy E}

omit [DecidableEq ι] in
lemma mv_jet {f : Hy (E → Matrix ι ι ℝ)} {g : Hy (E → ι → ℝ)}
    (hf : SmoothJetAt b 1 f x) (hg : SmoothJetAt b W g x) :
    SmoothJetAt b W (fun y => f y *ᵥ g y) x := by
  simpa only [one_mul] using! hf.bilinear cmatVecL hg

lemma scale_jet {f : Hy (E → ℝ)} {g : Hy (E → F)}
    (hf : SmoothJetAt b 1 f x) (hg : SmoothJetAt b W g x) :
    SmoothJetAt b W (fun y => f y • g y) x := by
  simpa only [one_mul] using hf.smul hg

structure Cable (b : Budget) (c : Hy (E → Wire ι)) (x : Hy E) : Prop where
  A : SmoothJetAt b 1 (fun y => (c y).A) x
  F : SmoothJetAt b 1 (fun y => (c y).F) x
  G : SmoothJetAt b 1 (fun y => (c y).F⁻¹) x
  q : SmoothJetAt b 1 (fun y => (c y).q) x

lemma Slide.preCable {f : Hy (E → F)} {c : Hy (F → Wire ι)}
    (hf : Slide b f x) (hc : Cable b c (f x)) : Cable b (fun y => c (f y)) x :=
  ⟨hf.pre hc.A, hf.pre hc.F, hf.pre hc.G, hf.pre hc.q⟩

theorem send_jet {s t : Hy (E → ℝ)} {c : Hy (E → ℝ → Wire ι)}
    {f : Hy (E → ℝ → ι → ℝ)} {v : Hy (E → ι → ℝ)}
    {p w : Hy (ℝ → ℝ)}
    (hs : Slide b s x) (ht : Slide b t x) (hlen : t x - s x ≲[b] 1)
    (hc : ∀ u : Hy ℝ, Ev (u ∈ uIcc (s x) (t x)) → Cable b (Function.uncurry c) (x, u))
    (hp : ∀ u : Hy ℝ, Ev (u ∈ uIcc (s x) (t x)) → SmoothJetAt b (p u)
      (fun y : E × ℝ => ampAlong (fun r => (c y.1 r).A) y.2 (t y.1)) (x, u))
    (hw : ∀ u : Hy ℝ, Ev (u ∈ uIcc (s x) (t x)) → p u * w u ≲[b] w (t x))
    (hf : ∀ u : Hy ℝ, Ev (u ∈ uIcc (s x) (t x)) →
      SmoothJetAt b (w u) (Function.uncurry f) (x, u))
    (hv : SmoothJetAt b (w (s x)) v x) :
    SmoothJetAt b (w (t x)) (fun y => send (c y) (f y) (s y) (v y) (t y)) x := by
  have cs := hc _ (.of_forall left_mem_uIcc)
  have ct := hc _ (.of_forall right_mem_uIcc)
  unfold send
  refine mv_jet ((Slide.id.pair ht).pre ct.G) (run_jet hs ht hlen hp hw ?_ ?_)
  · exact fun u hu => scale_jet (hc _ hu).q (mv_jet (hc _ hu).F (hf _ hu))
  · exact mv_jet ((Slide.id.pair hs).pre cs.F) hv

/-! ## Angular primitive -/

lemma primitive_jet {f : Hy (E × ℝ → F)}
    (hf : ∀ s : Hy ℝ, SmoothJetAt b W f (x, s)) (θ : Hy ℝ) :
    SmoothJetAt b W (fun z : E × ℝ => circlePrim (fun s => f (z.1, s)) z.2) (x, θ) := by
  refine ⟨allJetAt_circlePrim (f := Function.curry f) (fun s => (hf s).jet) θ, fun _ => ?_⟩
  have h : Ev (∀ s, ContDiffAt ℝ ∞ f (x, s)) := ev_forall.mpr fun s => (hf s).sm
  exact h.mono fun hh => contDiffAt_circlePrim (f := Function.curry f) θ (by decide) hh

section
variable [CompleteSpace F] {m n : ℕ} {f : ℝ → F}

lemma primitive_deriv (hf : Musical m n f) (θ : ℝ) : HasDerivAt (circlePrim f) (f θ) θ := by
  simpa only [hf.mean, sub_zero] using hasDerivAt_circlePrim hf.trig.periodic hf.trig.continuous θ

lemma primitive_music (hf : Musical m n f) : Musical m n (circlePrim f) :=
  hf.of_antideriv (periodic_circlePrim hf.trig.periodic)
    (circleMean_circlePrim hf.trig.periodic hf.trig.continuous) (primitive_deriv hf)
end

/-- The amplitude term in the deleted equation tests one more θ derivative
than plain transport. -/
lemma transport_angle (l : LC ι ℝ) (ξ : Cov) {v : V 4 × ℝ → ι → ℝ} {x : V 4}
    (hv : ∀ t, ContDiffAt ℝ ∞ v (x, t)) (θ : ℝ) :
    HasDerivAt (fun t => l.transport ξ (j1 (fun y => v (y, t)) x))
      (l.transport ξ (jFast v (x, θ)).2.1) θ := by
  simp only [LC.transport_eq_vec]
  apply HasDerivAt.sub
  · refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_smul (l.vec ξ.1 i)
      (show HasDerivAt (fun t => (j1 (fun y => v (y, t)) x).2 i) _ _ from ?_)
    change HasDerivAt _ (dSpace i (dTheta v) (x, θ)) θ
    rw [← dTheta_dSpace ((hv θ).of_le (by decide))]
    have h : ContDiffAt ℝ 1 (dSpace i v) (x, θ) := cd_dSpace (hv θ) i (by decide)
    exact (dTheta_slice (h.differentiableAt (by decide))).congr_of_eventuallyEq
      (.of_forall fun t => (dSpace_slice ((hv t).differentiableAt (by decide)) i).symm)
  · simpa only [Matrix.zero_mulVec, zero_add] using!
      (hasDerivAt_const θ (l.phasePot ξ)).cmat_vec
        (dTheta_slice ((hv θ).differentiableAt (by decide)))

/-! ## Signal in terms of chamber equations -/

lemma Signal.get {c : ℝ → Wire ι} {v : ℝ → ι → ℝ} {f g : ι → ℝ} {t : ℝ}
    (hf : Signal c v f t) (hg : Signal c v g t) (hF : (c t).F.det ≠ 0) (hq : (c t).q ≠ 0) :
    f = g := by
  have e := add_left_cancel (hf.unique hg)
  unfold Wire.inject at e
  have e' := congrArg (fun d => (c t).F⁻¹ *ᵥ d) (smul_right_injective _ hq e)
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF),
    Matrix.one_mulVec] using e'

lemma signal_transport
    {l : LC ι ℝ} {ξ : Cov} {k : ℝ} {t : ℝ} {y : ℝ → V 4} {u : V 4 → ι → ℝ}
    {c : V 4 → Wire ι}
    (h : l.tc ξ.1 ≠ 0) (hk : k ≠ 0)
    (hg : HasDerivAt y (l.vel ξ.1) t)
    (hu : DifferentiableAt ℝ (fun z => (c z).F *ᵥ u z) (y t))
    (hF : (c (y t)).F.det ≠ 0)
    (hq : (c (y t)).q = (k * l.tc ξ.1)⁻¹)
    (hA : (c (y t)).A = l.phaseRate ξ) :
    Signal (c ∘ y) (u ∘ y) ((k • (c (y t)).F⁻¹) *ᵥ
      l.transport ξ (j1 (fun z => (c z).F *ᵥ u z) (y t))) t := by
  simp only [Signal, Function.comp_apply, Wire.inject, hq, hA]
  rw [Matrix.mulVec_mulVec _ _ (k • _), Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF), Matrix.smul_mulVec,
    Matrix.one_mulVec, LC.transport_eq_rate _ _ _ h, smul_smul k, inv_smul_smul₀ (mul_ne_zero hk h)]
  unfold j1
  rw [add_sub_cancel]
  have d := hu.hasFDerivAt.comp_hasDerivAt _ hg
  rw [fderiv_apply_eq_sum_pd] at d
  exact d

lemma signal_phase {t : ℝ} {y : ℝ → V 4} {u : V 4 → ι → ℝ} {c : ℝ → Wire ι} {w : V 4}
    (hg : HasDerivAt y ((c t).q • -w) t)
    (hu : DifferentiableAt ℝ u (y t))
    (hF : ∀ r, (c r).F = 1) (hA : (c t).A = 0) :
    Signal c (u ∘ y) (fun j => -(w ⬝ᵥ grad (fun z => u z j) (y t))) t := by
  simp only [Signal, Wire.inject, hF, hA, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add]
  have eq : fderiv ℝ u (y t) w = fun j => w ⬝ᵥ grad (fun z => u z j) (y t) := by
    ext
    simp only [fderiv_apply_eq_sum_pd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, grad, pd_apply hu]
  have d := hu.hasFDerivAt.comp_hasDerivAt _ hg
  rw [map_smul, map_neg, eq] at d
  exact d

/-! ## Density correction to half-amplitude -/

def divergence (f : V 4 → V 4) (x : V 4) : ℝ := ∑ i, pd i f x i

lemma deriv_of_stream {t : ℝ} {y : ℝ → V 4} {d : V 4 → ℝ} {f : V 4 → V 4}
    (hf : DifferentiableAt ℝ f (y t)) (hd : DifferentiableAt ℝ d (y t))
    (hg : HasDerivAt y ((f (y t) 0)⁻¹ • f (y t)) t)
    (h : divergence (d • f) (y t) = 0) :
    HasDerivAt (d ∘ y) (- (f (y t) 0)⁻¹ * divergence f (y t) * d (y t)) t := by
  simp only [divergence, pd_smul hd hf, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have q := hd.hasFDerivAt.comp_hasDerivAt t hg
  rw [map_smul, fderiv_apply_eq_sum_pd, smul_eq_mul] at q
  have e : ∑ i, f (y t) i • pd i d (y t) = -(d (y t) * divergence f (y t)) := by
    simpa only [smul_eq_mul, mul_comm (f (y t) _)] using! eq_neg_of_add_eq_zero_left h
  rw [e, mul_neg, ← neg_mul, mul_comm (d (y t)), ← mul_assoc] at q
  exact q

/-- Scalar dilation in `phaseRate` not present in the half-transport generator. -/
def dilation (l : LC ι ℝ) (ξ : Cov) (b : V 4) : ℝ :=
  -(2 * (l.a *ᵥ ξ.1) 0)⁻¹ * (b ⬝ᵥ ξ.1 + boxJet l.a ξ.2)

lemma phase_dilation (l : LC ι ℝ) (hs : l.a.IsSymm) (ξ : Cov) (b : V 4) :
    l.phaseRate ξ = LC.rate l.a b l.b ξ.1 + dilation l ξ b • 1 := by
  simp only [LC.phaseRate, LC.phasePot, LC.tc, l.vec_eq hs, LC.rate, dilation, Pi.smul_apply,
    smul_eq_mul, neg_mul, inv_neg, neg_smul, mul_smul, smul_sub, smul_add, add_smul]
  abel

section
variable {l : V 4 → LC ι ℝ} {φ : V 4 → ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma divergence_eq {x : V 4} (hl : DifferentiableAt ℝ (fun z => (l z).a) x)
    (hp : DifferentiableAt ℝ (grad φ) x) :
    divergence (fun z => (l z).a *ᵥ grad φ z) x =
      LC.divA l x ⬝ᵥ grad φ x + boxJet (l x).a (hess φ x) := by
  have d (i) : pd i (fun z => (l z).a *ᵥ grad φ z) x =
      pd i (fun z => (l z).a) x *ᵥ grad φ x + (l x).a *ᵥ pd i (grad φ) x :=
    pd_bilinear cmatVecL hl hp
  have e (i j) : pd i (grad φ) x j = hess φ x i j := (pd_apply hp j).symm
  simp only [divergence, d, Pi.add_apply, Finset.sum_add_distrib]
  simp only [LC.divA, Matrix.mulVec, dotProduct, boxJet, smul_eq_mul, e, Finset.sum_mul]
  rw [Finset.sum_comm]

omit [Fintype ι] [DecidableEq ι] in
lemma dilation_deriv {y : ℝ → V 4} {t : ℝ} {d : V 4 → ℝ}
    (hl : DifferentiableAt ℝ (fun z => (l z).a) (y t))
    (hp : DifferentiableAt ℝ (grad φ) (y t)) (hd : DifferentiableAt ℝ d (y t))
    (hg : HasDerivAt y (let v := (l (y t)).a *ᵥ grad φ (y t); (v 0)⁻¹ • v) t)
    (h : divergence (fun z => d z • ((l z).a *ᵥ grad φ z)) (y t) = 0) :
    HasDerivAt (d ∘ y) (2 * dilation (l (y t)) (jCov φ (y t)) (LC.divA l (y t)) * d (y t)) t := by
  have hf : DifferentiableAt ℝ (fun z => (l z).a *ᵥ grad φ z) (y t) :=
    (cmatVecL.differentiableAt.comp _ hl).clm_apply hp
  rw [dilation, ← mul_assoc, mul_neg, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    one_mul]
  have q := deriv_of_stream hf hd hg h
  rw [divergence_eq hl hp] at q
  exact q

end

/-! ## Generator estimates -/

omit [Fintype ι] in
lemma rate_scale (a : Mat 4 4) (d : V 4) (b : Fin 4 → Matrix ι ι ℝ) (k : V 4)
    {s : ℝ} (h : s ≠ 0) :
    LC.rate a d b (s • k) = LC.rate a d b k := by
  simp only [LC.rate, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, dotProduct_smul, mul_smul,
    ← Finset.smul_sum, ← smul_sub]
  rw [mul_left_comm _ s, mul_inv_rev, mul_smul, inv_smul_smul₀ h]

omit [DecidableEq ι] [Fintype ι] in
lemma tc_scale (l : LC ι ℝ) (s : ℝ) (k : V 4) : l.tc (s • k) = s * l.tc k := by
  rw [LC.tc, LC.vec, Matrix.mulVec_smul, ← smul_neg]
  rfl

omit [DecidableEq ι] [Fintype ι] in
lemma vel_scale (l : LC ι ℝ) (k : V 4) {s : ℝ} (h : s ≠ 0) :
    l.vel (s • k) = l.vel k := by
  rw [LC.vel, tc_scale, LC.vec, Matrix.mulVec_smul, ← smul_neg, mul_inv_rev, mul_smul,
    inv_smul_smul₀ h]
  rfl

omit [Fintype ι] in
lemma phase_scale (l : LC ι ℝ) (ξ : Cov) {s : ℝ} (h : s ≠ 0) :
    l.phaseRate (s • ξ) = l.phaseRate ξ := by
  simp only [LC.phaseRate, LC.phasePot, Prod.smul_fst, Prod.smul_snd, tc_scale, Pi.smul_apply,
    ← boxJetL_apply, map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← smul_add]
  rw [mul_inv_rev, mul_smul, inv_smul_smul₀ h]

lemma recip_jet {f : Hy (E → ℝ)} (hf : SmoothJetAt b 1 f x) (lo : 1 ≲[b] f x) :
    SmoothJetAt b 1 (fun y => (f y)⁻¹) x := by
  jgrow [hf, lo, lo.nz (.of_forall one_ne_zero)]

lemma const_jet (d : F) : SmoothJetAt b 1 (fun _ => d) x := by
  jgrow []

section
variable {l : Hy (E → LC ι ℝ)} {k d : Hy (E → V 4)}

omit [DecidableEq ι] in
lemma tc_jet (hl : SmoothJetAt b 1 l x) (hk : SmoothJetAt b 1 k x) :
    SmoothJetAt b 1 (fun y => (l y).tc (k y)) x := by
  have t := hl.fst.map
    (Matrix.transposeLinearEquiv _ _ ℝ ℝ).toLinearMap.toContinuousLinearMap
  exact (mv_jet (hl.fst.add t) hk).neg.apply 0

omit [DecidableEq ι] in
private lemma b_jet (hl : SmoothJetAt b 1 l x) (hk : SmoothJetAt b 1 k x) :
    SmoothJetAt b 1 (fun y => ∑ i, k y i • (l y).b i) x :=
  JAt.sum fun i _ => scale_jet (hk.apply i) (hl.snd.fst.apply i)

lemma phaseRate_jet {ξ : Hy (E → Cov)}
    (hl : SmoothJetAt b 1 l x) (hξ : SmoothJetAt b 1 ξ x)
    (lo : 1 ≲[b] (l x).tc (ξ x).1) :
    SmoothJetAt b 1 (fun y => (l y).phaseRate (ξ y)) x := by
  unfold LC.phaseRate LC.phasePot
  refine scale_jet (recip_jet (tc_jet hl hξ.fst) lo) ((scale_jet ?_ (const_jet 1)).add
    (b_jet hl hξ.fst))
  simpa only [one_mul] using! hl.fst.bilinear (boxJetL ℝ) hξ.snd

lemma rate_jet (hl : SmoothJetAt b 1 l x) (hk : SmoothJetAt b 1 k x)
    (hd : SmoothJetAt b 1 d x) (lo : 1 ≲[b] ((l x).a *ᵥ k x) 0) :
    SmoothJetAt b 1 (fun y => LC.rate (l y).a (d y) (l y).b (k y)) x := by
  have h : SmoothJetAt b 1 (fun y => 2 * ((l y).a *ᵥ k y) 0) x :=
    scale_jet (const_jet 2) ((mv_jet hl.fst hk).apply 0)
  have p : SmoothJetAt b 1 (fun y => d y ⬝ᵥ k y) x :=
    JAt.sum fun i _ => scale_jet (hd.apply i) (hk.apply i)
  exact scale_jet (recip_jet h (by ugrow [lo])) ((scale_jet p (const_jet 1)).sub (b_jet hl hk))

end

lemma rate_bound {l : Hy (LC ι ℝ)} {k d : Hy (V 4)}
    (hl : ‖l‖ ≲[b] 1) (hd : ‖d‖ ≲[b] 1)
    (h : Ev ((l.a *ᵥ k) 0 ≠ 0)) (hk : ‖k‖ ≲[b] (l.a *ᵥ k) 0) :
    ‖LC.rate l.a d l.b k‖ ≲[b] 1 := by
  let k' : Hy (V 4) := ((l.a *ᵥ k) 0)⁻¹ • k
  have n : ‖k'‖ ≲[b] 1 := by
    simp only [k', norm_smul]
    ugrow [h, hk]
  have nz : Ev ((l.a *ᵥ k') 0 = 1) := h.mono fun hn => by
    unfold k'
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hn]
  have lo : 1 ≲[b] (l.a *ᵥ k') 0 := by ugrow [nz]
  have cost := (rate_jet (x := (0 : Hy ℝ)) (.const hl) (.const n) (.const hd) lo).val
  have eq : Ev (LC.rate l.a d l.b k' = LC.rate l.a d l.b k) :=
    h.mono fun hn => rate_scale _ _ _ _ (inv_ne_zero hn)
  have nn := eq.mono fun e => congrArg norm e
  ugrow [cost, nn]

omit [DecidableEq ι] in
lemma divA_jet {l : Hy (V 4 → LC ι ℝ)} {y : Hy (V 4)}
    (hl : SmoothJetAt b 1 l y) : SmoothJetAt b 1 (LC.divA l) y :=
  JAt.pi fun j => JAt.sum fun i _ => ((hl.fst.pd i).apply i).apply j

lemma jCov_jet {φ : Hy (V 4 → ℝ)} {y : Hy (V 4)}
    (hp : SmoothJetAt b 1 φ y) : SmoothJetAt b 1 (jCov φ) y :=
  JAt.prodMk (JAt.pi fun i => hp.pd i) (JAt.pi fun i => JAt.pi fun j => (hp.pd j).pd i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light
