module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Forecast
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.SealMasksAndLocalEstimates
public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.Length
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
import OAI.Analysis.AsymptoticField.RepOn.IntegralRep
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.AsymptoticField.Trajectory.Stability
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Trajectory
open OAI.Analysis.IncompressibleFlow OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade.Score

open Analysis.AsymptoticField Set Filter

section
variable [Scale]

structure Grid where
  b : RepresentativeSequence ℕ
  c : RepresentativeSequence ℕ
  time : ℕ → ℕ → ℝ
  lo : 𝓡
  hi : 𝓡
  order : Ev i, b i ≤ c i
  mono : Ev i, Monotone (time i)
  bottom : Represents (fun i => time i (b i)) lo
  top : Represents (fun i => time i (c i)) hi
  thin {j : RepresentativeSequence ℕ} : (Ev i, j i ∈ Ico (b i) (c i)) →
    Represents (fun i => time i (j i + 1) - time i (j i)) (0 : 𝓡)

namespace Grid

variable (G : Grid)

abbrev span := Icc G.lo G.hi

lemma le : G.lo ≤ G.hi :=
  G.bottom.le G.top <| G.mono.mp (G.order.mono fun _ h m => m h)

abbrev step (j : RepresentativeSequence ℕ) := Ev i, j i ∈ Ico (G.b i) (G.c i)

structure Knot (j : RepresentativeSequence ℕ) (t : 𝓡) : Prop where
  index : Ev i, j i ∈ Icc (G.b i) (G.c i)
  rep : Represents (fun i => G.time i (j i)) t

lemma first : G.Knot G.b G.lo :=
  ⟨G.order.mono (fun _ => left_mem_Icc.mpr), G.bottom⟩

lemma last : G.Knot G.c G.hi :=
  ⟨G.order.mono (fun _ => right_mem_Icc.mpr), G.top⟩

lemma exists_knot {j : RepresentativeSequence ℕ} (hj : Ev i, j i ∈ Icc (G.b i) (G.c i)) :
    ∃ t ∈ G.span, G.Knot j t := by
  obtain ⟨t, ht, hh⟩ := Represents.capture_Icc (x := fun i => G.time i (j i)) G.bottom G.top (by
    filter_upwards [hj, G.mono] with i hi m
    exact ⟨m hi.1, m hi.2⟩)
  exact ⟨t, ht, hj, hh⟩

variable {G} {j k : RepresentativeSequence ℕ} {s t : 𝓡}

lemma Knot.mem (h : G.Knot j t) : t ∈ G.span := by
  obtain ⟨_, ht, h'⟩ := G.exists_knot h.index
  rw [h.rep.eq h'.rep]
  exact ht

lemma Knot.next (h : G.Knot j t) (hj : G.step j) : G.Knot (fun i => j i + 1) t := by
  refine ⟨hj.mono (fun i hi => ⟨hi.1.trans (Nat.le_succ _), hi.2⟩), ?_⟩
  simpa only [sub_add_cancel, zero_add] using (G.thin hj).add h.rep

lemma Knot.within (h : G.Knot j t) (hj : G.step j) {x : RepresentativeSequence ℝ}
    (hx : Ev i, x i ∈ Icc (G.time i (j i)) (G.time i (j i + 1))) : Represents x t := by
  obtain ⟨u, hu, hh⟩ := Represents.capture_Icc h.rep (h.next hj).rep hx
  rwa [hu.2.antisymm hu.1] at hh

variable (G)

def sample (i : ℕ) (x : ℝ) : ℕ :=
  Nat.findGreatest (fun j => G.time i j ≤ max (G.time i (G.b i)) x) (G.c i)

lemma knot_sample (ht : t ∈ G.span) {x : RepresentativeSequence ℝ} (hx : Represents x t) :
    G.Knot (fun i => G.sample i (x i)) t := by
  let j := fun i => G.sample i (x i)
  have h : Ev i, j i ∈ Icc (G.b i) (G.c i) := by
    filter_upwards [G.order] with i hi
    exact ⟨Nat.le_findGreatest hi (le_max_left ..), Nat.findGreatest_le _⟩
  obtain ⟨s, -, hs⟩ := G.exists_knot h
  suffices s = t from this ▸ hs
  apply le_antisymm
  · refine (hs.rep.le (G.bottom.max hx) ?_).trans (max_le ht.1 le_rfl)
    filter_upwards [G.order] with i hi
    exact Nat.findGreatest_spec (P := fun l => G.time i l ≤ max (G.time i (G.b i)) (x i)) hi
      (le_max_left ..)
  · rcases holds_or.mp (h.mono fun _ hi => hi.2.eq_or_lt) with he | hl
    · refine ht.2.trans (G.top.le hs.rep ?_)
      exact he.mono fun i hi => (congrArg (G.time i) hi).ge
    · have hj : G.step j := (h.and hl).mono fun _ hi => ⟨hi.1.1, hi.2⟩
      apply hx.le (hs.next hj).rep
      filter_upwards [hl] with i hi
      apply le_of_not_gt
      intro hc
      exact Nat.not_succ_le_self (j i) (Nat.le_findGreatest hi (hc.le.trans (le_max_right ..)))

lemma covers (ht : t ∈ G.span) : ∃ j, G.Knot j t :=
  ⟨_, G.knot_sample ht (represents_reprSeq _)⟩

section
variable {Y E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model Y (fun _ => E)]

/-- A slope on the step out of the given knot (left endpoint of step).
On flat steps the value of the slope doesn't matter. -/
def Slope (f : ℕ → ℕ → E) (j : RepresentativeSequence ℕ) (v : Y) : Prop :=
  ∃ w : RepresentativeSequence E, Represents w v ∧ Ev i, f i (j i + 1) - f i (j i) =
    (G.time i (j i + 1) - G.time i (j i)) • w i

variable [NormedAddCommGroup Y]

/-- Slopes agree with g to better than ε. -/
def Agrees (f : ℕ → ℕ → E) (g : 𝓡 → Y) (ε : ℝ) : Prop :=
  ∀ ⦃j t⦄, G.Knot j t → G.step j → ∃ v, G.Slope f j v ∧ ‖v - g t‖ < ε

variable {G} {f : ℕ → ℕ → E} {g : 𝓡 → Y} {ε : ℝ}

open _root_.MeasureTheory

variable [CompleteSpace E]

omit [Scale] [CompleteSpace E] in
private lemma telescope {a b : ℕ} {τ : ℕ → ℝ} (hτ : Monotone τ)
    {F : ℕ → E} {D : ℝ → E} (hc : Continuous D)
    (h : ∀ n ∈ Ico a b,
      ‖F (n + 1) - F n - ∫ x in τ n..τ (n + 1), D x‖ ≤ ε * (τ (n + 1) - τ n))
    {j k : ℕ} (hj : j ∈ Icc a b) (hk : k ∈ Icc a b) :
    ‖F k - F j - ∫ x in τ j..τ k, D x‖ ≤ ε * |τ k - τ j| := by
  wlog hjk : j ≤ k generalizing j k
  · rw [← norm_neg, neg_sub', neg_sub, intervalIntegral.integral_symm, neg_neg, abs_sub_comm]
    exact this hk hj (by omega)
  rw [abs_of_nonneg (sub_nonneg.mpr (hτ hjk))]
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ (τ k)) (hc.intervalIntegrable _ _),
      add_comm (_ : E), ← sub_add_sub_cancel (F (k + 1)) (F k), add_sub_add_comm,
      ← sub_add_sub_cancel (τ (k + 1)) (τ k), mul_add]
    exact (norm_add_le ..).trans (add_le_add (h k ⟨hj.1.trans hjk, hk.2⟩)
      (ih ⟨hj.1.trans hjk, (Nat.le_succ k).trans hk.2⟩))

variable [NormedSpace 𝓡 Y] [ModelNorm Y (fun _ => E)]

lemma Agrees.increment (h : G.Agrees f g (Real.exp ε)) (hg : NearlyInternalOn g G.span)
    (hj : G.Knot j s) (hk : G.Knot k t) :
    ∃ v, Represents (fun i => f i (k i) - f i (j i)) v ∧
      ‖v - intervalIntegral s t g‖ ≤ Real.exp ε * ‖t - s‖ := by
  obtain ⟨D, hD, hc⟩ := hg.exists_rep_continuous
  -- Uniform raw comparison on every step.
  have each : Ev i, ∀ n ∈ Ico (G.b i) (G.c i),
      ‖f i (n + 1) - f i n - ∫ x in G.time i n..G.time i (n + 1), D i x‖ ≤
        scalePower ε i * (G.time i (n + 1) - G.time i n) := by
    refine holds_all.mpr fun n => holds_imp.mpr fun hn => ?_
    obtain ⟨u, hu, hu'⟩ := G.exists_knot (hn.mono fun _ z => Ico_subset_Icc_self z)
    obtain ⟨v, ⟨w, hw, hw'⟩, hv⟩ := h hu' hn
    have close : Ev i, ∀ x ∈ Icc (G.time i (n i)) (G.time i (n i + 1)),
        ‖w i - D i x‖ ≤ scalePower ε i := by
      refine holds_all.mpr fun x => holds_imp.mpr fun hx => ?_
      exact ((hw.sub (hD hu (hu'.within hn hx))).eventually_lt hv).mono fun _ z => z.le
    filter_upwards [hw', close, G.mono] with i hw' close hm
    have lt := hm (Nat.le_succ (n i))
    rw [hw', ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub
      intervalIntegrable_const ((hc i).intervalIntegrable _ _),
      ← abs_of_nonneg (sub_nonneg.mpr lt)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le lt]
    exact fun x hx => close x ⟨hx.1.le, hx.2⟩
  have est : Ev i,
      ‖f i (k i) - f i (j i) - ∫ x in G.time i (j i)..G.time i (k i), D i x‖ ≤
        ‖scalePower ε i * (G.time i (k i) - G.time i (j i))‖ := by
    filter_upwards [G.mono, each, hj.index, hk.index] with i hm each ji ki
    rw [norm_mul, Real.norm_of_nonneg (scalePower_pos _ _).le]
    exact telescope hm (hc i) each ji ki
  -- Thus a moderate defect of bounded sharp norm.
  have hd := (represents_cpowN ε).mul (hk.rep.sub hj.rep)
  obtain ⟨z, hz⟩ := (poly_iff_represents (X := Y)).mp (hd.poly.mono est)
  have hR : RepOn D g (uIcc s t) := fun _ _ hx =>
    hD (ordConnected_Icc.uIcc_subset hj.mem hk.mem hx)
  have hi := hR.intervalIntegral hj.rep hk.rep (holds_of_all fun i => (hc i).continuousOn)
  refine ⟨z + intervalIntegral s t g, ?_, ?_⟩
  · simpa only [sub_add_cancel] using hz.add hi
  · simpa only [add_sub_cancel_right, norm_mul, norm_cpowN] using hz.norm_le_norm_of_ev hd est

structure Projects (G : Grid) (f : ℕ → ℕ → E) (p : 𝓡 → Y) : Prop where
  ni : NearlyInternalOn p G.span
  knot {j : RepresentativeSequence ℕ} {t : 𝓡} : G.Knot j t → Represents (fun i => f i (j i)) (p t)

lemma Agrees.projects (h : G.Agrees f (fun _ => (0 : Y)) (Real.exp ε))
    (hc : ∃ v : Y, Represents (fun i => f i (G.c i)) v) :
    ∃ p : 𝓡 → Y, G.Projects f p := by
  obtain ⟨v, hc⟩ := hc
  have atTime (t : 𝓡) (ht : t ∈ G.span) :
      ∃ a : Y, ∀ j, G.Knot j t → Represents (fun i => f i (j i)) a := by
    obtain ⟨k, hk⟩ := G.covers ht
    obtain ⟨w, hw, -⟩ := h.increment (.const _) G.last hk
    have ha : Represents (fun i => f i (k i)) (w + v) := by
      simpa only [sub_add_cancel] using hw.add hc
    refine ⟨w + v, fun j hj => ?_⟩
    obtain ⟨z, hz, hz'⟩ := h.increment (.const _) hk hj
    have : z = 0 := by simpa using hz'
    simpa only [this, sub_add_cancel, zero_add] using hz.add ha
  choose! p hp using atTime
  refine ⟨p, ⟨fun i t => f i (G.sample i t), ?_⟩, fun hj => hp _ hj.mem _ hj⟩
  exact fun _ _ ht hx => hp _ ht _ (G.knot_sample ht hx)

end

variable {Y E : Type} [Model Y (fun _ => E)] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

def primitive (G : Grid) (d : 𝓡 → Y) (v : Y) : CCurve Y :=
  ⟨fun t => intervalIntegral G.lo t d + v, d⟩

variable {G} {d : 𝓡 → Y}

lemma regular [ModelVectorSpace Y (fun _ => E)] (hd : NearlyInternalOn d G.span) (v : Y) :
    (G.primitive d v).Reg G.span where
  ni := by
    refine (NearlyInternalOn.ci ?_ (.const _) .id).add (.const v)
    exact hd.comp NearlyInternalOn.id.snd fun _ h => ordConnected_Icc.uIcc_subset G.first.mem h.1 h.2
  ni_d := hd
  deriv _ ht := (hasDerivWithinAt_intervalIntegral ordConnected_Icc hd G.first.mem ht).add_const _

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [ModelNorm Y (fun _ => E)] [CompleteSpace E]

lemma Agrees.error {f : ℕ → ℕ → E} {ε : ℝ} {p : 𝓡 → Y}
    (h : G.Agrees f d (Real.exp ε)) (hp : G.Projects f p) (hd : NearlyInternalOn d G.span)
    {t : 𝓡} (ht : t ∈ G.span) :
    ‖p t - G.primitive d (p G.lo) t‖ ≤ Real.exp ε * ‖t - G.lo‖ := by
  obtain ⟨_, hj⟩ := G.covers ht
  obtain ⟨_, r, e⟩ := h.increment hd G.first hj
  rw [r.eq ((hp.knot hj).sub (hp.knot G.first)), sub_sub, add_comm] at e
  exact e

end Grid

end

/-!
## Wind scripts as grid paths

We price the variation along a single unit vector, renormalized after
each update. Tracking $1+\Delta h$, the one-step growth factor,
avoids logs (or divisibility issues at zero); it still yields the same
limiting slope equation for $h$.

The grid-array slope test is in terms of knots representing Col times.
On positive steps, noisy motion and variation agree to high precision
in slope with the reference field, at the new position with noise
removed (and old normalized vector). The comparison is made in Col,
notably the slope of $h$ is estimated using that mesh widths become
zero there.
-/

open scoped FastVector FastCol

namespace Route

variable (f : Route)

abbrev amp (j : ℕ) : R3 →L[ℝ] R3 := Cubature.amp (f.dt j) (f.u j) (f.y (j + 1))
abbrev gradient (j : ℕ) := fderiv ℝ (f.u j) (f.y (j + 1))

lemma amp_apply (j : ℕ) (x : R3) : f.amp j x = x + f.dt j • f.gradient j x := rfl

/-- Propagate a maximizing vector and record a cost. -/
structure Dial (b : ℕ) where
  e : ℕ → R3
  h : ℕ → ℝ
  unit j : ‖e j‖ = 1
  initial : ‖f.m b‖ ≤ ‖f.m b (e b)‖
  turn {j} : b ≤ j → ‖f.amp j (e j)‖ • e (j + 1) = f.amp j (e j)
  record j : h (j + 1) - h j = ‖f.amp j (e j)‖ - 1

theorem hasDial (b : ℕ) : Nonempty (f.Dial b) := by
  obtain ⟨v, hv, hv'⟩ := (isCompact_sphere (0 : R3) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (f.m b).continuous.norm.continuousOn
  have next (x : R3) : ∃ y : R3, ‖y‖ = 1 ∧ ‖x‖ • y = x := by
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨v, mem_sphere_zero_iff_norm.mp hv, by simp⟩
    · refine ⟨‖x‖⁻¹ • x, ?_, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  choose normalize unit recover using next
  let e : ℕ → R3 := Nat.rec v (fun j x => if b ≤ j then normalize (f.amp j x) else v)
  have init : e b = v := by
    cases b with
    | zero => rfl
    | succ b => exact ite_eq_right (Nat.not_succ_le_self _)
  let h : ℕ → ℝ := Nat.rec 0 (fun j x => (‖f.amp j (e j)‖ - 1) + x)
  refine ⟨e, h, ?_, ?_, ?_, ?_⟩
  · rintro (_ | j)
    · exact mem_sphere_zero_iff_norm.mp hv
    · change ‖ite _ _ _‖ = 1
      split
      · exact unit _
      · exact mem_sphere_zero_iff_norm.mp hv
  · rw [init]
    exact ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
      (fun _ hx => hv' (mem_sphere_zero_iff_norm.mpr hx))
  · intro j hj
    rw [show e (j + 1) = normalize (f.amp j (e j)) from ite_eq_left hj, recover]
  · exact fun j => add_sub_cancel_right _ _

@[no_expose] def dial (b : ℕ) : f.Dial b := Classical.choice (f.hasDial b)

variable {f} [Scale] [Params] [Calendar] {i a b c : ℕ}

/-- The dial measures an upper bound on matrix amplification. -/
lemma Dial.gain (d : f.Dial b) (w : f.Walk i a b c) :
    f.gain b c (Real.exp (d.h c - d.h b)) := by
  intro hc
  have aux (j) (lo : b ≤ j) (hi : j ≤ c) :
      ‖f.m j (d.e j)‖ ≤ Real.exp (d.h c - d.h j) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [hc, one_apply_eq_self, d.unit, sub_self, Real.exp_zero]
    | of_succ j hj ih =>
      rw [(w.step ⟨lo, hj⟩).2, mul_apply_eq_comp, ← d.turn lo,
        map_smul, norm_smul, norm_norm,
        ← sub_add_sub_cancel (d.h c) (d.h (j + 1)), Real.exp_add, mul_comm]
      refine mul_le_mul (ih (lo.trans (Nat.le_succ _))) ?_ (norm_nonneg _) (Real.exp_pos _).le
      rw [d.record]
      exact (sub_add_cancel _ _).ge.trans (Real.add_one_le_exp _)
  exact d.initial.trans (aux _ le_rfl w.order)

end Route

open Calendar
variable [Scale]

open Guard

lemma vSmall {x : RepresentativeSequence R3} {d : RepresentativeSequence ℝ} {r : 𝓡}
    (hr : Represents d r) (h : Ev i, ‖x i‖ ≤ d i) :
    ∃ y, VRep x y ∧ ‖y‖ ≤ ‖r‖ := by
  obtain ⟨y, hy⟩ := VRep.of_poly (hr.poly.mono
    (h.mono fun _ hi => hi.trans (le_abs_self _)))
  refine ⟨y, hy, ?_⟩
  rw [← norm_clen]
  exact norm_mono (clen_nonneg _) (hy.clen.le hr h)

section
variable [p : Params] [Calendar]

lemma time_represents (a j : RepresentativeSequence ℕ) :
    ∃ t ∈ Icc (0 : 𝓡) 2, Represents (fun i => time i (a i) (j i)) t :=
  Represents.capture_Icc Represents.zero (Represents.ofNat 2) (holds_of_all fun i =>
    ⟨time_nonneg .., (time_lt_last ..).le.trans (Age.R.good i).last_lt_two.le⟩)

lemma delta_represents (a j : RepresentativeSequence ℕ) :
    Represents (fun i => delta i (a i) (j i)) (0 : 𝓡) := by
  refine Represents.zero.congr_rapid (rapid_of_chilly (by norm_num : (0 : ℝ) < 4)
    (holds_of_all fun i => ?_))
  simpa only [Pi.sub_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg (delta_nonneg ..)] using
    delta_le i (a i) (j i)

variable [Almanac] [Propellant]

/-- A sequence of wind scripts. -/
structure Flight where
  a : RepresentativeSequence ℕ
  b : RepresentativeSequence ℕ
  c : RepresentativeSequence ℕ
  f : RepresentativeSequence Route
  script : Ev i, (f i).Script i (a i) (b i) (c i)

namespace Flight
variable (F : Flight)

abbrev τ (i : ℕ) := time i (F.a i)

def g : Grid where
  b := F.b
  c := F.c
  time := F.τ
  lo := (time_represents F.a F.b).choose
  hi := (time_represents F.a F.c).choose
  order := F.script.mono fun _ h => h.order
  mono := holds_of_all fun _ => time_mono ..
  bottom := (time_represents F.a F.b).choose_spec.2
  top := (time_represents F.a F.c).choose_spec.2
  thin := fun _ => delta_represents ..

lemma bottom : Represents (fun i => F.τ i (F.b i)) F.g.lo := F.g.bottom
lemma top : Represents (fun i => F.τ i (F.c i)) F.g.hi := F.g.top

lemma nneg : 0 ≤ F.g.lo := Represents.zero.le F.bottom (holds_of_all fun _ => time_nonneg ..)

lemma short {t} (ht : t ∈ F.g.span) : ‖t - F.g.lo‖ ≤ 1 := by
  have hh : F.g.hi ≤ 2 := (time_represents F.a F.c).choose_spec.1.2
  exact (norm_mono (sub_nonneg.mpr ht.1)
    ((sub_le_self _ F.nneg).trans (ht.2.trans hh))).trans_eq (norm_ofNat_col _)

lemma lifetime : F.g.span ⊆ life :=
  Icc_subset_Icc ((neg_nonpos.mpr zero_le_one).trans F.nneg)
    (F.top.le Slot.represents_physLast (holds_of_all fun _ => (time_lt_last ..).le))

/-! ### Arrays -/

abbrev dial (i : ℕ) := (F.f i).dial (F.b i)
abbrev X (i j : ℕ) := ((F.f i).pos j).ofLp
abbrev Y (i j : ℕ) := ((F.dial i).e j).ofLp
abbrev H (i : ℕ) := (F.dial i).h

variable {j : RepresentativeSequence ℕ} {t : 𝓡}

abbrev e (j : RepresentativeSequence ℕ) (i) := (F.dial i).e (j i)
abbrev pos (j : RepresentativeSequence ℕ) (i) := (F.f i).pos (j i)
abbrev obs (j : RepresentativeSequence ℕ) (i) := (F.f i).y (j i)

lemma direction (j : RepresentativeSequence ℕ) : ∃ y, VRep (F.e j) y ∧ clen y = 1 := by
  have h : Ev i, ‖F.e j i‖ = 1 := holds_of_all fun i => (F.dial i).unit _
  obtain ⟨y, hy, -⟩ := vSmall Represents.one (h.mono fun _ => le_of_eq)
  exact ⟨y, hy, (hy.clen.congr h).eq Represents.one⟩

variable [far : HarmonicTransfer.FarApart]
include far

lemma noise (hj : F.g.Knot j t) :
    ∃ z, VRep (fun i => (F.f i).z (j i)) z ∧ ‖z‖ ≤ micro 291 := by
  obtain ⟨z, hz, hz'⟩ := vSmall
    ((Represents.ofNat 2).mul ((represents_cpowN _).inv (cpowN_pos _).ne'))
    ((F.script.and hj.index).mono fun _ h => h.1.noise h.2)
  exact ⟨z, hz, hz'.trans (by trop)⟩

lemma near (hj : F.g.Knot j t) {x} (hx : VRep (F.pos j) x) :
    VNear (F.obs j) x (micro 291) := by
  obtain ⟨z, hz, hz'⟩ := F.noise hj
  refine ⟨x + z, (hx.add hz).congr (holds_of_all fun _ => sub_add_cancel ..), ?_⟩
  simpa using hz'

lemma exists_position [Classic] (hj : F.g.Knot j t) {k : RepresentativeSequence ℕ}
    (q : Ev i, 0.001 ≤ Q i (F.τ i (k i)) (F.obs j i)) :
    ∃ x, VRep (F.pos j) x := by
  have h : Ev i, ‖F.obs j i‖ ≤ big 282 i := by
    filter_upwards [Classic.good, q] with i stamp h
    exact Stamped.q.small (time_season ..) h
  obtain ⟨y, hy, -⟩ := vSmall (represents_cpowN _) h
  obtain ⟨z, hz, -⟩ := F.noise hj
  exact ⟨_, hy.sub hz⟩

lemma terminal [Classic] : ∃ x, VRep (F.pos F.c) x :=
  F.exists_position (k := F.c) F.g.last (F.script.mono fun _ h =>
    le_trans (by norm_num) h.bay.1)

/-! ### Slope calculation -/

abbrev δ (j : RepresentativeSequence ℕ) (i) := delta i (F.a i) (j i)

omit far

omit [Scale] [Params] [Calendar] [Almanac] [Propellant] in
/-- Growth λ in a step, expressed via difference of squares; and
the increment of direction by the normalization identity. -/
private lemma rates {a u v w : R3} {d : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖a‖ • v = a) (ha : a - u = d • w) :
    let l := dot (a + u) w / (‖a‖ + 1)
    ‖a‖ - 1 = d * l ∧ v - u = d • (w - l • v) := by
  intro l
  have h : ‖a‖ - 1 = d * l := by
    unfold l
    rw [← mul_div_assoc, eq_div_iff (by positivity), ← dot_smul_right, ← ha,
      dot_sub_right, dot_add_left, dot_add_left, dot_self, dot_self, dot_comm u a, hu]
    ring
  refine ⟨h, ?_⟩
  rw [smul_sub, ← ha, smul_smul, ← h, sub_smul, hv, one_smul]
  abel

lemma slope_YH (step : F.g.step j)
    {y} (hy : VRep (F.e j) y) (unit : clen y = 1)
    {d : RepresentativeSequence R3} {w} (hw : VRep d w)
    (steer : Ev i, (F.f i).dt (j i) • (F.f i).gradient (j i) (F.e j i) =
      F.δ j i • d i) :
    F.g.Slope F.Y j (w - dotProduct y w • y) ∧ F.g.Slope F.H j (dotProduct y w) := by
  let a i := (F.f i).amp (j i) (F.e j i)
  let v := F.e (fun i => j i + 1)
  let l := fun i => dot (a i + F.e j i) (d i) / (‖a i‖ + 1)
  have turn : Ev i, ‖a i‖ • v i = a i :=
    step.mono fun i hj => (F.dial i).turn hj.1
  have diff : Ev i, a i - F.e j i = F.δ j i • d i := by
    filter_upwards [steer] with i eq
    unfold a
    rw [Route.amp_apply, add_sub_cancel_left, eq]
  have ha : VRep a y := by
    have rep := (hw.smul (delta_represents F.a j)).add hy
    rw [zero_smul, zero_add] at rep
    exact rep.congr (diff.mono fun i h => (sub_eq_iff_eq_add.mp h).symm)
  have normA : Represents (fun i => ‖a i‖) (1 : 𝓡) := unit ▸ ha.clen
  have hv : VRep v y := by
    obtain ⟨y', hy', -⟩ := F.direction (fun i => j i + 1)
    have r : VRep a y' := by
      simpa only [one_smul] using (hy'.smul normA).congr turn
    exact r.eq ha ▸ hy'
  have hl : Represents l (dotProduct y w) := by
    have pn : (1 : 𝓡) + 1 ≠ 0 := add_pos zero_lt_one zero_lt_one |>.ne'
    have hh := ((ha.add hy).dot hw).div (normA.add Represents.one) pn
    have eq : dotProduct (y + y) w / (1 + 1) = dotProduct y w := by
      rw [div_eq_iff pn, add_dotProduct, mul_add, mul_one]
    exact eq ▸ hh
  refine ⟨⟨_, hw.sub (hv.smul hl), ?_⟩, ⟨_, hl, ?_⟩⟩
  · filter_upwards [turn, diff] with i t d
    exact congrArg WithLp.ofLp (rates ((F.dial i).unit _) t d).2
  · filter_upwards [turn, diff] with i t d
    exact ((F.dial i).record _).trans (rates ((F.dial i).unit _) t d).1

end Flight

end

section
variable [Keel]
open Keel

abbrev gradAt (t : 𝓡) (x y : AsymptoticVector3) := fderiv 𝓡 (v t) x y
abbrev hRate (t : 𝓡) (x y : AsymptoticVector3) := dotProduct y (gradAt t x y)
abbrev yRate (t : 𝓡) (x y : AsymptoticVector3) := gradAt t x y - hRate t x y • y

end

section
variable [p : Params]

abbrev pitch := micro 290.5
abbrev wide := large 276

section
variable {Y E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Model Y (fun _ => E)] [NormedAddCommGroup Y]

/-- Slopes close to nominal rates and bounded. -/
def Rates (g : Grid) (f : ℕ → ℕ → E) (j : RepresentativeSequence ℕ) (s : Y) : Prop :=
  ∃ r, g.Slope f j r ∧ ‖r - s‖ < pitch ∧ ‖r‖ < wide

variable {g : Grid} {f : ℕ → ℕ → E}

lemma Rates.coarse {j : RepresentativeSequence ℕ} {s : Y} (h : Rates g f j s) :
    ∃ r : Y, g.Slope f j r ∧ ‖r - 0‖ < wide := by
  obtain ⟨_, h, -, e⟩ := h
  exact ⟨_, h, by simpa⟩

lemma Rates.fine {j : RepresentativeSequence ℕ} {s : Y} (h : Rates g f j s) :
    ∃ r, g.Slope f j r ∧ ‖r - s‖ < pitch :=
  let ⟨_, h, d, _⟩ := h
  ⟨_, h, d⟩

end

/-- Convert a velocity (or strain) value into a slope, on a step of
nominal duration δ and actual duration dt. On zero-duration steps
we can choose any slope. -/
private lemma adjusted [HarmonicTransfer.FarApart] {dt δ : RepresentativeSequence ℝ}
    {x : RepresentativeSequence R3} {u v : AsymptoticVector3}
    (nn : Ev i, 0 ≤ δ i)
    (clock : Ev i, |dt i - δ i| ≤ δ i / vpow 0.1 i)
    (exterior : (Ev i, 0 < δ i) → VNear x u (micro 291))
    (near : ‖u - v‖ ≤ micro 290.8)
    (small : ‖v‖ ≤ large 275) :
    ∃ y w, VRep y w ∧
      (Ev i, dt i • x i = δ i • y i) ∧ ‖w - v‖ < pitch ∧ ‖w‖ < wide := by
  by_cases rise : Ev i, 0 < δ i
  · obtain ⟨a, ra, tiny⟩ := exterior rise
    -- Relative timing error is very small.
    let err i := (dt i - δ i) / δ i
    have bound : Ev i, |err i| ≤ (vpow 0.1 i)⁻¹ := by
      filter_upwards [rise, clock] with i hi h
      unfold err
      rw [abs_div, abs_of_pos hi, div_le_iff₀ hi, mul_comm, ← div_eq_mul_inv]
      exact h
    have rp := (represents_cpowN (Expo.visc * 0.1)).inv (cpowN_pos _).ne'
    obtain ⟨d, -, hd⟩ := rp.neg.capture_Icc rp (bound.mono fun _ hi => abs_le.mp hi)
    have dn : ‖d‖ ≤ micro 291 :=
      (hd.norm_le_norm_of_ev rp (bound.mono fun _ hi =>
        hi.trans (le_abs_self _))).trans (by trop)
    refine ⟨_, _, (ra.smul hd).add ra, ?_, ?_, by trop⟩
    · filter_upwards [rise] with i hi
      unfold err
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hi.ne', ← add_smul, sub_add_cancel]
    · rw [add_sub_assoc, ← sub_add_sub_cancel a u]
      trop
  obtain ⟨y, ry⟩ := VRep.exists_rep v
  refine ⟨y, v, ry, ?_, by rw [sub_self, norm_zero]; exact Real.exp_pos _, by trop⟩
  filter_upwards [holds_not.mpr rise, nn, clock] with i hi n h
  rw [le_antisymm (not_lt.mp hi) n] at h ⊢
  simp at h
  simp [h]

private lemma angle {w y d : AsymptoticVector3} (hy : ‖y‖ = 1)
    (hw : ‖w - d‖ < pitch ∧ ‖w‖ < wide) :
    ‖(w - dotProduct y w • y) - (d - dotProduct y d • y)‖ < pitch ∧
    ‖w - dotProduct y w • y‖ < wide ∧
    ‖dotProduct y w - dotProduct y d‖ < pitch ∧ ‖dotProduct y w‖ < wide := by
  have := norm_dotProduct_le y w
  have := norm_dotProduct_le y (w - d)
  rw [sub_sub_sub_comm, ← sub_smul, ← dotProduct_sub]
  exact ⟨by trop, by trop, by trop, by trop⟩

namespace Flight
open Keel

variable [Calendar] [Almanac] [Propellant]
  [Keel]
  [HarmonicTransfer.FarApart] [Classic] [Atmosphere] [Seaworthy]

variable (F : Flight) {j : RepresentativeSequence ℕ} {t : 𝓡}

/-- Local slope comparison at the noise-removed position at the new knot,
and direction at the old knot. -/
lemma rates_step (hj : F.g.Knot j t) (step : F.g.step j) :
    ∃ x y, VRep (F.pos (fun i => j i + 1)) x ∧ VRep (F.e j) y ∧
      Rates F.g F.X j (v t x) ∧ Rates F.g F.Y j (yRate t x y) ∧
      Rates F.g F.H j (hRate t x y) := by
  have ht := F.lifetime hj.mem
  obtain ⟨y, hy, unit⟩ := F.direction j
  have shape : ‖y‖ = 1 := by rw [← norm_clen, unit, norm_one]
  have next := hj.next step
  obtain ⟨x, hx⟩ := F.exists_position (k := j) next
    ((F.script.and step).mono fun _ h => le_trans (by norm_num) (h.1.like h.2).bay.1)
  obtain ⟨z, hz, tiny⟩ := F.near next hx

  let dt i := (F.f i).dt (j i)
  have nn : Ev i, 0 ≤ F.δ j i := holds_of_all fun _ => delta_nonneg ..
  have clock : Ev i, |dt i - F.δ j i| ≤ F.δ j i / vpow 0.1 i :=
    (F.script.and step).mono fun _ h => h.1.timing h.2
  have agreement (rise : Ev i, 0 < F.δ j i) :
      NearWind (fun i => (F.f i).u (j i)) (F.obs (fun i => j i + 1)) (F.e j) t z y := by
    apply Atmosphere.exterior (a := F.a) (j := j) hj.rep hz hy shape.le
    filter_upwards [F.script, step, rise] with i w hi up
    exact (w.like hi).wind (time_step.mp (sub_pos.mp up))

  have reg := Seaworthy.vehicle
  refine ⟨x, y, hx, hy, ?_, ?_⟩
  · obtain ⟨_, _, ru, move, est⟩ := adjusted nn clock (fun h => (agreement h).1)
      ((reg.lip ht z x).trans (by trop [tiny])) (reg.value ht x)
    refine ⟨_, ⟨_, ru, ?_⟩, est⟩
    filter_upwards [F.script, step, move] with i w hi eq
    exact congrArg WithLp.ofLp ((w.step hi).1.trans eq)
  · obtain ⟨_, _, rd, steer, est⟩ := adjusted nn clock (fun h => (agreement h).2)
      ((reg.d_lip ht x z y).trans (by trop [tiny, shape]))
      ((reg.d ht x y).trans (by rw [shape, mul_one]))
    obtain ⟨ys, hs⟩ := F.slope_YH step hy unit rd steer
    have est := angle shape est
    exact ⟨⟨_, ys, est.1, est.2.1⟩, _, hs, est.2.2⟩

/-- Descend the position and direction arrays; slopes compared along the
descended path. -/
lemma projection :
    ∃ x y, F.g.Projects F.X x ∧ F.g.Projects F.Y y ∧
      F.g.Agrees F.X (fun t => v t (x t)) pitch ∧
      F.g.Agrees F.Y (fun t => yRate t (x t) (y t)) pitch ∧
      F.g.Agrees F.H (fun t => hRate t (x t) (y t)) pitch := by
  have bx : F.g.Agrees F.X (fun _ => (0 : AsymptoticVector3)) wide := by
    intro _ _ hj s
    obtain ⟨_, _, -, -, h⟩ := F.rates_step hj s
    exact h.1.coarse
  have by' : F.g.Agrees F.Y (fun _ => (0 : AsymptoticVector3)) wide := by
    intro _ _ hj s
    obtain ⟨_, _, -, -, h⟩ := F.rates_step hj s
    exact h.2.1.coarse
  obtain ⟨x, hx⟩ := bx.projects F.terminal
  obtain ⟨_, last, -⟩ := F.direction F.c
  obtain ⟨y, hy⟩ := by'.projects ⟨_, last⟩

  have rates {j t} (hj : F.g.Knot j t) (s : F.g.step j) :
      Rates F.g F.X j (v t (x t)) ∧ Rates F.g F.Y j (yRate t (x t) (y t)) ∧
      Rates F.g F.H j (hRate t (x t) (y t)) := by
    obtain ⟨_, _, e, d, h⟩ := F.rates_step hj s
    rwa [← e.eq (hx.knot (hj.next s)), ← d.eq (hy.knot hj)]
  exact ⟨x, y, hx, hy,
    fun _ _ hj s => (rates hj s).1.fine,
    fun _ _ hj s => (rates hj s).2.1.fine,
    fun _ _ hj s => (rates hj s).2.2.fine⟩

end Flight
end

/-! ### Integrated trail -/

private lemma clog_small {a : 𝓡} (ha : 0 < a) (hu : ‖a‖ = 1) :
    ‖clog a‖ ≤ ‖a - 1‖ := by
  rcases le_total 0 (clog a) with h | h
  · exact norm_mono h (clog_le_sub_one_of_pos ha)
  · rw [← norm_neg]
    refine (norm_mono (neg_nonneg.mpr h) (?_ : -clog a ≤ a⁻¹ - 1)).trans ?_
    · simpa using clog_le_sub_one_of_pos (inv_pos.mpr ha)
    · rw [show a⁻¹ - 1 = (1 - a) * a⁻¹ by rw [sub_mul, one_mul, mul_inv_cancel₀ ha.ne'],
        norm_mul, norm_inv, hu, inv_one, mul_one, norm_sub_rev]

namespace Flight

open Keel

variable [p : Params] [Keel] [far : HarmonicTransfer.FarApart]
include far

omit [Keel] far in
private lemma correction {y z : AsymptoticVector3}
    (hy : clen y = 1) (hu : ‖z‖ = 1) (h : ‖y - z‖ ≤ pitch) :
    ‖clog (dotProduct z z) / 2‖ ≤ pitch := by
  rw [norm_div, norm_ofNat_col, div_one]
  have ne : z ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  refine (clog_small (asymptoticVector_dot_self_pos ne)
    (by rw [norm_dotProduct_self, hu, one_pow])).trans ?_
  rw [norm_sub_rev, show (1 : 𝓡) = dotProduct y y by rw [← sq_clen, hy, one_pow],
    ← sub_add_sub_cancel _ (dotProduct y z), ← dotProduct_sub, ← sub_dotProduct]
  have : ‖y‖ = 1 := by rw [← norm_clen, hy, norm_one]
  trop [*, norm_dotProduct_le y (y - z), norm_dotProduct_le (y - z) z]

private lemma variation (reg : CVehicle life v (large 275)) {t} (ht : t ∈ life)
    {x y X Y} (hy : ‖y‖ = 1) (hx : ‖x - X‖ ≤ pitch) (hey : ‖y - Y‖ ≤ pitch) :
    ‖yRate t x y + hRate t x y • Y - gradAt t X Y‖ ≤ toll := by
  have dh : ‖hRate t x y‖ ≤ large 275 :=
    (norm_dotProduct_le ..).trans (by trop [reg.d ht x y, hy])
  rw [yRate, sub_add, ← smul_sub, sub_right_comm,
    ← sub_add_sub_cancel (gradAt t x y) (gradAt t X y), gradAt, gradAt, gradAt, ← map_sub]
  trop [reg.d_lip ht X x y, reg.d ht X (y - Y), *]

variable [Calendar] [Almanac] [Propellant]
variable (F : Flight)

abbrev cost (i : ℕ) := F.H i (F.c i) - F.H i (F.b i)

/-- The trail spends approximately the dial cost and comes close to
the desired observed endpoints. -/
structure Trace where
  q : CTrail
  along : q.Along F.g.span toll v
  start : AsymptoticVector3
  finish : AsymptoticVector3
  start_rep : VRep (F.obs F.b) start
  finish_rep : VRep (F.obs F.c) finish
  start_near : ‖start - q.x F.g.lo‖ ≤ pitch
  finish_near : ‖finish - q.x F.g.hi‖ ≤ pitch
  bill : 𝓡
  bill_represents : Represents F.cost bill
  bill_near : ‖bill - (q.amount F.g.hi - q.amount F.g.lo)‖ ≤ pitch

variable [Classic] [Atmosphere] [Seaworthy]

lemma trace : Nonempty F.Trace := by
  obtain ⟨x, y, hx, hy, ax, ay, ah⟩ := F.projection
  have unit {t} (ht : t ∈ F.g.span) : clen (y t) = 1 := by
    obtain ⟨j, hj⟩ := F.g.covers ht
    obtain ⟨_, hj', ej⟩ := F.direction j
    exact (hj'.eq (hy.knot hj)) ▸ ej
  have normY {t} (ht : t ∈ F.g.span) : ‖y t‖ = 1 := by
    rw [← norm_clen, unit ht, norm_one]

  -- New curves by integration, close to the old ones.
  let dx := fun t => v t (x t)
  let dy := fun t => yRate t (x t) (y t)
  let dh := fun t => hRate t (x t) (y t)
  let q : CTrail :=
    ⟨F.g.primitive dx (x F.g.lo), F.g.primitive dy (y F.g.lo), F.g.primitive dh 0⟩
  have reg := Seaworthy.vehicle
  have nx : NearlyInternalOn dx F.g.span :=
    reg.ni.comp (NearlyInternalOn.id.prod hx.ni) (fun _ ht => ⟨F.lifetime ht, trivial⟩)
  have nd : NearlyInternalOn (fun t => gradAt t (x t) (y t)) F.g.span :=
    reg.ni_d.comp ((NearlyInternalOn.id.prod hx.ni).prod hy.ni)
      (fun _ ht => ⟨⟨F.lifetime ht, trivial⟩, trivial⟩)
  have nh : NearlyInternalOn dh F.g.span := hy.ni.dot nd
  have ny : NearlyInternalOn dy F.g.span := nd.sub (nh.smul hy.ni)
  have ex {t} (ht : t ∈ F.g.span) : ‖x t - q.x t‖ ≤ pitch :=
    (ax.error hx nx ht).trans (mul_le_of_le_one_right (Real.exp_pos _).le (F.short ht))
  have ey {t} (ht : t ∈ F.g.span) : ‖y t - q.y t‖ ≤ pitch :=
    (ay.error hy ny ht).trans (mul_le_of_le_one_right (Real.exp_pos _).le (F.short ht))
  have normQ {t} (ht : t ∈ F.g.span) : ‖q.y t‖ = 1 := by trop [normY ht, ey ht]

  -- Small errors in both equations.
  have along : q.Along F.g.span toll v := by
    refine ⟨⟨F.g.regular nx _, ?_⟩, F.g.regular ny _, F.g.regular nh _, ?_, ?_⟩
    · exact fun t ht => (reg.lip (F.lifetime ht) (x t) (q.x t)).trans (by trop [ex ht])
    · exact fun _ ht => norm_ne_zero_iff.mp (by rw [normQ ht]; exact one_ne_zero)
    · intro t ht
      rw [normQ ht, mul_one]
      exact variation reg (F.lifetime ht) (normY ht) (ex ht) (ey ht)

  -- Endpoint observations and bill.
  have endpoint {j t} (hj : F.g.Knot j t) : VNear (F.obs j) (q.x t) pitch :=
    ((F.near hj (hx.knot hj)).mono (by trop)).shift (ex hj.mem)
  obtain ⟨a, ar, an⟩ := endpoint F.g.first
  obtain ⟨b, br, bn⟩ := endpoint F.g.last
  obtain ⟨c, cr, cn⟩ := ah.increment nh F.g.first F.g.last
  refine ⟨q, along, a, b, ar, br, an, bn, c, cr, ?_⟩
  have ch : ‖c - (q.h F.g.hi - q.h F.g.lo)‖ ≤ pitch := by
    simpa only [q, Grid.primitive, intervalIntegral_same, add_zero, sub_zero] using cn.trans
      (mul_le_of_le_one_right (Real.exp_pos _).le (F.short F.g.last.mem))
  have cor {t} (ht : t ∈ F.g.span) := correction (unit ht) (normQ ht) (ey ht)
  rw [CTrail.amount, CTrail.amount, add_sub_add_comm, sub_add_eq_sub_sub]
  trop [ch, cor F.g.first.mem, cor F.g.last.mem]

end Flight

end StableCascade.PhysicalCascade.Score

end

end OAI.MathematicalPhysics.NavierStokes
