module

public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
public import OAI.MathematicalPhysics.NewtonianGravity.Three.TracksSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks.Ctrl
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.RotationCalculus
import OAI.MathematicalPhysics.NewtonianGravity.Triple.RemoteSystem
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits
import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.TrailAPI
import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Step
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Three.CoreBasic

/-!
# Rotation, estimates, and concatenation of tracks

## Rotating the isolated steps

When concatenating tracks we rotate all subsequent steps by the yaw in
the isolated arrow just traversed. This works also for the remote steps
and their compact ranges (including at remote scale zero). We also
record quantitative control of the horizontal moments.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks

open Triple Track Set
open scoped FastNormed FastBox FastBoxCLM FastCoord

variable {d : ℕ}

/-- Rotate an isolated state in step coordinates. -/
@[expose] def rot {d : ℕ} (θ : ℝ) : Pt d →L[ℝ] Pt d :=
  mapPt (azimuth d θ)

lemma rot_add (hd : d = 2 ∨ d = 3) (a b : ℝ) (x : Pt d) :
    rot (a + b) x = rot a (rot b x) := by
  unfold rot
  rw [azimuth_add hd]
  rfl

lemma rot_zero (x : Pt d) : rot 0 x = x := by
  rw [rot, azimuth_zero]
  rfl

lemma periodic_rot (d : ℕ) :
    Function.Periodic (rot (d := d)) (2 * Real.pi) :=
  fun θ => congrArg mapPt (azimuth_periodic d θ)

lemma analyticAt_rot (d : ℕ) (θ : ℝ) : AnalyticAt ℝ (rot (d := d)) θ :=
  AnalyticAt.ngClm (analyticAt_azimuth d θ) (mapPtL d d)

lemma continuous_rot (d : ℕ) : Continuous (rot (d := d)) :=
  continuous_iff_continuousAt.2 fun θ => (analyticAt_rot d θ).continuousAt

lemma compact_rot (d : ℕ) : IsCompact (range (rot (d := d))) :=
  (periodic_rot d).compact_of_continuous Real.two_pi_pos.ne' (continuous_rot d)

open NC in
lemma runs_rot {ι : Type} {C : Ctx ι} {a : ι → ℝ} {x : ι → Pt d}
    (ha : RunsR .nc C a) (hx : RunsR .nc C x) :
    RunsR .nc C (fun i => rot (a i) (x i)) := by
  unfold rot mapPt mapQ
  nc

/-! ### Envelopes for rotation -/

variable {m : Triple.M} {t σ : ℝ} {x y : Pt d}

lemma pass_rot (hd : d = 2 ∨ d = 3) (hm : m.Pos) (θ : ℝ)
    (hp : Split.B.Pass m t x y) : Split.B.Pass m t (rot θ x) (rot θ y) :=
  (Split.B.pass_map_iff hm (isRot_azimuth hd θ).norm_map).mpr hp

private lemma far_rot (hd : d = 2 ∨ d = 3) (hm : m.Pos) (θ : ℝ)
    (hp : (Split.B.remote m σ d).PassOrd x y t) :
    (Split.B.remote m σ d).PassOrd (rot θ x) (rot θ y) t :=
  (Split.B.remote_passOrd_mapPt hm (isRot_azimuth hd θ).norm_map).mpr hp

private lemma compact_hull {E : Type} [TopologicalSpace E] {P : E → Prop}
    (act : (Pt d →L[ℝ] Pt d) × E → E)
    (hc : Continuous act) (hv : ∀ θ x, P x → P (act (rot θ, x)))
    {A B : Set E} (ha : IsCompact A) (hb : IsCompact B)
    (hpa : ∀ x ∈ A, P x) (hpb : ∀ x ∈ B, P x) :
    ∃ K, IsCompact K ∧ (∀ x ∈ K, P x) ∧ A ⊆ K ∧ ∀ θ x, x ∈ B → act (rot θ, x) ∈ K := by
  refine ⟨_, ha.union (((compact_rot d).prod hb).image hc), ?_, subset_union_left,
    fun θ x hx => Or.inr ⟨_, ⟨⟨θ, rfl⟩, hx⟩, rfl⟩⟩
  rintro x (hx | ⟨⟨_, _⟩, ⟨⟨θ, rfl⟩, hy⟩, rfl⟩)
  · exact hpa x hx
  · exact hv θ _ (hpb _ hy)

/-- K covers the steps from R and rotations of steps from S. -/
structure Covers (R S K : Ranges d) : Prop where
  left {f σ m x y t} : Step R f σ m x y t → Step K f σ m x y t
  right {f σ m x y t} (θ : ℝ) : Step S f σ m x y t → Step K f σ m (rot θ x) (rot θ y) t

lemma covers (hd : d = 2 ∨ d = 3) (R S : Ranges d) : ∃ K, Covers R S K := by
  obtain ⟨A, ha, hva, la, ra⟩ := compact_hull (d := d) (P := LocalValid)
    (fun p => (p.2.1, p.1 p.2.2.1, p.2.2.2)) (by fun_prop)
    (by
      rintro θ w ⟨hm, y, hy⟩
      exact ⟨hm, _, pass_rot hd hm θ hy⟩)
    R.here_compact S.here_compact R.here_valid S.here_valid
  obtain ⟨B, hb, hvb, lb, rb⟩ := compact_hull (d := d) (P := RemoteValid)
    (fun p => (p.2.1, p.2.2.1, p.1 p.2.2.2.1, p.2.2.2.2)) (by fun_prop)
    (by
      rintro θ w ⟨hm, y, hy⟩
      exact ⟨hm, _, far_rot hd hm θ hy⟩)
    R.far_compact S.far_compact R.far_valid S.far_valid
  refine ⟨⟨A, ha, hva, B, hb, hvb⟩, ?_, ?_⟩
  · intro f σ m x y t h
    cases f
    · exact ⟨h.1, la h.2.1, h.2.2⟩
    · exact ⟨lb h.1, h.2⟩
  · intro f σ m x y t θ h
    cases f
    · have hm : m.Pos := (S.here_valid _ h.2.1).1
      exact ⟨h.1, ra θ _ h.2.1, pass_rot hd hm θ h.2.2⟩
    · have hm : m.Pos := (S.far_valid _ h.1).1
      change RemoteStep B _ _ _ _ _
      rw [RemoteStep, rot, shrink_mapPt, shrink_mapPt]
      exact ⟨rb θ _ h.1, far_rot hd hm θ h.2⟩

/-! ### Moment of a rotated step -/

open Harmonic

variable {R : Ranges d} {f : Bool}

lemma moment_rot (hd : d = 2 ∨ d = 3) (h : Step R f σ m x y t) (hσ : 0 < σ)
    (θ : ℝ) (j : ℕ) :
    stepMoment j m (rot θ x) t = phase j θ * stepMoment j m x t := by
  obtain ⟨hm, hp⟩ := h.pass hσ
  rw [stepMoment, stepMoment, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  unfold harmonic
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rot, positions_mapPt hm hp (isRot_azimuth hd θ).norm_map hs,
    plus_azimuth (by omega), mul_pow, phase, mul_left_comm]

/-! ### Uniform bound for a compact step -/

private def integrand (j : ℕ) (p : Triple.M × ℝ × Pt d) : ℂ :=
  harmonic j p.1 (positions p.1 p.2.2 p.2.1)

private lemma continuous_integrand (hm : m.Pos) (hx : Split.B.Pass m t x y)
    (j : ℕ) {r : ℝ} (hr : r ∈ uIcc 0 t) :
    ContinuousAt (integrand j) (m, r, x) := by
  have w : ContinuousAt (fun p => Split.B.writeQ (d := d) p.1) (m, r, x) :=
    (Split.B.ncAt_writeQ hm d).1.continuousAt.comp (x := (m, r, x)) (f := Prod.fst) continuousAt_fst
  have h : ContinuousAt (fun p => positions p.1 p.2.2 p.2.1) (m, r, x) :=
    w.clm_apply (Split.B.continuousAt_flowPhys_fst hm hx hr)
  exact (continuous_harmonic j).continuousAt.comp (continuousAt_fst.prodMk h)

private def stretch (p : LocalData d × ℝ) : Triple.M × ℝ × Pt d :=
  (p.1.1, p.1.2.2 * p.2, p.1.2.1)

open intervalIntegral

private lemma bounded (R : Ranges d) (j : ℕ) :
    ∃ C : ℝ, ∀ w ∈ R.here, ‖stepMoment j w.1 w.2.1 w.2.2‖ ≤ C := by
  let g := fun p : LocalData d × ℝ => p.1.2.2 • integrand j (stretch p)
  have hg : ContinuousOn g (R.here ×ˢ uIcc 0 1) := by
    rintro ⟨⟨m, x, t⟩, s⟩ ⟨hw, hs⟩
    obtain ⟨hm, y, hy⟩ := R.here_valid _ hw
    have h : t * s ∈ uIcc 0 t := by
      have a : t * s ∈ (t * ·) '' uIcc 0 1 := ⟨s, hs, rfl⟩
      rwa [image_const_mul_uIcc, mul_zero, mul_one] at a
    have c : ContinuousAt stretch ((m, x, t), s) := by unfold stretch; fun_prop
    have e := ContinuousAt.comp (f := stretch) (x := ((m, x, t), s))
      (continuous_integrand hm hy j h) c
    exact (continuousAt_fst.snd.snd.smul e).continuousWithinAt
  obtain ⟨C, hC⟩ := (R.here_compact.prod isCompact_uIcc).exists_bound_of_continuousOn hg
  refine ⟨C, ?_⟩
  rintro ⟨m, x, t⟩ hw
  have hb : ‖∫ s in (0 : ℝ)..1, g ((m, x, t), s)‖ ≤ C := by
    have a : ∀ s ∈ uIoc 0 1, ‖g ((m, x, t), s)‖ ≤ C :=
      fun _ hs => hC _ ⟨hw, uIoc_subset_uIcc hs⟩
    simpa only [sub_zero, abs_one, mul_one] using norm_integral_le_of_norm_le_const a
  have e := smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun r => integrand j (m, r, x)) t
  rw [mul_zero, mul_one, ← integral_smul] at e
  change ‖∫ r in (0 : ℝ)..t, integrand j (m, r, x)‖ ≤ C
  rw [← e]
  exact hb

open Two.Final Filter

open Asymptotics in
lemma small_moment {u : ℝ} {t : ℕ → Track d} {s : ℕ → Set (Loc d)}
    (h : Good u t s) (hlocal : ∀ n i, (t n).remote i = false) (j : ℕ)
    {ι : Type} {l : Filter ι} {n : ι → ℕ} {x : ι → Loc d}
    (hn : Tendsto n l atTop) (hx : ∀ᶠ i in l, x i ∈ s (n i)) :
    (fun i => (t (n i)).steps.moment j (x i)) =O[l] (fun i => scaleL (n i) ^ u) := by
  obtain ⟨_, _, R, hr⟩ := h.bounds
  obtain ⟨C, hC⟩ := bounded R j
  refine .of_bound (max C 0) ?_
  filter_upwards [hn.eventually hr, hx] with z hz hm
  have a := hz.2.2 _ (Metric.self_subset_thickening (by positivity) _ hm)
  rw [mul_comm, Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a.count (le_max_right C 0))
  rw [← Finset.card_range (t (n z)).steps.count, Steps.moment,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine norm_sum_le_of_le _ fun i hi => ?_
  have g := a.step i (Finset.mem_range.mp hi)
  rw [hlocal] at g
  exact (hC _ g.2.1).trans (le_max_left ..)

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks

/-! ### Rotation estimate -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks
open Metric Set

variable {H : ℝ} {a b : ℕ}

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Filter

private lemma ctrl_periodic [CompleteSpace F] {p : ℝ} {f : ℝ → F}
    (hp : 0 < p) (hf : Function.Periodic f p) (ha : ∀ t, AnalyticAt ℝ f t) :
    ∀ᶠ H : ℝ in atTop, ∀ t, Ctrl H 1 f t := by
  refine (ctrl_compact (K := Icc 0 (0 + p)) isCompact_Icc (fun t _ => ha t)).mono
    fun H h t => ?_
  obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico hp t 0).exists
  have a := h _ (Ico_subset_Icc_self hm)
  rw [add_comm] at a
  exact ⟨a.big, a.bound.translate.congr fun y _ => by
    change f y = f (_ + _)
    rw [add_comm, hf.zsmul m y]⟩

open scoped FastNormed FastBox FastBoxCLM in
lemma ctrl_rot (d : ℕ) : ∀ᶠ H in atTop, ∀ t, Ctrl H 1 (rot (d := d)) t :=
  ctrl_periodic Real.two_pi_pos (periodic_rot d) (analyticAt_rot d)

/-! ## Budget and buffers across concatenations -/

section

/-- The budget of a track with exponent u. -/
abbrev budget (u : ℝ) (n : ℕ) : ℝ := scaleL n ^ u

variable {u v : ℝ}

namespace budget

lemma pos (u n) : 0 < budget u n := Real.rpow_pos_of_pos (scaleL.pos n) _

lemma neg (u n) : budget (-u) n = (budget u n)⁻¹ := Real.rpow_neg (scaleL.pos n).le _

lemma power (u n) (a : ℕ) : budget u n ^ a = budget (u * a) n :=
  (Real.rpow_mul_natCast (scaleL.pos n).le _ a).symm

lemma up (h : u ≤ v) (n) : budget u n ≤ budget v n :=
  Real.rpow_le_rpow_of_exponent_le (scaleL.one_le n) h

lemma down (h : u ≤ v) (n) : budget (-v) n ≤ budget (-u) n := up (neg_le_neg h) n

lemma tendsto (hu : 0 < u) : Tendsto (budget u) atTop atTop :=
  (tendsto_rpow_atTop hu).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

lemma eventually_mul_le (h : u < v) (C : ℝ) :
    ∀ᶠ n in atTop, C * budget u n ≤ budget v n := by
  refine ((tendsto (sub_pos.mpr h)).eventually (eventually_ge_atTop C)).mono ?_
  intro n hn
  exact (le_div_iff₀ (pos u n)).mp (hn.trans_eq (Real.rpow_sub (scaleL.pos n) _ _))

end budget

/-- Enough gap between two budgets throughout these track constructions.
Within one operation any of the needed power losses (all below 10⁴) can
be paid. -/
structure Gap (u v : ℝ) : Prop where
  pos : 0 < u
  far : ∀ a : ℕ, a ≤ 10000 → u * a < v

namespace Gap
variable (h : Gap u v)
include h

lemma lt : u < v := by simpa only [Nat.cast_one, mul_one] using h.far 1 (by decide)

lemma pays (n : ℕ) (a : ℕ) (ha : a ≤ 10000) : budget u n ^ a ≤ budget v n :=
  (budget.power u n a).trans_le (budget.up (h.far a ha).le n)

lemma buffer (n : ℕ) (a : ℕ) (ha : a ≤ 10000) :
    budget (-v) n ≤ (budget u n ^ a)⁻¹ := by
  rw [budget.power, ← budget.neg]
  exact budget.down (h.far a ha).le n

end Gap

lemma Ctrl.paid {f : E → F} {x : E} {n : ℕ} (hf : Ctrl (budget u n) a f x)
    (h : Gap u v) (ha : a ≤ 10000) :
    ABound (budget (-v) n) f x (budget v n) :=
  (hf.bound.shrink (h.buffer n a ha)).mono (h.pays n a ha)

open Two.Final
variable {d : ℕ} {n : ℕ} {s t : ℕ → Set (Loc d)}

lemma subset_thick (u) (s : ℕ → Set (Loc d)) (n) : s n ⊆ thick u s n :=
  self_subset_thickening (budget.pos _ _) _

lemma thick_subset (h : u ≤ v) (he : s n ⊆ t n) : thick v s n ⊆ thick u t n :=
  (thickening_mono (budget.down h n) _).trans (thickening_subset_of_subset _ he)

lemma thick_twice (h : u < v) (s : ℕ → Set (Loc d)) :
    ∀ᶠ n in atTop, thick v (thick v s) n ⊆ thick u s n := by
  refine (budget.eventually_mul_le (neg_lt_neg h) 2).mono fun n hn => ?_
  rw [two_mul] at hn
  exact (thickening_thickening_subset ..).trans (thickening_mono hn _)

end

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks

end
end

/-!
## Concatenating tracks

A good track supports perturbation of its isolated arrow under the
analytic / NC budgets; here we show how to concatenate the data, including
auxiliary estimates just for the arrows (for example, when also wanting to
compose *backwards*). We prove alignment on buffers given only alignment
on the thinner specified sets, by quantitative analyticity.

This will only be used for a bounded number of concatenations. The power
budget increases at each concatenation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks

open Two Final Track Filter NC Metric
open scoped FastNormed FastBox FastBoxCLM FastCoord

variable {d : ℕ} {u v : ℝ} {n : ℕ}

/-! ### Enlarging the budget, restricting the domain -/

section

variable {r H r' H' : ℝ} {x : Loc d}

lemma weakenAB {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E}
    (h : ABound r f p H) (hr : r' ≤ r) (hu : H ≤ H') :
    ABound r' f p H' :=
  (h.shrink hr).mono hu

lemma weakenRead {g e a} (h : ReadAt r H g e a x) (hr : r' ≤ r) (hu : H ≤ H') :
    ReadAt r' H' g e a x :=
  ⟨h.small.trans hu, fun _ hx => h.regular _ (ball_subset_ball hr hx), weakenAB h.bound hr hu⟩

lemma weakenEnd {K a} (h : EndOK r H K a x) (hr : r' ≤ r) (hu : H ≤ H') :
    EndOK r' H' K a x :=
  { h with bound := weakenAB h.bound hr hu }

lemma weakenAt {K L R a} (h : At r H K L R a x) (hr : r' ≤ r) (hu : H ≤ H') :
    At r' H' K L R a x :=
  { h with
    read := weakenRead h.read hr hu
    src := weakenEnd h.src hr hu
    dst := weakenEnd h.dst hr hu
    signed := hr.trans h.signed
    scale := weakenAB h.scale hr hu
    invScale := weakenAB h.invScale hr hu
    wt := h.wt.trans hu
    count := h.count.trans hu
    shrink := fun i hi => ⟨hr.trans (h.shrink i hi).1, (h.shrink i hi).2.trans hu⟩
    bound_x := fun i hi => weakenAB (h.bound_x i hi) hr hu
    bound_t := fun i hi => weakenAB (h.bound_t i hi) hr hu }

end

variable {s t : ℕ → Set (Loc d)}

public lemma read_weaken {g e a} (h : Read u g e a s) (hle : u ≤ v) :
    Read v g e a s where
  bounds := h.bounds.mono fun n hn x hx =>
    weakenRead (hn x (thick_subset hle (le_refl _) hx))
      (budget.down hle n) (budget.up hle n)
  predict hn hx hm := h.predict hn hx (hm.mono fun _ hx => thick_subset hle le_rfl hx)

public lemma good_weaken {a} (h : Good u a s) (hle : u ≤ v)
    (hsub : ∀ᶠ n in atTop, thick v t n ⊆ thick u s n) :
    Good v a t where
  bounds := by
    obtain ⟨K, L, R, hb⟩ := h.bounds
    refine ⟨K, L, R, (hb.and hsub).mono ?_⟩
    rintro n ⟨⟨ha, hb, hc⟩, hs⟩
    exact ⟨ha, hb, fun x hx =>
      weakenAt (hc x (hs hx)) (budget.down hle n) (budget.up hle n)⟩
  predict hn hx hm := h.predict hn hx (((hn.eventually hsub).and hm).mono fun _ he => he.1 he.2)

public lemma good_mono {a} (h : Good u a s) (hle : u ≤ v) :
    Good v a s :=
  good_weaken h hle (.of_forall fun _ => thick_subset hle le_rfl)

public lemma good_read {a} (h : Good u a s) :
    Read u (fun n => (a n).src.prim) (fun n => (a n).dst.prim) (fun n => (a n).iso) s where
  bounds := by
    obtain ⟨_, _, _, hb⟩ := h.bounds
    exact hb.mono fun _ hn x hx => (hn.2.2 x hx).read
  predict hn hx hm := (h.predict hn hx hm).read

/-! ### Composing arrow estimates -/

section
variable {a b : Arr d} {g g' g'' : Prim d} {x : Loc d}

lemma ctrl_one {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E}
    (hb : Big (budget u n)) (hf : ABound (budget (-u) n) f p (budget u n)) :
    Ctrl (budget u n) 1 f p :=
  Ctrl.one hb (budget.neg u n ▸ hf)

variable (ha : ReadAt (budget (-u) n) (budget u n) g g' a x)
include ha

public lemma regular : a.Reg g g' x :=
  ha.regular x (mem_ball_self (budget.pos ..))

variable (hu : Big (budget u n))
include hu

lemma ctrl_id : Ctrl (budget u n) 2 id x :=
  Ctrl.identity (a := 1) hu (by rw [pow_one]; exact ha.small)

lemma ctrl_eval : Ctrl (budget u n) 2 a.eval x :=
  (ctrl_id ha hu).fst.pair (ctrl_one hu ha.bound).fst

public lemma clock_small :
    ‖a.clock g' x‖ ≤ budget u n ^ 4 := by
  have hy := (ctrl_one hu ha.bound).snd
  have hc : Ctrl (budget u n) 4 (a.clock g') x :=
    hy.fst.add ((ctrl_id ha hu).fst.fst.mul hy.snd)
  exact hc.norm

lemma maps_eval (hg : Gap u v) :
    Set.MapsTo a.eval (ball x (budget (-v) n)) (ball (a.eval x) (budget (-u) n)) := by
  have h := (ctrl_eval ha hu).maps 1
  rw [pow_one, ← budget.neg] at h
  exact fun _ hy => h (ball_subset_ball (hg.buffer n _ (by decide)) hy)

lemma readAt_mul (hb : ReadAt (budget (-u) n) (budget u n) g' g'' b (a.eval x))
    (hg : Gap u v) :
    ReadAt (budget (-v) n) (budget v n) g g'' (b * a) x := by
  have ra : ∀ y ∈ ball x (budget (-v) n), a.Reg g g' y :=
    fun y hy => ha.regular y (ball_subset_ball (budget.down hg.lt.le n) hy)
  have rb : ∀ y ∈ ball x (budget (-v) n), b.Reg g' g'' (a.eval y) :=
    fun _ hy => hb.regular _ (maps_eval ha hu hg hy)
  refine ⟨ha.small.trans (budget.up hg.lt.le n),
    fun y hy => (rb y hy).mul (ra y hy), ?_⟩
  have cb : Ctrl (budget u n) 6 (CE.readout g'' b ∘ a.eval) x :=
    (ctrl_one hu hb.bound).comp (ctrl_eval ha hu)
  exact (CE.ab_readout_mul (c := id) rb ra
      (cb.bound.shrink (hg.buffer n 6 (by decide)))
      ((ctrl_one hu ha.bound).bound.shrink (hg.buffer n 1 (by decide)))).mono
    ((hu.sum 6 1).trans (hg.pays n _ (by decide)))

end

/-- Alignment on the specified sets for composing. -/
@[expose] public def Reaches (a : ℕ → Arr d) (s t w : ℕ → Set (Loc d)) : Prop :=
  ∀ᶠ n in atTop, ∀ x ∈ w n, x ∈ s n ∧ (a n).eval x ∈ t n

variable {w : ℕ → Set (Loc d)}

section

variable {a b : ℕ → Arr d} {g₁ g₂ g₃ g₄ : ℕ → Prim d}

lemma reaches_thick (ha : Read u g₁ g₂ a s) (hg : Gap u v) (he : Reaches a s t w) :
    Reaches a (thick u s) (thick u t) (thick v w) := by
  filter_upwards [ha.bounds, (budget.tendsto hg.pos).eventually big, he] with n hn hu hr x hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  obtain ⟨hs, ht⟩ := hr y hy
  have h := hn y (subset_thick _ s n hs)
  exact ⟨mem_thickening_iff.mpr ⟨y, hs, hxy.trans_le (budget.down hg.lt.le n)⟩,
    mem_thickening_iff.mpr ⟨_, ht, maps_eval h hu hg hxy⟩⟩

public lemma read_mul (ha : Read u g₁ g₂ a s) (hb : Read u g₃ g₄ b t)
    (hg : Gap u v) (hm : ∀ᶠ n in atTop, g₂ n = g₃ n) (he : Reaches a s t w) :
    Read v g₁ g₄ (fun n => b n * a n) w := by
  have hr := reaches_thick ha hg he
  constructor
  · filter_upwards [ha.bounds, hb.bounds, (budget.tendsto hg.pos).eventually big, hm, hr]
      with n ha hb hu hm hr x hx
    rw [hm] at ha
    obtain ⟨hx₁, hx₂⟩ := hr x hx
    exact readAt_mul (ha x hx₁) hu (hb _ hx₂) hg
  · intro ι C x hn hx hw
    have h := ((hn.eventually hr).and hw).mono fun i hi => hi.1 _ hi.2
    have na := ha.predict hn hx (h.mono fun _ => And.left)
    have hy : RunsR .nc C (fun i => (a (C.n i)).eval (x i)) := hx.fst.pair na.fst
    have nb := hb.predict hn hy (h.mono fun _ => And.right)
    refine ((RunsR.zero.pair na.snd).add nb).congr ?_
    filter_upwards [hn.eventually ha.bounds, hn.eventually hb.bounds, hn.eventually hm, h]
      with i ha hb hm hx
    rw [← hm] at hb
    exact (CE.readout_mul (regular (hb _ hx.2)) (regular (ha _ hx.1))).symm

end

/-! ### Concatenation of the step data -/

/-- At the seam use the second part. (We clip the first index to
the step range for ease of NC access.) -/
@[expose] public def splice {α : Type} (n : ℕ) (x y : ℕ → α) (i : ℕ) : α :=
  if i < n then x (min i n) else y (i - n)

/-- Concatenate two forward tracks with a common anchor.
We evaluate the second track at the image of the first,
and rotate it by the accumulated yaw. -/
@[expose] public def cat (a b : Track d) : Track d where
  src := a.src
  dst := b.dst
  iso := b.iso * a.iso
  forward := true
  steps := {
    count := a.steps.count + b.steps.count
    x i p := splice a.steps.count (fun k => a.steps.x k p)
      (fun k => rot (a.iso.yaw a.dst.prim p) (b.steps.x k (a.iso.eval p))) i
    t i p := splice a.steps.count (fun k => a.steps.t k p)
      (fun k => b.steps.t k (a.iso.eval p)) i
  }
  remote := splice a.steps.count a.remote b.remote
  σ := splice a.steps.count a.σ b.σ

lemma splice_left {α : Type} {n i : ℕ} (h : i < n) (x y : ℕ → α) :
    splice n x y i = x i := by
  rw [splice, ite_eq_left h, min_eq_left h.le]

lemma splice_right {α : Type} (n i : ℕ) (x y : ℕ → α) :
    splice n x y (n + i) = y i := by
  rw [splice, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n i)), Nat.add_sub_cancel_left]

section
variable {a : Track d} (b : Track d) {i : ℕ}

lemma x_left (h : i < a.steps.count) : (cat a b).steps.x i = a.steps.x i := by
  funext p
  simp only [cat, splice_left h]

lemma t_left (h : i < a.steps.count) : (cat a b).steps.t i = a.steps.t i := by
  funext p
  simp only [cat, splice_left h]

lemma remote_left (h : i < a.steps.count) : (cat a b).remote i = a.remote i :=
  splice_left h _ _

lemma σ_left (h : i < a.steps.count) : (cat a b).σ i = a.σ i :=
  splice_left h _ _

end

section
variable (a b : Track d) (i : ℕ)

lemma x_right : (cat a b).steps.x (a.steps.count + i) =
    fun p => rot (a.iso.yaw a.dst.prim p) (b.steps.x i (a.iso.eval p)) := by
  funext p
  simp only [cat, splice_right]

lemma t_right : (cat a b).steps.t (a.steps.count + i) =
    fun p => b.steps.t i (a.iso.eval p) := by
  funext p
  simp only [cat, splice_right]

lemma remote_right : (cat a b).remote (a.steps.count + i) = b.remote i :=
  splice_right _ i _ _

lemma σ_right : (cat a b).σ (a.steps.count + i) = b.σ i :=
  splice_right _ i _ _

lemma count_cat : (cat a b).steps.count = a.steps.count + b.steps.count := rfl

lemma duration_cat (p : Loc d) :
    (cat a b).steps.duration p = a.steps.duration p + b.steps.duration (a.iso.eval p) := by
  unfold Steps.duration
  rw [count_cat, Finset.sum_range_add]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i hi => congrFun (t_left b (Finset.mem_range.mp hi)) p)
    (Finset.sum_congr rfl fun i _ => congrFun (t_right a b i) p)

end

/-! ### Checking the track at a point -/

section

variable {a b : Track d} {K M N L : EndRange d} {R S T : Ranges d} {p : Loc d}
  (ha : At (budget (-u) n) (budget u n) K M R a p)
  (hb : At (budget (-u) n) (budget u n) N L S b (a.iso.eval p))
  (hs : a.dst = b.src)
include ha hb hs

lemma x_left_le {i} (hi : i ≤ a.steps.count) :
    (cat a b).steps.x i p = a.steps.x i p := by
  rcases hi.lt_or_eq with hi | rfl
  · rw [x_left _ hi]
  · rw [ha.finish]
    have e := congrFun (x_right a b 0) p
    dsimp only [Nat.add_zero] at e
    rwa [hb.start, ← hs] at e

lemma step_cat (hc : Covers R S T) (i) (hi : i < (cat a b).steps.count) :
    Step T ((cat a b).remote i) ((cat a b).σ i) p.1.mass
      ((cat a b).steps.x i p) ((cat a b).steps.x (i + 1) p) ((cat a b).steps.t i p) := by
  rcases lt_or_ge i a.steps.count with h | h
  · rw [remote_left _ h, σ_left _ h, x_left _ h, t_left _ h, x_left_le ha hb hs h]
    exact hc.left (ha.step i h)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [count_cat] at hi
    rw [remote_right, σ_right, x_right, t_right, Nat.add_assoc, x_right]
    exact hc.right _ (hb.step j (Nat.lt_of_add_lt_add_left hi))

lemma at_cat (hd : d = 2 ∨ d = 3) (hc : Covers R S T)
    (hg : Gap u v) (hu : Big (budget u n)) (hr : ∀ t, Ctrl (budget u n) 1 (rot (d := d)) t)
    (fa : a.forward = true) (fb : b.forward = true) :
    At (budget (-v) n) (budget v n) K L T (cat a b) p := by
  have ha' := weakenAt ha (budget.down hg.lt.le n) (budget.up hg.lt.le n)
  have hb' := weakenAt hb (budget.down hg.lt.le n) (budget.up hg.lt.le n)
  have rb := hb.read
  rw [← hs] at rb
  have ra := regular ha.read
  refine {
    read := readAt_mul ha.read hu rb hg
    src := ha'.src
    dst := hb'.dst
    start := (x_left_le ha hb hs (Nat.zero_le _)).trans ha.start
    finish := ?_
    duration := ?_
    signed := ?_
    step := step_cat ha hb hs hc
    scale := ha'.scale
    invScale := ha'.invScale
    wt := ha'.wt
    count_pos := Nat.add_pos_left ha.count_pos _
    count := ?_
    shrink := ?_
    bound_x := ?_
    bound_t := ?_ }
  · change _ = rot ((b.iso * a.iso).yaw b.dst.prim p) _
    rw [(regular rb).yaw_mul ra, rot_add hd, count_cat, x_right]
    exact congrArg (rot _) hb.finish
  · change _ + a.src.push.clock _ _ =
      (b.iso * a.iso).clock b.dst.prim p +
        b.dst.push.clock _ (b.iso.eval (a.iso.eval p))
    rw [(regular rb).clock_mul ra, duration_cat, add_right_comm, ha.duration,
      add_right_comm _ (a.dst.push.clock ..), add_assoc, hs, hb.duration, add_assoc]
  · change _ ≤ (cat a b).steps.duration p
    have sa := ha'.signed
    have sb := hb'.signed
    rw [fa] at sa
    rw [fb] at sb
    rw [duration_cat]
    exact le_add_of_le_of_nonneg sa ((budget.pos ..).le.trans sb)
  · rw [count_cat, Nat.cast_add]
    have h := hu.sum 1 1
    rw [pow_one] at h
    exact (add_le_add ha.count hb.count).trans (h.trans (hg.pays n _ (by decide)))
  · intro i hi
    rcases lt_or_ge i a.steps.count with h | h
    · rw [σ_left _ h]
      exact ha'.shrink i h.le
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [count_cat] at hi
      rw [σ_right]
      exact hb'.shrink j (Nat.le_of_add_le_add_left hi)
  · intro i hi
    rcases lt_or_ge i a.steps.count with h | h
    · rw [x_left _ h]
      exact ha'.bound_x i h.le
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [count_cat] at hi
      rw [x_right]
      have r := (hr _).comp (ctrl_one hu ha.read.bound).snd.snd
      have x := ctrl_one hu (hb.bound_x j (Nat.le_of_add_le_add_left hi))
      exact (r.apply (x.comp (ctrl_eval ha.read hu))).paid hg (by decide)
  · intro i hi
    rcases lt_or_ge i a.steps.count with h | h
    · rw [t_left _ h]
      exact ha'.bound_t i h.le
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [count_cat] at hi
      rw [t_right]
      have t := ctrl_one hu (hb.bound_t j (Nat.le_of_add_le_add_left hi))
      exact (t.comp (ctrl_eval ha.read hu)).paid hg (by decide)

end

/-! ### Random access and track contract -/

lemma fast_cat {ι : Type} {C : Ctx ι} {a b : ι → Track d} {x : ι → Loc d}
    (ha : Fast C a x) (hb : Fast C b (fun i => (a i).iso.eval (x i)))
    (hr : RunsR .nc C
      (fun i => CE.readout (b i).dst.prim ((b i).iso * (a i).iso) (x i))) :
    Fast C (fun i => cat (a i) (b i)) x where
  read := hr
  src := ha.src
  dst := hb.dst
  count := ha.count.add hb.count
  step hi hle := by
    have hp := hi.lt ha.count
    have sa := ha.step (hi.minNat ha.count) (.of_forall fun _ => min_le_right ..)
    have sb := hb.step (hi.sub ha.count)
      (hle.mono fun _ h => Nat.sub_le_iff_le_add'.mpr h)
    exact {
      remote := hp.ite sa.remote sb.remote
      shrink := RunsR.ite hp sa.shrink sb.shrink
      state := RunsR.ite hp sa.state (runs_rot ha.read.snd.snd sb.state)
      time := RunsR.ite hp sa.time sb.time }

public lemma good_cat (hd : d = 2 ∨ d = 3) {a b : ℕ → Track d}
    (ha : Good u a s) (hb : Good u b t) (hg : Gap u v)
    (fa : ∀ n, (a n).forward = true) (fb : ∀ n, (b n).forward = true)
    (hm : ∀ᶠ n in atTop, (a n).dst = (b n).src)
    (he : Reaches (fun n => (a n).iso) s t w) :
    Good v (fun n => cat (a n) (b n)) w := by
  have hr := reaches_thick (good_read ha) hg he
  constructor
  · obtain ⟨K, M, R, ha⟩ := ha.bounds
    obtain ⟨N, L, S, hb⟩ := hb.bounds
    obtain ⟨T, hc⟩ := covers hd R S
    refine ⟨K, L, T, ?_⟩
    have hcst := (budget.tendsto hg.pos).eventually (big.and (ctrl_rot d))
    filter_upwards [ha, hb, hm, hr, hcst] with n ha hb hm hr hcr
    refine ⟨ha.1, hb.2.1, fun x hx => ?_⟩
    obtain ⟨h, h'⟩ := hr x hx
    exact at_cat (ha.2.2 x h) (hb.2.2 _ h') hm hd hc hg hcr.1 hcr.2 (fa n) (fb n)
  · intro ι C x hn hx hw
    have read := read_mul (good_read ha) (good_read hb) hg
      (hm.mono fun _ h => congrArg Anchor.prim h) he
    have h := ((hn.eventually hr).and hw).mono fun i hi => hi.1 _ hi.2
    have na := ha.predict hn hx (h.mono fun _ => And.left)
    have hy : RunsR .nc C (fun i => (a (C.n i)).iso.eval (x i)) :=
      hx.fst.pair na.read.fst
    have nb := hb.predict hn hy (h.mono fun _ => And.right)
    exact fast_cat na nb (read.predict hn hx hw)

/-! ### Horizontal moments -/

public lemma moment_cat (hd : d = 2 ∨ d = 3) {b : ℕ → Track d}
    (hb : Good u b t) (a : ℕ → Track d) (j : ℕ)
    {ι : Type} {l : Filter ι} {n : ι → ℕ} {x : ι → Loc d}
    (hn : Tendsto n l atTop) (hx : ∀ᶠ i in l, (a (n i)).iso.eval (x i) ∈ t (n i)) :
    (fun i => (cat (a (n i)) (b (n i))).steps.moment j (x i)) =ᶠ[l]
    (fun i => (a (n i)).steps.moment j (x i)) +
    (fun i => (b (n i)).steps.moment j ((a (n i)).iso.eval (x i)) *
      Harmonic.phase j ((a (n i)).iso.yaw (a (n i)).dst.prim (x i))) := by
  obtain ⟨_, _, _, h⟩ := hb.bounds
  filter_upwards [hn.eventually h, hx] with z hz hx
  have hb := hz.2.2 _ (subset_thick _ t _ hx)
  rw [Pi.add_apply, mul_comm]
  unfold Steps.moment
  rw [count_cat, Finset.sum_range_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro i hi
    rw [x_left _ (Finset.mem_range.mp hi), t_left _ (Finset.mem_range.mp hi)]
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [x_right, t_right]
    exact moment_rot hd (hb.step i hi') ((budget.pos ..).trans_le (hb.shrink i hi'.le).1) _ _

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks
