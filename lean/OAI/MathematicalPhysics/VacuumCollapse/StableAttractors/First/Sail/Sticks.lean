module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FloatPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Ripple
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Quad

-- end internal

/-!
# Averaging on sticks

Stick: short interval of length d. For y′ = f + e:

* `gain`: approximate mean-value control from tagged mean estimates on e
  over sticks. Use MVT with choice of tags to bound stick increments;
  shorter remainder via the size of e.
* `floats`: approximate ODE if e bounded pointwise and oscillating
  (tiny tagged mean) on every stick. This is how we extract finite
  tests for the compactness bridge in D13 of [V].

We also verify the shape criterion for use of these tagged estimates:
`Passes.ride` (used for ray variations in Rides; also gives
the trivial ride `launch` for RigAPI).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Sticks

set_option autoImplicit false

open scoped Dominance

open Set FloatPath
open scoped Accelerate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- begin internal

lemma cell {x d t : ℝ} (hd : 0 ≤ d) (ht : t ∈ unitInterval) : x + d*t ∈ Icc x (x+d) :=
  ⟨le_add_of_nonneg_right (mul_nonneg hd ht.1),
   add_le_add_right (mul_le_of_le_one_right hd ht.2) _⟩

lemma on_stick {y f e : ℝ → E} {a d σ C : ℝ} (hd : 0 ≤ d)
    (dy : ∀ r ∈ Icc a (a+d), HasDerivWithinAt y (f r + e r) (Icc a (a+d)) r)
    (avg : ∀ q : Quad, C ≤ q.n → ‖q.mean (fun t => e (a + d*t))‖ ≤ σ) :
    ∃ r ∈ Icc a (a+d), ‖y (a+d) - y a‖ ≤ d * (‖f r‖ + σ) := by
  let x (t) := a + d*t
  have resc (t) (ht : t ∈ unitInterval) :
      HasDerivWithinAt (fun t => y (x t)) (d • (f (x t) + e (x t))) unitInterval t := by
    have dx : HasDerivAt x d t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul d).const_add a
    exact (dy _ (cell hd ht)).scomp t (h := x) dx.hasDerivWithinAt (fun _ => cell hd)
  obtain ⟨q, hq, h⟩ := Quad.capture hd resc C
  obtain ⟨t, ht⟩ := q.exists_large (fun t => f (x t))
  refine ⟨x t, cell hd t.2, ?_⟩
  rw [mean_add, show x 1 = a+d by simp [x], show x 0 = a by simp [x]] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((norm_add_le ..).trans (add_le_add ht (avg q hq))) hd)

/-- Telescope full sticks; pay ε for the shorter remainder. -/
lemma gain {y f e : ℝ → E} {J : Set ℝ} {d C σ ε a b : ℝ} (hd : 0 < d) (hs : 0 ≤ σ)
    (dy : ∀ r ∈ J, HasDerivWithinAt y (f r + e r) J r)
    (bd : ∀ r ∈ J, d * ‖e r‖ ≤ ε)
    (avg : ∀ x, Icc x (x+d) ⊆ J → ∀ q : Quad, C ≤ q.n → ‖q.mean (fun t => e (x+d*t))‖ ≤ σ)
    (sub : uIcc a b ⊆ J) :
    ∃ r ∈ uIcc a b, ‖y b - y a‖ ≤ |b-a| * (‖f r‖ + σ) + ε := by
  wlog ab : a ≤ b generalizing a b
  · rw [uIcc_comm, norm_sub_rev, abs_sub_comm]
    exact this (uIcc_comm a b ▸ sub) (le_of_not_ge ab)
  rw [uIcc_of_le ab] at sub ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr ab)]
  obtain ⟨n, hn⟩ := exists_lt_nsmul hd (b-a)
  induction n generalizing a with
  | zero => rw [zero_smul] at hn; exact absurd hn (sub_nonneg.mpr ab).not_gt
  | succ n ih =>
    rcases le_total (a + d) b with h|h
    · have l := Icc_subset_Icc (le_refl a) h
      have r : Icc (a+d) b ⊆ Icc a b := Icc_subset_Icc (le_add_of_nonneg_right hd.le) (le_refl b)
      obtain ⟨t, ht, h₁⟩ := on_stick hd.le
        (fun _ ht => (dy _ (sub (l ht))).mono (l.trans sub)) (avg a (l.trans sub))
      rw [succ_nsmul] at hn
      obtain ⟨s, ht', h₂⟩ := ih (r.trans sub) h (by rwa [sub_add_eq_sub_sub, sub_lt_iff_lt_add])
      obtain ⟨u, hu, tu, su⟩ : ∃ u ∈ Icc a b, ‖f t‖ ≤ ‖f u‖ ∧ ‖f s‖ ≤ ‖f u‖ :=
        (le_total _ _).elim (fun e => ⟨t, l ht, le_rfl, e⟩) (fun e => ⟨s, r ht', e, le_rfl⟩)
      refine ⟨u, hu, (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add h₂ h₁).trans ?_)⟩
      rw [add_right_comm, show b-a = (b-(a+d)) + d by rw [sub_add_eq_sub_sub, sub_add_cancel], add_mul]
      have hb := sub_nonneg.mpr h
      gcongr
    · rw [← uIcc_of_le ab] at sub ⊢
      obtain ⟨t, ht, hm⟩ := mvt_uIcc_norm (fun _ ht => (dy _ (sub ht)).mono sub)
      have hab := sub_nonneg.mpr ab
      rw [abs_of_nonneg hab] at hm
      refine ⟨t, ht, hm.trans ((mul_le_mul_of_nonneg_left (norm_add_le ..) hab).trans ?_)⟩
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) hab)
        ((mul_le_mul_of_nonneg_right ((sub_le_iff_le_add').mpr h) (norm_nonneg _)).trans
          (bd t (sub ht)))

lemma floats_of_gain {y f e : ℝ → E} {a b d C B : ℝ} (hd : 0 < d) (hb : 0 < B)
    (len : |b-a| ≤ B)
    (dy : ∀ r ∈ uIcc a b, HasDerivWithinAt y (f r + e r) (uIcc a b) r)
    (bd : ∀ r ∈ uIcc a b, d * ‖e r‖ ≤ B⁻¹ / 2)
    (avg : ∀ x, Icc x (x+d) ⊆ uIcc a b → ∀ q : Quad, C ≤ q.n →
      ‖q.mean (fun t => e (x+d*t))‖ ≤ B⁻¹ / 2 / B) :
    Floats (uIcc a b) y f B⁻¹ := by
  intro s hs t ht v
  have sub := uIcc_subset_uIcc hs ht
  have σ : 0 ≤ B⁻¹ / 2 / B := by positivity
  obtain ⟨r, hr, h⟩ := gain (y := fun x => y x - x • v) (f := fun x => f x - v)
    hd σ (fun x hx => by
      have d : HasDerivAt (fun s : ℝ => s • v) v x := by simpa using (hasDerivAt_id' x).smul_const v
      rw [sub_add_eq_add_sub]
      exact (dy x hx).sub d.hasDerivWithinAt) bd avg sub
  refine ⟨r, hr, ?_⟩
  rw [sub_smul, sub_sub_sub_comm]
  refine h.trans ?_
  rw [mul_add, add_assoc]
  have span := (abs_sub_le_of_uIcc_subset_uIcc sub).trans len
  have w := mul_le_mul_of_nonneg_right span σ
  rw [mul_div_cancel₀ _ hb.ne'] at w
  exact add_le_add le_rfl ((add_le_add w le_rfl).trans_eq (add_halves _))

-- end internal

attribute [local instance] Run.curr

variable [Run]

@[expose] public def spanTime : ℋ ℝ := N.val ^ (-0.999 : ℝ)

public lemma spanTime_pos [Cur] : 0 < spanTime := Real.rpow_pos_of_pos N.pos _

/-- Stick: a unit interval parameterization of `[x,x+spanTime]`. -/
@[expose] public def stick (x : ℋ ℝ) : ℋ (I → ℝ) :=
  fun t => x + spanTime * t

public lemma stick_mem (x : ℋ ℝ) [Cur] (t : I) : stick x t ∈ Icc x (x + spanTime) := /-impl-/
  cell spanTime_pos.le t.2

/-- To float at bank tolerance, it suffices for instantaneous error to
be bounded and to have tiny tagged average on every stick. -/
public theorem floats {y f e : ℋ (ℝ → E)} {a b : ℋ ℝ}
    (len : Ev (|b - a| ≤ bank))
    (dy : Ev (∀ r ∈ uIcc a b, HasDerivWithinAt y (f r + e r) (uIcc a b) r))
    (bd : ∀ r : ℋ ℝ, Ev (r ∈ uIcc a b) → Bound (e r))
    (avg : ∀ [GaugeLine] (x : ℋ ℝ), Ev (Icc x (x + spanTime) ⊆ uIcc a b) →
      Osc (fun t => e (stick x t))) :
    Ev (Floats (uIcc a b) y f bank⁻¹) := /-impl-/ by
  have hb : Ev (∀ r ∈ uIcc a b, spanTime * ‖e r‖ ≤ bank⁻¹ / 2) := by
    refine Ev.forall_imp.mpr fun r hr => ?_
    unfold spanTime
    dominance only [bd r hr, N_bank, Ev.all bank_pos]
  have h : Ev (∀ x, Icc x (x + spanTime) ⊆ uIcc a b → ∀ q : Quad, N.val^20 ≤ (q.n:ℝ) →
      ‖q.mean (fun t => e (x + spanTime * t))‖ ≤ bank⁻¹ / 2 / bank) := by
    refine Ev.forall_imp.mpr fun x hx => Ev.forall_imp.mpr fun q hq => ?_
    let : GaugeLine := ⟨q, hq⟩
    have tiny : Tiny (q.mean (fun t => e (x + spanTime * t))) := (avg x hx).cancel
    dominance only [tiny, N_bank, Ev.all bank_pos]
  evt [len, dy, hb, h]
  exact floats_of_gain spanTime_pos bank_pos len dy hb h

/-! ## Path criterion

A bounded speed and bounded horizontal acceleration make a stick
into a ride. Can optionally lift a variation with bounded size
and bounded horizontal speed.
-/

public lemma stick_zero (x : ℋ ℝ) [Cur] : stick x 0 = x := by simp [stick]

open Ray

@[expose] public section

def Here (x r : ℋ ℝ) := Ev (r ∈ Icc x (x + spanTime))

def Drifts (x : ℋ ℝ) (y : ℋ (ℝ → E)) (p : ℝ := 0) :=
  ∀ r : ℋ ℝ, Here x r → ∃ v : ℋ E, Ev (HasDerivAt y v r) ∧ N.Bd p v

/-- Segment with one time derivative bounded; also horizontal
acceleration bounded. Likewise for the variation (one fewer derivative). -/
structure Passes (x : ℋ ℝ) (z dz v : ℋ (ℝ → Phase 3)) : Prop where
  shape : Ev (∀ r ∈ Icc x (x + spanTime), len (z r).1 ≤ 1 ∧ Ray.freq (z r) = 1)
  velocity (r : ℋ ℝ) : Here x r → Ev (HasDerivAt z (dz r) r) ∧ Bound (dz r)
  accel : Drifts x (fun r => (dz r).1)
  variation (r : ℋ ℝ) : Here x r → Bound (v r)
  vary : Drifts x (fun r => (v r).1)

end

variable {x r s : ℋ ℝ} {y : ℋ (ℝ → E)}
variable {z dz v : ℋ (ℝ → Phase 3)}

-- begin internal

lemma Drifts.gap {p : ℝ} (h : Drifts x y p) (hr : Here x r) (hs : Here x s) :
    N.Bd (-0.999 + p) (y r - y s) := by
  unfold Here at hr hs
  refine Scale.Bd.mvt_gap (Scale.Bd.of_le ?_) (fun u hu => h u ?_)
  · evt [hr, hs]
    simpa [spanTime, Real.dist_eq] using Real.dist_le_of_mem_Icc hr hs
  · unfold Here
    evt [hr, hs, hu]
    exact ordConnected_Icc.uIcc_subset hs hr hu

lemma Drifts.short (h : Drifts x y) (hr : Here x r) (hs : Here x s) :
    N.Bd (-0.999) (y r - y s) := by simpa using h.gap hr hs

lemma inside (x : ℋ ℝ) (t : ℋ I) : Here x (stick x t) :=
  Ev.all (stick_mem x t)

lemma start : Here x x :=
  Ev.all (left_mem_Icc.mpr (le_add_of_nonneg_right spanTime_pos.le))

lemma Passes.horizontal (h : Passes x z dz v) (hr : Here x r) :
    N.Bd (-1.5) ((z r).1 - (z x).1 - (r-x) • (dz x).1) := by
  have d : Drifts x (fun r => (z r).1 - r • (dz x).1) (-0.999) := by
    intro r hr
    refine ⟨_, ?_, h.accel.short hr start⟩
    evt [(h.velocity r hr).1] with g
    refine HasDerivAt.sub g.fst ?_
    simpa using (hasDerivAt_id' r).smul_const (dz x).1
  refine Scale.Bd.mono ?_ (by norm_num : -0.999 + -0.999 ≤ (-1.5 : ℝ))
  refine (d.gap hr start).congr ?_
  evt []
  rw [sub_smul, sub_sub_sub_comm]

-- end internal

/-- Thus can use estimates formulated for arbitrary rides. -/
public theorem Passes.ride (h : Passes x z dz v) :
    ∃ r : Ride,
      Ev (∀ t, (event (stick x t) (z (stick x t)), (z (stick x t)).2) = r.z t) ∧
      Ev (∀ t, (event 0 (v (stick x t)), (v (stick x t)).2) = r.v t) := /-impl-/ by
  have vm (t : ℋ I) : Bound (event 0 (v (stick x t)), (v (stick x t)).2) := by
    refine (h.variation _ (inside x t)).mono_left ?_
    evt []
    rw [Prod.norm_def, event, X.norm_cons, Prod.norm_def]
    simp
  refine ⟨{
    z := fun t => (event (stick x t) (z (stick x t)), (z (stick x t)).2)
    v := fun t => (event 0 (v (stick x t)), (v (stick x t)).2)
    step := spanTime • event 1 (dz x)
    shape := ?_
    stepMag := ?_
    stepClose := ?_
    angle := ?_
    vf := ?_
    vm := vm
  }, .all (fun _ => rfl), .all (fun _ => rfl)⟩
  · evt [h.shape] with g
    intro t
    rw [event, X.tail_cons]
    exact g _ (stick_mem x t)
  · have e : Ev (‖event 1 (dz x)‖ = max 1 ‖(dz x).1‖) :=
      .all (by intro; rw [event, X.norm_cons, norm_one])
    unfold spanTime
    dominance only [e, (h.velocity x start).2]
  · intro t
    refine (h.horizontal (inside x t)).mono_left ?_
    evt []
    rw [stick_zero, smul_smul, show (t : ℝ) * spanTime = stick x t - x by unfold stick; ring]
    unfold event
    rw [← X.cons_smul, ← X.cons_sub, ← X.cons_sub, mul_one, sub_self, X.norm_cons]
    simp
  · intro t
    have d : Drifts x z := fun r hr => ⟨_, h.velocity r hr⟩
    exact (d.short (inside x t) (inside x 0)).mono_left (.all (le_max_right ..))
  · refine ⟨fun t => (vm t).mono_left (.all (le_max_left ..)), fun t s => ?_⟩
    refine Scale.not_lo_iff.mpr ⟨_, by norm_num, (h.vary.short (inside x t) (inside x s)).mono_left ?_⟩
    evt []
    rw [event, event, ← X.cons_sub, sub_self, X.norm_cons]
    simp

/-- A trivial ride: keep phase fixed and advance time. -/
public theorem launch (x : ℋ ℝ) {z : ℋ (Phase 3)} (u : Ev (Ray.freq z = 1))
    (b : Ev (len z.1 ≤ 1)) :
    ∃ r : Ride, Ev (∀ t, (event (stick x t) z, z.2) = r.z t) := /-impl-/ by
  have d : Drifts x (fun _ => (0 : X 3)) :=
    fun _ _ => ⟨_, .all (hasDerivAt_const ..), bounded 0⟩
  have p : Passes x (fun _ => z) (fun _ => 0) (fun _ => 0) :=
    ⟨by evt [u, b]; exact fun _ _ => ⟨b, u⟩,
     fun _ _ => ⟨.all (hasDerivAt_const ..), bounded 0⟩, d, fun _ _ => bounded 0, d⟩
  exact p.ride.imp fun _ => And.left

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Sticks
