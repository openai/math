module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XDriver
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cushion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlur

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTick
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Pair operations

For the X solve. Transport through cylinder overlaps; a partition of
unity; smoothing; global finishing on the torus. Raw slow pairs are
glued *exactly* through overlaps. Finished pairs (slow and emitted)
are smooth and temporal, glued to negligible accuracy.

* `packSide`: unilateral extension. See also the application in
  `X.PairStep` (for covering a correction field on its native side).
* `unite`: assemble a compatible pair from two fields, preserving
  both on their cylinders if already compatible.
* `smoothed`: given a finite-regularity pair (e.g. station), get a
  compatible pair in a prescribed all-orders band; finite-order error
  low down.
* `glazed` and `Buff.finish`: finalize all-orders pairs with tiny-scale
  smoothing.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Price

open ER Cyl Set Filter Topology

lemma cocycle_add {T : ℝ} {u v : Duo} (hu : Cocycle T u) (hv : Cocycle T v) :
    Cocycle T (u + v) := by
  refine ⟨fun s => Function.Periodic.add (hu.periodic s) (hv.periodic s), ?_⟩
  intro s x hx
  simp only [Pi.add_apply, pullTen_add, hu.overlap s hx, hv.overlap s hx]

/-! ## Uniform fixed-cylinder calculus -/

section
variable {G : Gauge} {x : ℋ (X 4)} {l r : ℝ} {k : ℕ∞}

lemma carry {s : Side} (hl : 0 < l) (hx : Ev (rad x ∈ Icc l r))
    {v : ℋ TenF} {a : ℋ ℝ} (hv : G.Sym k v (cross s x) 1 a) :
    G.Sym k (pullTen (cross s) v) x 1 a :=
  hv.along_pull (Fixed.cross_drift s hl hx) le_top

lemma carry_over {s : Side} (hx : Ev (x ∈ over))
    {v : ℋ TenF} {a : ℋ ℝ} (hv : G.Sym k v (cross s x) 1 a) :
    G.Sym k (pullTen (cross s) v) x 1 a :=
  carry (l := 0.5) (r := 1) (by norm_num) hx hv

end

/-! ## Extending a field across the overlap -/

def belt : Set (X 4) := {x | rad x ∈ Icc 0.4 1.1}

def sealant (x : X 4) : ℝ :=
  Real.smoothTransition (10 * rad x - 4) * Real.smoothTransition (11 - 10 * rad x)

/-- On side `s` use the given field. On the opposite side use the
pullback, tapered off beyond overlap to live in a compact radial belt.
This packages a one-chart field into a compatible two-chart one. -/
def packSide (s : Side) (v : TenF) : Duo :=
  fun r => if r = s then v else fun x => sealant x • pullTen (cross r) v x

section

variable {s : Side} {x : X 4}

lemma s_ne : s.other ≠ s := by cases s <;> decide

lemma other_of_ne {r : Side} (h : r ≠ s) : r = s.other := by
  cases s <;> cases r <;> first | rfl | exact False.elim (h rfl)

lemma rad_on_belt (h : x ∈ belt) : rad x ∈ Ioo 0 1.5 :=
  ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩

lemma belt_closed : IsClosed belt := isClosed_Icc.preimage continuous_rad

lemma sealant_overlap (h : x ∈ over) : sealant x = 1 := by
  rw [sealant, Real.smoothTransition.one_of_one_le (by price only [h.1]),
    Real.smoothTransition.one_of_one_le (by price only [h.2]), one_mul]

lemma sealant_out (h : x ∉ belt) : sealant x = 0 := by
  unfold sealant
  rcases lt_or_ge (rad x) 0.4 with a | a
  · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (by price only [a])) _
  have b : ¬ rad x ≤ 1.1 := fun b => h ⟨a, b⟩
  exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by price only [b]))

lemma rad_add (y : X 4) (t : ℝ) : rad (y + X.cons t 0) = rad y :=
  rad_echo .inner t y

lemma sealant_periodic (t : ℝ) : Periodic sealant t := by
  intro y
  simp only [sealant, rad_add]

lemma sealant_reg {k : ℕ∞} (h : x ∈ belt) : CAt k sealant x := by
  have u := contDiffAt_const (c := (10:ℝ)) |>.mul
    (rad_cAt (k := k) (rad_on_belt h).1)
  exact (Real.smoothTransition.contDiffAt.comp x (u.sub contDiffAt_const)).mul
    (Real.smoothTransition.contDiffAt.comp x (contDiffAt_const.sub u))

lemma cross_double (h : x ∈ over) (v : TenF) :
    pullTen (cross s) (pullTen (cross s.other) v) x = v x := by
  have hx := over_rad h
  rw [pullTen_eq, pullTen_eq, ← pullSym_mm, cross_mm hx, pullSym_one, cross_cross hx]

lemma cross_periodic {t : ℝ} {v : TenF} (hp : Periodic v t) :
    Periodic (pullTen (cross s) v) t := by
  intro x
  rw [pullTen_eq, pullTen_eq, cross_tick, cross_jac_tick s t x, hp.neg _]

lemma packSide_here (v : TenF) : packSide s v s = v :=
  ite_eq_left rfl

lemma packSide_there (v : TenF) :
    packSide s v s.other = fun x => sealant x • pullTen (cross s.other) v x :=
  ite_eq_right s_ne

lemma packSide_dormant (h : x ∉ belt) (v : TenF) :
    packSide s v s.other =ᶠ[𝓝 x] 0 := by
  filter_upwards [belt_closed.isOpen_compl.mem_nhds h] with y hy
  simp only [packSide_there, sealant_out hy, zero_smul, Pi.zero_apply]

lemma packSide_overlap (h : x ∈ over) (v : TenF) :
    packSide s v s.other x = pullTen (cross s.other) v x := by
  simp only [packSide_there, sealant_overlap h, one_smul]

lemma packSide_sub (v w : TenF) : packSide s (v - w) = packSide s v - packSide s w := by
  funext r x
  by_cases h : r = s
  · simp only [h, Pi.sub_apply, packSide_here]
  · simp only [other_of_ne h, Pi.sub_apply, packSide_there, pullTen_sub, smul_sub]

lemma packSide_cocycle {t : ℝ} {v : TenF} (hp : Periodic v t) :
    Cocycle t (packSide s v) := by
  constructor
  · intro r
    by_cases h : r = s
    · rw [h, packSide_here]; exact hp
    · rw [other_of_ne h, packSide_there]
      intro x
      simp only [sealant_periodic t x, cross_periodic hp x]
  · intro r x hx
    by_cases h : r = s
    · rw [h, packSide_here]
      exact (cross_double (s := s) hx _).symm.trans (pullTen_congr .rfl
        (packSide_overlap (cross_over hx) _).symm)
    · rw [other_of_ne h, s.other_other, packSide_here]
      exact packSide_overlap hx _

end

section

variable {K : Scale} {n : ℕ} {c ν : ℝ} {v : ℋ TenF} {s : Side}

lemma packSide_sym {G : Gauge} {k : ℕ∞} {w : ℋ ℝ}
    (hv : ∀ x : ℋ (X 4), G.Sym k v x 1 w)
    (r : Side) :
    ∀ x : ℋ (X 4), G.Sym k (packSide s v r) x 1 w := by
  by_cases h : r = s
  · simp only [h, packSide_here]; exact hv
  rw [other_of_ne h]
  intro x
  by_cases hx : Ev (x ∈ belt)
  · have hq : G.Sym k sealant x 1 1 :=
      Fixed.fixed_sym (l := 0.4) (r := 1.1) hx (fun _ ht => sealant_reg ht) sealant_periodic
    have hp := carry (l := 0.4) (r := 1.1) (by norm_num) hx (hv (cross s.other x))
    simpa only [packSide_there, one_mul] using! hq.smul hp
  · apply Gauge.Sym.zero.congr
    evt [Ev.not_iff.mpr hx] with h
    exact packSide_dormant h _

lemma packSide_band (hv : (View.all K _).Band n ν c v) (r : Side) :
    (View.all K _).Band n ν c (packSide s v r) :=
  fun m _ _ => packSide_sym (fun x => hv m x trivial) r _

end

/-! ## Late transfer (for PairStep) -/

section
variable [Epoch] [Cur] {C : ℝ}

lemma start_outer_cross (h : MarkerPointX C) {x : X 4} (hx : x ∈ over) :
    startX .outer (cross .inner x) = gate .outer x := by
  rw [h.start_overlap _ (cross_over hx), rad_cross (over_rad hx), gate]
  ring

lemma far_inner (h : MarkerPointX C) (δ : rimDelta ≤ 0.001) {x : X 4}
    (hx : x ∈ over) : 100 < startX .inner x := by
  have hp := (h.post_overlap x hx).1
  rw [h.post_annulus] at hp
  rw [h.start_annulus, lt_div_iff₀ h.delta_pos]
  price only [hp, δ, hx.1]

lemma early_radius (h : MarkerPointX C) (δ : rimDelta ≤ 0.001) {x : X 4}
    (hx : x ∈ tube 1) (he : startX .inner x < 100) :
    rad x < 0.5 :=
  lt_of_not_ge fun hr => he.not_ge (far_inner h δ ⟨hr, hx⟩).le

lemma late_inner {s : Side} {a : ℝ} {j : Duo} (h : MarkerPointX C)
    (δ : rimDelta < 0.001) (ha : 1 ≤ a) (hj : Late s a j) :
    Late .inner 1 j := by
  intro x hx he
  apply hj x hx
  cases s
  · exact he.trans_le ha
  · have hr := early_radius h δ.le hx (he.trans (by norm_num))
    rw [gate]
    price only [ha, hr]

lemma packSide_late {s : Side} {v : TenF} {a : ℝ} (h : MarkerPointX C)
    (ha : 1 ≤ a) (hv : StartsX s a v) : Late s a (packSide s v) := by
  intro x hx he
  cases s
  · rw [packSide_here]; exact hv _ he
  by_cases hb : x ∈ belt
  · have hstart : startX .outer (cross .inner x) < a := by
      rcases le_total 0.5 (rad x) with hr | hr
      · rw [start_outer_cross h ⟨hr, hx⟩]; exact he
      have heq := rad_cross (s := .inner) (rad_on_belt hb)
      apply lt_of_le_of_lt (h.outside _ ?_ ?_).2 (zero_lt_one.trans_le ha)
      · apply (norm_le_len _).trans
        rw [← rad, heq]
        price only [hb.1, Real.two_le_pi]
      · rw [heq]
        price only [hr]
    change packSide _ v Side.outer.other x = 0
    rw [packSide_there]
    dsimp only [Side.other]
    rw [pullTen_eq, hv _ hstart, map_zero, smul_zero]
  · exact (packSide_dormant (s := .outer) hb _).eq_of_nhds

end

/-! ## A local partition of unity -/

def part : Side → X 4 → ℝ
  | .inner, x => 1 - switchWeight (Cyl.r .inner x)
  | .outer, x => switchWeight (Cyl.r .outer x)

def piece (s : Side) (v : Duo) : TenF :=
  fun x => part s x • v s x

/-- Partition of unity + unilateral extensions. Builds an overlap-compatible
pair, preserving cylinder fields which already agree. Even off-cylinder, the
construction only reads from cylinders (cf. `piece_sym`). -/
def unite (v : Duo) : Duo :=
  packSide .inner (piece .inner v) + packSide .outer (piece .outer v)

section
variable {x : X 4}

lemma part_small (s : Side) (h : rad x ≤ 0.5) : part s x = 1 := by
  cases s
  · rw [part, Cyl.r, switchWeight_zero (h.trans (by norm_num)), sub_zero]
  · rw [part, Cyl.r, switchWeight_one (by price only [h])]

lemma part_big (s : Side) (h : 0.8 ≤ rad x) : part s x = 0 := by
  cases s
  · rw [part, Cyl.r, switchWeight_one (by price only [h]), sub_self]
  · rw [part, Cyl.r, switchWeight_zero (by price only [h])]

lemma part_far (s : Side) (h : 1 ≤ rad x) : part s =ᶠ[𝓝 x] 0 :=
  (continuous_rad.continuousAt.eventually
    (le_mem_nhds (show 0.8 < rad x by price only [h]))).mono
      fun _ a => part_big s a

lemma part_sum (s : Side) (h : x ∈ over) :
    part s x + part s.other (cross s x) = 1 := by
  have he := r_cross (s := s) (over_rad h)
  cases s <;> rw [part, Side.other, part] <;> rw [Side.other] at he
  · rw [he, sub_add_cancel]
  · rw [he, add_sub_cancel]

lemma part_periodic (s : Side) (t : ℝ) : Periodic (part s) t := by
  intro x
  cases s <;> simp only [part, Cyl.r, rad_add]

lemma part_reg (s : Side) (k : ℕ∞) (x : X 4) : CAt k (part s) x := by
  by_cases hx : 0 < rad x
  · have h : CAt k (fun y => switchWeight (Cyl.r s y)) x :=
      Real.smoothTransition.contDiffAt.comp x
        (contDiffAt_const.mul ((r_cAt hx).sub contDiffAt_const))
    cases s
    · exact contDiffAt_const.sub h
    · exact h
  refine (contDiffAt_const (c := 1)).congr_of_eventuallyEq ?_
  have he : rad x < 0.5 := (le_of_not_gt hx).trans_lt (by norm_num)
  exact (continuous_rad.continuousAt.eventually (ge_mem_nhds he)).mono
    fun _ a => part_small s a

lemma piece_sub (s : Side) (v w : Duo) :
    piece s (v - w) = piece s v - piece s w :=
  funext fun _ => smul_sub _ _ _

lemma unite_sub (v w : Duo) :
    unite (v - w) = unite v - unite w := by
  simp only [unite, piece_sub, packSide_sub]
  exact sub_add_sub_comm _ _ _ _

lemma unite_cocycle {v : Duo} {t : ℝ} (hp : ∀ s, Periodic (v s) t) :
    Cocycle t (unite v) := by
  have h (s) : Periodic (piece s v) t := by
    intro x
    simp only [piece, part_periodic s t x, hp s x]
  exact cocycle_add (packSide_cocycle (h _)) (packSide_cocycle (h _))

lemma unite_eq (s : Side) (v : Duo) (x : X 4) :
    unite v s x =
      part s x • v s x +
        sealant x • part s.other (cross s x) • pullTen (cross s) (v s.other) x := by
  have h : unite v = packSide s (piece s v) + packSide s.other (piece s.other v) := by
    cases s
    · rfl
    · exact add_comm _ _
  have ht := packSide_there (s := s.other) (piece s.other v)
  rw [s.other_other] at ht
  simp only [h, Pi.add_apply, packSide_here, ht, pullTen_eq, piece, map_smul]

lemma unite_preserve (s : Side) {v : Duo}
    (hv : EqOn (v s) (pullTen (cross s) (v s.other)) over) :
    EqOn (unite v s) (v s) (tube 1) := by
  intro x hx
  rw [unite_eq]
  rcases le_total 0.5 (rad x) with hr | hr
  · have ho : x ∈ over := ⟨hr, hx⟩
    rw [sealant_overlap ho, one_smul, ← hv ho, ← add_smul, part_sum _ ho, one_smul]
  rw [part_small _ hr, one_smul]
  by_cases hb : x ∈ belt
  · have ht : 0.8 ≤ rad (cross s x) := by
      rw [rad_cross (rad_on_belt hb)]
      price only [hr]
    rw [part_big _ ht, zero_smul, smul_zero, add_zero]
  · rw [sealant_out hb, zero_smul, add_zero]

end

section

variable {K : Scale} {n : ℕ} {ν c : ℝ} {v : ℋ Duo}

lemma part_sym (G : Gauge) (k : ℕ∞) (s : Side) (x : ℋ (X 4)) :
    G.Sym k (part s) x 1 1 := by
  by_cases h : Ev (rad x ≤ 1)
  · exact Fixed.fixed_sym (l := 0) (r := 1) (by evt [h]; exact ⟨rad_nonneg x, h⟩)
      (fun a _ => part_reg s k a) (part_periodic s)
  apply Gauge.Sym.zero.congr
  evt [Ev.not_iff.mpr h] with h
  exact part_far s (le_of_not_ge h)

variable {G : Gauge} {k : ℕ∞} {w : ℋ ℝ}

lemma piece_sym (s : Side) (h : ∀ x : ℋ (X 4), Ev (x ∈ tube 1) → G.Sym k (v s) x 1 w)
    (x : ℋ (X 4)) : G.Sym k (piece s v) x 1 w := by
  by_cases hx : Ev (x ∈ tube 1)
  · simpa only [one_mul] using! (part_sym _ _ s x).smul (h x hx)
  apply Gauge.Sym.zero.congr
  evt [Ev.not_iff.mpr hx] with hr
  filter_upwards [part_far s (le_of_not_ge hr)] with y hy
  rw [piece, hy, Pi.zero_apply, zero_smul]

lemma unite_sym (h : ∀ s (x : ℋ (X 4)), Ev (x ∈ tube 1) → G.Sym k (v s) x 1 w)
    (s : Side) (x : ℋ (X 4)) : G.Sym k (unite v s) x 1 w :=
  (packSide_sym (piece_sym _ (h _)) _ _).add (packSide_sym (piece_sym _ (h _)) _ _)

lemma unite_low (h : ∀ s : Side, (View.of K (tube 1)).Low n c (v s)) (s : Side) :
    (View.all K _).Low n c (unite v s) :=
  fun _ _ => unite_sym (w := 1 * K.val^c) h s _

lemma unite_band (h : ∀ s : Side, (View.of K (tube 1)).Band n ν c (v s)) (s : Side) :
    (View.all K _).Band n ν c (unite v s) :=
  fun m => unite_low (fun r => h r m) s

end

/-! ## Smoothing a rough pair -/

section

variable {K : Scale} {n : ℕ} {c : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℋ (X 4 → E)} {U : ℋ (Set (X 4))}

lemma low_boundary (hf : (View.of K U).Low n c f)
    (hg : ∀ y : ℋ (X 4), Ev (y ∈ U) → UCAt n g y)
    (hu : Ev (U ⊆ closure (interior U))) (he : Ev (EqOn f g U)) :
    (View.of K U).Low n c g := by
  intro x hx
  have hgx := hg x hx
  have hfx := hf x hx
  have jets : Ev (JEq x n f g) := by
    change Ev (x ∈ U) at hx
    evt [hx, hu, he, hfx.uc.ev_nat, hgx.ev_nat] with hx hu he hf' hg'
    exact JEq.of_closure hf' hg' (closure_mono (interior_mono he) (hu hx))
  refine ⟨hgx, fun v hv hm => (hfx.bound v hv hm).congr ?_⟩
  evt [jets]
  exact jets.jets v hv

end

/-- Uniting the pair gives a compatible global extension retaining
regularity. Smooth this; lose compatibility. Unite again; thanks to
preservation of compatible pairs and linearity of uniting, the
cylinder error is precisely the united smoothing error. -/
theorem smoothed {K : Scale} {m n : ℕ} {ν c : ℝ} {v : ℋ Duo} {T : ℋ ℝ}
    (hm : m ≤ n) (hν : 0 ≤ ν)
    (hp : Ev (Cocycle T v))
    (h : ∀ s : Side, (View.of K (tube 1)).Low n c (v s)) :
    ∃ z : ℋ Duo, Ev (Cocycle T z) ∧
      (∀ s : Side, (View.all K _).Band n ν c (z s)) ∧
      ∀ s : Side, (View.of K (tube 1)).Low m (c - (n - (m : ℝ)) * ν) (z s - v s) := by
  let y : ℋ Duo := unite v
  have hy : Ev (Cocycle T y) := by evt [hp]; exact unite_cocycle hp.periodic
  let d : ℋ ℝ := K.val ^ (-ν)
  have hd : Ev (0 < d) := Ev.all (Real.rpow_pos_of_pos K.pos _)
  have hb : K.Mag (-ν) d := by unfold d; dominance only
  let b : ℋ Duo := fun s => K.blur .omni d (y s)
  have hy' := unite_low h
  have band (s : Side) : (View.all K _).Band n ν c (unite b s) := by
    apply unite_band
    intro t
    exact ((hy' t).blur_band K.blurry_omni hd hb.lo View.all_access).restrict View.of_sub_all
  refine ⟨unite b, ?_, band, fun s => ?_⟩
  · evt [hy]; exact unite_cocycle fun s => K.blur_periodic _ _ (hy.periodic s)
  · have small := (unite_low (v := b - y) (fun r =>
      ((hy' r).blur_error K.blurry_omni hd hν hb.bd View.all_access hm).restrict
        View.of_sub_all) s)
    refine low_boundary (small.restrict View.of_sub_all) ?_
      (Ev.all (fun hx => tube_thick zero_lt_one hx)) ?_
    · exact ((((band s).low.restrict View.of_sub_all).sub (h s)).lower hm).uc
    · evt [hp, hy]
      intro x hx
      simp only [unite_sub, Pi.sub_apply]
      rw [unite_preserve _ (hy.overlap s) hx]
      exact congrArg _ (unite_preserve _ (hp.overlap s) hx)

/-! ## Finishing a pair

Common local smoothing, torus periodization, temporal clipping. Input
bounds required on the cylinders only.
-/

structure Clip (F : Ten ℝ → Ten ℝ) : Prop where
  compact : ∃ C, range F ⊆ temporalShelf C
  smooth : COn ⊤ F univ

variable [Epoch]

/-- A raw pair at smoothing input. Uniform low derivatives on cylinders;
temporal clipping inactive at limiting values. -/
structure Buff (F : Ten ℝ → Ten ℝ) (n : ℕ) (ν : ℝ)
    (T : ℋ ℝ) (v : ℋ Duo) : Prop where
  slope : 0 ≤ ν
  cocycle : Ev (Cocycle T v)
  band (s : Side) : (View.of H (tube 1)).Band 0 ν 0 (v s)
  low (s : Side) (x : ℋ (X 4)) : Ev (x ∈ tube 1) → ordinary.Sym n (v s) x 1 1
  fits (s : Side) (x : ℋ (X 4)) : Ev (x ∈ tube 1) →
    ∃ t, Cv (v s x) t ∧ F =ᶠ[𝓝 t] id

def rollBoth (v : Duo) : Duo := fun s => unite v s ∘ foldX

def melt [Cur] (v : Duo) : Duo :=
  fun s => H.blur .omni glossRad (rollBoth v s)

/-- Smoothed (actual) fields. -/
def glazed [Cur] (F : Ten ℝ → Ten ℝ) (v : Duo) : Duo :=
  fun s => F ∘ melt v s

/-- Estimates after finishing a buffed pair. -/
structure Finish (n : ℕ) (ν : ℝ) (T : ℋ ℝ) (v z : ℋ Duo) : Prop where
  smooth (s : Side) : Ev (COn ⊤ (z s) univ)
  periodic (s : Side) : Ev (PerX T (z s))
  shelf : ∃ C, Ev (∀ s x, z s x ∈ temporalShelf C)
  band (s : Side) : (View.all H _).Band n ν 0 (z s)
  low (s : Side) (x : ℋ (X 4)) : ordinary.Sym n (z s) x 1 1
  change (s : Side) : (View.of H (tube 1)).Null (z s - v s)

omit [Epoch] in
lemma unite_zero (s : Side) (v : Duo) (x : X 4) (hx : 1.2 ≤ ‖x.tail‖) :
    unite v s x = 0 := by
  have hr : 1.2 ≤ rad x := hx.trans (norm_le_len _)
  have ho : x ∉ belt := fun hb => by price only [hb.2, hr]
  rw [unite_eq, part_big s (by price only [hr]), sealant_out ho,
    zero_smul, zero_smul, add_zero]

omit [Epoch] in
lemma roll_sym {G : Gauge} {k : ℕ∞} {v : ℋ Duo} {w : ℋ ℝ}
    (h : ∀ s (x : ℋ (X 4)), Ev (x ∈ tube 1) → G.Sym k (v s) x 1 w)
    (s : Side) (x : ℋ (X 4)) : G.Sym k (rollBoth v s) x 1 w := by
  refine ((unite_sym h s _).translate (v := foldX x - x)).congr ?_
  evt []
  exact comp_foldX_near
    (fun y hy => unite_zero s v y (by price only [hy.1, Real.two_le_pi])) x

omit [Epoch] in
lemma roll_eq {v : Duo} {T : ℝ} (h : Cocycle T v) (s : Side) :
    EqOn (rollBoth v s) (v s) (tube 1) := by
  intro x hx
  have he : ‖x.tail‖ ≤ 1 := (norm_le_len _).trans hx
  rw [rollBoth, Function.comp_apply, foldX_of_lt (by price only [he, Real.two_le_pi])]
  exact unite_preserve _ (h.overlap s) hx

lemma melt_periodic [Cur] {v : Duo} {T : ℝ} (h : Cocycle T v) (s : Side) :
    PerX T (melt v s) := by
  have hp : PerX T (rollBoth v s) :=
    perX_fold ((unite_cocycle h.periodic).periodic s)
  exact ⟨fun x i => H.blur_periodic _ _ (fun y => hp.space y i) x,
    H.blur_periodic _ _ hp.time⟩

lemma glossRad_pos [Cur] : 0 < glossRad :=
  sq_pos_of_pos (Real.exp_pos _)

section
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : ℋ (X 4)} {f g : ℋ (X 4 → E)} {c : ℝ}

omit [Epoch] in
lemma ord_sym {M : Scale} (h : M.g.Sym n f x 1 (M.val ^ c)) (hc : c < 0) :
    ordinary.Sym n f x 1 1 :=
  .along_mk h.uc fun w hw => by dominance only [h.along_bd w hw, hc]

lemma ord_of_change (hg : ordinary.Sym n g x 1 1)
    (h : H.g.Sym n (f - g) x 1 (H.val ^ c)) (hc : c < 0) :
    ordinary.Sym n f x 1 1 :=
  (ord_sym h hc).along_add hg

end

namespace Buff

variable {n : ℕ} {ν : ℝ} {F : Ten ℝ → Ten ℝ} {T : ℋ ℝ} {v : ℋ Duo}
variable (b : Buff F n ν T v)

include b

lemma roll_band (s : Side) :
    (View.all H _).Band 0 ν 0 (rollBoth v s) := by
  intro m x _
  exact roll_sym (fun s y hy => b.band s m y hy) s x

lemma melt_null (s : Side) :
    (View.all H _).Null (melt v s - rollBoth v s) :=
  (b.roll_band s).cap.blur_tiny_error H.blurry_omni (.all glossRad_pos)
    (H_negl.mpr glossRad_negl) View.all_access

lemma melt_band (s : Side) :
    (View.all H _).Band 0 ν 0 (melt v s) :=
  (b.roll_band s).of_null (b.melt_null s).symm

lemma melt_low (s : Side) (x : ℋ (X 4)) :
    ordinary.Sym n (melt v s) x 1 1 := by
  refine ord_of_change (roll_sym b.low s x) ?_ (show (-1:ℝ) < 0 by norm_num)
  simpa only [View.all, one_mul] using! b.melt_null s n (-1) x trivial

lemma melt_smooth (s : Side) : Ev (COn ⊤ (melt v s) univ) := by
  have h := (b.roll_band s).low.blur_smooth H.blurry_omni (.all glossRad_pos) View.all_access
  evt [h]
  exact fun _ _ => h.contDiffAt

lemma melt_fits (s : Side) (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1)) :
    Ev (F =ᶠ[𝓝 (melt v s x)] id) := by
  obtain ⟨t, ht, hF⟩ := b.fits s x hx
  have hc : Cv (rollBoth v s x) t := ht.congr_ev (by
    evt [hx, b.cocycle] with hx hv; exact (roll_eq hv s hx).symm)
  have he := (b.melt_null s).bd (-1)
  exact (Cv.perturb_bd hc (he.all_val x) (by norm_num)).ev hF.eventually_nhds

variable (fc : Clip F)
include fc

lemma glazed_low (s : Side) (x : ℋ (X 4)) :
    ordinary.Sym n (glazed F v s) x 1 1 := by
  have hm := b.melt_low s x
  obtain ⟨t, ht⟩ := hm.val.exists_cv
  exact hm.drift.along_cv ((fc.smooth t trivial).lower le_top) ht

lemma glazed_band (s : Side) :
    (View.all H _).Band n ν 0 (glazed F v s) := by
  have coarse : (View.all H _).Band 0 ν 0 (glazed F v s) := by
    apply View.Band.of_sym
    intro x _
    obtain ⟨t, ht⟩ := (b.melt_low s x).val.exists_cv
    have hm := (b.melt_band s).all_sym b.slope x
    simp only [Real.rpow_zero] at hm
    simpa only [View.all, Real.rpow_zero, one_mul] using!
      hm.drift.along_cv (fc.smooth t trivial) ht
  apply View.all_reg.renew coarse.cap
  intro x _
  simpa only [View.all, Real.rpow_zero, one_mul] using!
    (b.glazed_low fc s x).of_ordinary (P := H.g)

lemma glazed_smooth (s : Side) : Ev (COn ⊤ (glazed F v s) univ) := by
  evt [b.melt_smooth s] with h
  exact fun x _ => (fc.smooth _ trivial).comp x (h _ trivial)

lemma glazed_change (s : Side) :
    (View.of H (tube 1)).Null (glazed F v s - v s) := by
  have eq : Ev (∀ x ∈ tube 1, melt v s x = glazed F v s x) := by
    apply Ev.forall_iff.mpr
    intro x
    apply Ev.imp_iff.mpr
    intro hx
    evt [b.melt_fits s x hx] with h
    exact h.eq_of_nhds.symm
  intro m c
  refine low_boundary ((b.melt_null s m c).restrict View.of_sub_all) ?_
    (Ev.all (fun hx => tube_thick zero_lt_one hx)) ?_
  · have hb := ((b.glazed_band fc s).lower (Nat.zero_le n)).restrict
      (View.of_sub_all (s := tube 1))
    exact ((hb.sub (b.band s)) m).uc
  · evt [eq, b.cocycle] with eq hv
    intro x hx
    simp only [Pi.sub_apply, roll_eq hv s hx, eq x hx]

theorem finish : Finish n ν T v (glazed F v) :=
  { smooth := b.glazed_smooth fc
    periodic s := by
      evt [b.cocycle] with h
      have hp := melt_periodic h s
      exact ⟨fun x i => congrArg F (hp.space x i), fun x => congrArg F (hp.time x)⟩
    shelf := by
      obtain ⟨C, h⟩ := fc.compact
      exact ⟨C, .all (fun _ _ => h (mem_range_self _))⟩
    band := b.glazed_band fc
    low := b.glazed_low fc
    change := b.glazed_change fc }

end Buff

/-- Equality on the finishing stencil, tested within cylinders. -/
lemma glazed_congr [Cur] {T : ℝ} {v w : Duo} {s : Side} {x : X 4}
    (F : Ten ℝ → Ten ℝ)
    (hv : Cocycle T v) (hw : Cocycle T w)
    (small : glossRad < 1) (hx : x ∈ tube 1)
    (h : ∀ y ∈ Metric.closedBall x glossRad,
      (y ∈ tube 1 → v s y = w s y) ∧
      (1 < rad y → y ∈ belt → v s.other (cross s y) = w s.other (cross s y))) :
    glazed F v s x = glazed F w s x := by
  refine congrArg F (H.blur_congr BlurWindow.omni_valid ?_)
  rw [BlurWindow.omni_reads glossRad_pos.le]
  intro y hy
  by_cases hc : y ∈ tube 1
  · rw [roll_eq hv s hc, roll_eq hw s hc]
    exact (h y hy).1 hc
  have he : 1 < rad y := not_le.mp hc
  have hf : foldX y = y := by
    have hn : ‖x.tail‖ ≤ 1 := (norm_le_len _).trans hx
    have ht : ‖y.tail - x.tail‖ < 1 := by
      rw [← X.tail_sub]
      refine (X.norm_tail_le _).trans_lt ?_
      rw [← dist_eq_norm]
      exact lt_of_le_of_lt hy small
    apply foldX_of_lt
    price +defeq only [hn, ht, norm_sub_norm_le y.tail x.tail, Real.two_le_pi]
  simp only [rollBoth, Function.comp_apply, hf, unite_eq,
    part_big s ((show (0.8:ℝ) ≤ 1 by norm_num).trans he.le),
    zero_smul, zero_add, pullTen_eq]
  by_cases hb : y ∈ belt
  · rw [(h y hy).2 he hb]
  · rw [sealant_out hb, zero_smul, zero_smul]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
