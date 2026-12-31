module

public import OAI.Analysis.AsymptoticField.Flow.Lyap
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Glue
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Stress.Bounds
import OAI.Analysis.AsymptoticField.Flow.RoomAPI
import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.HyperfiniteJoining

open Analysis.AsymptoticField Set Metric
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale]

@[expose] public section

variable [p : Params]

/-- A slightly larger aperture than the workspace. -/
abbrev outskirts : ℝ := Real.exp (p.S 218)

def outskirtsBall : Set AsymptoticVector3 := closedBall 0 outskirts

/-- Coarse cost budget for labels and weights. -/
abbrev gear : ℝ := Real.exp (p.B 262)

/-- Moving coordinates on one step `[a, b]`, ending (at `b`) at
the identity. Radius is preserved above `r`. `K` controls the
in-progress first two spatial derivatives. `w` is the budget for
the differential cost of a whole step. -/
structure Chart (a b : 𝓡) (H q : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (r K : ℝ) (w : 𝓡) : Prop where
  lyap : Lyap q H (stage a b ×ˢ outskirtsBall)
  radial : ∀ t ∈ stage a b, ∀ x ∈ outskirtsBall, max r ‖q t x‖ = max r ‖x‖
  det : ∀ t ∈ stage a b, ∀ x ∈ outskirtsBall, (jacobianWithin univ (q t) x).det = 1
  jac : ∀ t ∈ stage a b, ∀ x ∈ outskirtsBall, ‖jacobianWithin univ (q t) x‖ ≤ K
  hess : ∀ t ∈ stage a b, ∀ x ∈ outskirtsBall, ∀ d,
    ‖dirDerivWithin univ d (jacobianWithin univ (q t)) x‖ ≤ K * ‖d‖
  cost : ∀ x ∈ outskirtsBall, cmag (jacobianWithin univ (q a) x) ≤ w / 100
  stop : EqOn (q b) id outskirtsBall

/-- Control through a whole timeline. On ordinary steps the frame
preserves radii above 1, and is the identity there at step
endpoints. For the shuttle we allow an exceptional final
step preserving only above a given radius `r`. -/
structure Route (L : Timeline) (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (q : Hyper ℕ → 𝓡 → AsymptoticVector3 → AsymptoticVector3) (w : Hyper ℕ → 𝓡)
    (r K : ℝ) : Prop where
  fits : L.Fits Slot.tiny
  small : L.n.Small
  lower : 1 ≤ r
  upper : r ≤ workspace
  cost_lower : 1 ≤ K
  cost_upper : K ≤ gear
  ni : NearlyInternalOn w (Iic L.n)
  weight : ∀ i, i ≤ L.n → 1 ≤ w i ∧ ‖w i‖ ≤ gear
  step : ∀ i, i+1 < L.n →
    Chart (L.t i) (L.t (i+1)) H (q i) 1 K (w i / w (i+1)) ∧
      ∀ x ∈ outskirtsBall, 1 < ‖x‖ → q i (L.t i) x = x
  last : ∀ i, i+1 = L.n →
    Chart (L.t i) (L.t (i+1)) H (q i) r K (w i / w (i+1))

/-- The induced velocity is small. In vacuum we ask also for a
small spatial Jacobian. -/
structure Mild (L : Timeline) (f : 𝓡 → Raw) (K β : ℝ) : Prop where
  nonneg : 0 ≤ β
  small : ∀ i, i < L.n → K^3 * β * ‖L.dur i‖ < 1
  velocity : ∀ t ∈ stage L.start L.stop, ∀ x ∈ outskirtsBall, ‖(f t).b x‖ ≤ β
  vacuum : ∃ ε > (0 : ℝ), ∀ t ∈ stage L.start L.stop, ∀ x ∈ outskirtsBall,
    ‖(f t).ω x‖ ≤ ε → ‖jacobianWithin univ (f t).b x‖ ≤ β

end

/-!
## Cramer's rule in ordered magnitude

We need costs for volume-preserving frame changes in both directions.
-/

theorem price_nonneg (A : AsymptoticMatrix3) : 0 ≤ cmag A :=
  cmag_nonneg (fun i => A i)

theorem entry (A : AsymptoticMatrix3) (i j) : |A i j| ≤ cmag A :=
  (abs_le_cmag (A i) j).trans (cmag_apply_le (fun k => A k) i)

theorem column_price (A : AsymptoticMatrix3) (p : Fin 3 → 𝓡)
    (h : ∀ i j, |A i j| ≤ p j) :
    |A.det| ≤ 6 * ∏ j, p j := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine (Finset.sum_le_card_nsmul _ _ (∏ j, p j) ?_).trans ?_
  · intro σ _
    rw [abs_mul, Finset.abs_prod]
    have : ∀ u : ℤˣ, |((u : ℤ) : 𝓡)| = 1 := by
      intro u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    rw [this, one_mul]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => h ..)
  · simp [Fintype.card_perm, show Nat.factorial 3 = 6 from rfl]

theorem price_forward (A : AsymptoticMatrix3) (x : AsymptoticVector3) :
    cmag (A *ᵥ x) ≤ 3 * cmag A * cmag x := by
  refine cmag_le_iff_of_nonempty.mpr fun i => ?_
  rw [mul_assoc]
  apply (Finset.abs_sum_le_sum_abs (fun j => A i j * x j) Finset.univ).trans
  refine (Finset.sum_le_card_nsmul _ _ (cmag A * cmag x) ?_).trans (by simp)
  intro j _
  rw [abs_mul]
  exact mul_le_mul (entry ..) (abs_le_cmag ..) (abs_nonneg _) (price_nonneg _)

theorem cramer_price (A : AsymptoticMatrix3) (x : AsymptoticVector3) (k) :
    |A.cramer x k| ≤ 6 * cmag A ^ 2 * cmag x := by
  rw [Matrix.cramer_apply]
  refine (column_price _ (fun j => if j = k then cmag x else cmag A) ?_).trans ?_
  · intro i j
    by_cases h : j = k
    · rw [ite_eq_left h, h, Matrix.updateCol_self]
      exact abs_le_cmag ..
    · rw [ite_eq_right h, Matrix.updateCol_ne h]
      exact entry ..
  · fin_cases k <;> simp [Fin.prod_univ_succ] <;> exact le_of_eq (by ring)

theorem price_inverse (A : AsymptoticMatrix3) (x : AsymptoticVector3) :
    |A.det| * cmag x ≤ 6 * cmag A ^ 2 * cmag (A *ᵥ x) := by
  obtain ⟨i, h⟩ := cmag_exists x
  rw [h, ← abs_mul]
  have p := cramer_price A (A *ᵥ x) i
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec] at p
  exact p

/-!
## Existence and radial control for a route
-/

open scoped FastCol

-- Avoid costly defeq unfolding through the kernel bodies.
attribute [local irreducible] NearlyInternal.cBs

namespace Route

variable [Params] {L : Timeline} {i j : Hyper ℕ} {a b : 𝓡}

abbrev span (L : Timeline) := stage L.start L.stop
abbrev leg (L : Timeline) (i) := stage (L.t i) (L.t (i+1))

theorem leg_connected (L : Timeline) (i) : (leg L i).OrdConnected :=
  ordConnected_thicken ordConnected_Icc

omit [Params] in
theorem index_mono (ab : a ≤ b) (L : Timeline) : L.idx a ≤ L.idx b := by
  rcases ab.eq_or_lt with rfl | h
  · exact le_rfl
  by_contra! l
  have hp : 0 < L.idx a := (L.idx b).zero_le_nat.trans_lt l
  have hs := Hyper.hsucc_le l
  exact h.not_ge <| ((L.row_idx b).2 (hs.trans_lt (L.idx_lt _))).trans
    ((L.mono hs (L.idx_lt _).le).trans ((L.row_idx a).1 hp))

theorem leg_closed (h : i < L.n) : uIcc (L.t i) (L.t (i+1)) ⊆ leg L i := by
  rw [uIcc_of_le (L.step _ h).le]
  exact Icc_subset_stage

omit [Params] in
theorem knot_map (n : j ≤ L.n) : MapsTo L.t (Icc i j) (uIcc (L.t i) (L.t j)) :=
  fun _ h => mem_uIcc.mpr (Or.inl ⟨L.mono h.1 (h.2.trans n), L.mono h.2 n⟩)

omit [Params] in
theorem leg_sub {k} (l : i ≤ k) (r : k < j) (n : j ≤ L.n) :
    uIcc (L.t k) (L.t (k+1)) ⊆ uIcc (L.t i) (L.t j) :=
  uIcc_subset_uIcc (knot_map n ⟨l, r.le⟩)
    (knot_map n ⟨l.trans (Hyper.lt_hsucc _).le, Hyper.hsucc_le r⟩)

def Short (L : Timeline) (a b : 𝓡) : Prop := ∃ i, i < L.n ∧ uIcc a b ⊆ leg L i

theorem cuts (ab : a ≤ b) (h : uIcc a b ⊆ span L) :
    Short L a b ∨
    ∃ i j, i ≤ j ∧ j < L.n ∧ L.t i ∈ uIcc a b ∧ L.t j ∈ uIcc a b ∧
      Short L a (L.t i) ∧ Short L (L.t j) b := by
  have u := L.thicken_idx (h left_mem_uIcc)
  have v := L.thicken_idx (h right_mem_uIcc)
  have ci := leg_connected L (L.idx a)
  have cj := leg_connected L (L.idx b)
  rcases (index_mono ab L).eq_or_lt with e | g
  · rw [← e] at v
    exact Or.inl ⟨_, L.idx_lt _, ci.uIcc_subset u v⟩
  have l := (L.row_idx a).2 ((Hyper.hsucc_le g).trans_lt (L.idx_lt _))
  have e := L.mono (Hyper.hsucc_le g) (L.idx_lt _).le
  have p := (L.row_idx b).1 ((L.idx a).zero_le_nat.trans_lt g)
  exact Or.inr ⟨_, _, Hyper.hsucc_le g, L.idx_lt _,
    mem_uIcc.mpr (Or.inl ⟨l, e.trans p⟩), mem_uIcc.mpr (Or.inl ⟨l.trans e, p⟩),
    ⟨_, L.idx_lt _, ci.uIcc_subset u (leg_closed (L.idx_lt _) right_mem_uIcc)⟩,
    ⟨_, L.idx_lt _, cj.uIcc_subset (leg_closed (L.idx_lt _) left_mem_uIcc) v⟩⟩

def current (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (f : 𝓡 → Raw) (t : 𝓡) := (f t).vel (H t) 1

/-- A segment of a layer trajectory within the outskirts. -/
structure Ride (L : Timeline) (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (f : 𝓡 → Raw)
    (y : 𝓡 → AsymptoticVector3) (I : Set 𝓡) : Prop where
  sub : I ⊆ span L
  traj : CTraj (current H f) y I
  maps : MapsTo y I outskirtsBall

theorem Ride.on {H f y I J} (h : Ride L H f y I) (s : J ⊆ I) : Ride L H f y J :=
  ⟨s.trans h.sub, h.traj.mono s, fun _ ht => h.maps (s ht)⟩

omit [Params] in
theorem radial_eq {r : ℝ} {x y : AsymptoticVector3} (h : ‖y - x‖ ≤ r) :
    max r ‖y‖ = max r ‖x‖ := by
  rw [max_comm, um_max_eq h, max_comm]

variable {H q w r K} (R : Route L H q w r K)
  {f β} (m : Mild L f K β) {y : 𝓡 → AsymptoticVector3}
include R

theorem cost0 : 0 ≤ K := zero_le_one.trans R.cost_lower

theorem chart (h : i < L.n) :
    Chart (L.t i) (L.t (i+1)) H (q i) r K (w i / w (i+1)) := by
  rcases (Hyper.hsucc_le h).eq_or_lt with v | v
  · exact R.last _ v
  exact { (R.step _ v).1 with
    radial := fun t ht x hx => by
      simpa only [← max_assoc, max_eq_left R.lower] using
        congrArg (max r) ((R.step _ v).1.radial t ht x hx) }

theorem wpos (h : i ≤ L.n) : 0 < w i := one_pos.trans_le (R.weight _ h).1

theorem diameter (h : i < L.n) (s : uIcc a b ⊆ leg L i) :
    ‖b - a‖ ≤ ‖L.dur i‖ :=
  short_thicken (R.fits.le _ h) le_rfl _ (s left_mem_uIcc) _ (s right_mem_uIcc)

include m

omit R in
theorem deviation {t} (ht : t ∈ span L) {x} (hx : x ∈ outskirtsBall) :
    ‖current H f t x - H t x‖ ≤ β := by
  simpa [current, Raw.vel] using m.velocity t ht x hx

theorem drift (p : Ride L H f y (uIcc a b))
    (h : i < L.n) (s : uIcc a b ⊆ leg L i) :
    ‖q i b (y b) - q i a (y a)‖ ≤ K * β * ‖b - a‖ := by
  refine Lyap.drift (R.chart h).lyap p.traj (fun _ ht => ⟨s ht, p.maps ht⟩) ?_
  intro t ht
  exact (norm_mulVec_le ..).trans (mul_le_mul ((R.chart h).jac _ (s ht) _ (p.maps ht))
    (deviation m (p.sub ht) (p.maps ht)) (norm_nonneg _) R.cost0)

theorem drift_le (p : Ride L H f y (uIcc a b))
    (h : i < L.n) (s : uIcc a b ⊆ leg L i) :
    ‖q i b (y b) - q i a (y a)‖ ≤ 1 :=
  (R.drift m p h s).trans <| le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (le_self_pow₀ R.cost_lower (by decide : 3 ≠ 0)) m.nonneg) (R.diameter h s)
    (norm_nonneg _) (mul_nonneg (pow_nonneg R.cost0 _) m.nonneg)) (m.small _ h).le

theorem short_eq (p : Ride L H f y (uIcc a b))
    (h : Short L a b) : max r ‖y b‖ = max r ‖y a‖ := by
  obtain ⟨i, h, s⟩ := h
  rw [← (R.chart h).radial _ (s right_mem_uIcc) _ (p.maps right_mem_uIcc),
    ← (R.chart h).radial _ (s left_mem_uIcc) _ (p.maps left_mem_uIcc)]
  exact radial_eq ((R.drift_le m p h s).trans R.lower)

theorem step_diff (hi : i+1 < L.n)
    (p : Ride L H f y (uIcc (L.t i) (L.t (i+1)))) :
    ‖y (L.t (i+1)) - y (L.t i)‖ ≤ 1 := by
  obtain ⟨e, z⟩ := R.step _ hi
  have h := (Hyper.lt_hsucc _).trans hi
  have d := R.drift_le m p h (leg_closed h)
  rw [e.stop (p.maps right_mem_uIcc), id_eq] at d
  rcases lt_or_ge 1 ‖y (L.t i)‖ with v | v
  · rwa [z _ (p.maps left_mem_uIcc) v] at d
  have w := radial_eq d
  rw [e.radial _ (leg_closed h left_mem_uIcc) _ (p.maps left_mem_uIcc),
    max_eq_left v] at w
  exact um_sub ((le_max_right ..).trans w.le) v

theorem knots (h : i ≤ j) (n : j < L.n)
    (p : Ride L H f y (uIcc (L.t i) (L.t j))) :
    ‖y (L.t j) - y (L.t i)‖ ≤ 1 :=
  Hyper.telescope_norm h (R.small.mono n.le) zero_le_one
    (p.traj.ni.comp (L.ni.mono (fun _ k => k.2.trans n.le)) (knot_map n.le))
    (fun _ l r => R.step_diff m ((Hyper.hsucc_le r).trans_lt n) (p.on (leg_sub l r n.le)))

theorem forward (p : Ride L H f y (uIcc a b)) (ab : a ≤ b) :
    max r ‖y b‖ = max r ‖y a‖ := by
  rcases cuts ab p.sub with h | ⟨i, j, h, n, u, v, s, t⟩
  · exact R.short_eq m p h
  rw [R.short_eq m (p.on (uIcc_subset_uIcc_right v)) t,
    ← R.short_eq m (p.on (uIcc_subset_uIcc_left u)) s]
  exact radial_eq ((R.knots m h n (p.on (uIcc_subset_uIcc u v))).trans R.lower)

theorem radius (p : Ride L H f y (uIcc a b)) :
    max r ‖y b‖ = max r ‖y a‖ := by
  rcases le_total a b with g | g
  · exact R.forward m p g
  · rw [uIcc_comm] at p
    exact (R.forward m p g).symm

variable [FarApart]

omit R m in
theorem outward : workspace < outskirts := by tfast

theorem ride (s : uIcc a b ⊆ span L)
    (hy : CTraj (current H f) y (uIcc a b)) (hx : ‖y a‖ ≤ workspace) :
    Ride L H f y (uIcc a b) := by
  refine ⟨s, hy, fun t ht => mem_closedBall_zero_iff.mpr
    (hy.ni.bootstrap (hx.trans outward.le) ?_ t ht).le⟩
  intro z hz h
  have sub := uIcc_subset_uIcc_left hz
  refine ((le_max_right r _).trans ?_).trans_lt outward
  rw [R.radius m ⟨sub.trans s, hy.mono sub,
    fun _ v => mem_closedBall_zero_iff.mpr (h _ v)⟩]
  exact max_le R.upper hx

theorem exists_ride
    (ni : NearlyInternalOn (Function.uncurry (current H f)) (span L ×ˢ univ))
    (s : uIcc a b ⊆ span L) {x : AsymptoticVector3} (hx : ‖x‖ ≤ workspace) :
    ∃ y, Ride L H f y (uIcc a b) ∧ y a = x := by
  have ex : ∃ y, CTraj (current H f) y (uIcc a b) ∧ y a = x := by
    apply NearlyInternalOn.exists_traj_of_bound
      (ni.mono (prod_mono s (Subset.refl _))) (B := outskirts)
    rintro t ht y hy rfl
    exact mem_closedBall_zero_iff.mp
      ((R.ride m ((uIcc_subset_uIcc_left ht).trans s) hy hx).maps right_mem_uIcc)
  obtain ⟨y, hy, rfl⟩ := ex
  exact ⟨y, R.ride m s hy hx, rfl⟩

theorem endgame (hi : i+1 = L.n) (hy : CTraj (current H f) y L.span)
    (hx : ‖y L.start‖ ≤ workspace) :
    max 1 ‖y (L.t i)‖ = max 1 ‖y L.start‖ ∧
    ‖y L.stop - q i (L.t i) (y (L.t i))‖ ≤ K * β * ‖L.dur i‖ := by
  have e : uIcc L.start L.stop = L.span := uIcc_of_le L.start_lt_stop.le
  have p := R.ride m (e.symm ▸ Icc_subset_stage) (e.symm ▸ hy) hx
  have z : 0 ≤ i := i.zero_le_nat
  have n : i < L.n := hi ▸ Hyper.lt_hsucc _
  have u := knot_map (i := 0) (j := L.n) le_rfl ⟨z, n.le⟩
  refine ⟨radial_eq (R.knots m z n (p.on (uIcc_subset_uIcc_left u))), ?_⟩
  have g := p.on (leg_sub z n le_rfl)
  have d := R.drift m g n (leg_closed n)
  rw [(R.chart n).stop (g.maps right_mem_uIcc), id_eq] at d
  simpa only [Timeline.dur, Timeline.stop, hi] using d

end Route

/-!
## Accumulation of variation costs

If a linearization stays close to the program linearization
along a trajectory, we get stability out to any time, in either
direction. We use conservation up to small error in moving
coordinates on each step; at knots we pay the Jacobian price in
ordinary magnitude, against the route weights.
-/

namespace Route

variable [Params] {L : Timeline} {i j : Hyper ℕ} {a b : 𝓡}

/-- One variation in a regime of small Jacobian gaps. -/
structure Variation (L : Timeline) (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (f : 𝓡 → Raw)
    (y : 𝓡 → AsymptoticVector3) (β : ℝ)
      (G : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (d : 𝓡 → AsymptoticVector3)
    (I : Set 𝓡) : Prop extends Ride L H f y I where
  var : CTraj (clin G y) d I
  gap : ∀ t ∈ I, ‖jacobianWithin univ (G t) (y t) - jacobianWithin univ (H t) (y t)‖ ≤ β

variable {H q w r K} (R : Route L H q w r K)
  {f β} (m : Mild L f K β) {y : 𝓡 → AsymptoticVector3}
variable {G : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {d : 𝓡 → AsymptoticVector3}

local notation "Test" => Variation L H f y β G d

theorem Variation.on {I J} (p : Test I) (s : J ⊆ I) : Test J :=
  ⟨p.toRide.on s, p.var.mono s, fun _ t => p.gap _ (s t)⟩

omit [Params] in
theorem twice {x z : AsymptoticVector3} {c : ℝ} (h : c < 1)
    (e : ‖z - x‖ ≤ c * ‖x‖) :
    cmag z ≤ 2 * cmag x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [norm_zero, sub_zero, mul_zero, norm_le_zero_iff] at e
    simp [e, cmag_zero]
  have l : cmag (z - x) ≤ cmag x := by
    by_contra! g
    have a := norm_mono_cmag g.le
    rw [norm_cmag] at a
    exact a.not_gt (e.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) h))
  have d := cmag_add_le (z - x) x
  rw [sub_add_cancel] at d
  rw [two_mul]
  exact d.trans (add_le_add_left l _)

include R

section
include m

theorem twice_z (p : Test (uIcc a b)) (h : i < L.n)
    (s : uIcc a b ⊆ leg L i) :
    ‖Lyap.z (q i) y d b‖ ≤ ‖Lyap.z (q i) y d a‖ ∧
    cmag (Lyap.z (q i) y d b) ≤ 2 * cmag (Lyap.z (q i) y d a) := by
  have c := R.chart h
  have t0 := pow_nonneg R.cost0 3
  have e0 := mul_nonneg t0 m.nonneg
  have g := (mul_le_mul_of_nonneg_left (R.diameter h s) e0).trans_lt (m.small _ h)
  refine (fun ⟨l, m⟩ => ⟨l, twice g m⟩) (c.lyap.variation p.traj
    (fun _ t => ⟨s t, p.maps t⟩) p.var ?_ e0 g)
  intro t ht
  have jac := c.jac _ (s ht) _ (p.maps ht)
  refine Lyap.cheap R.cost0
    (norm_le_mulVec (by simp [c.det _ (s ht) _ (p.maps ht)]) jac)
    (c.hess _ (s ht) _ (p.maps ht)) ?_ ?_
  · rw [← pow_succ']
    exact mul_le_mul_of_nonneg_left (deviation m (p.sub ht) (p.maps ht)) t0
  · refine mul_le_mul ?_ (p.gap _ ht) (norm_nonneg _) t0
    rw [pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right jac (sq_nonneg _)

theorem short_cost (p : Test (uIcc a b)) (h : Short L a b) :
    ‖d b‖ ≤ gear^3 * ‖d a‖ := by
  obtain ⟨i, h, s⟩ := h
  have c := R.chart h
  refine (Lyap.cost_via_det (R.twice_z m p h s).1
    (c.jac _ (s left_mem_uIcc) _ (p.maps left_mem_uIcc))
    (c.jac _ (s right_mem_uIcc) _ (p.maps right_mem_uIcc))
    (c.det _ (s right_mem_uIcc) _ (p.maps right_mem_uIcc))).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ R.cost0 R.cost_upper _) (norm_nonneg _)

end

theorem stop (h : i < L.n) (hx : y (L.t (i+1)) ∈ outskirtsBall) :
    Lyap.z (q i) y d (L.t (i+1)) = d (L.t (i+1)) := by
  have op : IsOpen outskirtsBall :=
    IsUltrametricDist.isOpen_closedBall _ (Real.exp_pos _).ne'
  rw [Lyap.z, jacobianWithin_congr ((R.chart h).stop.eventuallyEq_of_mem (op.mem_nhds hx)),
    jacobianWithin_id, Matrix.one_mulVec]

omit R [Params] in
theorem charges {A : AsymptoticMatrix3} {x z : AsymptoticVector3} {u v : 𝓡}
    (h : cmag z ≤ 2 * cmag (A *ᵥ x)) (h' : cmag (A *ᵥ x) ≤ 2 * cmag z)
    (det : A.det = 1) (hu : 0 < u) (hv : 0 < v) (low : cmag A ≤ u / v / 100) :
    cmag z * v ≤ cmag x * u ∧
    cmag x / u^2 ≤ cmag z / v^2 := by
  have p : 6 * cmag A ≤ u / v :=
    (mul_le_mul_of_nonneg_right (by norm_num) (price_nonneg A)).trans
      ((le_div_iff₀' (by norm_num)).mp low)
  constructor
  · rw [← le_div_iff₀ hv, mul_div_assoc, mul_comm (cmag x)]
    calc
      _ ≤ 2 * (3 * cmag A * cmag x) :=
        h.trans (mul_le_mul_of_nonneg_left (price_forward ..) (by norm_num))
      _ = 6 * cmag A * cmag x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right p (cmag_nonneg _)
  · have p : 12 * cmag A ^ 2 ≤ (u/v) ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (by norm_num) (price_nonneg _)) p 2)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    have b := price_inverse A x
    rw [det, abs_one, one_mul] at b
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, mul_div_assoc,
      ← div_pow, mul_comm (cmag z)]
    calc
      _ ≤ 6 * cmag A ^ 2 * (2 * cmag z) :=
        b.trans (mul_le_mul_of_nonneg_left h' (by positivity))
      _ = 12 * cmag A ^ 2 * cmag z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right p (cmag_nonneg _)

section
include m

-- At knots track two 'energy' weights: magnitude times w for the
-- forward bound and magnitude over w² for the backward bound.
theorem step_charges (p : Test (uIcc (L.t i) (L.t (i+1)))) (h : i < L.n) :
    cmag (d (L.t (i+1))) * w (i+1) ≤ cmag (d (L.t i)) * w i ∧
    cmag (d (L.t i)) / w i ^ 2 ≤ cmag (d (L.t (i+1))) / w (i+1) ^ 2 := by
  have s := leg_closed h
  have l := p.maps left_mem_uIcc
  have e := (R.twice_z m p h s).2
  have stop := R.stop (d := d) h (p.maps right_mem_uIcc)
  rw [uIcc_comm] at p s
  have e' := (R.twice_z m p h s).2
  rw [stop] at e e'
  exact charges e e' ((R.chart h).det _ (s right_mem_uIcc) _ l)
    (R.wpos h.le) (R.wpos (Hyper.hsucc_le h)) ((R.chart h).cost _ l)

theorem knot_charges (p : Test (uIcc (L.t i) (L.t j))) (h : i ≤ j) (n : j ≤ L.n) :
    cmag (d (L.t j)) * w j ≤ cmag (d (L.t i)) * w i ∧
    cmag (d (L.t i)) / w i ^ 2 ≤ cmag (d (L.t j)) / w j ^ 2 := by
  have sub : Icc i j ⊆ Iic L.n := fun _ k => k.2.trans n
  have ni : NearlyInternalOn (fun k => cmag (d (L.t k))) (Icc i j) :=
    ni_cmag.after (p.var.ni.comp (L.ni.mono sub) (knot_map n))
  have nw := R.ni.mono sub
  have sm := R.small.mono n
  exact ⟨
    Hyper.telescope_ge h sm.poly (ni.mul nw) fun _ a b =>
      (R.step_charges m (p.on (leg_sub a b n)) (b.trans_le n)).1,
    Hyper.telescope_le h sm.poly (ni.div (nw.pow 2)
      (fun _ k => (pow_pos (R.wpos (sub k)) 2).ne')) fun _ a b =>
      (R.step_charges m (p.on (leg_sub a b n)) (b.trans_le n)).2⟩

end

def Both (c : ℝ) (x z : AsymptoticVector3) : Prop :=
  0 ≤ c ∧ ‖z‖ ≤ c * ‖x‖ ∧ ‖x‖ ≤ c * ‖z‖

omit R [Params] in
theorem Both.trans {c d} {x y z} (p : Both c x y) (q : Both d y z) :
    Both (c*d) x z := by
  refine ⟨mul_nonneg p.1 q.1, ?_, ?_⟩
  · rw [mul_comm c d, mul_assoc]
    exact q.2.1.trans (mul_le_mul_of_nonneg_left p.2.1 q.1)
  · rw [mul_assoc]
    exact p.2.2.trans (mul_le_mul_of_nonneg_left q.2.2 p.1)

omit R [Params] in
theorem Both.mono {c d} {x y} (p : Both c x y) (le : c ≤ d) :
    Both d x y :=
  ⟨p.1.trans le, p.2.1.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _)),
    p.2.2.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

include m

theorem short_both (p : Test (uIcc a b)) (h : Short L a b) :
    Both (gear^3) (d a) (d b) := by
  refine ⟨pow_nonneg (Real.exp_pos _).le _, R.short_cost m p h, ?_⟩
  unfold Short at h
  rw [uIcc_comm] at p h
  exact R.short_cost m p h

theorem knot_both (p : Test (uIcc (L.t i) (L.t j))) (h : i ≤ j) (n : j ≤ L.n) :
    Both (gear^2) (d (L.t i)) (d (L.t j)) := by
  obtain ⟨l, s⟩ := R.knot_charges m p h n
  have v := (R.weight _ n).1
  obtain ⟨u, g⟩ := R.weight _ (h.trans n)
  refine ⟨sq_nonneg _, ?_, ?_⟩
  · have e := norm_mono_cmag ((le_mul_of_one_le_right (cmag_nonneg _) v).trans l)
    rw [norm_mul, norm_cmag, mul_comm] at e
    exact e.trans <| mul_le_mul_of_nonneg_right
      (g.trans (le_self_pow₀ (R.cost_lower.trans R.cost_upper) (by decide))) (norm_nonneg _)
  · have e := norm_mono_cmag ((div_le_iff₀ (pow_pos (one_pos.trans_le u) _)).mp
      (s.trans (div_le_self (cmag_nonneg _) (one_le_pow₀ v))))
    rw [norm_mul, norm_cmag, norm_pow, mul_comm] at e
    exact e.trans <| mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) g 2) (norm_nonneg _)

variable [FarApart]

theorem span_both (p : Test (uIcc a b)) (h : a ≤ b) :
    Both budget (d a) (d b) := by
  rcases cuts h p.sub with s | ⟨_, _, l, n, u, v, s, t⟩
  · exact (R.short_both m p s).mono (by tfast)
  have left := R.short_both m (p.on (uIcc_subset_uIcc_left u)) s
  have mid := R.knot_both m (p.on (uIcc_subset_uIcc u v)) l n.le
  have right := R.short_both m (p.on (uIcc_subset_uIcc_right v)) t
  exact ((left.trans mid).trans right).mono (by tfast)

theorem variation (p : Test (uIcc a b)) :
    ‖d b‖ ≤ budget * ‖d a‖ := by
  rcases le_total a b with h | h
  · exact (R.span_both m p h).2.1
  · rw [uIcc_comm] at p
    exact (R.span_both m p h).2.2

end Route

/-!
## Tag certificate; proof of ambient stability
-/

namespace Ribbon

open Function

def wedge (z y : 𝓡 × AsymptoticVector3) : AsymptoticVector3 :=
  z.1 • y.2 - y.1 • z.2

theorem smooth (z) : Regular (wedge z) :=
  ((RegularOn.const z.1).smul RegularOn.id.snd).sub (RegularOn.id.fst.smul (RegularOn.const z.2))

variable {I v C q} (h : Ribbon I v C q)

include h

theorem gauge (rv : RegularOn (uncurry v) (I ×ˢ univ)) (z) :
    Lyap (fun t x => wedge z (q t x)) v (I ×ˢ univ) := by
  have op : IsOpen (I ×ˢ (univ : Set AsymptoticVector3)) := h.isOpen.prod isOpen_univ
  have r := (smooth z).comp h.reg (mapsTo_univ ..)
  refine ⟨op, r, ?_, ?_⟩
  · exact fun hx => (rv.holdLeft hx.1).regAt Filter.univ_mem
  intro t x hx
  have g := h.reg.regAt (op.mem_nhds hx)
  change dirDerivWithin univ _ (fun y => wedge z (uncurry q y)) (t, x) = 0
  rw [((smooth z).regAt Filter.univ_mem).cdr.dirDerivWithin_after g.cdr,
    h.transported _ hx.1 _, dirDerivWithin_zero_dir]

theorem norm_covectors {t} (ht : t ∈ I) (x) :
    ‖covectors (q t) x‖ ≤ C ^ 3 := by
  let z := q t x
  have j := h.jet t ht x
  have k : JetBound (closedBall 0 C⁻¹) (fun _ => z) (t, x) C :=
    (JetBound.const _).mono j.norm
  have e : JetBound (closedBall 0 C⁻¹) (wedge z ∘ uncurry q) (t, x) (C*C) := by
    simpa only [max_self] using! (k.fst.smul j.snd).sub (j.fst.smul k.snd)
  have p := one_pos.trans_le h.large
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i l => ?_
  rw [covectors, jacobianWithin_apply]
  apply (norm_le_pi_norm _ _).trans
  exact (congrArg norm (e.reg.dirDerivWithin_right _)).le.trans <|
    (e.dirDerivWithin_ball (inv_pos.mpr p) (0, asymptoticUnitVec l)).norm.trans (by
      simp [asymptoticUnitVec, Pi.norm_single, Prod.norm_def, pow_succ])

variable (rv : RegularOn (uncurry v) (I ×ˢ univ))
  {a b} {y : 𝓡 → AsymptoticVector3} (hy : CTraj v y (uIcc a b)) (s : uIcc a b ⊆ I)
include rv hy s

theorem det (div : ∀ t ∈ I, ∀ x, cdiv univ (v t) x = 0) :
    (covectors (q b) (y b)).det = (covectors (q a) (y a)).det := by
  unfold covectors
  rewrite [h.along hy s]
  have d := Lyap.determinant (h.gauge rv (q a (y a))) hy (fun _ ht => ⟨s ht, trivial⟩)
    (fun _ ht => div _ (s ht) _)
  exact d

theorem pair {d} (hd : CTraj (clin v y) d (uIcc a b)) :
    covectors (q b) (y b) *ᵥ d b = covectors (q a) (y a) *ᵥ d a := by
  unfold covectors
  rewrite [h.along hy s]
  have g := h.gauge rv (q a (y a))
  exact g.invariant hy (fun _ ht => ⟨s ht, trivial⟩) hd

theorem strong {d} (hd : CTraj (clin v y) d (uIcc a b))
    (det : (covectors (q b) (y b)).det = 1) :
    ‖d b‖ ≤ C^9 * ‖d a‖ := by
  rw [show 9 = 3 * 3 by rfl, pow_mul]
  exact Lyap.cost_via_det (congrArg norm (h.pair rv hy s hd)).le
    (h.norm_covectors (s left_mem_uIcc) _) (h.norm_covectors (s right_mem_uIcc) _) det

end Ribbon

namespace Route

variable [Params] {L : Timeline}
open Function

theorem spot {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (h : RegularOn (uncurry v) (span L ×ˢ univ))
    {t} (ht : t ∈ span L) {x} : RegularAt (v t) x :=
  (h.holdLeft ht).regAt Filter.univ_mem

omit [Params] in
theorem split (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (f : 𝓡 → Raw) (t) :
    current H f t = fun x => H t x + (f t).b x := by
  funext
  rw [current, Raw.vel, one_smul]

variable {H q w r K} (R : Route L H q w r K)
  {f β} (m : Mild L f K β) {y : 𝓡 → AsymptoticVector3}
variable {C T} (cmd : Command (span L) H)
  (s : Scene (span L) H (fun _ => 1) (fun _ => 0) C T f)
  [NearlyInternal.ColKernelTheory]
include cmd s

theorem reg : RegularOn (uncurry (current H f)) (span L ×ˢ univ) :=
  s.reg_vel cmd.reg (RegularOn.const _)

omit cmd in
theorem spot_b {t} (ht : t ∈ span L) {x} : RegularAt (f t).b x :=
  spot (v := fun t => (f t).b) s.reg_b ht

theorem divergence (t) (ht : t ∈ span L) (x) :
    cdiv univ (current H f t) x = 0  :=
  (Raw.velocity_div (s.reg.holdLeft ht) (s.confined t ht) (spot cmd.reg ht) 1).trans (cmd.div t ht x)

theorem spin {I} (p : Ride L H f y I) :
    CTraj (clin (current H f) y) (fun t => (f t).ω (y t)) I where
  ni := s.reg.fst.ni.comp (NearlyInternalOn.id.prod p.traj.ni) (fun _ ht => ⟨p.sub ht, trivial⟩)
  deriv t ht := by
    have a := s.reg.fst.regAt (x := (t, y t))
      ((s.isOpen.prod isOpen_univ).mem_nhds ⟨p.sub ht, trivial⟩)
    have d := Material.vort_iff (W := fun z => (f z).ω)
      (spot (reg cmd s) (p.sub ht)) a (s.div t (p.sub ht) _) (RegularAt.const 0)
    rw [Material.rateTwo, divergence cmd s t (p.sub ht), zero_smul, add_zero, ccurl_const,
      sub_eq_zero] at d
    rw [clin_eq_dirDerivWithin, ← d.mp ?_]
    · have g := (a.cdat _).along (hasDerivWithinAt_timeGraph (p.traj.deriv t ht))
      exact g
    · simpa only [mul_zero, zero_smul] using! (s.shader t (p.sub ht)).vort (y t)

theorem gap {t} (ht : t ∈ span L) (x) :
    jacobianWithin univ (current H f t) x - jacobianWithin univ
      (H t) x = jacobianWithin univ (f t).b x := by
  rw [show current H f t = H t + (f t).b from split ..,
    jacobianWithin_add (spot cmd.reg ht).diff (spot_b s ht).diff, add_sub_cancel_left]

include R m
variable [FarApart] {a b : 𝓡} {d : 𝓡 → AsymptoticVector3}

theorem cheap (p : Ride L H f y (uIcc a b))
    (low : ∀ t ∈ uIcc a b, ‖jacobianWithin univ (f t).b (y t)‖ ≤ β)
    (hd : CTraj (clin (current H f) y) d (uIcc a b)) :
    ‖d b‖ ≤ budget * ‖d a‖ :=
  R.variation m ⟨p, hd, fun t ht => by
    rw [gap cmd s (p.sub ht)]; exact low t ht⟩

/-- Vacuum propagates by bootstrapping stability. -/
theorem no_birth (p : Ride L H f y (uIcc a b))
    (h : (f a).ω (y a) = 0) : (f b).ω (y b) = 0 := by
  obtain ⟨ε, e, w⟩ := m.vacuum
  have d := spin cmd s p
  have low t (ht : t ∈ uIcc a b) (small : ∀ z ∈ uIcc a t, ‖(f z).ω (y z)‖ ≤ ε) :
      ‖(f t).ω (y t)‖ ≤ 0 := by
    have sub := uIcc_subset_uIcc_left ht
    have k := R.cheap m cmd s (p.on sub) (fun z hz =>
      w _ (p.sub (sub hz)) _ (p.maps (sub hz)) (small z hz)) (d.mono sub)
    rwa [h, norm_zero, mul_zero] at k
  have little := d.ni.bootstrap (by rw [h, norm_zero]; exact e.le)
    (fun t ht small => (low t ht small).trans_lt e)
  exact norm_le_zero_iff.mp (low b right_mem_uIcc (fun z hz => (little z hz).le))

variable {tag} (g : Ribbon (span L) (current H f) gear tag)
include g

variable (mark : Marked (f L.stop) (tag L.stop))
include mark

theorem spot_mark (t) (ht : t ∈ span L) (x) :
    ((f t).ω x ≠ 0 → (tag t x).1 = 1) ∧
    (covectors (tag t) x).det = (tag t x).1 ^ 6 := by
  rcases lt_or_ge 1 ‖x‖ with hx | hx
  · refine ⟨fun h => (h (s.omega_zero ht hx)).elim, ?_⟩
    have z : jacobianWithin univ (fun _ => (0 : AsymptoticVector3)) x = 0 := by
      ext i j
      rw [jacobianWithin_apply, dirDerivWithin_const]
      rfl
    simp [covectors, g.vanishes ht hx, z]
  have conn : (span L).OrdConnected := ordConnected_thicken ordConnected_Icc
  obtain ⟨y, p, rfl⟩ := R.exists_ride m (reg cmd s).ni
    (conn.uIcc_subset ht (Icc_subset_stage L.stop_mem)) (hx.trans (by tfast))
  rw [← g.det (reg cmd s) p.traj p.sub (divergence cmd s),
    ← g.along p.traj p.sub]
  rw [uIcc_comm] at p
  exact ⟨fun h => mark.on_vort _ (mt (R.no_birth m cmd s p) h), mark.det _⟩

theorem marks (t) (ht : t ∈ span L) : Marked (f t) (tag t) :=
  let M := R.spot_mark m cmd s g mark t ht
  ⟨fun x => (M x).1, fun x => (M x).2⟩

theorem layer (p : Ride L H f y (uIcc a b))
    (hd : CTraj (clin (current H f) y) d (uIcc a b)) :
    ‖d b‖ ≤ budget * ‖d a‖ := by
  have mk := R.marks m cmd s g mark
  by_cases high : (tag b (y b)).1 = 1
  · have det := (mk _ (p.sub right_mem_uIcc)).det (y b)
    rw [high, one_pow] at det
    exact (g.strong (reg cmd s) p.traj p.sub hd det).trans
      (mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _))
  obtain ⟨ε, e, w⟩ := m.vacuum
  refine R.cheap m cmd s p (fun t ht => w _ (p.sub ht) _ (p.maps ht) ?_) hd
  have j := p.on (uIcc_subset_uIcc_right ht)
  rw [g.along j.traj j.sub] at high
  rw [not_not.mp (mt ((mk t (p.sub ht)).on_vort _) high), norm_zero]
  exact e.le

end Route

namespace Route

/-- Conclusion in the stability criterion. We also record accuracy
in the last step for shuttle control. -/
public structure Stable [Params] (L : Timeline) (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (q : Hyper ℕ → 𝓡 → AsymptoticVector3 → AsymptoticVector3) (r K β : ℝ)
    (f : 𝓡 → Raw) (tag : 𝓡 → Tag) : Prop where
  room : Room (fun t => (f t).vel (H t) 1) H (stage L.start L.stop) workspace r budget
  marks : ∀ t ∈ stage L.start L.stop, Marked (f t) (tag t)
  endgame : ∀ i, i+1 = L.n → ∀ y,
    CTraj (fun t => (f t).vel (H t) 1) y L.span → ‖y L.start‖ ≤ workspace →
    max 1 ‖y (L.t i)‖ = max 1 ‖y L.start‖ ∧
    ‖y L.stop - q i (L.t i) (y (L.t i))‖ ≤ K * β * ‖L.dur i‖

/-- Ambient stability criterion, on the base (zero strength) layer. -/
public theorem stable [Params] [FarApart] [NearlyInternal.ColKernelTheory]
    {L H q w r K} (R : Route L H q w r K) {f β} (m : Mild L f K β)
    (cmd : Command (stage L.start L.stop) H)
    {C T} (s : Scene (stage L.start L.stop) H (fun _ => 1) (fun _ => 0) C T f)
    {tag} (g : Ribbon (stage L.start L.stop) (fun t => (f t).vel (H t) 1) gear tag)
    (mark : Marked (f L.stop) (tag L.stop)) :
    Stable L H q r K β f tag := by
  refine ⟨?_, R.marks m cmd s g mark, fun _ hi _ => R.endgame m hi⟩
  change Room (current H f) H (span L) workspace r budget
  refine Room.of_bound R.upper (Real.exp_pos _).le (RegOn.toNIDiff (reg cmd s) isOpen_univ)
    (RegOn.toNIDiff cmd.reg isOpen_univ) (fun _ _ _ i hy hx => R.radius m (R.ride m i hy hx)) ?_
  intro a b y i hy hx G d e hd
  have p := R.ride m i hy hx
  rcases e with rfl | e
  · exact R.layer m cmd s g mark p hd
  · rw [e] at hd
    refine R.variation m ⟨p, hd, fun _ _ => ?_⟩
    rw [sub_self, norm_zero]
    exact m.nonneg

end Route

end HarmonicTransfer.HyperfiniteJoining

end

end OAI.MathematicalPhysics.NavierStokes
