module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Flags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Genus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Order

/-!
# On measuring orders and products
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

open Common Filter

open LineBundle CategoryTheory

variable {K : Type} {m n : ℕ}

section Algebra

variable [Field K] [Algebra ℚ K] [IsAlgClosed K]

lemma degree_V (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosed K] (n : ℕ) :
    (L K ^ n).degree = 2 * n := by
  rw [degree_pow, (tuned.rig K).degree, mul_comm]

lemma finrank_V (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n) :
    Module.finrank K (V K n) = 2 * n := by
  suffices (Module.finrank K (V K n) : ℤ) = 2 * n by exact_mod_cast this
  rw [finrank_large, degree_V, (E K).genus_eq_one]
  · simp
  rw [(E K).genus_eq_one, degree_V]
  omega

omit [IsAlgClosed K] in
lemma mult_pts (m : ℕ) (x : T K) : (mult K m).onPts K x = m • x := by
  rfl

lemma degree_mult (m : ℕ) : (mult K m).curveDegree = m^2 := by
  have h := (zoomIso K m).degree_eq
  rw [degree_pull, degree_V, degree_V] at h
  omega

lemma ram_mult (hm : 0 < m) (x : T K) : (mult K m).ramification x = 1 := by
  obtain ⟨s, hs, e⟩ := (mult K m).fiber_formula (by rw [degree_mult]; positivity) (m • x)
  simp only [mult_pts] at hs
  have card : s.card = m^2 := by
    let e : s ≃ {y : T K // m • y = m • x} := Equiv.subtypeEquivRight hs
    simpa [card_fiber _ hm] using Nat.card_congr e
  have small (y : T K) : (mult K m).ramification y ≠ ⊤ :=
    (mult K m).ramification_ne_top (by rw [degree_mult]; positivity) y
  let r (y : T K) := ((mult K m).ramification y).toNat
  have cast (y : T K) : (r y : ℕ∞) = _ := _root_.ENat.natCast_toNat (small y)
  have he : ∑ _ ∈ s, 1 = ∑ y ∈ s, r y := by
    rw [← _root_.ENat.natCast_inj, Nat.cast_sum, Nat.cast_sum]
    simp_rw [cast]
    rw [e, degree_mult, Nat.cast_one]
    simp [card]
  have low (y) : 1 ≤ r y := by
    suffices ((1:ℕ) : ℕ∞) ≤ r y by exact_mod_cast this
    rw [cast, Nat.cast_one]
    exact Order.one_le_iff_pos.mpr ((mult K m).ramification_pos _)
  rw [← cast, ← (Finset.sum_eq_sum_iff_of_le (fun y _ => low y)).mp he x ((hs x).mpr rfl)]
  rfl

lemma order_zoom (hm : 0 < m) (s : V K 1) (x : T K) :
    (zoom m s).order x = s.order (m • x) := by
  rw [zoom, Iso.order_sections, Section.order_pull, mult_pts, ram_mult hm, mul_one]

omit [IsAlgClosed K] in
lemma translate_pts (x y : T K) : ((E K).translate x).onPts K y = y+x := by
  simp [GS.translate_onPts]

lemma ram_translate (x y : T K) : ((E K).translate x).ramification y = 1 := by
  have e := ((E K).translate x).ramification_comp ((E K).translate (-x)) y
  rw [← GS.translate_add, add_neg_cancel, GS.translate_zero] at e
  have r : Sch.NatHom.ramification (𝟙 (E K).space) y = 1 := by
    simpa [mult] using! ram_mult Nat.one_pos y
  rw [r] at e
  have low (x y : T K) : 1 ≤ ((E K).translate x).ramification y :=
    Order.one_le_iff_pos.mpr (((E K).translate x).ramification_pos y)
  refine le_antisymm ?_ (low _ _)
  rw [e]
  exact le_mul_of_one_le_right' (low ..)

lemma order_shift {x : T K} (e : Shift n x) (s : V K n) (y : T K) :
    (shift e s).order y = s.order (y+x) := by
  rw [shift, Iso.order_sections, Section.order_pull, translate_pts, ram_translate, mul_one]

def shiftEquiv {x : T K} (e : Shift n x) : V K n ≃ₗ[K] V K n :=
  LinearEquiv.ofBijective (e.sections.toLinearMap.comp (pullSection _ _)) (by
    suffices Function.Injective (e.sections.toLinearMap.comp (pullSection _ _)) from
      ⟨this, LinearMap.surjective_of_injective this⟩
    rw [injective_iff_map_eq_zero]
    intro s (hs : shift e s = 0)
    rw [← Section.order_eq_top _ (x+x), ← order_shift e, hs]
    simp)

lemma shiftEquiv_apply {x : T K} (e : Shift n x) (s : V K n) :
    shiftEquiv e s = shift e s := rfl

lemma theta_ne : θ K ≠ 0 := by
  rw [Ne, ← Section.order_eq_top _ (0 : T K), (tuned.rig K).theta]
  decide

lemma order_theta_zero : (θ K).order (0 : T K) = 2 :=
  (tuned.rig K).theta

lemma order_theta {x : T K} (hx : x ≠ 0) : (θ K).order x = 0 := by
  have h : (θ K).Realizes (fun _ : Unit => (0 : T K)) (fun _ => 2) :=
    Section.realizes_of_le theta_ne (Function.injective_of_subsingleton _)
      (by simp [degree_V]) (fun _ => by rw [order_theta_zero]; simp)
  exact h.out _ (by rintro ⟨_, rfl⟩; exact hx rfl)

lemma proportional {s t : V K n} (hs : s ≠ 0)
    (h : ∀ x : T K, s.order x ≤ t.order x) : ∃ c : K, c • s = t := by
  let e := (Iso.rid ((L K)^n)).symm
  obtain ⟨u, hu⟩ := s.divides (e.sections s) (fun _ => by rw [Iso.order_sections])
  obtain ⟨v, hv⟩ := s.divides (e.sections t)
    (fun x => by rw [Iso.order_sections]; exact h x)
  have hne : u ≠ 0 := by
    intro h0
    apply hs
    exact e.sections.injective (by rw [hu, map_zero, Section.mul_eq_zero]; exact Or.inr h0)
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' u hne).mp finrank_one v
  refine ⟨c, e.sections.injective ?_⟩
  rw [map_smul, hu, hv]
  exact (map_smul (Section.mulLinear s) c u).symm

end Algebra

variable {d : ℕ} {I : Type} {w : I → ℕ}

/-! ## Aligned products -/

section Products

variable [Field K] [Algebra ℚ K] {A : Type} [CommRing A] {f : K →+* A}

lemma order_gmul' (s : V K m) (t : V K n) (h : m+n=d) (x : T K) :
    (s.gmul' t h).order x = s.order x + t.order x := by
  rw [Section.gmul', Section.order_regrade, Section.order_gmul]

lemma order_gpow (s : V K m) (n : ℕ) (x : T K) :
    (s.gpow n).order x = n * s.order x := by
  rw [Section.gpow, Iso.order_sections, Section.order_pow]

def gpow' (s : V K m) (n : ℕ) (h : m*n=d) : V K d :=
  (s.gpow n).regrade h

lemma order_gpow' (s : V K m) (n : ℕ) (h : m*n=d) (x : T K) :
    (gpow' s n h).order x = n * s.order x := by
  rw [gpow', Section.order_regrade, order_gpow]

@[simp] lemma read_gpow' (u : (L K).Total f) (s : V K m) (n : ℕ) (h : m*n=d) :
    u.read (gpow' s n h) = u.read s ^ n := by
  rw [gpow', Total.read_regrade, Total.read_gpow]

lemma prod_aux (J : Finset I) (s : ∀ i, V K (w i)) (h : ∑ i ∈ J, w i = d) :
    ∃ t : V K d,
      (∀ x, t.order x = ∑ i ∈ J, (s i).order x) ∧
      ∀ {A : Type} [CommRing A] {f : K →+* A} (u : (L K).Total f),
        u.read t = ∏ i ∈ J, u.read (s i) := by
  classical
  induction J using Finset.induction_on generalizing d with
  | empty =>
      rw [Finset.sum_empty] at h
      subst d
      exact ⟨.one, fun x => by rw [Finset.sum_empty]; exact Section.order_one x,
        fun u => by rw [Finset.prod_empty]; exact u.read_one⟩
  | @insert i J hi ih =>
      obtain ⟨t, ho, hr⟩ := ih rfl
      rw [Finset.sum_insert hi] at h
      refine ⟨(s i).gmul' t h,
        fun x => by rw [order_gmul', ho, Finset.sum_insert hi],
        fun u => by rw [Total.read_gmul', hr, Finset.prod_insert hi]⟩

def gprod (J : Finset I) (s : ∀ i, V K (w i)) (h : ∑ i ∈ J, w i = d) : V K d :=
  (prod_aux J s h).choose

lemma order_gprod (J : Finset I) (s : ∀ i, V K (w i)) (h : ∑ i ∈ J, w i = d) (x : T K) :
    (gprod J s h).order x = ∑ i ∈ J, (s i).order x :=
  (prod_aux J s h).choose_spec.1 x

@[simp] lemma read_gprod (u : (L K).Total f)
    (J : Finset I) (s : ∀ i, V K (w i)) (h : ∑ i ∈ J, w i = d) :
    u.read (gprod J s h) = ∏ i ∈ J, u.read (s i) :=
  (prod_aux J s h).choose_spec.2 u

end Products

/-! ## Tape -/

variable [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]

lemma slip (x : T K) :
    ∃ (u : (L K).Total (algebraMap K K)) (r : ℝ), u.point = x ∧ 0 < r ∧
      ∀ {n} (s : V K n), sz s x = ‖u.read s‖ * r^n := by
  let u : (L K).Total (algebraMap K K) := ⟨x, Classical.ofNonempty⟩
  obtain ⟨r, hr, h⟩ := (tuned.tight K).receipt u
  exact ⟨u, r, rfl, hr, h⟩

lemma sz_nonneg (s : V K n) (x : T K) : 0 ≤ sz s x := by
  obtain ⟨u,r,-,hr,h⟩ := slip x
  rw [h]
  positivity

lemma sz_eq_zero (s : V K n) (x : T K) : sz s x = 0 ↔ s.app x = 0 := by
  obtain ⟨u,r,rfl,hr,h⟩ := slip x
  rw [h, mul_eq_zero, or_iff_left (by positivity), norm_eq_zero]
  exact (u.pow n).frame.coord.map_eq_zero_iff

lemma sz_pos (s : V K n) (x : T K) : 0 < sz s x ↔ s.order x = 0 := by
  rw [(sz_nonneg s x).lt_iff_ne', Ne, sz_eq_zero, Section.order_eq_zero]

@[simp] lemma sz_zero (x : T K) : sz (0 : V K n) x = 0 :=
  (sz_eq_zero _ _).mpr rfl

lemma sz_add_le (s t : V K n) (x : T K) : sz (s+t) x ≤ sz s x + sz t x := by
  obtain ⟨u,r,-,hr,h⟩ := slip x
  rw [h,h,h, map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le ..) (by positivity)

lemma sz_add_max [IsUltrametricDist K] (s t : V K n) (x : T K) :
    sz (s+t) x ≤ max (sz s x) (sz t x) := by
  obtain ⟨u,r,-,hr,h⟩ := slip x
  rw [h,h,h, map_add, ← max_mul_of_nonneg _ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max ..) (by positivity)

lemma sz_sum_le (J : Finset I) (s : I → V K n) (x : T K) :
    sz (∑ i ∈ J, s i) x ≤ ∑ i ∈ J, sz (s i) x := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sz_add_le ..).trans (add_le_add le_rfl ih)

@[simp] lemma sz_neg (s : V K n) (x : T K) : sz (-s) x = sz s x := by
  obtain ⟨u,r,-,hr,h⟩ := slip x
  rw [h,h, map_neg, norm_neg]

lemma sz_sub_le (s t : V K n) (x : T K) : sz (s-t) x ≤ sz s x + sz t x := by
  simpa [sub_eq_add_neg] using sz_add_le s (-t) x

lemma sz_smul (c : K) (s : V K n) (x : T K) : sz (c • s) x = ‖c‖ * sz s x := by
  obtain ⟨u,r,-,hr,h⟩ := slip x
  rw [h,h, Total.read_smul, norm_mul, mul_assoc]; rfl

omit [Venue K] in
lemma sz_regrade (s : V K n) (h : n=d) (x : T K) :
    sz (s.regrade h) x = sz s x := by subst d; rw [Section.regrade_rfl]

lemma sz_gmul (s : V K m) (t : V K n) (x : T K) :
    sz (s.gmul t) x = sz s x * sz t x := by
  obtain ⟨u,r,-,hr,h⟩ := slip x
  rw [h,h,h, Total.read_gmul, norm_mul, pow_add]
  ring

lemma sz_gmul' (s : V K m) (t : V K n) (h : m+n=d) (x : T K) :
    sz (s.gmul' t h) x = sz s x * sz t x := by
  rw [Section.gmul', sz_regrade, sz_gmul]

lemma sz_gpow (s : V K m) (n : ℕ) (x : T K) :
    sz (s.gpow n) x = sz s x ^ n := by
  obtain ⟨u,r,-,hr,h⟩ := slip x
  rw [h,h, Total.read_gpow, norm_pow, pow_mul, mul_pow]

lemma sz_gpow' (s : V K m) (n : ℕ) (h : m*n=d) (x : T K) :
    sz (gpow' s n h) x = sz s x ^ n := by
  rw [gpow', sz_regrade, sz_gpow]

lemma sz_gprod (J : Finset I) (s : ∀ i, V K (w i)) (h : ∑ i ∈ J, w i = d) (x : T K) :
    sz (gprod J s h) x = ∏ i ∈ J, sz (s i) x := by
  obtain ⟨u,r,-,hr,e⟩ := slip x
  simp_rw [e]
  rw [read_gprod, norm_prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]

lemma g_nonneg (x : T K) : 0 ≤ g x := sz_nonneg ..

lemma stamp_nonneg (x : T K) : 0 ≤ stamp x := sz_nonneg ..

@[simp] lemma stamp_zero : stamp (0 : T K) = 1 := (tuned.tight K).one

lemma sz_sigma_pow (n : ℕ) (x : T K) : sz ((σ K).pow n) x = stamp x ^ n := by
  obtain ⟨u,r,-,hr,e⟩ := slip x
  rw [stamp,e,e, Total.read_pow, Total.read_pow, norm_pow, pow_one, pow_one, mul_pow]

@[simp] lemma g_zero : g (0 : T K) = 0 := by
  rw [g, sz_eq_zero, ← Section.one_le_order_iff, order_theta_zero]
  decide

lemma g_pos (x : T K) : 0 < g x ↔ x ≠ 0 :=
  ⟨by rintro h rfl; simp at h, fun h => (sz_pos ..).mpr (order_theta h)⟩

lemma stamp_pos (x : T K) (h : IsOfFinAddOrder x) : 0 < stamp x := by
  rw [stamp, sz_pos, Section.order_pow, Nat.cast_one, one_mul, Section.order_eq_zero]
  exact (tuned.rig K).safe x h

/-- Supremum on geometric points. -/
def loud (s : V K n) : ℝ := ⨆ x, sz s x

lemma bddAbove_sz (s : V K n) : BddAbove (Set.range (sz s)) := by
  obtain ⟨C,h⟩ := (tuned.tight K).bounded s
  exact ⟨C, by rintro _ ⟨x,rfl⟩; exact h x⟩

lemma sz_le_loud (s : V K n) (x : T K) : sz s x ≤ loud s :=
  le_ciSup (bddAbove_sz s) x

lemma loud_bound (s : V K n) : Bnd s (loud s) := sz_le_loud s

lemma loud_le {s : V K n} {C} : loud s ≤ C ↔ Bnd s C := ciSup_le_iff (bddAbove_sz s)

lemma loud_nonneg (s : V K n) : 0 ≤ loud s :=
  (sz_nonneg s 0).trans (sz_le_loud ..)

@[simp] lemma loud_zero : loud (0 : V K n) = 0 :=
  le_antisymm (loud_le.mpr fun _ => (sz_zero _).le) (loud_nonneg _)

lemma loud_pos {s : V K n} : 0 < loud s ↔ s ≠ 0 := by
  constructor
  · rintro h rfl; simp at h
  intro h
  obtain ⟨x, hx⟩ := Section.exists_nonzero h
  refine lt_of_lt_of_le ?_ (sz_le_loud s x)
  rw [sz_pos, Section.order_eq_zero]; exact hx

lemma loud_add_le (s t : V K n) : loud (s+t) ≤ loud s + loud t :=
  loud_le.mpr fun _ => (sz_add_le ..).trans (add_le_add (sz_le_loud ..) (sz_le_loud ..))

lemma loud_smul (c : K) (s : V K n) : loud (c • s) = ‖c‖ * loud s := by
  rw [loud, loud, Real.mul_iSup_of_nonneg (norm_nonneg _)]
  simp_rw [sz_smul]

@[simp] lemma loud_neg (s : V K n) : loud (-s) = loud s := by simp [loud]

lemma loud_shift {x : T K} {e : Shift n x} (he : Same e) (s : V K n) :
    loud (shift e s) = loud s := by
  apply le_antisymm
  · exact loud_le.mpr fun _ => (he ..).trans_le (sz_le_loud ..)
  refine loud_le.mpr fun y => ?_
  simpa [he s] using sz_le_loud (shift e s) (y-x)

namespace Bud

variable (D : Bud K)

open PowerSeries in
lemma order_read (s : V K n) :
    (D.frame.read s).val.order = s.order (0 : T K) := by
  let f : DiskSeries K D.r →ₐ[K] K⟦X⟧ := DiskSeries.val
  have e : f.toRingHom.comp (algebraMap K _) = algebraMap K _ := RingHom.ext f.commutes
  let u := (L K).mapTotal f.toRingHom e D.frame
  have cent : (E K).space.center u.point = (0 : T K) := by
    rw [← D.put_zero, ← D.eval 0 (by simp), Sch.center]
    change (E K).space.map _ _ ((E K).space.map f.toRingHom e _) = _
    rw [Sch.map_map]
    have h0 : ‖(0:K)‖ < D.r := lt_of_le_of_lt (by simp) D.wide
    exact (E K).space.map_congr (RingHom.ext fun a => (DiskSeries.eval_at_zero a h0).symm) _
  have fact {n} (v : V K n) :
      (D.frame.read v).val.order =
        v.order (0 : T K) * (E K).space.arcOrder u.point := by
    change (f.toRingHom _).order = _
    rw [← D.frame.map_read _ e]
    have := (E K).space.smooth_dim_curve
    exact v.order_arc _ cent (u.pow n).frame
  have t := fact (τ K)
  rw [(tuned.rig K).tau, one_mul, D.tau, map_mul, map_smul, DiskSeries.val_X,
      Algebra.smul_def, order_mul, order_mul, order_X] at t

  have u0 : D.u.val.order = 0 := by simp [order_eq, D.lead]
  have c0 : ((algebraMap K K⟦X⟧) D.δ).order = 0 := by simp [order_eq, D.ne]
  rw [c0, zero_add, u0, add_zero] at t
  rw [fact, ← t, mul_one]

private lemma eval_aux (t : K) (ht : ‖t‖ ≤ 1) :
    0 < stamp (D.put t) ∧
      ∀ {n} (s : V K n),
        sz s (D.put t) = ‖DiskSeries.eval t (ht.trans_lt D.wide) (D.frame.read s)‖ *
          stamp (D.put t)^n := by
  let f := DiskSeries.eval t (ht.trans_lt D.wide)
  have e : f.toRingHom.comp (algebraMap K _) = algebraMap K _ := RingHom.ext f.commutes
  obtain ⟨r, hr, H⟩ := (tuned.tight K).receipt ((L K).mapTotal f.toRingHom e D.frame)
  have ept : ((L K).mapTotal f.toRingHom e D.frame).point = D.put t := D.eval t ht
  simp_rw [ept, Total.map_read] at H
  have a : stamp (D.put t) = r := by
    rw [stamp, H, Total.read_pow, D.sigma, one_pow, map_one, norm_one, one_mul, pow_one]
  rw [a]
  exact ⟨hr, H⟩

lemma stamp_put (t : K) (ht : ‖t‖ ≤ 1) : 0 < stamp (D.put t) :=
  (D.eval_aux t ht).1

lemma sz_put (t : K) (ht : ‖t‖ ≤ 1) (s : V K n) :
    sz s (D.put t) = ‖DiskSeries.eval t (ht.trans_lt D.wide) (D.frame.read s)‖ *
      stamp (D.put t)^n :=
  (D.eval_aux t ht).2 s

lemma g_put (t : K) (ht : ‖t‖ ≤ 1) :
    g (D.put t) = (‖D.δ‖ * ‖t‖)^2 * stamp (D.put t) := by
  rw [g, D.sz_put _ ht, D.theta, map_pow, map_smul, DiskSeries.eval_X,
    norm_pow, norm_smul, pow_one]

lemma tau_put (t : K) (ht : ‖t‖ ≤ 1) :
    sz (τ K) (D.put t) =
      ‖D.δ‖ * ‖t‖ * ‖DiskSeries.eval t (ht.trans_lt D.wide) D.u‖ * stamp (D.put t)^2 := by
  rw [D.sz_put _ ht, D.tau, map_mul, map_smul, DiskSeries.eval_X, norm_mul, norm_smul]

end Bud

/-! ## Bound API -/

variable {a b : ℝ} {D : Bud K} {M : Dyad}

omit [Venue K] in
lemma Cap.mono (h : Cap K a) (le : a ≤ b) : Cap K b :=
  ⟨h.one_le.trans le, fun x => (h.high x).trans le, fun x => (h.stamp_le x).trans le,
    fun x => (h.tau x).trans le, fun x =>
      (inv_anti₀ (lt_of_lt_of_le zero_lt_one h.one_le) le).trans (h.low x)⟩

lemma Bud.Cold.mono {x} (h : D.Cold a x) (le : a ≤ b) : D.Cold b x :=
  (show _ ≤ _ from h).trans (mul_le_mul_of_nonneg_right le (g_nonneg _))

lemma Bud.Grows.mono (h : D.Grows a) (le : a ≤ b) : D.Grows b := by
  have ia := inv_anti₀ (lt_trans zero_lt_one h.one_lt) le
  exact ⟨h.one_lt.trans_le le, h.small, fun i => (h.coeff i).trans le,
    ia.trans h.lead_low, fun t ht => ia.trans (h.unit t ht),
    fun x hx => h.cover x (fun e => hx (e.mono le))⟩

lemma Bud.Disc.mono (h : D.Disc M a) (le : a ≤ b) : D.Disc M b := by
  have ia := inv_anti₀ (lt_trans zero_lt_one h.one_lt) le
  exact ⟨h.toGrows.mono le, h.cap.mono le, h.extra.imp_right (fun v => v.trans le),
    fun t ht => ⟨ia.trans (h.shell t ht).1, (h.shell t ht).2.trans le⟩,
    fun t ht => (h.edge t ht).mono le, fun t ht x hx he => (h.apart t ht x hx he).mono le,
    fun t ht x hx => ia.trans (h.half t ht x hx)⟩

lemma Bud.Cold.pos {x} (h : D.Cold b x) : 0 < g x :=
  (g_nonneg x).lt_of_ne' (by
    intro e
    have hh : 0 < ‖D.δ‖^2 := pow_pos (norm_pos_iff.mpr D.ne) _
    have hh' : ‖D.δ‖^2 ≤ b * g x := h
    rw [e, mul_zero] at hh'
    exact hh'.not_gt hh)

namespace Grid

variable (R : Grid M K I)

lemma far_edge (h : D.Disc M b) (i : I) (t : K) (ht : ‖t‖ = 1) :
    R.Far D b (D.put t + R.p i) := by
  intro j
  by_cases e : i = j
  · rw [e, add_sub_cancel_right]
    exact h.edge t ht
  rw [add_sub_assoc]
  exact h.apart t ht.le _ (R.kill_sub i j) (sub_ne_zero.mpr (R.inj.ne e))

lemma cloud_nonneg [Fintype I] (w : I → ℕ) (x : T K) : 0 ≤ R.cloud w x :=
  Finset.prod_nonneg fun _ _ => pow_nonneg (g_nonneg _) _

lemma Far.pos [Fintype I] {R : Grid M K I} {x} (h : R.Far D b x) (w : I → ℕ) :
    0 < R.cloud w x :=
  Finset.prod_pos fun i _ => pow_pos (h i).pos _

lemma same (i : I) (hn : M.m^2 ∣ n) : ∃ e : Shift n (R.p i), Same e := by
  apply (tuned.tight K).shift
  obtain ⟨k, rfl⟩ := hn
  rw [mul_comm _ k, mul_smul, mul_smul, R.kill, smul_zero, smul_zero]

lemma same_neg (i : I) (hn : M.m^2 ∣ n) : ∃ e : Shift n (-R.p i), Same e := by
  apply (tuned.tight K).shift
  obtain ⟨k, rfl⟩ := hn
  rw [smul_neg, mul_comm _ k, mul_smul, mul_smul, R.kill, smul_zero, smul_zero, neg_zero]

end Grid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
