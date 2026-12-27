module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cauchy

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Genus

/-!
# Principal parts interpolation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Pad

open Common LineBundle Finset
open scoped PowerSeries

variable {K : Type} [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]
variable {M : Dyad} {I : Type}
variable (D : Bud K) (R : Grid M K I)
variable {b : ℝ} {S : ℕ}

def arm (S : ℕ) (i : I) : Work M K S ≃ₗ[K] Work M K S :=
  shiftEquiv (R.same i (dvd_mul_right _ S)).choose

lemma arm_sz (i : I) (s : Work M K S) (x : T K) :
    sz (arm R S i s) x = sz s (x + R.p i) :=
  (R.same i (dvd_mul_right _ S)).choose_spec s x

lemma arm_order (i : I) (s : Work M K S) (x : T K) :
    (arm R S i s).order x = s.order (x + R.p i) :=
  order_shift _ s x

/-- Expansion at the grid point after translation to zero. -/
def voice (i : I) : Work M K S →ₗ[K] DiskSeries K D.r where
  toFun s := D.frame.read (arm R S i s)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' c s := by
    rw [map_smul, Total.read_smul, RingHom.id_apply]
    exact (Algebra.smul_def ..).symm

/-- Reading at coefficient k. -/
def note (i : I) (k : ℕ) : Work M K S →ₗ[K] K :=
  PowerSeries.coeff k ∘ₗ DiskSeries.val.toLinearMap ∘ₗ voice D R i

lemma order_iff (i : I) (s : Work M K S) (n : ℕ) :
    (n:ℕ∞) ≤ s.order (R.p i) ↔ ∀ k, k < n → note D R i k s = 0 := by
  rw [← zero_add (R.p i), ← arm_order, ← D.order_read]
  exact ⟨fun h k hk ↦
    (PowerSeries.order_eq.mp rfl).2 k (lt_of_lt_of_le (by exact_mod_cast hk) h),
    PowerSeries.nat_le_order _ _⟩

variable {D R}

lemma voice_compare (h : D.Disc M b) (R : Grid M K I)
    (i : I) (s : Work M K S) (t : K) (ht : ‖t‖ ≤ 1) :
    ‖DiskSeries.eval t (ht.trans_lt D.wide) (voice D R i s)‖ ≤ sz s (D.put t + R.p i) * b^S ∧
    sz s (D.put t + R.p i) ≤ ‖DiskSeries.eval t (ht.trans_lt D.wide) (voice D R i s)‖ * b^S := by
  have bp := zero_lt_one.trans h.one_lt
  rw [← arm_sz, D.sz_put t ht, pow_mul]
  have eqn : D.frame.read (arm R S i s) = voice D R i s := rfl
  rw [eqn]
  obtain ⟨lo, hi⟩ := h.shell t ht
  have := D.stamp_put t ht
  constructor
  · rw [mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀
      ((div_le_iff₀ bp).mp (by rwa [one_div])))
  · gcongr

lemma choice (K : Type) [NontriviallyNormedField K] [Venue K] :
    IsUltrametricDist K ∨ ∀ n : ℕ, ‖(n : K)‖ = n := by
  cases ‹Venue K›
  · right; simp
  · left; infer_instance

lemma note_cost (h : D.Disc M b) {i : I} {s : Work M K S}
    {q : K} (hq : ‖q‖ ≤ 1) {A : ℝ}
    (bound : ∀ t : K, ‖t‖ ≤ ‖q‖ → sz s (D.put t + R.p i) ≤ A)
    (k : ℕ) :
    ‖note D R i k s‖ * ‖q‖^k ≤ A * b^S := by
  have := zero_lt_one.trans h.one_lt
  exact DiskSeries.cauchy (choice K) (voice D R i s) (hq.trans_lt D.wide)
    (fun t ht ↦ (voice_compare h R i s t (ht.trans_le hq)).1.trans
      (mul_le_mul_of_nonneg_right (bound t ht.le) (by positivity))) k

/-- Remove the holes in an estimate by maximum modulus through the voice frames. -/
lemma no_holes (h : D.Disc M b) {s : Work M K S} {A : ℝ} (ha : 0 ≤ A)
    (bound : ∀ x, R.Far D b x → sz s x ≤ A) :
    Bnd s (A * (b^S)^2) := by
  have bp := zero_lt_one.trans h.one_lt
  intro x
  by_cases hx : R.Far D b x
  · exact (bound x hx).trans (le_mul_of_one_le_right ha
      (one_le_pow₀ (one_le_pow₀ h.one_lt.le)))
  obtain ⟨i, hi⟩ := not_forall.mp hx
  obtain ⟨t, ht, eqn⟩ := h.cover _ hi
  rw [← eq_sub_iff_add_eq.mp eqn, sq (b^S), ← mul_assoc]
  apply (voice_compare h R i s t ht).2.trans
  gcongr
  refine DiskSeries.disk_max (choice K) _ D.wide (fun z hz ↦ ?_) ht
  exact (voice_compare h R i s z hz.le).1.trans
    (mul_le_mul_of_nonneg_right (bound _ (R.far_edge h i z hz)) (by positivity))

/-! ## Full divisor and division bounds -/

variable [Fintype I] [DecidableEq I]
variable (D R) (w : I → ℕ) (i : I)

def tail (x : T K) : ℝ :=
  ∏ j ∈ univ.erase i, g (x - R.p j)^w j

lemma tail_nonneg (x : T K) : 0 ≤ tail R w i x :=
  prod_nonneg fun _ _ ↦ pow_nonneg (g_nonneg _) _

omit [Venue K] in
lemma tail_cloud (x : T K) :
    g (x - R.p i)^w i * tail R w i x = R.cloud w x :=
  mul_prod_erase _ (fun j ↦ g (x - R.p j)^w j) (mem_univ _)

/-- Plug a section H at i into the full product, keeping all other
factors untouched. On i's disc, `factor` will be the product of the
remaining factors evaluated in a common frame. -/
structure Knob (S : ℕ) (w : I → ℕ) (i : I) where
  plug : V K (w i) → Work M K S
  factor : DiskSeries K D.r
  size H x : sz (plug H) x = sz H (x - R.p i) * tail R w i x
  expand H : voice D R i (plug H) = D.frame.read H * factor
  vanishes H j : j ≠ i → ((2*w j : ℕ) : ℕ∞) ≤ (plug H).order (R.p j)

variable {D R w i} {C : ℝ}

lemma knob (hw : R.Stable D b C S w) (i : I) : Nonempty (Knob D R S w i) := by
  have get (j) : ∃ t : V K (w j),
      (∀ x, sz t (x - R.p i) = g (x - R.p j)^w j) ∧
      ((2*w j : ℕ) : ℕ∞) ≤ t.order (R.p j - R.p i) := by
    obtain ⟨ej, fj⟩ := R.same_neg j (hw.dvd j)
    obtain ⟨ei, fi⟩ := R.same i (hw.dvd j)
    refine ⟨shift ei (shift ej (gpow' (θ K) (w j) (one_mul _))), fun x ↦ ?_, ?_⟩
    · rw [fi, fj, sub_add_cancel, sz_gpow', ← sub_eq_add_neg]; rfl
    · rw [order_shift, order_shift, sub_add_cancel, add_neg_cancel,
        order_gpow', order_theta_zero, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  choose t ts to_ using get
  let back := gprod (univ.erase i) t rfl
  have deg := (add_sum_erase univ w (mem_univ i)).trans hw.total
  let f := arm R S i
  let p (H : V K (w i)) := f.symm (H.gmul' back deg)
  have e H : arm R S i (p H) = H.gmul' back deg := f.apply_symm_apply _
  refine ⟨⟨p, D.frame.read back, fun H x ↦ ?_, fun H ↦ ?_, fun H j hj ↦ ?_⟩⟩
  · nth_rw 1 [← sub_add_cancel x (R.p i)]
    rw [← arm_sz, e, sz_gmul', sz_gprod]
    exact congrArg (_ * ·) (prod_congr rfl fun j _ ↦ ts j x)
  · change D.frame.read (arm R S i (p H)) = _
    rw [e, Total.read_gmul']
  · rw [← sub_add_cancel (R.p j) (R.p i), ← arm_order, e, order_gmul', order_gprod]
    exact le_add_left ((to_ j).trans
      (single_le_sum (f := fun a ↦ (t a).order (R.p j - R.p i))
        (fun _ _ ↦ zero_le) (mem_erase.mpr ⟨hj, mem_univ _⟩)))

namespace Knob

variable (k : Knob D R S w i)

/-- Full product from theta. Normalization need not be canonical
across the choices of centre i. -/
def theta : Work M K S :=
  k.plug (gpow' (θ K) (w i) (one_mul _))

lemma theta_size (x : T K) : sz k.theta x = R.cloud w x := by
  rw [theta, k.size, sz_gpow']
  exact tail_cloud R w i x

/-- The cofactor d in the expansion X^(2*w i)*d of Θ. -/
def drum : DiskSeries K D.r :=
  (algebraMap K _ D.δ ^ 2) ^ w i * k.factor

lemma theta_drum :
    voice D R i k.theta = DiskSeries.X ^ (2*w i) * k.drum := by
  rw [theta, k.expand, read_gpow', D.theta, Algebra.smul_def, drum]
  ring

lemma drum_eq :
    k.drum = (algebraMap K _ D.δ ^ 2) ^ w i *
      voice D R i (k.plug ((σ K).pow (w i))) := by
  rw [k.expand, Total.read_pow, D.sigma, one_pow, one_mul]
  rfl

/-- A lower bound >0 throughout; need not be sharp for the reciprocal estimate. -/
lemma loose (h : D.Disc M b) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : K, ∀ ht : ‖t‖ ≤ 1, L ≤ ‖DiskSeries.eval t (ht.trans_lt D.wide) k.drum‖ := by
  have bp := zero_lt_one.trans h.one_lt
  have dp := norm_pos_iff.mpr D.ne
  let low := ∏ j ∈ univ.erase i, (‖D.δ‖^2/b)^w j
  have lp : 0 < low := prod_pos fun _ _ ↦ by positivity
  refine ⟨(‖D.δ‖^2)^(w i) * ((b⁻¹^(w i) * low) / b^S), by positivity, ?_⟩
  intro t ht
  rw [k.drum_eq, map_mul, map_pow, map_pow, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, norm_mul, norm_pow, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  refine le_trans ?_ (voice_compare h R i _ t ht).2
  rw [k.size, add_sub_cancel_right, sz_sigma_pow]
  have p := D.stamp_put t ht
  gcongr
  · rcases le_total (stamp (D.put t)) 1 with hs|hs
    · exact (h.shell t ht).1.trans (pow_le_of_le_one p.le hs (by
        have := M.m_pos; positivity))
    · exact (inv_le_one_of_one_le₀ h.one_lt.le).trans hs
  · refine prod_le_prod₀ (fun _ _ ↦ by positivity)
      (fun j hj ↦ pow_le_pow_left₀ (by positivity) ?_ _)
    rw [div_le_iff₀ bp, mul_comm, add_sub_assoc]
    exact h.apart t ht _ (R.kill_sub i j)
      (sub_ne_zero.mpr (R.inj.ne (mem_erase.mp hj).1.symm))

/-- The useful lower estimate on the rim. Requires only a one-sided
oscillation comparison, not a sharp estimate of the whole range. -/
lemma rim (h : D.Disc M b) (bc : b ≤ C) (hw : R.Stable D b C S w) (x : T K) (hx : R.Far D b x)
    (t : K) (ht : ‖t‖ = 1) :
    R.cloud w x / (C^S)^2 ≤ ‖DiskSeries.eval t (ht.trans_lt D.wide) k.drum‖ := by
  have bp := zero_lt_one.trans h.one_lt
  have := bp.trans_le bc
  have e := (voice_compare h R i k.theta t ht.le).2
  rw [k.theta_size, k.theta_drum, map_mul, map_pow, DiskSeries.eval_X,
    norm_mul, norm_pow, show ‖t‖^(2*w i)=1 by simp [ht], one_mul] at e
  rw [div_le_iff₀ (by positivity), sq (C^S), ← mul_assoc, mul_comm]
  apply (hw.osc x hx i t ht).trans
  gcongr
  exact e.trans (by gcongr)

lemma inverse (h : D.Disc M b) (bc : b ≤ C) (hw : R.Stable D b C S w) (x : T K) (hx : R.Far D b x) :
    k.drum.val.constantCoeff ≠ 0 ∧
      ∀ n, ‖(k.drum.val⁻¹).coeff n‖ ≤ (C^S)^2 / R.cloud w x := by
  obtain ⟨L, p, f⟩ := k.loose h
  have := hx.pos w
  have := (zero_lt_one.trans h.one_lt).trans_le bc
  constructor
  · simpa using p.trans_le (f 0 (by simp))
  intro n
  rw [← inv_div]
  exact DiskSeries.inv_cauchy_unit (choice K) _ D.wide p
    (by positivity) f (k.rim h bc hw x hx) n

end Knob

lemma Knob.theta_vanish (k : Knob D R S w i) (j : I) :
    ((2*w j : ℕ) : ℕ∞) ≤ k.theta.order (R.p j) := by
  by_cases hj : j = i
  · subst j
    rw [order_iff D]
    apply (PowerSeries.X_pow_dvd_iff (φ := (voice D R i k.theta).val)).mp
    rw [k.theta_drum, map_mul, map_pow, DiskSeries.val_X]
    exact dvd_mul_right ..
  · exact k.vanishes _ _ hj

lemma Knob.theta_alive (k : Knob D R S w i) : 0 < sz k.theta (R.p i + rest K) := by
  rw [k.theta_size]
  refine prod_pos fun j _ ↦ pow_pos ((g_pos _).mpr ?_) _
  intro e
  apply (tuned.rig K).safe (rest K) _ (tuned.rig K).rest_sigma
  rw [show rest K = R.p j - R.p i by rw [← sub_eq_zero.mp e, add_sub_cancel_left]]
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨M.m, M.m_pos, R.kill_sub j i⟩

omit [DecidableEq I] in
/-- No ambiguity after imposing the extra vanishing. With one fewer
jet at the centre the kernel still has dimension one, accounted for
by the full theta section. -/
lemma quietRest (hw : R.Stable D b C S w) (i : I) (hi : 0 < w i) (y : Work M K S)
    (hi' : ((2*w i-1 : ℕ):ℕ∞) ≤ y.order (R.p i))
    (hj : ∀ j, j ≠ i → ((2*w j : ℕ):ℕ∞) ≤ y.order (R.p j))
    (hr : 1 ≤ y.order (R.p i+rest K)) : y = 0 := by
  classical
  obtain ⟨k⟩ := knob hw i
  let l j := 2*w j - if j=i then 1 else 0
  have sum : (∑ j, l j) + 1 = 2 * (M.m^2*S) := by
    conv_lhs => rhs; rw [show 1 = ∑ j, if j=i then 1 else 0 by simp]
    rw [← sum_add_distrib, ← hw.total, mul_sum]
    refine sum_congr rfl (fun j _ ↦ Nat.sub_add_cancel ?_)
    split <;> first | omega | subst j; omega
  let p (j) : (E K).space.Param (R.p j) := Classical.ofNonempty
  let e (j) : (((L K)^(M.m^2*S)).fiber (p j).arc).Frame := Classical.ofNonempty
  let J := jets l p e
  have rk : Module.finrank K J.ker = 1 := by
    have top : J.range = ⊤ := LinearMap.range_eq_top.mpr
      (jets_surjective_closed l p e R.inj (by rw [degree_V, (E K).genus_eq_one]; omega))
    have s := J.finrank_range_add_finrank_ker
    rw [top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma,
      finrank_V _ (by omega)] at s
    simp only [Fintype.card_fin] at s
    omega
  let v : J.ker := ⟨k.theta, (jets_eq_zero _ _ _ _).mpr fun j ↦
    le_trans (by exact_mod_cast (Nat.sub_le ..)) (k.theta_vanish j)⟩
  have live := k.theta_alive
  have nz : v ≠ 0 := by
    intro ev
    have : k.theta = 0 := congrArg Subtype.val ev
    simp [this] at live
  have hy : y ∈ J.ker := by
    refine (jets_eq_zero _ _ _ _).mpr (fun j ↦ ?_)
    by_cases e : j = i
    · simpa only [l, e, _root_.ite_eq_left] using hi'
    · simpa [l, e] using hj j e
  obtain ⟨c, eqn⟩ := (finrank_eq_one_iff_of_nonzero' v nz).mp rk (⟨y, hy⟩ : J.ker)
  have ey : c • k.theta = y := congrArg Subtype.val eqn
  rw [Section.one_le_order_iff, ← sz_eq_zero, ← ey, sz_smul,
    mul_eq_zero_iff_right live.ne', norm_eq_zero] at hr
  rw [← ey, hr, zero_smul]

/-! ## Replacing factors at the centre -/

lemma evenSeed (h : D.Disc M b) (j l : ℕ) :
    ∃ H : V K (j+l),
      D.frame.read H = DiskSeries.X ^ (2*j) * (algebraMap K _ D.δ ^ 2) ^ (j+l) ∧
      (l ≠ 0 → sz H (rest K) = 0) ∧
      ∀ x, D.Cold b x → sz H x ≤ (b^2 * g x) ^ (j+l) := by
  refine ⟨(gpow' (θ K) j (one_mul _)).gmul
    (((D.δ^2)^l) • (σ K).pow l), ?_, ?_, fun x hx ↦ ?_⟩
  · rw [Total.read_gmul, read_gpow', Total.read_smul,
      Total.read_pow, D.sigma, D.theta, Algebra.smul_def, map_pow, map_pow]
    ring
  · intro hl
    have hσ : stamp (rest K) = 0 := by
      rw [stamp, sz_eq_zero, ← Section.one_le_order_iff, Section.order_pow,
        Nat.cast_one, one_mul, Section.one_le_order_iff]
      exact (tuned.rig K).rest_sigma
    rw [sz_gmul, sz_smul, sz_sigma_pow, hσ, zero_pow hl, mul_zero, mul_zero]
  · have bp := zero_lt_one.trans h.one_lt
    have ep := g_nonneg x
    have sp := stamp_nonneg x
    rw [sz_gmul, sz_gpow', sz_smul, norm_pow, norm_pow, sz_sigma_pow, ← mul_pow, pow_add]
    change g x ^ j * _ ≤ _
    gcongr 2
    · exact le_mul_of_one_le_left ep (one_le_pow₀ h.one_lt.le)
    · calc
        _ ≤ (b * g x) * b := mul_le_mul hx (h.cap.stamp_le x) sp (by positivity)
        _ = _ := by ring

/-- For an odd column use one normalized copy of τ (pole order three
relative to θ²). -/
lemma oddSeed (h : D.Disc M b) :
    ∃ (H : V K 2) (u : DiskSeries K D.r),
      u.val.coeff 0 = 1 ∧
      (∀ n, ‖u.val.coeff n‖ ≤ b^2) ∧
      D.frame.read H = DiskSeries.X * u * (algebraMap K _ D.δ ^ 2) ^ 2 ∧
      sz H (rest K) = 0 ∧
      ∀ x, D.Cold b x → sz H x ≤ (b^2 * g x) ^ 2 * ‖D.δ‖⁻¹ := by
  let a := D.u.val.constantCoeff⁻¹
  have bp := zero_lt_one.trans h.one_lt
  have low : ‖a‖ ≤ b := by
    rw [norm_inv]
    exact (inv_anti₀ (by positivity) h.lead_low).trans_eq (inv_inv _)
  refine ⟨(D.δ^3 * a) • τ K, a • D.u, ?_, fun n ↦ ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · simp [a, D.lead]
  · rw [map_smul, map_smul, norm_smul, sq]
    exact mul_le_mul low (h.coeff n) (norm_nonneg _) bp.le
  · rw [Total.read_smul, D.tau, map_mul, map_pow, Algebra.smul_def, Algebra.smul_def]
    ring
  · rw [sz_smul, (sz_eq_zero ..).mpr (tuned.rig K).rest_tau, mul_zero]
  · have dp := norm_pos_iff.mpr D.ne
    rw [sz_smul, norm_mul, norm_pow, ← div_eq_mul_inv, le_div_iff₀ dp]
    calc
      _ = ((‖D.δ‖^2)^2 * ‖a‖) * sz (τ K) x := by ring
      _ ≤ ((b * g x)^2 * b) * b := by
        have := sz_nonneg (τ K) x
        gcongr 3
        · exact hx
        · exact h.cap.tau x
      _ = _ := by ring

lemma seed (h : D.Disc M b) {v n : ℕ} (hn : n+1 < 2*v) :
    ∃ (H : V K v) (u : DiskSeries K D.r),
      u.val.coeff 0 = 1 ∧
      (∀ k, ‖u.val.coeff k‖ ≤ b^2) ∧
      D.frame.read H = DiskSeries.X ^ n * u * (algebraMap K _ D.δ ^ 2) ^ v ∧
      sz H (rest K) = 0 ∧
      ∀ x, D.Cold b x → sz H x ≤ (b^2 * g x) ^ v * ‖D.δ‖⁻¹ := by
  rcases (show ∃ j, n = 2*j ∨ n = 2*j+1 from ⟨n / 2, by omega⟩) with ⟨j, rfl|rfl⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ v by omega)
    obtain ⟨H, e, z, hH⟩ := evenSeed h j l
    refine ⟨H, 1, by simp, fun k ↦ ?_, by rw [e, mul_one], z (by omega), fun x hx ↦ ?_⟩
    · rw [map_one, PowerSeries.coeff_one]
      split
      · rw [norm_one]; exact one_le_pow₀ h.one_lt.le
      · rw [norm_zero]; positivity
    · have := g_nonneg x
      exact (hH x hx).trans (le_mul_of_one_le_right (by positivity)
        ((one_le_inv₀ (norm_pos_iff.mpr D.ne)).mpr h.small))
  · obtain ⟨l, rfl⟩ : ∃ l, v = j+l+2 := ⟨v - (j+2), by omega⟩
    obtain ⟨H, e, _, hH⟩ := evenSeed h j l
    obtain ⟨G, u, u0, hu, f, z, hG⟩ := oddSeed h
    refine ⟨H.gmul G, u, u0, hu, ?_, by rw [sz_gmul, z, mul_zero], fun x hx ↦ ?_⟩
    · rw [Total.read_gmul, e, f]
      ring
    · have := g_nonneg x
      rw [sz_gmul, pow_add, mul_assoc]
      exact mul_le_mul (hH x hx) (hG x hx) (sz_nonneg ..) (by positivity)

/-- The modified Θ column and its global bound, absorbing the fixed
factor of inverse parameter norm. Reference value for the oscillation
estimate: the cloud at one rim point. -/
lemma Knob.column (k : Knob D R S w i)
    (h : D.Disc M b) (bc : b ≤ C) (hw : R.Stable D b C S w)
    (hs : ‖D.δ‖⁻¹ ≤ C^S)
    {n : ℕ} (hn : n+1 < 2*w i) :
    ∃ (F : Work M K S) (u : K⟦X⟧),
      u.coeff 0 = 1 ∧
      (∀ j, ‖u.coeff j‖ ≤ b^2) ∧
      (voice D R i F).val = PowerSeries.X ^ n * u * k.drum.val ∧
      (∀ j, j ≠ i → ((2*w j : ℕ) : ℕ∞) ≤ F.order (R.p j)) ∧
      sz F (R.p i + rest K) = 0 ∧
      Bnd F ((C^S)^12 * R.cloud w (D.put 1 + R.p i)) := by
  obtain ⟨H, u, u0, hu, e, z, hH⟩ := seed h hn
  refine ⟨k.plug H, u.val, u0, hu, ?_, k.vanishes H, ?_, ?_⟩
  · rw [k.expand, e, mul_assoc, ← Knob.drum,
      map_mul, map_mul, map_pow, DiskSeries.val_X]
  · rw [k.size, add_sub_cancel_left, z, zero_mul]
  let v := R.cloud w (D.put 1 + R.p i)
  have vp : 0 ≤ v := R.cloud_nonneg ..
  have bp := zero_lt_one.trans h.one_lt
  have := bp.trans_le bc
  have bh : (b^2)^(w i) ≤ (C^S)^8 := by
    rw [← pow_mul, ← pow_mul]
    exact (pow_le_pow_left₀ bp.le bc _).trans
      (pow_le_pow_right₀ (h.one_lt.le.trans bc) (by have := hw.bound i; omega))
  have far x (hx : R.Far D b x) : sz (k.plug H) x ≤ (C^S)^10 * v := by
    rw [k.size]
    apply (mul_le_mul_of_nonneg_right (hH _ (hx i)) (tail_nonneg ..)).trans
    calc
      _ = (b^2)^(w i) * R.cloud w x * ‖D.δ‖⁻¹ := by
        rw [mul_pow, ← tail_cloud R w i x]; ring
      _ ≤ (C^S)^8 * (C^S * v) * C^S := by
        have := R.cloud_nonneg w x
        gcongr 2
        exact hw.osc x hx i 1 norm_one
      _ = _ := by ring
  intro x
  calc
    _ ≤ (C^S)^10 * v * (b^S)^2 := no_holes h (by positivity) far x
    _ ≤ (C^S)^10 * v * (C^S)^2 := by gcongr
    _ = (C^S)^12 * v := by ring

/-! ## Arbitrary data -/

lemma sz_sum_factor {n r : ℕ} {B F : ℝ} (hB : 0 ≤ B) (hF : 1 ≤ F)
    (h : IsUltrametricDist K ∨ r ≤ F) {f : Fin r → V K n} {x : T K}
    (hf : ∀ i, sz (f i) x ≤ B) : sz (∑ i, f i) x ≤ F * B := by
  obtain ⟨u, c, _, p, pay⟩ := slip x
  rw [pay, map_sum, ← le_div_iff₀ (by positivity), mul_div_assoc]
  exact norm_sum_factor (by positivity) hF h _ (fun i ↦ by
    rw [le_div_iff₀ (by positivity), ← pay]
    exact hf i)

omit [DecidableEq I] in
/-- Prescribe arbitrary first L jet data and zero through the others' full depths,
costing a uniform power of the budget per nominal scale S. -/
theorem fill (h : D.Disc M b) (bc : b ≤ C) (hw : R.Stable D b C S w)
    (hs : ‖D.δ‖⁻¹ ≤ C^S) (ht : IsUltrametricDist K ∨ 8 * (S:ℝ) ≤ C^S)
    (i : I) (L : ℕ) (hL : L < 2*w i) :
    ∃ f : (Fin L → K) →ₗ[K] Work M K S,
      (∀ x (n : Fin L), note D R i n.val (f x) = x n) ∧
      (∀ x j, j ≠ i → ((2*w j : ℕ) : ℕ∞) ≤ (f x).order (R.p j)) ∧
      (∀ x, 1 ≤ (f x).order (R.p i + rest K)) ∧
      ∀ x (A : ℝ), 0 ≤ A → (∀ n, ‖x n‖ ≤ A) → Bnd (f x) ((C^S)^48 * A) := by
  classical
  let v := R.cloud w (D.put 1 + R.p i)
  have far := R.far_edge h i 1 norm_one
  have vp : 0 < v := far.pos w
  obtain ⟨k⟩ := knob hw i
  obtain ⟨nz, inv⟩ := k.inverse h bc hw _ far
  choose F u u0 hu e vanish resting size using fun n : Fin L ↦
    k.column h bc hw hs (n := n.val) (lt_of_le_of_lt n.isLt hL)
  have Ls : L ≤ 8*S := by have := hw.bound i; omega
  have LC : IsUltrametricDist K ∨ (L:ℝ) ≤ C^S :=
    ht.imp_right (le_trans (by exact_mod_cast Ls))
  have one : 1 ≤ C^S := one_le_pow₀ (h.one_lt.le.trans bc)
  obtain ⟨T, right, cost⟩ := triangular_lift (one_le_pow₀ h.one_lt.le)
    (h.extra.imp_right (fun hb ↦ by nlinarith))
    k.drum.val u (fun j ↦ (voice D R i (F j)).val) e u0 hu nz inv one LC
  let f : (Fin L → K) →ₗ[K] Work M K S := {
    toFun x := ∑ n, T x n • F n
    map_add' _ _ := by simp [add_smul, sum_add_distrib]
    map_smul' _ _ := by simp [smul_sum, mul_smul]
  }
  have ff x : f x = ∑ n, T x n • F n := rfl
  refine ⟨f, fun x n ↦ ?_, fun x j hj ↦ ?_, fun x ↦ ?_, fun x A hA hx y ↦ ?_⟩
  · change (voice D R i _).val.coeff _ = _
    simp only [ff, map_sum, map_smul]
    simpa only [map_sum, map_smul] using right x n
  · rw [order_iff D, ff]
    intro m hm
    rw [map_sum]
    exact sum_eq_zero fun n _ ↦ by
      rw [map_smul, (order_iff D R ..).mp (vanish n j hj) m hm, smul_zero]
  · rw [Section.one_le_order_iff, ← sz_eq_zero, ff]
    refine le_antisymm ((sz_sum_le ..).trans ?_) (sz_nonneg ..)
    simp [sz_smul, resting]
  · have bp := zero_lt_one.trans h.one_lt
    have cp := bp.trans_le bc
    have pow : (b^2)^(2*L) ≤ (C^S)^32 := by
      rw [← pow_mul, ← pow_mul]
      exact (pow_le_pow_left₀ bp.le bc _).trans
        (pow_le_pow_right₀ (h.one_lt.le.trans bc) (by omega))
    rw [ff]
    have term n : sz (T x n • F n) y ≤ (C^S)^47 * A := by
      rw [sz_smul]
      have K' : ‖T x n‖ ≤ C^S * ((C^S)^32 * ((C^S)^2 / v) * A) :=
        (cost x A hA hx n).trans (by change C^S * (_ * ((C^S)^2 / v) * A) ≤ _; gcongr)
      have size' : sz (F n) y ≤ (C^S)^12 * v := size n y
      refine (mul_le_mul K' size' (sz_nonneg ..) (by positivity)).trans (le_of_eq ?_)
      field_simp
    exact (sz_sum_factor (by positivity) one LC term).trans_eq (by ring)

omit [DecidableEq I] in
/-- Apply this to the readout of a section itself. -/
theorem parts (h : D.Disc M b) (bc : b ≤ C) (hw : R.Stable D b C S w)
    (hs : ‖D.δ‖⁻¹ ≤ C^S) (ht : 8 * (S:ℝ) ≤ C^S) :
    R.Parts D (C^49) S w := by
  intro i L hL
  obtain ⟨f, right, vn, _, cost⟩ := fill h bc hw hs (.inr ht) i L hL
  let J : Work M K S →ₗ[K] (Fin L → K) :=
    LinearMap.pi fun n ↦ note D R i n.val
  refine ⟨f ∘ₗ J, fun s ↦ ?_, fun s ↦ vn (J s),
    fun s q qp hq A hA hs y ↦ ?_⟩
  · rw [order_iff D]
    intro n hn
    rw [map_sub, LinearMap.comp_apply, sub_eq_zero]
    exact (right (J s) ⟨n, hn⟩).symm
  · have bp := zero_lt_one.trans h.one_lt
    have cp := bp.trans_le bc
    have bound (n : Fin L) : ‖J s n‖ ≤ A * C^S / ‖q‖^L := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ ‖J s n‖ * ‖q‖^n.val := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one qp.le hq n.isLt.le) (norm_nonneg _)
        _ ≤ A * b^S := note_cost h hq hs _
        _ ≤ _ := by gcongr
    exact (cost (J s) _ (by positivity) bound y).trans_eq (by ring)

open Filter in
theorem padded : Padded := by
  refine ⟨49, ?_⟩
  intro K _ _ _ M D b C h bc I _ R
  have hc := h.one_lt.trans_le bc
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hc).eventually
    (eventually_ge_atTop ‖D.δ‖⁻¹),
    (isLittleO_coe_const_pow_of_one_lt (R := ℝ) hc).bound
      (by norm_num : (0:ℝ) < 1 / 8)] with S hs ht
  intro w hw
  apply parts h bc hw hs
  rw [Real.norm_natCast, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hc.le) _)] at ht
  linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Pad
