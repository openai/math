module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeInterpolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Jet interpolation on a halo (or in a cone)

The constants in `CubeInterpolation` are harmless for budgets closed under
powers to the order of interpolation. The bounds extend down to halos: one
can first apply the estimates on every tiny internal scale, then cancel the
loss algebraically.

* `iteratedFDeriv_interp_one_sided`: on a ball, extrapolating along a segment.
* `InterpCone`: cone condition on an external set.
* `iteratedFDeriv_interp`: if on the halo the amplitude is ≲ A, high jet
  ≲ B, then derivatives of order j ≤ k cost ≲ A at scale D whenever
  D ≲ 1 and B D^k ≲ A.
* `JetAt.interp_rpow`, `AllJetAt.interp`: weighted geometric mean bounds.
* `AllJetAt.interp_joint`: partial bounds in y at all points `(z,y)` for z on
  the halo of x, plus weaker joint bounds there, imply improved joint bounds.

More generally most results have `InterpCone` versions; for example they
apply uniformly on a ball (not just at the centre).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

open scoped Grow

open Filter Metric Topology
open scoped FastInstances FastInstances.Normed

variable {b : Budget} {k j : Hy ℕ} {A B D R : Hy ℝ}

/-! ## Optimizing the scale -/

namespace Budget

variable {x y : Hy ℝ}

theorem PowClosed.interpC (hk : b.PowClosed k) :
    interpC k ≲[b] 1 := by
  have h := hk.cast.add .rfl
  unfold Ultra.interpC
  simp only [sq]
  exact h.mul_left (hk ((Bound.const 2).mul_left (h.mul_left h)))

private theorem insert_tiny (h : y ≺[b] x) :
    ∃ s : Hy ℝ, s ≺[b] 1 ∧ Ev (0 < s) ∧ y ≺[b] x * s := by
  by_cases hy : Ev (y = 0)
  · obtain ⟨s, hs, hp⟩ := b.exists_eps
    exact ⟨s, hs, hp, by ugrow [h, hy, hp]⟩
  · refine ⟨√|y / x|, ?_⟩
    ugrow [h, hy]

/-- Cancel a power loss known for every tiny multiplier. -/
theorem Bound.of_tiny_mul_pow (hk : b.PowClosed k)
    (h : ∀ r : Hy ℝ, r ≺[b] 1 → Ev (0 < r) → x * r ^ k ≲[b] y) :
    x ≲[b] y := by
  by_contra bad
  obtain ⟨s, hs, hp, hxy⟩ := insert_tiny bad
  let r : Hy ℝ := s ^ ((↑(k+1 : ℕ) : ℝ)⁻¹)
  have rp : Ev (0 < r) := hp.mono fun p => Real.rpow_pos_of_pos p _
  have he : Ev (r^(k+1) = s) := hp.mono fun p => Real.rpow_inv_natCast_pow p.le k.succ_ne_zero
  have hr : r ≺[b] 1 := by
    intro g
    apply hs
    refine Bound.trans ?_ (.of_ev_eq he)
    simpa only [one_pow] using g.pow_of_closed (hk.add (.const 1))
  apply hxy
  refine Bound.trans (.of_ev_eq ?_) ((h r hr rp).mul_right hr.bound)
  filter_upwards [he] with i he
  rw [← he, pow_succ, mul_assoc]

variable {θ : Hy ℝ}

private theorem geom_order {a c θ : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    a ≤ c^(1-θ) * a^θ := by
  calc
    a = a^(1-θ) * a^θ := by
      rw [← Real.rpow_add_of_nonneg ha (sub_nonneg.mpr hθ₁) hθ₀, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ha hac (sub_nonneg.mpr hθ₁)) (Real.rpow_nonneg ha θ)

private theorem geom_scale {a c θ d : ℝ} {k j : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hd' : d ≤ 1)
    (e : d^k = a/c) (hj : (j:ℝ) ≤ k*θ) :
    a ≤ a^(1-θ)*c^θ * d^j := by
  have h : (a/c)^θ ≤ d^j := by
    rw [← e, ← Real.rpow_natCast_mul hd.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd' hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [Real.div_rpow ha.le hc.le, mul_assoc, mul_div_cancel₀ _ (by positivity),
    ← Real.rpow_add ha, sub_add_cancel, Real.rpow_one]

private theorem geom_zero (hj : Ev (j < k))
    (h : ∀ D : Hy ℝ, D ≲[b] 1 → Ev (0 < D) →
      x * D^j ≲[b] |B| * D^k) :
    Ev (x = 0) := by
  by_contra hx
  obtain ⟨ε, hε, hp⟩ := b.exists_eps
  let D : Hy ℝ := min 1 (ε * |x| / (|B|+1))
  have hd : Ev (0 < D) := by
    filter_upwards [hp, ev_not.mpr hx] with i hp hx
    exact lt_min one_pos (by positivity)
  have hd1 : Ev (D ≤ 1) := .of_forall (min_le_left ..)
  have hD : Ev (D ≤ ε * |x| / (|B|+1)) := .of_forall (min_le_right ..)
  have g : x * D^j ≲[b] |B| * (D^j * D) := by
    refine (h D (by ugrow [hd, hd1]) hd).trans (.mul .rfl (.of_abs_le ?_))
    filter_upwards [hj, hd, hd1] with i hj hd hd1
    rw [← pow_succ, abs_of_pos (pow_pos hd _), abs_of_pos (pow_pos hd _)]
    exact pow_le_pow_of_le_one hd.le hd1 hj
  have hn : Ev (0 < D^j) := hd.mono fun hd => pow_pos hd _
  have hh : x ≲[b] |B| * D := by ugrow [g, hn]
  apply hx
  ugrow [hh, hε, hd, hD]

/-- Optimize a scale-invariant interpolation bound. -/
theorem Bound.interp_geom
    (hb : x ≲[b] B) (hz : Ev (j = 0) → x ≲[b] A)
    (h : ∀ D : Hy ℝ, D ≲[b] 1 → Ev (0 < D) →
      x * D^j ≲[b] |A| + |B| * D^k)
    (hθ₀ : Ev (0 ≤ θ)) (hθ₁ : Ev (θ ≤ 1)) (hj : Ev ((j:ℝ) ≤ k*θ)) :
    x ≲[b] |A|^(1-θ) * |B|^θ := by
  by_cases hAB : Ev (|B| ≤ |A|)
  · refine hb.trans (.of_abs_le ?_)
    filter_upwards [hAB, hθ₀, hθ₁] with i hab p q
    exact (geom_order (abs_nonneg _) hab p q).trans (le_abs_self _)
  have hab : Ev (|A| < |B|) := (ev_not.mpr hAB).mono lt_of_not_ge
  have pb : Ev (0 < |B|) := hab.mono fun h => (abs_nonneg _).trans_lt h
  by_cases hj0 : Ev (j = 0)
  · refine (hz hj0).trans (.of_abs_le ?_)
    filter_upwards [hab, hθ₀, hθ₁] with i hab p q
    have le := geom_order (abs_nonneg _) hab.le (sub_nonneg.mpr q)
      (sub_le_self _ p)
    rw [sub_sub_cancel, mul_comm] at le
    exact le.trans (le_abs_self _)
  have hk : Ev (0 < k) := by
    filter_upwards [hj, ev_not.mpr hj0] with i hj hj0
    apply Nat.pos_of_ne_zero
    intro e
    rw [e, Nat.cast_zero, zero_mul] at hj
    exact hj0 (by simpa using hj)
  by_cases ht : Ev (θ = 1)
  · refine hb.trans (.of_abs_le ?_)
    filter_upwards [ht] with i ht
    rw [ht, sub_self, Real.rpow_zero, one_mul, Real.rpow_one, abs_abs]
  by_cases z : Ev (A = 0)
  · have hjk : Ev (j < k) := by
      filter_upwards [hj, hθ₁, ev_not.mpr ht, hk] with i hj hθ ht hk
      exact Nat.cast_lt.mp (hj.trans_lt (mul_lt_of_lt_one_right
        (Nat.cast_pos (α := ℝ) |>.mpr hk) (hθ.lt_of_ne ht)))
    refine Bound.trans (.of_ev_eq (geom_zero (B := B) (b := b) hjk ?_)) .zero
    intro D hd hp
    refine (h D hd hp).trans (.of_ev_eq ?_)
    filter_upwards [z] with i z
    rw [z, abs_zero, zero_add]
  have pa : Ev (0 < |A|) := (ev_not.mpr z).mono abs_pos.mpr
  have q : Ev (0 < |A| / |B|) := (pa.and pb).mono fun p => div_pos p.1 p.2
  let D : Hy ℝ := (|A|/|B|)^((k:ℝ)⁻¹)
  have pd : Ev (0 < D) := q.mono fun p => Real.rpow_pos_of_pos p _
  have d1 : Ev (D ≤ 1) := by
    filter_upwards [q, pb, hab] with i q pb hab
    exact Real.rpow_le_one q.le ((div_le_one pb).mpr hab.le) (by positivity)
  have e : Ev (D^k = |A| / |B|) :=
    (q.and hk).mono fun p => Real.rpow_inv_natCast_pow p.1.le p.2.ne'
  have hD : x * D^j ≲[b] |A| := by
    refine (h D (by ugrow [pd, d1]) pd).trans (.add .rfl (.of_ev_eq ?_))
    filter_upwards [pb, e] with i pb e
    rw [e, mul_div_cancel₀ _ pb.ne']
  have g : x * D^j ≲[b] (|A|^(1-θ) * |B|^θ) * D^j := by
    refine hD.trans (.of_le (Ev.of_forall (abs_nonneg _)) ?_)
    filter_upwards [pa, pb, pd, d1, e, hj] with i pa pb pd d1 e hj
    exact geom_scale pa pb pd d1 e hj
  have p : Ev (0 < D^j) := pd.mono fun h => pow_pos h _
  ugrow [g, p]

end Budget

/-! ## Ball and segment -/

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : Hy (E → F)} {x y : Hy E}

/-- Amplitude bound ≲ A on a ball, high derivative ≲ B there and along one
outgoing segment of length ≲ radius: interpolate at the segment endpoint. -/
theorem iteratedFDeriv_interp_one_sided
    (hk : b.PowClosed k) (hr : Ev (0 < R))
    (ha : ∀ z : Hy E, Ev (z ∈ ball x R) → ‖f z‖ ≲[b] A)
    (hb : ∀ z : Hy E, Ev (z ∈ ball x R ∪ segment ℝ x y) →
      Ev (ContDiffAt ℝ k f z) ∧ ‖iteratedFDeriv ℝ k f z‖ ≲[b] B)
    (hy : ‖y-x‖ ≲[b] R) (hj : Ev (j ≤ k)) :
    ‖iteratedFDeriv ℝ j f y‖ * R^j ≲[b] |A| + |B| * R^k := by
  let S : Hy (Set E) := ball x R ∪ segment ℝ x y
  obtain ⟨M, hM, _, ha'⟩ := b.uniform (· ∈ ball x R)
    (fun z => ‖f z‖) (fun _ => A) ha
  obtain ⟨N, hN, _, hb'⟩ := b.uniform (· ∈ S)
    (fun z => ‖iteratedFDeriv ℝ k f z‖) (fun _ => B)
    (fun z hz => (hb z hz).2)
  obtain ⟨L, hL, hp, hy'⟩ := hy
  have hf : Ev (∀ z ∈ S, ContDiffAt ℝ k f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (hb z hz).1
  have h1 : |A| ≲[b] |A| + |B| * R^k :=
    .of_le (.of_forall (abs_nonneg _)) (hr.mono fun _ => le_add_of_nonneg_right (by positivity))
  have h2 : N*|B| * R^k ≲[b] |A| + |B| * R^k := by
    simp only [mul_assoc]
    exact (b.bound_one.mpr hN).mul_left
      (.of_le (hr.mono fun _ => by positivity)
        (.of_forall (le_add_of_nonneg_left (abs_nonneg _))))
  refine Budget.Bound.trans ?_ ((hk (.add .rfl (b.bound_one.mpr hL))).mul_left
    ((hk.interpC.mul_left ((b.bound_one.mpr hM).mul_left h1)).add h2))
  apply Budget.Bound.of_le (hr.mono fun _ => by positivity)
  filter_upwards [hr, hj, hp, ha', hb', hf, hy'] with i hr hj hp ha hb hf hy
  rw [← le_div_iff₀ (pow_pos hr _), mul_div_assoc]
  refine norm_iteratedFDeriv_one_sided hr
    (fun z hz => (le_abs_self _).trans (ha z hz))
    (fun z hz => (le_abs_self _).trans (hb z (Or.inl hz)))
    (fun z hz => (hf z (Or.inl hz)).contDiffWithinAt)
    hp.le ?_ ?_ hj
  · rw [abs_of_pos hr] at hy
    exact (le_abs_self _).trans hy
  · exact fun z hz => ⟨hf z (Or.inr hz), (le_abs_self _).trans (hb z (Or.inr hz))⟩

theorem iteratedFDeriv_interp_ball
    (hk : b.PowClosed k) (hr : Ev (0 < R))
    (ha : ∀ z : Hy E, Ev (z ∈ ball x R) → ‖f z‖ ≲[b] A)
    (hb : ∀ z : Hy E, Ev (z ∈ ball x R) →
      Ev (ContDiffAt ℝ k f z) ∧ ‖iteratedFDeriv ℝ k f z‖ ≲[b] B)
    (hj : Ev (j ≤ k)) :
    ‖iteratedFDeriv ℝ j f x‖ * R^j ≲[b] |A| + |B| * R^k := by
  refine iteratedFDeriv_interp_one_sided hk hr ha (fun z hz => hb z ?_) ?_ hj
  · filter_upwards [hz, hr] with i hz hr
    rcases hz with h|h
    · exact h
    · rw [segment_same, Set.mem_singleton_iff] at h
      rw [h]; exact mem_ball_self hr
  · simp only [sub_self, norm_zero]; exact .zero

/-! ## Interpolation cones -/

/-- A cone condition for interpolation up to scale R on an external set.
At every smaller scale we can find a ball of that radius inside, whose centre
x is close to y, with the segment to y also inside. -/
structure InterpCone (b : Budget) (P : Hy E → Prop) (y : Hy E) (R : Hy ℝ) : Prop where
  mem : P y
  sub (r : Hy ℝ) : r ≺[b] R → Ev (0 < r) →
    ∃ x : Hy E, ‖y-x‖ ≲[b] r ∧
      ∀ z : Hy E, Ev (z ∈ ball x r ∪ segment ℝ x y) → P z

namespace InterpCone

variable {P Q : Hy E → Prop}

theorem mono (h : InterpCone b P y R) (g : ∀ z : Hy E, P z → Q z) :
    InterpCone b Q y R where
  mem := g y h.mem
  sub r hr hp := by
    obtain ⟨x, hx, hs⟩ := h.sub r hr hp
    exact ⟨x, hx, fun z hz => g z (hs z hz)⟩

theorem scale (h : InterpCone b P y R) (hd : D ≲[b] R) :
    InterpCone b P y D where
  mem := h.mem
  sub r hr := h.sub r (fun g => hr (hd.trans g))

theorem halo' : InterpCone b (fun z => ‖z-y‖ ≺₀[b] R) y R where
  mem := by simp only [sub_self, norm_zero]; exact .inl (.of_forall rfl)
  sub r hr hp := by
    refine ⟨y, ?_, fun z hz => .inr ?_⟩
    · simp only [sub_self, norm_zero]; exact .zero
    · have h : Ev (‖z-y‖ < r) := by
        filter_upwards [hz, hp] with i hz hp
        rcases hz with h|h
        · exact mem_ball_iff_norm.mp h
        · rw [segment_same, Set.mem_singleton_iff] at h
          rw [h, sub_self, norm_zero]; exact hp
      ugrow [h, hr]

theorem halo : InterpCone b (fun z => ‖z-y‖ ≺[b] 1) y 1 :=
  halo'.mono fun _ h => by ugrow [h]

private theorem convex_aux {S : Set E} (hc : Convex ℝ S) {x y : E} {r R : ℝ}
    (hp : 0 < r) (hr : r ≤ R) (hy : y ∈ S) (hx : ball x R ⊆ S) :
    let w := y + (r / R) • (x-y)
    ball w r ∪ segment ℝ w y ⊆ S := by
  intro w
  let t := r/R
  have hR := hp.trans_le hr
  have ht : 0 < t := div_pos hp hR
  have hb : ball w r ⊆ S := by
    intro z hz
    have hu : x + t⁻¹ • (z-w) ∈ S := by
      apply hx
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht), inv_mul_lt_iff₀ ht]
      rw [show t * R = r from div_mul_cancel₀ r hR.ne']
      exact mem_ball_iff_norm.mp hz
    have := hc.add_smul_sub_mem hy hu ⟨ht.le, (div_le_one hR).mpr hr⟩
    rw [add_sub_right_comm, smul_add, smul_inv_smul₀ ht.ne', ← add_assoc] at this
    change w + (z-w) ∈ S at this
    rwa [add_sub_cancel] at this
  exact Set.union_subset hb (hc.segment_subset (hb (mem_ball_self hp)) hy)

theorem of_convex {S : Hy (Set E)} (hc : Ev (Convex ℝ S))
    (hR : Ev (0 ≤ R)) (hy : Ev (y ∈ S)) (hx : Ev (ball x R ⊆ S))
    (h : ‖y-x‖ ≲[b] R) :
    InterpCone b (fun z => Ev (z ∈ S)) y R where
  mem := hy
  sub r hr hp := by
    have hle : Ev (r ≤ R) := by ugrow [hr, hR]
    refine ⟨y + (r / R) • (x-y), ?_, fun z hz => ?_⟩
    · simp only [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
      have e : Ev (‖x-y‖ = ‖y-x‖) := .of_forall (norm_sub_rev ..)
      ugrow [h, e]
    · filter_upwards [hc, hp, hle, hy, hx, hz] with i hc hp he hy hx hz
      exact convex_aux hc hp he hy hx hz

theorem of_ball (hy : Ev (y ∈ ball x R)) :
    InterpCone b (fun z => Ev (z ∈ ball x R)) y R := by
  have h : Ev (‖y-x‖ < R) := hy.mono mem_ball_iff_norm.mp
  exact of_convex (x := x) (.of_forall (fun [UIdx] => convex_ball ..)) (by ugrow [h]) hy
    (.of_forall (fun [UIdx] => Set.Subset.rfl)) (by ugrow [h])

theorem of_closedBall (hy : Ev (y ∈ closedBall x R)) :
    InterpCone b (fun z => Ev (z ∈ closedBall x R)) y R := by
  have h : Ev (‖y-x‖ ≤ R) := hy.mono mem_closedBall_iff_norm.mp
  exact of_convex (x := x) (.of_forall (fun [UIdx] => convex_closedBall ..)) (by ugrow [h]) hy
    (.of_forall (fun [UIdx] => ball_subset_closedBall)) (by ugrow [h])

/-- Interpolate at any scale up to that of the cone. -/
theorem iter (hc : InterpCone b P y R)
    (hk : b.PowClosed k)
    (ha : ∀ z : Hy E, P z → ‖f z‖ ≲[b] A)
    (hb : ∀ z : Hy E, P z →
      Ev (ContDiffAt ℝ k f z) ∧ ‖iteratedFDeriv ℝ k f z‖ ≲[b] B)
    (hd : D ≲[b] R) (hj : Ev (j ≤ k)) :
    ‖iteratedFDeriv ℝ j f y‖ * D^j ≲[b] |A| + |B| * |D|^k := by
  have h1 : A ≲[b] |A| + |B| * |D|^k :=
    .of_abs_le (.of_forall ((le_add_of_nonneg_right (by positivity)).trans (le_abs_self _)))
  by_cases hj0 : Ev (j = 0)
  · refine Budget.Bound.trans (.of_ev_eq ?_) ((ha y hc.mem).trans h1)
    filter_upwards [hj0] with i hj0
    rw [hj0, norm_iteratedFDeriv_zero, pow_zero, mul_one]
  by_cases hz : Ev (D = 0)
  · refine Budget.Bound.trans (.of_ev_eq ?_) .zero
    filter_upwards [hz, ev_not.mpr hj0] with i hz hj0
    rw [hz, zero_pow hj0, mul_zero]
  apply Budget.Bound.of_tiny_mul_pow (hk.of_le hj)
  intro t ht hp
  have hr : |D| * t ≺[b] R := by ugrow [hd, ht, hz]
  have rp : Ev (0 < |D| * t) := by ugrow [hz, hp]
  obtain ⟨x, hx, hs⟩ := hc.sub _ hr rp
  calc
    _ ≲[b] ‖iteratedFDeriv ℝ j f y‖ * (|D| * t)^j :=
      .of_abs_le (.of_forall (by
        simp only [mul_assoc, mul_pow, abs_mul, abs_pow, abs_abs, le_refl, implies_true]))
    _ ≲[b] |A| + |B| * (|D| * t)^k := iteratedFDeriv_interp_one_sided hk rp
      (fun z hz => ha z (hs z (hz.mono fun h => Or.inl h)))
      (fun z hz => hb z (hs z hz)) hx hj
    _ ≲[b] _ := by
      have ht1 : Ev (t ≤ 1) := by ugrow [ht]
      refine Budget.Bound.of_le (hp.mono fun _ => by positivity) ?_
      filter_upwards [hp, ht1] with i hp ht
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _) ht

theorem iter_interp (hc : InterpCone b P y R)
    (hk : b.PowClosed k)
    (ha : ∀ z : Hy E, P z → ‖f z‖ ≲[b] A)
    (hb : ∀ z : Hy E, P z → JetAt b k B f z)
    (hd : D ≲[b] R) (h : B * D^k ≲[b] A)
    (hj : Ev (j ≤ k)) :
    ‖iteratedFDeriv ℝ j f y‖ * D^j ≲[b] A := by
  refine (hc.iter hk ha (fun z hz =>
    ⟨(hb z hz).cd, (hb z hz).iter (.of_forall le_rfl)⟩) hd hj).trans (.add (.abs .rfl) ?_)
  simpa only [abs_mul, abs_pow] using h.abs

theorem jet_interp {θ : Hy ℝ}
    (hc : InterpCone b P y 1)
    (hk : b.PowClosed k)
    (ha : ∀ z : Hy E, P z → ‖f z‖ ≲[b] A)
    (hb : ∀ z : Hy E, P z → JetAt b k B f z)
    (hθ₀ : Ev (0 ≤ θ)) (hθ₁ : Ev (θ ≤ 1)) (hj : Ev ((j:ℝ) ≤ k*θ)) :
    JetAt b j (|A|^(1-θ) * |B|^θ) f y := by
  have hjk : Ev (j ≤ k) := by
    filter_upwards [hθ₁, hj] with i h hj
    exact Nat.cast_le.mp (hj.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h))
  have hy := (hb y hc.mem).of_le hjk
  refine JetAt.of_iter hy.cd fun l hl => (hy.iter hl).interp_geom (j := l) (k := k) ?_ ?_ hθ₀ hθ₁ ?_
  · intro e
    refine Budget.Bound.trans (.of_ev_eq ?_) (ha y hc.mem)
    filter_upwards [e] with i e
    rw [e, norm_iteratedFDeriv_zero]
  · intro D hd hp
    have hlk : Ev (l ≤ k) := (hl.and hjk).mono fun p => p.1.trans p.2
    refine (hc.iter hk ha (fun z hz =>
      ⟨(hb z hz).cd, (hb z hz).iter (.of_forall le_rfl)⟩) hd hlk).trans (.of_ev_eq ?_)
    filter_upwards [hp] with i hp
    rw [abs_of_pos hp]
  · filter_upwards [hl, hj] with i hl hj
    exact (Nat.cast_le.mpr hl).trans hj

theorem all_interp {θ : ℝ}
    (hc : InterpCone b P y 1)
    (ha : ∀ z : Hy E, P z → ‖f z‖ ≲[b] A)
    (hb : ∀ z : Hy E, P z → AllJetAt b B f z)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    AllJetAt b (|A|^(1-θ) * |B|^θ) f y := by
  intro j
  obtain ⟨k, hk⟩ := exists_nat_gt ((j:ℝ) / θ)
  exact hc.jet_interp (.const k) ha (fun z hz => hb z hz k)
    (.of_forall hθ₀.le) (.of_forall hθ₁)
    (.of_forall ((div_le_iff₀ hθ₀).mp hk.le))

theorem jet_gain {δ σ : Hy ℝ}
    (hc : InterpCone b P y 1)
    (hk : b.PowClosed k)
    (ha : ∀ z : Hy E, P z → ‖f z‖ ≲[b] A * δ)
    (hb : ∀ z : Hy E, P z → JetAt b k A f z)
    (hd : Ev (0 ≤ δ))
    (hs₀ : Ev (0 ≤ σ)) (hs₁ : Ev (σ ≤ 1))
    (hj : Ev ((j:ℝ) ≤ k*(1-σ))) :
    JetAt b j (A * δ^σ) f y := by
  refine (hc.jet_interp hk ha hb (θ := 1-σ) (hs₁.mono sub_nonneg.mpr)
    (hs₀.mono (sub_le_self 1)) hj).mono (.of_abs_le ?_)
  filter_upwards [hd, hs₀, hs₁] with i hd hs₀ hs₁
  rw [sub_sub_cancel, abs_mul A, abs_of_nonneg hd, Real.mul_rpow (abs_nonneg _) hd,
    mul_right_comm, ← Real.rpow_add_of_nonneg (abs_nonneg _) hs₀ (sub_nonneg.mpr hs₁),
    add_sub_cancel, Real.rpow_one, abs_mul, abs_abs, abs_mul]

theorem all_gain {δ : Hy ℝ} {σ : ℝ}
    (hc : InterpCone b P y 1)
    (ha : ∀ z : Hy E, P z → ‖f z‖ ≲[b] A * δ)
    (hb : ∀ z : Hy E, P z → AllJetAt b A f z)
    (hd : Ev (0 ≤ δ)) (hs₀ : 0 ≤ σ) (hs₁ : σ < 1) :
    AllJetAt b (A * δ^σ) f y := by
  intro j
  obtain ⟨k, hk⟩ := exists_nat_gt ((j:ℝ) / (1-σ))
  exact hc.jet_gain (.const k) ha (fun z hz => hb z hz k) hd
    (.of_forall hs₀) (.of_forall hs₁.le)
    (.of_forall ((div_le_iff₀ (sub_pos.mpr hs₁)).mp hk.le))

/-- Little-oh interpolation on an internal set. The internality here
allows a *uniform* little-oh bound. It can't in general be omitted
(consider identity on a halo at zero). -/
theorem jnorm_little {s : Hy (Set E)}
    (hc : InterpCone b (fun z => Ev (z ∈ s)) y 1)
    (hk : b.PowClosed k)
    (ha : ∀ z : Hy E, Ev (z ∈ s) → ‖f z‖ ≺₀[b] A)
    (hb : ∀ z : Hy E, Ev (z ∈ s) → JetAt b k A f z)
    (hj : Ev (j < k)) :
    jnorm j f y ≺₀[b] A := by
  obtain ⟨δ, ht, hp, h⟩ := b.uniform_little (· ∈ s) (fun z => ‖f z‖) (fun _ => A) ha
  have hv (z : Hy E) (hz : Ev (z ∈ s)) : ‖f z‖ ≲[b] A * δ := by
    refine .of_abs_le ?_
    filter_upwards [h, hp, hz] with i h hp hz
    rw [abs_mul, abs_of_pos hp, mul_comm]
    exact h z hz
  let σ : Hy ℝ := (k:ℝ)⁻¹
  have h1 : Ev (1 ≤ (k:ℝ)) := hj.mono fun hj => by
    exact_mod_cast (show 1 ≤ k from (Nat.zero_le _).trans_lt hj)
  have hg : JetAt b j (A * δ^σ) f y := by
    refine hc.jet_gain hk hv hb (hp.mono le_of_lt)
      (.of_forall (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (h1.mono inv_le_one_of_one_le₀) ?_
    filter_upwards [hj, h1] with i hj h1
    unfold σ
    rw [mul_one_sub, mul_inv_cancel₀ (zero_lt_one.trans_le h1).ne', le_sub_iff_add_le]
    exact_mod_cast hj
  have ht' : δ^σ ≺[b] 1 := by
    intro bad
    apply ht
    have hpow := bad.pow_of_closed hk
    simp only [one_pow] at hpow
    refine hpow.trans (.of_ev_eq ?_)
    filter_upwards [hp, hj] with i hp hj
    exact Real.rpow_inv_natCast_pow hp.le ((Nat.zero_le _).trans_lt hj).ne'
  ugrow [hg.bound, ht']

end InterpCone

theorem iteratedFDeriv_interp (hk : b.PowClosed k)
    (ha : ∀ y : Hy E, ‖y-x‖ ≺[b] 1 → ‖f y‖ ≲[b] A)
    (hb : ∀ y : Hy E, ‖y-x‖ ≺[b] 1 → JetAt b k B f y)
    (hd : D ≲[b] 1) (h : B * D^k ≲[b] A)
    (hj : Ev (j ≤ k)) :
    ‖iteratedFDeriv ℝ j f x‖ * D^j ≲[b] A :=
  InterpCone.halo.iter_interp hk ha hb hd h hj

theorem JetAt.interp_rpow {θ : Hy ℝ} (hk : b.PowClosed k)
    (ha : ∀ y : Hy E, ‖y-x‖ ≺[b] 1 → ‖f y‖ ≲[b] A)
    (hb : ∀ y : Hy E, ‖y-x‖ ≺[b] 1 → JetAt b k B f y)
    (hθ₀ : Ev (0 ≤ θ)) (hθ₁ : Ev (θ ≤ 1)) (hj : Ev ((j:ℝ) ≤ k*θ)) :
    JetAt b j (|A|^(1-θ) * |B|^θ) f x :=
  InterpCone.halo.jet_interp hk ha hb hθ₀ hθ₁ hj

theorem AllJetAt.interp {θ : ℝ}
    (ha : ∀ y : Hy E, ‖y-x‖ ≺[b] 1 → ‖f y‖ ≲[b] A)
    (hb : ∀ y : Hy E, ‖y-x‖ ≺[b] 1 → AllJetAt b B f y)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    AllJetAt b (|A|^(1-θ) * |B|^θ) f x :=
  InterpCone.halo.all_interp ha hb hθ₀ hθ₁

/-! ## Splitting a joint jet

To interpolate a joint jet, we separate the derivatives purely in the first
variable and use that in any other derivative one can differentiate first in
the second variable. We give the deterministic estimate by induction,
commuting just two derivatives at a time.
-/

section

open ContinuousLinearMap

variable {k : ℕ} {x : E} {f : E → F} {M : ℝ}

theorem jnorm_clm_le_of_unit {g : E → F →L[ℝ] G}
    (hg : ContDiffAt ℝ k g x)
    (h : ∀ v : F, ‖v‖ ≤ 1 → jnorm k (fun z => g z v) x ≤ M) :
    jnorm k g x ≤ M := by
  have hM := (jnorm_nonneg ..).trans (h 0 (by simp))
  refine jnorm_le_iff.mpr fun j hj =>
    ContinuousMultilinearMap.opNorm_le_bound hM fun m =>
      opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  let L := apply ℝ G v
  have h' : ‖iteratedFDeriv ℝ j (L ∘ g) x‖ ≤ M :=
    (iteratedFDeriv_le_jnorm hj).trans (h v hv.le)
  rw [L.iteratedFDeriv_comp_left hg (Nat.cast_le.mpr hj)] at h'
  exact (ContinuousMultilinearMap.le_opNorm _ m).trans
    (mul_le_mul_of_nonneg_right h' (by positivity))

private theorem cdir (v : E) (hf : ContDiffAt ℝ (k+1 : ℕ) f x) :
    ContDiffAt ℝ k (fun z => fderiv ℝ f z v) x :=
  (hf.fderiv_right (Nat.cast_succ k).ge).clm_apply contDiffAt_const

theorem jnorm_fderiv_apply_le (hf : ContDiffAt ℝ (k+1 : ℕ) f x)
    {v : E} (hv : ‖v‖ ≤ 1) :
    jnorm k (fun z => fderiv ℝ f z v) x ≤ jnorm (k+1) f x :=
  (jnorm_clm_apply_const (hf.fderiv_right (Nat.cast_succ k).ge) v).trans
    ((mul_le_of_le_one_left (jnorm_nonneg ..) hv).trans jnorm_fderiv_le)

private theorem dir_comm (u v : E) (hf : ContDiffAt ℝ 2 f x) :
    (fun z => fderiv ℝ (fun y => fderiv ℝ f y v) z u) =ᶠ[𝓝 x]
    (fun z => fderiv ℝ (fun y => fderiv ℝ f y u) z v) := by
  filter_upwards [hf.eventually (by simp)] with z hz
  have hd := ((hz.fderiv_right (show 1+1 ≤ (2 : WithTop ℕ∞) from le_rfl)).differentiableAt
    one_ne_zero).hasFDerivAt
  have e (w : E) : fderiv ℝ (fun y => fderiv ℝ f y w) z =
      (apply ℝ F w).comp (fderiv ℝ (fderiv ℝ f) z) :=
    ((apply ℝ F w).hasFDerivAt.comp z hd).fderiv
  rw [e, e]
  exact hz.isSymmSndFDerivAt (by simp) u v

variable {f : E × F → G} {y : F}

private theorem left_deriv (u : E) (hf : ContDiffAt ℝ (k+1 : ℕ) f (x, y)) :
    (fun z => fderiv ℝ f (z, y) (u, 0)) =ᶠ[𝓝 x]
    (fun z => fderiv ℝ (fun w => f (w, y)) z u) := by
  filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually
    (hf.eventually (by simp))] with z hz
  exact (congrArg (fun L : E →L[ℝ] G => L u)
    ((hz.differentiableAt (by simp)).hasFDerivAt.comp (f := fun w => (w, y)) z
      ((hasFDerivAt_id ..).prodMk (hasFDerivAt_const ..))).fderiv).symm

private theorem right_deriv (v : F) (hf : ContDiffAt ℝ (k+1 : ℕ) f (x, y)) :
    (fun z => fderiv ℝ f (x, z) (0, v)) =ᶠ[𝓝 y]
    (fun z => fderiv ℝ (fun w => f (x, w)) z v) := by
  filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually
    (hf.eventually (by simp))] with z hz
  exact (congrArg (fun L : F →L[ℝ] G => L v)
    ((hz.differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id ..))).fderiv).symm

private theorem joint_aux (hf : ContDiffAt ℝ k f (x, y))
    (h : ∀ j < k, ∀ v : F, ‖v‖ ≤ 1 →
      jnorm j (fun z => fderiv ℝ f z (0, v)) (x, y) ≤ M) :
    jnorm k f (x, y) ≤ jnorm k (fun z => f (z, y)) x + k*M := by
  induction k generalizing f with
  | zero => simp only [jnorm_zero, Nat.cast_zero, zero_mul, add_zero, le_rfl]
  | succ k ih =>
    have hM := (jnorm_nonneg ..).trans (h k (Nat.lt_succ_self k) 0 (by simp))
    rw [jnorm_succ']
    refine max_le ?_ (jnorm_clm_le_of_unit (hf.fderiv_right (Nat.cast_succ k).ge) ?_)
    · exact le_add_of_le_of_nonneg (norm_le_jnorm (f := fun z => f (z, y)) ..) (by positivity)
    rintro ⟨u, v⟩ huv
    rw [Prod.norm_def, max_le_iff] at huv
    have e : (fun z => fderiv ℝ f z (u, v)) =
        (fun z => fderiv ℝ f z (u, 0) + fderiv ℝ f z (0, v)) :=
      funext fun z => by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [e, Nat.cast_succ, add_one_mul, ← add_assoc]
    refine (jnorm_add (cdir _ hf) (cdir _ hf)).trans
      (add_le_add ?_ (h k (Nat.lt_succ_self k) v huv.2))
    have hleft : ContDiffAt ℝ (k+1 : ℕ) (fun z => f (z, y)) x :=
      hf.comp x (contDiffAt_id.prodMk contDiffAt_const)
    refine (ih (cdir (u, 0) hf) ?_).trans (add_le_add ?_ le_rfl)
    · intro j hj w hw
      have hf2 : ContDiffAt ℝ 2 f (x, y) := hf.of_le (by exact_mod_cast (show 2 ≤ k+1 by omega))
      rw [jnorm_congr (dir_comm (0, w) (u, 0) hf2)]
      refine (jnorm_fderiv_apply_le ((cdir (0, w) hf).of_le (Nat.cast_le.mpr hj)) ?_).trans
        (h (j+1) (Nat.succ_lt_succ hj) w hw)
      exact max_le huv.1 (by simp)
    · rw [jnorm_congr (left_deriv u hf)]
      exact jnorm_fderiv_apply_le hleft huv.1

/-- Deterministic joint-jet splitting. -/
theorem jnorm_joint_le (hf : ContDiffAt ℝ (k+1 : ℕ) f (x, y))
    (h : ∀ v : F, ‖v‖ ≤ 1 →
      jnorm k (fun z => fderiv ℝ f z (0, v)) (x, y) ≤ M) :
    jnorm (k+1) f (x, y) ≤ jnorm (k+1) (fun z => f (z, y)) x + ↑(k+1 : ℕ)*M :=
  joint_aux hf fun _ hj v hv =>
    (jnorm_mono (Nat.le_of_lt_succ hj)).trans (h v hv)

end

variable {f : Hy (E × F → G)} {y : Hy F}

theorem JetAt.of_joint
    (hf : Ev (ContDiffAt ℝ (k+1 : ℕ) f (x, y)))
    (hk : ↑k ≲[b] 1)
    (hx : JetAt b (k+1) A (fun z => f (z, y)) x)
    (hy : ∀ v : Hy F, Ev (‖v‖ ≤ 1) →
      JetAt b k A (fun z => fderiv ℝ f z (0, v)) (x, y)) :
    JetAt b (k+1) A f (x, y) := by
  obtain ⟨C, hC, _, h⟩ := jetAt_uniform b (fun v => ‖v‖ ≤ 1)
    (fun _ => k) (fun _ => A) (fun v z => fderiv ℝ f z (0, v)) (fun _ => (x, y)) hy
  have hk1 : ↑(k+1 : ℕ) ≲[b] 1 := by
    simp only [Nat.cast_succ]
    exact hk.add .rfl
  refine .of_bound (hx.bound.add (hk1.mul_left (hC.mul_left (.abs .rfl)))) ?_
  filter_upwards [hf, h] with i hf h
  exact ⟨hf, jnorm_joint_le hf fun v hv => (h v hv).2⟩

private theorem xjet (hk : b.PowClosed k) (hf : JetAt b k B f (x, y)) :
    JetAt b k B (fun z => f (z, y)) x := by
  refine JetAt.comp_centered (f := fun z => (z, y)) hf ?_ hk
  simp only [Prod.mk_sub_mk, sub_self]
  refine JetAt.prodMk ?_ .zero
  simp only [sub_eq_neg_add]
  refine .comp_add_left (-x) (.id ?_)
  simp only [neg_add_cancel, norm_zero]
  exact .zero

private theorem djet {g : Hy (E → G)}
    (hg : JetAt b (k+1) B g x) {v : Hy E} (hv : Ev (‖v‖ ≤ 1)) :
    JetAt b k B (fun z => fderiv ℝ g z v) x := by
  refine .of_bound hg.bound ?_
  filter_upwards [hg.cd, hv] with i hg hv
  exact ⟨cdir v hg, jnorm_fderiv_apply_le hg hv⟩

namespace InterpCone

variable {P : Hy E → Prop}

/-- Joint interpolation. The better low norm is needed only for the pure-y
jet through the requested output order. All hypotheses are on the slice at y;
no joint halo bound is required. Here the orders are standard naturals. -/
theorem joint_interp {j k : ℕ} {θ : ℝ}
    (hc : InterpCone b P x 1)
    (ha : ∀ z : Hy E, P z → JetAt b j A (fun w => f (z, w)) y)
    (hb : ∀ z : Hy E, P z → JetAt b k B f (z, y))
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hj : (j:ℝ) ≤ k*θ) :
    JetAt b j (|A|^(1-θ) * |B|^θ) f (x, y) := by
  have hjk := Nat.cast_le.mp (hj.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hθ₁))
  induction j generalizing k f with
  | zero =>
    have pure : JetAt b 0 (|A|^(1-θ) * |B|^θ) (fun z => f (z, y)) x :=
      hc.jet_interp (.const k) (fun z hz => (ha z hz).val)
        (fun z hz => xjet (.const k) (hb z hz))
        (.of_forall hθ₀) (.of_forall hθ₁) (.of_forall hj)
    refine .of_order_zero ?_ pure.val
    simpa only [Nat.cast_zero] using
      ((hb x hc.mem).of_le (j := 0) (.of_forall hjk)).cd
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      refine JetAt.of_joint ((hb x hc.mem).of_le (j := j+1) (.of_forall hjk)).cd
        (.const _) ?_ (fun v hv => ?_)
      · exact hc.jet_interp (.const (k+1)) (fun z hz => (ha z hz).val)
          (fun z hz => xjet (.const _) (hb z hz))
          (.of_forall hθ₀) (.of_forall hθ₁) (.of_forall hj)
      have hv' : Ev (‖((0 : E), v)‖ ≤ 1) :=
        hv.mono fun h => max_le (by simp) h
      refine ih ?_ (fun z hz => djet (hb z hz) hv') ?_ (Nat.le_of_succ_le_succ hjk)
      · intro z hz
        refine (djet (ha z hz) hv).congr ?_
        filter_upwards [(hb z hz).cd] with i hi
        exact right_deriv v hi
      · rw [Nat.cast_succ, Nat.cast_succ, add_one_mul] at hj
        exact le_of_add_le_add_right (hj.trans (by gcongr))

theorem all_joint_interp {θ : ℝ}
    (hc : InterpCone b P x 1)
    (ha : ∀ z : Hy E, P z → AllJetAt b A (fun w => f (z, w)) y)
    (hb : ∀ z : Hy E, P z → AllJetAt b B f (z, y))
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    AllJetAt b (|A|^(1-θ) * |B|^θ) f (x, y) := by
  intro j
  obtain ⟨k, hk⟩ := exists_nat_gt ((j:ℝ) / θ)
  exact hc.joint_interp (fun z hz => ha z hz j) (fun z hz => hb z hz k)
    hθ₀.le hθ₁ ((div_le_iff₀ hθ₀).mp hk.le)

end InterpCone

theorem AllJetAt.interp_joint {θ : ℝ}
    (ha : ∀ z : Hy E, ‖z-x‖ ≺[b] 1 → AllJetAt b A (fun w => f (z, w)) y)
    (hb : ∀ z : Hy E, ‖z-x‖ ≺[b] 1 → AllJetAt b B f (z, y))
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    AllJetAt b (|A|^(1-θ) * |B|^θ) f (x, y) :=
  InterpCone.halo.all_joint_interp ha hb hθ₀ hθ₁

theorem AllJetAt.interp_joint_ball {c : Hy E} {θ : ℝ}
    (hr : 1 ≲[b] R)
    (ha : ∀ z : Hy E, Ev (z ∈ ball c R) → AllJetAt b A (fun w => f (z, w)) y)
    (hb : ∀ z : Hy E, Ev (z ∈ ball c R) → AllJetAt b B f (z, y))
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hx : Ev (x ∈ ball c R)) :
    AllJetAt b (|A|^(1-θ) * |B|^θ) f (x, y) :=
  ((InterpCone.of_ball hx).scale hr).all_joint_interp ha hb hθ₀ hθ₁

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
