module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Cone algebra

We include zero in `Future`; `Timelike` and `Lightlike` include time orientation.

Our basic device: given two vectors, subtract a suitable multiple of one
to land in a given positive hyperplane. This gives collinearity of orthogonal
causal vectors and forces negative pairing on vectors in the same timelike
cone. The duality statements are direct algebra (a spacelike vector has
timelike orthogonals; tilt one to separate). No choice of orthonormal basis
or topology needed here.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {d : ℕ} {g : Mat d} {τ σ u v w : X d} {a : ℝ}

open Mat

/-! ## Signature -/

lemma IsLorentz.det (h : IsLorentz g) : g.det ≠ 0 := by
  apply det_ne_of_ker
  intro v hv
  obtain ⟨u, _, hp⟩ := h.exists_pos
  by_contra ne
  exact (hp v ne (by rw [bil_eq_dot, hv, dotProduct_zero])).ne' (by
    rw [bil_eq_dot, hv, dotProduct_zero])

lemma IsLorentz.isMetric (h : IsLorentz g) : g.IsMetric := ⟨h.symm, h.det⟩

lemma Oriented.isMetric (h : Oriented g τ) : g.IsMetric := h.lorentz.isMetric

lemma IsLorentz.exists_neg (h : IsLorentz g) : ∃ u, g.bil u u < 0 := by
  obtain ⟨u, hu, _⟩ := h.exists_pos
  exact ⟨u, hu⟩

private lemma ne_of_neg (hu : g.bil u u < 0) : u ≠ 0 :=
  fun e => hu.ne (by rw [e, bil_zero_left])

private lemma square (h : g.Symm) (u v : X d) (a : ℝ) :
    g.bil (v - a • u) (v - a • u) =
      g.bil v v - a * (g.bil u v + g.bil u v) + a^2 * g.bil u u := by
  simp only [bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right, smul_eq_mul]
  rw [h.bil v u]
  ring

lemma IsLorentz.ortho_causal (h : IsLorentz g) (hu : g.bil u u ≤ 0) (hv : g.bil v v ≤ 0)
    (hne : u ≠ 0) (he : g.bil u v = 0) : ∃ a : ℝ, v = a • u := by
  obtain ⟨w, _, hp⟩ := h.exists_pos
  have hn : g.bil w u ≠ 0 := fun e => (hp u hne e).not_ge hu
  let a := g.bil w v / g.bil w u
  refine ⟨a, sub_eq_zero.mp ?_⟩
  by_contra hn'
  have : g.bil w (v - a • u) = 0 := by
    rw [bil_sub_right, bil_smul_right, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
  apply (hp _ hn' this).not_ge
  rw [square h.symm, he, add_zero, mul_zero, sub_zero]
  exact add_nonpos hv (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu)

lemma IsLorentz.pos (h : IsLorentz g) (hu : g.bil u u < 0) (hv : v ≠ 0)
    (he : g.bil u v = 0) : 0 < g.bil v v := by
  by_contra! le
  obtain ⟨a, rfl⟩ := h.ortho_causal hu.le le (ne_of_neg hu) he
  rw [bil_smul_right, smul_eq_mul] at he
  exact hv (by rw [(mul_eq_zero.mp he).resolve_right hu.ne, zero_smul])

lemma IsLorentz.nonneg (h : IsLorentz g) (hu : g.bil u u ≤ 0) (hne : u ≠ 0)
    (he : g.bil u v = 0) : 0 ≤ g.bil v v := by
  by_contra! lt
  exact (h.pos lt hne ((h.symm.bil v u).trans he)).not_ge hu

lemma IsLorentz.oriented (h : IsLorentz g) (hu : g.bil u u < 0) :
    Oriented g (-g.mv u) := by
  refine ⟨h, ?_⟩
  rwa [← h.isMetric.bil_inv_mv, mv_neg, inv_mv_mv h.det, bil_neg_left,
    bil_neg_right, neg_neg]

lemma IsLorentz.exists_oriented (h : IsLorentz g) : ∃ τ, Oriented g τ := by
  obtain ⟨_, hu⟩ := h.exists_neg
  exact ⟨_, h.oriented hu⟩

lemma Oriented.pos (h : Oriented g τ) (hv : v ≠ 0) (he : τ ⬝ᵥ v = 0) : 0 < g.bil v v := by
  apply h.lorentz.pos (u := g.inv.mv τ) _ hv
  · rwa [h.isMetric.bil_inv_mv_left]
  rw [h.isMetric.bil_inv_mv]
  exact h.neg

private lemma gram (h : g.Symm) (hu : g.bil u u ≠ 0) (v : X d) :
    ∃ w, g.bil u w = 0 ∧ g.bil u u * g.bil w w =
      g.bil u u * g.bil v v - g.bil u v ^ 2 := by
  let a := g.bil u v / g.bil u u
  have ha : g.bil u v = a * g.bil u u := (div_mul_cancel₀ _ hu).symm
  refine ⟨v - a • u, ?_, ?_⟩
  · rw [bil_sub_right, bil_smul_right, ha, smul_eq_mul, sub_self]
  rw [square h, ha]
  ring

private lemma space_ortho (h : IsLorentz g) (hu : 0 < g.bil u u) :
    ∃ w, g.bil w w < 0 ∧ g.bil u w = 0 := by
  obtain ⟨v, hv⟩ := h.exists_neg
  obtain ⟨w, ho, eq⟩ := gram h.symm hu.ne' v
  refine ⟨w, ?_, ho⟩
  rw [← mul_lt_mul_iff_right₀ hu, mul_zero, eq]
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg hu hv).trans_le (sq_nonneg _))

private lemma time_of_pos (h : IsLorentz g)
    (hp : ∀ v ≠ 0, g.bil u v = 0 → 0 < g.bil v v) : g.bil u u < 0 := by
  have ne : u ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := h.exists_neg
    exact hv.asymm (hp _ (ne_of_neg hv) (bil_zero_left _ _))
  by_contra! le
  rcases le.eq_or_lt with e | lt
  · exact (hp u ne e.symm).ne e
  obtain ⟨v, hv, e⟩ := space_ortho h lt
  exact hv.asymm (hp _ (ne_of_neg hv) e)

lemma IsLorentz.oriented_of_pos (h : IsLorentz g)
    (hp : ∀ v ≠ 0, τ ⬝ᵥ v = 0 → 0 < g.bil v v) : Oriented g τ := by
  refine ⟨h, ?_⟩
  rw [← h.isMetric.bil_inv_mv]
  exact time_of_pos h (by simp only [h.isMetric.bil_inv_mv_left]; exact hp)

lemma IsLorentz.reverse_cauchy (h : IsLorentz g) (hu : g.bil u u ≤ 0) :
    g.bil u u * g.bil v v ≤ g.bil u v ^ 2 := by
  rcases hu.eq_or_lt with e | lt
  · rw [e, zero_mul]
    exact sq_nonneg _
  obtain ⟨w, ho, eq⟩ := gram h.symm lt.ne v
  rw [← sub_nonpos, ← eq]
  exact mul_nonpos_of_nonpos_of_nonneg hu (h.nonneg hu (ne_of_neg lt) ho)

/-! ## Future cone -/

lemma Timelike.future (hu : Timelike g τ u) : Future g τ u := ⟨hu.1.le, hu.2.le⟩

lemma Lightlike.future (hu : Lightlike g τ u) : Future g τ u := ⟨hu.1.le, hu.2.le⟩

lemma Timelike.ne (hu : Timelike g τ u) : u ≠ 0 := ne_of_neg hu.1

lemma Lightlike.ne (hu : Lightlike g τ u) : u ≠ 0 := by
  intro e
  exact hu.2.ne' (by rw [e, dotProduct_zero])

@[simp] lemma future_zero (g : Mat d) (τ : X d) : Future g τ 0 := by
  simp [Future]

lemma Future.smul (hu : Future g τ u) (ha : 0 ≤ a) : Future g τ (a • u) := by
  rw [Future, bil_smul_left, bil_smul_right, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha ha) hu.1, mul_nonneg ha hu.2⟩

lemma Timelike.smul (hu : Timelike g τ u) (ha : 0 < a) : Timelike g τ (a • u) := by
  rw [Timelike, bil_smul_left, bil_smul_right, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  exact ⟨mul_neg_of_pos_of_neg (mul_pos ha ha) hu.1, mul_pos ha hu.2⟩

lemma Lightlike.smul (hu : Lightlike g τ u) (ha : 0 < a) : Lightlike g τ (a • u) := by
  rw [Lightlike, bil_smul_left, bil_smul_right, dotProduct_smul, hu.1, smul_zero, smul_zero]
  exact ⟨rfl, mul_pos ha hu.2⟩

lemma Future.neg (hu : Future g τ u) : Future g (-τ) (-u) := by
  simpa [Future] using hu

lemma Timelike.neg (hu : Timelike g τ u) : Timelike g (-τ) (-u) := by
  simpa [Timelike] using hu

lemma Lightlike.neg (hu : Lightlike g τ u) : Lightlike g (-τ) (-u) := by
  simpa [Lightlike] using hu

lemma future_or_neg (hv : g.bil v v ≤ 0) (τ : X d) : Future g τ v ∨ Future g τ (-v) := by
  rcases le_total 0 (τ ⬝ᵥ v) with p | p
  · exact .inl ⟨hv, p⟩
  exact .inr ⟨by rwa [bil_neg_left, bil_neg_right, neg_neg],
    by rwa [dotProduct_neg, neg_nonneg]⟩

namespace Oriented

lemma rev (h : Oriented g τ) : Oriented g (-τ) := by
  exact ⟨h.lorentz, by simpa using h.neg⟩

lemma timelike_dual (h : Oriented g τ) : Timelike g τ (-g.inv.mv τ) := by
  constructor
  · rw [bil_neg_left, bil_neg_right, neg_neg, h.isMetric.bil_inv_mv]
    exact h.neg
  rw [dotProduct_neg, ← bil_eq_dot, neg_pos]
  exact h.neg

lemma isTime (h : Oriented g τ) : IsTime g τ τ := h.timelike_dual

lemma dot_pos (h : Oriented g τ) (hv : Future g τ v) (hne : v ≠ 0) : 0 < τ ⬝ᵥ v := by
  exact lt_of_le_of_ne hv.2 fun e => (h.pos hne e.symm).not_ge hv.1

lemma timelike_or_lightlike (h : Oriented g τ) (hv : Future g τ v) (hne : v ≠ 0) :
    Timelike g τ v ∨ Lightlike g τ v := by
  have p := h.dot_pos hv hne
  exact hv.1.lt_or_eq.imp (fun e => ⟨e, p⟩) fun e => ⟨e, p⟩

lemma bil_nonpos (h : Oriented g τ) (hu : Future g τ u) (hv : Future g τ v) :
    g.bil u v ≤ 0 := by
  obtain rfl | nu := eq_or_ne u 0
  · rw [bil_zero_left]
  obtain rfl | nv := eq_or_ne v 0
  · rw [bil_zero_right]
  have pu := h.dot_pos hu nu
  let a := (τ ⬝ᵥ v) / (τ ⬝ᵥ u)
  have pa : 0 < a := div_pos (h.dot_pos hv nv) pu
  have orth : τ ⬝ᵥ (v - a • u) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ pu.ne', sub_self]
  by_contra! lt
  have neg : g.bil (v - a • u) (v - a • u) < 0 := by
    rw [square h.lorentz.symm]
    exact add_neg_of_neg_of_nonpos
      (sub_neg.mpr (hv.1.trans_lt (mul_pos pa (add_pos lt lt))))
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu.1)
  exact neg.asymm (h.pos (ne_of_neg neg) orth)

lemma bil_neg (h : Oriented g τ) (hu : Timelike g τ u) (hv : Future g τ v) (hne : v ≠ 0) :
    g.bil u v < 0 := by
  exact lt_of_le_of_ne (h.bil_nonpos hu.future hv) fun e =>
    (h.lorentz.pos hu.1 hne e).not_ge hv.1

lemma bil_eq_zero (h : Oriented g τ) (hu : Future g τ u) (hv : Future g τ v)
    (hne : u ≠ 0) (he : g.bil u v = 0) : ∃ a : ℝ, 0 ≤ a ∧ v = a • u := by
  obtain ⟨a, rfl⟩ := h.lorentz.ortho_causal hu.1 hv.1 hne he
  refine ⟨a, ?_, rfl⟩
  rw [← mul_le_mul_iff_left₀ (h.dot_pos hu hne), zero_mul, ← smul_eq_mul, ← dotProduct_smul]
  exact hv.2

lemma future_add (h : Oriented g τ) (hu : Future g τ u) (hv : Future g τ v) :
    Future g τ (u + v) := by
  rw [Future, dotProduct_add, bil_add_left, bil_add_right, bil_add_right]
  exact ⟨add_nonpos (add_nonpos hu.1 (h.bil_nonpos hu hv))
    (add_nonpos (h.bil_nonpos hv hu) hv.1), add_nonneg hu.2 hv.2⟩

lemma timelike_add (h : Oriented g τ) (hu : Timelike g τ u) (hv : Future g τ v) :
    Timelike g τ (u + v) := by
  rw [Timelike, dotProduct_add, bil_add_left, bil_add_right, bil_add_right]
  exact ⟨add_neg_of_neg_of_nonpos (add_neg_of_neg_of_nonpos hu.1 (h.bil_nonpos hu.future hv))
    (add_nonpos (h.bil_nonpos hv hu.future) hv.1), add_pos_of_pos_of_nonneg hu.2 hv.2⟩

lemma future_of_neg (h : Oriented g τ) (hu : Future g τ u) (hv : g.bil v v ≤ 0)
    (he : g.bil u v < 0) : Future g τ v := by
  apply (future_or_neg hv τ).resolve_right
  intro hn
  apply (h.bil_nonpos hu hn).not_gt
  rwa [bil_neg_right, neg_pos]

lemma future_of_le (h : Oriented g τ) (hu : Timelike g τ u) (hv : g.bil v v ≤ 0)
    (he : g.bil u v ≤ 0) : Future g τ v := by
  obtain rfl | ne := eq_or_ne v 0
  · exact future_zero _ _
  exact h.future_of_neg hu.future hv (lt_of_le_of_ne he fun e =>
    (h.lorentz.pos hu.1 ne e).not_ge hv)

/-! ## Dual cone -/

lemma oriented (h : Oriented g τ) (ht : IsTime g τ σ) : Oriented g σ := by
  refine ⟨h.lorentz, ?_⟩
  simpa only [bil_neg_left, bil_neg_right, neg_neg, h.isMetric.bil_inv_mv] using ht.1

lemma timelike_dual_iff (h : Oriented g τ) :
    Timelike g τ v ↔ ∀ u, Future g τ u → u ≠ 0 → g.bil u v < 0 := by
  constructor
  · intro hv u hu ne
    rw [h.isMetric.symm.bil]
    exact h.bil_neg hv hu ne
  intro p
  constructor
  · apply time_of_pos h.lorentz
    intro u ne e
    rw [h.isMetric.symm.bil] at e
    by_contra! le
    rcases future_or_neg le τ with hu | hu
    · exact (p _ hu ne).ne e
    exact (p _ hu (neg_ne_zero.mpr ne)).ne (by rw [bil_neg_left, e, neg_zero])
  simpa only [bil_neg_left, h.isMetric.bil_inv_mv_left, neg_lt_zero] using
    p _ h.timelike_dual.future h.timelike_dual.ne

lemma isTime_iff (h : Oriented g τ) :
    IsTime g τ σ ↔ ∀ v, Future g τ v → v ≠ 0 → 0 < σ ⬝ᵥ v := by
  rw [IsTime, h.timelike_dual_iff]
  simp only [bil_neg_right, h.isMetric.bil_inv_mv_right, neg_lt_zero, dotProduct_comm σ]

lemma isTime_of_pos (h : Oriented g τ) (hσ : Oriented g σ) (hv : Future g τ v)
    (hp : 0 < σ ⬝ᵥ v) : IsTime g τ σ := by
  have t := hσ.timelike_dual
  refine ⟨t.1, h.dot_pos (h.future_of_neg hv t.1.le ?_) t.ne⟩
  rwa [bil_neg_right, h.isMetric.bil_inv_mv_right, neg_lt_zero, dotProduct_comm]

lemma isTime_symm (h : Oriented g τ) (ht : IsTime g τ σ) : IsTime g σ τ := by
  exact ⟨h.timelike_dual.1, h.isTime_iff.mp ht _ h.timelike_dual.future h.timelike_dual.ne⟩

lemma future_iff (h : Oriented g τ) (ht : IsTime g τ σ) :
    Future g τ v ↔ Future g σ v := by
  obtain rfl | ne := eq_or_ne v 0
  · simp
  constructor
  · exact fun hv => ⟨hv.1, (h.isTime_iff.mp ht _ hv ne).le⟩
  exact fun hv => ⟨hv.1, ((h.oriented ht).isTime_iff.mp (h.isTime_symm ht) _ hv ne).le⟩

lemma timelike_iff (h : Oriented g τ) (ht : IsTime g τ σ) :
    Timelike g τ v ↔ Timelike g σ v := by
  rw [h.timelike_dual_iff, (h.oriented ht).timelike_dual_iff]
  simp only [h.future_iff ht]

lemma lightlike_iff (h : Oriented g τ) (ht : IsTime g τ σ) :
    Lightlike g τ v ↔ Lightlike g σ v := by
  constructor
  · exact fun hv => ⟨hv.1, h.isTime_iff.mp ht _ hv.future hv.ne⟩
  exact fun hv => ⟨hv.1, h.dot_pos ((h.future_iff ht).mpr hv.future) hv.ne⟩

lemma time_iff (h : Oriented g τ) (ht : IsTime g τ σ) :
    IsTime g τ v ↔ IsTime g σ v := h.timelike_iff ht

private lemma separates (h : Oriented g τ) (hv : 0 < g.bil v v) :
    ∃ u, Timelike g τ u ∧ 0 < g.bil v u := by
  obtain ⟨w, fw, neg, e⟩ : ∃ w, Future g τ w ∧ g.bil w w < 0 ∧ g.bil v w = 0 := by
    obtain ⟨w, neg, e⟩ := space_ortho h.lorentz hv
    rcases future_or_neg neg.le τ with f | f
    · exact ⟨w, f, neg, e⟩
    exact ⟨_, f, by simpa using neg, by simp [e]⟩
  obtain ⟨a, pa, ha⟩ : ∃ a : ℝ, a < 0 ∧ g.bil v v / -g.bil w w < a^2 := by
    obtain ⟨c, hc⟩ := exists_gt (max 1 (g.bil v v / -g.bil w w))
    obtain ⟨one, b⟩ := max_lt_iff.mp hc
    exact ⟨-c, neg_neg_of_pos (one_pos.trans one),
      by rw [neg_sq]; exact b.trans (lt_self_pow₀ one (by decide))⟩
  rw [div_lt_iff₀ (neg_pos.mpr neg), mul_neg] at ha
  have e' := (h.isMetric.symm.bil w v).trans e
  have lt : g.bil (v - a • w) (v - a • w) < 0 := by
    rw [square h.isMetric.symm, e', add_zero, mul_zero, sub_zero, ← lt_neg_iff_add_neg]
    exact ha
  refine ⟨_, ⟨lt, h.dot_pos (h.future_of_neg fw lt.le ?_) (ne_of_neg lt)⟩, ?_⟩
  · rw [bil_sub_right, bil_smul_right, e', sub_neg]
    exact mul_pos_of_neg_of_neg pa neg
  rwa [bil_sub_right, bil_smul_right, e, smul_zero, sub_zero]

lemma future_dual (h : Oriented g τ) :
    Future g τ v ↔ ∀ σ, IsTime g τ σ → 0 ≤ σ ⬝ᵥ v := by
  constructor
  · exact fun f _ ht => ((h.future_iff ht).mp f).2
  intro p
  refine ⟨?_, p _ h.isTime⟩
  by_contra! lt
  obtain ⟨u, hu, pos⟩ := separates h lt
  have ht : IsTime g τ (-g.mv u) := by
    rwa [IsTime, mv_neg, inv_mv_mv h.lorentz.det, neg_neg]
  apply (p _ ht).not_gt
  rwa [dotProduct_comm, dotProduct_neg, ← bil_eq_dot, neg_lt_zero]

lemma isTime_add (h : Oriented g τ) (hu : IsTime g τ u) (hv : IsTime g τ v) :
    IsTime g τ (u + v) := by
  rw [IsTime, mv_add, neg_add]
  exact h.timelike_add hu (Timelike.future hv)

end Oriented

lemma IsTime.smul (ht : IsTime g τ σ) (ha : 0 < a) : IsTime g τ (a • σ) := by
  rw [IsTime, mv_smul, ← smul_neg]
  exact Timelike.smul ht ha

lemma IsTime.neg (ht : IsTime g τ σ) : IsTime g (-τ) (-σ) := by
  rw [IsTime, mv_neg]
  exact Timelike.neg ht

/-! ## Metric scaling, pullback, inverse -/

lemma IsLorentz.smul (h : IsLorentz g) (ha : 0 < a) : IsLorentz (a • g) := by
  obtain ⟨u, hu, hp⟩ := h.exists_pos
  refine ⟨h.symm.smul a, u, ?_, ?_⟩
  · rw [smul_bil]
    exact mul_neg_of_pos_of_neg ha hu
  simp only [smul_bil, smul_eq_mul, mul_eq_zero, ha.ne', false_or]
  exact fun v ne e => mul_pos ha (hp v ne e)

lemma Oriented.smul (h : Oriented g τ) (ha : 0 < a) : Oriented (a • g) τ := by
  refine ⟨h.lorentz.smul ha, ?_⟩
  rw [inv_smul, smul_bil]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr ha) h.neg

lemma future_smul (ha : 0 < a) : Future (a • g) τ v ↔ Future g τ v := by
  unfold Future
  rw [smul_bil, smul_eq_mul, ← mul_le_mul_iff_right₀ ha (b := g.bil v v), mul_zero]

lemma timelike_smul (ha : 0 < a) : Timelike (a • g) τ v ↔ Timelike g τ v := by
  unfold Timelike
  rw [smul_bil, smul_eq_mul, ← mul_lt_mul_iff_right₀ ha (b := g.bil v v), mul_zero]

lemma lightlike_smul (ha : 0 < a) : Lightlike (a • g) τ v ↔ Lightlike g τ v := by
  simp [Lightlike, ha.ne']

lemma isTime_smul (ha : 0 < a) : IsTime (a • g) τ σ ↔ IsTime g τ σ := by
  unfold IsTime
  rw [timelike_smul ha, inv_smul, smul_mv, ← smul_neg]
  constructor
  · intro h
    simpa only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul] using h.smul ha
  exact fun h => h.smul (inv_pos.mpr ha)

variable {A : Mat d}

lemma IsLorentz.pull (h : IsLorentz g) (hA : A.det ≠ 0) : IsLorentz (g.pull A) := by
  obtain ⟨u, hu, hp⟩ := h.exists_pos
  refine ⟨h.symm.pull _, A.inv.mv u, ?_, ?_⟩
  · rwa [pull_bil, mv_inv_mv hA]
  simp only [pull_bil, mv_inv_mv hA]
  intro v ne
  apply hp
  exact fun e => ne (mv_injective hA (e.trans (mv_zero A).symm))

lemma Oriented.pull (h : Oriented g τ) (hA : A.det ≠ 0) :
    Oriented (g.pull A) (A.tp.mv τ) := by
  refine ⟨h.lorentz.pull hA, ?_⟩
  rw [inv_pull_bil _ hA]
  exact h.neg

lemma future_pull {n : ℕ} {B : Mat d n} {x : X n} :
    Future (g.pull B) (B.tp.mv τ) x ↔ Future g τ (B.mv x) := by
  unfold Future
  rw [pull_bil, dotProduct_comm, dot_tp_mv]

lemma timelike_pull {n : ℕ} {B : Mat d n} {x : X n} :
    Timelike (g.pull B) (B.tp.mv τ) x ↔ Timelike g τ (B.mv x) := by
  unfold Timelike
  rw [pull_bil, dotProduct_comm, dot_tp_mv]

lemma lightlike_pull {n : ℕ} {B : Mat d n} {x : X n} :
    Lightlike (g.pull B) (B.tp.mv τ) x ↔ Lightlike g τ (B.mv x) := by
  unfold Lightlike
  rw [pull_bil, dotProduct_comm, dot_tp_mv]

lemma isTime_pull (hA : A.det ≠ 0) :
    IsTime (g.pull A) (A.tp.mv τ) (A.tp.mv σ) ↔ IsTime g τ σ := by
  unfold IsTime
  rw [timelike_pull, mv_neg, mv_inv_pull_mv _ hA]

lemma IsLorentz.inv (h : IsLorentz g) : IsLorentz g.inv := by
  have e : g.pull g.inv = g.inv :=
    ext_bil fun x y => (pull_bil ..).trans (h.isMetric.bil_inv_mv x y)
  rw [← e]
  exact h.pull h.isMetric.inv.det

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
