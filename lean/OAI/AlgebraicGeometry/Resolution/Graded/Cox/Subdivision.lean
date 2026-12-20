module

public import OAI.AlgebraicGeometry.Resolution.Graded.Cox.Ray
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Constructing a subdivision along a ray

For a ray `r/q`, extend each degree `cⱼ` by the coordinate `⌊cⱼ · r / q⌋`.
Replacing the radii `τ` by `(τ - r s, q s)` decreases each weight by `s` times
the remainder of the corresponding pairing. At each test take the largest `s` for
which the weights still bound the given values.

Existing active variables remain active, and some variable with positive remainder
is active. If such a variable was already active then `s = 0` and the active set
gains precisely the new auxiliary index.

`Subdivision.refinesComparisons` preserves componentwise bounds and `Frame.exists_ray_of_degree_neg`
reduces the number of conflicting pairs when a bound is still missing.
-/

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

variable {X J Γ T : Type*}

namespace Ray

section

variable (R : Ray T) [Fintype T]

/-- Additional degree coordinate: round down after pairing with the ray. -/
private def lift (a : T → ℤ) (o : Option T) : ℤ :=
  o.elim (dot a R.direction / R.denominator) a

private lemma height_lift (a : T → ℤ) :
    R.height (R.lift a) = dot a R.direction % R.denominator := by
  rw [height_apply]
  change dot a R.direction - R.denominator * (dot a R.direction / R.denominator) = _
  exact (Int.emod_def ..).symm

private lemma lift_zero : R.lift 0 = 0 := by
  ext (_ | t)
  · simp [lift, zero_dot]
  · rfl

private lemma lift_nonpos {a : T → ℤ} (ha : a ≤ 0) : R.lift a ≤ 0 := by
  rintro (_ | t)
  · change dot a R.direction / R.denominator ≤ 0
    apply Int.ediv_le_of_le_mul R.denominator_pos
    rw [zero_mul, dot_comm, ← dot_zero R.direction]
    exact dot_mono R.direction_nonneg ha
  · exact ha t

variable [AddCommGroup Γ]

/-- Change in radii at distance parameter `s`. -/
private def radii (radius : T → Γ) (s : Γ) (o : Option T) : Γ :=
  o.elim (R.denominator • s) fun t => radius t - R.direction t • s

private lemma dot_radii (a : Option T → ℤ) (radius : T → Γ) (s : Γ) :
    dot a (R.radii radius s) = dot (proj a) radius - R.height a • s := by
  rw [height_apply, sub_smul, sub_sub_eq_add_sub, add_comm, add_sub_assoc,
    mul_comm R.denominator, mul_smul]
  simp only [dot, Fintype.sum_option, radii, Option.elim_none, Option.elim_some, proj_apply,
    smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_assoc]

end

variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Increase a parameter until a positive-rate constraint is tight. -/
private lemma exists_tight [Module ℚ Γ] {I : Type*} [Finite I]
    (b v : I → Γ) (r : I → ℤ) (hb : v ≤ b) (hr : 0 ≤ r) (hp : ∃ i, 0 < r i) :
    ∃ s : Γ, 0 ≤ s ∧ (∀ i, v i ≤ b i - r i • s) ∧ ∃ i, 0 < r i ∧ v i = b i - r i • s := by
  let cost (i : I) := (r i : ℚ)⁻¹ • (b i - v i)
  obtain ⟨i, hi : 0 < r i, h⟩ :=
    Set.exists_min_image {i | 0 < r i} cost (Set.toFinite _) hp
  have eq (j : I) (hj : 0 < r j) : r j • cost j = b j - v j := by
    rw [← Int.cast_smul_eq_zsmul ℚ]
    exact smul_inv_smul₀ (Int.cast_ne_zero.mpr hj.ne') _
  refine ⟨cost i, ?_, ?_, i, hi, ?_⟩
  · apply (zsmul_le_zsmul_iff_right hi).mp
    rw [smul_zero, eq i hi]
    exact sub_nonneg.mpr (hb i)
  · intro j
    rcases (show (0 : ℤ) ≤ r j from hr j).eq_or_lt with h0 | hj
    · simpa [← h0] using hb j
    rw [le_sub_comm, ← eq j hj]
    exact zsmul_le_zsmul_right hj.le (h j hj)
  · rw [eq i hi, sub_sub_cancel]

/-- A rational ray gives a subdivision bounding the same log values. An integral
ray even preserves every coordinate weight. -/
public lemma exists_subdivision [Fintype J] [Fintype T] [Module ℚ Γ] (R : Ray T)
    {F : Frame X J Γ T} {v : X → J → Γ} (hb : F.Bounds v) :
    ∃ G : Frame X J Γ (Option T),
      Subdivision F v R G ∧ G.Bounds v ∧ G.Refines F ∧ (R.denominator = 1 →
        G.weight = F.weight) := by
  have : ∃ t, 0 < R.direction t := by
    by_contra! h
    exact R.direction_ne_zero (funext fun t => le_antisymm (h t) (R.direction_nonneg t))
  obtain ⟨t, ht⟩ := this

  let b (x : X) (i : J ⊕ T) := dot (F.character i) (F.radius x)
  let v₀ (x : X) : J ⊕ T → Γ := Sum.elim (v x) 0
  choose s hs bound hpos using fun x => exists_tight (b x) (v₀ x) (R.remainder F)
    (hb.le_dot x) (R.remainder_nonneg F) ⟨.inr t, ht⟩

  -- Candidate frame
  let G : Frame X J Γ (Option T) :=
    ⟨fun j => R.lift (F.degree j), fun x => R.radii (F.radius x) (s x)⟩
  let b' (x : X) (i : J ⊕ T) := b x i - R.remainder F i • s x

  -- Degree calculation
  have hp (i) : proj (G.character (embedIndex i)) = F.character i := by
    cases i with
    | inl j => rfl
    | inr u => exact proj_unit_some u
  have hd (i) : R.height (G.character (embedIndex i)) = R.remainder F i := by
    cases i with
    | inl j => exact R.height_lift (F.degree j)
    | inr u => exact R.height_unit_some u

  -- Comparison of weights
  have weight (x i) : dot (G.character (embedIndex i)) (G.radius x) = b' x i := by
    change dot _ (R.radii _ _) = _
    rw [dot_radii, hp, hd]
  have w (x j) : G.weight x j = b' x (.inl j) := weight x (.inl j)
  have radius (x u) : G.radius x (some u) = b' x (.inr u) :=
    (unit_dot _ _).symm.trans (weight x (.inr u))
  have radius_none (x) : G.radius x none = R.denominator • s x := rfl
  have down (x i) : b' x i ≤ b x i :=
    sub_le_self _ (zsmul_nonneg (hs x) (R.remainder_nonneg F i))

  -- Active sets
  have mem (x i) : embedIndex i ∈ G.active v x ↔ v₀ x i = b' x i := by
    rw [G.mem_active, weight]
    cases i <;> rfl
  have idle (x i) (hi : i ∈ F.active v x) (pos : 0 < R.remainder F i) : s x = 0 := by
    refine le_antisymm ?_ (hs x)
    apply (zsmul_le_zsmul_iff_right pos).mp
    have eq : v₀ x i = b x i := F.mem_active.mp hi
    rw [smul_zero, ← sub_self (b x i), le_sub_comm]
    exact (le_of_eq eq.symm).trans (bound x i)

  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · refine ⟨hp, hd, ?_, ?_, ?_, ?_⟩
    · intro x i hi
      refine (mem x i).mpr (le_antisymm (bound x i) ?_)
      exact (down x i).trans (F.mem_active.mp hi).symm.le
    · intro x
      obtain ⟨i, pos, eq⟩ := hpos x
      exact ⟨i, pos, (mem x i).mpr eq⟩
    · intro x i hi pos
      rw [G.inr_mem_active, radius_none, idle x i hi pos, smul_zero]
    · intro x hx i hi
      rw [G.inr_mem_active, radius_none] at hx
      have hs0 := (smul_eq_zero.mp hx).resolve_left R.denominator_pos.ne'
      refine F.mem_active.mpr ?_
      change v₀ x i = b x i
      rw [(mem x i).mp hi]
      simp [b', hs0]
  · constructor
    · rintro x (_ | u)
      · exact zsmul_nonneg (hs x) R.denominator_pos.le
      · rw [radius]
        exact bound x (.inr u)
    · intro x j
      rw [w]
      exact bound x (.inl j)
  · constructor
    · intro x j
      rw [w]
      exact down x (.inl j)
    · intro x hx
      have h := idle x (.inr t) (F.inr_mem_active.mpr (congrFun hx t)) ht
      change R.radii _ _ = _
      rw [hx, h]
      ext (_ | u) <;> simp [radii]
    · exact fun _ _ h => congrArg R.lift h
    · exact fun _ h => (congrArg R.lift h).trans R.lift_zero
    · exact fun _ h => R.lift_nonpos h
  · intro hq
    ext x j
    have : R.remainder F (.inl j) = 0 := by simp [remainder, hq]
    rw [w]
    dsimp only [b']
    rw [this, zero_smul, sub_zero]
    rfl

end Ray

namespace Subdivision

variable [Fintype T] [AddCommGroup Γ]
  {F : Frame X J Γ T} {v : X → J → Γ}
  {R : Ray T} {G : Frame X J Γ (Option T)}

public lemma radius_ne_zero_of_some (h : Subdivision F v R G) {x : X} {t : T}
    (ht : G.radius x (some t) ≠ 0) : F.radius x t ≠ 0 :=
  fun he => ht (h.embed_mem_active x (.inr t) he)

private lemma remainder_zero (h : Subdivision F v R G) {x : X} (hs : G.radius x none ≠ 0)
    {i} (hi : i ∈ F.active v x) : R.remainder F i = 0 :=
  le_antisymm (not_lt.mp fun hp => hs (h.star_mem_active x i hi hp)) (R.remainder_nonneg F i)

variable [Fintype J]

public lemma proj_dot (h : Subdivision F v R G) (d : J → ℤ) :
    proj (dot d G.degree) = dot d F.degree := by
  rw [map_dot]
  congr 1
  exact funext fun j => h.proj_character (.inl j)

/-- Clearing the ray denominator expresses the new degree in terms of
the old degrees and their rounding remainders. -/
public lemma denominator_mul_degree_none (h : Subdivision F v R G) (d : J → ℤ) :
    R.denominator * dot d G.degree none =
      dot (dot d F.degree) R.direction - dot d (fun j => R.remainder F (.inl j)) := by
  have hremainder : R.height (dot d G.degree) = dot d (fun j => R.remainder F (.inl j)) := by
    rw [map_dot]
    congr 1
    exact funext fun j => h.height_character (.inl j)
  rw [← hremainder, R.height_apply, h.proj_dot, sub_sub_cancel]

/--
Every admissible componentwise comparison persists under subdivision.

* The contribution of old degrees is nonnegative (when this direction occurs).
* Subtracting rounding errors cannot hurt by a full unit, since active
  coordinates round exactly and positive coefficients on inactive coordinates
  total at most one.
-/
private lemma persists (h : Subdivision F v R G) {d : J → ℤ} {x : X}
    (he : F.AdmissibleComparison v x d)
    (hd : ∀ t, F.radius x t ≠ 0 → 0 ≤ dot d F.degree t) :
    ∀ t, G.radius x t ≠ 0 → 0 ≤ dot d G.degree t := by
  intro t ht
  cases t with
  | some t =>
    rw [← proj_apply (dot d G.degree), h.proj_dot]
    exact hd t (h.radius_ne_zero_of_some ht)
  | none =>
    have main : 0 ≤ dot (dot d F.degree) R.direction := by
      refine Finset.sum_nonneg fun t _ => ?_
      by_cases h0 : F.radius x t = 0
      · have : R.direction t = 0 := h.remainder_zero ht (i := .inr t) h0
        rw [this, smul_zero]
      · exact zsmul_nonneg (R.direction_nonneg t) (hd t h0)

    have err : dot d (fun j => R.remainder F (.inl j)) < R.denominator := by
      obtain ⟨j, hj⟩ := he
      refine lt_of_le_of_lt (b := dot (unit j) (fun i => R.remainder F (.inl i))) ?_ ?_
      · refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : v x i = F.weight x i
        · dsimp only
          rw [h.remainder_zero ht (i := .inl i) hi, smul_zero, smul_zero]
        · exact mul_le_mul_of_nonneg_right (hj i hi) (R.remainder_nonneg F _)
      · rw [unit_dot]
        exact Int.emod_lt_of_pos _ R.denominator_pos

    have : -1 < dot d G.degree none := by
      apply (mul_lt_mul_iff_right₀ R.denominator_pos).mp
      rw [mul_neg_one, h.denominator_mul_degree_none]
      omega
    omega

/-- Keep comparison bounds from a previous stage. -/
public lemma refinesComparisons [LinearOrder Γ] (h : Subdivision F v R G)
    {T₀ : Type*} [Fintype T₀] {F₀ : Frame X J Γ T₀} {D : Set (J → ℤ)}
    (hb : F.Bounds v) (hr : F.Refines F₀)
    (hu : F.RefinesComparisons F₀ v D) : G.RefinesComparisons F₀ v D := by
  intro x d hd he hwt
  refine h.persists ?_ (hu x d hd he hwt)
  obtain ⟨j, hj⟩ := he
  refine ⟨j, fun i hi => hj i fun hi₀ => hi ?_⟩
  exact le_antisymm (hb.le_weight x i) ((hr.weight_le x i).trans hi₀.symm.le)

end Subdivision

namespace Frame

variable [Fintype J] [AddCommGroup Γ]

/-- Count simultaneous sign conflicts on supports of radii. -/
private def edges (F : Frame X J Γ T) (d : J → ℤ) : Set (T × T) :=
  {p | dot d F.degree p.1 < 0 ∧ 0 < dot d F.degree p.2 ∧
    ∃ x, F.radius x p.1 ≠ 0 ∧ F.radius x p.2 ≠ 0}

/-- Number of pairs of indices occurring in the same radius support on which
the compared degrees have strictly opposite signs. -/
public noncomputable def conflictCount (F : Frame X J Γ T) (d : J → ℤ) : ℕ :=
  (edges F d).ncard

variable [Fintype T] {F : Frame X J Γ T} {v : X → J → Γ}

/-- Choose a ray, supported on the conflict, that introduces no new conflict. -/
private lemma split_pair (a : T → ℤ) (i j : T) (hi : a i < 0) (hj : 0 < a j) :
    ∃ R : Ray T, R.denominator = 1 ∧ dot a R.direction = 0 ∧ ∀ t, 0 < R.direction t →
      t = i ∨ t = j := by
  let r := a j • unit i + (-a i) • unit j
  have h : 0 ≤ r := fun t =>
    add_nonneg (mul_nonneg hj.le (unit_nonneg _ t))
      (mul_nonneg (neg_nonneg.mpr hi.le) (unit_nonneg _ t))
  have hi' : 0 < r i :=
    add_pos_of_pos_of_nonneg (mul_pos hj (by simp [unit_self]))
      (mul_nonneg (neg_nonneg.mpr hi.le) (unit_nonneg _ i))
  have hn : r ≠ 0 := fun e => hi'.ne' (congrFun e i)
  refine ⟨⟨1, r, one_pos, h, hn⟩, rfl, ?_, ?_⟩
  · change dot a r = 0
    rw [dot_add, dot_smul, dot_smul, dot_unit, dot_unit]
    simp [mul_comm]
  · intro t ht
    by_contra! hne
    apply ht.ne'
    change r t = 0
    simp only [r, Pi.add_apply, Pi.smul_apply, unit_of_ne hne.1, unit_of_ne hne.2,
      smul_zero, add_zero]

private lemma split {d : J → ℤ} {i j : T} (he : (i, j) ∈ edges F d) (v : X → J → Γ) :
    ∃ R : Ray T, R.denominator = 1 ∧
      ∀ G, Subdivision F v R G → G.conflictCount d < F.conflictCount d := by
  obtain ⟨R, hq, hw, hs⟩ := split_pair (dot d F.degree) i j he.1 he.2.1
  refine ⟨R, hq, ?_⟩
  intro G step
  have noRemainder (j : J) : R.remainder F (.inl j) = 0 := by simp [Ray.remainder, hq]
  have endpt : dot d G.degree none = 0 := by
    have := step.denominator_mul_degree_none d
    rw [hw, show (fun j => R.remainder F (.inl j)) = 0 from funext noRemainder,
      dot_zero, sub_zero, hq, one_mul] at this
    exact this
  have keep (t) : dot d G.degree (some t) = dot d F.degree t :=
    congrFun (step.proj_dot d) t
  -- Remaining edges inject into the previous edges.
  let both (p : T × T) := (some p.1, some p.2)
  have sub : edges G d ⊆ both '' edges F d := by
    rintro ⟨a, b⟩ ⟨ha, hb, x, hx₁, hx₂⟩
    obtain _ | a := a
    · exact (ha.ne endpt).elim
    obtain _ | b := b
    · exact (hb.ne' endpt).elim
    refine ⟨(a, b), ?_, rfl⟩
    exact ⟨(keep a).symm.trans_lt ha, hb.trans_eq (keep b), x,
      step.radius_ne_zero_of_some hx₁, step.radius_ne_zero_of_some hx₂⟩
  -- And the chosen edge disappears: every test now has a zero on one of its endpoints.
  have gone : both (i, j) ∉ edges G d := by
    rintro ⟨_, _, x, hi, hj⟩
    obtain ⟨t, ht, hact⟩ := step.exists_active_pos_remainder x
    cases t with
    | inl j => exact ht.ne' (noRemainder j)
    | inr t =>
      rcases hs t ht with rfl | rfl
      · exact hi hact
      · exact hj hact
  unfold conflictCount
  refine lt_of_lt_of_le (b := (both '' edges F d).ncard) ?_ (Set.ncard_image_le (Set.toFinite _))
  exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset sub).mpr
    ⟨_, Set.mem_image_of_mem both he, gone⟩)

/-- A negative degree on the radius support, despite a nonnegative weight,
yields an integral ray whose subdivision strictly decreases the conflict count. -/
public lemma exists_ray_of_degree_neg [LinearOrder Γ] [IsOrderedAddMonoid Γ] {d : J → ℤ}
    (hb : F.Bounds v) {x : X} {i : T} (hi : F.radius x i ≠ 0) (hw : 0 ≤ dot d (F.weight x))
    (hneg : dot d F.degree i < 0) :
    ∃ R : Ray T, R.denominator = 1 ∧
      ∀ G, Subdivision F v R G → G.conflictCount d < F.conflictCount d := by
  suffices ∃ j, F.radius x j ≠ 0 ∧ 0 < dot d F.degree j by
    obtain ⟨j, hj, hpos⟩ := this
    exact split (i := i) (j := j) ⟨hneg, hpos, x, hi, hj⟩ v
  by_contra! hn
  rw [dot_weight] at hw
  apply hw.not_gt
  refine Finset.sum_neg' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · by_cases hj : F.radius x j = 0
    · rw [hj, smul_zero]
    rw [← neg_nonneg, ← neg_smul]
    exact zsmul_nonneg (hb.radius_nonneg x j) (neg_nonneg.mpr (hn j hj))
  · rw [← neg_pos, ← neg_smul]
    exact zsmul_pos ((hb.radius_nonneg x i).lt_of_ne' hi) (neg_pos.mpr hneg)

end Frame

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
