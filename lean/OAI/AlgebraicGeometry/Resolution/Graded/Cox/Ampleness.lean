module

public import OAI.AlgebraicGeometry.Resolution.Graded.Cox.Ray
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Range

/-!
# Ampleness through a combinatorial modification

The active monoids of an ample frame simultaneously contain a translated
dilation of any finite set of characters. This implies that their lattices
have full rank (`Frame.Ample.fullRank`). Negative multiples of the coordinate
axes provide ampleness initially (`Frame.Anchored.ample`).

Ray subdivision preserves ampleness (`Frame.Ample.subdivide`). When the
active characters generate the whole lattice, ampleness yields monomials
of a common negative degree at every test (`Frame.Ample.hasAmpleDegree`).
-/

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

private lemma pos_bound {I : Type*} [Finite I] (f : I → ℤ) :
    ∃ M : ℤ, 0 < M ∧ ∀ i, f i ≤ M := by
  obtain ⟨m, hm⟩ := Finite.bddAbove_range f
  exact ⟨max 1 m, by omega, fun i => (hm (Set.mem_range_self i)).trans (le_max_right ..)⟩

private lemma zsmul_mem_of_nonneg {A : Type*} [AddCommGroup A] {S : AddSubmonoid A}
    {a : A} {n : ℤ} (ha : a ∈ S) (hn : 0 ≤ n) : n • a ∈ S := by
  rw [← Int.toNat_of_nonneg hn, natCast_zsmul]
  exact S.nsmul_mem ha _

variable {X J Γ T : Type*} [Fintype T] [AddCommGroup Γ]

namespace Frame

variable (F : Frame X J Γ T) (v : X → J → Γ)

/-- Monoid of active characters. -/
private noncomputable def effective (x : X) : AddSubmonoid (T → ℤ) :=
  AddSubmonoid.closure (F.character '' F.active v x)

private lemma character_effective {x : X} {i : J ⊕ T} (hi : i ∈ F.active v x) :
    F.character i ∈ F.effective v x :=
  AddSubmonoid.subset_closure (Set.mem_image_of_mem _ hi)

private lemma effective_le_lattice (x : X) :
    F.effective v x ≤ (F.activeLattice v x).toAddSubmonoid :=
  AddSubgroup.le_closure_toAddSubmonoid _

/-- Absorb a configuration of characters into the active monoids around a common
strictly negative degree, allowing a common denominator. -/
private def Absorbs (A : Set (T → ℤ)) : Prop :=
  ∃ (θ : T → ℤ) (n : ℤ), (∀ t, θ t < 0) ∧ 0 < n ∧
    ∀ x : X, ∀ a ∈ A, θ - n • a ∈ F.effective v x

/-- Any finite list of characters can be simultaneously absorbed: there exist a
strictly negative degree θ and a positive integer n such that θ − n • a is a
nonnegative integer combination of active characters at every x, for each a on the list. -/
public def Ample : Prop :=
  ∀ A, A.Finite → F.Absorbs v A

variable {F v}

public lemma Ample.fullRank (h : F.Ample v) : F.FullRank v := by
  intro x a
  obtain ⟨θ, n, -, hn, he⟩ := h {0, a} ((Set.finite_singleton a).insert 0)
  refine ⟨n, hn, ?_⟩
  have h₀ := F.effective_le_lattice v x (he x 0 (by simp))
  have h₁ := F.effective_le_lattice v x (he x a (by simp))
  simpa using (F.activeLattice v x).sub_mem h₀ h₁

public lemma Anchored.ample (h : F.Anchored v) : F.Ample v := by
  obtain ⟨m, hm, he⟩ := h
  intro A hA
  have : Finite A := hA
  obtain ⟨M, hM, hb⟩ := pos_bound fun p : A × T => -p.1.val p.2
  let c : T → ℤ := fun _ => M
  refine ⟨(-m) • c, m, fun _ => mul_neg_of_neg_of_pos (neg_lt_zero.mpr hm) hM, hm, ?_⟩
  intro x a ha
  have eq : (-m) • c - m • a = dot (c + a) ((-m) • unit) := by
    rw [dot_smul, dot_units, smul_add, neg_smul m a, sub_eq_add_neg]
  rw [eq]
  refine (F.effective v x).sum_mem fun t _ => zsmul_mem_of_nonneg ?_ ?_
  · obtain ⟨j, hj, hj'⟩ := he x t
    rw [Pi.smul_apply, ← hj]
    exact F.character_effective v (F.inl_mem_active.mpr hj')
  · exact neg_le_iff_add_nonneg.mp (hb (⟨a, ha⟩, t))

end Frame

/-!
## Preservation by a step

We lift old characters along the graph of height zero. The active monoids lift into
the new active monoids.

First treat a configuration in the halfspace of nonpositive height. For each possible
choice of a new active character of positive height, retract the configuration
to the graph by shifting each character in that direction. Apply old
ampleness to all the retracted configurations at once (clearing denominators
uniformly). Then the retracted
characters are absorbed, so the original characters are absorbed too.

Finally a general finite configuration can be moved into that halfspace by
adding a large multiple of the new auxiliary unit vector. After absorption we translate
the common degree back; it remains strictly negative.
-/

namespace Ray

variable (R : Ray T)

/-- Lift a character along the graph, scaled by q. -/
private def graphLift : (T → ℤ) →+ (Option T → ℤ) :=
  AddMonoidHom.mk' (fun a t => Option.elim t (dot a R.direction) (R.denominator • a)) (fun a b => by
    funext t
    rw [add_dot, smul_add]
    cases t <;> rfl)

private lemma proj_graphLift (a : T → ℤ) : proj (R.graphLift a) = R.denominator • a := rfl

private lemma height_graphLift (a : T → ℤ) : R.height (R.graphLift a) = 0 := by
  rw [height_apply, proj_graphLift, smul_dot]
  exact sub_self _

private lemma graphLift_neg (a : T → ℤ) (ha : ∀ t, a t < 0) :
    ∀ t, R.graphLift a t < 0 := by
  rintro (_ | t)
  · change dot a R.direction < 0
    obtain ⟨t, ht⟩ := Function.ne_iff.mp R.direction_ne_zero
    exact Finset.sum_neg' (fun i _ => mul_nonpos_of_nonpos_of_nonneg (ha i).le
      (R.direction_nonneg i))
      ⟨t, Finset.mem_univ _, mul_neg_of_neg_of_pos (ha t) ((R.direction_nonneg t).lt_of_ne' ht)⟩
  · exact mul_neg_of_pos_of_neg R.denominator_pos (ha t)

/-- Every character on the graph, multiplied by q, is a lift. -/
private lemma graphLift_proj (a : Option T → ℤ) (ha : R.height a = 0) :
    R.graphLift (proj a) = R.denominator • a := by
  apply R.eq_of_proj_height
  · rw [proj_graphLift, map_zsmul]
  · rw [height_graphLift, map_zsmul, ha, smul_zero]

end Ray

variable {R : Ray T} {F : Frame X J Γ T} {G : Frame X J Γ (Option T)}
  {v : X → J → Γ}

namespace Subdivision

private lemma graphLift_character (hs : Subdivision F v R G) (i : J ⊕ T) :
    R.graphLift (F.character i) = R.denominator • G.character (embedIndex i) +
      R.remainder F i • unit none := by
  apply R.eq_of_proj_height
  · rw [R.proj_graphLift, map_add, map_zsmul, map_zsmul, proj_unit_none,
      smul_zero, add_zero, hs.proj_character]
  · rw [R.height_graphLift, map_add, map_zsmul, map_zsmul, hs.height_character, R.height_unit_none]
    simp [mul_comm]

private lemma graphLift_effective (hs : Subdivision F v R G) (x : X) {a : T → ℤ}
    (ha : a ∈ F.effective v x) : R.graphLift a ∈ G.effective v x := by
  suffices F.effective v x ≤ (G.effective v x).comap R.graphLift from this ha
  apply AddSubmonoid.closure_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  change R.graphLift _ ∈ G.effective v x
  rw [hs.graphLift_character]
  refine (G.effective v x).add_mem ?_ ?_
  · exact zsmul_mem_of_nonneg (G.character_effective v (hs.embed_mem_active x i hi)) R.denominator_pos.le
  · rcases (R.remainder_nonneg F i).eq_or_lt with hi' | hi'
    · rw [← hi', zero_smul]
      exact (G.effective v x).zero_mem
    · exact zsmul_mem_of_nonneg (G.character_effective v (hs.star_mem_active x i hi hi')) hi'.le

/-- Retract `a` to the graph along an active character `i` with positive remainder.
The positive integer `d` is divisible by the height of `i`. -/
private lemma retract (v : X → J → Γ) (a : Option T → ℤ) (ha : R.height a ≤ 0)
    (i : J ⊕ Option T) (hi : 0 < R.height (G.character i))
    (d : ℤ) (hd : 0 < d) (hdvd : R.height (G.character i) ∣ d) :
    ∃ b : T → ℤ, ∀ x, i ∈ G.active v x →
      R.graphLift b - (R.denominator * d) • a ∈ G.effective v x := by
  obtain ⟨e, he⟩ := hdvd
  let w := e * -R.height a
  have hw : 0 ≤ w := by
    rw [he] at hd
    exact mul_nonneg ((mul_pos_iff_of_pos_left hi).mp hd).le (neg_nonneg.mpr ha)
  have hgraph : R.height (d • a + w • G.character i) = 0 := by
    rw [map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm w]
    dsimp only [w]
    rw [← mul_assoc _ e, ← he, mul_neg, add_neg_cancel]
  refine ⟨proj (d • a + w • G.character i), fun x hx => ?_⟩
  rw [R.graphLift_proj _ hgraph, smul_add, mul_smul R.denominator d, add_sub_cancel_left]
  exact zsmul_mem_of_nonneg (zsmul_mem_of_nonneg
    (G.character_effective v hx) hw) R.denominator_pos.le

private lemma absorbs_of_nonpos [Fintype J] (hs : Subdivision F v R G) (h : F.Ample v)
    (A : Set (Option T → ℤ)) (hA : A.Finite) (ha : ∀ a ∈ A, R.height a ≤ 0) :
    G.Absorbs v A := by
  classical
  have : Finite A := hA
  let I := {i // 0 < R.height (G.character i)}
  let d := ∏ i : I, R.height (G.character i.val)
  have hd : 0 < d := Finset.prod_pos (fun i _ => i.property)
  -- Choose old characters for each pair of new character and hit.
  choose b hb using fun p : A × I =>
    retract v _ (ha _ p.1.property) _ p.2.property d hd
      (Finset.dvd_prod_of_mem (fun i : I => R.height (G.character i.val)) (Finset.mem_univ p.2))
  obtain ⟨θ, n, hθ, hn, he⟩ := h _ (Set.finite_range b)
  refine ⟨R.graphLift θ, n * (R.denominator * d), R.graphLift_neg _ hθ,
    mul_pos hn (mul_pos R.denominator_pos hd), ?_⟩
  intro x a hax
  obtain ⟨j, hj, hjx⟩ := hs.exists_active_pos_remainder x
  let p : A × I := (⟨a, hax⟩, ⟨embedIndex j, (hs.height_character j).symm ▸ hj⟩)
  have h₁ := hs.graphLift_effective x (he x _ (Set.mem_range_self p))
  have h₂ := zsmul_mem_of_nonneg (hb p x hjx) hn.le
  rw [map_sub, map_zsmul] at h₁
  rw [smul_sub] at h₂
  rw [mul_smul]
  simpa only [sub_add_sub_cancel] using (G.effective v x).add_mem h₁ h₂

end Subdivision

namespace Frame

public lemma Ample.subdivide [Fintype J] (h : F.Ample v) (hs : Subdivision F v R G) :
    G.Ample v := by
  intro A hA
  have : Finite A := hA
  obtain ⟨M, hM, hb⟩ := pos_bound fun a : A => R.height a
  let e := M • unit (none : Option T)
  have hnonpos : ∀ b ∈ ((e + ·) '' A), R.height b ≤ 0 := by
    rintro _ ⟨a, ha, rfl⟩
    rw [map_add, map_zsmul, R.height_unit_none, smul_eq_mul, mul_neg]
    exact neg_add_nonpos_iff.mpr ((hb ⟨a, ha⟩).trans
      (le_mul_of_one_le_right hM.le (Int.add_one_le_iff.mpr R.denominator_pos)))
  obtain ⟨θ, n, hθ, hn, he⟩ := hs.absorbs_of_nonpos h _ (hA.image _) hnonpos
  refine ⟨θ - n • e, n, fun t => sub_neg.mpr ?_, hn, ?_⟩
  · exact (hθ t).trans_le (mul_nonneg hn.le (mul_nonneg hM.le (unit_nonneg none t)))
  · intro x a ha
    rw [sub_sub, ← smul_add]
    exact he x _ ⟨a, ha, rfl⟩

/-!
## Monomials of a common ample degree

For each active set, use integral generation to lift the basis characters. Choose a
nonnegative monomial large enough on the active set to cover negatives in
all compensating shifts. Apply ampleness to the list of all their degrees.
-/

variable [Fintype J]

private lemma lift_of_effective {x : X} {a : T → ℤ} (ha : a ∈ F.effective v x) :
    ∃ b : J ⊕ T → ℤ, 0 ≤ b ∧ (∀ i, i ∉ F.active v x → b i = 0) ∧ dot b F.character = a := by
  induction ha using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨j, hj, rfl⟩ := ha
    exact ⟨unit j, unit_nonneg j, fun _ hi => unit_of_ne (ne_of_mem_of_not_mem hj hi).symm,
      unit_dot ..⟩
  | zero => exact ⟨0, le_rfl, fun _ _ => rfl, zero_dot _⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨b, hb, hb', rfl⟩ := ih₁
    obtain ⟨c, hc, hc', rfl⟩ := ih₂
    refine ⟨b + c, add_nonneg hb hc, fun i hi => ?_, add_dot ..⟩
    simp [hb' i hi, hc' i hi]

private lemma lift_of_lattice {x : X} {a : T → ℤ} (ha : a ∈ F.activeLattice v x) :
    ∃ b : J ⊕ T → ℤ, (∀ i, i ∉ F.active v x → b i = 0) ∧ dot b F.character = a := by
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨j, hj, rfl⟩ := ha
    exact ⟨unit j, fun _ hi => unit_of_ne (ne_of_mem_of_not_mem hj hi).symm, unit_dot ..⟩
  | zero => exact ⟨0, fun _ _ => rfl, zero_dot _⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨b, hb, rfl⟩ := ih₁
    obtain ⟨c, hc, rfl⟩ := ih₂
    refine ⟨b + c, fun i hi => ?_, add_dot ..⟩
    simp [hb i hi, hc i hi]
  | neg _ _ ih =>
    obtain ⟨b, hb, rfl⟩ := ih
    exact ⟨-b, fun i hi => by simp [hb i hi], map_neg (dotHom _) _⟩

/-- One character per active set. Any degree absorbing it admits an ample monomial there. -/
private lemma GeneratesLattice.exists_reserve (hf : F.GeneratesLattice v) (x : X) :
    ∃ a : T → ℤ, ∀ y, F.active v y = F.active v x →
      ∀ (θ : T → ℤ) (n : ℤ), 0 < n → θ - n • a ∈ F.effective v y →
        Nonempty (F.AmpleMonomial v y θ) := by
  classical
  -- Choose lifts of basis characters at x. Choose a reserve exponent c for all shifts.
  choose l hl hdeg using fun t =>
    lift_of_lattice (show unit t ∈ F.activeLattice v x from hf x ▸ AddSubgroup.mem_top _)
  obtain ⟨M, hM, hb⟩ := pos_bound fun p : (J ⊕ T) × (J ⊕ T) => dot (F.character p.1) l p.2
  let c := fun i => if i ∈ F.active v x then M else 0
  have hc : 0 ≤ c := by
    intro i
    dsimp only [c]
    split
    · exact hM.le
    · exact le_rfl
  have hc' (i) : dot (F.character i) l ≤ c := by
    intro j
    dsimp only [c]
    split
    · exact hb (i, j)
    · rename_i hj
      rw [dot_apply, show (fun t => l t j) = 0 from funext fun t => hl t j hj, dot_zero]
  refine ⟨dot c F.character, ?_⟩
  -- Assumed absorption of this character lets us add n copies of the reserve to the pivot.
  intro y hy θ n hn he
  obtain ⟨b, hb₀, hb', hbdeg⟩ := lift_of_effective he
  have hle : c ≤ b + n • c := fun i =>
    (le_mul_of_one_le_left (hc i) (Int.add_one_le_iff.mpr hn)).trans
      (le_add_of_nonneg_left (hb₀ i))
  refine ⟨{
    pivot := b + n • c
    lift := l
    pivot_nonneg := hc.trans hle
    pivot_supported := fun i hi => by simp [hb' i hi, c, ← hy, hi]
    pivot_degree := by rw [add_dot, hbdeg, smul_dot, sub_add_cancel]
    lift_supported := by rw [hy]; exact hl
    lift_degree := hdeg
    shifted_nonneg := fun i => ?_
  }⟩
  rw [← add_sub_assoc, sub_nonneg]
  exact (hc' i).trans (hle.trans (le_add_of_nonneg_right (unit_nonneg _)))

/-- If every character lattice is generated integrally, ampleness gives a common
strictly negative degree with active monomials at all tests. -/
public lemma Ample.hasAmpleDegree (h : F.Ample v) (hf : F.GeneratesLattice v) : F.HasAmpleDegree v := by
  -- Only need one character per active set.
  choose rep hrep using fun S : Set.range (F.active v) => S.property
  choose a ha using fun S => hf.exists_reserve (rep S)
  obtain ⟨θ, n, hθ, hn, he⟩ := h _ (Set.finite_range a)
  refine ⟨θ, hθ, fun x => ?_⟩
  let S : Set.range (F.active v) := ⟨_, x, rfl⟩
  exact ha S x (hrep S).symm θ n hn (he x _ (Set.mem_range_self S))

end Frame

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
