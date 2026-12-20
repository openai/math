module

public import Mathlib.Data.Prod.Lex
public import OAI.AlgebraicGeometry.Resolution.Graded.Cox.Ray
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Decreasing the active lattice index

Assume the active characters span at each test up to finite index, and the
worst such index is greater than one. We choose a ray such that stepping
strictly decreases

```
  (worst index, number of distinct active sets with worst index)
```

lexicographically. At one test realizing the worst index, take a nonzero
character of the finite quotient into `ZMod q`; writing it as pairing
against `r ∈ [0,q)^T` gives the ray `r/q`. The active variables there have
zero remainder, forcing the step to be non-idle (new auxiliary inactive).

The key lemma `Subdivision.index_comparison` applies pointwise for any small ray:
the index does not increase, and equality implies the step is idle there.
Geometrically, on a non-idle step the old active lattice lifts into the
hyperplane `height = 0`, and we gain a generator at positive height `height < q`.
One sees the strict index drop directly by injecting quotient sets.

On an idle step the active set simply gains the new auxiliary. Thus across
all tests where the worst index persists, the new active set is determined
by the old one; and this old one cannot be the worst set we chose to start.
This gives strict descent even if the worst index has not changed.
-/

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

variable {X J Γ T : Type*} [AddCommGroup Γ] [Fintype T]

namespace Frame

section

variable (F : Frame X J Γ T) (v : X → J → Γ)

private noncomputable def index (x : X) : ℕ := (F.activeLattice v x).index

private noncomputable def maxIndex : ℕ := ⨆ x, F.index v x

private def worst : Set (Set (J ⊕ T)) :=
  F.active v '' {x | F.index v x = F.maxIndex v}

/-- Lexicographic measure: worst index and number of active sets attaining it. -/
public noncomputable def indexPair : ℕ ×ₗ ℕ :=
  toLex (F.maxIndex v, (F.worst v).ncard)

private lemma bounded_index [Fintype J] : BddAbove (Set.range (F.index v)) := by
  let f (s : Set (J ⊕ T)) := (AddSubgroup.closure (F.character '' s)).index
  exact (Set.finite_range f).bddAbove.mono (Set.range_comp_subset_range (F.active v) f)

private lemma le_maxIndex [Fintype J] (x : X) : F.index v x ≤ F.maxIndex v :=
  le_ciSup (F.bounded_index v) x

end

variable {F : Frame X J Γ T} {v : X → J → Γ}

private lemma FullRank.finite (hs : F.FullRank v) (x : X) :
    Finite ((T → ℤ) ⧸ F.activeLattice v x) := by
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro z
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  obtain ⟨n, hn, h⟩ := hs x a
  refine isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n, hn.ne', ?_⟩
  rw [← map_zsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr h

private lemma FullRank.exists_worst [Fintype J] (hs : F.FullRank v) (hne : ¬ F.GeneratesLattice v) :
    ∃ x, F.index v x = F.maxIndex v ∧ 1 < F.index v x := by
  obtain ⟨y, hy⟩ := not_forall.mp hne
  have := hs.finite y
  have hpos : 0 < F.index v y := Nat.card_pos
  have hne' : F.index v y ≠ 1 := mt AddSubgroup.index_eq_one.mp hy
  have hm : 1 < F.maxIndex v := lt_of_lt_of_le (by omega) (F.le_maxIndex v y)
  obtain ⟨x, hx⟩ : F.maxIndex v ∈ Set.range (F.index v) :=
    Nat.sSup_mem ⟨_, y, rfl⟩ (F.bounded_index v)
  exact ⟨x, hx, hx.symm ▸ hm⟩

/-- Project to a cyclic factor. Compare the multiplicative argument in
`Mathlib/GroupTheory/FiniteAbelian/Duality.lean`
(copyright 2024 Michael Stoll; author: Michael Stoll; Apache-2.0). -/
private lemma cyclic_character {A : Type*} [AddCommGroup A] [Finite A]
    {a : A} (ha : a ≠ 0) :
    ∃ q : ℕ, 0 < q ∧ ∃ f : A →+ ZMod q, f a ≠ 0 := by
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let iso := e.trans (DirectSum.addEquivProd _)
  have : ∃ i, iso a i ≠ 0 := by
    by_contra! h
    apply ha
    apply iso.injective
    rw [map_zero]
    exact funext h
  obtain ⟨i, hi⟩ := this
  let proj := Pi.evalAddMonoidHom (fun j => ZMod (n j)) i
  exact ⟨n i, zero_lt_one.trans (hn i), proj.comp iso.toAddMonoidHom, hi⟩

private lemma FullRank.exists_ray (hs : F.FullRank v) {x : X} (hx : 1 < F.index v x) :
    ∃ R : Ray T, R.InUnitBox ∧ ∀ i ∈ F.active v x, R.remainder F i = 0 := by
  have := hs.finite x
  have : Nontrivial ((T → ℤ) ⧸ F.activeLattice v x) :=
    Finite.one_lt_card_iff_nontrivial.mp hx
  obtain ⟨z, hz⟩ := exists_ne (0 : (T → ℤ) ⧸ F.activeLattice v x)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  obtain ⟨q, hq, f, hf⟩ := cyclic_character hz
  have : NeZero q := ⟨hq.ne'⟩
  let g := f.comp (QuotientAddGroup.mk' _)
  let r : T → ℤ := fun t => (g (unit t)).val
  have hr (b : T → ℤ) : ((dot b r : ℤ) : ZMod q) = g b := by
    calc
      _ = dot b (fun t => (r t : ZMod q)) := map_dot (Int.castAddHom _) b r
      _ = dot b (fun t => g (unit t)) := by simp [r]
      _ = g b := by rw [← map_dot, dot_units]
  have hrne : r ≠ 0 := by
    intro h
    apply hf
    change g a = 0
    rw [← hr, h, dot_zero, Int.cast_zero]
  let R : Ray T :=
    { denominator := q
      direction := r
      denominator_pos := Int.natCast_pos.mpr hq
      direction_nonneg := fun _ => Int.natCast_nonneg _
      direction_ne_zero := hrne }
  have hsmall : R.InUnitBox := fun _ => Int.ofNat_lt.mpr (ZMod.val_lt _)
  refine ⟨R, hsmall, fun i hi => ?_⟩
  rw [R.remainder_eq hsmall]
  apply Int.emod_eq_zero_of_dvd
  change (q : ℤ) ∣ dot (F.character i) r
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hr]
  have hzero : QuotientAddGroup.mk' (F.activeLattice v x) (F.character i) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (F.character_mem_activeLattice v hi)
  simp only [g, AddMonoidHom.comp_apply, hzero, map_zero]

end Frame

variable {F : Frame X J Γ T} {v : X → J → Γ} {R : Ray T}
    {G : Frame X J Γ (Option T)}

namespace Subdivision

variable {x : X}

/-- An old lattice vector lifts to a new lattice vector. On a non-idle step
we may take the lift at height zero. -/
private lemma lift_lattice (h : Subdivision F v R G) {c : T → ℤ} (hc : c ∈ F.activeLattice v x) :
    ∃ b ∈ G.activeLattice v x, proj b = c ∧
      (Sum.inr none ∉ G.active v x → R.height b = 0) := by
  induction hc using AddSubgroup.closure_induction with
  | mem c hc =>
    obtain ⟨i, hi, rfl⟩ := hc
    refine ⟨_, G.character_mem_activeLattice v (h.embed_mem_active _ _ hi),
      h.proj_character i, fun hni => ?_⟩
    rw [h.height_character]
    exact le_antisymm (le_of_not_gt (mt (h.star_mem_active _ _ hi) hni)) (R.remainder_nonneg F i)
  | zero => exact ⟨0, zero_mem _, map_zero _, fun _ => map_zero _⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨b, hb, rfl, ib⟩ := ih
    obtain ⟨d, hd, rfl, jd⟩ := jh
    exact ⟨b + d, add_mem hb hd, map_add _ _ _, fun hn => by
      rw [map_add, ib hn, jd hn, add_zero]⟩
  | neg _ _ ih =>
    obtain ⟨b, hb, rfl, ib⟩ := ih
    exact ⟨-b, neg_mem hb, map_neg _ _, fun hn => by rw [map_neg, ib hn, neg_zero]⟩

/-- A short lift is itself in the lattice. If it has nonzero height, the
step must be idle here. -/
private lemma short (h : Subdivision F v R G) {a : Option T → ℤ}
    (ha : proj a ∈ F.activeLattice v x) (hshort : |R.height a| < R.denominator) :
    a ∈ G.activeLattice v x ∧ (R.height a ≠ 0 → Sum.inr none ∈ G.active v x) := by
  obtain ⟨b, hb, heq, hδ⟩ := h.lift_lattice ha
  by_cases hs : Sum.inr none ∈ G.active v x
  · -- adjust the lift by the active auxiliary
    refine ⟨?_, fun _ => hs⟩
    have he : a = b + (a none - b none) • unit none := by
      funext i
      cases i with
      | none => simp [unit_self]
      | some t =>
        rw [Pi.add_apply, Pi.smul_apply, unit_of_ne (by simp), smul_zero, add_zero]
        exact congrFun heq.symm t
    rw [he]
    exact add_mem hb ((G.activeLattice v x).zsmul_mem (G.character_mem_activeLattice v hs) _)
  · -- difference in heights is divisible by q but small
    have hdvd : R.denominator ∣ R.height a := by
      refine ⟨b none - a none, ?_⟩
      have hb' := hδ hs
      rw [R.height_apply, heq, sub_eq_zero] at hb'
      rw [R.height_apply, hb', mul_sub]
    have hz := Int.eq_zero_of_abs_lt_dvd hdvd hshort
    have he := R.eq_of_proj_height heq ((hδ hs).trans hz.symm)
    exact ⟨he ▸ hb, fun hn => (hn hz).elim⟩

/-- Normalize a representative modulo a lattice vector of positive height. -/
private lemma normalized {b : Option T → ℤ} (hb : b ∈ G.activeLattice v x)
    (hpos : 0 < R.height b) (z : (Option T → ℤ) ⧸ G.activeLattice v x) :
    ∃ a, QuotientAddGroup.mk' _ a = z ∧ 0 ≤ R.height a ∧ R.height a < R.height b := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  refine ⟨a - (R.height a / R.height b) • b, ?_, ?_⟩
  · have : QuotientAddGroup.mk' (G.activeLattice v x) b = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hb
    rw [map_sub, map_zsmul, this, smul_zero, sub_zero]
  · rw [map_sub, map_zsmul, smul_eq_mul, mul_comm, ← Int.emod_def]
    exact ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩

private lemma index_comparison (h : Subdivision F v R G) (hs : F.FullRank v)
    (hsmall : R.InUnitBox) (x : X) :
    G.index v x ≤ F.index v x ∧
    (G.index v x = F.index v x → Sum.inr none ∈ G.active v x) := by
  obtain ⟨i, hi, ha⟩ := h.exists_active_pos_remainder x
  let b := G.character (embedIndex i)
  have hb := G.character_mem_activeLattice v ha
  have hp : 0 < R.height b := (h.height_character i).symm ▸ hi
  have hq : R.height b < R.denominator := (h.height_character i).symm ▸ R.remainder_lt hsmall F i
  choose rep class_rep nonneg lt using normalized hb hp
  let f := fun z => QuotientAddGroup.mk' (F.activeLattice v x) (proj (rep z))
  -- Project chosen short representatives. If their projections agree
  -- modulo the old lattice, their difference is in the new lattice.
  have hinj : Function.Injective f := by
    intro z w heq
    have hmem : proj (rep z - rep w) ∈ F.activeLattice v x := by
      rw [map_sub]
      exact QuotientAddGroup.eq_iff_sub_mem.mp heq
    have hlt : |R.height (rep z - rep w)| < R.denominator := by
      rw [map_sub]
      refine lt_trans (abs_sub_lt_iff.mpr ⟨?_, ?_⟩) hq
      · exact (sub_le_self _ (nonneg w)).trans_lt (lt z)
      · exact (sub_le_self _ (nonneg z)).trans_lt (lt w)
    rw [← class_rep z, ← class_rep w]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (h.short hmem hlt).1
  have := hs.finite x
  refine ⟨Nat.card_le_card_of_injective f hinj, fun he => ?_⟩
  -- Equality forces a normalized representative to hit the projection
  -- of b; their difference has short, strictly positive height.
  obtain ⟨z, hz⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, he⟩).surjective
    (QuotientAddGroup.mk' _ (proj b))
  have hm : proj (b - rep z) ∈ F.activeLattice v x := by
    rw [map_sub]
    exact QuotientAddGroup.eq_iff_sub_mem.mp hz.symm
  have hp : 0 < R.height (b - rep z) := by rw [map_sub]; exact sub_pos.mpr (lt z)
  apply (h.short hm ?_).2 hp.ne'
  rw [abs_of_pos hp, map_sub]
  exact (sub_le_self _ (nonneg z)).trans_lt hq

private lemma active_eq (h : Subdivision F v R G)
    (hstar : Sum.inr none ∈ G.active v x) :
    G.active v x = insert (Sum.inr none) (embedIndex '' F.active v x) := by
  apply Set.Subset.antisymm
  · have hmem (i : J ⊕ T) (hi : embedIndex i ∈ G.active v x) :
        embedIndex i ∈ insert (Sum.inr none) (embedIndex '' F.active v x) :=
      Or.inr ⟨i, h.active_of_star_mem_active x hstar i hi, rfl⟩
    rintro (j | (_ | t))
    · exact hmem (.inl j)
    · exact fun _ => Or.inl rfl
    · exact hmem (.inr t)
  · rintro _ (rfl | ⟨i, hi, rfl⟩)
    · exact hstar
    · exact h.embed_mem_active _ _ hi

private lemma indexPair_lt [Fintype J] (h : Subdivision F v R G) (hs : F.FullRank v)
    (hsmall : R.InUnitBox) (hx : F.index v x = F.maxIndex v)
    (hzero : ∀ i ∈ F.active v x, R.remainder F i = 0) :
    G.indexPair v < F.indexPair v := by
  have cmp := h.index_comparison hs hsmall
  have hle : G.maxIndex v ≤ F.maxIndex v :=
    ciSup_le' fun y => (cmp y).1.trans (F.le_maxIndex v y)
  rw [Prod.Lex.lt_iff]
  obtain hlt | heq := hle.lt_or_eq
  · exact .inl hlt
  refine Or.inr ⟨heq, ?_⟩
  change (G.worst v).ncard < (F.worst v).ncard
  let s := F.worst v \ {F.active v x}
  let adjoinStar (a : Set (J ⊕ T)) := insert (Sum.inr none) (embedIndex '' a)
  have hsub : G.worst v ⊆ adjoinStar '' s := by
    rintro _ ⟨y, hy, rfl⟩
    change G.index v y = G.maxIndex v at hy
    have hg := hy.trans heq
    have hi : G.index v y = F.index v y :=
      le_antisymm (cmp y).1 ((F.le_maxIndex v y).trans hg.ge)
    have hstar := (cmp y).2 hi
    have hw : F.active v y ∈ F.worst v := ⟨y, hi.symm.trans hg, rfl⟩
    refine ⟨_, ⟨hw, ?_⟩, (h.active_eq hstar).symm⟩
    change F.active v y ≠ F.active v x
    intro ha
    obtain ⟨i, hp, hmem⟩ := h.exists_active_pos_remainder y
    exact hp.ne' (hzero i (ha ▸ h.active_of_star_mem_active y hstar i hmem))
  have hw : F.active v x ∈ F.worst v := ⟨x, hx, rfl⟩
  calc
    _ ≤ (adjoinStar '' s).ncard := Set.ncard_le_ncard hsub
    _ ≤ s.ncard := Set.ncard_image_le
    _ < _ := Nat.lt_of_succ_le (Set.ncard_sdiff_singleton_add_one hw).le

end Subdivision

/-- Until active characters generate the whole lattice, one can decrease the
measure using some ray. -/
public theorem Frame.FullRank.exists_ray_decreasing_indexPair [Fintype J]
    (hs : F.FullRank v) (hne : ¬ F.GeneratesLattice v) :
    ∃ R : Ray T, ∀ G, Subdivision F v R G → G.indexPair v < F.indexPair v := by
  obtain ⟨x, hx, hx'⟩ := hs.exists_worst hne
  obtain ⟨R, hsmall, hzero⟩ := hs.exists_ray hx'
  exact ⟨R, fun _ h => h.indexPair_lt hs hsmall hx hzero⟩

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
