module
public import OAI.NumberTheory.Langlands.Gal
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# A fixed point criterion

See Paper 2. The final compact-group argument uses open normal
subgroups instead of compact Lie quotients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Filter Function GalCompact
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

private lemma fixed_majority {G S : Type} [Group G] [Finite G] [Finite S]
    [MulAction G S]
    (h : ∀ g : G, Nat.card S < Nat.card {x : S // g • x = x} * 2) :
    ∃ x : S, ∀ g : G, g • x = x := by
  classical
  let := Fintype.ofFinite S
  let := Fintype.ofFinite G
  obtain ⟨x, hx⟩ : ∃ x : S, Nat.card G < Nat.card {g : G // g • x = x} * 2 := by
    by_contra! no
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => h g)
    have h' := Finset.sum_le_sum (s := Finset.univ) (fun x _ => no x)
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this h'
    rw [Finset.sum_comm, mul_comm (Fintype.card G)] at this
    exact this.not_ge h'
  let H := MulAction.stabilizer G x
  have ht : H = ⊤ := by
    change Nat.card G < Nat.card H * 2 at hx
    rw [← H.card_mul_index] at hx
    have := Nat.lt_of_mul_lt_mul_left hx
    have hpos : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    apply Subgroup.index_eq_one.mp
    omega
  exact ⟨x, fun g => show g ∈ H by rw [ht]; trivial⟩

/-- Set of conjugates of an algebraic number. -/
abbrev conjugates (x : AlgClosure ℚ) : Set (AlgClosure ℚ) :=
  MulAction.orbit (AbsGal ℚ) x

/-- Arithmetic Frobenius fixes a strict majority. -/
def Majority (x : AlgClosure ℚ) (g : AbsGal ℚ) : Prop :=
  Nat.card (conjugates x) < Nat.card {y : conjugates x // g • y = y} * 2

/-- The point criterion for a finite level. On a dense set of Frob. motions, a
trivial image at the level forces a majority of fixed points. -/
def HasPoint (N : OpenNormalSubgroup K) : Prop :=
  ∃ x, N.toSubgroup.index ≤ Nat.card (conjugates x) ∧
       Dense {k : K | k ∈ N → Majority x (gal K k)}

theorem HasPoint.ker_le {N : OpenNormalSubgroup K} (h : HasPoint N) :
    (gal K).toMonoidHom.ker ≤ N.toSubgroup := by
  obtain ⟨x, hx, hd⟩ := h
  have : N.toSubgroup.FiniteIndex := N.finiteIndex_of_finite_quotient
  have hn : 0 < N.toSubgroup.index :=
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  let S := ↥(conjugates x)
  have : Finite S := (Nat.card_pos_iff.mp (hn.trans_le hx)).2
  let : MulAction K S := MulAction.compHom _ (gal K).toMonoidHom
  have : MulAction.IsPretransitive K S := by
    constructor
    intro x y
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (AbsGal ℚ) x y
    obtain ⟨k, rfl⟩ := gal_surjective K g
    exact ⟨k, hg⟩
  let φ := MulAction.toPermHom K S
  let G := N.toSubgroup.map φ
  obtain ⟨y, hy⟩ : ∃ y : S, ∀ g : G, g • y = y := by
    apply fixed_majority
    rintro ⟨-, k, hk, rfl⟩
    change Nat.card S < Nat.card {y : S // φ k • y = y} * 2
    have same : ∀ᶠ j in 𝓝 k, ∀ y : S, φ j y = φ k y := by
      rw [eventually_all]
      intro y
      have ho := (stabilizer_isOpen_of_isIntegral (K := ℚ) y.1).preimage
        ((gal K).continuous.comp (continuous_const (y := k⁻¹) |>.mul continuous_id))
      refine (ho.eventually_mem ?_).mono ?_
      · simp
      · intro j hj
        have : (k⁻¹ * j) • y = y := Subtype.ext hj
        rw [mul_smul, inv_smul_eq_iff] at this
        exact this
    obtain ⟨j, ⟨hj, he⟩, hm⟩ := mem_closure_iff_nhds.mp (hd k) _
      ((N.isOpen.eventually_mem hk).and same)
    rw [← Equiv.ext he]
    exact hm hj
  have he : N.toSubgroup = MulAction.stabilizer K y := by
    have le : N.toSubgroup ≤ MulAction.stabilizer K y := fun k hk =>
      hy ⟨φ k, k, hk, rfl⟩
    by_contra ne
    have := Subgroup.index_strictAnti (le.lt_of_ne ne)
    rw [MulAction.index_stabilizer, MulAction.orbit_eq_univ, Set.ncard_univ] at this
    exact this.not_ge hx
  rw [he]
  intro k hk
  change gal K k = 1 at hk
  change gal K k • y = y
  rw [hk, one_smul]

/-- The fixed point criterion suffices for Thm. 15.1.1. -/
theorem componentArtin_of_hasPoint
    (h : ∀ N : OpenNormalSubgroup K, 1 < N.toSubgroup.index → HasPoint N) :
    ComponentArtin K := by
  constructor
  apply le_antisymm
  · intro k hk
    change k ∈ connectedComponent (1 : K)
    rw [connectedComponent_eq_iInter_isClopen]
    apply Set.mem_iInter.mpr
    rintro ⟨s, hs, hs1⟩
    obtain ⟨N, hN⟩ :=
      IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hs hs1
    apply hN
    change k ∈ N.toSubgroup
    by_cases he : N.toSubgroup = ⊤
    · rw [he]; trivial
    exact (h N (Subgroup.one_lt_index_of_ne_top he)).ker_le hk
  · intro k hk
    have := (show Continuous (gal K) from (gal K).continuous).mapsTo_connectedComponent 1 hk
    rw [connectedComponent_eq_singleton, map_one] at this
    exact this

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
