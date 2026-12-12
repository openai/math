import OAI.Geometry.ExoticSphere.SeamRelations

/-!
The seam relations first force the image of the western fundamental group to be abelian and then
force each generator to map to the identity.
-/

namespace OAI.Geometry.ExoticSphere.SeamRelations

open Subgroup
open MulAut (conj)
open scoped IsMulCommutative
variable {A G : Type*} [Group A] [Group G]

structure ExteriorSystem (A : Type*) [Group A] where
  p : A
  q : A
  y : A
  b : A
  x₂ : A
  x₃ : A
  x₅ : A
  x₈ : A
  x₉ : A
  x₁₀ : A
  x₁₁ : A
  rel : WesternRelations p q y b x₅
  generators : closure {p, q, y, b} = ⊤
  ab₂ : Abelianization.of x₂ = Abelianization.of ((p ^ 2)⁻¹ * y⁻¹)
  ab₃ : Abelianization.of x₃ = Abelianization.of (p ^ 4 * y * (b ^ 2)⁻¹)
  ab₈ : Abelianization.of x₈ = Abelianization.of (p ^ 2 * y * b⁻¹)
  ab₉ : Abelianization.of x₉ = Abelianization.of (p * b⁻¹)
  ab₁₀ : Abelianization.of x₁₀ = Abelianization.of (b * p)
  ab₁₁ : Abelianization.of x₁₁ = Abelianization.of (p⁻¹)

abbrev ExteriorSystem.x₀ (S : ExteriorSystem A) := S.p

abbrev ExteriorSystem.x₇ (S : ExteriorSystem A) := (S.q ^ 2)⁻¹

lemma ExteriorSystem.ab_q (S : ExteriorSystem A) :
    Abelianization.of S.q = Abelianization.of S.p := by
  rw [← S.rel.conj_b_inv_q, GroupTheory.ParitySubgroup.map_conj,
      GroupTheory.ParitySubgroup.conj_of_commute (Commute.all _ _)]

lemma ExteriorSystem.ab₅ (S : ExteriorSystem A) :
    Abelianization.of S.x₅ = Abelianization.of ((S.p ^ 3 * S.y)⁻¹) := by
  simp only [S.rel.elim_c, map_mul, map_inv, map_pow, S.ab_q]

lemma ExteriorSystem.ab₇ (S : ExteriorSystem A) :
    Abelianization.of S.x₇ = Abelianization.of ((S.p ^ 2)⁻¹) := by
  simp only [x₇, map_inv, map_pow, S.ab_q]

variable (f : A →* G)

/-- The self transport and centralization test at a handle seam (target lines 534--545). -/
def SelfMatch (fiber extSlot depart arrive : A) (k : ℕ) : Prop :=
  ∃ (u ux ud ua : A) (t : G),
    Commute t (f (conj u fiber)) ∧
    Commute t (f (conj ux extSlot)) ∧
    conj t (f (conj ud depart)) = f (conj u fiber) ^ k * (f (conj ua arrive))⁻¹

def CommutesInImages (legs : Set A) : Prop :=
  ∀ x ∈ legs, ∀ y ∈ legs, ∀ (u v : A), Commute (f (conj u x)) (f (conj v y))

structure MatchRelations (S : ExteriorSystem A) : Prop where
  cable : CableTransport (f S.p) (f S.q) (f S.y) (f S.b)
  match₂ : CommutesInImages f {S.y, S.x₈, S.b, S.x₇} →
    SelfMatch f S.x₂ S.x₉ S.b S.x₅ 0
  match₅ : IsMulCommutative f.range → SelfMatch f S.x₅ S.x₂ S.x₀ S.x₇ 2
  match₃ : IsMulCommutative f.range → SelfMatch f S.x₃ S.x₀ S.x₈ S.x₉ 1
  coneLeg : IsMulCommutative f.range → IsConj (f S.x₁₀) (f S.x₁₁ * (f S.x₇)⁻¹)

variable {f}

namespace MatchRelations

variable {S : ExteriorSystem A} (M : MatchRelations f S)

include M
theorem commonSquareRelations : CommonSquareRelations (f S.p) (f S.q) (f S.y) (f S.b) (f S.x₅) :=
  ⟨S.rel.map f, M.cable.common_square (S.rel.map f)⟩

omit M in
lemma range_eq : f.range = closure {f S.p, f S.q, f S.y, f S.b} := by
  rw [MonoidHom.range_eq_map, ← S.generators, MonoidHom.map_closure]
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]

lemma range_le_whole : f.range ≤ M.commonSquareRelations.parity.whole := by
  rw [range_eq (S := S)]
  exact M.commonSquareRelations.generators_le

lemma mem_whole (a : A) : f a ∈ M.commonSquareRelations.parity.whole := M.range_le_whole ⟨_, rfl⟩

lemma commute_opposite_legs : CommutesInImages f {S.y, S.x₈, S.b, S.x₇} := by
  let P := M.commonSquareRelations.parity
  have h₈ : f S.x₈ ∈ P.evenPart := by
    apply P.mem_of_ab f M.range_le_whole S.ab₈.symm
    simp only [map_mul, map_inv, map_pow]
    exact P.evenPart.mul_mem (P.evenPart.mul_mem P.rep_sq M.commonSquareRelations.even_y)
      (P.evenPart.inv_mem M.commonSquareRelations.even_b)
  have h₇ : f S.x₇ ∈ P.evenPart := by
    apply P.mem_of_ab f M.range_le_whole S.ab₇.symm
    simp only [map_inv, map_pow]
    exact P.evenPart.inv_mem P.rep_sq
  intro x hx y hy u v
  have mem : ∀ x ∈ ({S.y, S.x₈, S.b, S.x₇} : Set A), f x ∈ P.evenPart := by
    intro x h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with e|e|e|e <;> rw [e]
    · exact M.commonSquareRelations.even_y
    · exact h₈
    · exact M.commonSquareRelations.even_b
    · exact h₇
  rw [GroupTheory.ParitySubgroup.map_conj, GroupTheory.ParitySubgroup.map_conj]
  exact M.commonSquareRelations.parity.even_commute (P.conj_mem (M.mem_whole u) (mem x hx))
    (P.conj_mem (M.mem_whole v) (mem y hy))

lemma transport₂ : SelfMatch f S.x₂ S.x₉ S.b S.x₅ 0 := M.match₂ M.commute_opposite_legs

theorem b_sq_comm_p : Commute (f S.b ^ 2) (f S.p) := by
  let P := M.commonSquareRelations.parity
  obtain ⟨u, ux, ub, ua, t, _, hx, hb⟩ := M.transport₂
  rw [pow_zero, one_mul] at hb
  have oddx : P.Odd (f (conj ux S.x₉)) := by
    rw [GroupTheory.ParitySubgroup.map_conj]; apply P.conj_odd (M.mem_whole ux)
    apply P.odd_of_ab f M.range_le_whole S.ab₉.symm
    rw [map_mul, map_inv]
    exact P.odd_mul_even P.odd_rep (P.evenPart.inv_mem M.commonSquareRelations.even_b)
  have odda : P.Odd (f (conj ua S.x₅)) := by
    rw [GroupTheory.ParitySubgroup.map_conj]; apply P.conj_odd (M.mem_whole ua)
    apply P.odd_of_ab f M.range_le_whole S.ab₅.symm
    simp only [map_mul, map_inv, map_pow]
    refine P.odd_inv (P.odd_mul_even ?_ M.commonSquareRelations.even_y)
    rw [pow_succ]
    exact P.even_mul_odd P.rep_sq P.odd_rep
  have key : Commute (f (conj ub S.b) ^ 2) (f (conj ux S.x₉)) := by
    apply Commute.of_map (conj t).injective
    rw [map_pow, hb, GroupTheory.ParitySubgroup.conj_of_commute hx]
    exact P.odd_sq_commute (P.odd_inv odda) (M.mem_whole _)

  let w := conj ub⁻¹ (conj ux S.x₉)
  have oddw : P.Odd (f w) := by
    dsimp only [w]
    rw [GroupTheory.ParitySubgroup.map_conj]; exact P.conj_odd (M.mem_whole _) oddx
  have k' : Commute (f S.b ^ 2) (f w) := by
    apply Commute.of_map (conj (f ub)).injective
    rw [map_pow, ← GroupTheory.ParitySubgroup.map_conj, ← GroupTheory.ParitySubgroup.map_conj,
        (show conj ub w = _ from GroupTheory.ParitySubgroup.conj_self_inv_cancel ..)]
    exact key
  apply Commute.symm
  apply GroupTheory.ParitySubgroup.commute_of_conj
  change conj P.rep (f S.b ^ 2) = _
  rw [← P.conj_odd_eq oddw (P.evenPart.pow_mem M.commonSquareRelations.even_b 2)]
  exact GroupTheory.ParitySubgroup.conj_of_commute k'.symm

theorem map_p_eq_map_q : f S.p = f S.q := by
  have hy := M.commonSquareRelations.commute_y_q_of_commute_b_sq_p M.b_sq_comm_p
  have hp := M.cable.commute_p_b_of_commute_y_q hy
  exact (GroupTheory.ParitySubgroup.conj_of_commute hp.symm).symm.trans
    M.commonSquareRelations.toWesternRelations.conj_b_p

theorem abelian_image : IsMulCommutative f.range := by
  have hy := M.commonSquareRelations.commute_y_q_of_commute_b_sq_p M.b_sq_comm_p
  have hp := M.cable.commute_p_b_of_commute_y_q hy
  rw [M.map_p_eq_map_q] at hp
  rw [range_eq (S := S), M.map_p_eq_map_q, Set.insert_idem]
  apply isMulCommutative_closure
  intro x hx z hz _
  change x * z = z * x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz
  rcases hx with e|e|e <;> rcases hz with E|E|E <;> rw [e,E]
  all_goals first
    | exact hp.eq | exact hp.eq.symm
    | exact hy.eq | exact hy.eq.symm
    | exact M.commonSquareRelations.commute_b_y.eq | exact M.commonSquareRelations.commute_b_y.eq.symm

theorem image_eq_of_ab {a b : A} (h : Abelianization.of a = Abelianization.of b) : f a = f b := by
  have := M.abelian_image
  have e := congrArg (Abelianization.lift f.rangeRestrict) h
  simp only [Abelianization.lift_apply_of] at e
  exact congrArg Subtype.val e

theorem image_rebase (u a : A) : f (conj u a) = f a := M.image_eq_of_ab (by
  rw [GroupTheory.ParitySubgroup.map_conj, GroupTheory.ParitySubgroup.conj_of_commute (Commute.all _ _)])

theorem exists_conjugator {fiber extSlot depart arrive : A} {k : ℕ}
    (h : SelfMatch f fiber extSlot depart arrive k) :
    ∃ t : G, Commute t (f fiber) ∧ Commute t (f extSlot) ∧
      conj t (f depart) = f fiber ^ k * (f arrive)⁻¹ := by
  obtain ⟨u, ux, ud, ua, t, ht⟩ := h
  exact ⟨t, by simpa only [M.image_rebase] using ht⟩

/-- Algebraic conclusion at line 586. All of f is trivial (not just its abelianization). -/
theorem map_eq_one : f = 1 := by
  let s := f S.x₂
  obtain ⟨t₅, H₅, H₂, H₀⟩ := M.exists_conjugator (M.match₅ M.abelian_image)
  have h : f S.p = s * (f S.x₅)⁻¹ := by

    rw [← map_inv, show s = f S.x₂ from rfl, ← map_mul]
    apply M.image_eq_of_ab
    rw [map_mul, S.ab₂, map_inv, S.ab₅]
    -- Commute the `p`s past `y`.
    simp only [map_inv, map_mul, map_pow, inv_inv]
    let x := Abelianization.of S.p
    let y := Abelianization.of S.y
    change x = (x ^ 2)⁻¹ * y⁻¹ * (x ^ 3 * y)
    rw [mul_assoc _ y⁻¹, mul_left_comm y⁻¹ (x ^ 3)]; group
  have h' : f S.x₅ = (f S.p)⁻¹ * s := by rw [h]; group
  have k : f S.p = s ^ 2 := by
    have e : Commute t₅ (f S.p) := h ▸ H₂.mul_right H₅.inv_right
    rw [GroupTheory.ParitySubgroup.conj_of_commute (show Commute t₅ (f S.x₀) from e)] at H₀
    calc
      f S.p = _ := H₀
      _ = s ^ 2 := by
        show f S.x₅ ^ 2 * _ = f S.x₂ ^ 2
        rw [← map_inv, ← map_pow, ← map_pow, ← map_mul]
        apply M.image_eq_of_ab

        rw [map_mul, map_pow, map_inv, map_pow, S.ab₅, S.ab₂, S.ab₇]
        simp only [map_inv, inv_inv, map_pow, map_mul]
        -- Normalize in the upstairs abelian group.
        simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc,
          mul_inv_cancel_left]
  rw [k] at h'; group at h'
  have h₅ : f S.x₅ = s⁻¹ := by simpa using h'
  obtain ⟨t, E, F, H⟩ := M.exists_conjugator M.transport₂
  have h₉ : f S.x₉ = s ^ 2 * (f S.b)⁻¹ := by rw [M.image_eq_of_ab S.ab₉, map_mul, k, map_inv]
  have v : f S.b = (f S.x₉)⁻¹ * s ^ 2 := by rw [h₉]; group
  have B : f S.b = s := by
    have h : Commute t (f S.b) := v ▸ F.inv_right.mul_right (E.pow_right _)
    rw [GroupTheory.ParitySubgroup.conj_of_commute h, pow_zero, one_mul, h₅, inv_inv] at H
    exact H
  rw [B] at h₉
  have h₁ : f S.y = (s ^ 5)⁻¹ := by
    have e : (f S.p ^ 2)⁻¹ * (f S.y)⁻¹ = s := by
      rw [← map_pow, ← map_inv, ← map_inv, ← map_mul, ← M.image_eq_of_ab S.ab₂]
    rw [k] at e
    calc
      _ = (((s ^ 2)^2) * (( (s ^ 2)^2)⁻¹ * (f S.y)⁻¹))⁻¹ := by group
      _ = _ := by rw [e]; group
  have h₃ : f S.x₃ = s := by
    rw [M.image_eq_of_ab S.ab₃]; simp only [map_pow, map_inv, map_mul]
    rw [k, h₁, B]; group
  have h₈ : f S.x₈ = (s ^ 2)⁻¹ := by
    rw [M.image_eq_of_ab S.ab₈]; simp only [map_pow, map_inv, map_mul]
    rw [k, h₁, B]; group
  obtain ⟨t₃, E₃, _, H₃⟩ := M.exists_conjugator (M.match₃ M.abelian_image)
  rw [h₃] at E₃
  rw [h₈, h₃, pow_one, h₉, (GroupTheory.ParitySubgroup.conj_of_commute
        (E₃.pow_right 2).inv_right)] at H₃
  have hs : s ^ 2 = 1 := by
    have rhs : s * (s ^ 2 * s⁻¹)⁻¹ = 1 := by group
    rw [rhs] at H₃
    simpa using H₃
  have h₇ : f S.x₇ = 1 := by simp [ExteriorSystem.x₇, ← M.map_p_eq_map_q, k, hs]
  obtain ⟨g, hg⟩ := isConj_iff.mp (M.coneLeg M.abelian_image)
  have : f S.x₁₁ = 1 := by rw [M.image_eq_of_ab S.ab₁₁]; simp only [map_inv, k, hs, inv_one]
  rw [this, h₇, inv_one, one_mul, conj_eq_one_iff] at hg
  rw [M.image_eq_of_ab S.ab₁₀, map_mul, k, B, hs, mul_one] at hg
  apply MonoidHom.eq_of_eqOn_dense S.generators
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  change f x = 1
  rcases hx with e|e|e|e <;> rw [e] <;> simp only [← M.map_p_eq_map_q, k, B, h₁, hg, one_pow, inv_one]

end MatchRelations

end OAI.Geometry.ExoticSphere.SeamRelations
