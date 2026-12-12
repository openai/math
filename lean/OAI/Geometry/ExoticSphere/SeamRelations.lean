import OAI.GroupTheory.ParitySubgroup

/-!
Braid relations for the western piece and transport in the cable give equal squares for two
generators. The resulting parity subgroup controls conjugation at the seams.
-/

/-! ## Cabling in the image-of-O group calculation -/

namespace OAI.Geometry.ExoticSphere.SeamRelations

open Subgroup
open MulAut (conj)
variable {A G : Type*} [Group A] [Group G]

/-- The relations from the B braid and corner of O. -/
structure WesternRelations (p q y b c : A) : Prop where
  conj_b_inv_q : conj (b⁻¹) q = p
  conj_b_inv_p : conj (b⁻¹) p = p * q * p⁻¹
  commute_b_y : Commute b y
  node : c * (q * y) = (q ^ 2)⁻¹
  commute_q_sq_inv_y : Commute ((q ^ 2)⁻¹) y
  commute_c_p : Commute c p

variable {p q y b c : A}
namespace WesternRelations

variable (h : WesternRelations p q y b c)
include h

lemma map (f : A →* G) : WesternRelations (f p) (f q) (f y) (f b) (f c) :=
  { conj_b_inv_q := by rw [← map_inv, ← GroupTheory.ParitySubgroup.map_conj, h.conj_b_inv_q]
    conj_b_inv_p := by rw [← map_inv, ← GroupTheory.ParitySubgroup.map_conj, h.conj_b_inv_p]; simp
    commute_b_y := h.commute_b_y.map _
    node := by simp only [← map_mul, ← map_pow, ← map_inv, h.node]
    commute_q_sq_inv_y := by
      rw [← map_pow, ← map_inv]
      exact h.commute_q_sq_inv_y.map _
    commute_c_p := h.commute_c_p.map _ }

lemma conj_b_p : conj b p = q := by
  rw [← h.conj_b_inv_q, GroupTheory.ParitySubgroup.conj_self_inv_cancel]

lemma commute_q_sq_y : Commute (q ^ 2) y := by simpa using h.commute_q_sq_inv_y.inv_left

lemma elim_c : c = (q ^ 3 * y)⁻¹ := by
  apply mul_right_cancel (b := q * y)
  rw [h.node, show q ^ 3 = q * q ^ 2 by group, mul_assoc, h.commute_q_sq_y.eq]
  group

lemma commute_y_p_sq : Commute y (p ^ 2) := by
  have h' := h.commute_q_sq_y.symm.map (conj (b⁻¹))
  rwa [GroupTheory.ParitySubgroup.conj_of_commute h.commute_b_y.inv_left, map_pow,
      h.conj_b_inv_q] at h'

lemma conj_y_p : conj y p = conj ((q ^ 3)⁻¹) p := by
  have h' := GroupTheory.ParitySubgroup.conj_of_commute h.commute_c_p.inv_left
  rw [h.elim_c, inv_inv, GroupTheory.ParitySubgroup.conj_comp_apply] at h'
  apply (conj (q ^ 3)).injective
  rw [GroupTheory.ParitySubgroup.conj_self_inv_cancel, h']

lemma conj_y_p_sq : conj y (p ^ 2) = conj ((q ^ 3)⁻¹) (p ^ 2) := by
  rw [map_pow, h.conj_y_p, map_pow]

lemma commute_p_sq_q_cube : Commute (p ^ 2) (q ^ 3) := by
  have h' := h.conj_y_p_sq
  rw [GroupTheory.ParitySubgroup.conj_of_commute h.commute_y_p_sq] at h'
  simpa using (GroupTheory.ParitySubgroup.commute_of_conj h'.symm).symm.inv_right

lemma commute_p_cube_q_sq : Commute (p ^ 3) (q ^ 2) := by
  have h' := h.commute_p_sq_q_cube.map (conj (b⁻¹))
  rw [map_pow, map_pow, h.conj_b_inv_q, h.conj_b_inv_p] at h'
  change Commute (conj p q ^ 2) (p ^ 3) at h'
  apply Commute.of_map (conj p).injective
  rw [GroupTheory.ParitySubgroup.conj_of_commute ((Commute.refl p).pow_right _), map_pow]; exact h'.symm

/-- The two descriptions of conjugation by `y` agree on `p`. -/
theorem action_p : conj y p = conj ((q ^ 3)⁻¹ * (p ^ 3)⁻¹) p := by
  rw [h.conj_y_p, GroupTheory.ParitySubgroup.conj_comp_apply,
      GroupTheory.ParitySubgroup.conj_of_commute ((Commute.pow_self p 3).inv_left)]

theorem action_q : conj y q = conj ((q ^ 3)⁻¹ * (p ^ 3)⁻¹) q := by
  let w := p * q * p⁻¹
  let t := (q ^ 3)⁻¹ * (p ^ 3)⁻¹
  have yw : conj y w = (p ^ 2)⁻¹ * q * p ^ 2 := by
    -- Conjugate `conj_y_p` by `b⁻¹`.
    have key (g x a : A) : conj g (conj x a) = conj (conj g x) (conj g a) := by
      simp only [MulAut.conj_apply]; group
    have h' : conj (b⁻¹) (conj y p) = conj (b⁻¹) (conj ((q ^ 3)⁻¹) p) := by rw [h.conj_y_p]
    rw [key (b⁻¹) y, key (b⁻¹) ((q^3)⁻¹),
        GroupTheory.ParitySubgroup.conj_of_commute h.commute_b_y.inv_left, h.conj_b_inv_p, map_inv, map_pow, h.conj_b_inv_q]
      at h'
    dsimp only [w]
    rw [h', MulAut.conj_apply]; group
  have tw : conj t w = (p ^ 2)⁻¹ * q * p ^ 2 := by
    dsimp only [w, t]
    rw [GroupTheory.ParitySubgroup.conj_comp_apply, MulAut.conj_apply (g := (p ^ 3)⁻¹),
      show (p ^ 3)⁻¹ * (p * q * p⁻¹) * ((p ^ 3)⁻¹)⁻¹ = (p ^ 2)⁻¹ * q * p ^ 2 by group]
    have H₁ : Commute ((q ^ 3)⁻¹) (p ^ 2) := h.commute_p_sq_q_cube.symm.inv_left
    have H₂ : Commute ((q ^ 3)⁻¹) q := (Commute.pow_self q 3).inv_left
    exact GroupTheory.ParitySubgroup.conj_of_commute ((H₁.inv_right.mul_right H₂).mul_right H₁)
  have pq : conj y (p * q * p⁻¹) = conj t (p * q * p⁻¹) := yw.trans tw.symm
  have hp : conj y p = conj t p := h.action_p
  simp only [map_mul, map_inv, hp] at pq
  change conj y q = conj t q
  exact mul_left_cancel (mul_right_cancel pq)

omit h in
private lemma commute_of_two_three (a d : A)
    (H₂ : Commute (a ^ 2) d) (H₃ : Commute (a ^ 3) d) : Commute a d := by
  nth_rw 1 [show a = a ^ 3 * (a ^ 2)⁻¹ by group]
  exact H₃.mul_left H₂.inv_left

lemma commute_p_pow_six_q : Commute (p ^ 6) q := by
  refine Commute.symm <| commute_of_two_three _ _ ?_ ?_
  · simpa only [← pow_mul, show 3 * 2 = 6 from rfl] using h.commute_p_cube_q_sq.symm.pow_right 2
  · simpa only [← pow_mul, show 2 * 3 = 6 from rfl] using h.commute_p_sq_q_cube.symm.pow_right 3

lemma commute_q_pow_six_p : Commute (q ^ 6) p := by
  refine Commute.symm <| commute_of_two_three _ _ ?_ ?_
  · simpa only [← pow_mul, show 3 * 2 = 6 from rfl] using h.commute_p_sq_q_cube.pow_right 2
  · simpa only [← pow_mul, show 2 * 3 = 6 from rfl] using h.commute_p_cube_q_sq.pow_right 3

/-- The commutation needed to make the index-at-most-two argument in the cable subgroup. -/
theorem y_comm_conj : Commute y (conj q y) := by
  let t := (q ^ 3)⁻¹ * (p ^ 3)⁻¹
  let z := t⁻¹ * y
  have zp : Commute z p := GroupTheory.ParitySubgroup.commute_of_conj (by
    change conj (t⁻¹ * y) p = _
    rw [GroupTheory.ParitySubgroup.conj_comp_apply, (show conj y p = conj t p from h.action_p), GroupTheory.ParitySubgroup.conj_inv_self_cancel])
  have zq : Commute z q := GroupTheory.ParitySubgroup.commute_of_conj (by
    change conj (t⁻¹ * y) q = _
    rw [GroupTheory.ParitySubgroup.conj_comp_apply, (show conj y q = conj t q from h.action_q), GroupTheory.ParitySubgroup.conj_inv_self_cancel])
  have cqt : Commute (q ^ 2) t :=
    ((Commute.pow_pow_self q 2 3).inv_right).mul_right h.commute_p_cube_q_sq.symm.inv_right
  have sub : conj q t = t⁻¹ * ((p ^ 6)⁻¹ * (q ^ 6)⁻¹) := by
    calc
      _ = conj q (conj (q ^ 2) t) := by rw [GroupTheory.ParitySubgroup.conj_of_commute cqt]
      _ = (p ^ 3)⁻¹ * (q ^ 3)⁻¹ := by
        simp only [MulAut.conj_apply, t]; group
      _ = t⁻¹ * ((p ^ 6)⁻¹ * (q ^ 6)⁻¹) := by
        dsimp only [t]
        rw [mul_inv_rev, inv_inv, inv_inv, ← mul_assoc,
          mul_assoc (p ^ 3) (q ^ 3),
          (h.commute_p_pow_six_q.inv_left.symm.pow_left 3).eq]
        group
  have yrw : y = t * z := by dsimp only [z]; group
  rw [yrw, map_mul, sub, GroupTheory.ParitySubgroup.conj_of_commute zq.symm]
  have zt : Commute z t := (zq.pow_right 3).inv_right.mul_right (zp.pow_right 3).inv_right
  have t₁ : Commute t (p ^ 6) :=
    (h.commute_p_pow_six_q.symm.pow_left 3).inv_left.mul_left (Commute.pow_pow_self p 3 6).inv_left
  have t₂ : Commute t (q ^ 6) :=
    (Commute.pow_pow_self q 3 6).inv_left.mul_left (h.commute_q_pow_six_p.symm.pow_left 3).inv_left
  refine Commute.mul_left ?_ ?_
  · exact (((Commute.refl t).inv_right).mul_right (t₁.inv_right.mul_right t₂.inv_right)).mul_right
      zt.symm
  · exact (zt.inv_right.mul_right ((zp.pow_right 6).inv_right.mul_right (zq.pow_right 6).inv_right)
        ).mul_right (Commute.refl _)

/-- The parity extension by `q` used in the cable subgroup. -/
def cableParity : GroupTheory.ParitySubgroup A where
  rep := q
  evenPart := closure {q ^ 2, y, conj q y}
  rep_sq := subset_closure (by simp)
  conj_rep_mem := by
    let L := closure ({q ^ 2, y, conj q y} : Set A)
    suffices L ≤ L.comap ((conj q).toMonoidHom) from fun a ha => this ha
    refine (closure_le _).mpr fun a ha ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    change conj q a ∈ closure _
    rcases ha with e|e|e
    · rw [e, GroupTheory.ParitySubgroup.conj_of_commute ((Commute.refl q).pow_right _)]
      exact subset_closure (by simp)
    · rw [e]; exact subset_closure (by simp)
    · rw [e, ← GroupTheory.ParitySubgroup.conj_comp_apply, ← pow_two,
          GroupTheory.ParitySubgroup.conj_of_commute h.commute_q_sq_y]
      exact subset_closure (by simp)

instance : IsMulCommutative h.cableParity.evenPart := by
  change IsMulCommutative (closure ({_, _, _} : Set A))
  have : Commute (q ^ 2) (conj q y) := by
    simpa only [GroupTheory.ParitySubgroup.conj_of_commute ((Commute.refl q).pow_right _)]
      using h.commute_q_sq_y.map (conj q)
  apply isMulCommutative_closure
  intro a ha x hx _
  change a * x = x * a
  replace ha : a = q ^ 2 ∨ a = y ∨ a = conj q y := ha
  replace hx : x = q ^ 2 ∨ x = y ∨ x = conj q y := hx
  rcases ha with H|H|H <;> rcases hx with E|E|E <;> rw [H, E]
  all_goals first
    | rfl
    | exact this.eq
    | exact this.eq.symm
    | exact h.commute_q_sq_y.eq
    | exact h.commute_q_sq_y.eq.symm
    | exact h.y_comm_conj.eq
    | exact h.y_comm_conj.eq.symm

theorem cable_le : closure {q, y} ≤ h.cableParity.whole := by
  rw [closure_le]
  intro a ha
  rcases (show a = q ∨ a = y from ha) with h₁|h₁ <;> rw [h₁]
  · exact h.cableParity.rep_mem
  · apply h.cableParity.evenPart_le
    apply (subset_closure (show y ∈ ({_, _, _} : Set A) from ?_))
    simp

theorem commute_cable_sq {x : A} (hx : x ∈ closure {q, y}) : Commute (y * q ^ 2) (x ^ 2) := by
  apply h.cableParity.even_commute _ (h.cableParity.sq_mem (h.cable_le hx))
  change y * q ^ 2 ∈ closure _
  exact mul_mem (subset_closure (by simp)) (subset_closure (by simp))

end WesternRelations

/-- What the image calculation requires of transport across the cable. `g` conjugates on the
left, our multiplications are in path order. The membership records that `p` transports into
seam 7. The image of `b` is allowed to be **any** conjugate in seam 7 of `y x₇⁻¹` (assuming
`WesternRelations`). -/
def CableTransport (p q y b : A) : Prop :=
  ∃ g : A, conj g p ∈ closure {q, y} ∧
    ∃ u ∈ closure ({q, y} : Set A), conj g b = conj u (y * q ^ 2)

theorem CableTransport.common_square (H : CableTransport p q y b) (h : WesternRelations p q y b c) :
    p ^ 2 = q ^ 2 := by
  obtain ⟨g, hp, u, hu, hb⟩ := H
  let t := u⁻¹ * g
  have hp' : conj t p ∈ closure ({q, y} : Set A) := by
    dsimp only [t]
    rw [GroupTheory.ParitySubgroup.conj_comp_apply, MulAut.conj_apply (g := u⁻¹), inv_inv]
    exact mul_mem (mul_mem (inv_mem hu) hp) hu
  have hb' : conj t b = y * q ^ 2 := by
    rw [show t = u⁻¹ * g from rfl, GroupTheory.ParitySubgroup.conj_comp_apply, hb,
        GroupTheory.ParitySubgroup.conj_inv_self_cancel]
  have commute : Commute b (p ^ 2) := by
    apply Commute.of_map (conj t).injective
    rw [map_pow, hb']
    exact h.commute_cable_sq hp'
  have h' := GroupTheory.ParitySubgroup.conj_of_commute commute
  rw [map_pow, h.conj_b_p] at h'
  exact h'.symm

theorem CableTransport.commute_p_b_of_commute_y_q (H : CableTransport p q y b)
    (hy : Commute y q) : Commute p b := by
  let J := closure ({q, y} : Set A)
  obtain ⟨g, hp, u, hu, hb⟩ := H
  have : IsMulCommutative J := by
    apply isMulCommutative_closure
    -- From the two generators commuting.
    rintro z hz x hx _
    change z * x = x * z
    rcases (show z = q ∨ z = y from hz) with E|E <;>
      rcases (show x = q ∨ x = y from hx) with F|F <;> rw [E, F]
    · exact hy.eq.symm
    · exact hy.eq
  apply Commute.of_map (conj g).injective
  rw [hb]
  have hmem : conj u (y * q ^ 2) ∈ J :=
    J.mul_mem (J.mul_mem hu
      (J.mul_mem (subset_closure (by simp)) (J.pow_mem (subset_closure (by simp)) _)))
        (J.inv_mem hu)
  exact setLike_mul_comm (show conj g p ∈ J from hp) hmem

end OAI.Geometry.ExoticSphere.SeamRelations

/-! ## Structure of P after the cable bar -/

namespace OAI.Geometry.ExoticSphere.SeamRelations

open Subgroup
open MulAut (conj)
variable {A : Type*} [Group A]
variable {p q y b c : A}

structure CommonSquareRelations (p q y b c : A) : Prop extends WesternRelations p q y b c where
  sq_eq : p ^ 2 = q ^ 2

namespace CommonSquareRelations

variable (D : CommonSquareRelations p q y b c)
include D

theorem conj_p_ratio : conj p (q * p⁻¹) = (q * p⁻¹)⁻¹ := by
  simp only [MulAut.conj_apply]
  calc
    _ = p * q * (p ^ 2)⁻¹ := by group
    _ = (q * p⁻¹)⁻¹ := by rw [D.sq_eq]; group

theorem commute_b_p_sq : Commute b (p ^ 2) := by
  apply GroupTheory.ParitySubgroup.commute_of_conj
  rw [map_pow, D.toWesternRelations.conj_b_p, D.sq_eq]

theorem commute_b_ratio : Commute b (q * p⁻¹) := by
  have h : Commute b⁻¹ (q * p⁻¹) := by
    apply GroupTheory.ParitySubgroup.commute_of_conj

    rw [map_mul (conj (b⁻¹)), map_inv (conj (b⁻¹)), D.conj_b_inv_q, D.conj_b_inv_p]
    calc
      _ = p ^ 2 * q⁻¹ * p⁻¹ := by rw [pow_two]; group
      _ = q * p⁻¹ := by rw [D.sq_eq]; group
  simpa using h.inv_left

private theorem inv_cube_mul_inv_cube : (q ^ 3)⁻¹ * (p ^ 3)⁻¹ = q * p⁻¹ * (p ^ 6)⁻¹ := by
  calc
    _ = q * ((q ^ 2)^2)⁻¹ * (p ^ 3)⁻¹ := by group
    _ = _ := by rw [← D.sq_eq]; group

theorem conj_y_p : conj y p = (q * p⁻¹)^2 * p := by
  let w := q * p⁻¹
  have h : p * w * p⁻¹ = w⁻¹ := D.conj_p_ratio
  calc
    _ = conj w p := by
      rw [D.toWesternRelations.action_p, D.inv_cube_mul_inv_cube,
          GroupTheory.ParitySubgroup.conj_comp_apply,
        GroupTheory.ParitySubgroup.conj_of_commute ((Commute.pow_self p 6).inv_left)]
    _ = w * (p * w⁻¹ * p⁻¹) * p := by rw [MulAut.conj_apply]; group
    _ = w ^ 2 * p := by
      have e : p * w⁻¹ * p⁻¹ = w := by
        change conj p w⁻¹ = _
        rw [map_inv (conj p), (show conj p w = w⁻¹ from h), inv_inv]
      rw [e, pow_two]

theorem commute_y_ratio : Commute y (q * p⁻¹) := by
  let w := q * p⁻¹
  let t := (q ^ 3)⁻¹ * (p ^ 3)⁻¹
  have h : conj y w = conj t w := by
    dsimp only [w]
    rw [map_mul (conj y), map_mul (conj t), map_inv (conj y), map_inv (conj t),
      D.toWesternRelations.action_p, D.toWesternRelations.action_q]
  apply GroupTheory.ParitySubgroup.commute_of_conj
  change conj y w = w
  have hw : Commute (p ^ 6) w :=
    D.toWesternRelations.commute_p_pow_six_q.mul_right (Commute.pow_self p 6).inv_right
  rw [h, show t = w * (p ^ 6)⁻¹ from D.inv_cube_mul_inv_cube]
  exact GroupTheory.ParitySubgroup.conj_of_commute ((Commute.refl w).mul_left hw.inv_left)

theorem commute_p_sq_ratio : Commute (p ^ 2) (q * p⁻¹) :=
  have h : Commute (p ^ 2) q := by rw [D.sq_eq]; exact Commute.pow_self _ _
  h.mul_right (Commute.pow_self p 2).inv_right

theorem conj_b_p : conj b p = q * p⁻¹ * p := by simp only [D.toWesternRelations.conj_b_p,
    inv_mul_cancel_right]

theorem conj_p_b : conj p b = (q * p⁻¹)⁻¹ * b := by
  let w := q * p⁻¹
  have h : b * p * b⁻¹ = w * p := D.conj_b_p
  change p * b * p⁻¹ = _
  have e : q * p⁻¹ = b * p * b⁻¹ * p⁻¹ := by rw [h]; dsimp only [w]; group
  rw [e]; group

theorem conj_p_y : conj p y = ((q * p⁻¹)^2)⁻¹ * y := by
  let w := q * p⁻¹
  have h : y * p * y⁻¹ = w^2 * p := D.conj_y_p
  change p * y * p⁻¹ = _
  have e : (q * p⁻¹)^2 = y * p * y⁻¹ * p⁻¹ := by rw [h]; dsimp only [w]; group
  rw [e]; group

def parity : GroupTheory.ParitySubgroup A where
  rep := p
  evenPart := closure {q * p⁻¹, b, y, p ^ 2}
  rep_sq := subset_closure (by simp)
  conj_rep_mem := by
    let w := q * p⁻¹
    let L := closure ({w, b, y, p ^ 2} : Set A)
    have hw : w ∈ L := subset_closure (by simp)
    suffices L ≤ L.comap (conj p).toMonoidHom from fun a ha => this ha
    refine (closure_le _).mpr fun a ha ↦ ?_
    change conj p a ∈ L
    rcases (show a = q * p⁻¹ ∨ a = b ∨ a = y ∨ a = p^2 from ha) with E|E|E|E
    · rw [E, D.conj_p_ratio]
      exact L.inv_mem hw
    · rw [E, D.conj_p_b]
      exact L.mul_mem (L.inv_mem hw) (subset_closure (by simp))
    · rw [E, D.conj_p_y]
      exact L.mul_mem (L.inv_mem (L.pow_mem hw 2)) (subset_closure (by simp))
    · rw [E, GroupTheory.ParitySubgroup.conj_of_commute ((Commute.pow_self p _).symm)]
      exact subset_closure (by simp)

instance : IsMulCommutative D.parity.evenPart := by
  apply isMulCommutative_closure (k := {q * p⁻¹, b, y, p ^ 2})
  intro a ha x hx _
  change a * x = x * a
  replace ha : a = q * p⁻¹ ∨ a = b ∨ a = y ∨ a = p^2 := ha
  replace hx : x = q * p⁻¹ ∨ x = b ∨ x = y ∨ x = p^2 := hx
  rcases ha with H|H|H|H <;> rcases hx with E|E|E|E <;> rw [H,E]
  all_goals first
    | exact D.commute_b_ratio.eq
    | exact D.commute_b_ratio.eq.symm
    | exact D.commute_y_ratio.eq
    | exact D.commute_y_ratio.eq.symm
    | exact D.commute_p_sq_ratio.eq
    | exact D.commute_p_sq_ratio.eq.symm
    | exact D.commute_b_y.eq
    | exact D.commute_b_y.eq.symm
    | exact D.commute_b_p_sq.eq
    | exact D.commute_b_p_sq.eq.symm
    | exact D.toWesternRelations.commute_y_p_sq.eq
    | exact D.toWesternRelations.commute_y_p_sq.eq.symm

theorem even_b : b ∈ D.parity.evenPart := subset_closure (by simp)

theorem even_y : y ∈ D.parity.evenPart := subset_closure (by simp)

theorem odd_p : D.parity.Odd p := D.parity.odd_rep

theorem odd_q : D.parity.Odd q := by
  refine ⟨q*p⁻¹, subset_closure (by simp), ?_⟩
  change q = _ * p; group

theorem generators_le : closure {p, q, y, b} ≤ D.parity.whole := by
  refine (closure_le _).mpr fun a ha ↦ ?_
  rcases (show a = p ∨ a = q ∨ a = y ∨ a = b from ha) with E|E|E|E <;> rw [E]
  · exact Or.inr D.odd_p
  · exact Or.inr D.odd_q
  · exact Or.inl D.even_y
  · exact Or.inl D.even_b

theorem b_sq_conj_p : conj (b ^ 2) p = (q * p⁻¹)^2 * p := by
  rw [pow_two, GroupTheory.ParitySubgroup.conj_comp_apply, D.conj_b_p, map_mul (conj b),
      GroupTheory.ParitySubgroup.conj_of_commute D.commute_b_ratio]
  rw [D.conj_b_p, pow_two]; group

theorem commute_y_q_of_commute_b_sq_p (h : Commute (b ^ 2) p) : Commute y q := by
  have pcomm : Commute y p := GroupTheory.ParitySubgroup.commute_of_conj (D.conj_y_p.trans (
    D.b_sq_conj_p.symm.trans (GroupTheory.ParitySubgroup.conj_of_commute h)))

  simpa only [GroupTheory.ParitySubgroup.conj_of_commute D.commute_b_y,
      D.toWesternRelations.conj_b_p] using pcomm.map (conj b)

end CommonSquareRelations

end OAI.Geometry.ExoticSphere.SeamRelations
