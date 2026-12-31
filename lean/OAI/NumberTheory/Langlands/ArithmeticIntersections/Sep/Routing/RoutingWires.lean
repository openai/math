module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Routing.RoutingFormat
import OAI.NumberTheory.Langlands.Tensor.Move

/-!
# Exact evaluation of the routed branches
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Routing

open Real Filter Tensor
open scoped Classical Topology

variable {D C F : Type} [Field F] {p : Price ℂ F}

variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable (hp : p.MetricLaw .trivial)

def wire (A : Type) (x y : ℂ) : Format ℂ A := .diag {x,y} (by simp)

def cost (p : Price ℂ F) (M : Format ℂ A) : WithBot ℝ :=
  p.eval M (fun _ => 1)

include hp

theorem wire_cost (x y : ℂ) :
    cost p (wire A x y) = ↑(dist x y * N A) := by
  rw [cost, wire, hp.diag_one, ← Price.gap_def, hp.gap_eq]
  simp [N,Nat.card_eq_fintype_card]

omit [Nonempty A] [Nonempty B] in
theorem cost_prod (M : Format ℂ A) (N : Format ℂ B) :
    cost p (M.prod N) = cost p M + cost p N := by
  simpa [cost] using hp.prod M N (fun _ => 1) (fun _ => 1)

variable [Fintype D] [Nonempty D] [ScoreAPI]

theorem route_bare (x y : ℂ) :
    route p x y (Tri.bare F D) = ↑((dist x Complex.I + dist y 0) * N D) := by
  rw [route_zero hp _ _ _ (fun _ => rfl), add_mul, WithBot.coe_add,
    ← wire_cost hp, ← wire_cost hp, ← cost_prod hp]
  symm
  apply p.eval_pad (fun z => (z.1,z.2,z.1,z.2))
  · simp [fmt,wire,or_imp]
    tauto
  · simp [arr,Tri.bare]
  · rintro ⟨i,j,b,c⟩ hn
    simp [arr,Tri.bare]
    rintro rfl rfl
    exact hn ⟨(_, _),rfl⟩

theorem route_base (x y : ℂ) :
    route p x y (Tri.base F (D × D) D) =
      ↑((dist x 0 + dist y 0 + dist Complex.I 0) * N D) := by
  rw [route_zero hp _ _ _ (fun _ => rfl), add_mul, add_mul, WithBot.coe_add, WithBot.coe_add,
    ← wire_cost hp, ← wire_cost hp, ← wire_cost hp, ← cost_prod hp, ← cost_prod hp]
  symm
  apply p.eval_pad (fun z => (z.1.1,z.1.2,z.2,(z.1.swap,z.2)))
  · simp [fmt,wire,or_imp,imp_and]
    tauto
  · simp [arr,Tri.base]
  · rintro ⟨i,j,b,c⟩ hn
    simp [arr,Tri.base]
    rintro rfl
    exact hn ⟨((_,_),_),rfl⟩

section
variable [CharZero F]

omit hp [ScoreAPI] [Nonempty D] in
theorem gate_arr (g : MatIso (D × D) (D × D)) (i j b c : D) :
    arr ((Tri.bare F D).gate g) (i,j,b,c) = (g.mat (j,i) (c,b) : F) := by
  simp [arr,Tri.gate,Tri.row,Tri.bare]

omit [Nonempty D] in
theorem route_gate (x y : ℂ) (g : MatIso D D) :
    route p x y ((Tri.bare F D).gate ((MatIso.refl D).kronecker g)) ≤
      route p x y (Tri.bare F D) := by
  let M := g.mat.map (Rat.castHom F)
  have e : arr ((Tri.bare F D).gate ((MatIso.refl D).kronecker g)) =
      act M (arr (Tri.bare F D)) := by
    funext ⟨i,j,b,c⟩
    rw [gate_arr, act, finsum_eq_sum_of_fintype]
    by_cases h : j = c <;>
      simp [MatIso.mat_refl,M,arr,Tri.bare,h]
  unfold route
  rw [e, ← add_zero (p.score _ (arr _) _)]
  apply hp.score.matrix_le rfl _ _ _ _ _ (loc ..)
  intro i j k _
  rcases eq_or_ne (M j i) 0 with h|h
  · simp [h]
  · rw [Tariff.charge_trivial h, zero_add, add_zero]
    exact le_rfl

omit [Nonempty D] in
theorem route_swap (x y : ℂ) (e : D ≃ A × B) :
    route p x y ((Tri.bare F D).gate (.ofEquiv (cross e))) =
      ↑((dist x Complex.I + dist y 0) * N A + (dist x 0 + dist y Complex.I) * N B) := by
  rw [route_zero hp _ _ _ (fun _ => rfl)]
  simp only [add_mul, WithBot.coe_add, ← wire_cost hp, ← cost_prod hp]
  symm
  apply p.eval_pad (fun z =>
    (e.symm (z.1.1,z.2.1), e.symm (z.1.2,z.2.2), e.symm (z.1.1,z.2.2), e.symm (z.1.2,z.2.1)))
  · simp [fmt,wire,or_imp,imp_and]
    tauto
  · simp [gate_arr,MatIso.mat_ofEquiv_apply,cross]
  · rintro ⟨i,j,b,c⟩ hn
    rw [gate_arr,MatIso.mat_ofEquiv_apply,ite_eq_right, Rat.cast_zero]
    rintro h
    simp [cross] at h
    exact hn ⟨(((e b).1,(e c).1), (e c).2,(e b).2), by simp [h]⟩

end

omit hp [ScoreAPI] [Nonempty D] in
theorem N_eq (e : D ≃ A × B) : N D = N A + N B := by
  unfold N
  rw [Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul, log_mul] <;>
    exact_mod_cast Fintype.card_ne_zero

variable {l : ℝ}

theorem routed_bare (hl : 1 ≤ l) :
    route p (upper l) l (Tri.bare F D) = ↑(2*l*N D) := by
  rw [route_bare hp, dist_upper_I]
  simp [two_mul, abs_of_nonneg (show 0 ≤ l by linarith)]

theorem routed_base (hl : 1 ≤ l) :
    route p (upper l) l (Tri.base F (D × D) D) ≤ ↑(2*l*N D + 2*N D) := by
  rw [route_base hp, WithBot.coe_le_coe, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ N_nonneg
  have := dist_triangle (upper l) Complex.I 0
  rw [dist_upper_I] at this
  simp [abs_of_nonneg (show 0 ≤ l by linarith)] at this ⊢
  linarith

variable [CharZero F]

theorem routed_gate (g : MatIso D D) (hl : 1 ≤ l) :
    route p (upper l) l ((Tri.bare F D).gate ((MatIso.refl D).kronecker g)) ≤
      ↑(2*l*N D + 0/l) := by
  rw [zero_div,add_zero,← routed_bare hp hl]
  exact route_gate hp ..

omit [Nonempty D] in
theorem routed_swap (e : D ≃ A × B) (hl : 1 ≤ l) :
    route p (upper l) l ((Tri.bare F D).gate (.ofEquiv (cross e))) ≤
      ↑(2*l*N D + N B/l) := by
  have hl' : 0 < l := by linarith
  rw [route_swap hp, dist_upper_I, dist_I, dist_zero, N_eq e, WithBot.coe_le_coe]
  simp [abs_of_pos hl']
  rw [div_eq_mul_one_div]
  linarith [mul_le_mul_of_nonneg_right (hyp_le hl') (N_nonneg (D := B))]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Routing
