module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Replica
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Stamp.Same

/-!
# Comparing drawings during replication
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

namespace Snapshot

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ} [Finite L] [Finite L'] [Fintype J]

variable (x y : Snapshot c B τ L) (b : B) (f : L' → L) (e : Equiv.Perm Var)

lemma draw_rename : ((x.rename e).draw b).Same ((x.draw b).rename e) := by
  refine ⟨.refl _, .refl _, fun _ _ _ => .rfl, fun _ => rfl, fun l u => funext fun i => ?_⟩
  let ρ : Poly p Var →ₐ[QpBar p] Poly p Var := MvPolynomial.rename e
  let v := x.theme.plate.val l u.1 i
  let g (j : J) := (x.leg j).val l (u.2 j) i
  change ρ v * ∏ j, ρ (g j) = ρ (v * ∏ j, g j)
  rw [map_mul, map_prod]

def split : (x.blend y).Token ≃ x.Token × y.Token where
  toFun u := ((u.1.1, fun j => (u.2 j).1), (u.1.2, fun j => (u.2 j).2))
  invFun v := ((v.1.1,v.2.1), fun j => (v.1.2 j, v.2.2 j))
  left_inv _ := rfl
  right_inv _ := rfl

lemma token_eqAt (z : Book N) (t u : x.Token) :
    (x.tag b).fmt.eqAt z t u ↔ x.theme.plate.tag.fmt.eqAt z t.1 u.1 ∧
      ∀ j, z = (0,τ j) → t.2 j = u.2 j :=
  and_congr_right' (forall_congr' fun _ => Tags.single_eqAt ..)

lemma token_score (t : x.Token) :
    (x.tag b).score t = x.theme.score b t.1 + ∑ j, (x.leg j).score b (t.2 j) :=
  congrArg (_ + ·) (finsum_eq_sum_of_fintype _)

lemma split_eqAt (z : Book N) (t u : (x.blend y).Token) :
    ((x.blend y).tag b).fmt.eqAt z t u ↔
    (x.tag b).fmt.eqAt z (x.split y t).1 (x.split y u).1 ∧
    (y.tag b).fmt.eqAt z (x.split y t).2 (x.split y u).2 := by
  rw [token_eqAt, token_eqAt, token_eqAt]
  exact ⟨fun h =>
      ⟨⟨h.1.1, fun j p => congrArg Prod.fst (h.2 j p)⟩,
       ⟨h.1.2, fun j p => congrArg Prod.snd (h.2 j p)⟩⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, fun j p => Prod.ext (h.1.2 j p) (h.2.2 j p)⟩⟩

lemma split_score (t : (x.blend y).Token) :
    ((x.blend y).tag b).score t =
      (x.tag b).score (x.split y t).1 + (y.tag b).score (x.split y t).2 := by
  rw [token_score, token_score, token_score]
  symm
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  rfl

lemma draw_blend : ((x.blend y).draw b).Same ((x.draw b).pair (y.draw b)) := by
  refine ⟨.refl _, x.split y, x.split_eqAt y b, x.split_score y b,
    fun l t => funext fun i => ?_⟩
  simp only [draw, drawing, Stamp.pair, Pi.mul_apply]
  symm
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  rfl

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
