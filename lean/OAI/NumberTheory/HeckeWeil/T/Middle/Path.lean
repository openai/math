module
public import OAI.NumberTheory.HeckeWeil.T.Backing.Score

/-!
# Path bound on Choi cost
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {X Y : Type} [Finite X] [Finite Y]

namespace Middle

variable {I R D : Type} [Finite I] [Finite R] [Fintype D] [Nonempty D]

/-- Endpoint registers. -/
def ends (R : Type) (a b : E) := (View.atom a R).prod (View.atom b R)

/-- Output view (adjoin intermediate site). -/
def out (I R : Type) (o a b : E) := (View.atom o I).prod (ends R a b)

/-- Map from the first endpoint to an intermediate site plus a pair of endpoint registers. -/
def path (A : I → Matrix R D K) (B : I → Matrix D R K) :
    Matrix (I × (R × R)) I K :=
  Matrix.of fun ⟨i, u, v⟩ j => (A j * B i) u v

private lemma atom_le (Q : Price E (Tariff.cold K)) (a : E) (T : X → K) :
    Q.book.vval (View.atom a X) T ≤ 0 := by
  let := Fintype.ofFinite X
  rw [← Layout.view_atom, Q.rules.vval_view]
  refine (Q.rules.atom_upper ..).trans ?_
  rw [Tariff.mass_eq, (Tariff.cold K).c_nonarch not_false, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
  exact Finset.sup_le fun _ _ => Tariff.cold_scalar_nonpos _

variable (Q : Price E (Tariff.cold K)) (o a b : E)

private lemma two (T : D → X → K) (U : D → Y → K) :
    Q.book.vval ((View.atom a X).prod (View.atom o Y)) (∑ d, tmul (T d) (U d)) ≤
      ↑(dist a o * Real.log (Nat.card D)) := by
  have h := Q.fold (Finset.insert_nonempty a {o})
  refine (h.vbound ?_ _).trans ?_
  · refine (View.supp_prod ..).trans (Set.union_subset ?_ ?_) <;>
      exact (View.supp_atom ..).trans (by simp)
  · refine (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono h.nonneg (d := fun _ => 0) ?_).trans ?_
    · intro d
      rw [Q.rules.vval_tmul]
      exact add_nonpos (atom_le ..) (atom_le ..)
    · simp [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Tariff.pad, (Tariff.cold K).c_nonarch not_false, width_pair,
        Nat.card_eq_fintype_card]

variable (A : I → Matrix R D K) (B : I → Matrix D R K)

lemma path_cost (hD : Real.log (Nat.card D) ≤ Real.log (Nat.card R)) :
    Q.choi (View.atom a I) (out I R o a b) (path A B) ≤
      ↑((dist a o + dist o b) * Real.log (Nat.card R)) := by
  let f : (I × R × R) × I → R := fun x => x.1.2.2
  let V := View.copy a (fun x : (I × R × R) × I => (x.1.2.1, x.2)) ⊔ View.copy o (fun x => x.1.1)
  have m := Q.rules.change_copy o b f V (Function.uncurry (path A B))
  rw [Price.choi, show (out I R o a b).prod (View.atom a I) = View.copy b f ⊔ V by
    ext; simp [out, ends, f, V, Prod.ext_iff, imp_and]; tauto]
  rw [add_mul, WithBot.coe_add]
  refine m.trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hD dist_nonneg))
  refine le_trans ?_ (two Q o a (fun d (x : R × I) => A x.2 x.1 d)
    (fun d (y : I × R) => B y.1 d y.2))
  let e : ((I × R × R) × I) ≃ (R × I) × (I × R) := {
    toFun := fun ⟨⟨i, u, v⟩, j⟩ => ((u, j), i, v)
    invFun := fun ⟨⟨u, j⟩, i, v⟩ => ((i, u, v), j)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine (Q.rules.vval_iso e ?_ ?_).le
  · intros; simp [e, f, V, Prod.ext_iff, imp_and]; tauto
  · rintro ⟨⟨i, u, v⟩, j⟩; rw [Finset.sum_apply]; exact Matrix.mul_apply ..

/-- Like `path` but from second endpoint. -/
def path' (A : I → Matrix R D K) (B : I → Matrix D R K) :
    Matrix (I × (R × R)) I K :=
  Matrix.of fun ⟨i, u, v⟩ j => (A i * B j) u v

lemma path'_cost (hD : Real.log (Nat.card D) ≤ Real.log (Nat.card R)) :
    Q.choi (View.atom b I) (out I R o a b) (path' A B) ≤
      ↑((dist a o + dist o b) * Real.log (Nat.card R)) := by
  rw [dist_comm a, dist_comm o b, add_comm (dist ..)]
  refine le_trans ?_ (path_cost Q o b a (fun j => (B j).transpose) (fun i => (A i).transpose) hD)
  unfold Price.choi
  refine (Q.rules.vval_iso
    (((Equiv.refl I).prodCongr (Equiv.prodComm R R)).prodCongr (.refl I)) ?_ ?_).le
  · simp [out, ends, and_comm]
  · rintro ⟨⟨i, u, v⟩, j⟩
    change (A i * B j) u v = ((B j).transpose * (A i).transpose) v u
    rw [← Matrix.transpose_mul]; rfl

end Middle

end OAI.NumberTheory.HeckeWeil.T
