module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.RawUnits

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge

open _root_.AlgebraicGeometry Scheme OAI.NumberTheory.Transcendence CategoryTheory Mu Function

variable {X : Scheme.{0}} {n : ℕ}

private lemma aux {A R : Type*} [AddCommGroup A] [CommGroup R] (e : A ≃+ Additive R)
    (s : Surjective (fun x : A => n • x)) (y : R) : ∃ x, x ^ n = y := by
  obtain ⟨x,h⟩ := s (e.symm (Additive.ofMul y))
  exact ⟨(e x).toMul, congrArg Additive.toMul
     ((map_nsmul e n x).symm.trans ((congrArg e h).trans (e.apply_symm_apply _)))⟩

public lemma root0 (h : IsUnit (n : Γ(X, ⊤))) (y : X.R0ˣ) : ∃ x, x ^ n = y := by
  refine aux (d0 X) ?_ y
  have key (m : ℕ) (x) : (m • AbSh.Hom.id (units X)).d0 x = m • x := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul,succ_nsmul,AbSh.Hom.add_d0,
        AddMonoidHom.add_apply,ih,AbSh.Hom.id_d0]
  rw [← funext (key n)]
  exact (times n X).d0_surjective (times_surjective h)

public lemma root1 (h : IsUnit (n : Γ(X, ⊤))) (y : X.R1ˣ) : ∃ x, x ^ n = y := by
  refine aux (d1 X) ?_ y
  have key (m : ℕ) (x) : (m • AbSh.Hom.id (units X)).d1 x = m • x := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul,succ_nsmul,AbSh.Hom.add_d1,
        AddMonoidHom.add_apply,ih,AbSh.Hom.id_d1]
  rw [← funext (key n)]
  exact (times n X).d1_surjective (times_surjective h)

public lemma root2 (h : IsUnit (n : Γ(X, ⊤))) (y : X.R2ˣ) : ∃ x, x ^ n = y := by
  refine aux (d2 X) ?_ y
  have key (m : ℕ) (x) : (m • AbSh.Hom.id (units X)).d2 x = m • x := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul,succ_nsmul,AbSh.Hom.add_d2,
        AddMonoidHom.add_apply,ih,AbSh.Hom.id_d2]
  rw [← funext (key n)]
  exact (times n X).d2_surjective (times_surjective h)

end OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge
