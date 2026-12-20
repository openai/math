module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MerAlgebra
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Split

/-!
Twisted factorisation implies meromorphic splitting, dividing by the pole section.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace AlgebraicGeometry.Scheme.TB

/-- Every morphism `E(-L) → E(L)` factors through a trivial bundle. -/
def Factors {X : Scheme.{0}} (E : X.TB ι) (L : X.Line) : Prop :=
  ∀ f, (E.twist L⁻¹).Hom (E.twist L) f →
    ∃ (n : ℕ) (u : Matrix ι (Fin n) X.R0) (v : Matrix (Fin n) ι X.R0),
      TB.Hom 1 (E.twist L) u ∧ (E.twist L⁻¹).Hom 1 v ∧ u * v = f

end AlgebraicGeometry.Scheme.TB

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open Scheme BFlag Surf Jet

variable {k : Type} [Field k] [IsAlgClosed k] {d n : ℕ} (P : Panel k d)

/-- Bundle admits meromorphic splitting with pole bound C. -/
def HasSplit (C : ℤ) (E : (P.D n).TB ι) : Prop :=
  Nonempty (Split (P.mer E) (P.mer E.dual) C)

variable [ExpansionLaw]

lemma dualPair (E : (P.D n).TB ι) : DualPair (P.merLine n 1) (P.mer E) (P.mer E.dual) where
  smul _ hc _ hz := by simpa only [TB.twist_one] using P.mer_smul hc hz
  dot _ hx _ hz := P.mer_dual_dot (by rwa [TB.twist_one]) hz

lemma split_of_factors {E : (P.D n).TB ι} (a : ℕ)
    (h : E.Factors (P.HD n ^ (2*a))) : P.HasSplit a E := by
  have p := P.reg_pole_pow (n := n) a
  have f := (E.twist (P.HD n ^ (2*a))⁻¹).hom_id.smul_twist (p.mul p)
  rw [TB.twist_twist, inv_mul_cancel_left] at f
  obtain ⟨t,u,v,hu,hv,he⟩ := h _ f
  rw [TB.hom_from_one_col] at hu
  rw [TB.hom_to_one_row, TB.dual_twist, inv_inv] at hv
  obtain ⟨b,hb⟩ : ∃ b : Jet k (Mark d) n, prodAxis ^ a * b = 1 :=
    (prodAxis_isUnit.pow a).exists_right_inv
  have bound (r) : (b * P.expn n r).Hor (-a) := by
    rw [← zero_sub, ← hor_prodAxis_pow_mul, ← mul_assoc, hb, one_mul]
    exact (P.vert_expn r).toHor
  refine ⟨{
    τ := Fin t
    A := b • u.map (P.expn n)
    B := b • v.map (P.expn n)
    mul := ?_
    col_mem := fun j => P.mem_mer_iff.mpr ⟨_, _, hu j, fun i => ?_⟩
    row_mem := fun j => P.mem_mer_iff.mpr ⟨_, _, hv j, fun i => ?_⟩
    col_hor := fun _ _ => bound _
    row_hor := fun _ _ => bound _
  }⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul, he, rmap_smul, rmap_one]
    simp only [_root_.map_mul, _root_.map_pow, expn_pole]
    rw [smul_smul, mul_comm (b*b), mul_mul_mul_comm, hb, one_mul, one_smul]
  all_goals
    change _ = prodAxis ^ a * (b * _)
    rw [← mul_assoc, hb, one_mul]
    rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
