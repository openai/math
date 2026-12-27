module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round.Turn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Slope.Hecke

/-!
The pure relation gives a finite orbit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Topology
open scoped Real Manifold
open Function.Periodic (qParam)

namespace Round

open Slope

private def space : Subring (ℍ → ℂ) where
  carrier := {g | Controlled g}
  zero_mem' := Controlled.zero
  one_mem' := Controlled.one
  add_mem' := Controlled.add
  mul_mem' := Controlled.mul
  neg_mem' := Controlled.neg

private theorem finite_roots {ι : Type} [Fintype ι] (b : ι → ℍ → ℂ)
    (hb : ∀ i, Controlled (b i)) (u : ι → ℕ) (m : ℕ)
    (ne : (∑ i, if u i = m then b i else 0) ≠ 0) :
    {g | Controlled g ∧ ∑ i, b i * g ^ u i = 0}.Finite := by
  have : NoZeroDivisors space := by
    constructor
    rintro ⟨f,hf⟩ ⟨g,hg⟩ e
    rcases (UpperHalfPlane.mul_eq_zero_iff (Controlled.holo hf) (Controlled.holo hg)).mp
      (congrArg Subtype.val e) with h|h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have := NoZeroDivisors.to_isDomain space
  let c (i) : space := ⟨b i,hb i⟩
  let p := ∑ i, Polynomial.monomial (u i) (c i)
  have nz : p ≠ 0 := by
    intro h
    have := congrArg (fun q => (q.coeff m).val) h
    simp [p,apply_ite Subtype.val,Polynomial.coeff_monomial] at this
    exact ne this
  refine ((_root_.Polynomial.finite_setOfPred_isRoot nz).image Subtype.val).subset ?_
  rintro g ⟨hg,t⟩
  refine ⟨⟨g,hg⟩,Subtype.ext ?_,rfl⟩
  simp [p,Polynomial.eval_finsetSum]
  exact t


private theorem turn_weight (k : ℚ) (g γ τ) (q : Quad) (flat : uA q = 0) :
    m4 A X Y g q (γ • τ) =
    J γ τ ^ (Link.weight k q) * m4 A X Y (turn k g γ) q τ := by
  simp only [m4,m3,Link.weight,flat,uX,uY,uF,pow_zero,one_mul,
    Pi.mul_apply,Pi.pow_apply,Nat.cast_zero,zero_mul,zero_add]
  rw [transform formX (Subgroup.mem_top _), transform formY (Subgroup.mem_top _),
    turn_eval k g]
  simp only [Complex.cpow_add _ _ (J_ne γ τ),Complex.cpow_nat_mul,Complex.cpow_ofNat,
    zpow_ofNat,mul_pow]
  ring


variable {S U : Finset Nat.Primes} {a : ℕ → ℤ}

private theorem relation (h : Eigen S U a) (l : Tie (LF a)) (w : l.ι → ℂ) :
    ∑ i, w i • (l.c i • m4 A X Y (f a) (l.q i)) = 0 ↔ ∀ i j, w i = w j := by
  rw [← (Expansion.sum (fun i _ => ((h.exp4 _).smul (l.c i)).smul (w i))).zero_iff,
    ← inc_inj.eq_iff]
  simp only [map_zero,map_sum,map_smul,C4,map_m4]
  exact l.scaling w

/-- Finite orbit, from algebraic dependence. -/
theorem finite (h : Eigen S U a) (dep : ¬ LinearIndependent ℂ (C4 a)) :
    ∃ k N, Cycle k (f a) N := by
  obtain ⟨l,flat⟩ := levelled h dep
  obtain ⟨k,pure⟩ := weight h l
  refine ⟨k, cycle h.expF.control ?_⟩
  let b i := l.c i • m3 A X Y (l.q i).1
  let u i := uF (l.q i)
  obtain ⟨i,j,ne⟩ := l.varies (regular h)
  refine (finite_roots b (fun _ => (exp3 _).control.smul _) u (u i) ?_).subset ?_
  · intro z
    let w (x) : ℂ := if u x = u i then 1 else 0
    have dw : w i ≠ w j := by simp [w,u,Ne.symm ne]
    refine dw ((relation h l w).mp ?_ i j)
    have t := congrArg (· * f a ^ u i) z
    rw [Finset.sum_mul,zero_mul] at t
    refine Eq.trans (Finset.sum_congr rfl (fun x _ => ?_)) t
    unfold w b
    split
    · rename_i e
      rw [one_smul,smul_mul_assoc, ← e]; rfl
    · rw [zero_smul,zero_mul]
  · rintro _ ⟨γ,hγ,rfl⟩
    refine ⟨turn_control h.expF.control hγ, ?_⟩
    simp only [b,smul_mul_assoc]
    funext τ
    have t := congrFun ((relation h l (fun _ => 1)).mpr (fun _ _ => rfl)) (γ • τ)
    simp only [one_smul,Pi.zero_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at t ⊢
    have nz : J γ τ ^ Link.weight k (l.q i) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (J_ne γ τ))
    apply mul_left_cancel₀ nz
    rw [mul_zero,Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl (fun x _ => ?_)) t
    rw [turn_weight k _ _ _ _ (flat x),pure i x,mul_left_comm]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round
