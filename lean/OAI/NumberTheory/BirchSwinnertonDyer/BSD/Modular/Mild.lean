module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.LocalRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo

/-!
# Mildness and quadratic twists in normalized bases
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open BSD.Common

variable {p q : Nat.Primes}

/-- Away from p, if wild has repeated eigenvalues throughout (scalar action),
require those eigenvalues all +1 and some tame generator not both −1. -/
def GRep.Mild (r : GRep (Gq q) (ZMod p)) : Prop :=
  (∀ w ∈ Wq q, r.tr w ^ 2 = 4) →
    (∀ w ∈ Wq q, r.tr w = 2) ∧ ∃ τ, IsTameGen τ ∧ r.tr τ ≠ -2

def Start.Mild (X : Start p) : Prop :=
  ∀ q, q ≠ p → (X.r.loc q).Mild

/-- Quadratic Dirichlet character as factors. -/
structure Quad where
  S : Finset Nat.Primes
  χ (q : Nat.Primes) : ℤ_[q]ˣ →ₜ* ℤˣ
  trivial (q : Nat.Primes) (hq : q ∉ S) (u : ℤ_[q]ˣ) : χ q u = 1

namespace Quad

variable (D : Quad)

/-- Galois character. -/
def gal : Gℚ →ₜ* ℤˣ where
  toFun g := ∏ q ∈ D.S, D.χ q (cyc ℚ q g)
  map_one' := by simp
  map_mul' := by intros; simp_rw [map_mul]; rw [Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ fun q _ => (D.χ q).continuous.comp (cyc_continuous ..)

lemma gal_Iq {σ : Gq q} (hσ : σ ∈ Iq q) :
    D.gal (loc q σ) = D.χ q (cyc ℚ_[q] q σ) := by
  change ∏ r ∈ D.S, D.χ r (cyc ℚ r (loc q σ)) = _
  simp_rw [cyc_loc]
  refine Finset.prod_eq_single q ?_ ?_
  · intro r _ ne
    rw [cyc_Iq ne.symm hσ,map_one]
  · intro h
    exact D.trivial _ h _

lemma gal_unram (hq : q ∉ D.S) {σ : Gq q} (hσ : σ ∈ Iq q) :
    D.gal (loc q σ) = 1 := by rw [D.gal_Iq hσ,D.trivial _ hq]

/-- Reindexing to restore complex conjugation. -/
def perm : Equiv.Perm (Fin 2) :=
  if D.gal qbarConj = 1 then 1 else Equiv.swap 0 1

end Quad

lemma sign_sq {R : Type*} [Ring R] (x : ℤˣ) : (x.val : R)^2 = 1 := by
  rcases Int.units_eq_one_or x with rfl|rfl <;> simp

namespace GRep

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Quadratic twist, with change of frame depending on parity at infinity. -/
def bend (ρ : GRep Gℚ R) (D : Quad) : GRep Gℚ R where
  toFun g := ((D.gal g).val : R) • Matrix.reindexAlgEquiv R R D.perm (ρ g)
  map_one' := by rw [map_one,map_one,map_one]; simp
  map_mul' := by
    intro g h
    rw [map_mul,map_mul,map_mul,Units.val_mul,Int.cast_mul,
      smul_mul_assoc,mul_smul_comm,mul_smul]
  continuous_toFun := by
    have c : Continuous fun g => ((D.gal g).val : R) :=
      (continuous_of_discreteTopology (f := fun x : ℤˣ => (x.val : R))).comp D.gal.continuous
    exact c.smul (ρ.continuous.matrix_submatrix _ _)

variable (ρ : GRep Gℚ R) (D : Quad)

lemma bend_apply (g : Gℚ) :
    ρ.bend D g = ((D.gal g).val : R) • Matrix.reindexAlgEquiv R R D.perm (ρ g) := rfl

lemma bend_det (g : Gℚ) : (ρ.bend D g).det = (ρ g).det := by
  rw [bend_apply,Matrix.det_smul,Fintype.card_fin,sign_sq,one_mul]
  exact Matrix.det_reindex_self ..

lemma bend_tr (g : Gℚ) : (ρ.bend D).tr g = ((D.gal g).val : R) * ρ.tr g := by
  rw [tr,bend_apply,Matrix.trace_smul,smul_eq_mul]
  congr 1
  exact D.perm.symm.sum_comp (fun i => ρ g i i)

lemma bend_big_det (g h : Gℚ) :
    (ρ.bend D g * ρ.bend D h - ρ.bend D h * ρ.bend D g).det =
    (ρ g * ρ h - ρ h * ρ g).det := by
  rw [← map_mul,← map_mul,bend_apply,bend_apply,
    show D.gal (h*g) = D.gal (g*h) by rw [map_mul,map_mul,mul_comm],
    ← smul_sub,← map_sub,Matrix.det_smul,Fintype.card_fin,sign_sq,one_mul,
    map_mul ρ,map_mul ρ]
  exact Matrix.det_reindex_self ..

lemma extend_bend (S : Type*) [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [Algebra R S] [ContinuousSMul R S] :
    (ρ.bend D).extend S = (ρ.extend S).bend D := by
  ext g i j
  rw [extend_entry,bend_apply,bend_apply,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,map_mul,map_intCast]
  rfl

lemma bend_unram_iff (hq : q ∉ D.S) : (ρ.bend D).UnramAt q ↔ ρ.UnramAt q := by
  unfold UnramAt Unram
  refine forall_congr' fun σ => forall_congr' fun hσ => ?_
  rw [loc_apply,loc_apply,bend_apply,D.gal_unram hq hσ,
    Units.val_one,Int.cast_one,one_smul]
  exact map_eq_one_iff _ (AlgEquiv.injective _)

variable {ρ}

lemma Cyclo.bend [Algebra ℤ_[p] R] (h : ρ.Cyclo p) : (ρ.bend D).Cyclo p := by
  intro g; rw [bend_det,h]

lemma bend_conj (h : ρ qbarConj = signMat R) :
    ρ.bend D qbarConj = signMat R := by
  rw [bend_apply,h,Quad.perm]
  split
  next he =>
    rw [he,Units.val_one,Int.cast_one,one_smul]; rfl
  next he =>
    have hm := (Int.units_eq_one_or _).resolve_left he
    rw [hm,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_smul,one_smul]
    ext i j
    change -signMat R ((Equiv.swap 0 1).symm i) ((Equiv.swap 0 1).symm j) = _
    fin_cases i <;> fin_cases j <;> simp [signMat]

end GRep

/-- Twist of the residual datum. -/
def Start.bend (X : Start p) (D : Quad) : Start p where
  small := X.small
  r := X.r.bend D
  cyclo := X.cyclo.bend D
  conj := GRep.bend_conj D X.conj
  big := by simpa only [GRep.bend_det,GRep.bend_big_det] using X.big

lemma Start.Restore.bend {X : Start p} {ρ : GRep Gℚ ℤ_[p]}
    (h : X.Restore ρ) (D : Quad) : (X.bend D).Restore (ρ.bend D) where
  cyclo := h.cyclo.bend D
  conj := GRep.bend_conj D h.conj
  red := by rw [GRep.extend_bend,h.red]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
