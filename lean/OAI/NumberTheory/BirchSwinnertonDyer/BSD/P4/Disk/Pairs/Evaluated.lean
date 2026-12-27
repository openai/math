module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso.MIsoMore


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge

namespace BSD.P4.Disk.Pairs

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

def Pole (s : AInf p) (X : Matrix ι ι (Mer p)) : Prop :=
  ∃ n : ℕ, (Mer.of p (s ^ n) • X).Descends (Mer.of p)

/-- A matrix invertible over A_inf[1/s] inside Mer. -/
def Over (s : AInf p) (A : MIso ι ι (Mer p)) : Prop :=
  Pole s A.val ∧ Pole s A.inv

/-- Data needed from applying the equivalence to a pair, in coordinates.
The meromorphic frame is at frequency 1. -/
structure Evaluated (M : MIso ι ι (BDR p)) (A : MIso ι ι (Mer p)) : Prop where
  etale : Over (AInf.d p 0) A
  frobenius : Over (AInf.xi p 0) (A.symm * A.map (Mer.phi p 1))
  deRham : ((A.map (Mer.phi p 1)).map (Mer.eval p 0)).SameLattice (plus p) M

variable {s : AInf p} {A : MIso ι ι (Mer p)}

lemma Sandwich.over {B : MIso ι ι (Mer p)} {w : ℕ}
    (h : Sandwich (Mer.of p) (Mer.of p (s ^ w)) A B) :
    Over s (A.symm * B) :=
  ⟨⟨0,by rw [pow_zero,map_one,one_smul]; exact h.upper⟩,w,h.lower⟩

lemma Over.scale (h : Over s A) (k : ℕ) (v : (Mer p)ˣ)
    (e : Mer.of p (s ^ k) = (v : Mer p)) :
    Over s ((MIso.scalar ι v).symm * A) := by
  obtain ⟨⟨n,t⟩,m,r⟩ := h
  refine ⟨⟨n+k,?_⟩,m,?_⟩
  · rw [MIso.val_mul,MIso.val_symm,MIso.inv_scalar,Matrix.smul_mul,Matrix.one_mul,
      smul_smul,pow_add,map_mul,e,mul_assoc,Units.mul_inv,mul_one]
    exact t
  · rw [MIso.inv_mul,MIso.inv_symm,MIso.val_scalar,Matrix.mul_smul,Matrix.mul_one,smul_comm]
    exact r.smul ⟨_,e⟩

omit [Fintype ι] [DecidableEq ι] in
lemma Pole.eval {X : Matrix ι ι (Mer p)} (h : Pole s X) (i : ℤ) (u : IsUnit (legPlus p i s)) :
    (X.map (Mer.eval p i)).Descends (plus p) := by
  obtain ⟨n,t⟩ := h
  have v := (Mer.descends_iff _).mp t i
  rw [scaleMap,Mer.eval_of,map_pow] at v
  obtain ⟨b,hb⟩ := u.pow n
  have k := v.smul (s := plus p (↑(b⁻¹))) ⟨_,rfl⟩
  rw [smul_smul,← hb] at k
  unfold plus at k
  rwa [← map_mul,Units.inv_mul,map_one,one_smul] at k

lemma Over.eval (h : Over s A) (i : ℤ) (u : IsUnit (legPlus p i s)) :
    (A.map (Mer.eval p i)).Descends (plus p) :=
  MIso.Descends.of_injective (BDRPlus.inj p) (h.1.eval i u) (h.2.eval i u)

namespace Evaluated

variable {M : MIso ι ι (BDR p)}

lemma high (h : Evaluated M A) (i : ℤ) (hi : 0 ≤ i) :
    (A.map (Mer.eval p i)).Descends (plus p) :=
  h.etale.eval i (legPlus_d_unit p hi)

lemma low (h : Evaluated M A) (i : ℤ) (hi : i < 0) :
    (A.map (Mer.eval p i)).SameLattice (plus p) M := by
  have le : i ≤ 0-1 := by omega
  clear hi
  induction i, le using Int.leInductionDown with
  | base =>
    have r := h.deRham
    rwa [MIso.map_map,Mer.eval_comp_phi] at r
  | pred i hi ih =>
    have v := h.frobenius.eval i (legPlus_xi_unit p (by omega))
    rw [MIso.map_mul,MIso.map_symm,MIso.map_map,Mer.eval_comp_phi] at v
    exact (MIso.SameLattice.symm v).trans ih

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Evaluated
