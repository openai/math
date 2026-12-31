module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.Semi
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Excision

/-!
# Chern character components for constant-rank vector bundles

We use the power-sum definition. Given the projectivization and its
tautological class h, the d-th power sum can be computed as the
trace of multiplication by h^d on the projective bundle cohomology,
a free module on h^i over the cohomology of the base.

For a relative situation this has the advantage of using only the
projective bundle property of the two fibres. No need to split/universalize
the bundle to construct classes on total spaces over non-fields. We prove
a criterion for the classes to transport in this sense.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K R : Type} [Field K] [Field R]

def PB (X : Over (spec K)) (V : QC X.left) : Over (spec K) :=
  Over.mk (Grass.π V 1 ≫ X.hom)

def pbMap (X : Over (spec K)) (V : QC X.left) : PB X V ⟶ X :=
  Over.homMk _ rfl

variable (T : HTheory K R)

def hyper (X : Over (spec K)) (V : QC X.left) : T.H (PB X V) 2 :=
  T.c _ (ProjB.O1 V).cls

abbrev HasPower (X : Over (spec K)) (V : QC X.left) (r : ℕ) : Prop :=
  GAlg.PowerBasis (T.pull (pbMap X V)) r (T.hyper X V)


open Classical in
def ch (X : Over (spec K)) (V : QC X.left) (r d : ℕ) : T.H X (2*d) :=
  if h : T.HasPower X V r then
    (d.factorial : R)⁻¹ •
      ∑ i : Fin r,
        h.coord ((T.H _).pow (T.hyper X V) (d+i.val))
          ⟨i,2*d,(Nat.mul_add ..).symm⟩
  else 0

lemma ch_zero_rank (X : Over (spec K)) (V : QC X.left) (d : ℕ) :
    T.ch X V 0 d = 0 := by simp [ch]

private lemma power_transport
    {S : Type} [Field S] {A A' : GAlg R} {B B' : GAlg S} {σ : R →+* S}
    {r : ℕ} {a : A.Hom A'} {b : B.Hom B'}
    {s : A' 2} {t : B' 2}
    (p : GAlg.PowerBasis a r s) (q : GAlg.PowerBasis b r t)
    {f : GAlg.Semi σ A B} {g : GAlg.Semi σ A' B'}
    (sq : f.Square g a b)
    {u : S} (e : g 2 s = u • t) {k : ℕ} (x : A' k) :
    q.coord (g _ x) = fun i => u ^ i.i.val • f _ (p.coord x i) := by
  apply q.coord.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = GAlg.expand _ _ _ _ _
  conv_lhs => rw [← p.expand_coord x]
  unfold GAlg.Semi.Square at sq
  simp only [GAlg.expand_apply,map_sum,GAlg.Semi.map_cup,sq,
    GAlg.Semi.map_pow,e,GAlg.Semi.pow_smul,map_smul, LinearMap.smul_apply]

variable {L S : Type} [Field L] [Field S]
variable {T} {U : HTheory L S}
variable {X : Over (spec K)} {Y : Over (spec L)}

lemma ch_transport
    {σ : R →+* S} {r : ℕ} {V W}
    (p : 0 < r → T.HasPower X V r) (q : 0 < r → U.HasPower Y W r)
    {f : GAlg.Semi σ (T.H X) (U.H Y)} {g : GAlg.Semi σ (T.H (PB X V)) (U.H (PB Y W))}
    (sq : f.Square g (T.pull (pbMap _ _)) (U.pull (pbMap _ _)))
    {u : S} (hu : u ≠ 0) (e : g 2 (T.hyper _ _) = u • U.hyper _ _) (d : ℕ) :
    f _ (T.ch X V r d) = u ^ d • U.ch Y W r d := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [ch_zero_rank]
  specialize p hr
  specialize q hr
  rw [ch,ch,dite_eq_left p,dite_eq_left q,LinearMap.map_smulₛₗ,map_sum]
  rw [smul_comm (u ^ d), map_inv₀, map_natCast, Finset.smul_sum (r := u ^ d)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have := power_transport p q sq e ((T.H _).pow (T.hyper _ _) (d+i.val))
  rw [GAlg.Semi.map_pow,e,GAlg.Semi.pow_smul,map_smul,
    pow_add,mul_comm (u ^ d)] at this
  apply smul_right_injective _ (pow_ne_zero i.val hu)
  simp only [smul_smul]
  exact (congrFun this ⟨i,_,(Nat.mul_add ..).symm⟩).symm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
