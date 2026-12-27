module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Tints
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.PutVec

/-! # From white to ordinary coordinates -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
variable {R : Realization} {p : Nat.Primes}
variable {I : Type} {S : Sense R p I}
variable {x y z : Wrd I}
variable {i : I}
variable {A B : Matrix y.ι x.ι S.per.A} {a b : S.per.A}
variable {M N : Matrix y.ι x.ι (Brume p)}

/-- White coefficient to Laurent ring. -/
def drip (S : Sense R p I) : Brume p →+* S.per.L :=
  S.per.incl.comp (Brume.red p S.n).toRingHom

/-- The ordinary coordinate matrix corresponding to M, times a,
has integral lift A. -/
def Glimmer (S : Sense R p I) (i : I) {x y : Wrd I}
    (M : Matrix y.ι x.ι (Brume p))
    (A : Matrix y.ι x.ι S.per.A) (a : S.per.A) : Prop :=
  A.map S.per.incl * (S.basis x i).val =
    S.per.incl a • ((S.basis y i).val * M.map S.drip)

namespace Glimmer

lemma unique (hf : S.Glimmer i M A a) (hg : S.Glimmer i M B a) :
    A = B := by
  have h : A.map S.per.incl = B.map S.per.incl := by
    simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using
      congrArg (· * (S.basis x i)⁻¹.val) (hf.trans hg.symm)
  ext j v : 1
  exact phasePeriod_injective (congrFun (congrFun h j) v)

lemma zero : S.Glimmer i (x:=x) (y:=y) 0 0 a := by
  simp [Glimmer, Matrix.map_zero]

lemma one : S.Glimmer i (x:=x) (y:=x) 1 1 1 := by
  simp [Glimmer, Matrix.map_one]

lemma neg (hf : S.Glimmer i M A a) :
    S.Glimmer i (-M) (-A) a := by
  rw [Glimmer, Matrix.map_neg _ (map_neg _), Matrix.map_neg _ (map_neg _),
    Matrix.neg_mul, Matrix.mul_neg, smul_neg, hf]

lemma add (hf : S.Glimmer i M A a) (hg : S.Glimmer i N B a) :
    S.Glimmer i (M+N) (A+B) a := by
  rw [Glimmer, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _),
    Matrix.add_mul, Matrix.mul_add, smul_add, hf, hg]

lemma comp {N : Matrix z.ι y.ι (Brume p)} {C}
    (hf : S.Glimmer i M A a) (hg : S.Glimmer i N C b) :
    S.Glimmer i (N*M) (C*A) (a*b) := by
  rw [Glimmer, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, hf,
    Matrix.mul_smul, ← Matrix.mul_assoc, hg, Matrix.smul_mul, Matrix.mul_assoc, map_mul, mul_smul]

lemma smap {α β U V : Type*} [Semiring U] [Semiring V]
    (F : U →+* V) (r : U) (X : Matrix α β U) :
    (r • X).map F = F r • X.map F :=
  Matrix.map_smulₛₗ _ _ _ (map_mul F r) _

lemma scale (hf : S.Glimmer i M A a) (b : S.per.A) :
    S.Glimmer i M (b • A) (b*a) := by
  rw [Glimmer, smap, Matrix.smul_mul, hf, map_mul, mul_smul]

lemma scalar (r : Brume p) :
    S.Glimmer i (x:=x) (y:=x) (r • 1) (Brume.red p S.n r • (1 : Matrix x.ι x.ι S.per.A)) 1 := by
  rw [Glimmer, smap, smap, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_one _ (map_zero _) (map_one _), map_one, one_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  rfl

lemma dyed {F} (hf : S.Dyed i x y F M) :
    S.Glimmer i M (F.castInt _) 1 := by
  have eq : (F.castInt _).map S.per.incl = F.castInt _ := by
    ext u v : 1; exact map_intCast S.per.incl (F u v)
  rw [Glimmer, eq, map_one, one_smul]
  exact hf.symm

private lemma of_inv
    (h : (S.basis y i)⁻¹.val * A.map S.per.incl =
      S.per.incl a • (M.map S.drip * (S.basis x i)⁻¹.val)) :
    S.Glimmer i M A a := by
  have h' := congrArg (fun U => (S.basis y i).val * U * (S.basis x i).val) h
  rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul,
    Matrix.mul_one] at h'
  exact h'

variable (S i x) (bg : Option (Wrd I))

private lemma basis_val (j v) :
    (S.basis (x.onRight bg) i).val (x.pairRight bg j) (x.pairRight bg v) =
      (S.basis x i).val j.1 v.1 * (S.basis (bg.getD 1) i).val j.2 v.2 := by
  cases bg with
  | none =>
    change (S.basis x i).val j.1 v.1 = _ * (S.basis 1 i).val () ()
    rw [basis_one]
    exact (mul_one _).symm
  | some y =>
    change (S.basis (x*y) i).val j v = _
    rw [basis_mul]
    rfl

private lemma basis_inv (j v) :
    (S.basis (x.onRight bg) i)⁻¹.val (x.pairRight bg j) (x.pairRight bg v) =
      (S.basis x i)⁻¹.val j.1 v.1 * (S.basis (bg.getD 1) i)⁻¹.val j.2 v.2 := by
  cases bg with
  | none =>
    change _ = _ * (S.basis 1 i)⁻¹.val () ()
    rw [basis_one]
    exact (mul_one _).symm
  | some y =>
    change (S.basis (x*y) i)⁻¹.val j v = _
    rw [basis_mul]
    rfl

variable (h : x.ι) (v : x.ι → S.per.A)

lemma put (hv : ∀ j, S.per.incl (v j) = S.per.incl a * (S.basis x i).val j h) :
    S.Glimmer i (x.put bg _ h) (x.putVec bg v) a := by
  rw [Glimmer, WW.map_put, WW.map_putVec]
  ext u w : 1
  obtain ⟨u,rfl⟩ := (x.pairRight bg).surjective u
  rw [Matrix.smul_apply, WW.mul_put_apply, basis_val, Matrix.mul_apply]
  simp [hv, mul_assoc]

lemma take (hv : ∀ j, S.per.incl (v j) = S.per.incl a * (S.basis x i)⁻¹.val h j) :
    S.Glimmer i (x.take bg _ h) (x.takeVec bg v) a := by
  apply of_inv
  rw [WW.map_take, WW.map_takeVec]
  ext u w : 1
  obtain ⟨w,rfl⟩ := (x.pairRight bg).surjective w
  rw [Matrix.smul_apply, WW.take_mul_apply, basis_inv, Matrix.mul_apply]
  simp [hv]
  ring

end Glimmer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
