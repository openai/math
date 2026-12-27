module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SashMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Glimmer

/-! # Glimmer compatibility with reduction and spectators -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3
open scoped Kronecker
variable {R : Realization} {p : Nat.Primes}
variable {I J : Type}
variable {S : Sense R p I} {T : Sense R p J}
variable {x y : Wrd I} {x' y' : Wrd J}
variable {i : I} {D : Type} [DecidableEq D]

abbrev turnA (h : T.n ≤ S.n) : S.per.A →+* T.per.A :=
  S.reduceA h

lemma turn_z (h : T.n ≤ S.n) : turnA h S.per.z = T.per.z :=
  S.reduce_z h

/-- Glimmer data transfer to another sensor, at lower or equal exponent,
with an extra spectator register. -/
def Fans (h : T.n ≤ S.n) (i : I) (j : J)
    (a : x'.ι ≃ x.ι × D) (b : y'.ι ≃ y.ι × D)
    (M : Matrix y.ι x.ι (Brume p)) (M' : Matrix y'.ι x'.ι (Brume p)) : Prop :=
  ∀ n : ℕ, ∀ A, S.Glimmer i M A (S.per.z^n) →
    T.Glimmer j M' (flank a b (A.map (turnA h))) (T.per.z^n)

variable {M : Matrix y.ι x.ι (Brume p)} {A : Matrix y.ι x.ι S.per.A}

lemma Glimmer.reduce {n : ℕ} (g : S.Glimmer i M A (S.per.z^n)) {m} (h : m ≤ S.n) :
    (S.withN m).Glimmer i M (A.map (S.reduceA h)) ((S.withN m).per.z^n) := by
  have bx : ∀ x, (S.basis x i).val.map (S.reduceL h) = ((S.withN m).basis x i).val :=
    fun x => S.reduce_basis x i h
  have ae : (A.map S.per.incl).map (S.reduceL h) =
      (A.map (S.reduceA h)).map (S.withN m).per.incl := by
    ext u v : 1
    exact S.reduce_incl h _
  have me : (M.map S.drip).map (S.reduceL h) = M.map (S.withN m).drip := by
    ext u v : 1
    exact (S.reduce_incl h (Brume.red p S.n (M u v))).trans
      (congrArg (S.withN m).per.incl (Brume.reduce_red h (M u v)))
  have hg := congrArg (fun V => V.map (S.reduceL h)) g
  rw [Matrix.map_mul, Glimmer.smap, Matrix.map_mul, S.reduce_incl, map_pow (S.reduceA _),
    S.reduce_z, ae, me, bx, bx] at hg
  exact hg

lemma Fans.red {m} (h : m ≤ S.n) :
    Fans (T:=S.withN m) (S:=S) h i i
      (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm M M := by
  intro n A g
  rw [flank_unit]
  exact g.reduce h

variable (B : AxBlock (Refinement.Axis 0) J) (e : I ↪ J)

lemma Glimmer.grow {n : ℕ} (g : S.Glimmer i M A (S.per.z^n)) :
    (S.withB B).Glimmer (x:=x.reaxis e) (y:=y.reaxis e) (e i) M
      (A.map (turnA (S:=S) (T:=S.withB B) le_rfl)) ((S.withB B).per.z^n) := by
  rw [Glimmer, S.basis_reaxis x i B e.injective, S.basis_reaxis y i B e.injective]
  exact g.reduce le_rfl

lemma Fans.grow :
    Fans (T:=S.withB B) (S:=S) (x':=x.reaxis e) (y':=y.reaxis e) le_rfl i (e i)
      (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm M M := by
  intro n A g
  erw [flank_unit]
  exact g.grow B e

private lemma map_pair {X Y X' Y' U V : Type*} [Semiring U] [Semiring V]
    (f : U →+* V) (A : Matrix Y X U) (B : Matrix Y' X' U) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by ext; simp

private lemma basis_pair (S : Sense R p I) (x y : Wrd I) (i) :
    (S.basis (x*y) i).val = (S.basis x i).val ⊗ₖ (S.basis y i).val := by
  rw [basis_mul]; rfl

section
variable {R₁ R₂ R₃ : Type*} [CommSemiring R₁] [CommSemiring R₂] [CommSemiring R₃]
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq W]
variable {f : R₁ →+* R₃} {g : R₂ →+* R₃}
variable {A : Matrix V U R₁} {B : Matrix V U R₂}
variable {X : Matrix U U R₃} {Y : Matrix V V R₃} {c : R₃}

private lemma left_aux (h : A.map f * X = c • (Y * B.map g)) (Z : Matrix W W R₃) :
    (A ⊗ₖ 1).map f * (X ⊗ₖ Z) = c • ((Y ⊗ₖ Z) * (B ⊗ₖ 1).map g) := by
  rw [map_pair, map_pair, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_one _ (map_zero _) (map_one _),
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, h, Matrix.smul_kronecker]

private lemma right_aux (h : A.map f * X = c • (Y * B.map g)) (Z : Matrix W W R₃) :
    (1 ⊗ₖ A).map f * (Z ⊗ₖ X) = c • ((Z ⊗ₖ Y) * (1 ⊗ₖ B).map g) := by
  rw [map_pair, map_pair, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_one _ (map_zero _) (map_one _),
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, h, Matrix.kronecker_smul]

end

lemma Glimmer.left {a} (g : S.Glimmer i M A a) (z : Wrd I) :
    S.Glimmer (x:=x*z) (y:=y*z) i (M ⊗ₖ 1) (A ⊗ₖ 1) a := by
  rw [Glimmer, basis_pair, basis_pair]
  exact left_aux g (S.basis z i).val

lemma Glimmer.right {a} (g : S.Glimmer i M A a) (z : Wrd I) :
    S.Glimmer (x:=z*x) (y:=z*y) i (1 ⊗ₖ M) (1 ⊗ₖ A) a := by
  rw [Glimmer, basis_pair, basis_pair]
  exact right_aux g (S.basis z i).val

lemma Fans.left (z : Wrd J) :
    Fans (T:=S.withB B) (S:=S) (x':=x.reaxis e * z) (y':=y.reaxis e * z)
      (D:=z.ι) le_rfl i (e i) (Equiv.refl _) (Equiv.refl _) M (M ⊗ₖ 1) :=
  fun _ _ g => (g.grow B e).left z

lemma Fans.right (z : Wrd J) :
    Fans (T:=S.withB B) (S:=S) (x':=z * x.reaxis e) (y':=z * y.reaxis e)
      (D:=z.ι) le_rfl i (e i) (Equiv.prodComm ..) (Equiv.prodComm ..) M (1 ⊗ₖ M) := by
  intro n A g
  erw [flank_right]
  exact (g.grow B e).right z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
