module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti

/-!
# The Betti cone for a lantern

Space $C=H^\bullet(\operatorname{cone}(\text{slant}))$,
maps in/out, and the external product to pull back along.
Any coefficients; normalization used only after passing to a
characteristic-zero field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate Sing

namespace Lantern

variable {X : QP ℚ} (l : Lantern X)

/-- Total cohomology of the slant cone. -/
abbrev C (M : Type) [AddCommGroup M] : DG := (l.slant.cone.pt here).B M

variable (M : Type) [AddCommGroup M]

/-- The map into the cone. -/
abbrev inC : (X.B here M).Hom (l.C M) 1 := (l.slant.π.pt here).B M

/-- The map out of the cone. -/
abbrev outC : (l.C M).Hom ((X ×ᶜ X).B here M) := (l.slant.ι.pt here).B M

lemma inC_smul {R : Type} [CommRing R] [Module R M] (q : R) (x) :
    l.inC M (q • x) = q • l.inC M x :=
  ((l.slant.π.pt here).B_linear M R).map_smul q x

lemma outC_smul {R : Type} [CommRing R] [Module R M] (q : R) (x) :
    l.outC M (q • x) = q • l.outC M x :=
  ((l.slant.ι.pt here).B_linear M R).map_smul q x

variable {M} {N : Type} [AddCommGroup N]

abbrev cCoeff (f : M →+ N) : (l.C M).Hom (l.C N) := (l.slant.cone.pt here).coeff f

lemma inC_coeff (f : M →+ N) (x) :
    l.inC N (bCoeff _ f x) = l.cCoeff f (l.inC M x) :=
  (Dia.coeff_B (l.slant.π.pt here) f x).symm

lemma outC_coeff (f : M →+ N) (x) :
    l.outC N (l.cCoeff f x) = bCoeff _ f (l.outC M x) :=
  (Dia.coeff_B (l.slant.ι.pt here) f x).symm

variable {K : Type} [Field K]

/-- External product normalized by the square of the mass.
This is the class from which we get a lift in $C$. -/
def spark (x y : X.B here K) : (X ×ᶜ X).B here K :=
  ((l.mass : K)^2)⁻¹ • bCup _ K
    ((ProdCat.fst X X).B here K x)
    ((ProdCat.snd X X).B here K y)

lemma deg_spark {m n : ℤ} {x y : X.B here K}
    (hx : (X.B here K).Deg m x) (hy : (X.B here K).Deg n y) :
    ((X ×ᶜ X).B here K).Deg (m+n) (l.spark x y) :=
  ((bCup _ K).deg (((ProdCat.fst X X).B here K).deg₀ hx)
    (((ProdCat.snd X X).B here K).deg₀ hy)).smul _

lemma coeff_spark {L : Type} [Field L] (u : K →+* L) (x y) :
    bCoeff _ u.toAddMonoidHom (l.spark x y) =
      l.spark (bCoeff _ u.toAddMonoidHom x) (bCoeff _ u.toAddMonoidHom y) := by
  rw [spark, spark,
    bCoeff_semilinear _ u.toAddMonoidHom u (fun r x ↦ map_mul u r x),
    map_inv₀, map_pow, map_natCast, bCoeff_bCup, QP.Hom.B_bCoeff, QP.Hom.B_bCoeff]

def sparkLeft (y : X.B here K) : (X.B here K) →ₗ[K] (X ×ᶜ X).B here K where
  toFun x := l.spark x y
  map_add' x x' := by simp [spark, smul_add]
  map_smul' r x := by
    simp only [spark, RingHom.id_apply,
      ((ProdCat.fst X X).B_linear here K K).map_smul, (bCup_bilinear _ K).smul_left]
    exact smul_comm ..

lemma spark_sum {I : Type*} (s : Finset I) (w : I → K) (x : I → X.B here K) (y) :
    l.spark (∑ i ∈ s, w i • x i) y = ∑ i ∈ s, w i • l.spark (x i) y := by
  change l.sparkLeft y _ = _
  simp only [map_sum, map_smul]
  rfl

/-- That condition on a lantern which we use so the cone gives
an extension. -/
def Dark : Prop := ∀ z, (l.slant.pt here).B ℚ z = 0

end Lantern
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
