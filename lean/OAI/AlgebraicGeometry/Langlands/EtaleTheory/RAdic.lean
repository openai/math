module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicBasic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Exact
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Graded
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Residue

/-! # Rational ℓ-adic cohomology algebra -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Adic

namespace Tower

lemma smul_integral {ℓ : ℕ} [Fact ℓ.Prime] {T : Tower ℓ}
    (x : T.Q) : ∃ (a : ℚ_[ℓ]), ∃ y, x = a • T.of y := by
  obtain ⟨n,y,e⟩ := clear x
  refine ⟨((ℓ^n : ℕ) : ℚ_[ℓ])⁻¹, y, ?_⟩
  rw [← e, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], inv_smul_smul₀]
  exact_mod_cast pow_ne_zero n (Fact.out (p := ℓ.Prime)).ne_zero

lemma lim.zsmul_val {ℓ : ℕ} {T : Tower ℓ} (a : ℤ) (x : T.lim) (n) :
    (a • x).val n = a • x.val n :=
  map_zsmul (T.π n) _ _

end Tower

namespace RAdic

variable (S : Site) (ℓ : ℕ) [Fact ℓ.Prime] (X : Spc)

abbrev co (i) := (unit ℓ S X).H i

def intOne : (co S ℓ X 0).lim :=
  (unit ℓ S X).enter.lim (unitOne ℓ S X)

abbrev intCup {i j k : ℕ} (e : i+j=k) :=
  (unitMul ℓ S X).cup e

@[instance_reducible]
def alg : GAlg ℚ_[ℓ] where
  V i := (co S ℓ X i).Q
  one := (co S ℓ X 0).of (intOne S ℓ X)
  cup {_ _ _} e := (intCup S ℓ X e).Q
  one_cup {i} e x := by
    obtain ⟨a,x,rfl⟩ := Tower.smul_integral x
    rw [map_smul,Tower.Pair.Q_of]
    congr 2
    exact Tower.lim.ext' fun n => (Residue.alg S (ℓ^(n+1)) X).one_cup e (x.val n)
  cup_one {i} e x := by
    obtain ⟨a,x,rfl⟩ := Tower.smul_integral x
    rw [map_smul,LinearMap.smul_apply,Tower.Pair.Q_of]
    congr 2
    exact Tower.lim.ext' fun n => (Residue.alg S (ℓ^(n+1)) X).cup_one e (x.val n)
  cup_assoc e₁ e₂ e₃ x y z := by
    obtain ⟨a,x,rfl⟩ := Tower.smul_integral x
    obtain ⟨b,y,rfl⟩ := Tower.smul_integral y
    obtain ⟨c,z,rfl⟩ := Tower.smul_integral z
    simp only [map_smul,LinearMap.smul_apply,Tower.Pair.Q_of]
    congr 4
    exact Tower.lim.ext' fun n =>
      (Residue.alg S (ℓ^(n+1)) X).cup_assoc e₁ e₂ e₃ (x.val n) (y.val n) (z.val n)
  cup_comm e x y := by
    obtain ⟨a,x,rfl⟩ := Tower.smul_integral x
    obtain ⟨b,y,rfl⟩ := Tower.smul_integral y
    simp only [map_smul,LinearMap.smul_apply,Tower.Pair.Q_of]
    rw [smul_comm (_ : ℤ) a, smul_comm (_ : ℤ) b, smul_comm b a, ← map_zsmul]
    congr 3
    apply Tower.lim.ext'
    intro n
    rw [Tower.lim.zsmul_val]
    exact (Residue.alg S (ℓ^(n+1)) X).cup_comm e (x.val n) (y.val n)

lemma one : (alg S ℓ X).one = (co S ℓ X 0).of (intOne S ℓ X) := rfl

lemma cup {i j k : ℕ} (e : i+j=k) : (alg S ℓ X).cup e = (intCup S ℓ X e).Q := rfl

variable {X} {Y Z : Spc}

def intPull (f : Y ⟶ X) (i) : (co S ℓ X i).Hom (co S ℓ Y i) :=
  (unit ℓ S X).pullH f i

omit [Fact ℓ.Prime] in
lemma intPull_id (i) : intPull S ℓ (𝟙 X) i = (co S ℓ X i).id :=
  pullH_id _ i

omit [Fact ℓ.Prime] in
lemma intPull_comp (g : Z ⟶ Y) (f : Y ⟶ X) (i) :
    intPull S ℓ (g ≫ f) i = (intPull S ℓ g i).comp (intPull S ℓ f i) :=
  (pullH_pullH (unit ℓ S X) f g i).symm

lemma pull_intOne (f : Y ⟶ X) :
    (intPull S ℓ f 0).lim (intOne S ℓ X) = intOne S ℓ Y :=
  Tower.lim.ext' fun n => (Residue.pull S (ℓ^(n+1)) f).map_one

omit [Fact ℓ.Prime] in
lemma intPull_cup (f : Y ⟶ X) {i j k : ℕ} (e : i+j=k) :
    (intCup S ℓ X e).Comm (intCup S ℓ Y e)
      (intPull S ℓ f i) (intPull S ℓ f j) (intPull S ℓ f k) :=
  (unitMul ℓ S X).pullH f e

def pull (f : Y ⟶ X) : (alg S ℓ X).Hom (alg S ℓ Y) where
  f i := (intPull S ℓ f i).Q
  map_one := by rw [one,Tower.Hom.Q_of,pull_intOne]; rfl
  map_cup e := (intPull_cup S ℓ f e).Q

lemma pull_apply (f : Y ⟶ X) (i) : pull S ℓ f i = (intPull S ℓ f i).Q := rfl

lemma pull_id : pull S ℓ (𝟙 X) = (alg S ℓ X).id := by
  ext i : 2
  rw [pull_apply, intPull_id, Tower.id_Q]; rfl

lemma pull_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    pull S ℓ (g ≫ f) = (pull S ℓ g).comp (pull S ℓ f) := by
  ext i : 2
  rw [pull_apply, intPull_comp,Tower.Hom.comp_Q]; rfl

end RAdic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
