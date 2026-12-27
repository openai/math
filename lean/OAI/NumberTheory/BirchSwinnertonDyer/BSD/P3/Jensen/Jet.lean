module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Toe

/-! # The jet functor, on formal series -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Jensen

open Vol
 Vol.Ban

variable {P : Probe} {𝕜 : Type} [RCLike 𝕜]

variable {n : ℕ} {X Y Z : Formal (Ban 𝕜 P)}

/-- On morphisms, truncated convolution. -/
def jetMap (n : ℕ) (f : X ⟶ Y) :
    pi (fun _ : Fin n ↦ X.base) ⟶ pi (fun _ : Fin n ↦ Y.base) :=
  liftPi fun i ↦ descPi (toe f i)

@[reassoc] lemma ι_jetMap_π (f : X ⟶ Y) (i j : Fin n) :
    ι _ j ≫ jetMap n f ≫ π _ i = toe f i j := by
  simp [jetMap]

@[reassoc] lemma jetMap_π (f : X ⟶ Y) (i : Fin n) :
    jetMap n f ≫ π _ i = ∑ j, π _ j ≫ toe f i j := descPi_eq_sum _

lemma jetMap_const (n : ℕ) {A B : Ban 𝕜 P} (f : A ⟶ B) :
    jetMap n (Formal.const f) = mapPi (fun _ ↦ f) := by
  refine pi_ext fun i ↦ pi_ext' fun j ↦ ?_
  rw [ι_jetMap_π, mapPi_π]
  erw [toe_const]
  by_cases h : j = i
  · subst j; simp
  · simp [h, Ne.symm h]

/-- The functor on series induced by action on the first `n`
coefficients. Index 0 is the constant slot. -/
@[instance_reducible]
def jet (n : ℕ) : Formal (Ban 𝕜 P) ⥤ Ban 𝕜 P where
  obj X := pi (fun _ : Fin n ↦ X.base)
  map f := jetMap n f
  map_id X := jetMap_const n (𝟙 X.base)
  map_comp {X Y Z} f g := by
    refine pi_ext fun i ↦ pi_ext' fun j ↦ ?_
    simp only [ι_jetMap_π, toe_comp, Category.assoc]
    rw [jetMap_π g]
    simp only [Preadditive.comp_sum, ι_jetMap_π_assoc]

lemma jet_obj (n : ℕ) (X : Formal (Ban 𝕜 P)) :
    (jet n).obj X = pi (fun _ : Fin n ↦ X.base) := rfl

@[reassoc]
lemma ι_jet_π (f : X ⟶ Y) (j i : Fin n) :
    ι _ j ≫ (jet n).map f ≫ π _ i = toe f i j := ι_jetMap_π ..

@[reassoc]
lemma jet_π (f : X ⟶ Y) (i : Fin n) :
    (jet n).map f ≫ π _ i = ∑ j, π _ j ≫ toe f i j := jetMap_π ..

lemma jet_const (n : ℕ) {A B : Ban 𝕜 P} (f : A ⟶ B) :
    (jet n).map (Formal.const f) = mapPi (fun _ ↦ f) := jetMap_const ..

instance (n : ℕ) : (jet (𝕜 := 𝕜) (P := P) n).Additive where
  map_add {X Y} f g := by
    refine pi_ext fun i ↦ pi_ext' fun j ↦ ?_
    simp [ι_jet_π, toe_add]

instance {R : Type*} [Semiring R] [Linear R (Ban 𝕜 P)] (n : ℕ) :
    (jet (𝕜 := 𝕜) (P := P) n).Linear R where
  map_smul {X Y} f r := by
    refine pi_ext fun i ↦ pi_ext' fun j ↦ ?_
    simp [ι_jet_π, toe_smul]

end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer
