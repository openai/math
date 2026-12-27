module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
Multiplication by the analytic variable on entire series, also
propagators with entire entries. We track it through final
completion; for a disk the action is the coordinate function.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category* C] [Preadditive C]

namespace P3.Vol

lemma Formal.monomial_id_comm {X Y : Formal C} (f : X ⟶ Y) (m : ℕ) :
    f ≫ Formal.monomial m (𝟙 _) = Formal.monomial m (𝟙 _) ≫ f := by
  ext n
  rw [Formal.comp_monomial_apply,Formal.monomial_comp_apply,
    Category.id_comp,Category.comp_id]

variable [CostCat C]

namespace Entire

def variableMap (X : Entire C) : X ⟶ X :=
  ⟨_,IsEntire.monomial (Tame.id _) 1⟩

@[reassoc]
lemma variableMap_naturality {X Y : Entire C} (f : X ⟶ Y) :
    f ≫ Y.variableMap = X.variableMap ≫ f :=
  ext (Formal.monomial_id_comm ..)

@[simp] lemma eval_variableMap {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
    (z : 𝕜) (X : Entire C) :
    (eval z).map (variableMap X) = z • 𝟙 _ := by
  rw [eval_map,variableMap, Formal.eval]
  dsimp only
  rw [tsum_eq_single 1]
  · simp
  · intro b hb
    simp [Formal.monomial_apply,hb]

end Entire

lemma EWeight.monomial {ι : Type*} {u w : ι → ℝ} {X Y : ι → C}
    {f : ∀ i, X i ⟶ Y i} (hf : Weight u w f) (n : ℕ) :
    EWeight u w (fun i => Formal.monomial n (f i)) := by
  intro c
  refine ScaledWeight.cases (fun i => i.2 = n) ?_ ?_
  · refine (((hf.reindex (fun i : {i : ι × ℕ // i.2 = n} => i.val.1)).mono ?_).of_le_add
      (Poly.const _ (c*n)) ?_).congr ?_
    · growth_bound
    · intro i; simp [i.property]
    · intro i; simp [i.property]
  · refine ScaledWeight.zero.congr ?_
    intro i
    simp [Formal.monomial_apply, i.property]

end P3.Vol

variable [CostCat C]

namespace Depth

lemma DBound.monomial {X Y : DSeq C} {F : Mat X Y} {l}
    (h : PBound l F) (n : ℕ) :
    EBound l (Mat.of (fun y x => Formal.monomial n (F y x)) :
      Mat X.formal Y.formal) :=
  ⟨h.source,h.target,h.regular,EWeight.monomial h.entries n⟩

namespace EntCat

def variableMap (X : EntCat C) : X ⟶ X :=
  ⟨_,(show PBound _ (Mat.id X.seq.base) from DBound.id).monomial 1 |>.isPropagator⟩

lemma coeff_variableMap (X : EntCat C) (n : ℕ) :
    coeff (variableMap X) n = if n = 1 then 𝟙 _ else 0 := by
  match n with
  | 0 | 1 | _+2 => rfl

lemma forget_variableMap (X : EntCat C) :
    (forget C).map (variableMap X) = Formal.monomial 1 (𝟙 _) := by
  funext n; exact coeff_variableMap X n

@[reassoc]
lemma variableMap_naturality {X Y : EntCat C} (f : X ⟶ Y) :
    f ≫ variableMap Y = variableMap X ≫ f := by
  apply (forget C).map_injective
  rw [Functor.map_comp,Functor.map_comp,forget_variableMap,forget_variableMap]
  exact Formal.monomial_id_comm ..

end EntCat
end Depth

namespace P5.Joint

open P3.Paired Depth

def zMap (A : Pair (EntCat C) ℤ) : A ⟶ A :=
  ⟨fun _ => EntCat.variableMap _, by
    constructor <;> exact fun _ => (EntCat.variableMap_naturality _).symm⟩

@[reassoc]
lemma zMap_naturality {A B : Pair (EntCat C) ℤ} (f : A ⟶ B) :
    f ≫ zMap B = zMap A ≫ f :=
  Pair.hom_ext (fun _ => EntCat.variableMap_naturality _)

end P5.Joint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
