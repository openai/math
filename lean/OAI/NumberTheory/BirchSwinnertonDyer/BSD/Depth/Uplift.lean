module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MomentStatic

/-!
# Weight-system preserving functors on analytic categories

A continuous additive functor preserving weight bounds
(`WSys.Preserves` between weightSys) automatically does so for entire
propagators (`.pentire`) and, if real-linear, for PM (`.pmoment`).
The lifted functors commute with the static, head, and forgetful functors.

Used at complexification.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol

namespace BSD.Depth

universe w

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {P : C ⥤ D}

instance [P.Additive] [P.Faithful] : (Formal.map P).Faithful where
  map_injective {X Y f g} h := by
    ext n
    apply P.map_injective
    exact congrArg (fun h : (Formal.map P).obj X ⟶ (Formal.map P).obj Y => h n) h

variable [CostCat C] [CostCat D]

namespace WSys.Preserves

variable (hp : (weightSys.{w} C).Preserves (weightSys D) P id)
include hp

variable {I : Type w} {A B : I → C} {u w : I → ℝ}

lemma map_weight {F : ∀ i, A i ⟶ B i} (h : Weight u w F) :
    Weight u w (fun i => P.map (F i)) :=
  (hp.good (r := fun _ => ()) h).weight

lemma map_eweight [P.Additive] {F : ∀ i, Series (A i) (B i)} (h : EWeight u w F) :
    EWeight u w (fun i => (Formal.map P).map (F i)) :=
  fun c => hp.map_weight (h c)

variable [P.Additive]

lemma pentire :
    (entireSys.{w} C).Preserves (entireSys D) (Formal.map P) id where
  continuous X Y := by
    apply Formal.continuous_iff.mpr
    intro n
    exact (hp.continuous _ _).comp (continuous_apply n)
  good h := hp.map_eweight h.eweight

variable [Linear ℝ C] [Linear ℝ D] [P.Linear ℝ]

lemma map_pmweight {F : ∀ i, Series (A i) (B i)} {a b : I → ℝ}
    (h : PMWeight u a b w F) :
    PMWeight u a b w (fun i => (Formal.map P).map (F i)) :=
  (PMWeight.map_iff (fun _ => P)).mpr (hp.map_weight h)

lemma pmoment :
    (pmSys.{w} C).Preserves (pmSys D) (Formal.map P) id where
  continuous := hp.pentire.continuous
  good h := hp.map_pmweight h.pmweight

end WSys.Preserves

variable [P.Additive]

omit [CostCat C] [CostCat D] in
lemma Mat.formal_map {X Y : DSeq C} (F : Mat X Y) :
    F.formal.map (Formal.map P) = (F.map P).formal := by
  ext y x (_|n)
  · rfl
  · exact P.map_zero _ _

omit [CostCat C] [CostCat D] in
lemma Mat.head_map {X Y : DSeq (Formal C)} (F : Mat X Y) :
    (F.map (Formal.map P)).head = F.head.map P := rfl

namespace WSys.Preserves

variable (hp : (weightSys.{0} C).Preserves (weightSys D) P id)

lemma pentire_static_map {X Y : PropCat C} (f : X ⟶ Y) :
    hp.pentire.lift.map ((EntCat.static C).map f) =
      (EntCat.static D).map (hp.lift.map f) :=
  MatSystem.hom_ext (Mat.formal_map f.mat)

lemma pentire_head :
    hp.pentire.lift ⋙ EntCat.head D = EntCat.head C ⋙ hp.lift := by rfl

variable [Linear ℝ C] [Linear ℝ D] [P.Linear ℝ] [CostLinear ℝ C] [CostLinear ℝ D]

lemma pmoment_static_map {X Y : PropCat C} (f : X ⟶ Y) :
    hp.pmoment.lift.map ((PMCat.static C).map f) =
      (PMCat.static D).map (hp.lift.map f) :=
  MatSystem.hom_ext (Mat.formal_map f.mat)

lemma pmoment_head :
    hp.pmoment.lift ⋙ PMCat.head D = PMCat.head C ⋙ hp.lift := by rfl

lemma pmoment_entire :
    hp.pmoment.lift ⋙ PMCat.entire D = PMCat.entire C ⋙ hp.pentire.lift := by rfl

end WSys.Preserves

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
