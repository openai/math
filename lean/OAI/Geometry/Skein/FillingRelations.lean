import OAI.Geometry.Skein.TangleCategory

/-!
A linear assignment on fillings descends to the skein module when it respects the defining
relations. Filled diagrams generate the quotient.
-/

namespace OAI.Geometry.Skein.Filling

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Skein TangleCategory Function

variable {K : BallOperations} {W : OrientedAmbient} {P : AdmissibleFamily K W}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

structure RespectsRelations (f : P → V) : Prop where
  isotopy (a b : P) : a.1.Isotopic b.1 → f a = f b
  insert (a b : P) : a.1.Insert b.1 → f a = f b
  reparametrize (a b : P) :
    List.Forall₂ LabelledBall.Reparametrizes a.1.list b.1.list → Set.EqOn a.1.w b.1.w a.1.exterior → f a = f b
  permute (a b : P) (l r i j) :
    a.1.list = l ++ (i :: j :: r) → b.1.list = l ++ (j :: i :: r) →
    a.1.w = b.1.w →
    f a = ((-1 : ℂ)^(i.lbl.g.1 * j.lbl.g.1)) • f b
  linear (a b c : P) (l r h L g) (x y : K.Label L g) (α β : ℂ) :
    a.1.list = relist l r h (α • x + β • y) →
    b.1.list = relist l r h x → c.1.list = relist l r h y →
    a.1.w = b.1.w → a.1.w = c.1.w →
    f a = α • f b + β • f c

lemma respectsRelations_iff (φ : (P →₀ ℂ) →ₗ[ℂ] V) :
    RespectsRelations (φ ∘ Generator) ↔ relationSpace P ≤ φ.ker := by
  simp only [relationSpace, Submodule.span_le, Set.subset_def, Set.mem_ofPred_eq,
    SetLike.mem_coe, LinearMap.mem_ker]
  constructor
  · intro h _ r
    cases r with
    | move a b e => rw [map_sub,sub_eq_zero]; exact h.isotopy a b e
    | insert a b e => rw [map_sub,sub_eq_zero]; exact h.insert a b e
    | reparametrizes a b e d => rw [map_sub,sub_eq_zero]; exact h.reparametrize a b e d
    | permute a b l r i j e d g =>
        rw [map_sub, map_smul, sub_eq_zero]; exact h.permute a b l r i j e d g
    | linearity a b c l r i L g x y α β e f g₁ g₂ g₃ =>
        rw [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero]
        exact h.linear a b c l r i L g x y α β e f g₁ g₂ g₃
  · intro h
    constructor
    · intro a b e
      simpa only [comp_apply, map_add, map_sub, sub_eq_zero] using h _ (.move a b e)
    · intro a b e
      simpa only [comp_apply, map_add, map_sub, sub_eq_zero] using h _ (.insert a b e)
    · intro a b e d
      simpa only [comp_apply, map_add, map_sub, sub_eq_zero] using h _ (.reparametrizes a b e d)
    · intro a b l r i j e d g
      simpa only [comp_apply, map_add, map_sub, map_smul, sub_eq_zero] using h _
        (.permute a b l r i j e d g)
    · intro a b c l r i L g x y α β e f g₁ g₂ g₃
      simpa only [comp_apply, map_add, map_sub, map_smul, sub_sub, sub_eq_zero] using
        h _ (.linearity a b c l r i L g x y α β e f g₁ g₂ g₃)

lemma respectsRelations_class : RespectsRelations (mkClass (P := P)) :=
  (respectsRelations_iff _).mpr (by rw [Submodule.ker_mkQ])

lemma RespectsRelations.relations_le_ker {f : P → V} (h : RespectsRelations f) :
    relationSpace P ≤ (Finsupp.linearCombination ℂ f).ker := by
  apply (respectsRelations_iff _).mp
  have e : Finsupp.linearCombination ℂ f ∘ Generator = f :=
    funext fun _ => (Finsupp.linearCombination_single ..).trans (one_smul ..)
  rwa [e]

def RespectsRelations.lift {f : P → V} (h : RespectsRelations f) : SkeinModule P →ₗ[ℂ] V :=
  (relationSpace P).liftQ _ h.relations_le_ker

lemma RespectsRelations.lift_class {f : P → V} (h : RespectsRelations f) (a : P) :
    h.lift (mkClass a) = f a :=
  (Finsupp.linearCombination_single (v := f) ..).trans (one_smul ..)

lemma skeinModule_induction {motive : SkeinModule P → Prop} (zero : motive 0)
    (gen : ∀ a, motive (mkClass a))
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (r : ℂ) x, motive x → motive (r • x))
    (x : SkeinModule P) : motive x := by
  refine Submodule.Quotient.induction_on _ x (fun z => ?_)
  change motive ((relationSpace P).mkQ z)
  induction z using Finsupp.induction with
  | zero => rwa [map_zero]
  | single_add a r f _ _ ih =>
      rw [show Finsupp.single a r = r • Generator a by simp [Generator], map_add, map_smul]
      exact add _ _ (smul _ _ (gen a)) ih

lemma skeinModule_ext {f g : SkeinModule P →ₗ[ℂ] V}
    (h : ∀ a, f (mkClass a) = g (mkClass a)) : f = g :=
  LinearMap.ext (skeinModule_induction (by simp) h
    (fun _ _ e d => by rw [map_add,map_add,e,d]) (fun _ _ e => by rw [map_smul,map_smul,e]))

end

end OAI.Geometry.Skein.Filling
