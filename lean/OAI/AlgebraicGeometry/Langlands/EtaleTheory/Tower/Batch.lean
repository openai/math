module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Lattice

/-! # Finite batches of towers -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace Tower

variable {ℓ : ℕ} {ι : Type 1} (T : ι → Tower ℓ) {A B : Tower ℓ}

@[instance_reducible]
def batch : Tower ℓ where
  obj n := .of (∀ i, (T i).obj n)
  step n := AddMonoidHom.pi fun i =>
    ((T i).step n).comp (Pi.evalAddMonoidHom (fun i => ((T i).obj _)) i)
  killed n x := funext fun i => (T i).killed n (x i)

def idx (i) : (batch T).Hom (T i) where
  app n := Pi.evalAddMonoidHom (fun i => ((T i).obj n)) i
  comm _ _ := rfl

lemma idx_app (i n x) : (idx T i).app n x = x i := rfl

open scoped Classical in
def addIn (i) : (T i).Hom (batch T) where
  app n := AddMonoidHom.single (fun i => ((T i).obj n)) i
  comm n x := by
    funext j
    change (T j).step n ((Pi.single i x : ∀ k, ((T k).obj _)) j) =
      (Pi.single i ((T i).step n x) : ∀ k, ((T k).obj _)) j
    by_cases h : j = i
    · subst j; rw [Pi.single_eq_same,Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma idx_same (i n x) :
    (idx T i).app n ((addIn T i).app n x) = x := by
  classical
  simp [idx_app,addIn,AddMonoidHom.single]

set_option backward.isDefEq.respectTransparency.types false in
lemma idx_diff (i n x) {j} (h : j ≠ i) :
    (idx T j).app n ((addIn T i).app n x) = 0 := by
  classical
  simp [idx_app,addIn,AddMonoidHom.single,h]

lemma finite_batch [Finite ι] (h : ∀ i, (T i).FiniteLevels) :
    (batch T).FiniteLevels := by
  intro n
  have fin (i) := h i n
  exact inferInstanceAs (Finite (∀ i, ((T i).obj n)))

lemma idx_lim [Fact ℓ.Prime] :
    Function.Bijective (LinearMap.pi fun i => (idx T i).lim) := by
  constructor
  · intro x y e
    refine lim.ext' fun n => funext fun i => ?_
    exact congrArg (fun z => z.val n) (congrFun e i)
  · exact fun z =>
      ⟨⟨fun n i => (z i).val n,fun n => funext fun i => (z i).compat n⟩,rfl⟩

lemma fg_batch [Fact ℓ.Prime] [Finite ι] (h : ∀ i, (T i).FG) :
    (batch T).FG := by
  unfold FG at *
  exact Module.Finite.equiv (LinearEquiv.ofBijective _ (idx_lim T)).symm

variable [Fintype ι]

lemma Hom.sum_apply (f : ι → A.Hom B) (n x) :
    (∑ i, f i).app n x = ∑ i, (f i).app n x :=
  map_sum (AddMonoidHom.mk' (fun a : A.Hom B => a.app n x) (fun _ _ => rfl)) _ _

def batchFold (f : ∀ i, (T i).Hom A) : (batch T).Hom A :=
  ∑ i, (f i).comp (idx T i)

lemma batchFold_app (f : ∀ i, (T i).Hom A) (n x) :
    (batchFold T f).app n x = ∑ i, (f i).app n (x i) :=
  Hom.sum_apply ..

lemma batchFold_id :
    batchFold T (addIn T) = (batch T).id := by
  ext n x
  rw [batchFold_app]
  funext i
  change (idx T i).app n (∑ j, (addIn T j).app n (x j)) = x i
  rw [map_sum,Fintype.sum_eq_single i,idx_same]
  intro j h
  exact idx_diff T _ _ _ (Ne.symm h)

variable [Fact ℓ.Prime]

lemma Hom.sum_Q_apply (f : ι → A.Hom B) (x) :
    (∑ i, f i).Q x = ∑ i, (f i).Q x :=
  map_sum (AddMonoidHom.mk' (fun a : A.Hom B => a.Q x)
    (fun _ _ => by rw [add_Q]; rfl)) _ _

lemma batchFold_Q (f : ∀ i, (T i).Hom A) (x) :
    (batchFold T f).Q x = ∑ i, (f i).Q ((idx T i).Q x) := by
  simp only [batchFold,Hom.sum_Q_apply,Hom.comp_Q,LinearMap.comp_apply]

lemma idx_Q :
    Function.Bijective (fun x i => (idx T i).Q x) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => ∑ i, (addIn T i).Q (y i), ?_, ?_⟩
  · intro x; dsimp only
    rw [← batchFold_Q,batchFold_id,id_Q]; rfl
  · intro y; dsimp only
    funext i
    rw [map_sum,Fintype.sum_eq_single i]
    · have e : (idx T i).comp (addIn T i) = (T i).id := by
        ext n x
        exact idx_same ..
      rw [← LinearMap.comp_apply,← Hom.comp_Q,e,id_Q]; rfl
    · intro j h
      have e : (idx T i).comp (addIn T j) = 0 := by
        ext n x
        exact idx_diff T _ _ _ (Ne.symm h)
      rw [← LinearMap.comp_apply,← Hom.comp_Q,e,Hom.zero_Q]; rfl

lemma bijective_sum_Q (f : ∀ i, (T i).Hom A)
    (h : ∀ n, Function.Bijective (fun x : ∀ i, ((T i).obj n) => ∑ i, (f i).app n (x i))) :
    Function.Bijective (fun x : ∀ i, (T i).Q => ∑ i, (f i).Q (x i)) := by
  have s : (batchFold T f).Bijective := by
    intro n
    rw [show ⇑((batchFold T f).app n) = _ from funext (batchFold_app T f n)]
    exact h n
  apply ((idx_Q T).of_comp_iff _).mp
  exact (congrArg Function.Bijective (funext (batchFold_Q T f))).mp s.Q

end Tower

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
