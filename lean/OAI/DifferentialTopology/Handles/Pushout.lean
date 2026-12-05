module

public import OAI.DifferentialTopology.Handles.CompactEmbeddings

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y Z W L : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
 [TopologicalSpace Z]
 [TopologicalSpace W]
 [TopologicalSpace L]

def HasExactIntersection {K : Type} (k : K → X) (l : K → Y) (i : X → W) (j : Y → W) : Prop :=
  ∀ x y, i x = j y ↔ ∃ z, k z = x ∧ l z = y

def JointlySurjective (i : X → W) (j : Y → W) := ∀ w, w ∈ range i ∨ w ∈ range j

structure GluedEmbeddings (k : L → X) (l : L → Y) (i : X → W) (j : Y → W) : Prop where
  leftInjection : ContinuousInjection i
  rightInjection : ContinuousInjection j
  intersection : HasExactIntersection k l i j

/-- Square pushout of embeddings of compact hausdorff spaces (compact
hausdorff hypotheses added separately when needed). -/
structure CompactPushout (k : L → X) (l : L → Y) (i : X → W) (j : Y → W) : Prop
    extends GluedEmbeddings k l i j where
  leftInterface : ContinuousInjection k
  rightInterface : ContinuousInjection l
  cover : JointlySurjective i j

variable {k : L → X} {l : L → Y} {i : X → W} {j : Y → W} {p : X → Z} {q : Y → Z}

omit [TopologicalSpace L] [TopologicalSpace X] [TopologicalSpace Y]
 [TopologicalSpace W] [TopologicalSpace Z] in
lemma HasExactIntersection.swap (h : HasExactIntersection k l i j) : HasExactIntersection l k j i := fun y x =>
  eq_comm.trans ((h x y).trans (exists_congr (fun _ => and_comm)))

omit [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] in
lemma JointlySurjective.swap (h : JointlySurjective i j) : JointlySurjective j i := fun w => (h w).symm

omit [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] in
lemma JointlySurjective.surj (h : JointlySurjective i j) : Surjective (Sum.elim i j) := by
  intro w
  rcases h w with ⟨x, rfl⟩|⟨y, rfl⟩
  · exact ⟨.inl x, rfl⟩
  · exact ⟨.inr y, rfl⟩

namespace GluedEmbeddings
omit [TopologicalSpace L]

lemma swap (a : GluedEmbeddings k l i j) : GluedEmbeddings l k j i :=
    ⟨a.rightInjection, a.leftInjection, a.intersection.swap⟩

lemma eqn (a : GluedEmbeddings k l i j) (z) : i (k z) = j (l z) :=
    (a.intersection _ _).mpr ⟨z, rfl, rfl⟩

lemma comp {h : W → Z} (a : GluedEmbeddings k l i j) (e : ContinuousInjection h) :
    GluedEmbeddings k l (h ∘ i) (h ∘ j) :=
  ⟨a.leftInjection.join e, a.rightInjection.join e, fun x y => e.mem.trans (a.intersection x y)⟩

lemma cont (a : GluedEmbeddings k l i j) : Continuous (Sum.elim i j) :=
    a.leftInjection.continuous.sumElim a.rightInjection.continuous

lemma ker (a : GluedEmbeddings k l i j) (b : GluedEmbeddings k l p q) : ∀ x y,
    (Sum.elim i j x = Sum.elim i j y ↔ Sum.elim p q x = Sum.elim p q y)
  | .inl _, .inl _ => a.leftInjection.mem.trans b.leftInjection.mem.symm
  | .inr _, .inr _ => a.rightInjection.mem.trans b.rightInjection.mem.symm
  | .inl u, .inr v => (a.intersection u v).trans (b.intersection u v).symm
  | .inr v, .inl u => (a.swap.intersection v u).trans (b.swap.intersection v u).symm

end GluedEmbeddings

namespace CompactPushout

lemma swap (a : CompactPushout k l i j) : CompactPushout l k j i :=
    ⟨a.toGluedEmbeddings.swap, a.rightInterface, a.leftInterface, a.cover.swap⟩

lemma eqn (a : CompactPushout k l i j) (z) : i (k z) = j (l z) := a.toGluedEmbeddings.eqn z

lemma comp (a : CompactPushout k l i j) (e : W ≃ₜ Z) : CompactPushout k l (e ∘ i) (e ∘ j) := by
  refine ⟨a.toGluedEmbeddings.comp (.of_homeomorph e), a.leftInterface, a.rightInterface, ?_⟩
  intro z
  obtain ⟨w, rfl⟩ := e.surjective z
  rcases a.cover w with ⟨x, rfl⟩|⟨y, rfl⟩
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨y, rfl⟩

variable [CompactSpace X] [CompactSpace Y] [T2Space W]

lemma paste (a : CompactPushout k l i j) (s : Continuous p) (t : Continuous q)
    (e : ∀ z, p (k z) = q (l z)) :
    ∃ h, Continuous h ∧ (∀ x, h (i x) = p x) ∧ ∀ y, h (j y) = q y := by
  have step : ∀ x y,
      Sum.elim i j x = Sum.elim i j y → Sum.elim p q x = Sum.elim p q y := by
    rintro (x|x) (y|y) h
    · exact congr_arg p (a.leftInjection.injective h)
    · obtain ⟨z, rfl, rfl⟩ := (a.intersection x y).mp h
      exact e z
    · obtain ⟨z, rfl, rfl⟩ := (a.swap.intersection x y).mp h
      exact (e z).symm
    · exact congr_arg q (a.rightInjection.injective h)
  obtain ⟨h, d, v⟩ := descend_continuous a.toGluedEmbeddings.cont a.cover.surj (s.sumElim t) step
  exact ⟨h, d, fun x => v (.inl x), fun y => v (.inr y)⟩

lemma into (a : CompactPushout k l i j) (b : GluedEmbeddings k l p q) :
    ∃ h, ContinuousInjection h ∧ (∀ x, h (i x) = p x) ∧ ∀ y, h (j y) = q y := by
  obtain ⟨h, d, v⟩ := factor_continuousInjection a.toGluedEmbeddings.cont a.cover.surj b.cont (a.toGluedEmbeddings.ker b)
  exact ⟨h, d, fun x => v (.inl x), fun y => v (.inr y)⟩

lemma compare [T2Space Z] [CompactSpace W] (a : CompactPushout k l i j) (b : CompactPushout k l p q) :
    ∃ h : W ≃ₜ Z, (∀ x, h (i x) = p x) ∧ ∀ y, h (j y) = q y := by
  obtain ⟨h, v⟩ := descend_homeomorph a.toGluedEmbeddings.cont a.cover.surj
    b.toGluedEmbeddings.cont b.cover.surj (a.toGluedEmbeddings.ker b.toGluedEmbeddings)
  exact ⟨h, fun x => v (.inl x), fun y => v (.inr y)⟩

end CompactPushout

namespace CompactPushout
variable {A B C : Type}
 [TopologicalSpace A]
 [TopologicalSpace B]
 [TopologicalSpace C]

-- relabel seam and both pieces.
lemma iso {a : C → A} {b : C → B}
    (h : CompactPushout k l i j) (x : A ≃ₜ X) (y : B ≃ₜ Y) (z : C ≃ₜ L)
    (ac : ∀ u, x (a u) = k (z u)) (bc : ∀ u, y (b u) = l (z u)) :
    CompactPushout a b (i ∘ x) (j ∘ y) := by
  have aa : a = x.symm ∘ k ∘ z := funext fun u => by simp [← ac]
  have bb : b = y.symm ∘ l ∘ z := funext fun u => by simp [← bc]
  refine ⟨⟨(ContinuousInjection.of_homeomorph x).join h.leftInjection, (ContinuousInjection.of_homeomorph y).join h.rightInjection, fun u v => ?_⟩,?_,?_, fun w => ?_⟩
  · refine (h.intersection (x u) (y v)).trans ⟨?_,?_⟩
    · rintro ⟨t, ht, it⟩
      obtain ⟨s, rfl⟩ := z.surjective t
      exact ⟨s, x.injective ((ac s).trans ht), y.injective ((bc s).trans it)⟩
    · rintro ⟨s, rfl, rfl⟩
      exact ⟨z s, (ac s).symm, (bc s).symm⟩
  · rw [aa]; exact (ContinuousInjection.of_homeomorph x.symm).comp ((ContinuousInjection.of_homeomorph z).join h.leftInterface)
  · rw [bb]; exact (ContinuousInjection.of_homeomorph y.symm).comp ((ContinuousInjection.of_homeomorph z).join h.rightInterface)
  · rcases h.cover w with ⟨u, rfl⟩|⟨v, rfl⟩
    · exact .inl ⟨x.symm u, by simp⟩
    · exact .inr ⟨y.symm v, by simp⟩

lemma expand (h : CompactPushout k l i j) (C : Type) [TopologicalSpace C] :
    CompactPushout (Prod.map k (id (α := C))) (Prod.map l id) (Prod.map i id) (Prod.map j id) := by
  refine ⟨⟨h.leftInjection.prod (.identity _), h.rightInjection.prod (.identity _),?_⟩, h.leftInterface.prod (.identity _),
    h.rightInterface.prod (.identity _), fun (w, u) => ?_⟩
  · intro ⟨x, s⟩ ⟨y, t⟩
    simp only [Prod.map, id_eq, Prod.mk.injEq]
    rw [h.intersection]
    constructor
    · rintro ⟨⟨a, rfl, rfl⟩, rfl⟩
      exact ⟨(a, s), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨a, b⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact ⟨⟨a, rfl, rfl⟩, rfl⟩
  · rcases h.cover w with ⟨x, rfl⟩|⟨y, rfl⟩
    · exact .inl ⟨(x, u), rfl⟩
    · exact .inr ⟨(y, u), rfl⟩

lemma trivial (a : ContinuousInjection k) : CompactPushout k id id k := by
  refine ⟨⟨.identity _, a,?_⟩, a,.identity _, fun w => .inl ⟨w, rfl⟩⟩
  intro u v
  simp [eq_comm]

lemma of_homeomorph (a : ContinuousInjection k) (t : L ≃ₜ Y) : CompactPushout k ⇑t id (k ∘ t.symm) :=
  (trivial a).iso (.refl X) t.symm (.refl L) (a := k) (fun _ => rfl) (by simp)

end CompactPushout
end DifferentialTopology.Handles

end

end

end OAI
