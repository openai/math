import OAI.CategoryTheory.BigradedDG.Morita.RestrictionOfPairings
import OAI.CategoryTheory.BigradedDG.Morita.ThickGeneration

/-!
Vanishing of a row or column implies vanishing of the corresponding bar pairing. Excision is tested
on generators.
-/

/-! Vanishing criteria on a row or column of the bar. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BalancedPairing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L M : Type}
variable {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

theorem quasi_of_acyclic {P Q : Morita.Bimodule A B} (f : BimoduleMap P Q) (i j)
    (p : Subsingleton (P.cohomology i j)) (q : Subsingleton (Q.cohomology i j)) :
    (f.app i j).QuasiIso :=
  (quasi_iff_total _).mpr
    ⟨fun _ _ _ => p.allEq .., fun _ => ⟨0, q.allEq ..⟩⟩

private def emptyWordMap (P : Morita.Bimodule A B) : P ⟶ P :=
  BimoduleMap.asHom {
    underlying := {
      f := fun _ _ => {
        map := 0
        preservesDegree := @fun _ _ _ => Submodule.zero_mem _
        comm := fun _ => (map_zero _).symm }
      right_natural := fun _ _ _ _ _ => (map_zero (LinearMap.flip _ _)).symm
      left_natural := fun _ _ _ _ _ => (map_zero _).symm }
  }

private theorem emptyWord_app (P : Morita.Bimodule A B) (i j x) :
    (emptyWordMap P).app i j x = 0 := rfl

private theorem emptyWordMap_cohomology (P : Morita.Bimodule A B) (i j) (x : P.cohomology i j) :
    BimoduleMap.mapCohomology (emptyWordMap P) x = 0 := by
  obtain ⟨_, _, rfl⟩ := (P.c i j).surj x
  rw [BimoduleMap.cl]
  exact (P.c i j).cl_zero (map_zero _)

private theorem quasi_emptyWord (P : Morita.Bimodule A B) :
    WeakEq (emptyWordMap P) ↔ ∀ i j, Subsingleton (P.cohomology i j) := by
  constructor
  · intro w i j
    exact ⟨fun x y => ((quasi_iff_total _).mp (w i j)).1
      ((emptyWordMap_cohomology P i j x).trans (emptyWordMap_cohomology P i j y).symm)⟩
  · intro h i j
    exact quasi_of_acyclic _ _ _ (h i j) (h i j)

private theorem scalarBar_acyclic (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C)
    (h : (∀ i j, Subsingleton (P.cohomology i j)) ∨ (∀ j k, Subsingleton (Q.cohomology j k))) :
    ∀ i k, Subsingleton ((P ⊚ Q).cohomology i k) := by
  rw [← quasi_emptyWord]
  rcases h with h|h
  · convert Bimodule.barMap_weakEquiv ((quasi_emptyWord P).mpr h) (WeakEq.iso (𝟙 Q)) using 1
    apply Bimodule.app_ext
    intro _ _ x
    induction x using Bimodule.wordInduction P Q with
    | zero => simp
    | add => simp [*]
    | word => simp [Bimodule.barMap_word,emptyWord_app]
  · convert Bimodule.barMap_weakEquiv (WeakEq.iso (𝟙 P)) ((quasi_emptyWord Q).mpr h) using 1
    apply Bimodule.app_ext
    intro _ _ x
    induction x using Bimodule.wordInduction P Q with
    | zero => simp
    | add => simp [*]
    | word => simp [Bimodule.barMap_word,emptyWord_app]

theorem bar_acyclic (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (i k)
    (h : (∀ j, Subsingleton (P.cohomology i j)) ∨ (∀ j, Subsingleton (Q.cohomology j k))) :
    Subsingleton ((P ⊚ Q).cohomology i k) :=
  scalarBar_acyclic (P.resL (A.scalar i)) (Q.resR (C.scalar k))
    (h.imp (fun h _ => h) (fun h j _ => h j)) () ()

end

end OAI.CategoryTheory.BigradedDG.Morita.BalancedPairing

/-! Orthogonal excision for a bar comparison. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BalancedPairing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L M : Type}
variable {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

private theorem right_local (P : Morita.Bimodule A B) (g : L → J) (i : I) (j : J)
    (h : j ∈ Set.range g ∨
      (∀ l, Subsingleton (B.cohomHom j (g l))) ∧ Subsingleton (P.cohomology i j)) :
    ((unitRight P g).barMap.app i j).QuasiIso := by
  rcases h with ⟨l,rfl⟩ | ⟨o,v⟩
  · exact (P.resR (B.inclusionFunctor g)).rightAug_quasi i l
  · exact quasi_of_acyclic _ _ _ (bar_acyclic _ _ _ _ (.inr o)) v

private theorem left_local (Q : Morita.Bimodule B C) (g : L → J) (j : J) (k : K)
    (h : j ∈ Set.range g ∨
      (∀ l, Subsingleton (B.cohomHom (g l) j)) ∧ Subsingleton (Q.cohomology j k)) :
    ((unitLeft Q g).barMap.app j k).QuasiIso := by
  rcases h with ⟨l,rfl⟩ | ⟨o,v⟩
  · exact (Q.resL (B.inclusionFunctor g)).leftAug_quasi l k
  · exact quasi_of_acyclic _ _ _ (bar_acyclic _ _ _ _ (.inl o)) v

private theorem quasi_on_generators {P R : Morita.Bimodule A B} (f : BimoduleMap P R)
    (g : M → J) (gen : B.bundled.Generates g)
    (h : ∀ i x, (f.app i (g x)).QuasiIso) :
    f.QuasiIso := by
  intro i j
  apply (quasi_iff_total _).mpr
  exact (gen.builtFrom j).test f i (by
    rintro _ ⟨x, rfl⟩; exact (quasi_iff_total _).mp (h i x))

variable {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {T : Morita.Bimodule A C}

theorem excision (d : BalancedPairing P Q T)
    (g : M → J) (gen : B.bundled.Generates g)
    (orth : Pairwise (fun x y => Subsingleton (B.cohomHom (g x) (g y))))
    (keep : L → M)
    (exclude : ∀ x ∉ Set.range keep,
      (∀ i, Subsingleton (P.cohomology i (g x))) ∨
      (∀ k, Subsingleton (Q.cohomology (g x) k))) :
    d.barMap.QuasiIso ↔ (d.restrictMiddle (g ∘ keep)).barMap.QuasiIso := by
  let S := {x | x ∈ Set.range keep ∨ ∀ k, Subsingleton (Q.cohomology (g x) k)}
  let f := fun x : S => g x
  let b : L → S := fun l => ⟨keep l, Or.inl ⟨l, rfl⟩⟩
  have r : (unitRight P f).barMap.QuasiIso := by
    apply quasi_on_generators _ _ gen
    intro i x
    apply right_local
    by_cases hx : x ∈ S
    · left; exact ⟨⟨x, hx⟩, rfl⟩
    · right
      constructor
      · intro y; exact orth (show x ≠ y.1 from fun e => hx (e.symm ▸ y.2))
      · exact ((exclude x (fun k => hx (.inl k))).resolve_right (fun k => hx (.inr k))) i
  have s : (unitLeft (Q.resL (B.inclusionFunctor f)) b).barMap.QuasiIso := by
    intro x k
    apply left_local
    by_cases e : x.1 ∈ Set.range keep
    · obtain ⟨l, e⟩ := e
      left; exact ⟨l, Subtype.ext e⟩
    · right; exact ⟨fun l => orth (show keep l ≠ x.1 from fun w => e ⟨l, w⟩),
        (Or.resolve_left x.2 e) k⟩
  exact (restrictMiddle_if_right d f r).trans (restrictMiddle_if_left _ b s)

theorem excision_all (d : BalancedPairing P Q T) (p : d.barMap.QuasiIso)
    (g : M → J) (gen : B.bundled.Generates g)
    (orth : Pairwise (fun x y => Subsingleton (B.cohomHom (g x) (g y))))
    (exclude : ∀ x,
      (∀ i, Subsingleton (P.cohomology i (g x))) ∨
      (∀ k, Subsingleton (Q.cohomology (g x) k))) (i k) :
    Subsingleton (T.cohomology i k) := by
  let e := d.restrictMiddle (g ∘ Empty.elim)
  have qe : e.barMap.QuasiIso :=
    (excision d g gen orth Empty.elim (fun x _ => exclude x)).mp p
  constructor; intro a b
  obtain ⟨a, rfl⟩ := (e.barMap.bij qe i k).2 a
  obtain ⟨b, rfl⟩ := (e.barMap.bij qe i k).2 b
  exact congrArg _ ((bar_acyclic _ _ i k (.inl fun j => j.elim)).allEq a b)

end

end OAI.CategoryTheory.BigradedDG.Morita.BalancedPairing
