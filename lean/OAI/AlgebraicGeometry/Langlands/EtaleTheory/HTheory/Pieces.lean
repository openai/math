module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Square
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BaseChange

/-! # Decomposition of H along connected components -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space

variable {K R : Type} [Field K] [Field R]
variable {X Y : Over (spec K)} {i n : ℕ}

variable (T : HTheory K R)
variable (B : Type) [Field B] [Algebra R B]

abbrev HB (X : Over (spec K)) := (T.H X).baseChange B
abbrev pullB (f : X ⟶ Y) := (T.pull f).baseChange B

lemma pullB_comp_apply {W : Over (spec K)} (f : X ⟶ Y) (g : Y ⟶ W)
    (x : T.HB B W n) :
    T.pullB B (f ≫ g) n x = T.pullB B f n (T.pullB B g n x) := by
  rw [pullB, pull_comp, GAlg.Hom.baseChange_comp]
  rfl

structure Components (X : Over (spec K)) where
  ι : Type
  [fin : Fintype ι]
  Y : ι → Over (spec K)
  inc (a : ι) : Y a ⟶ X
  pieces : Pieces inc
  csp (a) : CSP (Y a)
  spX : SP X

attribute [instance] Components.fin

variable {T}

abbrev Components.sp (C : Components X) (a) := (C.csp a).toSP

namespace Basic

variable (h : T.Basic) (C : Components X)

def split (i : ℕ) : T.H X i ≃ₗ[R] ∀ a : C.ι, T.H (C.Y a) i :=
  LinearEquiv.ofBijective _ (h.disjoint C.spX C.sp C.pieces i)

lemma split_apply (x : T.H X i) (a) :
    h.split C i x a = T.pull (C.inc a) i x := rfl

include h in
lemma components_finite (hh : ∀ a, Module.Finite R (T.H (C.Y a) i)) :
    Module.Finite R (T.H X i) :=
  Module.Finite.of_surjective (h.split C i).symm.toLinearMap (h.split C i).symm.surjective

include h in
lemma components_ext {x y : T.H X i}
    (hxy : ∀ a, T.pull (C.inc a) i x = T.pull (C.inc a) i y) :
    x = y := (h.split C i).injective (funext hxy)

def insert (a : C.ι) : T.H (C.Y a) i →ₗ[R] T.H X i := by
  classical
  exact (h.split C i).symm.toLinearMap.comp (LinearMap.single R (fun b => T.H (C.Y b) i) a)

lemma pull_insert (a : C.ι) (x : T.H (C.Y a) i) :
    T.pull (C.inc a) i (h.insert C a x) = x := by
  classical
  rw [← h.split_apply]
  simp [insert]

lemma pull_insert_other {a b : C.ι} (hab : a ≠ b) (x : T.H (C.Y a) i) :
    T.pull (C.inc b) i (h.insert C a x) = 0 := by
  classical
  rw [← h.split_apply]
  simp [insert, hab.symm]

lemma insert_sum (x : T.H X i) :
    ∑ a, h.insert C a (T.pull (C.inc a) i x) = x := by
  apply h.components_ext C
  intro a
  rw [map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _), h.pull_insert]
  intro _ _ ha
  exact h.pull_insert_other C ha _

def insertB (a : C.ι) : T.HB B (C.Y a) i →ₗ[B] T.HB B X i :=
  (h.insert C a).baseChange B

lemma insertB_inc (a : C.ι) (x : T.H (C.Y a) i) :
    h.insertB B C a ((T.H _).inc B x) = (T.H _).inc B (h.insert C a x) :=
  LinearMap.baseChange_tmul ..

lemma pull_insertB (a : C.ι) (x : T.HB B (C.Y a) i) :
    T.pullB B (C.inc a) i (h.insertB B C a x) = x := by
  induction x using GAlg.baseChange_induction with
  | add _ _ ha hb => simp [ha, hb]
  | smul _ _ ha => simp [ha]
  | inc => rw [insertB_inc, GAlg.Hom.baseChange_inc, pull_insert]

lemma pull_insertB_other {a b : C.ι} (hab : a ≠ b) (x : T.HB B (C.Y a) i) :
    T.pullB B (C.inc b) i (h.insertB B C a x) = 0 := by
  induction x using GAlg.baseChange_induction with
  | add _ _ ha hb => simp [ha, hb]
  | smul _ _ ha => simp [ha]
  | inc => rw [insertB_inc, GAlg.Hom.baseChange_inc, pull_insert_other _ _ hab, map_zero]

lemma pull_insertB_sum (x : ∀ a, T.HB B (C.Y a) i) (a : C.ι) :
    T.pullB B (C.inc a) i (∑ b, h.insertB B C b (x b)) = x a := by
  rw [map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _), pull_insertB]
  intro _ _ ha
  exact h.pull_insertB_other B C ha _

lemma insertB_sum (x : T.HB B X i) :
    ∑ a, h.insertB B C a (T.pullB B (C.inc a) i x) = x := by
  induction x using GAlg.baseChange_induction with
  | add _ _ ha hb => simp [Finset.sum_add_distrib, ha, hb]
  | smul _ _ ha => simp [← Finset.smul_sum, ha]
  | inc => simp [pullB, insertB_inc, ← map_sum, insert_sum]

include h in
lemma components_extB {x y : T.HB B X i}
    (hxy : ∀ a, T.pullB B (C.inc a) i x = T.pullB B (C.inc a) i y) :
    x = y := by
  rw [← h.insertB_sum B C x]
  simp_rw [hxy]
  exact h.insertB_sum B C y

lemma insert_filtered {F : T.Filtration} (hf : T.Filtered F)
    {a : C.ι} {x} {d} (hx : x ∈ F (C.Y a) i d) :
    h.insert C a x ∈ F X i d := by
  refine hf.disjoint C.spX C.sp C.pieces fun b => ?_
  by_cases hab : a = b
  · subst b
    rwa [pull_insert]
  rw [pull_insert_other _ _ hab]
  exact zero_mem _

end Basic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
