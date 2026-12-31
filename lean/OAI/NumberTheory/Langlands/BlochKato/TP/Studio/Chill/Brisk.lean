module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Prod
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Hom.Augment
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Polishing via bounded Stone models
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chill

open scoped ENNReal
open DC Function

variable {E : Point}

def Ice (E : Point) (M : Type) [AddCommGroup M] [Module E.R M] : Prop :=
  E.Stone M ∧ E.length M ≠ ∞

section
variable {M N L : Type}
  [AddCommGroup M] [Module E.R M]
  [AddCommGroup N] [Module E.R N]
  [AddCommGroup L] [Module E.R L]

lemma Ice.of_equiv (h : Ice E M) (e : N ≃ₗ[E.R] M) : Ice E N :=
  ⟨h.1.of_bijective (E.equivar_linearMap e.toLinearMap) e.bijective,
    ne_top_of_le_ne_top h.2
      (E.length_le_of_surjective e.symm.toLinearMap e.symm.surjective)⟩

lemma ice_equiv (e : M ≃ₗ[E.R] N) : Ice E M ↔ Ice E N :=
  ⟨fun h => h.of_equiv e.symm, fun h => h.of_equiv e⟩

lemma Ice.submodule (h : Ice E M) {A : Submodule E.R M} (ha : E.Compact (A : Set M)) :
    Ice E A :=
  ⟨h.1.submodule ha, ne_top_of_le_ne_top h.2 (E.length_submodule_le _)⟩

lemma Ice.quotient (h : Ice E M) (A : Submodule E.R M) (ha : E.Compact (A : Set M)) :
    Ice E (M ⧸ A) :=
  ⟨h.1.module_quotient ha, ne_top_of_le_ne_top h.2 (E.length_quotient_le _)⟩

lemma Ice.prod (h : Ice E M) (k : Ice E N) : Ice E (M × N) :=
  ⟨h.1.prod k.1, by rw [E.length_prod]; exact ENNReal.add_ne_top.mpr ⟨h.2,k.2⟩⟩

lemma Ice.cokernel (h : Ice E M) (k : Ice E N) {f : M →ₗ[E.R] N} {g : N →ₗ[E.R] L}
    (ex : Exact f g) (surj : Surjective g) : Ice E L := by
  refine ⟨k.1.of_ker g surj ?_, ne_top_of_le_ne_top k.2 (E.length_le_of_surjective g surj)⟩
  rw [ex.linearMap_ker_eq]
  exact h.1.linear_range f

end

variable {X Y : DC E.R}

lemma Ice.h (hx : Ice E X) (i : ℤ) : Ice E (X.H i) := by
  have z : Ice E (X.cycles i) := by
    apply hx.submodule
    unfold DC.cycles
    refine hx.1.inter ?_ (hx.1.ker hx.1 _)
    exact hx.1.equalizer hx.1 (E.equivar_linearMap (X.p i)) (E.equivar_linearMap LinearMap.id)
  exact z.quotient (X.boundaries i) (z.1.comap hx.1 (hx.1.linear_range X.d) _)

lemma polished_iff (X : DC E.R) :
    X.Polished ↔ (∀ i, Ice E (X.H i)) ∧ {i | ¬ X.Van i}.Finite :=
  ⟨fun h => ⟨fun i => ⟨h.stone i,h.finite i⟩,h.bounded⟩,
    fun h => ⟨⟨fun i => (h.1 i).2,h.2⟩,fun i => (h.1 i).1⟩⟩

lemma polished_quasi {f : X ⟶d Y} (h : f.Quasi) : X.Polished ↔ Y.Polished := by
  simp_rw [polished_iff,h.van_iff]
  exact and_congr (forall_congr' fun i => ice_equiv
    (.ofBijective (f.H i) (h i))) Iff.rfl

def Brisk (X : DC E.R) : Prop :=
  Ice E X ∧ {i | X.p i ≠ 0}.Finite

lemma Brisk.polished (h : Brisk X) : X.Polished := by
  rw [polished_iff]
  exact ⟨h.1.h,h.2.subset fun i hi e => hi (X.van_of i fun _ => by rw [e]; rfl)⟩

lemma Brisk.single {A : Ob E.R} (h : Ice E A) : Brisk (single 0 A) :=
  ⟨h,(Set.finite_singleton 0).subset (by
    intro i hi
    change i = 0
    by_contra hn
    exact hi (LinearMap.ext fun _ => by simp [hn]))⟩

lemma Brisk.prod (hx : Brisk X) (hy : Brisk Y) : Brisk (X.prod Y) := by
  refine ⟨hx.1.prod hy.1,(hx.2.union hy.2).subset ?_⟩
  intro i hi
  change X.p i ≠ 0 ∨ Y.p i ≠ 0
  by_contra! h
  exact hi (LinearMap.ext fun z => by rw [prod_p,h.1,h.2]; rfl)

lemma Brisk.fiber (hx : Brisk X) (hy : Brisk Y) (f : X ⟶d Y) : Brisk f.fiber := by
  have fin : {i | Y.p (i-1) ≠ 0}.Finite :=
    hy.2.preimage (show Injective (fun i : ℤ => i-1) from
      fun i j h => sub_left_inj.mp h).injOn
  refine ⟨hx.1.prod hy.1,(hx.2.union fin).subset ?_⟩
  intro i hi
  change X.p i ≠ 0 ∨ Y.p (i-1) ≠ 0
  by_contra! h
  exact hi (LinearMap.ext fun z => by rw [f.fiber_p,h.1,h.2]; rfl)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chill
