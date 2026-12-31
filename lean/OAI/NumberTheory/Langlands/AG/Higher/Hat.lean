module

public import OAI.NumberTheory.Langlands.AG.Higher.Plane
import Mathlib.Data.Fin.Parity

/-!
# Facet calculus and filling

Index signs, singular sigmas, rims, polynomial extension from faces.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open CategoryTheory Space

variable {n m : ℕ}

section
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [Module ℚ M] [Module ℚ N]

def alt (f : Fin n → M) : M := ∑ i, (-1:ℚ)^i.val • f i

lemma alt_mem {P : Submodule ℚ M} {f : Fin n → M} (h : ∀ i, f i ∈ P) :
    alt f ∈ P :=
  P.sum_mem fun _ _ => P.smul_mem _ (h _)

lemma alt_map (l : M →ₗ[ℚ] N) (f : Fin n → M) :
    l (alt f) = alt (fun i => l (f i)) := by
  simp [alt]

lemma alt_apply (f : Fin n → M →ₗ[ℚ] N) (x : M) :
    alt f x = alt (fun i => f i x) := by
  simp [alt,LinearMap.sum_apply]

lemma alt_add (f g : Fin n → M) :
    alt (fun i => f i + g i) = alt f + alt g := by
  simp [alt,smul_add,Finset.sum_add_distrib]

lemma alt_sub (f g : Fin n → M) :
    alt (fun i => f i - g i) = alt f - alt g := by
  simp [alt,smul_sub,Finset.sum_sub_distrib]

lemma alt_succ (f : Fin (n+1) → M) : alt f = f 0 - alt (fun i => f i.succ) := by
  simp [alt, Fin.sum_univ_succ, pow_succ,sub_eq_add_neg]

lemma alt_zero (f : Fin 0 → M) : alt f = 0 := by simp [alt]

lemma sign_swap (i : Fin (n+1)) (j : Fin n) :
    (-1:ℚ)^((i.succAbove j).val + (j.predAbove i).val) = -((-1:ℚ)^(i.val+j.val)) := by
  have := Fin.even_succAbove_add_predAbove i j
  rcases Nat.even_or_odd (i.val + j.val) with e|e
  · rw [e.neg_one_pow]
    exact (Nat.not_even_iff_odd.mp (this.not.mpr <| Nat.not_odd_iff_even.mpr e)).neg_one_pow
  · rw [e.neg_one_pow,(this.mpr e).neg_one_pow, neg_neg]

set_option backward.isDefEq.respectTransparency.types false in
lemma alt_alt (f : Fin (n+1) → Fin n → M)
    (h : ∀ i j, f (i.succAbove j) (j.predAbove i) = f i j) :
    alt (fun i => alt (f i)) = 0 := by
  simp only [alt, Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution
    (fun ij _ => (ij.1.succAbove ij.2, ij.2.predAbove ij.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ -
    dsimp
    rw [sign_swap, h]; simp
  · rintro ⟨i,j⟩ - - e
    exact i.succAbove_ne j (congrArg Prod.fst e)
  · simp
  · rintro ⟨i,j⟩ -
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)

end

lemma skip_swap (i : Fin (n+2)) (j : Fin (n+1)) :
    (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove = i.succAbove ∘ j.succAbove :=
  funext fun _ => Fin.succAbove_succAbove_succAbove_predAbove _ _ _

variable {k : Type} [CommRing k] {X Y : Space k} {ι : Type}
  {A : CommAlgCat.{0} k}

open simplex

lemma facet_swap (i : Fin (n+2)) (j : Fin (n+1)) :
    facet (j.predAbove i) ≫ facet (i.succAbove j) = facet j ≫ facet (k:=k) i := by
  rw [simplex.comp, simplex.comp, skip_swap]

abbrev Sig (X : Space k) (n : ℕ) := simplex k n ⟶ X

/-- Compatible rim: agreement of boundary sigmas on intersections. -/
def Rim (f : Fin (n+1) → Sig X n) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ (i j) (x y : simplex k n A),
    (facet i).app x = (facet j).app y → (f i).app x = (f j).app y

variable {f : Fin (n+1) → Sig X n}

lemma Rim.of_fill (g : Sig X (n+1)) (h : ∀ i, facet i ≫ g = f i) : Rim f := by
  intro _ i j x y e
  rw [← h,← h,comp_app,comp_app,e]

lemma Rim.map (h : Rim f) (a : X ⟶ Y) : Rim (fun i => f i ≫ a) :=
  fun _ i j x y e => congrArg a.app (h i j x y e)

lemma Rim.zero (f : Fin 1 → Sig X 0) : Rim f := by
  intro _ i j x y e
  obtain rfl : i = j := by omega
  exact congrArg _ (arrow_inj Fin.succAbove_right_injective e)

lemma rim_succ (f : Fin (n+2) → Sig X (n+1)) :
    Rim f ↔ ∀ i j, facet (j.predAbove i) ≫ f (i.succAbove j) = facet j ≫ f i := by
  constructor
  · intro h i j
    exact Space.hom_ext fun _ x => h _ _ _ _
      (congrArg (·.app x) (facet_swap _ _))
  · intro h A i j x y e
    rcases i.eq_self_or_eq_succAbove j with rfl | ⟨j,rfl⟩
    · exact congrArg _ (arrow_inj Fin.succAbove_right_injective e)
    have hx : x.val j = 0 := by
      rw [← arrow_in (e:=i.succAbove) Fin.succAbove_right_injective, e]
      exact zero_facet _ _
    obtain ⟨z,rfl⟩ := relift_facet _ hx
    have ey : (facet (j.predAbove i)).app z = y :=
      arrow_inj Fin.succAbove_right_injective
        ((congrArg (·.app z) (facet_swap _ _)).trans e)
    rw [←ey]
    exact congrArg (·.app z) (h _ _).symm

namespace Rim

set_option backward.isDefEq.respectTransparency.types false in
/-- Retract by merging vertex i into vertex q of the smaller simplex. -/
def squash (i : Fin (n+1)) (q : Fin n) : Sig (simplex k n) (n+1) where
  app x := ⟨fun j => x.val (i.succAbove j) + if q=j then x.val i else 0, by
    rw [Finset.sum_add_distrib, add_comm]
    simpa using (Fin.sum_univ_succAbove x.val i).symm.trans x.prop⟩
  naturality g x := by ext; simp [apply_ite g]

lemma squash_retract (i : Fin (n+1)) (q : Fin n) (x : simplex k n A) :
    (squash i q).app ((facet i).app x) = x := by
  ext
  simp [squash]
  exact arrow_in Fin.succAbove_right_injective _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- Weighted extension step: correction along one face.
Multiply each retraction by the coordinate of the vertex used; older
faces stay fixed either by preservation of face or by weight zero. -/
def step (g : Sig (axis k) (n+1)) (i : Fin (n+1))
    (z : Sig (axis k) n) : Sig (axis k) (n+1) where
  app {A} x := (show A from g.app x) + ∑ q, x.val (i.succAbove q) *
      ((show A from z.app ((squash i q).app x)) -
        (show A from (facet i ≫ g).app ((squash i q).app x)))
  naturality a x := by
    simp [Hom.naturality]

lemma step_face (g : Sig (axis k) (n+1)) (i : Fin (n+1))
    (z : Sig (axis k) n) : facet i ≫ step g i z = z := by
  apply Space.hom_ext
  intro A x
  have c (q) : ((facet i).app x).val (i.succAbove q) = x.val q :=
    arrow_in Fin.succAbove_right_injective _ _
  simp only [comp_app,step,squash_retract,c]
  erw [←Finset.sum_mul,x.prop,one_mul,add_sub_cancel]

lemma step_keep {f : Fin (n+1) → Sig (axis k) n} (h : Rim f)
    (g : Sig (axis k) (n+1)) {i j} (hj : facet j ≫ g = f j) :
    facet j ≫ step g i (f i) = f j := by
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨p,rfl⟩
  · exact step_face ..
  rw [← hj]
  apply Space.hom_ext
  intro A x
  simp only [comp_app,step]
  erw [Finset.sum_eq_zero, add_zero]
  intro q _
  by_cases e : q = p
  · subst q; rw [zero_facet,zero_mul]
  let y := (squash i q).app ((facet (i.succAbove p)).app x)
  have : ((facet i).app y).val (i.succAbove p) = 0 := by
    refine (arrow_in Fin.succAbove_right_injective _ _).trans ?_
    simp [y,squash,e]
  obtain ⟨z,hz⟩ := relift_facet _ this
  erw [h _ _ _ _ hz.symm, ←hj,comp_app,hz,sub_self,mul_zero]

theorem extend_axis {f : Fin (n+1) → Sig (axis k) n} (h : Rim f) :
    ∃ g : Sig (axis k) (n+1), ∀ i, facet i ≫ g = f i := by
  suffices ∀ S : Finset (Fin (n+1)), ∃ g : Sig (axis k) (n+1),
      ∀ i ∈ S, facet i ≫ g = f i by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨simplex.coord 0, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨g,p⟩ := ih
    refine ⟨step g i (f i),fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact step_face ..
    · exact step_keep h g (p j hj)

theorem extend_plane {f : Fin (n+1) → Sig (plane k ι) n} (h : Rim f) :
    ∃ g : Sig (plane k ι) (n+1), ∀ i, facet i ≫ g = f i := by
  choose g hg using fun q => (h.map (plane.eval q)).extend_axis
  exact ⟨plane.lift g, fun i => Space.hom_ext fun _ x => funext fun q =>
    congrArg (·.app x) (hg q i)⟩

theorem extend (h : Rim f) (e : X ≅ plane k ι) :
    ∃ g : Sig X (n+1), ∀ i, facet i ≫ g = f i := by
  obtain ⟨g,q⟩ := (h.map e.hom).extend_plane
  exact ⟨g ≫ e.inv, fun i => by rw [← Category.assoc, q]; simp⟩

end Rim
