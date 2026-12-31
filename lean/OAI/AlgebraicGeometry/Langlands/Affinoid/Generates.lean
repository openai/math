module

public import OAI.AlgebraicGeometry.Langlands.BerkMap
public import OAI.AlgebraicGeometry.Langlands.TateEval

import OAI.AlgebraicGeometry.Langlands.TateAlg.TateMap

/-!
# Relative presentations
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open TateAlg

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type*} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable {σ τ : Type*}

/-- These elements present `B` as a quotient of a polydisk over `A`. Used with finite σ. -/
def Generates (f : A →ₐ[K] B) (x : σ → B) : Prop :=
  ∃ q : TateAlg σ A →ₐ[K] B, Function.Surjective q ∧
    (∀ a, q (algebraMap A _ a) = f a) ∧ ∀ i, q (X i) = x i

variable [Finite σ] [Finite τ]

lemma tate_ext {p q : TateAlg σ A →ₐ[K] B}
    (hc : ∀ a, p (algebraMap A _ a) = q (algebraMap A _ a))
    (hx : ∀ i, p (X i) = q (X i)) : p = q :=
  algHom_ext (continuous _) (continuous _) hc hx

lemma power_map {a : A} (ha : PowerBounded a) (f : A →ₐ[K] B) : PowerBounded (f a) :=
  ha.map f (bound f)

namespace Generates

variable {f : A →ₐ[K] B} {x : σ → B}

lemma power (h : Generates f x) (i : σ) : PowerBounded (x i) := by
  obtain ⟨q,-,-,he⟩ := h
  exact he i ▸ power_map (powerBounded_X i) q


lemma ext_cont {D : Type*} [NormedCommRing D] [NormedAlgebra K D]
    (h : Generates f x) {g g' : B →ₐ[K] D} (hg : Continuous g) (hg' : Continuous g')
    (hC : ∀ a, g (f a) = g' (f a)) (hX : ∀ i, g (x i) = g' (x i)) : g = g' := by
  obtain ⟨q,hs,hf,hx⟩ := h
  have : g.comp q = g'.comp q :=
    algHom_ext (hg.comp (continuous _)) (hg'.comp (continuous _)) (by simpa [hf]) (by simpa [hx])
  ext b
  obtain ⟨b,rfl⟩ := hs b
  exact DFunLike.congr_fun this b

lemma ext (h : Generates f x) {g g' : B →ₐ[K] C}
    (hC : ∀ a, g (f a) = g' (f a)) (hX : ∀ i, g (x i) = g' (x i)) : g = g' :=
  h.ext_cont (continuous _) (continuous _) hC hX

lemma surjective (h : Generates f x) (g : C →ₐ[K] B) (l : A →ₐ[K] C)
    (hl : g.comp l = f) (hlift : ∀ i, ∃ y, PowerBounded y ∧ g y = x i) :
    Function.Surjective g := by
  choose y hy he using hlift
  obtain ⟨q,hs,hf,hx⟩ := h
  have eq : g.comp (aeval l y (bound l) hy) = q := by
    apply tate_ext
    · simp [hf, ←hl]
    · simp [he, hx]
  intro b
  obtain ⟨b,rfl⟩ := hs b
  exact ⟨_, DFunLike.congr_fun eq b⟩


lemma enlarge_base (h : Generates f x) (g : C →ₐ[K] B) (l : A →ₐ[K] C) (hl : g.comp l = f) :
    Generates g x := by
  refine ⟨aeval g x (bound g) h.power, h.surjective _
    ((IsScalarTower.toAlgHom K C _).comp l) ?_ ?_, by simp, by simp⟩
  · subst f; ext; simp
  · exact fun i => ⟨X i, powerBounded_X i, by simp⟩

lemma over (h : Generates (Algebra.ofId K B) x) (g : A →ₐ[K] B) : Generates g x :=
  h.enlarge_base g (Algebra.ofId K A) (by ext)

set_option linter.unusedSectionVars false in
lemma map (h : Generates f x) (g : B →ₐ[K] C) (hg : Function.Surjective g) :
    Generates (g.comp f) (fun i => g (x i)) := by
  obtain ⟨q,hs,hf,hx⟩ := h
  exact ⟨g.comp q, hg.comp hs, by simp [hf], by simp [hx]⟩

lemma of_surjective (hs : Function.Surjective f) (hx : ∀ i, PowerBounded (x i)) :
    Generates f x := by
  refine ⟨aeval f x (bound f) hx, ?_, by simp, by simp⟩
  intro b
  obtain ⟨a,rfl⟩ := hs b
  exact ⟨_, aeval_algebraMap ..⟩

private lemma double (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (A : Type*) [NormedCommRing A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]
    (σ τ : Type*) [Finite σ] [Finite τ] :
    Generates ((IsScalarTower.toAlgHom K (TateAlg σ A) (TateAlg τ (TateAlg σ A))).comp
      (IsScalarTower.toAlgHom K A _))
      (Sum.elim (fun i => algebraMap (TateAlg σ A) _ (X i)) X) := by
  let T := TateAlg σ A
  let D := TateAlg (σ ⊕ τ) A
  let i := IsScalarTower.toAlgHom K A T
  let j := IsScalarTower.toAlgHom K T (TateAlg τ T)
  let z := Sum.elim (fun u => j (X u)) (X (σ := τ))
  have hz : ∀ u, PowerBounded (z u) := by
    rintro (u|u)
    · exact power_map (powerBounded_X u) j
    · exact powerBounded_X u
  let q := aeval (j.comp i) z (bound _) hz
  refine ⟨q, ?_, aeval_algebraMap _ _ _ _, aeval_X _ _ _ _⟩
  let l := aeval (IsScalarTower.toAlgHom K A D) (fun u : σ => X (Sum.inl u)) (bound _)
    (fun _ => powerBounded_X _)
  have : Generates j X := ⟨.id _ _, Function.surjective_id, fun _ => rfl, fun _ => rfl⟩
  refine this.surjective q l (tate_ext ?_ ?_) (fun u => ⟨X (Sum.inr u), powerBounded_X _, ?_⟩)
  · simp [q, l, i, D, T]
  · simp [q, l, z, D]
  · simp [q, z]

set_option linter.unusedSectionVars false in
lemma comp {g : B →ₐ[K] C} {y : τ → C}
    (k : Generates g y) (h : Generates f x) :
    Generates (g.comp f) (Sum.elim (fun i => g (x i)) y) := by
  obtain ⟨p,ps,pc,px⟩ := h
  obtain ⟨q,qs,qc,qy⟩ := k
  obtain ⟨t,ts,tc,txy⟩ := double K A σ τ
  refine ⟨q.comp ((TateAlg.map τ p (continuous p)).comp t), qs.comp
    ((map_surjective τ p (continuous p) ps).comp ts), ?_, ?_⟩
  · simp [tc,pc,qc]
  · rintro (i|i) <;> simp [txy,px,qc,qy]

end Generates

lemma exists_generates (f : A →ₐ[K] B) : ∃ (n : ℕ) (x : Fin n → B), Generates f x := by
  obtain ⟨n,q,-,qs⟩ := presentation (K := K) (A := B)
  exact ⟨n,fun i => q (X i), Generates.over ⟨q,qs,q.commutes,fun _ => rfl⟩ f⟩

lemma Generates.dense_of_subalgebra {f : A →ₐ[K] B} {x : σ → B}
    (h : Generates f x) (S : Subalgebra K B) (hf : ∀ a, f a ∈ S)
    (hx : ∀ i, x i ∈ S) : Dense (S : Set B) := by
  obtain ⟨q,qs,qc,qx⟩ := h
  refine (qs.denseRange.dense_image (continuous q) denseRange_ofPoly).mono ?_
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
  induction p using MvPolynomial.induction_on with
  | C => rw [ofPoly_C,qc]; exact hf _
  | add p p' hp hp' => rw [map_add,map_add]; exact S.add_mem hp hp'
  | mul_X p i hp => rw [map_mul,map_mul,ofPoly_X,qx]; exact S.mul_mem hp (hx _)

end OAI.AlgebraicGeometry.Langlands.Affinoid
