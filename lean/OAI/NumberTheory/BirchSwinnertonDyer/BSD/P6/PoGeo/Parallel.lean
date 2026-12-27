module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Leaf

/-!
# Parallel pipes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
open Plate Module Filter
open scoped TensorProduct Topology

variable {I : Type} [Finite I]
variable {V W : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, AddCommGroup (W i)]
  [∀ i, Module ℚ (V i)] [∀ i, Module ℚ (W i)]
variable {U : Type} [AddCommGroup U] [Module ℚ U]
variable {X : ∀ i, Leaf (V i)} {Y : ∀ i, Leaf (W i)} {Z : Leaf U}

namespace Leaf

def pi (X : ∀ i, Leaf (V i)) : Leaf (∀ i, V i) where
  mono := LinearMap.pi fun i ↦ (X i).mono ∘ₗ LinearMap.proj i
  gal g := (BC.pi ℚ ℚ_[2] V).symm.toLinearMap ∘ₗ LinearMap.pi fun i ↦
    (X i).gal g ∘ₗ (LinearMap.proj i).baseChange ℚ_[2]

lemma pi_mono (X : ∀ i, Leaf (V i)) (x : ∀ i, V i) (i : I) :
    (pi X).mono x i = (X i).mono (x i) := rfl

lemma pi_gal (X : ∀ i, Leaf (V i)) (g : GalAbs ℚ)
    (x : ℚ_[2] ⊗[ℚ] (∀ i, V i)) (i : I) :
    (LinearMap.proj i).baseChange ℚ_[2] ((pi X).gal g x) =
      (X i).gal g ((LinearMap.proj i).baseChange ℚ_[2] x) := by
  simp [pi, BC.proj_pi_symm]

lemma hom_proj (X : ∀ i, Leaf (V i)) (i : I) :
    (pi X).Hom (X i) (LinearMap.proj i) :=
  ⟨fun _ ↦ rfl, .of_forall fun _ _ ↦ pi_gal ..⟩

lemma hom_pi {f : U →ₗ[ℚ] ∀ i, V i}
    (h : ∀ i, Z.Hom (X i) (LinearMap.proj i ∘ₗ f)) :
    Z.Hom (pi X) f where
  mono x := funext fun i ↦ (h i).mono x
  gal := by
    filter_upwards [eventually_all.mpr fun i ↦ (h i).gal] with g hg x
    apply BC.proj_ext
    intro i
    rw [pi_gal]
    simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply] using hg i x

def pack (S : ∀ i, Submodule ℂ (ℂ ⊗[ℚ] V i)) :
    Submodule ℂ (ℂ ⊗[ℚ] (∀ i, V i)) :=
  ⨅ i, (S i).comap ((LinearMap.proj i).baseChange ℂ)

omit [Finite I] in
lemma mem_pack (S : ∀ i, Submodule ℂ (ℂ ⊗[ℚ] V i)) (x) :
    x ∈ pack S ↔ ∀ i, (LinearMap.proj i).baseChange ℂ x ∈ S i := by
  simp [pack]

end Leaf

namespace Pipe
open Leaf

omit [Finite I] in
lemma proj_bc_pi {K : Type} [Field K] [Algebra ℚ K] (f : ∀ i, U →ₗ[ℚ] V i)
    (i : I) (x : K ⊗[ℚ] U) :
    (LinearMap.proj i).baseChange K ((LinearMap.pi f).baseChange K x) =
      (f i).baseChange K x := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  rfl

def zip (p : ∀ i, Pipe (X i) (Y i)) : Pipe (pi X) (pi Y) where
  dom := Submodule.pi Set.univ fun i ↦ (p i).dom
  send := LinearMap.pi fun i ↦ (p i).send ∘ₗ LinearMap.proj i
  mono x hx := by
    rw [Submodule.mem_pi] at hx
    refine ⟨?_, funext ?_⟩
    · exact fun i hi ↦ ((p i).mono _ (hx i hi)).1
    · exact fun i ↦ ((p i).mono _ (hx i trivial)).2
  gal := by
    filter_upwards [eventually_all.mpr fun i ↦ (p i).gal] with g hg x hx
    rw [BC.mem_bc_pi] at hx
    constructor
    · rw [BC.mem_bc_pi]
      intro i hi
      rw [pi_gal]
      exact (hg i _ (hx i hi)).1
    · apply BC.proj_ext
      intro i
      rw [pi_gal, proj_bc_pi, proj_bc_pi, LinearMap.baseChange_comp,
        LinearMap.comp_apply, LinearMap.comp_apply, pi_gal]
      exact (hg i _ (hx i trivial)).2

lemma hits_zip (p : ∀ i, Pipe (X i) (Y i))
    (S : ∀ i, Submodule ℂ (ℂ ⊗[ℚ] V i)) :
    (zip p).hits (pack S) = pack fun i ↦ (p i).hits (S i) := by
  ext y
  simp only [mem_hits, zip, mem_pack, BC.mem_bc_pi,
    Set.mem_univ, forall_const]
  constructor
  · rintro ⟨x,hx,hd,rfl⟩ i
    exact ⟨_, hx i, hd i, by rw [proj_bc_pi, LinearMap.baseChange_comp]; rfl⟩
  · intro h
    choose x hx hd e using h
    refine ⟨(BC.pi ℚ ℂ V).symm x, ?_, ?_, ?_⟩
    · simpa only [BC.proj_pi_symm] using hx
    · simpa only [BC.proj_pi_symm] using hd
    · apply BC.proj_ext
      intro i
      rw [proj_bc_pi, LinearMap.baseChange_comp, LinearMap.comp_apply, BC.proj_pi_symm, e]

section
variable [Nonempty I]

omit [Finite I] in
private lemma diagonal_injective :
    Function.Injective (LinearMap.pi fun _ : I ↦ (LinearMap.id : U →ₗ[ℚ] U)) :=
  fun _ _ h ↦ congrFun h (Classical.arbitrary I)

/-- The inverse diagonal pipe for intersections of hits. -/
@[no_expose] def diag (I : Type) [Finite I] [Nonempty I] (Z : Leaf U) :
    Pipe (pi fun _ : I ↦ Z) Z :=
  (hom_pi fun _ ↦ Hom.id Z).reverse diagonal_injective

lemma hits_diag (S : I → Submodule ℂ (ℂ ⊗[ℚ] U)) :
    (diag I Z).hits (pack S) = ⨅ i, S i := by
  ext x
  simp only [diag, Hom.hits_reverse, Submodule.mem_comap, mem_pack, proj_bc_pi,
    LinearMap.baseChange_id, LinearMap.id_apply, Submodule.mem_iInf]

end

section
variable {J : Type} [Fintype J]

private lemma bc_sum_proj {K : Type} [Field K] [Algebra ℚ K] (x : K ⊗[ℚ] (J → U)) :
    (∑ j, LinearMap.proj j : (J → U) →ₗ[ℚ] U).baseChange K x =
      ∑ j, (LinearMap.proj j).baseChange K x := by
  induction x with
  | tmul => simp [LinearMap.sum_apply, TensorProduct.tmul_sum]
  | add _ _ h h' => simp [h, h', Finset.sum_add_distrib]

private lemma hom_sum_proj (Z : Leaf U) :
    (pi fun _ : J ↦ Z).Hom Z (∑ j, LinearMap.proj j) where
  mono x := by simp [LinearMap.sum_apply]; rfl
  gal := by
    filter_upwards with g x
    simp only [bc_sum_proj, pi_gal, map_sum]

/-- The addition pipe for spans of hits. -/
@[no_expose] def total (J : Type) [Fintype J] (Z : Leaf U) :
    Pipe (pi fun _ : J ↦ Z) Z :=
  (hom_sum_proj Z).pipe

lemma hits_total (S : J → Submodule ℂ (ℂ ⊗[ℚ] U)) :
    (total J Z).hits (pack S) = ⨆ j, S j := by
  rw [total, Hom.hits_pipe]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [SetLike.mem_coe, mem_pack] at hx
    rw [bc_sum_proj]
    exact Submodule.sum_mem _ fun j _ ↦ (le_iSup S j) (hx j)
  · classical
    refine iSup_le fun j x hx ↦ ?_
    rw [Submodule.mem_map]
    refine ⟨(BC.pi ℚ ℂ _).symm (fun i ↦ if i = j then x else 0), ?_, ?_⟩
    · rw [mem_pack]
      intro i
      rw [BC.proj_pi_symm]
      split_ifs with h
      · subst i; exact hx
      · exact Submodule.zero_mem _
    · simp [bc_sum_proj, BC.proj_pi_symm]
end

section
variable {J : I → Type} [∀ i, Finite (J i)]
variable {M : ∀ i, J i → Type} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℚ (M i j)]
variable (Z : ∀ i j, Leaf (M i j))

private def bend :
    (∀ ij : Sigma J, M ij.1 ij.2) →ₗ[ℚ] ∀ i j, M i j :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦ LinearMap.proj (⟨i,j⟩ : Sigma J)

omit [Finite I] [∀ i, Finite (J i)] in
private lemma surjective_bend : Function.Surjective (bend (M := M)) :=
  fun x ↦ ⟨fun ij ↦ x ij.1 ij.2, rfl⟩

private lemma hom_bend :
    (pi fun ij : Sigma J ↦ Z ij.1 ij.2).Hom (pi fun i ↦ pi (Z i)) bend := by
  apply hom_pi
  intro i
  apply hom_pi
  intro j
  exact hom_proj (fun ij : Sigma J ↦ Z ij.1 ij.2) ⟨i,j⟩

@[no_expose] def curry :
    Pipe (pi fun ij : Sigma J ↦ Z ij.1 ij.2) (pi fun i ↦ pi (Z i)) :=
  (hom_bend Z).pipe

lemma curry_dom : (curry Z).dom = ⊤ := by rfl

lemma curry_send (x) : (curry Z).send x = fun i j ↦ x ⟨i,j⟩ := by rfl

lemma hits_curry (S : ∀ i j, Submodule ℂ (ℂ ⊗[ℚ] M i j)) :
    (curry Z).hits (pack fun ij ↦ S ij.1 ij.2) = pack fun i ↦ pack (S i) := by
  rw [curry, Hom.hits_pipe]
  have : pack (fun ij : Sigma J ↦ S ij.1 ij.2) =
      (pack fun i ↦ pack (S i)).comap (bend.baseChange ℂ) := by
    ext
    simp [mem_pack, bend, Sigma.forall, proj_bc_pi]
  rw [this, Submodule.map_comap_eq_of_surjective ((BC.surjective_bc ℂ).mpr surjective_bend)]
end

end Pipe
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
