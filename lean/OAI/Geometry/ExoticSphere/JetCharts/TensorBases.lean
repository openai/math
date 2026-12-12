import OAI.CategoryTheory.BigradedDG.Morita.TensorPowerLocalization
import OAI.Geometry.ExoticSphere.JetCharts.DirectSumBases

/-!
The Künneth isomorphism combines relative bases of the factors into a basis for a finite tensor
product.
-/

/-! Ring component of `CategoryTheory.BigradedDG.Morita.IsLocalization`, without grading. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open Function Submonoid

variable {R S T : Type} [Ring R] [Ring S] [Ring T]
  [_root_.Algebra ℂ R] [_root_.Algebra ℂ S] [_root_.Algebra ℂ T]

structure Localizes (D : Set R) (f : R →ₐ[ℂ] S) : Prop where
  inv : ∀ d ∈ D, IsUnit (f d)
  ker : ∀ x, f x = 0 → ∃ d ∈ closure D, d*x = 0
  sur : ∀ y, ∃ d ∈ closure D, ∃ x, f d * y = f x

namespace Localizes

lemma image {D : Set R} {f : R →ₐ[ℂ] S} {x : S}
    (hx : x ∈ closure (f '' D)) : ∃ d ∈ closure D, f d = x := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    exact ⟨_, subset_closure hd, rfl⟩
  | one => exact ⟨1,Submonoid.one_mem _,map_one _⟩
  | mul _ _ _ _ h k =>
    obtain ⟨d, hd, rfl⟩ := h; obtain ⟨e, he, rfl⟩ := k
    exact ⟨d*e, Submonoid.mul_mem _ hd he, map_mul ..⟩

lemma of_bijective {f : R →ₐ[ℂ] S} (hf : Bijective f) : Localizes ∅ f where
  inv d hd := hd.elim

  ker x hx := ⟨1, Submonoid.one_mem _, by rw [one_mul]; exact hf.1 (hx.trans (map_zero _).symm)⟩
  sur y := ⟨1, Submonoid.one_mem _, (hf.2 _).imp (fun _ => Eq.symm)⟩

variable {D D' : Set R} {f : R →ₐ[ℂ] S} (h : Localizes D f)
include h

lemma unit {d} (hd : d ∈ closure D) : IsUnit (f d) :=
  Submonoid.closure_induction h.inv (by simp)
    (fun x y _ _ a b => by rw [map_mul]; exact a.mul b) hd

lemma widen (sub : D ⊆ D') (inv : ∀ d ∈ D', IsUnit (f d)) : Localizes D' f where
  inv := inv
  ker x hx := by
    obtain ⟨d, hd, e⟩ := h.ker x hx
    exact ⟨d, closure_mono sub hd, e⟩
  sur y := by
    obtain ⟨d, hd, w⟩ := h.sur y
    exact ⟨d, closure_mono sub hd, w⟩

lemma comp (sub : D ⊆ D') {g : S →ₐ[ℂ] T}
    (k : Localizes (f '' D') g) : Localizes D' (g.comp f) where
  inv d hd := k.inv _ ⟨_, hd, rfl⟩
  ker x hx := by
    obtain ⟨y, hy, e⟩ := k.ker (f x) hx
    obtain ⟨d, hd, rfl⟩ := image hy
    obtain ⟨a, ha, e⟩ := h.ker (d*x) ((map_mul ..).trans e)
    exact ⟨a*d, Submonoid.mul_mem _ (closure_mono sub ha) hd, by rw [mul_assoc, e]⟩

  sur z := by
    obtain ⟨y, hy, u, e⟩ := k.sur z
    obtain ⟨d, hd, rfl⟩ := image hy
    obtain ⟨a, ha, x, e'⟩ := h.sur u
    refine ⟨a*d, Submonoid.mul_mem _ (closure_mono sub ha) hd, x, ?_⟩
    rw [AlgHom.comp_apply, map_mul, map_mul, mul_assoc, e, ←map_mul, e']
    rfl

lemma ext {p q : S →ₐ[ℂ] T} (e : p.comp f = q.comp f) : p = q := by
  apply DFunLike.ext; intro y
  obtain ⟨d, hd, x, c⟩ := h.sur y
  have eq (x) : p (f x) = q (f x) := DFunLike.congr_fun e x
  apply ((h.unit hd).map p).mul_left_cancel
  rw [←map_mul, eq d, ←map_mul, c, eq]

omit h in
lemma mem {x} (hx : x ∈ closure D) : f x ∈ closure (f '' D) :=
  Submonoid.closure_induction (fun _ hx => subset_closure ⟨_, hx, rfl⟩) (by simp)
    (fun _ _ _ _ a b => by rw [map_mul]; exact Submonoid.mul_mem _ a b) hx

lemma after_comp {g : S →ₐ[ℂ] T} (sub : D ⊆ D') (k : Localizes D' (g.comp f)) :
    Localizes (f '' D') g where
  inv := by
    rintro _ ⟨d, hd, rfl⟩; exact k.inv d hd
  ker y hy := by
    obtain ⟨d, hd, x, e⟩ := h.sur y
    obtain ⟨a, ha, c⟩ := k.ker x (by rw [AlgHom.comp_apply, ←e, map_mul, hy, mul_zero])

    refine ⟨f (a*d), mem (Submonoid.mul_mem _ ha (closure_mono sub hd)), ?_⟩
    rw [map_mul, mul_assoc, e, ←map_mul, c, map_zero]
  sur z := by
    obtain ⟨d, hd, x, e⟩ := k.sur z
    exact ⟨_, mem hd, _, e⟩

end Localizes

variable {A B : CategoryTheory.BigradedDG.Morita.DGAlgebra}
  {D : Set (CategoryTheory.BigradedDG.Morita.AlgebraCohomology A)}
  {f : CategoryTheory.BigradedDG.Morita.AlgebraMorphism A B}

lemma localizes (l : CategoryTheory.BigradedDG.Morita.IsLocalization
      (CategoryTheory.BigradedDG.Morita.generatedFamilies D) f) :
    Localizes D f.ring where
  inv d hd := l.inverts (fun _ => d) (subset_closure hd) ()
  ker x hx := by
    obtain ⟨s, hs, e⟩ := (l.post () ()).kernel_torsion x.val hx
    exact ⟨s (), hs, e⟩
  sur y := by
    obtain ⟨s, hs, x, e⟩ := (l.post () ()).clearsDenominators y.val
    exact ⟨s (), hs, x, e⟩

lemma Localizes.loc (h : Localizes D f.ring) (ore : CategoryTheory.BigradedDG.Morita.OreSystem
      (CategoryTheory.BigradedDG.Morita.generatedFamilies D)) :
    CategoryTheory.BigradedDG.Morita.IsLocalization
      (CategoryTheory.BigradedDG.Morita.generatedFamilies D) f := by
  refine CategoryTheory.BigradedDG.Morita.TensorFractions.localization ore
    (CategoryTheory.BigradedDG.Morita.TensorFractions.inverts_generatedFamilies h.inv) ?_ ?_
  · rintro ⟨⟩ ⟨⟩ x hx
    obtain ⟨d, hd, e⟩ := h.ker (CategoryTheory.BigradedDG.Morita.toEnd x) hx
    exact ⟨fun _ => d, hd, e⟩
  · rintro ⟨⟩ ⟨⟩ y
    obtain ⟨d, hd, x, e⟩ := h.sur (CategoryTheory.BigradedDG.Morita.toEnd y)
    exact ⟨fun _ => d, hd, x.val, e⟩

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions
  OAI.CategoryTheory.BigradedDG.Morita.TensorFractions Function
open scoped TensorProduct OAI.CategoryTheory.BigradedDG.Morita

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.AlgebraMorphism.prod
  Morita.includeLeft Morita.includeRight

variable {A B C : Morita.DGAlgebra}

def tensorEndEquiv :
    Morita.AlgebraCohomology A ⊗[ℂ] Morita.AlgebraCohomology B ≃ₗ[ℂ] Morita.AlgebraCohomology
      (A ▪ B) :=
  tensorEquiv (A := A) (B := B) (i := ()) (i' := ()) (j := ()) (j' := ())

lemma tensorEndEquiv_tmul (x : Morita.AlgebraCohomology A) (y : Morita.AlgebraCohomology B) :
    tensorEndEquiv (x ⊗ₜ[ℂ] y) = Morita.tensorClass x y := rfl

lemma pair_hext {R : Type} [Ring R] [_root_.Algebra ℂ R]
    {f g : Morita.AlgebraCohomology (A ▪ B) →ₐ[ℂ] R}
    (left : f.comp (Morita.includeLeft A B).ring = g.comp (Morita.includeLeft A B).ring)
    (right : f.comp (Morita.includeRight A B).ring = g.comp (Morita.includeRight A B).ring) :
    f = g := by
  apply DFunLike.ext
  intro u
  induction u using Morita.Kunneth.tensorClass_induction with
  | zero => simp
  | add => simp [*]
  | duo _ _ x y =>
    rw [Morita.Kunneth.tensorClass_eq, map_mul, map_mul]
    exact congrArg₂ _ (DFunLike.congr_fun left x) (DFunLike.congr_fun right y)

lemma pair_lift (a : Morita.CommutativeAntidiagonal A) (c : Morita.CommutativeAntidiagonal C)
    (f : Morita.AlgebraCohomology A →ₐ[ℂ] Morita.AlgebraCohomology C)
      (g : Morita.AlgebraCohomology B →ₐ[ℂ] Morita.AlgebraCohomology C) :
    ∃ l : Morita.AlgebraCohomology (A ▪ B) →ₐ[ℂ] Morita.AlgebraCohomology C,
      l.comp (Morita.includeLeft A B).ring = f ∧
      l.comp (Morita.includeRight A B).ring = g := by
  let l := TensorProduct.lift (LinearMap.mul ℂ (Morita.AlgebraCohomology C)) ∘ₗ
    TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ tensorEndEquiv.symm.toLinearMap
  have ld (x y) : l (Morita.tensorClass x y) = f x * g y := by
    simp [l, ←tensorEndEquiv_tmul]
  have one : l 1 = 1 := by simpa [←Morita.includeLeft_apply] using ld 1 1
  have mul (u v) : l (u*v) = l u * l v := by
    induction u using Morita.Kunneth.tensorClass_induction with
    | zero => simp
    | add => simp [add_mul, *]
    | duo _ _ x y _ _ =>
      induction v using Morita.Kunneth.tensorClass_induction with
      | zero => simp
      | add => simp [mul_add, *]
      | duo _ _ z w hz _ =>
        rw [pureTensor_mul _ _ _ _ (.inr (a.centralAntidiagonal hz).degree), ld, ld, ld, map_mul,
            map_mul]
        rw [mul_assoc, ←mul_assoc (f z), c.comm (f z) (g y)]
        simp only [mul_assoc]
  refine ⟨AlgHom.ofLinearMap l one mul, ?_, ?_⟩
  · apply DFunLike.ext; intro x
    change l ((Morita.includeLeft A B).ring x) = _
    rw [Morita.includeLeft_apply, ld, map_one, mul_one]
  · apply DFunLike.ext; intro x
    change l ((Morita.includeRight A B).ring x) = _
    rw [Morita.includeRight_apply, ld, map_one, one_mul]

variable {K : Type} {g : K → Morita.DGAlgebra}

lemma tensorList_hom_ext {R : Type} [Ring R] [_root_.Algebra ℂ R]
    {l : List K} (hl : l.Nodup)
    {f f' : Morita.AlgebraCohomology (Morita.tensorList g l) →ₐ[ℂ] R}
    (h : ∀ i h, f.comp (Morita.includeFactorList g i l h).ring =
        f'.comp (Morita.includeFactorList g i l h).ring) :
    f = f' := by
  induction l with
  | nil =>
    change Morita.AlgebraCohomology Morita.scalarAlgebra →ₐ[ℂ] R at f f'
    apply DFunLike.ext; intro x
    obtain ⟨c, rfl⟩ := ground_scalar x
    exact (AlgHom.commutes f c).trans (AlgHom.commutes f' c).symm
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    apply pair_hext
    · rw [←includeFactor_head]; exact h _ _
    apply ih hl
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    have e := h j (List.mem_cons_of_mem _ hj)
    rw [includeFactor_tail ne _ hj] at e
    apply DFunLike.ext; intro x
    simpa only [AlgHom.comp_apply, Morita.comp_algebraMap] using! DFunLike.congr_fun e x

lemma tensorProduct_hom_ext [Fintype K] {R : Type} [Ring R] [_root_.Algebra ℂ R]
    {f f' : Morita.AlgebraCohomology (Morita.tensorFamily g) →ₐ[ℂ] R}
    (h : ∀ i, f.comp (Morita.includeFactor g i).ring = f'.comp (Morita.includeFactor g i).ring) :
    f = f' := tensorList_hom_ext (Finset.nodup_toList _) (fun i _ => h i)

lemma exists_tensorProduct_lift [Fintype K] (a : ∀ i, Morita.CommutativeAntidiagonal (g i))
    (c : Morita.CommutativeAntidiagonal C)
    (f : ∀ i, Morita.AlgebraCohomology (g i) →ₐ[ℂ] Morita.AlgebraCohomology C) :
    ∃ p : Morita.AlgebraCohomology (Morita.tensorFamily g) →ₐ[ℂ] Morita.AlgebraCohomology C, ∀ i,
      p.comp (Morita.includeFactor g i).ring = f i := by
  suffices ∀ l, ∃ p :
      Morita.AlgebraCohomology (Morita.tensorList g l) →ₐ[ℂ] Morita.AlgebraCohomology C,
      ∀ i h, p.comp (Morita.includeFactorList g i l h).ring = f i by
    obtain ⟨p, h⟩ := this Finset.univ.toList
    exact ⟨p, fun i => h i _⟩
  intro l
  induction l with
  | nil =>
    exact ⟨(Morita.toQuasiFunctor (C.scalar ())).ring, fun _ _ => by contradiction⟩
  | cons i l ih =>
    obtain ⟨p, h⟩ := ih
    obtain ⟨q, e₁, e₂⟩ := pair_lift (a i) c (f i) p
    refine ⟨q, fun j hj => ?_⟩
    by_cases eq : j = i
    · subst j; rw [includeFactor_head]; exact e₁
    have h' := (List.mem_cons.mp hj).resolve_left eq
    rw [includeFactor_tail eq hj h', ←h _ h', ←e₂]
    apply DFunLike.ext; intro x
    simp only [AlgHom.comp_apply, Morita.comp_algebraMap]
    rfl

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.HorizontalBar
  Function

variable {A B : Morita.DGAlgebra} {I : Type} {d : I → Degree}

abbrev multiplyPullback {R S : Type} [Ring R] [Ring S] [_root_.Algebra ℂ R] [_root_.Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (x : S) : R →ₗ[ℂ] S :=
  (LinearMap.mul ℂ S).flip x ∘ₗ f.toLinearMap

abbrev RelativeBasis {R S : Type} [Ring R] [Ring S] [_root_.Algebra ℂ R] [_root_.Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (e : I → S) :=
  JetCharts.DirectSumBasis (fun i => multiplyPullback f (e i))

lemma tester_directSumBasis {P : Morita.Bimodule A B} {e : I → P.cohomology () ()}
    (r : Morita.DerivedBasis P d e) (M : Morita.RightModule A) :
    JetCharts.DirectSumBasis (fun i => Morita.barPairing.flip (e i) : I → M.cohomology () () →ₗ[ℂ]
        (M ⊚ P).cohomology () ()) := by
  refine ⟨DirectSumBasis.inj_of_independent (r.independent M), fun y => ?_⟩
  induction y using ((M ⊚ P).c () ()).coh.cx.toGrading.induction with
  | A y z h k =>
    obtain ⟨x, rfl⟩ := h; obtain ⟨x', rfl⟩ := k
    exact ⟨_, map_add _ x x'⟩
  | H g y gy =>
    obtain ⟨s, x, -, rfl⟩ := r.spans M g y gy
    refine ⟨∑ i ∈ s, Finsupp.single i (x i), ?_⟩
    rw [map_sum]
    simp only [Finsupp.lsum_single]
    rfl

lemma DirectSumBasis.of_congr {X Y Y' : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y]
    [AddCommGroup Y'] [Module ℂ Y'] {f : I → X →ₗ[ℂ] Y} {g : I → X →ₗ[ℂ] Y'}
    (h : JetCharts.DirectSumBasis f) (l : Y' →ₗ[ℂ] Y) (b : Bijective l) (e : ∀ i x, f i x =
        l (g i x)) : JetCharts.DirectSumBasis g := by
  let w := LinearEquiv.ofBijective l b
  exact h.via (Equiv.refl _) (LinearEquiv.refl ℂ _) w.symm (fun i x => w.symm_apply_eq.mpr (e i x))

lemma regular_directSumBasis {P : Morita.Bimodule A B} {e : I → P.cohomology () ()}
    (r : Morita.DerivedBasis P d e) :
    JetCharts.DirectSumBasis (fun i => P.leftAction.flip (e i) : I → A.cohomHom ()
        () →ₗ[ℂ] P.cohomology () ()) := by
  let F := A.unit ()
  refine (tester_directSumBasis r F.bimodule).of_congr (F.pull P).toLinearMap
    (F.pull_bij P () ()) ?_
  intro i x
  have m : F.mark () ◁ x = x := Morita.id_cohomComp _
  conv => lhs; rw [← m]
  exact Morita.barPairing_balance (P := F.bimodule) (F.mark ()) (show A.cohomHom () () from x) (e i)

lemma relativeBasis {F : Morita.AlgebraMorphism A B} {e} (r : Morita.ExtensionBasis F d e) :
    RelativeBasis F.ring e := by
  refine (regular_directSumBasis r.basis).of_congr (F.bimodule.rightAction (F.mark ()))
    (F.universal () ()) ?_
  intro i x
  change _ = F.mark () ◁ F.mapCohomology x ⋄ (e i).val
  rw [← Morita.rightAction_assoc, F.lift_mark, Morita.actions_commute]
  rfl

lemma roll_of_directSumBasis {P : Morita.Bimodule A B} {e : I → P.cohomology () ()}
    (h : JetCharts.DirectSumBasis (fun i => P.leftAction.flip (e i) : I →
          A.cohomHom () () →ₗ[ℂ] P.cohomology () ()))
    (g : ∀ i, Morita.Homogeneous (d i) (e i)) : Morita.DerivedBasis P d e :=
  Morita.DerivedBasis.ofBasis g ⟨h.independent, h.spans⟩

lemma basisExpansion {F : Morita.AlgebraMorphism A B} {e : I → Morita.AlgebraCohomology B}
    (h : RelativeBasis F.ring e)
    (g : ∀ i, Morita.Homogeneous (d i) (e i).val) : Morita.ExtensionBasis F d e :=
  Morita.ExtensionBasis.build g h.independent h.spans

end JetCharts

end

end OAI.Geometry.ExoticSphere

/-! Bases preserved under common localization. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Submonoid

variable {R S T U : Type} [Ring R] [Ring S] [Ring T] [Ring U]
  [_root_.Algebra ℂ R] [_root_.Algebra ℂ S] [_root_.Algebra ℂ T] [_root_.Algebra ℂ U]
  {D : Set R} {l : R →ₐ[ℂ] T} {f : R →ₐ[ℂ] S} {I : Type}

lemma Localizes.line (h : Localizes D l) (s : Finset I) (y : I → T) :
    ∃ d ∈ closure D, ∃ x : I → R, ∀ i ∈ s, l d * y i = l (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,Submonoid.one_mem _,0,by simp⟩
  | insert i s _ ih =>
    obtain ⟨d, hd, x, e⟩ := ih
    obtain ⟨a, ha, w, b⟩ := h.sur (l d * y i)
    refine ⟨a*d, Submonoid.mul_mem _ ha hd,
      (fun j => if j = i then w else a*x j), fun j hj => ?_⟩
    rw [map_mul, mul_assoc]
    dsimp only
    split
    · subst j; exact b
    · rw [e j ((Finset.mem_insert.mp hj).resolve_left (by assumption)), map_mul]

lemma RelativeBasis.localize {e : I → S} {g : T →ₐ[ℂ] U} {p : S →ₐ[ℂ] U}
    (h : RelativeBasis f e) (L : Localizes D l) (K : Localizes (f '' D) p)
    (m : ∀ x, p (f x) = g (l x)) :
    RelativeBasis g (fun i => p (e i)) := by
  apply DirectSumBasis.of_directSumBasis
  · intro x s hx i hi
    change ∑ j ∈ s, g (x j) * p (e j) = 0 at hx
    obtain ⟨d, hd, y, t⟩ := L.line s x
    obtain ⟨a, ha, u⟩ := K.ker (∑ j ∈ s, f (y j) * e j) (by
      rw [map_sum]
      refine Eq.trans (b := g (l d) * ∑ j ∈ s, g (x j) * p (e j)) ?_ (by rw [hx, mul_zero])
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by
        rw [map_mul, m, ←t j hj, map_mul, mul_assoc])
    obtain ⟨b, hb, rfl⟩ := Localizes.image ha
    have v := h.independent (fun j => b*y j) s (by
      change ∑ j ∈ s, f (b*y j) * e j = 0
      simpa only [map_mul, mul_assoc, Finset.mul_sum] using u) i hi
    exact ((L.unit hb).mul (L.unit hd)).mul_left_cancel (by
      rw [mul_assoc, t i hi, ←map_mul, v, map_zero, mul_zero])

  · intro y
    obtain ⟨d', hd', z, u⟩ := K.sur y
    obtain ⟨d, hd, rfl⟩ := Localizes.image hd'
    obtain ⟨x, s, rfl⟩ := h.spans z
    let a := (L.unit hd).unit
    refine ⟨fun i => (↑a⁻¹ : T) * l (x i), s, (K.unit hd').mul_left_cancel ?_⟩
    rw [u, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change p (f d) * (g (_ * _) * p _) = p (f (x i) * _)
    rw [m, ←mul_assoc, ←map_mul, show l d = a.val from rfl, Units.mul_inv_cancel_left,
      map_mul, m]

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions
open scoped TensorProduct

variable {A B C E : Morita.DGAlgebra} {I J : Type} {d : I → Degree} {k : J → Degree}

lemma basisExpansion_relabel {F : Morita.AlgebraMorphism A B} {e} (h : Morita.ExtensionBasis F d e)
    (l : J ≃ I) :
    Morita.ExtensionBasis F (d ∘ l) (e ∘ l) :=
  basisExpansion ((relativeBasis h).via l.symm (.refl ℂ _) (.refl ℂ _) (by simp))
    (fun j => h.degree _)

lemma roll_id (A : Morita.DGAlgebra) :
    Morita.ExtensionBasis A.identity (fun _ : Unit => 0) (fun _ => 1) := by
  have r (x : Morita.AlgebraCohomology A) : A.identity.ring x = x := by
    have := A.identity.lift_mark x.val
    change 1 * A.identity.ring x = x * 1 at this
    simpa using this
  refine basisExpansion ?_ (fun _ => A.one_degree ())
  apply DirectSumBasis.of_directSumBasis
  · intro x s e i hi
    have hs : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi, fun _ _ => Subsingleton.elim ..⟩
    change ∑ _ ∈ _, _ = 0 at e
    rw [hs, Finset.sum_singleton] at e
    change A.identity.ring (x i) * 1 = 0 at e
    simpa only [r, mul_one] using e

  · intro y
    refine ⟨fun _ => y, {()}, ?_⟩
    rw [Finset.sum_singleton]
    change A.identity.ring y * 1 = y
    rw [r, mul_one]

private lemma duo_evenDiagonal (m : Morita.CommutativeAntidiagonal C)
    (G : Morita.AlgebraMorphism C E) (x z : Morita.AlgebraCohomology B)
    (w : Morita.AlgebraCohomology E) (y : Morita.AlgebraCohomology C) :
    Morita.tensorClass x (G.ring y) * Morita.tensorClass z w = Morita.tensorClass (x*z)
      (G.ring y*w) := by
  suffices ∀ y' :
      C.cohomHom () (), Morita.tensorClass x (G.ring (Morita.toEnd y')) * Morita.tensorClass z w =
      Morita.tensorClass (x*z) (G.ring (Morita.toEnd y')*w) from this y
  intro y'
  induction y' using (C.homComplex () ()).coh.cx.toGrading.induction with
  | A a b ha hb =>
    rw [show Morita.toEnd (a+b) = Morita.toEnd a + Morita.toEnd b from rfl, map_add, add_mul]
    simp only [←tensorEndEquiv_tmul, TensorProduct.tmul_add, map_add, add_mul] at *
    rw [ha, hb]
  | H _ a g =>
    obtain ⟨n, t⟩ := (m.centralAntidiagonal (x := Morita.toEnd a) g).degree
    exact Morita.TensorFractions.pureTensor_mul _ _ _ _
      (.inl ⟨n, Morita.JetEvaluation.map_degree _ _ t⟩)

attribute [local irreducible] Morita.AlgebraMorphism.prod

lemma basisExpansion_prod {F : Morita.AlgebraMorphism A B} {G : Morita.AlgebraMorphism C E} {e b}
    (m : Morita.CommutativeAntidiagonal C) (p : Morita.ExtensionBasis F d e)
      (q : Morita.ExtensionBasis G k b) :
    Morita.ExtensionBasis (Morita.AlgebraMorphism.prod F G) (fun i : I × J => d i.1 + k i.2)
      (fun i => Morita.tensorClass (e i.1) (b i.2)) := by
  refine basisExpansion (((relativeBasis p).tensor (relativeBasis q)).via
      (Equiv.refl _) tensorEndEquiv tensorEndEquiv ?_) ?_

  · intro i x
    induction x using TensorProduct.inductionOn with
    | add => simp only [map_add, *]
    | tmul x y =>
      rw [TensorProduct.map_tmul, tensorEndEquiv_tmul, tensorEndEquiv_tmul]
      change Morita.tensorClass (F.ring x * e i.1) (G.ring y * b i.2) =
        (Morita.AlgebraMorphism.prod F G).ring (Morita.tensorClass x y) * Morita.tensorClass _ _
      rw [Morita.tensorClass_map]
      exact (duo_evenDiagonal m ..).symm
  · intro i
    rw [Morita.Kunneth.tensorClass_eq]
    exact (Morita.JetEvaluation.map_degree _ _ (p.degree i.1)).mul
      (Morita.JetEvaluation.map_degree _ _ (q.degree i.2))

namespace TensorBases

open scoped Classical
variable {K : Type} (L : K → Type)

abbrev BasisIndices (s : List K) := ∀ i ∈ s, L i

def empty : BasisIndices L [] ≃ Unit where
  toFun _ := ()
  invFun _ _ h := by contradiction
  left_inv _ := by funext _ h; contradiction
  right_inv _ := rfl

def head {i} {s : List K} (hi : i ∉ s) : BasisIndices L (i::s) ≃ L i × BasisIndices L s where
  toFun x := (x i List.mem_cons_self, fun j hj => x j (List.mem_cons_of_mem _ hj))
  invFun p j hj := if h : j = i then h.symm ▸ p.1 else p.2 j ((List.mem_cons.mp hj).resolve_left h)
  left_inv x := by
    funext j hj
    dsimp only
    split
    · subst j; rfl
    · rfl
  right_inv p := by
    ext
    · simp
    · rename_i j hj
      dsimp only
      exact dite_eq_right (fun h : j = i => hi (h ▸ hj))

def all [Fintype K] : (∀ i, L i) ≃ BasisIndices L Finset.univ.toList where
  toFun x i _ := x i
  invFun y i := y i (by simp)
  left_inv _ := rfl
  right_inv _ := rfl

variable {L} {g k : K → Morita.DGAlgebra}
  (e : ∀ i, L i → Morita.AlgebraCohomology (k i))
  (deg : ∀ i, L i → Degree)

def basisElement : ∀ s, BasisIndices L s → Morita.AlgebraCohomology (Morita.tensorList k s)
  | [],_ => 1
  | i::s,x => Morita.tensorClass (e i (x i List.mem_cons_self))
    (basisElement s (fun j hj => x j (List.mem_cons_of_mem _ hj)))

def weight : ∀ s, BasisIndices L s → Degree
  | [],_ => 0
  | i::s,x => deg i (x i List.mem_cons_self) +
    weight s (fun j hj => x j (List.mem_cons_of_mem _ hj))

lemma weight_eq (x : ∀ i, L i) {s} (h : List.Nodup s) :
    weight deg s (fun i _ => x i) = ∑ i ∈ s.toFinset, deg i (x i) := by
  induction s with
  | nil => simp [weight]
  | cons i s ih =>
    obtain ⟨hi, h⟩ := List.nodup_cons.mp h
    simp [weight, ih h, hi]

lemma evenDiagonalOn (h : ∀ i, Morita.CommutativeAntidiagonal (g i)) (s : List K) :
    Morita.CommutativeAntidiagonal (Morita.tensorList g s) := by
  induction s with
  | nil => exact Morita.commutativeAntidiagonal_scalar
  | cons i s ih => exact (h i).tensor ih

lemma tensorList_basis {F : ∀ i, Morita.AlgebraMorphism (g i) (k i)}
    (m : ∀ i, Morita.CommutativeAntidiagonal (g i))
    (p : ∀ i, Morita.ExtensionBasis (F i) (deg i) (e i))
    {s} (h : List.Nodup s) :
    Morita.ExtensionBasis (Morita.tensorMapList F s) (weight deg s) (basisElement e s) := by
  induction s with
  | nil =>
    simp only [Morita.tensorMapList, Morita.tensorList, weight, basisElement]
    exact basisExpansion_relabel (roll_id Morita.scalarAlgebra) (empty L)
  | cons i s ih =>
    obtain ⟨hi, h⟩ := List.nodup_cons.mp h
    simp only [Morita.tensorMapList, Morita.tensorList, weight, basisElement]
    exact basisExpansion_relabel (basisExpansion_prod (evenDiagonalOn m _) (p i) (ih h)) (head L hi)

variable [Fintype K]

def tensorBasis : (∀ i, L i) → Morita.AlgebraCohomology (Morita.tensorFamily k) :=
  basisElement e _ ∘ all L

lemma tensorProduct_basis {F : ∀ i, Morita.AlgebraMorphism (g i) (k i)}
    (m : ∀ i, Morita.CommutativeAntidiagonal (g i))
    (p : ∀ i, Morita.ExtensionBasis (F i) (deg i) (e i)) :
    Morita.ExtensionBasis (Morita.tensorMapFamily F) (fun x => ∑ i, deg i (x i))
      (tensorBasis e) := by
  have h : weight deg _ ∘ all L = fun x => ∑ i, deg i (x i) := by
    funext x
    simpa [all] using weight_eq deg x (Finset.nodup_toList Finset.univ)
  rw [← h]
  exact basisExpansion_relabel (tensorList_basis e deg m p (Finset.nodup_toList _)) _

lemma tensorBasis_unit {x : ∀ i, L i} (h : ∀ i, e i (x i) = 1) :
    tensorBasis e x = 1 := by
  suffices ∀ s, basisElement e s (fun i _ => x i) = 1 from this _
  intro s
  induction s with
  | nil => simp [basisElement]
  | cons i s ih =>
    simp only [Morita.tensorList, basisElement, h, ih, Morita.Kunneth.tensorClass_eq, map_one,
        mul_one]
    rfl

end TensorBases
end JetCharts

end

end OAI.Geometry.ExoticSphere
