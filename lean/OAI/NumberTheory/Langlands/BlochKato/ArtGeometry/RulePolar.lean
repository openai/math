module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Rule
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Assembly of polarizations and descent of alternating structure
-/

noncomputable section

/-!
## Descending existence of an equivariant alternating pairing

Take a generic linear functional down to the smaller field;
determinant not identically zero since it isn't zero when
specializing to the identity.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open LinearMap Poly

set_option autoImplicit false

variable {k L : Type} [Field k] [Infinite k] [Field L] [Algebra k L]

private lemma project {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) (h : M.det ≠ 0) :
    ∃ f : L →ₗ[k] k, (M.map f).det ≠ 0 := by
  let b := Module.Free.chooseBasis k L
  let P := MvPolynomial (Module.Free.ChooseBasisIndex k L) k
  let p : L →ₗ[k] P := b.constr k MvPolynomial.X
  let a : P →ₐ[k] L := MvPolynomial.aeval b
  have retract : a.toLinearMap.comp p = .id := by
    refine b.ext fun i => ?_
    simp [p,a]
    exact MvPolynomial.aeval_X ..
  have gen : (M.map p).det ≠ 0 := by
    have e : a.mapMatrix (M.map p) = M :=
      Matrix.ext fun i j => LinearMap.congr_fun retract (M i j)
    intro he
    apply h
    rw [← e, ← a.map_det, he, map_zero]
  rw [Ne,MvPolynomial.funext_iff,not_forall] at gen
  obtain ⟨x,hx⟩ := gen
  rw [← MvPolynomial.aeval_eq_eval,map_zero,AlgHom.map_det] at hx
  exact ⟨(MvPolynomial.aeval x).toLinearMap.comp p,hx⟩

public theorem hasAlt_descend {G : Type} [Group G]
    {X : FRep k G} {χ : G →* k}
    (h : HasAlt (X.baseChange L) ((algebraMap k L).toMonoidHom.comp χ)) :
    HasAlt X χ := by
  obtain ⟨B,hB,hN,hG⟩ := h
  let b := Module.finBasis k X
  let b' : Module.Basis _ L (X.baseChange L) := b.baseChange L
  obtain ⟨f,hf⟩ := project (k := k) (toMatrix₂ b' b' B)
    ((separatingLeft_iff_det_ne_zero b').mp hN)
  let i := X.toBaseChange L
  let C : X →ₗ[k] X →ₗ[k] k :=
    { toFun := fun x =>
        { toFun := fun y => f (B (i x) (i y))
          map_add' := by intros; simp
          map_smul' := by
            intro t y
            rw [i.map_smulₛₗ, map_smul, smul_eq_mul, ← Algebra.smul_def, map_smul]
            rfl }
      map_add' := by intros; ext; simp
      map_smul' := by
        intro t x
        refine LinearMap.ext fun y => ?_
        change f (B (i _) _) = t • f (B _ _)
        rw [i.map_smulₛₗ, map_smul, LinearMap.smul_apply, smul_eq_mul,
          ← Algebra.smul_def, map_smul] }
  refine ⟨C,fun x => (congrArg f (hB _)).trans (map_zero f),?_,?_⟩

  · have eq : toMatrix₂ b b C = (toMatrix₂ b' b' B).map f := by
      have ib n : i (b n) = b' n := (b.baseChange_apply ..).symm
      refine Matrix.ext fun m n => ?_
      rw [toMatrix₂_apply, Matrix.map_apply, toMatrix₂_apply, ← ib, ← ib]
      rfl
    exact (separatingLeft_iff_det_ne_zero b).mpr (eq.symm ▸ hf)
  · intro g x y
    change f (B (X.toBaseChange L _) (X.toBaseChange L _)) = _
    rw [← X.ρ_toBaseChange L, ← X.ρ_toBaseChange L, hG]
    change f (algebraMap k L (χ g) * _) = _
    rw [← Algebra.smul_def,map_smul]
    rfl

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

@[expose] public section

/-!
## Positivity on projector summands
-/

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

open Poly

variable {H G : Type} [Group G] [Group H] [Finite H]

theorem Polar.average {Y : FRep ℂ G} {χ : G →* ℂ} (b : Polar Y χ)
    {X : FRep ℂ (H × G)} (i : X →ₗ[ℂ] Y) (hi : Function.Injective i)
    (gal : ∀ g x, i (X.ρ (1,g) x) = Y.ρ g (i x))
    (stable : ∀ x : X, ∃ y : X, ∀ h : H, i (X.ρ (h,1) y) = b.J (i (X.ρ (h,1) x))) :
    HasAlt X (χ.comp (MonoidHom.snd ..)) := by
  let := Fintype.ofFinite H
  let Q := ∑ h : H, b.Q.compl₁₂ (i ∘ₗ X.ρ (h,1)) (i ∘ₗ X.ρ (h,1))
  have eq (x y) : Q x y = ∑ h : H, b.Q (i (X.ρ (h,1) x)) (i (X.ρ (h,1) y)) := by
    simp [Q,LinearMap.sum_apply]
  refine ⟨Q,by simp [eq,b.alt],?_,?_⟩
  · intro x hx
    by_contra ne
    obtain ⟨y,hy⟩ := stable x
    have pos : 0 < (Q x y).re := by
      rw [eq,Complex.re_sum]
      refine Finset.sum_pos (fun h _ => ?_) Finset.univ_nonempty
      rw [hy]
      apply b.pos
      rw [Ne, ← map_zero i, hi.eq_iff]
      intro he
      apply ne
      simpa only [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply] using congrArg (X.ρ (h,1)⁻¹) he
    simp [hx] at pos
  · rintro ⟨h,g⟩ x y
    rw [eq,eq,Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun k => ?_
    have step z : i (X.ρ (k,1) (X.ρ (h,g) z)) =
        Y.ρ g (i (X.ρ (k*h,1) z)) := by
      rw [← gal, ← Module.End.mul_apply, ← map_mul,
        ← Module.End.mul_apply, ← map_mul]
      simp
    rw [step,step]
    exact b.action g _ _

variable {k : Type} [Field k] [Infinite k] [Algebra k ℂ]

theorem Cut.Projector.hasAlt
    {X : FRep k G} {χ : G →* k}
    {c : Cut H X} (p : c.Projector) (q : c.Equivariant)
    (b : Polar (X.baseChange ℂ) ((algebraMap k ℂ).toMonoidHom.comp χ))
    (he : Function.Commute b.J (c.e.baseChange ℂ))
    (ho : ∀ h, Function.Commute b.J ((c.op h).baseChange ℂ)) :
    HasAlt (p.rep q) (χ.comp (MonoidHom.snd ..)) := by
  let Y := (p.rep q).baseChange ℂ
  let i : Y →ₗ[ℂ] X.baseChange ℂ := (p.inc q).baseChange ℂ
  let r : X.baseChange ℂ →ₗ[ℂ] Y := (p.proj q).baseChange ℂ
  have ri : r.comp i = .id := by
    have : (p.proj q).comp (p.inc q) = .id := LinearMap.ext (p.proj_inc q)
    exact (LinearMap.baseChange_comp _ _).symm.trans
      ((congrArg (LinearMap.baseChange ℂ) this).trans LinearMap.baseChange_id)
  have ir : i.comp r = c.e.baseChange ℂ :=
    (LinearMap.baseChange_comp _ _).symm

  have hl : Function.LeftInverse r i := LinearMap.congr_fun ri
  apply hasAlt_descend (L := ℂ)
  refine b.average (X := Y) i hl.injective ?_ ?_
  · intro g
    have eq : (p.inc q).comp ((p.rep q).ρ (1,g)) = (X.ρ g).comp (p.inc q) :=
      LinearMap.ext (p.gal q g)
    have eq' := congrArg (LinearMap.baseChange ℂ) eq
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at eq'
    exact LinearMap.congr_fun eq'
  · intro x
    refine ⟨r (b.J (i x)), fun h => ?_⟩
    have eq : (p.rep q).ρ (h,1) = p.proj q ∘ₗ c.op h ∘ₗ p.inc q := by
      refine LinearMap.ext fun z => ?_
      rw [p.rho,map_one]
      rfl
    have eq' : Y.ρ (h,1) = r ∘ₗ (c.op h).baseChange ℂ ∘ₗ i := by
      change ((p.rep q).ρ _).baseChange ℂ = _
      rw [eq,LinearMap.baseChange_comp,LinearMap.baseChange_comp]
    have t z : b.J (i (r z)) = i (r (b.J z)) := by
      rw [← LinearMap.comp_apply i, ← LinearMap.comp_apply i, ir]
      exact he z
    rw [eq']
    simp only [LinearMap.comp_apply]
    rw [← t (i x),hl,t,ho h]

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

/-!
## Assembly of polarizations
-/

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

open scoped TensorProduct

variable {ι : Type}

lemma Polar.assemble {G : Type} [Group G] [Fintype ι]
    (Y : FRep ℂ G) {Z : ι → FRep ℂ G} (e : Y ≃ₗ[ℂ] ∀ i, Z i)
    (gal : ∀ (g : G) y i, e (Y.ρ g y) i = (Z i).ρ g (e y i))
    {χ : G →* ℂ} (b : ∀ i, Polar (Z i) χ) :
    ∃ B : Polar Y χ, ∀ y i, e (B.J y) i = (b i).J (e y i) := by
  let π := fun (i : ι) => (LinearMap.proj i).comp e.toLinearMap
  let J : Y →ₗ⋆[ℂ] Y :=
    { toFun := fun y => e.symm (fun i => (b i).J (e y i))
      map_add' := by intros; apply e.injective; ext; simp
      map_smul' := by intros; apply e.injective; ext; simp }
  have hJ y i : e (J y) i = (b i).J (e y i) := by simp [J]
  let Q := ∑ i, (b i).Q.compl₁₂ (π i) (π i)
  have eq y y' : Q y y' = ∑ i, (b i).Q (e y i) (e y' i) := by
    simp [Q,π,LinearMap.sum_apply]
  refine ⟨⟨J,Q,?_,?_,?_⟩,hJ⟩
  · simp [eq,Polar.alt]
  · intros; simp [eq,gal,Polar.action,Finset.mul_sum]

  · intro y hy
    rw [eq,Complex.re_sum]
    simp_rw [hJ]
    apply Finset.sum_pos'
    · intro i _
      by_cases z : e y i = 0
      · simp [z]
      · exact ((b i).pos _ z).le
    · have : ∃ i, e y i ≠ 0 := by
        by_contra! h
        exact hy (e.injective (by rw [map_zero]; exact funext h))
      obtain ⟨i,h⟩ := this
      exact ⟨i,Finset.mem_univ i,(b i).pos _ h⟩

namespace Rule

variable {F E : Type} [Field F] [NumberField F]
variable [Cohomology] [FiniteDimensionality]
variable [Field E] [NumberField E] (v : FinPlace E)
variable [Fintype ι] (x : ι → Piece F)
variable [Algebra v.Comp ℂ] [Algebra ℚ_[v.p.val] ℂ] [IsScalarTower ℚ_[v.p.val] v.Comp ℂ]

def parts : ((ambient v x).baseChange ℂ) ≃ₗ[ℂ]
    ∀ i, ((x i).rep v.p.val).baseChange ℂ := by
  classical
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ_[v.p.val] v.Comp ℂ ℂ
    (total v.p.val x) ≪≫ₗ TensorProduct.piRight _ _ _ (fun i => (x i).rep v.p.val)

private lemma parts_tmul (c : ℂ) (a : v.Comp) (z : total v.p.val x) (i) :
    parts v x (c ⊗ₜ[v.Comp] (a ⊗ₜ[ℚ_[v.p.val]] z)) i =
      (a • c) ⊗ₜ[ℚ_[v.p.val]] proj _ _ i z := by
  classical
  erw [parts, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
  rfl

lemma part_action (i j : ι) (f : Module.End ℚ_[v.p.val] (total v.p.val x))
    (l : (x j).rep v.p.val →ₗ[ℚ_[v.p.val]] (x i).rep v.p.val)
    (h : ∀ z, proj _ _ i (f z) = l (proj _ _ j z))
    (y : ((ambient v x).baseChange ℂ)) :
    parts v x (((f.baseChange v.Comp).baseChange ℂ) y) i =
      l.baseChange ℂ (parts v x y j) := by
  change ℂ ⊗[v.Comp] (v.Comp ⊗[ℚ_[v.p.val]] total v.p.val x) at y
  induction y with
  | add _ _ hy hz => simp [hy,hz]
  | tmul c u =>
    induction u with
    | add _ _ hy hz => simp [TensorProduct.tmul_add,-LinearMap.baseChange_tmul,hy,hz]
    | tmul =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, parts_tmul, parts_tmul,
        LinearMap.baseChange_tmul,h]

variable {R : Rule F}

private lemma block_polar (hp : R.Polarized) :
    ∃ B : Polar ((ambient v x).baseChange ℂ) (cycloPowOver F v.p.val ℂ 1),
      ∀ e : Edge E x, Function.Commute B.J
        (((R.block v.p.val e).baseChange v.Comp).baseChange ℂ) := by
  obtain ⟨b,hb⟩ := hp v.p.val
  obtain ⟨B,hB⟩ := Polar.assemble _ (parts v x)
    (fun g y i => part_action v x i i ((total _ _).ρ g) (_)
      (proj_rho _ x i g) y) (fun i => b (x i))
  refine ⟨B, fun e y => ?_⟩
  apply (parts v x).injective
  funext i
  rw [hB]
  by_cases hi : i = e.t
  · subst i
    have z := part_action v x e.t e.s (R.block v.p.val e) (R.act _ e.wire)
      (fun _ => proj_insert ..)
    rw [z,z,hB]
    exact hb _ _ _ _
  · have z := part_action v x i e.s (R.block v.p.val e) 0
      (fun _ => proj_insert_ne _ _ hi _)
    rw [z,z]
    simp

lemma eval_polar (hp : R.Polarized)
    (hr : ∀ a : E,
      starRingEnd ℂ (algebraMap _ ℂ (algebraMap _ v.Comp a)) =
        algebraMap _ ℂ (algebraMap _ v.Comp a)) :
    ∃ B : Polar ((ambient v x).baseChange ℂ)
        ((algebraMap v.Comp ℂ).toMonoidHom.comp (cycloPowOver F v.p.val v.Comp 1)),
      ∀ m : Matrices E x, Function.Commute B.J ((R.eval v m).baseChange ℂ) := by
  have eq : (algebraMap v.Comp ℂ).toMonoidHom.comp (cycloPowOver F v.p.val v.Comp 1) =
      cycloPowOver F v.p.val ℂ 1 := by
    ext g
    simp [cycloPowOver_apply', IsScalarTower.algebraMap_apply ℚ_[v.p.val] v.Comp ℂ]
  rw [eq]
  obtain ⟨B,hB⟩ := block_polar v x hp
  refine ⟨B,?_⟩
  intro m
  induction m with
  | nil => intro y; simp [eval_nil]
  | cons e m ih =>
    intro y
    rw [eval_cons, LinearMap.baseChange_add, LinearMap.baseChange_smul,
      ← algebraMap_smul ℂ, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, map_add, ih, B.J.map_smulₛₗ, hr, hB e]

end Rule
end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
