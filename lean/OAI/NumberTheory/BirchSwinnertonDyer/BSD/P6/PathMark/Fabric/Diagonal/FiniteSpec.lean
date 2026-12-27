module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Diagonal.FiniteDiagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Special

/-!
# Splitting on true fibers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

namespace Diagonal

variable {A B M N V : Type} [CommRing A] [CommRing B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {r : A →+* B} {w : A →+* ℂ} {t : M →ₛₗ[w] V}
  {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

theorem specialize {c : ι → B →+* ℂ} {s : ∀ i, N →ₛₗ[c i] W i}
    (ht : Special t) (hs : ∀ i, Special (s i))
    (k : Still r w) (ci : Function.Injective c)
    (cover : ∀ χ : B →+* ℂ, χ.comp r = w → ∃ i, c i = χ)
    (f : M →ₛₗ[r] N) (hf : Function.Bijective f)
    (e : ∀ i, V →ₗ[ℂ] W i) (h : ∀ i x, e i (t x) = s i (f x)) :
    Function.Bijective (LinearMap.pi e) := by
  let := Module.compHom N r
  let eF : M ≃ₗ[A] N := LinearEquiv.ofBijective ({ f with map_smul' := f.map_smul' } : M →ₗ[A] N) hf
  let v : N →ₛₗ[w] V := t ∘ₛₗ eF.symm.toLinearMap
  have ev i y : e i (v y) = s i y := (h i _).trans (congrArg _ (eF.apply_symm_apply y))
  have sv : Special v := by
    constructor
    · intro G h
      apply ht.span
      intro x
      rw [←eF.symm_apply_apply x]
      exact h _
    · intro _ _ _ p
      obtain ⟨g,hg⟩ := ht.lift (p ∘ₛₗ eF.toLinearMap)
      exact ⟨g,fun y => (hg _).trans (congrArg _ (eF.apply_symm_apply y))⟩
  let mul (b : B) : N →ₗ[A] N := {
    toFun := (b • ·)
    map_add' := smul_add b
    map_smul' := fun a y => smul_comm b (r a) y
  }
  choose z hz using fun b => sv.lift (v ∘ₛₗ mul b)
  change ∀ b y, z b (v y) = v (b • y) at hz
  let T : B →+* Module.End ℂ V := {
    toFun := z
    map_zero' := sv.ext fun y => by rw [hz,zero_smul,map_zero]; rfl
    map_one' := sv.ext fun y => by rw [hz,one_smul]; rfl
    map_add' := fun _ _ => sv.ext fun y => by rw [hz,add_smul,map_add,LinearMap.add_apply,hz,hz]
    map_mul' := fun _ _ => sv.ext fun y => by rw [hz,mul_smul,Module.End.mul_apply,hz,hz]
  }
  refine bijective r w T ?_ k e ?_ c ci ?_ cover ?_
  · intro a
    have : z (r a) = w a • LinearMap.id := sv.ext fun y => (hz _ y).trans (v.map_smulₛₗ a y)
    exact DFunLike.congr_fun this
  · intro i
    exact LinearMap.range_eq_top.mp ((hs i).span _ (fun y => ⟨_,ev i y⟩))
  · intro i b
    have : (e i).comp (z b) = c i b • e i := sv.ext fun y => by
      rw [LinearMap.comp_apply,hz,ev,LinearMap.smul_apply,ev]
      exact (s i).map_smulₛₗ b y
    exact DFunLike.congr_fun this
  · intro i p hp
    let q : N →ₛₗ[c i] ℂ := {
      toFun := fun y => p (v y)
      map_add' := by simp
      map_smul' := fun b y => by rw [←hz]; exact hp b _
    }
    obtain ⟨g,hg⟩ := (hs i).lift q
    exact ⟨g,sv.ext fun y => ((congrArg g (ev i y)).trans (hg y)).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Diagonal
