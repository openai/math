module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Push
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.AffineTensor
import OAI.NumberTheory.Transcendence.Geo.Proj.Twist

/-!
# Projection formula for affine morphisms
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence

open TensorProduct in
lemma IsBC.bijective_tensor_map
    {R S M N M' N' : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
    {σ : R →+* S} {u : M →ₛₗ[σ] M'} {v : N →ₛₗ[σ] N'}
    (hv : IsBC σ v) (hu : Bijective u) :
    Bijective (TensorProduct.map u v) := by
  let := σ.toAlgebra
  let := Module.compHom M' σ
  have : IsScalarTower R S M' := .of_algebraMap_smul fun _ _ => rfl
  let g : M →ₗ[R] M' := { u with map_smul' := u.map_smul' }
  let e := LinearEquiv.ofBijective g hu
  let a := TensorProduct.congr e (LinearEquiv.refl R N)
  let b := (AlgebraTensorModule.cancelBaseChange R S S M' N).symm
  change IsBC (algebraMap R S) _ at hv
  let c := TensorProduct.congr (LinearEquiv.refl S M') hv.equiv
  have he : ⇑(TensorProduct.map u v) = c ∘ (b ∘ a) := by
    funext t
    simp only [Function.comp_apply]
    induction t with
    | add _ _ h h' => simp [h, h']
    | tmul => simp [a,b,c,e,g]
  rw [he]
  exact c.bijective.comp (b.bijective.comp a.bijective)

namespace ModSh

open scoped TensorProduct

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {M N : Y.Mod} {M' N' : X.Mod}
  {u : Map f.map𝒪 M M'} {v : Map f.map𝒪 N N'}

lemma Map.tensor_app_secTensor (u : Map f.map𝒪 M M') (v : Map f.map𝒪 N N')
    (V : Y.Opens) (t : M.Sec V ⊗[Y.𝒪.Sec V] N.Sec V) :
    (u.tensor v).app V (M.secTensor N V t) =
      M'.secTensor N' _ (TensorProduct.map (u.app V) (v.app V) t) := by
  induction t with
  | add _ _ h h' => simp [h, h']
  | tmul => rfl

lemma Map.IsBC.app [IsAffineHom f] (hv : v.IsBC) (hN : N.QC)
    {V : Y.Opens} (hV : IsAffineOpen V) :
    OAI.NumberTheory.Transcendence.IsBC (f.map𝒪.app V) (v.app V) :=
  hN.isBC_appLE hV (IsAffineHom.isAffine_preimage V hV) v le_rfl (fun x _ => hv x)

/-- Projection formula for an affine morphism. -/
lemma Map.IsPush.tensor [IsAffineHom f] (hu : u.IsPush) (hv : v.IsBC)
    (hM : M'.QC) (hN : N.QC) :
    (u.tensor v).IsPush := by
  apply isPush_iff_app_affine.mpr
  intro V hV
  have hU := IsAffineHom.isAffine_preimage (f := f) V hV
  rw [← (bijective_secTensor (hu.qc hM) hN hV).of_comp_iff]
  have e : (u.tensor v).app V ∘ M.secTensor N V =
      M'.secTensor N' _ ∘ TensorProduct.map (u.app V) (v.app V) :=
    funext (u.tensor_app_secTensor v V)
  rw [e]
  exact (bijective_secTensor hM (hv.qc hN) hU).comp
    ((hv.app hN hV).bijective_tensor_map (hu.bijective_app V))

open Filter in
lemma Map.IsPush.twist (hu : u.IsPush) (L : Y.Line) :
    (u.twist L).IsPush := by
  apply isPush_of_basis
  intro y U hy
  obtain ⟨s,hs⟩ := L.exists_frame y
  obtain ⟨V,_,hy,hVU⟩ := exists_affine (inter_mem (U.isOpen.mem_nhds hy) hs.eventually)
  have h : L.RegOn V s := fun _ hx => (hVU hx).2
  have a : M.HomRegOn (M.twist L) V
      (fun y => s.val y • (LinearMap.id : M y →ₗ[Y.𝒪 y] M y)) :=
    fun _ hx _ ht => (h hx).smul_twist ht
  have b : M'.HomRegOn (M'.twist (f.lineMap L)) (f ⁻¹ᵁ V)
      (fun x => f.map𝒪.rawMap s x • (LinearMap.id : M' x →ₗ[X.𝒪 x] M' x)) :=
    fun _ hx _ ht => (h.pull f hx).smul_twist ht
  have unit := LineBundle.isUnit_apply s
  have ha := a.bijective_sec fun y _ => (unit y).smul_bijective
  have hb := b.bijective_sec fun x _ => ((unit (f x)).map (f.map𝒪 x)).smul_bijective
  refine ⟨V,fun _ hx => (hVU hx).1,hy,?_⟩
  have e : (u.twist L).app V ∘ a.sec = b.sec ∘ u.app V := by
    funext v
    ext x hx; exact (u x).map_smulₛₗ _ _
  rw [← ha.of_comp_iff,e]
  exact hb.comp (hu.bijective_app V)

def fwdTwist (M : X.Mod) (f : X ⟶ Y) (L : Y.Line) :
    ((M.fwd f).twist L).Equiv ((M.twist (f.lineMap L)).fwd f) :=
  ((M.isPush_counit f).twist L).fwdEquiv

lemma counit_fwdTwist (M : X.Mod) (f : X ⟶ Y) (L : Y.Line)
    (x : X) (m : M.fwd f (f x)) :
    (M.twist (f.lineMap L)).counit f x (M.fwdTwist f L (f x) m) =
      M.counit f x m :=
  ((M.isPush_counit f).twist L).counit_fwdEquiv x m

def projection {M : X.Mod} (f : X ⟶ Y) [IsAffineHom f] (hM : M.QC) (hN : N.QC) :
    ((M.fwd f).tensor N).Equiv ((M.tensor (N.pb f)).fwd f) :=
  ((M.isPush_counit f).tensor (N.isBC_unit f) hM hN).fwdEquiv

lemma counit_projection {M : X.Mod} (f : X ⟶ Y) [IsAffineHom f]
    (hM : M.QC) (hN : N.QC) (x : X) (m : M.fwd f (f x)) (n : N (f x)) :
    (M.tensor (N.pb f)).counit f x (projection f hM hN (f x) (m ⊗ₜ[Y.𝒪 (f x)] n)) =
      M.counit f x m ⊗ₜ[X.𝒪 x] N.unit f x n :=
  ((M.isPush_counit f).tensor (N.isBC_unit f) hM hN).counit_fwdEquiv x _

end ModSh
end OAI.NumberTheory.Transcendence
