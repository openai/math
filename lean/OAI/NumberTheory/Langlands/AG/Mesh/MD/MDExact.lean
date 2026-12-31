module

public import OAI.NumberTheory.Langlands.AG.Net
public import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Isomorphisms and kernels on the net
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Mesh.MD

open Function

variable {k : Type} [CommRing k] {X : Mesh k} {A : CommAlgCat.{0} k}
variable {L M N : MD X}

lemma comp_app (f : L ⟶ M) (g : M ⟶ N) (x : X.pt A) :
    (f ≫ g).app x = (g.app x).comp (f.app x) := rfl

lemma hom_ext {f g : M ⟶ N} (h : ∀ ⦃A⦄ (x : X.pt A) v, f.app x v = g.app x v) :
    f = g := by
  cases f; cases g
  congr
  exact funext fun _ => funext fun x => LinearMap.ext (h x)

def eval (x : X.pt A) : MD X ⥤ ModuleCat.{0} A where
  obj M := M.obj x
  map f := ModuleCat.ofHom (f.app x)

def isoApp (e : M ≅ N) (x : X.pt A) : M.obj x ≃ₗ[A] N.obj x :=
  ((eval x).mapIso e).toLinearEquiv

lemma bij_iso (e : M ≅ N) : Bij e.hom := fun _ x => (isoApp e x).bijective

lemma Bij.comp {f : L ⟶ M} {g : M ⟶ N} (h : Bij f) (p : Bij g) : Bij (f ≫ g) :=
  fun _ x => (p x).comp (h x)

lemma Bij.isIso {f : M ⟶ N} (h : Bij f) : IsIso f := by
  let e {A} (x : X.pt A) := LinearEquiv.ofBijective _ (h x)
  refine ⟨⟨⟨fun x => (e x).symm.toLinearMap, ?_⟩,?_,?_⟩⟩
  · intro _ _ _ x y a v
    apply (e y).injective
    change _ = e y ((e y).symm _)
    rw [LinearEquiv.apply_symm_apply]
    exact (f.nat a _).symm.trans (congrArg _ ((e x).apply_symm_apply v))
  · exact hom_ext (fun _ x => (e x).symm_apply_apply)
  · exact hom_ext (fun _ x => (e x).apply_symm_apply)

def Bij.iso {f : M ⟶ N} (h : Bij f) : M ≅ N :=
  have := h.isIso
  asIso f

lemma Cart.wet (m : M.Cart) : M.Wet := fun _ _ _ _ _ a _ => m a

lemma wet_left {f : L ⟶ M} {g : M ⟶ N} (m : M.Wet) (n : N.Wet)
    (h : ∀ ⦃A⦄ (x : X.pt A), Injective (f.app x) ∧ Exact (f.app x) (g.app x)) :
    L.Wet :=
  fun _ _ _ x y a fl =>
    (m a fl).of_left_exact (n a fl) fl (h x).2 (h x).1 (h y).2 (h y).1 (f.nat a) (g.nat a)

lemma Wet.left (m : M.Wet) (n : N.Wet) (h : SES L M N) : L.Wet :=
  let ⟨_,_,s⟩ := h
  wet_left m n (fun _ x => ⟨(s x).1,(s x).2.1⟩)

lemma Wet.right (l : L.Wet) (m : M.Wet) (h : SES L M N) : N.Wet :=
  let ⟨f,g,s⟩ := h
  fun _ _ _ x y a fl => (l a fl).of_right_exact (m a fl)
    (s x).2.1 (s x).2.2 (s y).2.1 (s y).2.2 (f.nat a) (g.nat a)

def ker (g : M ⟶ N) : MD X where
  obj x := ModuleCat.of _ (LinearMap.ker (g.app x))
  map a := (M.map a).restrict (fun v hv =>
    LinearMap.mem_ker.mpr ((g.nat a v).symm.trans (by rw [LinearMap.mem_ker.mp hv,map_zero])))
  comp a b v := Subtype.ext (M.comp a b v)

def kerIncl (g : M ⟶ N) : ker g ⟶ M where
  app _ := Submodule.subtype _
  nat _ _ := rfl

lemma ker_seq (g : M ⟶ N) (x : X.pt A) :
    Injective ((kerIncl g).app x) ∧ Exact ((kerIncl g).app x) (g.app x) :=
  ⟨Subtype.val_injective,(g.app x).exact_subtype_ker_map⟩

lemma wet_ker (g : M ⟶ N) (m : M.Wet) (n : N.Wet) :
    (ker g).Wet := wet_left m n (fun _ x => ker_seq g x)

lemma wet_image (g : M ⟶ N) (m : M.Wet) (n : N.Wet) :
    (image g).Wet := by
  apply (wet_ker g m n).right m
  refine ⟨kerIncl g,
    ⟨fun x => (g.app x).rangeRestrict,fun a v => Subtype.ext (g.nat a v)⟩,
    fun _ x => ⟨(ker_seq g x).1,fun v => ?_, LinearMap.surjective_rangeRestrict _⟩⟩
  exact Iff.trans (Subtype.ext_iff) ((ker_seq g x).2 v)

set_option backward.isDefEq.respectTransparency.types false in
lemma Vanish.cart (m : M.Vanish) : M.Cart := by
  intro _ _ _ x y a _ _ _ g
  refine ⟨0,fun v => ?_,fun _ _ => LinearMap.ext fun v => ?_⟩
  · rw [m _ v]; simp
  · rw [m _ v]; simp

lemma Wet.bij (m : M.Wet) {f : M ⟶ N} (h : Bij f) : N.Wet := by
  intro _ _ _ x y a fl
  rw [← (IsBC.bijective_iff.mpr (h x)).comp_iff]
  have e : (N.map a).comp (f.app x) = (f.app y).comp (M.map a) :=
    LinearMap.ext (f.nat a)
  rw [e]
  exact (IsBC.bijective_iff.mpr (h y)).comp (m a fl)

lemma lift_of_kernel {f : L ⟶ M} {g : M ⟶ N}
    (h : ∀ ⦃A⦄ (x : X.pt A), Injective (f.app x) ∧ Exact (f.app x) (g.app x))
    {P : MD X} (u : P ⟶ M) (e : ∀ ⦃A⦄ (x : X.pt A) v, g.app x (u.app x v) = 0) :
    ∃ l : P ⟶ L, l ≫ f = u := by
  choose s p using fun {A} (x : X.pt A) v => ((h x).2 _).mp (e x v)
  let a {A} (x : X.pt A) : P.obj x →ₗ[A] L.obj x :=
    { toFun := s x
      map_add' := fun v w => (h x).1 (by rw [map_add,p,p,p,map_add])
      map_smul' := fun r v => (h x).1 (by simp only [RingHom.id_apply,map_smul,p]) }
  refine ⟨⟨a,?_⟩,hom_ext fun _ x => p x⟩
  intro _ _ _ x y b v
  change L.map b (s x v) = s y _
  apply (h y).1
  rw [← f.nat,p,p,u.nat]

lemma SES.iso {L' M' N' : MD X} (h : SES L M N)
    (l : L ≅ L') (m : M ≅ M') (n : N ≅ N') : SES L' M' N' := by
  obtain ⟨f,g,t⟩ := h
  refine ⟨l.inv ≫ f ≫ m.hom,m.inv ≫ g ≫ n.hom,fun _ x =>
    ⟨(bij_iso m x).1.comp ((t x).1.comp (bij_iso l.symm x).1),fun v => ?_,
      (bij_iso n x).2.comp ((t x).2.2.comp (bij_iso m.symm x).2)⟩⟩
  change isoApp n x (g.app x ((isoApp m x).symm v)) = 0 ↔
    ∃ a, isoApp m x (f.app x ((isoApp l x).symm a)) = v
  rw [EmbeddingLike.map_eq_zero_iff,(t x).2.1]
  simp only [← LinearEquiv.eq_symm_apply]
  exact (isoApp l x).symm.surjective.exists

end Mesh.MD
end OAI.NumberTheory.Langlands.AG
