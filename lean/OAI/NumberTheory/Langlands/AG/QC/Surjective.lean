module

public import OAI.NumberTheory.Langlands.AG.QC.Basic
public import OAI.Algebra.Langlands.DescSL

/-!
# Surjections of quasi-coherent modules
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k} {M N P : QC X}
variable {f : M ⟶ N} {g : N ⟶ P}

/-- Surjectivity on every affine test. -/
def Surjective (f : M ⟶ N) : Prop :=
  ∀ ⦃A⦄ (x : X A), Function.Surjective (f.app x)

namespace Surjective

open Algebra.Langlands

lemma pull (hf : Surjective f) (a : Y ⟶ X) : Surjective ((QC.pull a).map f) :=
  fun _ y ↦ hf (a.app y)

lemma comp (hf : Surjective f) (hg : Surjective g) : Surjective (f ≫ g) :=
  fun _ x ↦ (hg x).comp (hf x)

lemma of_comp (h : Surjective (f ≫ g)) : Surjective g :=
  fun _ x p ↦ by
    obtain ⟨m, hm⟩ := h x p
    exact ⟨f.app x m, hm⟩

lemma of_isIso (f : M ⟶ N) [IsIso f] : Surjective f :=
  fun _ x n ↦ ⟨(inv f).app x n, hom_inv_app (asIso f) x n⟩

lemma epi (hf : Surjective f) : Epi f :=
  ⟨fun _ _ eq ↦ hom_ext fun _ x n ↦ by
    obtain ⟨m, rfl⟩ := hf x n
    exact congrArg (·.app x m) eq⟩

variable (hf : Surjective f) (a : M ⟶ P)
    (h : ∀ ⦃A⦄ (x : X A), LinearMap.ker (f.appL x) ≤ LinearMap.ker (a.appL x))

set_option backward.isDefEq.respectTransparency.types false in
/-- Descend across a surjection. -/
noncomputable def desc (hf : Surjective f) (a : M ⟶ P)
    (h : ∀ ⦃A⦄ (x : X A), LinearMap.ker (f.appL x) ≤ LinearMap.ker (a.appL x)) :
    N ⟶ P :=
  Hom.mk' (fun x ↦ descLinear (p := f.appL x) (hf x) (a.appL x) (h x)) (by
    intro A B x y φ e n
    obtain ⟨m, rfl⟩ := hf x n
    rw [← f.naturality]
    simp only [← Hom.appL_apply, descLinear_apply]
    exact a.naturality ..)

@[simp]
lemma desc_app ⦃A⦄ (x : X A) (m : M.obj x) :
    (hf.desc a h).app x (f.app x m) = a.app x m :=
  descLinear_apply (p := f.appL x) (hf x) (a.appL x) (h x) _

@[reassoc (attr := simp)]
lemma comp_desc : f ≫ hf.desc a h = a :=
  hom_ext fun _ x m ↦ hf.desc_app a h x m

variable {p : M ⟶ P}

/-- Canonical comparison isomorphism between quotient modules with the same kernel. -/
noncomputable def compare (hf : Surjective f) (hp : Surjective p)
    (he : ∀ ⦃A⦄ (x : X A), LinearMap.ker (f.appL x) = LinearMap.ker (p.appL x)) :
    N ≅ P where
  hom := hf.desc p (fun _ x ↦ (he x).le)
  inv := hp.desc f (fun _ x ↦ (he x).ge)
  hom_inv_id := by
    have := hf.epi
    apply (cancel_epi f).mp
    simp
  inv_hom_id := by
    have := hp.epi
    apply (cancel_epi p).mp
    simp

variable (hp : Surjective p)
    (he : ∀ ⦃A⦄ (x : X A), LinearMap.ker (f.appL x) = LinearMap.ker (p.appL x))

@[reassoc (attr := simp)]
lemma comp_compare_hom : f ≫ (hf.compare hp he).hom = p :=
  hf.comp_desc ..

@[reassoc (attr := simp)]
lemma comp_compare_inv : p ≫ (hf.compare hp he).inv = f :=
  hp.comp_desc ..

end Surjective
end OAI.NumberTheory.Langlands.AG.QC
