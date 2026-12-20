module

public import OAI.NumberTheory.BSD.C04.Slot.Defs
public import OAI.NumberTheory.BSD.C03.Ops

/-!
# Reduction of products

The `AddFun` biproduct comparisons specialized to reduction of
bundle products. For slots and more generally. Includes
`drop_piMap`, `drop_prodMap`.
-/

public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC

variable {A : AC}

namespace BarePlace

variable (v : A.BarePlace) (t : ℝ)
variable {K : A.Bundle}

section Pi
variable {ι : Type} [Finite ι] (B : ι → A.Bundle)

@[expose] def RPiIso : v.R t (Bundle.pi B) ≅ₒ A.C.pi (fun i => v.R t (B i)) :=
  (v.red t).piIso (fun i => (B i).obj)

theorem RPiIso_hom :
    (v.RPiIso t B).hom = .pi (fun i => (Bundle.eval B i).red v t) := rfl

theorem RPiIso_apply (x) (i) :
    (v.RPiIso t B).hom x i = (Bundle.eval B i).red v t x := rfl

theorem RPiIso_proj (x : (Bundle.pi B).obj) (i) :
    (v.RPiIso t B).hom (v.proj t _ x) i = v.proj t _ (x i) := rfl

theorem RPiIso_pi (f : ∀ i, K ⟶ᵦ B i) :
    (v.RPiIso t B).hom ∘ₒ (Bundle.Hom.pi f).red v t =
      .pi (fun i => (f i).red v t) := by
  ext x
  obtain ⟨y, rfl⟩ := v.proj_surjective _ _ x
  rfl

theorem RPiIso_shorter {s t : ℝ} (h : s ≤ t) :
    (v.RPiIso s B).hom ∘ₒ v.shorter h _ =
      Hom.piMap (fun i => v.shorter h (B i).obj) ∘ₒ (v.RPiIso t B).hom := by
  ext x
  obtain ⟨y, rfl⟩ := v.proj_surjective _ _ x
  rfl

variable {B}

theorem RPiIso_piMap {D : ι → A.Bundle} (f : ∀ i, B i ⟶ᵦ D i) :
    (v.RPiIso t D).hom ∘ₒ (Bundle.Hom.piMap f).red v t =
      Hom.piMap (fun i => (f i).red v t) ∘ₒ (v.RPiIso t B).hom := by
  ext x
  obtain ⟨y, rfl⟩ := v.proj_surjective _ _ x
  rfl

theorem red_pi_injective (f : ∀ i, K ⟶ᵦ B i) :
    Injective ((Bundle.Hom.pi f).red v t) ↔ Injective (Hom.pi (fun i => (f i).red v t)) := by
  rw [← v.RPiIso_pi]
  exact (Injective.of_comp_iff (v.RPiIso t B).injective _).symm

theorem red_pi_surjective (f : ∀ i, K ⟶ᵦ B i) :
    Surjective ((Bundle.Hom.pi f).red v t) ↔ Surjective (Hom.pi (fun i => (f i).red v t)) := by
  rw [← v.RPiIso_pi]
  exact (Surjective.of_comp_iff' (v.RPiIso t B).bijective _).symm

theorem red_pi_bijective (f : ∀ i, K ⟶ᵦ B i) :
    Bijective ((Bundle.Hom.pi f).red v t) ↔ Bijective (Hom.pi (fun i => (f i).red v t)) := by
  rw [← v.RPiIso_pi]
  exact (Bijective.of_comp_iff' (v.RPiIso t B).bijective _).symm

theorem ker_red_piMap {D : ι → A.Bundle} (f : ∀ i, B i ⟶ᵦ D i) :
    ((Bundle.Hom.piMap f).red v t).ker =
      (v.RPiIso t B).hom.comap (Cut.pi fun i => ((f i).red v t).ker) := by
  ext x
  let e := v.RPiIso t D
  rw [Hom.mem_ker, Hom.mem_comap, Cut.mem_pi, ← e.bijective.1.eq_iff, map_zero,
    ← Hom.comp_apply, v.RPiIso_piMap, Hom.comp_apply]
  exact funext_iff

theorem red_piMap_zero {D : ι → A.Bundle} (f : ∀ i, B i ⟶ᵦ D i)
    (h : ∀ i, (f i).red v t = 0) :
    (Bundle.Hom.piMap f).red v t = 0 := by
  ext x
  apply (v.RPiIso t D).bijective.1
  rw [Hom.zero_apply, map_zero, ← Hom.comp_apply, v.RPiIso_piMap, Hom.comp_apply]
  funext i
  rw [Hom.piMap_apply, h]
  rfl

end Pi

section Prod
variable (B D : A.Bundle)

@[expose] def RProdIso : v.R t (B ×ᵦ D) ≅ₒ (v.R t B ×ₒ v.R t D) :=
  (v.red t).prodIso B.obj D.obj

theorem RProdIso_hom :
    (v.RProdIso t B D).hom = ((B.fst D).red v t).prod ((B.snd D).red v t) := rfl

theorem RProdIso_apply (x) :
    (v.RProdIso t B D).hom x = ((B.fst D).red v t x, (B.snd D).red v t x) := rfl

theorem RProdIso_proj (x : (B ×ᵦ D).obj) :
    (v.RProdIso t B D).hom (v.proj t _ x) = (v.proj t _ x.1, v.proj t _ x.2) := rfl

theorem RProdIso_shorter {s t : ℝ} (h : s ≤ t) :
    (v.RProdIso s B D).hom ∘ₒ v.shorter h _ =
      ((v.shorter h B.obj).prodMap (v.shorter h D.obj)) ∘ₒ (v.RProdIso t B D).hom := by
  apply Hom.ext
  intro x
  obtain ⟨y, rfl⟩ := v.proj_surjective _ _ x
  rfl

variable {B D} {B' D' : A.Bundle}

theorem RProdIso_prod (f : K ⟶ᵦ B) (g : K ⟶ᵦ D) :
    (v.RProdIso t B D).hom ∘ₒ (f.prod g).red v t =
      (f.red v t).prod (g.red v t) := by
  apply Hom.ext
  intro x
  obtain ⟨y, rfl⟩ := v.proj_surjective _ _ x
  rfl

theorem red_prod_injective (f : K ⟶ᵦ B) (g : K ⟶ᵦ D) :
    Injective ((f.prod g).red v t) ↔ Injective ((f.red v t).prod (g.red v t)) := by
  rw [← v.RProdIso_prod]
  exact (Injective.of_comp_iff (v.RProdIso t B D).injective _).symm

theorem red_prod_surjective (f : K ⟶ᵦ B) (g : K ⟶ᵦ D) :
    Surjective ((f.prod g).red v t) ↔ Surjective ((f.red v t).prod (g.red v t)) := by
  rw [← v.RProdIso_prod]
  exact (Surjective.of_comp_iff' (v.RProdIso t B D).bijective _).symm

theorem red_prod_bijective (f : K ⟶ᵦ B) (g : K ⟶ᵦ D) :
    Bijective ((f.prod g).red v t) ↔ Bijective ((f.red v t).prod (g.red v t)) := by
  rw [← v.RProdIso_prod]
  exact (Bijective.of_comp_iff' (v.RProdIso t B D).bijective _).symm

theorem RProdIso_prodMap (f : B ⟶ᵦ B') (g : D ⟶ᵦ D') :
    (v.RProdIso t B' D').hom ∘ₒ (f.prodMap g).red v t =
      (f.red v t).prodMap (g.red v t) ∘ₒ (v.RProdIso t B D).hom := by
  apply Hom.ext
  intro x
  obtain ⟨y, rfl⟩ := v.proj_surjective _ _ x
  rfl

theorem ker_red_prodMap (f : B ⟶ᵦ B') (g : D ⟶ᵦ D') :
    ((f.prodMap g).red v t).ker =
      (v.RProdIso t B D).hom.comap ((f.red v t).ker.prod (g.red v t).ker) := by
  ext x
  let e := v.RProdIso t B' D'
  rw [Hom.mem_ker, Hom.mem_comap, Cut.mem_prod, ← e.bijective.1.eq_iff, map_zero,
    ← Hom.comp_apply, v.RProdIso_prodMap, Hom.comp_apply]
  exact Prod.ext_iff

theorem red_prodMap_zero (f : B ⟶ᵦ B') (g : D ⟶ᵦ D')
    (hf : f.red v t = 0) (hg : g.red v t = 0) :
    (f.prodMap g).red v t = 0 := by
  ext x
  apply (v.RProdIso t B' D').bijective.1
  rw [Hom.zero_apply, map_zero, ← Hom.comp_apply, v.RProdIso_prodMap, hf, hg]
  rfl

end Prod
end BarePlace

namespace Bundle.Hom

theorem drop_piMap {ι : Type} [Fintype ι] {B D : ι → A.Bundle}
    (f : ∀ i, B i ⟶ᵦ D i) (v : A.BarePlace) (t : ℝ) :
    (piMap f).drop v t = ∑ i, (f i).drop v t := by
  unfold drop
  rw [v.ker_red_piMap, A.dlen_iso_comap, A.dlen_pi]

theorem drop_prodMap {B D B' D' : A.Bundle}
    (f : B ⟶ᵦ B') (g : D ⟶ᵦ D') (v : A.BarePlace) (t : ℝ) :
    (f.prodMap g).drop v t = f.drop v t + g.drop v t := by
  unfold drop
  rw [v.ker_red_prodMap, A.dlen_iso_comap, A.dlen_prod]

end Bundle.Hom
end OAI.NumberTheory.BSD.AC
