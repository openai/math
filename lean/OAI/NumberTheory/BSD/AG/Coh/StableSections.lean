module

public import OAI.NumberTheory.BSD.AG.Coh.BC
public import OAI.NumberTheory.BSD.AG.Space.Over
public import OAI.NumberTheory.BSD.AG.VB.Triv
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Stable sections

Packages finiteness, projectivity, and arbitrary base change of
sections, over a base ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

variable {A B : Type} [CommRing A] [CommRing B] {X Y : Space} [Over A X] [Over B Y]
  {σ : A →+* B} {f : AG.Hom Y X}

namespace VB

variable {E F : VB X}

@[implicit_reducible] def ΓpullBase (E : VB X) (hf : f.OverMap σ) :
    E.Γ →ₛₗ[σ] (E.pull f).Γ where
  toFun := E.Γpull f
  map_add' _ _ := rfl
  map_smul' a s := by
    simpa only [hf a] using! (E.Γpull f).map_smulₛₗ (algebraMap A (O X) a) s

@[simp] theorem ΓpullBase_apply (hf : f.OverMap σ) (s : E.Γ) :
    E.ΓpullBase hf s = E.Γpull f s := rfl

variable (A) in
@[implicit_reducible] def Hom.Γbase (u : E ⟶ᵥ F) : E.Γ →ₗ[A] F.Γ :=
  u.Γ.restrictScalars A

variable (A) in
@[simp] theorem Hom.Γbase_apply (u : E ⟶ᵥ F) (s : E.Γ) : u.Γbase A s = u.Γ s := rfl

variable (A) in
/-- The sections are finite projective and commute with all base changes. -/
structure StableSections (E : VB X) : Prop where
  finite : Module.Finite A E.Γ
  proj : Module.Projective A E.Γ
  bc {B : Type} [CommRing B] {σ : A →+* B} {Y : Space} [Over B Y] {f : AG.Hom Y X}
    (c : f.CartOver σ) : BC (E.ΓpullBase c.overMap)

namespace StableSections

theorem pull (h : E.StableSections A) (c : f.CartOver σ) : (E.pull f).StableSections B where
  finite := (h.bc c).finite h.finite
  proj := (h.bc c).projective h.proj
  bc d := ((h.bc c).comp_iff_of _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)).mp (h.bc (c.comp d))

theorem of_retract (i : E ⟶ᵥ F) (r : F ⟶ᵥ E) (e : r.comp i = E.id)
    (h : F.StableSections A) : E.StableSections A := by
  have he : (r.Γbase A).comp (i.Γbase A) = LinearMap.id :=
    congrArg (fun m => LinearMap.restrictScalars A m)
      (show r.Γ.comp i.Γ = .id by rw [← Hom.comp_Γ, e, Hom.id_Γ])
  have := h.finite
  have := h.proj
  refine ⟨.of_surjective (r.Γbase A) (fun x ↦ ⟨_,LinearMap.congr_fun he x⟩),
    .of_split _ _ he, ?_⟩
  intro B _ σ Y _ f c
  refine (h.bc c).retract (i.Γbase A) (r.Γbase A) ((i.pull f).Γbase B) ((r.pull f).Γbase B)
    (LinearMap.congr_fun he) ?_ (i.Γpull_Γ f) (r.Γpull_Γ f)
  have hh : (r.pull f).Γ.comp (i.pull f).Γ = .id := by
    rw [← Hom.comp_Γ, ← Hom.comp_pull, e, Hom.id_pull, Hom.id_Γ]
  exact LinearMap.congr_fun hh

theorem iso (h : E.StableSections A) (e : E ≃ᵥ F) : F.StableSections A :=
  of_retract _ _ e.hom_inv h

end StableSections
end VB

namespace Line
variable {L M : Line X}

@[implicit_reducible] def ΓpullBase (L : Line X) (hf : f.OverMap σ) :
    L.Γ →ₛₗ[σ] (L.pull f).Γ where
  toFun := L.Γpull f
  map_add' _ _ := rfl
  map_smul' a s := by
    simpa only [hf a] using! (L.Γpull f).map_smulₛₗ (algebraMap A (O X) a) s

@[simp] theorem ΓpullBase_apply (hf : f.OverMap σ) (s : L.Γ) :
    L.ΓpullBase hf s = L.Γpull f s := rfl

theorem bc_vb_iff (L : Line X) (hf : f.OverMap σ) :
    BC (L.vb.ΓpullBase hf) ↔ BC (L.ΓpullBase hf) :=
  BC.transfer_iff (L.ΓEquiv.restrictScalars A) ((L.pull f).ΓEquiv.restrictScalars B).toLinearMap
    L.ΓEquiv.bijective (L.pull f).ΓEquiv.bijective (fun _ ↦ rfl)

variable (A) in
def StableSections (L : Line X) : Prop := L.vb.StableSections A

namespace StableSections

theorem vb (h : L.StableSections A) : L.vb.StableSections A := h

theorem finite (h : L.StableSections A) : Module.Finite A L.Γ :=
  have := h.vb.finite
  .equiv (L.ΓEquiv.restrictScalars A)

theorem proj (h : L.StableSections A) : Module.Projective A L.Γ :=
  have := h.vb.proj
  .of_equiv (L.ΓEquiv.restrictScalars A)

theorem bc (h : L.StableSections A) (c : f.CartOver σ) : BC (L.ΓpullBase c.overMap) :=
  (bc_vb_iff ..).mp (h.vb.bc c)

theorem mk (hf : Module.Finite A L.Γ) (hp : Module.Projective A L.Γ)
    (h : ∀ {B : Type} [CommRing B] {σ : A →+* B} {Y : Space} [Over B Y] {f : Hom Y X}
      (c : f.CartOver σ), BC (L.ΓpullBase c.overMap)) : L.StableSections A :=
  ⟨.equiv (L.ΓEquiv.symm.restrictScalars A), .of_equiv (L.ΓEquiv.symm.restrictScalars A),
    fun c ↦ (bc_vb_iff ..).mpr (h c)⟩

theorem iso (h : L.StableSections A) (e : L.Iso M) : M.StableSections A :=
  h.vb.iso e.vb

theorem pull (h : L.StableSections A) (c : f.CartOver σ) : (L.pull f).StableSections B :=
  h.vb.pull c

end StableSections
end Line
end OAI.NumberTheory.BSD.AG
