module
public import OAI.NumberTheory.BSD.AG.Coh.VB
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Clean bundles and the positive coresolution hypothesis

Over a base ring:

* A vector bundle is **clean** if it is universally acyclic,
  its sections commute with base change and are finite projective.
* `CBC` is a hypothesis on the space (to deduce cohomology-and-base-change):
  every vector bundle embeds as a subbundle of a clean bundle.
* `FiberZero` is vanishing on geometric fibers in a given degree.

Elaboration tip: to use e.g. `h.acyclic_pull (c.comp d)` at an expected
bundle written as an iterated pull, use `(h.acyclic_pull (c.comp d) :)`
or otherwise suppress the expected type until the map has been inferred.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG
variable {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B}
  {X Y : Space} [Over A X] [Over B Y] {f : AG.Hom Y X}
  {E F : VB X} {L M : Line X} {n : ℕ}

namespace Hom.CartOver

theorem identity (A : Type) [CommRing A] (X : Space) [Over A X] :
    (Hom.id X).CartOver (RingHom.id A) :=
  cartOver_id.mpr ⟨isOver_id _ _,isIso_id _⟩

theorem lift_cart (c : f.CartOver σ)
    {C : Type} [CommRing C] {τ : B →+* C} {Z : Space} [Over C Z] {k : Hom Z X}
    (hk : k.CartOver (τ.comp σ)) : ∃ g, g.CartOver τ ∧ f.comp g = k := by
  obtain ⟨g,h,rfl⟩ := c.exists_overMap_lift hk.overMap
  exact ⟨_,of_comp hk c h,rfl⟩

theorem lift_iso (c : f.CartOver σ)
    {Z : Space} [Over B Z] {k : Hom Z X} (hk : k.CartOver σ) :
    ∃ g, g.IsOver B ∧ g.IsIso ∧ f.comp g = k := by
  obtain ⟨g,h,e⟩ := c.lift_cart (τ := RingHom.id B) hk
  have hh := cartOver_id.mp h
  exact ⟨g,hh.1,hh.2,e⟩

end Hom.CartOver

namespace VB

variable (A) in
structure Clean (E : VB X) : Prop extends StableSections A E where
  acyclic_pull {B : Type} [CommRing B] {σ : A →+* B} {Y : Space} [Over B Y] {f : AG.Hom Y X}
    (c : f.CartOver σ) : (E.pull f).Acyclic

variable (A) in
def FiberZero (E : VB X) (n : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] {σ : A →+* K}
    {Y : Space} [Over K Y] {f : AG.Hom Y X}, f.CartOver σ → Subsingleton ((E.pull f).H n)

theorem FiberZero.of_exists
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (σ : A →+* K),
      ∃ (Y : Space) (_ : Over K Y) (f : AG.Hom Y X),
        f.CartOver σ ∧ Subsingleton ((E.pull f).H n)) :
    E.FiberZero A n := by
  intro K _ _ τ Z _ k hk
  obtain ⟨Y,_,f,c,van⟩ := h K τ
  obtain ⟨g,_,hg,rfl⟩ := c.lift_iso hk
  exact ((E.pull f).Hpull_bijective hg n).2.subsingleton

theorem FiberZero.pull (h : E.FiberZero A n) (c : f.CartOver σ) :
    (E.pull f).FiberZero B n :=
  fun d ↦ (h (c.comp d) :)

namespace Clean

theorem acyclic (h : E.Clean A) : E.Acyclic :=
  (h.acyclic_pull (AG.Hom.CartOver.identity A X) :)

theorem pull (h : E.Clean A) (c : f.CartOver σ) : (E.pull f).Clean B where
  toStableSections := h.toStableSections.pull c
  acyclic_pull d := (h.acyclic_pull (c.comp d) :)

theorem fiberZero (h : E.Clean A) (i : ℕ) : E.FiberZero A (i+1) :=
  fun d ↦ h.acyclic_pull d i

theorem bc_H (h : E.Clean A) (c : f.CartOver σ) (n : ℕ) :
    BC (E.HpullBase c.overMap n) :=
  match n with
  | 0 => (bc_H_zero_iff ..).mpr (h.bc c)
  | i+1 => BC.of_subsingleton (h.acyclic i) (h.acyclic_pull c i)

theorem finite_H (h : E.Clean A) (n : ℕ) : Module.Finite A (E.H n) := by
  cases n with
  | zero => have := h.finite; exact .equiv (E.Hzero.symm.restrictScalars A)
  | succ i => have := h.acyclic i; infer_instance

theorem projective_H (h : E.Clean A) (n : ℕ) : Module.Projective A (E.H n) := by
  cases n with
  | zero => have := h.proj; exact .of_equiv (E.Hzero.symm.restrictScalars A)
  | succ i => have := h.acyclic i; infer_instance

theorem of_retract (i : E ⟶ᵥ F) (r : F ⟶ᵥ E) (e : r.comp i = E.id)
    (h : F.Clean A) : E.Clean A where
  toStableSections := h.toStableSections.of_retract i r e
  acyclic_pull c := (h.acyclic_pull c).of_retract (i.pull _) (r.pull _)
    (by rw [← Hom.comp_pull, e, Hom.id_pull])

theorem iso (h : E.Clean A) (e : E ≃ᵥ F) : F.Clean A :=
  of_retract _ _ e.hom_inv h

end Clean

section
variable {K : Type} [Field K] [Over K X]

theorem Clean.finiteCoh (h : E.Clean K) : E.FiniteCoh K :=
  h.acyclic.finiteCoh h.finite

theorem stableSections_field [QCS X] (hf : Module.Finite K E.Γ) : E.StableSections K :=
  ⟨hf,inferInstance,fun c ↦ E.bc_Γ_field c⟩

theorem Acyclic.clean_field [QCS X] (h : E.Acyclic) (hf : Module.Finite K E.Γ) : E.Clean K :=
  ⟨stableSections_field hf,fun c ↦ h.pull_field c⟩

end
end VB

/-- Enough clean coresolutions (to deduce cohomology and base change).
We will usually also assume `[QCS X]` separately. -/
def CBC (A : Type) [CommRing A] (X : Space) [Over A X] : Prop :=
  ∀ E : VB X, ∃ (F G : VB X) (u : E ⟶ᵥ F) (v : F ⟶ᵥ G), VB.SES u v ∧ F.Clean A

namespace Line

variable (A) in
def Clean (L : Line X) : Prop := L.vb.Clean A

variable (A) in
abbrev FiberZero (L : Line X) (n : ℕ) : Prop := L.vb.FiberZero A n

namespace Clean

theorem vb (h : L.Clean A) : L.vb.Clean A := h

theorem stableSections (h : L.Clean A) : L.StableSections A := h.vb.toStableSections

theorem mk (hs : L.StableSections A)
    (h : ∀ {B : Type} [CommRing B] {σ : A →+* B} {Y : Space} [Over B Y] {f : Hom Y X},
      f.CartOver σ → (L.pull f).Acyclic) :
    L.Clean A :=
  ⟨hs,h⟩

theorem finite (h : L.Clean A) : Module.Finite A L.Γ := h.stableSections.finite

theorem proj (h : L.Clean A) : Module.Projective A L.Γ := h.stableSections.proj

theorem bc (h : L.Clean A) (c : f.CartOver σ) : BC (L.ΓpullBase c.overMap) :=
  h.stableSections.bc c

theorem acyclic_pull (h : L.Clean A) (c : f.CartOver σ) : (L.pull f).Acyclic :=
  h.vb.acyclic_pull c

theorem acyclic (h : L.Clean A) : L.Acyclic := h.vb.acyclic

theorem pull (h : L.Clean A) (c : f.CartOver σ) : (L.pull f).Clean B :=
  h.vb.pull c

theorem fiberZero (h : L.Clean A) (i : ℕ) : L.FiberZero A (i+1) := h.vb.fiberZero i

theorem iso (h : L.Clean A) (e : L.Iso M) : M.Clean A := h.vb.iso e.vb

end Clean

variable {K : Type} [Field K] [Over K X]

theorem Clean.finiteCoh (h : L.Clean K) : L.FiniteCoh K :=
  h.vb.finiteCoh

theorem stableSections_field [QCS X] (hf : Module.Finite K L.Γ) : L.StableSections K :=
  StableSections.mk hf inferInstance (fun c ↦ L.bc_Γ_field c)

theorem Acyclic.clean_field [QCS X] (h : L.Acyclic) (hf : Module.Finite K L.Γ) : L.Clean K :=
  Clean.mk (stableSections_field hf) (fun c ↦ h.pull_field c)

end Line
end OAI.NumberTheory.BSD.AG
