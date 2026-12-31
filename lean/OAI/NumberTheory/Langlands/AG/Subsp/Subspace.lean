module

public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# Subfunctors
-/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}

/-- A subfunctor of a space as a predicate on points, monotone w.r.t.
extension of scalars. `S.space` is the corresponding space, `S.ι : S.space ⟶ X`
the inclusion. -/
structure Subsp (X : Space k) where
  /-- Membership -/
  mem {A} : X A → Prop
  map {A B} (φ : A ⟶ B) {x} : mem x → mem (X.map φ x)

namespace Subsp

@[ext]
lemma ext {S T : Subsp X} (h : ∀ A (x : X A), S.mem x ↔ T.mem x) : S = T := by
  obtain ⟨S, _⟩ := S
  obtain ⟨T, _⟩ := T
  cases show @S = @T from funext fun A => funext fun x => propext (h A x)
  rfl

instance : PartialOrder (Subsp X) where
  le S T := ∀ ⦃A⦄ ⦃x : X A⦄, S.mem x → T.mem x
  le_refl _ _ _ := id
  le_trans _ _ _ f g _ _ h := g (f h)
  le_antisymm _ _ f g := ext fun _ _ => ⟨fun h => f h, fun h => g h⟩

/-- Subspace -/
@[simps obj map]
def space (S : Subsp X) : Space k where
  obj A := {x : X A // S.mem x}
  map φ x := ⟨X.map φ x.val, S.map φ x.property⟩
  map_id _ := by simp
  map_comp _ _ _ := by simp


/-- Inclusion -/
@[simps]
def ι (S : Subsp X) : S.space ⟶ X where
  app x := x.val
  naturality _ _ := rfl

instance (S : Subsp X) : Mono S.ι :=
  (Space.mono_iff_injective _).mpr fun _ => Subtype.val_injective

set_option backward.isDefEq.respectTransparency.types false in
/-- Map into a subspace -/
@[simps app]
def lift (S : Subsp Y) (f : X ⟶ Y) (h : ∀ {A} (x : X A), S.mem (f.app x)) :
    X ⟶ S.space where
  app x := ⟨f.app x, h x⟩
  naturality _ _ := by simp

@[simp] lemma lift_ι (S : Subsp Y) (f : X ⟶ Y) (h) :
    S.lift f h ≫ S.ι = f := rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Map on subspaces -/
@[simps app]
def restrict (S : Subsp X) (T : Subsp Y) (f : X ⟶ Y)
    (h : ∀ {A} {x : X A}, S.mem x → T.mem (f.app x)) :
    S.space ⟶ T.space where
  app x := ⟨f.app x.val, h x.property⟩
  naturality _ _ := by simp

@[simp] lemma restrict_ι (S : Subsp X) (T : Subsp Y) (f : X ⟶ Y) (h) :
    S.restrict T f h ≫ T.ι = S.ι ≫ f := rfl

/-- Preimage subspace -/
@[simps]
def preimage (S : Subsp Y) (f : X ⟶ Y) : Subsp X where
  mem x := S.mem (f.app x)
  map φ _ h := by
    rw [f.naturality]
    exact S.map φ h


set_option backward.isDefEq.respectTransparency.types false in
/-- Canonical morphism from preimage -/
@[simps app]
def preimageMap (S : Subsp Y) (f : X ⟶ Y) :
    (S.preimage f).space ⟶ S.space where
  app x := ⟨f.app x.val, x.property⟩
  naturality _ _ := by simp

lemma isPullback_preimage (S : Subsp Y) (f : X ⟶ Y) :
    IsPullback (S.preimage f).ι (S.preimageMap f) f S.ι := by
  refine .mk' rfl (fun _ _ _ e _ => (cancel_mono _).mp e) ?_
  intro _ a b h
  refine ⟨(S.preimage f).lift a (fun x => ?_), rfl, (cancel_mono S.ι).mp h⟩
  change S.mem ((a ≫ f).app x)
  rw [h]
  exact (b.app x).property

/-- Pointwise image subspace -/
@[simps]
def range (f : X ⟶ Y) : Subsp Y where
  mem y := ∃ x, f.app x = y
  map φ _ h := by
    obtain ⟨x, rfl⟩ := h
    exact ⟨_, f.naturality φ x⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Canonical morphism to range -/
@[simps app]
def toRange (f : X ⟶ Y) : X ⟶ (range f).space where
  app x := ⟨f.app x, x, rfl⟩
  naturality _ _ := by simp

@[simp] lemma toRange_ι (f : X ⟶ Y) : toRange f ≫ (range f).ι = f := rfl


instance (f : X ⟶ Y) [h : Mono f] : IsIso (toRange f) := by
  rw [Space.mono_iff_injective] at h
  rw [Space.isIso_iff_bijective]
  intro A
  refine ⟨fun x y e => h A (congrArg Subtype.val e), ?_⟩
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

@[simp] lemma range_ι (S : Subsp X) : range S.ι = S := by
  ext A x
  exact ⟨by rintro ⟨y,rfl⟩; exact y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

end Subsp
end OAI.NumberTheory.Langlands.AG
