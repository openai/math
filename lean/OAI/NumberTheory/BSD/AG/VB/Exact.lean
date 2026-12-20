module
public import OAI.NumberTheory.BSD.AG.VB.Basic

/-!
# Fiberwise exactness: formal lemmas

`LinSES` is the corresponding notion for a pair of linear maps.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.AG

variable {R : Type*} [CommRing R]
  {A B C A' B' C' : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
  [Module R A] [Module R B] [Module R C]
  [Module R A'] [Module R B'] [Module R C']

structure LinSES (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop where
  inj : Function.Injective f
  exact : Function.Exact f g
  surj : Function.Surjective g

namespace LinSES

variable {f : A →ₗ[R] B} {g : B →ₗ[R] C} {f' : A' →ₗ[R] B'} {g' : B' →ₗ[R] C'}

theorem comp_zero (h : LinSES f g) : g.comp f = 0 := h.exact.linearMap_comp_eq_zero

section ladder
variable {i : A →ₗ[R] A'} {j : B →ₗ[R] B'} {k : C →ₗ[R] C'}

theorem ladder (h : LinSES f g)
    (hij : ∀ a, f' (i a) = j (f a)) (hjk : ∀ b, g' (j b) = k (g b))
    (hi : Function.Bijective i) (hj : Function.Bijective j) (hk : Function.Bijective k) :
    LinSES f' g' := by
  constructor
  · intro a a' ha
    obtain ⟨x, rfl⟩ := hi.2 a
    obtain ⟨y, rfl⟩ := hi.2 a'
    rw [hij, hij] at ha
    rw [h.inj (hj.1 ha)]
  · exact (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _ i j k
      (LinearMap.ext hij) (LinearMap.ext hjk) hi.2 hj hk.1).mp h.exact
  · intro c
    obtain ⟨c, rfl⟩ := hk.2 c
    obtain ⟨b, rfl⟩ := h.surj c
    exact ⟨j b, hjk b⟩

theorem transfer (h : LinSES f g)
    (i : A ≃ₗ[R] A') (j : B ≃ₗ[R] B') (k : C ≃ₗ[R] C')
    (hij : ∀ a, f' (i a) = j (f a)) (hjk : ∀ b, g' (j b) = k (g b)) :
    LinSES f' g' :=
  h.ladder (i := i.toLinearMap) (j := j.toLinearMap) (k := k.toLinearMap)
    hij hjk i.bijective j.bijective k.bijective

variable (h : LinSES f g) (h' : LinSES f' g')
  (hij : ∀ a, f' (i a) = j (f a)) (hjk : ∀ b, g' (j b) = k (g b))
include h h' hij hjk

theorem inj_middle (hi : Function.Injective i) (hk : Function.Injective k) :
    Function.Injective j := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨a, rfl⟩ := (h.exact b).mp (hk (by rw [← hjk, hb, map_zero, map_zero]))
  have : a = 0 := hi (h'.inj (by rw [hij, hb, map_zero, map_zero]))
  rw [this, map_zero]

theorem surj_middle (hi : Function.Surjective i) (hk : Function.Surjective k) :
    Function.Surjective j := by
  intro b'
  obtain ⟨c, hc⟩ := hk (g' b')
  obtain ⟨b, rfl⟩ := h.surj c
  obtain ⟨a', ha⟩ := (h'.exact (b' - j b)).mp (by rw [map_sub, hjk, hc, sub_self])
  obtain ⟨a, rfl⟩ := hi a'
  exact ⟨f a + b, by rw [map_add, ← hij, ha, sub_add_cancel]⟩

theorem bij_middle (hi : Function.Bijective i) (hk : Function.Bijective k) :
    Function.Bijective j :=
  ⟨h.inj_middle h' hij hjk hi.1 hk.1, h.surj_middle h' hij hjk hi.2 hk.2⟩
end ladder

end LinSES

namespace VB
variable {X Y : Space} {E F G H : VB X} {p : Point X}
variable {f : E ⟶ᵥ F} {g : F ⟶ᵥ G}

namespace Hom

theorem ext_apply {f f' : E ⟶ᵥ F} (h : ∀ p v, f.fiber p v = f'.fiber p v) : f = f' :=
  ext fun p => LinearMap.ext (h p)

theorem Bij.inj (h : f.Bij) : f.Inj := fun p => (h p).injective
theorem Bij.surj (h : f.Bij) : f.Surj := fun p => (h p).surjective
theorem bij_iff : f.Bij ↔ f.Inj ∧ f.Surj :=
  ⟨fun h => ⟨h.inj, h.surj⟩, fun h p => ⟨h.1 p, h.2 p⟩⟩

theorem Inj.comp (hg : g.Inj) (hf : f.Inj) : (g.comp f).Inj :=
  fun p => (hg p).comp (hf p)

theorem Surj.comp (hg : g.Surj) (hf : f.Surj) : (g.comp f).Surj :=
  fun p => (hg p).comp (hf p)

theorem Bij.comp (hg : g.Bij) (hf : f.Bij) : (g.comp f).Bij :=
  fun p => (hg p).comp (hf p)

theorem Inj.of_comp (h : (g.comp f).Inj) : f.Inj := fun p => Function.Injective.of_comp (h p)
theorem Surj.of_comp (h : (g.comp f).Surj) : g.Surj := fun p => Function.Surjective.of_comp (h p)

theorem Inj.pull (h : f.Inj) (k : AG.Hom Y X) : (f.pull k).Inj := fun p => h (k.point p)
theorem Surj.pull (h : f.Surj) (k : AG.Hom Y X) : (f.pull k).Surj := fun p => h (k.point p)
theorem Bij.pull (h : f.Bij) (k : AG.Hom Y X) : (f.pull k).Bij := fun p => h (k.point p)

theorem Exact.pull (h : f.Exact g) (k : AG.Hom Y X) :
    (f.pull k).Exact (g.pull k) := fun p => h (k.point p)

theorem Exact.comp_zero (h : f.Exact g) : g.comp f = 0 :=
  ext fun p => (h p).linearMap_comp_eq_zero

theorem Inj.cancel (h : g.Inj) {f' : E ⟶ᵥ F} (he : g.comp f = g.comp f') : f = f' :=
  ext fun p => LinearMap.ext fun v => h p (congrArg (fun m => m.fiber p v) he)

theorem Surj.cancel (h : f.Surj) {g' : F ⟶ᵥ G} (he : g.comp f = g'.comp f) : g = g' :=
  ext fun p => LinearMap.ext fun v => by
    obtain ⟨w, rfl⟩ := h p v
    exact congrArg (fun m => m.fiber p w) he

end Hom

@[simp] theorem bij_id (E : VB X) : E.id.Bij := (Iso.refl E).bij
@[simp] theorem inj_id (E : VB X) : E.id.Inj := E.bij_id.inj
@[simp] theorem surj_id (E : VB X) : E.id.Surj := E.bij_id.surj

theorem Hom.inj_of_leftInverse (r : F ⟶ᵥ E) (h : r.comp f = E.id) : f.Inj :=
  Hom.Inj.of_comp (g := r) (by rw [h]; exact E.inj_id)

theorem Hom.surj_of_rightInverse (s : F ⟶ᵥ E) (h : f.comp s = F.id) : f.Surj :=
  Hom.Surj.of_comp (f := s) (by rw [h]; exact F.surj_id)

theorem SES.fiber (h : SES f g) (p : Point X) : LinSES (f.fiber p) (g.fiber p) :=
  ⟨h.inj p, h.exact p, h.surj p⟩

theorem ses_iff : SES f g ↔ ∀ p, LinSES (f.fiber p) (g.fiber p) :=
  ⟨SES.fiber, fun h => ⟨fun p => (h p).inj, fun p => (h p).exact, fun p => (h p).surj⟩⟩

namespace SES

theorem comp_zero (h : SES f g) : g.comp f = 0 := h.exact.comp_zero

variable {E' F' G' : VB X} {f' : E' ⟶ᵥ F'} {g' : F' ⟶ᵥ G'}
  {i : E ⟶ᵥ E'} {j : F ⟶ᵥ F'} {k : G ⟶ᵥ G'}

theorem ladder (h : SES f g)
    (hij : f'.comp i = j.comp f) (hjk : g'.comp j = k.comp g)
    (hi : i.Bij) (hj : j.Bij) (hk : k.Bij) : SES f' g' :=
  ses_iff.mpr fun p => (h.fiber p).ladder
    (fun v => congrArg (fun m => m.fiber p v) hij)
    (fun v => congrArg (fun m => m.fiber p v) hjk)
    (hi p) (hj p) (hk p)

theorem transfer (h : SES f g) (i : E ≃ᵥ E') (j : F ≃ᵥ F') (k : G ≃ᵥ G')
    (hij : f'.comp i.hom = j.hom.comp f) (hjk : g'.comp j.hom = k.hom.comp g) :
    SES f' g' :=
  h.ladder hij hjk i.bij j.bij k.bij

variable (h : SES f g) (h' : SES f' g')
  (hij : f'.comp i = j.comp f) (hjk : g'.comp j = k.comp g)
include h h' hij hjk

theorem inj_middle (hi : i.Inj) (hk : k.Inj) : j.Inj :=
  fun p => (h.fiber p).inj_middle (h'.fiber p)
    (fun v => congrArg (fun m => m.fiber p v) hij)
    (fun v => congrArg (fun m => m.fiber p v) hjk)
    (hi p) (hk p)

theorem surj_middle (hi : i.Surj) (hk : k.Surj) : j.Surj :=
  fun p => (h.fiber p).surj_middle (h'.fiber p)
    (fun v => congrArg (fun m => m.fiber p v) hij)
    (fun v => congrArg (fun m => m.fiber p v) hjk)
    (hi p) (hk p)

theorem bij_middle (hi : i.Bij) (hk : k.Bij) : j.Bij :=
  fun p => (h.fiber p).bij_middle (h'.fiber p)
    (fun v => congrArg (fun m => m.fiber p v) hij)
    (fun v => congrArg (fun m => m.fiber p v) hjk)
    (hi p) (hk p)

end SES

/-! ## Zero bundle -/

/-- Vanishing of all fibers. -/
def IsZero (E : VB X) : Prop := ∀ p, Subsingleton (E.Fiber p)

theorem IsZero.of_isEmpty [IsEmpty E.ι] : IsZero E :=
  fun _ => inferInstance

theorem IsZero.to (h : E.IsZero) (f : E ⟶ᵥ F) : f = 0 :=
  Hom.ext fun p => LinearMap.ext fun v => by
    rw [(h p).allEq v 0, map_zero, map_zero]

theorem IsZero.from_ (h : F.IsZero) (f : E ⟶ᵥ F) : f = 0 :=
  Hom.ext fun p => LinearMap.ext fun _ => (h p).allEq _ _

theorem isZero_iff : E.IsZero ↔ E.id = 0 :=
  ⟨fun h => h.to _, fun h p => ⟨fun v w => by
    change E.id.fiber p v = E.id.fiber p w
    rw [h]; rfl⟩⟩

theorem IsZero.inj (h : E.IsZero) (f : E ⟶ᵥ F) : f.Inj :=
  fun p _ _ _ => (h p).allEq _ _

theorem IsZero.surj (h : F.IsZero) (f : E ⟶ᵥ F) : f.Surj :=
  fun p _ => ⟨0, (h p).allEq _ _⟩

@[simp] theorem Hom.zero_exact_iff : (0 : E ⟶ᵥ F).Exact g ↔ g.Inj :=
  forall_congr' fun _ => LinearMap.exact_zero_iff_injective _ _

@[simp] theorem Hom.exact_zero_iff : f.Exact (0 : F ⟶ᵥ G) ↔ f.Surj :=
  forall_congr' fun _ => LinearMap.exact_zero_iff_surjective _ _

theorem IsZero.left_iff (h : E.IsZero) : SES f g ↔ g.Bij := by
  rw [h.to f, Hom.bij_iff]
  exact ⟨fun k => ⟨Hom.zero_exact_iff.mp k.exact, k.surj⟩,
    fun k => ⟨h.inj _, Hom.zero_exact_iff.mpr k.1, k.2⟩⟩

theorem IsZero.right_iff (h : G.IsZero) : SES f g ↔ f.Bij := by
  rw [h.from_ g, Hom.bij_iff]
  exact ⟨fun k => ⟨k.inj, Hom.exact_zero_iff.mp k.exact⟩,
    fun k => ⟨k.1, Hom.exact_zero_iff.mpr k.2, h.surj _⟩⟩

noncomputable abbrev zero (X : Space) : VB X := triv X Empty

theorem isZero_zero (X : Space) : (zero X).IsZero :=
  @IsZero.of_isEmpty _ _ (inferInstanceAs (IsEmpty Empty))

end VB
end OAI.NumberTheory.BSD.AG
