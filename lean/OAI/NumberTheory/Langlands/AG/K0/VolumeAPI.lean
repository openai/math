module

public import OAI.NumberTheory.Langlands.AG.K0.API

/-!
# Relative volumes in K₀

Suppose `P` is a Serre class in an abelian category. Think "objects of smaller
support dimension". A morphism with kernel and cokernel in P (`IsSmall`) carries
an index in `K0 P`, the class of the cokernel minus the class of the kernel.

Given two morphisms f,g into a common object, we say commensurable when both
projections from their pullback are small. Then there is a relative volume
`vol P f g` in `K0 P`, satisfying the cocycle condition. When g factors through f
by an injection i, the volume is the class of the cokernel of i.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace OAI.NumberTheory.Langlands.AG.K0

universe v u

variable {C : Type u} [Category.{v} C] (P : C → Prop) {A X Y : C}

section

variable [HasZeroMorphisms C]

open Classical in
/-- Index (class of cokernel minus class of kernel). Use for small morphisms
in an abelian category. Totalized for convenience. -/
def index (f : X ⟶ Y) : K0 P :=
  if _ : HasKernels C then
    if _ : HasCokernels C then cl P (cokernel f) - cl P (kernel f)
    else 0
  else 0

open Classical in
/-- Relative volume. Use for commensurable morphisms in an abelian category. -/
def vol (f : X ⟶ A) (g : Y ⟶ A) : K0 P :=
  if _ : HasPullbacks C then index P (pullback.fst f g) - index P (pullback.snd f g)
  else 0

end

variable [Abelian C]

lemma index_eq (f : X ⟶ Y) : index P f = cl P (cokernel f) - cl P (kernel f) := by
  rw [index, dite_eq_left (inferInstance : HasKernels C), dite_eq_left (inferInstance : HasCokernels C)]

lemma vol_eq (f : X ⟶ A) (g : Y ⟶ A) :
    vol P f g = index P (pullback.fst f g) - index P (pullback.snd f g) :=
  dite_eq_left (inferInstance : HasPullbacks C)

/-- Morphism with kernel and cokernel in P. -/
structure IsSmall (f : X ⟶ Y) : Prop where
  ker : P (kernel f)
  coker : P (cokernel f)

/-- Commensurability. -/
structure Commens (f : X ⟶ A) (g : Y ⟶ A) : Prop where
  fst : IsSmall P (pullback.fst f g)
  snd : IsSmall P (pullback.snd f g)

variable {P} in
lemma IsSmall.of_iso (hp : Serre P) (f : X ⟶ Y) [IsIso f] : IsSmall P f :=
  ⟨hp.zero (isZero_kernel_of_mono f), hp.zero (isZero_cokernel_of_epi f)⟩

variable {P} in
lemma IsSmall.of_mem (hp : SQ P) (f : X ⟶ Y) (hx : P X) (hy : P Y) : IsSmall P f :=
  ⟨hp.mono (kernel.ι f) inferInstance hx, hp.epi (cokernel.π f) inferInstance hy⟩

lemma index_mono (f : X ⟶ Y) [Mono f] : index P f = cl P (cokernel f) := by
  rw [index_eq, cl_of_isZero P (isZero_kernel_of_mono f), sub_zero]

lemma index_epi (f : X ⟶ Y) [Epi f] : index P f = -cl P (kernel f) := by
  rw [index_eq, cl_of_isZero P (isZero_cokernel_of_epi f), zero_sub]

lemma index_iso (f : X ⟶ Y) [IsIso f] : index P f = 0 := by
  rw [index_mono, cl_of_isZero P (isZero_cokernel_of_epi f)]

/-- Volume identities for a Serre class. -/
structure VolumeLaws : Prop where
  serre : Serre P
  small_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    IsSmall P f → IsSmall P g → IsSmall P (f ≫ g)
  index_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    IsSmall P f → IsSmall P g → index P (f ≫ g) = index P f + index P g
  index_mem {X Y : C} (f : X ⟶ Y) :
    P X → P Y → index P f = cl P Y - cl P X
  ker {A X Y : C} {f : X ⟶ A} {g : Y ⟶ A} :
    Commens P f g → P (kernel f)
  symm {A X Y : C} {f : X ⟶ A} {g : Y ⟶ A} :
    Commens P f g → Commens P g f
  common {A X Y Z : C} {f : X ⟶ A} {g : Y ⟶ A} {r : Z ⟶ X} {s : Z ⟶ Y} :
    P (kernel f) → P (kernel g) → IsSmall P r → IsSmall P s → r ≫ f = s ≫ g →
    Commens P f g ∧ vol P f g = index P r - index P s
  trans {A X Y Z : C} {f : X ⟶ A} {g : Y ⟶ A} {h : Z ⟶ A} :
    Commens P f g → Commens P g h → Commens P f h
  vol_trans {A X Y Z : C} {f : X ⟶ A} {g : Y ⟶ A} {h : Z ⟶ A} :
    Commens P f g → Commens P g h → vol P f g + vol P g h = vol P f h
  kernel_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    P (kernel f) → P (kernel g) → P (kernel (f ≫ g))
  biprod {A X Y A' X' Y' : C} {f : X ⟶ A} {g : Y ⟶ A} {f' : X' ⟶ A'} {g' : Y' ⟶ A'} :
    Commens P f g → Commens P f' g' →
    Commens P (biprod.map f f') (biprod.map g g') ∧
    vol P (biprod.map f f') (biprod.map g g') = vol P f g + vol P f' g'

@[expose]
def VolumeAPI : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Abelian C] {P : C → Prop}, Serre P → VolumeLaws P

namespace VolumeLaws

variable {P} (V : VolumeLaws P) {f : X ⟶ A} {g : Y ⟶ A}

include V

lemma refl (hf : P (kernel f)) : Commens P f f :=
  (V.common hf hf (.of_iso V.serre (𝟙 X)) (.of_iso V.serre (𝟙 X)) rfl).1

lemma vol_refl (hf : P (kernel f)) : vol P f f = 0 := by
  have h := V.refl hf
  exact left_eq_add.mp (V.vol_trans h h).symm

lemma vol_symm (h : Commens P f g) : vol P f g = -vol P g f :=
  neg_eq_of_add_eq_zero_left
    ((V.vol_trans h (V.symm h)).trans (V.vol_refl (V.ker h))) |>.symm

lemma pre {r : Y ⟶ X} (hf : P (kernel f)) (hr : IsSmall P r) :
    Commens P f (r ≫ f) ∧ vol P f (r ≫ f) = index P r := by
  simpa only [index_iso, sub_zero] using
    V.common hf (V.kernel_comp hr.ker hf) hr (.of_iso V.serre (𝟙 Y)) (Category.id_comp _).symm

lemma post {B : C} {r : A ⟶ B} (h : Commens P f g) (hr : P (kernel r)) :
    Commens P (f ≫ r) (g ≫ r) ∧ vol P (f ≫ r) (g ≫ r) = vol P f g := by
  rw [vol_eq P f g]
  exact V.common (V.kernel_comp (V.ker h) hr) (V.kernel_comp (V.ker (V.symm h)) hr)
    h.fst h.snd (pullback.condition_assoc _)

lemma post_mono {B : C} (h : Commens P f g) (r : A ⟶ B) [Mono r] :
    Commens P (f ≫ r) (g ≫ r) ∧ vol P (f ≫ r) (g ≫ r) = vol P f g :=
  V.post h (V.serre.zero (isZero_kernel_of_mono r))

lemma of_small (hf : IsSmall P f) (hg : IsSmall P g) :
    Commens P f g ∧ vol P f g = index P g - index P f := by
  have hi := (IsSmall.of_iso V.serre (𝟙 A)).ker
  have h₁ := V.pre hi hf
  have h₂ := V.pre hi hg
  rw [Category.comp_id] at h₁ h₂
  have h := V.trans (V.symm h₁.1) h₂.1
  exact ⟨h, by rw [← h₁.2, ← h₂.2, ← V.vol_trans h₁.1 h, add_sub_cancel_left]⟩

open ZeroObject in
lemma of_mem (f : X ⟶ A) (g : Y ⟶ A) (hx : P X) (hy : P Y) :
    Commens P f g ∧ vol P f g = cl P X - cl P Y := by
  have hz := V.serre.zero (isZero_zero C)
  have h := V.common (V.serre.mono (kernel.ι f) inferInstance hx)
    (V.serre.mono (kernel.ι g) inferInstance hy)
    (.of_mem V.serre.toSQ 0 hz hx) (.of_mem V.serre.toSQ 0 hz hy) (by simp)
  exact ⟨h.1, by rw [h.2, V.index_mem _ hz hx, V.index_mem _ hz hy, sub_sub_sub_cancel_right]⟩

end VolumeLaws
end OAI.NumberTheory.Langlands.AG.K0
