module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Draws
public import Mathlib.Algebra.Exact.Basic

/-!
Stagewise short exactness for submodule diagrams.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {R : Type*} [Ring R] {A B C : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- Raw exactness *conditions* for one stage. Compatible with arrows is
a separate assumption. -/
structure DrawSES (a : Submodule R A) (b : Submodule R B) (c : Submodule R C)
    (f : A → B) (g : B → C) : Prop where
  inj : Set.InjOn f a
  exact : ∀ ⦃y⦄, y ∈ b → (g y = 0 ↔ y ∈ f '' a)
  surj : Set.SurjOn g b c

namespace DrawSES

variable {a : Submodule R A} {b : Submodule R B} {c : Submodule R C}
  {f : A → B} {g : B → C}

theorem iff (hf : Draw a b f) (hg : Draw b c g) :
    DrawSES a b c f g ↔ Function.Injective hf.lin ∧ Function.Exact hf.lin hg.lin ∧
      Function.Surjective hg.lin := by
  constructor
  · intro h
    refine ⟨fun x y e => Subtype.ext (h.inj x.property y.property
      (congrArg Subtype.val e)), ?_, ?_⟩
    · intro y
      constructor
      · intro e
        obtain ⟨x,hx,e⟩ := (h.exact y.property).mp (congrArg Subtype.val e)
        exact ⟨⟨_,hx⟩,Subtype.ext e⟩
      · rintro ⟨x,e⟩
        exact Subtype.ext ((h.exact y.property).mpr ⟨_,x.property, congrArg Subtype.val e⟩)
    · intro z
      obtain ⟨y,hy,e⟩ := h.surj z.property
      exact ⟨⟨_,hy⟩,Subtype.ext e⟩
  · rintro ⟨i,p,s⟩
    refine ⟨fun _ hx _ hy e => congrArg Subtype.val (@i ⟨_,hx⟩ ⟨_,hy⟩ (Subtype.ext e)), ?_, ?_⟩
    · intro y hy
      constructor
      · intro e
        obtain ⟨x,e⟩ := (p ⟨y,hy⟩).mp (Subtype.ext e)
        exact ⟨_,x.property,congrArg Subtype.val e⟩
      · rintro ⟨x,hx,e⟩
        exact congrArg Subtype.val ((p ⟨y,hy⟩).mpr ⟨⟨_,hx⟩,Subtype.ext e⟩)
    · intro z hz
      obtain ⟨y,e⟩ := s ⟨z,hz⟩
      exact ⟨_,y.property,congrArg Subtype.val e⟩

theorem congr {f' g'} (h : DrawSES a b c f g) (e : Set.EqOn f f' a) (d : Set.EqOn g g' b) :
    DrawSES a b c f' g' where
  inj := fun _ hx _ hy p => h.inj hx hy (by rw [e hx,e hy,p])
  exact y hy := by rw [← e.image_eq, ← d hy]; exact h.exact hy
  surj := by unfold Set.SurjOn; rw [← d.image_eq]; exact h.surj

end DrawSES

variable {ι : Type*}

def DrawsSES (U : ι → Submodule R A) (V : ι → Submodule R B) (W : ι → Submodule R C)
    (f : A → B) (g : B → C) : Prop :=
  ∀ i, DrawSES (U i) (V i) (W i) f g

namespace DrawsSES

variable {U : ι → Submodule R A} {V : ι → Submodule R B} {W : ι → Submodule R C}
  {f : A → B} {g : B → C}

theorem ambient (h : DrawsSES U V W f g) (hf : Draws U V f)
    (du : Directed (· ≤ ·) U) (u : Fills U) (v : Fills V) (w : Fills W) :
    Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  refine ⟨hf.linear_injective du u (fun i => (h i).inj), ?_, ?_⟩
  · intro y
    constructor
    · intro e
      obtain ⟨i,hy⟩ := v y
      obtain ⟨x,_,e⟩ := ((h i).exact hy).mp e
      exact ⟨x,e⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨i,hx⟩ := u x
      exact ((h i).exact ((hf i).mem hx)).mpr ⟨x,hx,rfl⟩
  · intro z
    obtain ⟨i,hz⟩ := w z
    obtain ⟨y,_,e⟩ := (h i).surj hz
    exact ⟨y,e⟩

variable {A' B' C' : Type*} [AddCommGroup A'] [Module R A'] [AddCommGroup B']
  [Module R B'] [AddCommGroup C'] [Module R C']
  {U' : ι → Submodule R A'} {V' : ι → Submodule R B'} {W' : ι → Submodule R C'}
  {f' : A' → B'} {g' : B' → C'}
  {a : A → A'} {b : B → B'} {c : C → C'}

theorem iso (h : DrawsSES U V W f g) (hf : Draws U V f) (hg : Draws V W g)
    (ha : DrawsIso U U' a) (hb : DrawsIso V V' b) (hc : DrawsIso W W' c)
    (p : Same U (f' ∘ a) (b ∘ f)) (q : Same V (g' ∘ b) (c ∘ g)) :
    DrawsSES U' V' W' f' g' := by
  intro i
  simp only [Same,Set.EqOn,Function.comp_apply] at p q
  constructor
  · intro x' hx' y' hy' e
    obtain ⟨x,hx,rfl⟩ := ha.surj i hx'
    obtain ⟨y,hy,rfl⟩ := ha.surj i hy'
    rw [p i hx,p i hy] at e
    exact congrArg a ((h i).inj hx hy (hb.inj i ((hf i).mem hx) ((hf i).mem hy) e))
  · intro y' hy'
    constructor
    · intro e
      obtain ⟨y,hy,rfl⟩ := hb.surj i hy'
      obtain ⟨x,hx,rfl⟩ := ((h i).exact hy).mp
        (hc.inj i ((hg i).mem hy) (W i).zero_mem (by rw [← q i hy,e,(hc.draws i).zero]))
      exact ⟨_,(ha.draws i).mem hx,p i hx⟩
    · rintro ⟨x',hx',rfl⟩
      obtain ⟨x,hx,rfl⟩ := ha.surj i hx'
      rw [p i hx,q i ((hf i).mem hx),((h i).exact ((hf i).mem hx)).mpr ⟨x,hx,rfl⟩,
        (hc.draws i).zero]
  · intro z' hz'
    obtain ⟨z,hz,rfl⟩ := hc.surj i hz'
    obtain ⟨y,hy,rfl⟩ := (h i).surj hz
    exact ⟨_,(hb.draws i).mem hy,q i hy⟩

end DrawsSES

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
