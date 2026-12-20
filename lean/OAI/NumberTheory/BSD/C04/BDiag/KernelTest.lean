module
public import OAI.NumberTheory.BSD.C04.BDiag
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Exactness criterion for bundle diagram subcategories

Input for building a concrete stage of diagrams. We specify a predicate `P`
on objects (`BDiag`); morphisms all natural transformations. Require:
* closed products (elsewhere);
* detects zero at a distinguished generic vertex;
* kernels and cokernels vertexwise, in both coherent and generic categories.

We'll use the distinguished vertex's generic category for the concrete
marking; here we show it works as an exactness/faithfulness test.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Function

namespace OAI.NumberTheory.BSD.BDiag

variable {A : AC} {I : Type} {E : I → I → Type}

/-- Vertexwise kernel/cokernel closure. -/
structure KernelClosed (P : BDiag A E → Prop) : Prop where
  kernel {X Y} (hx : P X) (hy : P Y) (f : X ⟶ᴰ Y) :
    ∃ K, P K ∧ ∃ i : K ⟶ᴰ X,
      (∀ j, (i.app j).obj.LExact (f.app j).obj) ∧
      (∀ j, (i.app j).fiber.LExact (f.app j).fiber)
  cokernel {X Y} (hx : P X) (hy : P Y) (f : X ⟶ᴰ Y) :
    ∃ Z, P Z ∧ ∃ q : Y ⟶ᴰ Z,
      (∀ j, (f.app j).obj.RExact (q.app j).obj) ∧
      (∀ j, (f.app j).fiber.RExact (q.app j).fiber)

def Detect (P : BDiag A E → Prop) (i : I) : Prop :=
  ∀ {X}, P X → Subsingleton (X.obj i).fiber →
    ∀ j, Subsingleton (X.obj j).obj ∧ Subsingleton (X.obj j).fiber

variable {P : BDiag A E → Prop} {i : I} {X Y : BDiag A E}

namespace KernelClosed

section
variable {C : Stage} {X Y Z : C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}

private theorem inj_iff (h : f.LExact g) :
    Injective g ↔ Subsingleton X := by
  constructor
  · intro h'
    exact ⟨fun a b => h.injective <| h' <| by simp [h.exact.apply_eq_zero]⟩
  · intro _
    refine Obj.Hom.ker_eq_bot.mp ?_
    rw [← h.exact.range, Obj.Hom.range_bot_iff]
    ext a; rw [Subsingleton.elim a 0]; simp

private theorem surj_iff (h : f.RExact g) :
    Surjective f ↔ Subsingleton Z := by
  constructor
  · intro h'
    obtain ⟨he,hs⟩ := h
    constructor
    intro a b
    obtain ⟨a,rfl⟩ := hs a
    obtain ⟨b,rfl⟩ := hs b
    obtain ⟨a,rfl⟩ := h' a
    obtain ⟨b,rfl⟩ := h' b
    simp [he.apply_eq_zero]
  · intro _
    exact fun _ => h.exact.exists_eq (Subsingleton.elim _ _)

end

theorem injective (k : KernelClosed P) (d : Detect P i) (hx : P X) (hy : P Y)
    (f : X ⟶ᴰ Y) (hf : Injective (f.app i).fiber) (j) :
    Injective (f.app j).obj ∧ Injective (f.app j).fiber := by
  obtain ⟨K,hk,g,H,H'⟩ := k.kernel hx hy f
  rw [inj_iff (H j), inj_iff (H' j)]
  exact d hk ((inj_iff (H' i)).mp hf) j

theorem surjective (k : KernelClosed P) (d : Detect P i) (hx : P X) (hy : P Y)
    (f : X ⟶ᴰ Y) (hf : Surjective (f.app i).fiber) (j) :
    Surjective (f.app j).obj ∧ Surjective (f.app j).fiber := by
  obtain ⟨Z,hz,q,H,H'⟩ := k.cokernel hx hy f
  rw [surj_iff (H j), surj_iff (H' j)]
  exact d hz ((surj_iff (H' i)).mp hf) j

/-- An isomorphism test at a single generic vertex. -/
def iso (k : KernelClosed P) (d : Detect P i) (hx : P X) (hy : P Y)
    (f : X ⟶ᴰ Y) (hf : Bijective (f.app i).fiber) : X ≅ᴰ Y where
  app j :=
    let hi := k.injective d hx hy f hf.1 j
    let hs := k.surjective d hx hy f hf.2 j
    ⟨⟨_, hi.1, hs.1⟩, ⟨_,hi.2,hs.2⟩, (f.app j).comm⟩
  natural := f.natural

@[simp] theorem iso_hom (k : KernelClosed P) (d : Detect P i) (hx : P X) (hy : P Y)
    (f : X ⟶ᴰ Y) (hf : Bijective (f.app i).fiber) : (k.iso d hx hy f hf).hom = f := rfl

theorem hom_zero (k : KernelClosed P) (d : Detect P i) (hx : P X) (hy : P Y)
    (f : X ⟶ᴰ Y) (hf : (f.app i).fiber = 0) : f = 0 := by
  obtain ⟨K,hk,g,H,H'⟩ := k.kernel hx hy f
  have he : Surjective (g.app i).fiber := fun _ => (H' i).exact.exists_eq (by rw [hf]; rfl)
  ext j x
  obtain ⟨x,rfl⟩ := (k.surjective d hk hx g he j).1 x
  exact (H j).exact.apply_eq_zero x

theorem hom_ext (k : KernelClosed P) (d : Detect P i) (hx : P X) (hy : P Y)
    {f g : X ⟶ᴰ Y} (h : (f.app i).fiber = (g.app i).fiber) : f = g :=
  sub_eq_zero.mp (k.hom_zero d hx hy _ (by simp [h]))

end KernelClosed

/-! ## Small skeletons -/

open AC

private theorem bundle_skeleton (A : AC) :
    ∃ (J : Type 1) (b : J → A.Bundle), ∀ X, ∃ j, Nonempty (X ≅ᵦ b j) := by
  obtain ⟨J,C,h⟩ := Bounded.skeleton (C := A.C)
  refine ⟨{j // TF (C j)}, fun j => Bundle.mkObj A (C j) j.property, ?_⟩
  intro X
  obtain ⟨j,⟨e⟩⟩ := h X.obj
  exact ⟨⟨j,X.free.of_injective _ e.symm.injective⟩, ⟨X.ofIso _ e⟩⟩

private theorem diag_skeleton (A : AC) (E : I → I → Type) :
    ∃ (J : Type 1) (R : J → BDiag A E), ∀ X, ∃ j, Nonempty (X ≅ᴰ R j) := by
  obtain ⟨K,b,h⟩ := bundle_skeleton A
  let J := Σ v : I → K, ∀ i j, E i j → (b (v i) ⟶ᵦ b (v j))
  refine ⟨J, fun a => ⟨fun i => b (a.1 i), fun {i j} => a.2 i j⟩, ?_⟩
  intro X
  choose v hv using fun i => h (X.obj i)
  let e := fun i => (hv i).some
  exact ⟨⟨v,@BDiag.map _ _ _ (X.relabel e)⟩, ⟨X.relabelIso e⟩⟩

theorem skeleton (P : BDiag A E → Prop) :
    ∃ (J : Type 1) (R : J → BDiag A E), (∀ j, P (R j)) ∧
      ∀ X, P X → ∃ j, Nonempty (X ≅ᴰ R j) := by
  obtain ⟨K,R,h⟩ := diag_skeleton A E
  let J := {k // ∃ X, P X ∧ Nonempty (X ≅ᴰ R k)}
  choose S hS hS' using fun j : J => j.property
  refine ⟨J,S,hS, ?_⟩
  intro X hx
  obtain ⟨k,⟨e⟩⟩ := h X
  let j : J := ⟨k,_,hx,⟨e⟩⟩
  exact ⟨j,⟨e.trans (hS' j).some.symm⟩⟩

/-! ## Encoding arrows at a vertex -/

/-- A diagram marking a generic object; we keep an isomorphism with
the generic vertex. -/
structure Mark (P : BDiag A E → Prop) (i : I) (U : A.G.Obj) where
  diag : BDiag A E
  good : P diag
  iso : (diag.obj i).fiber ≅ₒ U

@[implicit_reducible]
def mark (i : I) (X : BDiag A E) (h : P X) : Mark P i (X.obj i).fiber :=
  ⟨X,h,.refl _⟩

namespace Mark

variable {U V W : A.G.Obj}
variable (x : Mark P i U) (y : Mark P i V) (z : Mark P i W)

def code (f : x.diag ⟶ᴰ y.diag) : U ⟶ₒ V :=
  y.iso.hom.comp ((f.app i).fiber.comp x.iso.symm.hom)

theorem code_apply (f : x.diag ⟶ᴰ y.diag) (u : U) :
    x.code y f u = y.iso ((f.app i).fiber (x.iso.symm u)) := rfl

@[simp] theorem code_apply_iso (f : x.diag ⟶ᴰ y.diag) (a) :
    x.code y f (x.iso a) = y.iso ((f.app i).fiber a) := by simp [code_apply]

theorem code_eq_iff (f : x.diag ⟶ᴰ y.diag) (F : U ⟶ₒ V) :
    x.code y f = F ↔ ∀ a, y.iso ((f.app i).fiber a) = F (x.iso a) := by
  constructor
  · rintro rfl; simp
  · intro h; ext u; simp [code_apply,h]

@[simp] theorem code_id : x.code x x.diag.id = U.id := by ext; simp [code_apply]

theorem code_comp (g : y.diag ⟶ᴰ z.diag) (f : x.diag ⟶ᴰ y.diag) :
    x.code z (g ∘ᴰ f) = (y.code z g).comp (x.code y f) := by
  rw [code_eq_iff]
  intro _
  simp

@[simp] theorem code_add (f g : x.diag ⟶ᴰ y.diag) :
    x.code y (f + g) = x.code y f + x.code y g := by ext; simp [code_apply]

def wire : AddSubgroup (U ⟶ₒ V) :=
  (AddMonoidHom.mk' (x.code y) (x.code_add y)).range

theorem wid : U.id ∈ x.wire x := ⟨_, x.code_id⟩

theorem wcomp {g : V ⟶ₒ W} {f : U ⟶ₒ V}
    (hg : g ∈ y.wire z) (hf : f ∈ x.wire y) :
    g.comp f ∈ x.wire z := by
  obtain ⟨g,rfl⟩ := hg
  obtain ⟨f,rfl⟩ := hf
  exact ⟨_,x.code_comp y z g f⟩

theorem code_inj_iff (f : x.diag ⟶ᴰ y.diag) :
    Injective (x.code y f) ↔ Injective (f.app i).fiber := by
  constructor
  · intro h a b e
    apply x.iso.injective
    exact h (by simp [e])
  · exact fun h => y.iso.injective.comp (h.comp x.iso.symm.injective)

theorem code_surj_iff (f : x.diag ⟶ᴰ y.diag) :
    Surjective (x.code y f) ↔ Surjective (f.app i).fiber := by
  constructor
  · intro h b
    obtain ⟨u,hu⟩ := h (y.iso b)
    exact ⟨x.iso.symm u, y.iso.injective hu⟩
  · exact fun h => y.iso.surjective.comp (h.comp x.iso.symm.surjective)

private theorem code_exact {f : x.diag ⟶ᴰ y.diag} {g : y.diag ⟶ᴰ z.diag}
    (h : (f.app i).fiber.Exact (g.app i).fiber) :
    (x.code y f).Exact (y.code z g) := by
  rw [Obj.Hom.exact_iff]
  intro v
  constructor
  · rintro ⟨u,rfl⟩
    simp [code_apply,h.apply_eq_zero]
  · obtain ⟨b,rfl⟩ := y.iso.surjective v
    rw [code_apply_iso]
    intro he
    rw [← map_zero z.iso] at he
    obtain ⟨a,rfl⟩ := h.exists_eq (z.iso.injective he)
    exact ⟨x.iso a, by simp⟩

theorem code_lexact {f : x.diag ⟶ᴰ y.diag} {g : y.diag ⟶ᴰ z.diag}
    (h : (f.app i).fiber.LExact (g.app i).fiber) :
    (x.code y f).LExact (y.code z g) :=
  ⟨(x.code_inj_iff y f).mpr h.1, code_exact x y z h.2⟩

theorem code_rexact {f : x.diag ⟶ᴰ y.diag} {g : y.diag ⟶ᴰ z.diag}
    (h : (f.app i).fiber.RExact (g.app i).fiber) :
    (x.code y f).RExact (y.code z g) :=
  ⟨code_exact x y z h.1,(y.code_surj_iff z g).mpr h.2⟩

theorem code_injective (k : KernelClosed P) (d : Detect P i) : Injective (x.code y) := by
  intro f g h
  apply k.hom_ext d x.good y.good
  ext a
  apply y.iso.injective
  rw [← code_apply_iso,h,code_apply_iso]

theorem winv (k : KernelClosed P) (d : Detect P i) (e : U ≅ₒ V)
    (h : e.hom ∈ x.wire y) : e.symm.hom ∈ y.wire x := by
  obtain ⟨f,hf⟩ := h
  change x.code y f = e.hom at hf
  have hi : Injective (x.code y f) := hf.symm ▸ e.injective
  have hs : Surjective (x.code y f) := hf.symm ▸ e.surjective
  let s := k.iso d x.good y.good f
    ⟨(x.code_inj_iff y f).mp hi, (x.code_surj_iff y f).mp hs⟩
  refine ⟨s.symm.hom, ?_⟩
  change y.code x _ = _
  apply (Obj.Hom.cancel_left hi).mp
  change (x.code y s.hom).comp _ = (x.code y f).comp _
  rw [← code_comp,Iso.hom_symm,hf,code_id]
  simp

theorem wkernel (k : KernelClosed P) {F : U ⟶ₒ V} (h : F ∈ x.wire y) :
    ∃ (W : A.G.Obj) (w : Mark P i W), ∃ g ∈ w.wire x,
      Injective g ∧ g.range = F.ker := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨K,hk,g,-,hg⟩ := k.kernel x.good y.good f
  let w := mark i K hk
  exact ⟨_,w,w.code x g,⟨_,rfl⟩,w.code_lexact x y (hg i)⟩

theorem wcokernel (k : KernelClosed P) {F : U ⟶ₒ V} (h : F ∈ x.wire y) :
    ∃ (W : A.G.Obj) (w : Mark P i W), ∃ g ∈ y.wire w,
      Surjective g ∧ g.ker = F.range := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨K,hk,g,-,hg⟩ := k.cokernel x.good y.good f
  let w := mark i K hk
  have h' := x.code_rexact y w (hg i)
  exact ⟨_,w,y.code w g,⟨_,rfl⟩,h'.2,h'.1.range.symm⟩

@[implicit_reducible]
def transport (e : U ≅ₒ V) : Mark P i V :=
  ⟨x.diag,x.good,x.iso.trans e⟩

theorem wtrans (e : U ≅ₒ V) : e.hom ∈ x.wire (x.transport e) := by
  refine ⟨x.diag.id, ?_⟩
  apply (x.code_eq_iff _ _ _).mpr
  intro _
  rfl

end Mark
end OAI.NumberTheory.BSD.BDiag
