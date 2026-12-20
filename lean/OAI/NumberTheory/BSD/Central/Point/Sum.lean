module

public import OAI.NumberTheory.BSD.Central.Point.Basic
public import OAI.NumberTheory.BSD.C03.Ops
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Specialization preserves finite direct sums and graphs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Point

open ShaFiniteness Stage Obj HeckeWeil.AR

variable {A : AC} [A.Tensor]
variable (P : A.Point)

section

variable (B D : A.Bundle)

/-- Comparison isomorphism for a binary product. -/
def prodIso : P.obj (B ×ᵦ D) ≅ₒ P.obj B ×ₒ P.obj D :=
  (P.link (B ×ᵦ D)).change ((P.link B).prod (P.link D))

theorem rel_prodIso :
    (P.link (B ×ᵦ D)).relIso ((P.link B).prod (P.link D)) (.refl _) (P.prodIso B D) :=
  (P.link (B ×ᵦ D)).rel_change _

theorem genPoint_prodIso :
    A.genPoint.prodIso B D = .refl (B.fiber ×ₒ D.fiber) :=
  (B ×ᵦ D).link.change_self

theorem fst_prodIso :
    (P.obj B).fst (P.obj D) ∘ₒ (P.prodIso B D).hom = P.map (B.fst D) :=
  (((P.link B).rel_fst (P.link D)).comp (P.rel_prodIso B D).hom).unique
    (P.rel_map (B.fst D))

theorem snd_prodIso :
    (P.obj B).snd (P.obj D) ∘ₒ (P.prodIso B D).hom = P.map (B.snd D) :=
  (((P.link B).rel_snd (P.link D)).comp (P.rel_prodIso B D).hom).unique
    (P.rel_map (B.snd D))

theorem prodIso_inl :
    (P.prodIso B D).hom ∘ₒ P.map (B.inl D) = (P.obj B).inl (P.obj D) :=
  ((P.rel_prodIso B D).hom.comp (P.rel_map (B.inl D))).unique
    ((P.link B).rel_inl (P.link D))

theorem prodIso_inr :
    (P.prodIso B D).hom ∘ₒ P.map (B.inr D) = (P.obj B).inr (P.obj D) :=
  ((P.rel_prodIso B D).hom.comp (P.rel_map (B.inr D))).unique
    ((P.link B).rel_inr (P.link D))

theorem map_spec_prod (X : B.Cut) (Y : D.Cut) :
    (P.prodIso B D).hom.map (P.spec (B ×ᵦ D) (X.prod Y)) =
      (P.spec B X).prod (P.spec D Y) := by
  apply eq_of_len_eq
  · apply Hom.map_le.mpr
    have hl := P.respect (B.fst D) (X := X.prod Y) (Y := X)
      (Hom.map_le.mpr fun _ h => h.1)
    have hr := P.respect (B.snd D) (X := X.prod Y) (Y := Y)
      (Hom.map_le.mpr fun _ h => h.2)
    rw [← P.fst_prodIso] at hl
    rw [← P.snd_prodIso] at hr
    exact fun _ h => ⟨Hom.map_le.mp hl h, Hom.map_le.mp hr h⟩
  · rw [Hom.len_map_of_injective (P.prodIso B D).injective, P.len_spec]
    exact (Cut.len_prod X Y).trans (by simp)

variable {B D} {E K : A.Bundle}

theorem prodIso_prod (f : E ⟶ᵦ B) (g : E ⟶ᵦ D) :
    (P.prodIso B D).hom ∘ₒ P.map (f.prod g) = (P.map f).prod (P.map g) :=
  ((P.rel_prodIso B D).hom.comp (P.rel_map (f.prod g))).unique
    ((P.rel_map f).prod (P.rel_map g))

theorem prodIso_prodMap (f : E ⟶ᵦ B) (g : K ⟶ᵦ D) :
    (P.prodIso B D).hom ∘ₒ P.map (f.prodMap g) =
      (P.map f).prodMap (P.map g) ∘ₒ (P.prodIso E K).hom :=
  ((P.rel_prodIso B D).hom.comp (P.rel_map (f.prodMap g))).unique
    (((P.rel_map f).prodMap (P.rel_map g)).comp (P.rel_prodIso E K).hom)

theorem map_spec_graphOn (f : B ⟶ᵦ D) (X : B.Cut) :
    (P.prodIso B D).hom.map (P.spec (B ×ᵦ D) (f.fiber.graphOn X)) =
      (P.map f).graphOn (P.spec B X) := by
  symm
  apply eq_of_len_eq
  · have h := P.respect (B.id.prod f) (X := X) (Y := f.fiber.graphOn X)
      (Hom.map_le.mpr fun _ hx => ⟨hx, rfl⟩)
    rintro ⟨x, y⟩ ⟨hx, he⟩
    change x ∈ P.spec B X at hx
    change (P.map f) x = y at he
    subst y
    have e := P.prodIso_prod B.id f
    rw [P.map_id] at e
    exact Hom.mem_map.mpr ⟨_, Hom.map_le.mp h hx, DFunLike.congr_fun e x⟩
  · rw [Hom.len_graphOn, P.len_spec, Hom.len_map_of_injective (P.prodIso B D).injective,
      P.len_spec]
    exact (f.fiber.len_graphOn X).symm

theorem map_spec_graph (f : B ⟶ᵦ D) :
    (P.prodIso B D).hom.map (P.spec (B ×ᵦ D) f.fiber.graph) =
      (P.map f).graph := by
  simpa [Hom.graphOn] using P.map_spec_graphOn f ⊤

end

section

variable {ι : Type} [Finite ι]
variable (B : ι → A.Bundle)

/-- Comparison isomorphism for finite products. -/
def piIso : P.obj (Bundle.pi B) ≅ₒ P.D.pi (fun i => P.obj (B i)) :=
  (P.link (Bundle.pi B)).change (.pi fun i => P.link (B i))

theorem rel_piIso :
    (P.link (Bundle.pi B)).relIso (.pi fun i => P.link (B i)) (.refl _) (P.piIso B) :=
  (P.link (Bundle.pi B)).rel_change _

theorem genPoint_piIso :
    A.genPoint.piIso B = .refl (A.G.pi fun i => (B i).fiber) :=
  (Bundle.pi B).link.change_self

theorem eval_piIso (i : ι) :
    eval (fun j => P.obj (B j)) i ∘ₒ (P.piIso B).hom = P.map (Bundle.eval B i) :=
  ((AddFun.Link.rel_eval (fun j => P.link (B j)) i).comp (P.rel_piIso B).hom).unique
    (P.rel_map (Bundle.eval B i))

theorem piIso_single [DecidableEq ι] (i : ι) :
    (P.piIso B).hom ∘ₒ P.map (Bundle.single B i) = single (fun j => P.obj (B j)) i :=
  ((P.rel_piIso B).hom.comp (P.rel_map (Bundle.single B i))).unique
    (AddFun.Link.rel_single (fun j => P.link (B j)) i)

theorem map_spec_pi (X : ∀ i, (B i).Cut) :
    (P.piIso B).hom.map (P.spec (Bundle.pi B) (Cut.pi X)) =
      Cut.pi (fun i => P.spec (B i) (X i)) := by
  apply eq_of_len_eq
  · apply Hom.map_le.mpr
    intro x hx
    apply Cut.mem_pi.mpr
    intro i
    have h := P.respect (Bundle.eval B i) (X := Cut.pi X) (Y := X i)
      (Hom.map_le.mpr fun _ h => Cut.mem_pi.mp h i)
    rw [← P.eval_piIso] at h
    exact Hom.map_le.mp h hx
  · rw [Hom.len_map_of_injective (P.piIso B).injective, P.len_spec]
    let := Fintype.ofFinite ι
    exact (Cut.len_pi X).trans (by simp only [Cut.len_pi, P.len_spec])

variable {B} {D : A.Bundle} {E : ι → A.Bundle}

theorem piIso_pi (f : ∀ i, D ⟶ᵦ B i) :
    (P.piIso B).hom ∘ₒ P.map (.pi f) = Hom.pi (fun i => P.map (f i)) :=
  ((P.rel_piIso B).hom.comp (P.rel_map (.pi f))).unique
    (AddFun.Link.rel_pi fun i => P.rel_map (f i))

theorem piIso_piMap (f : ∀ i, E i ⟶ᵦ B i) :
    (P.piIso B).hom ∘ₒ P.map (.piMap f) =
      Hom.piMap (fun i => P.map (f i)) ∘ₒ (P.piIso E).hom :=
  ((P.rel_piIso B).hom.comp (P.rel_map (.piMap f))).unique
    ((AddFun.Link.rel_piMap fun i => P.rel_map (f i)).comp (P.rel_piIso E).hom)

end

end OAI.NumberTheory.BSD.AC.Point
