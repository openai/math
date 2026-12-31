module

public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.VertexLin
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.TriCat.Stable
import OAI.NumberTheory.Langlands.DG.DiagZero
import OAI.NumberTheory.Langlands.TriCat.RichImage
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import Mathlib.Data.Finset.Max
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open CategoryTheory Limits

namespace lin.Direct

universe u


private theorem iso_cancel {C : Type*} [Category* C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (a : X ≅ Z)
    (h : IsIso f) (e : f ≫ g = a.hom) : IsIso g := by
  have : g = inv f ≫ a.hom := by rw [← e,IsIso.inv_hom_id_assoc]
  rw [this]
  infer_instance

private theorem iso_zero {C : Type*} [Category* C] {X Y : C}
    (f : X ⟶ Y) (x : IsZero X) (y : IsZero Y) : IsIso f := by
  rw [x.eq_of_src f (x.iso y).hom]
  infer_instance

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
    {D : DGCat.{u}} [Stable D] [VertexLaw.{u}] (h : Direct A)

include h

set_option backward.isDefEq.respectTransparency.types false in
/-- Devissage by removing vertices in a direct category. -/
theorem devissage (p : Enh (lin A) D → Prop)
    (zero : ∀ F, IsZero F → p F)
    (free : ∀ i : A, ∀ X : D.Obj, ∃ Y, Nonempty (Y ≅ X) ∧ ∃ F η, Free F i Y η ∧ p F)
    (mid : ∀ {U F G H}, (lin A ⇉ D).triCat.ext F G H → (lin A ⇉ D).triCat.susp U H →
      p F → p H → p U → p G) :
    ∀ G, p G := by
  classical
  obtain ⟨r,hr⟩ := h.rank
  have := h.fin
  let := Fintype.ofFinite A
  suffices s : ∀ S : Finset A, (∀ i ∈ S, ∀ j ∉ S, r j ≤ r i) →
      ∀ G : Enh (lin A) D, (∀ j ∉ S, IsZero (G.ob j)) → p G by
    simpa using s Finset.univ
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro low G g
    obtain none | nz := S.eq_empty_or_nonempty

    · exact zero G (Diag.isZero_of_ob (fun j => g j (by simp [none])))
    obtain ⟨i,hi,min⟩ := Finset.exists_min_image S r nz
    have low' : ∀ j ∈ S.erase i, ∀ k ∉ S.erase i, r k ≤ r j := by
      intro j hj k hk
      have jS := Finset.mem_of_mem_erase hj
      obtain rfl | ne := eq_or_ne k i
      · exact min _ jS
      exact low j jS k (fun kS => hk (Finset.mem_erase.mpr ⟨ne,kS⟩))
    have ind := ih _ (Finset.erase_ssubset hi) low'
    obtain ⟨Y,⟨a⟩,F,η,t,x⟩ := free i (G.ob i)
    obtain ⟨α,e⟩ := (VertexLaw.bijective h.proper t G).surjective a.hom
    obtain ⟨H,_,k⟩ := (lin A ⇉ D).triCat.cone α
    change Enh (lin A) D at H
    have z (j : A) (hj : j ∉ S.erase i) : IsZero (H.ob j) := by
      suffices IsIso (atV α j) from ((vert D (K := (lin A).bar) j).exact k).iso₁_iff.mp this
      obtain rfl | ne := eq_or_ne j i
      · exact iso_cancel η _ a (t.isIso h) e
      have ns : j ∉ S := fun q => hj (Finset.mem_erase.mpr ⟨ne,q⟩)
      exact iso_zero _ (t.zero (hr _ _ ne.symm (low i hi j ns))) (g _ ns)
    obtain ⟨U,s⟩ := (lin A ⇉ D).triCat.exists_loop H
    exact mid k.ext s x (ind H z) (ind U (fun j hj =>
      (s.map (vert D (K := (lin A).bar) j).exact).isZero_iff.mp (z j hj)))


theorem generate {p : Enh (lin A) D → Prop} (s : (lin A ⇉ D).triCat.Stable p)
    (f : ∀ i : A, ∀ X : D.Obj, ∃ F η, Free F i X η ∧ p F) :
    ∀ F, p F :=
  h.devissage p (fun _ => s.via_zero)
    (fun i X => ⟨X,⟨Iso.refl _⟩,f i X⟩)
    (fun t _ x y _ => s.mid t x y)

/-- Equivalence criterion: conservative exact comparison lifting maps
out of free objects, for some supply of free objects on each vertex. -/
theorem equivalence {C : TriCat} (L : C ⥤ Enh (lin A) D)
    (ex : TriCat.Exact (D := (lin A ⇉ D).triCat) L)
    (refs : ∀ T, IsZero (L.obj T) → IsZero T)
    (free : ∀ (i : A) (X : D.Obj), ∃ Y, Nonempty (Y ≅ X) ∧
      ∃ T η, Free (L.obj T) i Y η ∧
        ∀ U (f : Y ⟶ (L.obj U).ob i), ∃ g : T ⟶ U, η ≫ atV (L.map g) i = f) :
    L.IsEquivalence := by
  have : L.ReflectsIsomorphisms := by
    constructor
    intro X Y f u
    obtain ⟨Z,_,k⟩ := C.cone f
    exact k.iso₁ (refs Z ((ex k).iso₁_iff.mp u))
  refine TriCat.equivalence_rich ex (h.devissage _ (fun _ => TriCat.RichImage.zero ex) ?_
    (fun t s => TriCat.RichImage.mid ex t s))
  intro i X
  obtain ⟨Y,e,T,η,t,g⟩ := free i X

  refine ⟨Y,e,L.obj T,η,t,T,⟨Iso.refl _⟩,fun U α => ?_⟩
  obtain ⟨f,k⟩ := g U (η ≫ atV α i)
  exact ⟨f,(VertexLaw.bijective h.proper t _).injective k⟩


theorem unit_equivalence [Subsingleton A] (i : A) :
    (vert D (K := (lin A).bar) i).h.IsEquivalence := by
  let G : (lin A ⇉ D).triCat ⥤ D.triCat := (vert D (K := (lin A).bar) i).h
  have : G.ReflectsIsomorphisms := ⟨fun {X Y} f u =>
    isIso_of_atV f fun j => (Subsingleton.elim i j) ▸ (show IsIso (atV f i) from u)⟩
  refine TriCat.equivalence_rich (F := G) (vert D (K := (lin A).bar) i).exact ?_
  intro X
  obtain ⟨F,η,t⟩ := VertexLaw.exists_free h.proper (D := D) i X
  have := t.isIso h
  refine ⟨F,⟨(asIso η).symm⟩,fun H v => ?_⟩
  obtain ⟨α,e⟩ := (VertexLaw.bijective h.proper t H).surjective (η ≫ v)
  exact ⟨α,(cancel_epi η).mp e⟩

end lin.Direct
end OAI.NumberTheory.Langlands.DG
