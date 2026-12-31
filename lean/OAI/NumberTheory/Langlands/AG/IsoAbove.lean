module

public import OAI.NumberTheory.Langlands.AG.OpenDefs
import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Isomorphism above a set

Testing against points with image contained in the set. This agrees
with requiring an isomorphism on the subspace over that set.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y Z W : Space k}

def IsoAbove (f : X ⟶ Y) (s : Set Y.Pt) : Prop :=
  ∀ ⦃A⦄ (y : Y A), (∀ p, point y p ∈ s) → ∃! x, f.app x = y

namespace IsoAbove

open Langlands

variable {f : X ⟶ Y} {s : Set Y.Pt}

lemma unique_app (h : IsoAbove f s) {A} {x x' : X A} (hx : ∀ p, point (f.app x) p ∈ s)
    (e : f.app x = f.app x') : x = x' :=
  (h _ hx).unique rfl e.symm

lemma mono (h : IsoAbove f s) {t} (ht : t ⊆ s) : IsoAbove f t :=
  fun _ y hy => h y (fun p => ht (hy p))

lemma of_isIso (f : X ⟶ Y) [hf : IsIso f] (s) : IsoAbove f s := by
  intro A y _
  obtain ⟨i,p⟩ := (isIso_iff_bijective f).mp hf A
  obtain ⟨x,rfl⟩ := p y
  exact ⟨x,rfl,fun _ h => i h⟩

lemma univ : IsoAbove f Set.univ ↔ IsIso f := by
  refine ⟨fun h => (isIso_iff_bijective f).mpr ?_, fun _ => of_isIso ..⟩
  exact fun _ => ⟨fun _ _ => h.unique_app (fun _ => trivial),
    fun y => (h y (fun _ => trivial)).exists⟩

variable {g : Y ⟶ Z} {t : Set Z.Pt}

lemma comp (hf : IsoAbove f (ptMap g ⁻¹' t)) (hg : IsoAbove g t) :
    IsoAbove (f ≫ g) t := by
  intro A z hz
  obtain ⟨y, rfl, i⟩ := hg z hz
  obtain ⟨x, rfl, j⟩ := hf y hz
  exact ⟨x,rfl,fun w e => j w (i _ e)⟩

lemma of_comp (h : IsoAbove (f ≫ g) t) (hg : IsoAbove g t) :
    IsoAbove f (ptMap g ⁻¹' t) := by
  intro A y hy
  obtain ⟨x, ex, i⟩ := h (g.app y) hy
  refine ⟨x, (hg.unique_app hy ex.symm).symm, ?_⟩
  exact fun w e => i w (congrArg _ e)

lemma base (h : IsoAbove f s) {a : W ⟶ X} {b : W ⟶ Z} {c : Z ⟶ Y}
    (sq : IsPullback a b f c) : IsoAbove b (ptMap c ⁻¹' s) := by
  intro A z hz
  obtain ⟨x,ex,i⟩ := h (c.app z) hz
  obtain ⟨w,rfl,rfl⟩ := sq.exists_app x z ex
  exact ⟨w, rfl, fun v e => sq.app_ext (i _ ((sq.w_app _).trans (congrArg _ e))) e⟩

lemma base_isIso (h : IsoAbove f s) {a : W ⟶ X} {b : W ⟶ Z} {c : Z ⟶ Y}
    (sq : IsPullback a b f c) (hc : Set.range (ptMap c) ⊆ s) : IsIso b :=
  univ.mp ((h.base sq).mono (fun z _ => hc ⟨z,rfl⟩))


lemma iff_isIso :
    IsoAbove f s ↔ IsIso ((Y.onSet s).preimageMap f) := by
  constructor
  · intro h
    apply h.base_isIso ((Y.onSet s).isPullback_preimage f)
    rintro _ ⟨z,rfl⟩
    cases z with | point A x p => exact x.2 p
  · intro h A y hy
    obtain ⟨i,p⟩ := (Space.isIso_iff_bijective _).mp h A
    obtain ⟨⟨x,hx⟩,e⟩ := p ⟨y,hy⟩
    obtain rfl : f.app x = y := congrArg Subtype.val e
    refine ⟨x,rfl,fun w h' => ?_⟩
    obtain h' : f.app w = f.app x := h'
    have hw : ∀ p, point (f.app w) p ∈ s := by rwa [h']
    exact congrArg Subtype.val (i (a₁ := ⟨w,hw⟩) (a₂ := ⟨x,hx⟩) (Subtype.ext h'))

end IsoAbove
end OAI.NumberTheory.Langlands.AG
