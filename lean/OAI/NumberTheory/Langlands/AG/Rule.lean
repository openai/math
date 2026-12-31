module

public import OAI.NumberTheory.Langlands.AG.Equiv
import OAI.NumberTheory.Langlands.AG.Torsor
import OAI.NumberTheory.Langlands.AG.PerfectionLocalization
public import OAI.NumberTheory.Langlands.AG.SpaceNear

/-! # Defining morphisms via local rules on perfect algebras -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] (p : ℕ) {X Y : Space k}

@[expose]
def PLocal (A : CommAlgCat.{0} k)
    (P : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p], (A ⟶ B) → Prop) : Prop :=
  ZLocal A fun {B} φ => ∀ [PerfectRing B p], P φ

abbrev PerfectRule (X Y : Space k) :=
  ∀ {A : CommAlgCat.{0} k} [PerfectRing A p], X A → Y A → Prop

variable {p} {A B : CommAlgCat.{0} k}
  {P Q : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p], (A ⟶ B) → Prop}

lemma PLocal.and (h : PLocal p A P) (g : PLocal p A Q) :
    PLocal p A (fun φ => P φ ∧ Q φ) :=
  (ZLocal.and h g).mono fun _ h _ => ⟨h.1, h.2⟩

lemma PLocal.mono (h : PLocal p A P)
    (f : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (φ : A ⟶ B), P φ → Q φ) :
    PLocal p A Q :=
  ZLocal.mono h (fun φ h _ => f φ h)


namespace PerfectRule

structure Valid (R : PerfectRule p X Y) : Prop where
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) {x y} : R x y → R (X.map φ x) (Y.map φ y)
  uniq {A : CommAlgCat.{0} k} [PerfectRing A p] {x : X A} {y z} :
    R x y → R x z → y = z
  domain {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    PLocal p A (fun φ => ∃ y, R (X.map φ x) y)

end PerfectRule

variable [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]



omit [PerfectRing k p] in
lemma PLocal.close [PerfectRing A p] (h : PLocal p A P)
    {Q : ∀ {B}, (A ⟶ B) → Prop}
    (f : ∀ {B C : CommAlgCat.{0} k} [PerfectRing B p] (φ : A ⟶ B) (ψ : B ⟶ C),
      P φ → Q (φ ≫ ψ)) :
    ZLocal A Q := by
  intro q
  obtain ⟨s,hs,h⟩ := (h q).exists_away
  refine ⟨s,hs,fun C φ hφ => ?_⟩
  rw [← toAway_liftAway s φ hφ]
  exact f _ _ h



omit [PerfectRing k p] in
lemma PLocal.eq [PerfectRing A p] [ZariskiSep X] (h : PLocal p A P) {x y : X A}
    (f : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (φ : A ⟶ B),
      P φ → X.map φ x = X.map φ y) :
    x = y :=
  ZariskiSep.eq_of_locEq (h.close fun φ ψ h => by rw [X.map_comp, X.map_comp, f φ h])

namespace PerfectRule.Valid

variable {R : PerfectRule p X Y} (h : R.Valid)

private def graph : Subsp (X.onCore p ×ₛ Y.onCore p) where
  mem z := R z.1 z.2
  map φ := h.map (core.map p φ)

private def src : h.graph.space ⟶ X.onCore p := h.graph.ι ≫ prod.fst

private def tgt : h.graph.space ⟶ Y := h.graph.ι ≫ prod.snd ≫ Y.coreProj p

private lemma zar : ZarEquiv h.src := by
  constructor
  · intro A x y e
    have : x = y := by
      rcases x with ⟨⟨_,_⟩,hx⟩
      rcases y with ⟨⟨_,_⟩,hy⟩
      cases e
      exact Subtype.ext (Prod.ext rfl (h.uniq hx hy))
    exact ZLocal.of_forall fun φ => by rw [this]

  · apply zarSurj_perfect p
    intro A _ x
    apply (h.domain ((X.coreProj p).app x)).close
    rintro B C _ φ ψ ⟨y,hy⟩
    erw [← Hom.naturality, coreProj_app] at hy
    have hh := h.map (inv (core.proj p B)) hy
    erw [← X.map_comp, IsIso.hom_inv_id, X.map_id] at hh
    rw [Space.map_comp]
    exact ⟨h.graph.space.map ψ ⟨⟨_,_⟩,hh⟩, rfl⟩

variable [PerfectLocal p X] [Zariski Y]

/-- The morphism defined by a valid local rule. -/
def lift : X ⟶ Y := (h.zar.comp PerfectLocal.zarEquiv).desc h.tgt

lemma lift_app [PerfectRing A p] {x : X A} {y : Y A} (e : R x y) :
    h.lift.app x = y := by
  have w := (h.zar.comp PerfectLocal.zarEquiv).desc_app h.tgt
    ⟨⟨_,_⟩,h.map (inv (core.proj p A)) e⟩
  change h.lift.app (X.map (core.proj p A) (X.map _ x)) = Y.map _ (Y.map _ y) at w
  simpa only [← Space.map_comp, IsIso.inv_hom_id, Space.map_id] using w

end PerfectRule.Valid
end OAI.NumberTheory.Langlands.AG
