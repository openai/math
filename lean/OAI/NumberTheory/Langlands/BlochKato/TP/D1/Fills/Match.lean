module

public import Mathlib.Basic.ENNReal.Operations
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Matching by a relation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function
open scoped ENNReal

variable {E : Point} {X Y : Type}
 [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]

/-- A predicate generates a module up to compact closure. -/
def Fills (E : Point) {X : Type} [AddCommGroup X] [Module E.R X] (g : X → Prop) : Prop :=
  ∀ p : Submodule E.R X, E.Compact (p : Set X) → (∀ x, g x → x ∈ p) → ∀ x : X, x ∈ p

lemma Fills.mono {g g' : X → Prop} (h : Fills E g) (m : ∀ x, g x → g' x) : Fills E g' :=
  fun p cp mem => h p cp fun x hx => mem x (m x hx)

lemma Fills.image {g : X → Prop} (h : Fills E g) (x : E.Stone X) (y : E.Stone Y)
    (f : X →ₗ[E.R] Y) (surj : Surjective f) {g' : Y → Prop} (comm : ∀ x, g x → g' (f x)) :
    Fills E g' := by
  intro p cp mem y'
  obtain ⟨x',rfl⟩ := surj y'
  exact h (p.comap f) (x.comap y cp _) (fun a ha => show f a ∈ p from mem _ (comm a ha)) x'

lemma Fills.ext {g : X → Prop} (h : Fills E g) (x : E.Stone X) (y : E.Stone Y)
    (f f' : X →ₗ[E.R] Y) (comm : ∀ x, g x → f x = f' x) (a : X) : f a = f' a := by
  apply sub_eq_zero.mp
  refine h (f-f').ker (x.ker y _) ?_ a
  exact fun x hx => sub_eq_zero.mpr (comm x hx)

lemma Fills.bij {p : Submodule E.R X} (x : E.Stone X) (fin : E.length X ≠ ⊤)
    (f : X →ₗ[E.R] Y)
    (fills : Fills E fun b => ∃ a ∈ p, f a = b)
    (inj : ∀ a ∈ p, f a = 0 → a = 0) : Bijective (f.domRestrict (E.close p)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨a,h⟩ ha
    have h₁ : a ∈ E.close (p ⊓ f.ker) := by
      rw [E.close_inf]
      exact ⟨h,E.le_close f.ker ha⟩
    exact Subtype.ext (show a ∈ (⊥ : Submodule E.R X) from
      x.close_min (A:=p ⊓ f.ker) (B:=⊥) E.compact_zero (fun _ h => inj _ h.1 h.2) h₁)
  · intro b
    have h := x.compact_close (ne_top_of_le_ne_top fin (E.length_submodule_le p))
    have hb : b ∈ (E.close p).map f := by
      refine fills _ (h.map f) ?_ _
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨_,E.le_close _ ha,rfl⟩
    obtain ⟨a,ha,e⟩ := hb
    exact ⟨⟨a,ha⟩,e⟩

lemma Fills.relate (x : E.Stone X) (y : E.Stone Y)
    (fin : E.length X ≠ ⊤) (fin' : E.length Y ≠ ⊤)
    (p : Submodule E.R (X × Y))
    (l : Fills E fun a => ∃ b, (a,b) ∈ p)
    (r : Fills E fun b => ∃ a, (a,b) ∈ p)
    (inj : ∀ a b, (a,b) ∈ p → (a = 0 ↔ b = 0)) :
    ∃ e : X ≃ₗ[E.R] Y, ∀ a b, (a,b) ∈ p → e a = b := by
  have k : E.length (X × Y) ≠ ⊤ := by rw [E.length_prod]; exact ENNReal.add_ne_top.mpr ⟨fin,fin'⟩
  let e := LinearEquiv.ofBijective _
    (Fills.bij (p:=p) (x.prod y) k (LinearMap.fst ..)
      (l.mono fun _ ⟨_,h⟩ => ⟨_,h,rfl⟩)
      (fun a h ha => Prod.ext ha ((inj _ _ h).mp ha)))
  let e' := LinearEquiv.ofBijective _
    (Fills.bij (p:=p) (x.prod y) k (LinearMap.snd ..)
      (r.mono fun _ ⟨_,h⟩ => ⟨_,h,rfl⟩)
      (fun a h ha => Prod.ext ((inj _ _ h).mpr ha) ha))
  refine ⟨e.symm.trans e', fun a b h => ?_⟩
  change e' (e.symm (e ⟨_,E.le_close p h⟩)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
