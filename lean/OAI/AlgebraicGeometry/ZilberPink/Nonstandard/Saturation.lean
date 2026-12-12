module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Context
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range

/-!
# Countable saturation

Also supports many mixtures of predicates.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace Core

open Filter Trace Raw

universe u v

/-- Representability on a type of coded values. -/
def Encoded (w : World) (A : Box.{u} w) (p : A.T → Prop) : Prop :=
  ∃ (a b : Tm Sym) (param : w.raw.R),
    ∀ r, (∃ x, A.enc x = r ∧ p x) ↔ w.raw.eval r param a = w.raw.eval r param b

lemma saturation (w : World) (hw : w.raw.Saturated)
    (A : Box.{u} w)
    (ι : Type v) [Countable ι] (p : ι → A.T → Prop)
    (hp : ∀ i, Encoded w A (p i)) (h : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, p i x) :
    ∃ x, ∀ i, p i x := by
  classical
  cases isEmpty_or_nonempty ι
  · obtain ⟨x,_⟩ := h ∅
    exact ⟨x, isEmptyElim⟩
  obtain ⟨i,hi⟩ := exists_surjective_nat ι
  choose a b param prop using hp

  have h' : ∀ k, ∃ r, ∀ j < k,
      w.raw.eval r (param (i j)) (a (i j)) = w.raw.eval r (param (i j)) (b (i j)) := by
    intro k
    obtain ⟨x,hx⟩ := h ((Finset.range k).image i)
    exact ⟨_, fun j hj => (prop _ _).1 ⟨x,rfl,hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))⟩⟩
  obtain ⟨r,hr⟩ := hw (a ∘ i) (b ∘ i) (param ∘ i) h'
  obtain ⟨x,hx,_⟩ := (prop (i 0) _).2 (hr 0)
  refine ⟨x, ?_⟩
  intro z
  obtain ⟨j,rfl⟩ := hi z
  obtain ⟨x',hx',hp'⟩ := (prop (i j) _).2 (hr j)
  rwa [A.inj (hx.trans hx'.symm)]

theorem encoded (Γ : Ctx.{u}) (A : Ty.{u,v} Γ) (p : Form (ext Γ A))
    (ha : HasTy Γ A) (hp : HasForm (ext Γ A) p) :
    ∀ᶠ w in World.good, ∀ x,
      Encoded w (A w x) (fun y => p w ⟨x,y⟩) := by
  apply World.good_le
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := Rel.and ha ((Fn.enc.act s).eq .unit)
  filter_upwards [hs,ht] with w hs ht x
  refine ⟨.act t (.pair .y .x),.unit,(Γ w).enc x, ?_⟩
  intro r
  apply Iff.trans _ (ht (x,r))
  constructor
  · rintro ⟨y,rfl,h⟩; exact ⟨⟨y,rfl⟩,(hs ⟨x,y⟩).1 h⟩

  · rintro ⟨⟨y,hy⟩,h⟩
    change (A w x).enc y = r at hy
    refine ⟨y,hy,(hs ⟨x,y⟩).2 ?_⟩
    change w.raw.act s (w.raw.pair _ ((A w x).enc y)) = _
    rw [hy]
    exact h

end Core
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
