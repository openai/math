module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur

/-!
# Lists and sequences
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

variable {α β : Type*}

/-- A sequence of lists approaches a fixed list, varying slotwise by `R`.
More precisely: eventually the lists have the correct length, and each
varying slot can be represented, up to eventual equality, by a sequence
related by `R` to its nominal value. (So we don't need `R` itself to
respect eventual equality.)
For induction on evidence, use `CvList R @l L` (explicit @). -/
inductive CvList (R : (ℋ α) → β → Prop) : (ℋ (List α)) → List β → Prop
  | nil' {l : ℋ (List α)} (he : Ev (l = [])) : CvList R @l []
  | cons' {x : ℋ α} {y : β} {ys : List β} {xs l : ℋ (List α)}
      (h : R x y) (hs : CvList R @xs ys) (he : Ev (l = x :: xs)) : CvList R @l (y :: ys)

namespace CvList

variable {γ δ : Type*} {R T : (ℋ α) → β → Prop} {S : (ℋ γ) → δ → Prop}
  {x : ℋ α} {y : β} {l l' : ℋ (List α)} {L : List β}

theorem nil : CvList R [] [] :=
  .nil' (by evt []; rfl)

theorem cons (h : R x y) (hl : CvList R @l L) : CvList R (x :: l) (y :: L) :=
  .cons' h hl (by evt []; rfl)

theorem congr (h : CvList R @l L) (he : Ev (l = l')) : CvList R @l' L := by
  cases h with
  | nil' h => exact .nil' (by evt [he, h]; exact he.symm.trans h)
  | cons' h hs hl => exact .cons' h hs (by evt [he, hl]; exact he.symm.trans hl)

theorem length (h : CvList R @l L) : Ev (l.length = L.length) := by
  induction h with
  | nil' h => evt [h]; simp [h]
  | cons' _ _ he ih => evt [he, ih]; simp only [he, List.length_cons, ih]

theorem map_mem (f : ℋ (α → γ)) (g : β → δ) (h : CvList R @l L)
    (hm : ∀ (x : ℋ α) y, R x y → Ev (x ∈ l) → y ∈ L → S (f x) (g y)) :
    CvList S (l.map f) (L.map g) := by
  induction h with
  | nil' h => exact .nil' (by evt [h]; simp [h])
  | @cons' x y ys xs _ h _ he ih =>
    have hx := hm x y h (by evt [he]; simp [he]) List.mem_cons_self
    have hxs := ih fun a b hab ha hb =>
      hm a b hab (by evt [he, ha]; simp [he, ha]) (List.mem_cons_of_mem _ hb)
    exact .cons' hx hxs (by evt [he]; simp [he])

theorem mono_mem (h : CvList R @l L)
    (hm : ∀ (x : ℋ α) y, R x y → Ev (x ∈ l) → y ∈ L → T x y) : CvList T l L := by
  simpa only [List.map_id] using h.map_mem (S := T) id id hm

theorem mono (h : CvList R @l L) (hm : ∀ (x : ℋ α) y, R x y → T x y) : CvList T l L :=
  h.mono_mem fun x y hxy _ _ => hm x y hxy

theorem const {R : (ℋ α) → α → Prop} (L : List α)
    (h : ∀ x : α, x ∈ L → R x x) : CvList R L L := by
  induction L with
  | nil => exact nil
  | cons x xs ih =>
    exact cons (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

end CvList

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
