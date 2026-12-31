module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Iris
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Swatch
public import OAI.NumberTheory.Langlands.BlochKato.Section.Symmetry
import OAI.NumberTheory.Langlands.BlochKato.Pump.Thrift

/-!
# Nozzle: cut-level interface for contacts

In pressure with band emissions, a positive finite score may be moved
by symmetries depending on the cell. Likewise for measurements at
phases of a belt's matches; one score gives a whole shower of symmetric
scores there (the ranges of interest will be finite).
`Coals` is the cut-level version. For two bands at a valid belt,
a `Nozzle` realizes amongst such cuts all the contact laws needed
for pressure:

* a patch of good local geometries,
* upper/lower bounds on gaps via window readings,
* lower on mixed area for models storing the band moves.

All powers are comfortably oversized in the error direction.
This will serve as an internal interface to isolate the proof
of contact, one of the technically more involved components.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

open _root_.Filter

variable {ι κ : Type}

def relit (x y : F.Generic) : Prop :=
  x = y ∨ ∃ σ, D.radar.symm σ ∧ σ.generic x = y

def litBy (σ : F.Aut) (X Y : Score2 F.Generic) : Prop :=
  ∀ t, Y.ge t = σ.generic (X.ge t)

def relitScore (X Y : Score2 F.Generic) : Prop :=
  X = Y ∨ ∃ σ, D.radar.symm σ ∧ litBy σ X Y

structure Kindled (s : Scale) (X : Score2 F.Generic) : Prop where
  fit : D.Fit X (s 2)
  brief : Brief (s 2) X.toScore

structure Shower (s : Scale) (X : Score2 F.Generic) (f : ι → Score2 F.Generic) : Prop where
  root : D.Kindled s X
  each t : D.Kindled s (f t)
  like t : D.relitScore X (f t)
  finite : (Set.range f).Finite

structure Coals (s : Scale) (x : F.Generic) (f : ι → F.Generic) : Prop where
  root : D.Safe x (s 2)
  each t : D.Safe (f t) (s 2)
  like t : D.relit x (f t)
  finite : (Set.range f).Finite

structure Stores (b : Band B) (f : b.Cell → F.Generic) (M : F.Model) : Prop where
  filled : D.Filled b.D M
  tame : M.Tame
  le c : D.cup (b.d c) (f c) ≤ M

def dots (b : Band B) (f g : b.Cell → F.Generic) : ℝ :=
  b.p.expect fun c => rk (D.tint b.i (b.d c) (f c) ⊓ D.tint b.i (b.d c) (g c))

def dend (b : Band B) (f g : b.Cell → F.Generic) : ℝ :=
  b.p.expect fun c => gap (D.tint b.i (b.d c) (f c)) (D.tint b.i (b.d c) (g c))

variable (s : Scale) {b a : Band B} (w : Belt b a)

def holes (P : Patch w F.Generic) (f g : Sky G → F.Generic) :=
  w.air fun k => (P.color k).lack (f k) (g k)

def gleams (P : Patch w F.Generic) (f g : Sky G → F.Generic) :=
  w.air fun k => (P.color k).over (f k) (g k)

def Less (P : Patch w F.Generic) (o : Band B) (c : Sky G → o.Cell) (C : ℝ) : Prop :=
  ∀ ⦃x y f g⦄, D.Coals s x f → D.Coals s y g →
    holes w P (f ∘ c) (g ∘ c) ≤ C * D.dend o f g + s (-2000)

structure Nozzle (P : Patch w F.Generic) : Prop extends P.Good where
  invariant : ∀ᶠ k in w.weather, ∀ ⦃σ⦄, D.radar.symm σ → ∀ x y,
    (P.color k).over (σ.generic x) (σ.generic y) = (P.color k).over x y
  nonneg : ∀ᶠ k in w.weather, 0 ≤ (P.color k).total
  total : (w.air fun k => (P.color k).total) ≤ 1 + s (-2000)
  generic {x y f g} (hf : D.Coals s x f) (hg : D.Coals s y g) :
    holes w P f g ≤ (w.air fun k => (P.color k).total * gap (f k) (g k)) + s (-2000)
  left : D.Less s w P b w.l 1
  right : D.Less s w P a w.r 1
  third {o c C} (h : w.Third o c C) : D.Less s w P o c (C^2)
  reverse (h : w.Reverse s) {x y f g} (hf : D.Coals s x f) (hg : D.Coals s y g) :
    D.dend b f g ≤ holes w P (f ∘ w.l) (g ∘ w.l) + s (-2000)
  dots {x y f g} (hf : D.Coals s x f) (hg : D.Coals s y g) :
    D.dots b f g ≤ gleams w P (f ∘ w.l) (g ∘ w.l) + s (-2000)
  mixed (hi : w.low = false) {x y f g M N} (hf : D.Coals s x f) (hg : D.Coals s y g)
      (hm : D.Stores b f M) (hn : D.Stores a g N) :
    b.T * a.T * (gleams w P (f ∘ w.l) (g ∘ w.r) - s (-2000)) ≤
      D.pay (M ⊔ N) - D.pay M - D.pay N

/-- Availability of nozzles at every belt. -/
def Contacts : Prop :=
  ∀ ⦃s b a⦄ (w : Belt b a), w.Valid s → ∃ P, D.Nozzle s w P

/-! ## Helpers -/

variable {D s} {X Y : Score2 F.Generic} {f : ι → Score2 F.Generic}

lemma litBy.samples {σ} (h : litBy σ X Y) {p K} (hx : Samples p K X.toScore) :
    Samples p K Y.toScore :=
  hx.push _ h

lemma Kindled.shower (h : D.Kindled s X) : D.Shower s X (fun _ : ι => X) :=
  ⟨h, fun _ => h, fun _ => .inl rfl, (Set.finite_singleton _).subset (by rintro _ ⟨_, rfl⟩; rfl)⟩

lemma Shower.along (h : D.Shower s X f) (c : κ → ι) : D.Shower s X (f ∘ c) :=
  ⟨h.root, fun _ => h.each _, fun _ => h.like _, h.finite.subset (Set.range_comp_subset_range ..)⟩

lemma Shower.brief (h : D.Shower s X f) (i) : Brief (s 2) (f i).toScore := (h.each i).brief

lemma Shower.samples (h : D.Shower s X f) (i) :
    Samples (survey (s 2) X.toScore) (s 2) (f i).toScore := by
  rcases h.like i with rfl | ⟨_, _, l⟩
  · exact h.root.brief
  · exact l.samples h.root.brief

lemma Coals.along {x f} (h : D.Coals s x f) (c : κ → ι) : D.Coals s x (f ∘ c) :=
  ⟨h.root, fun _ => h.each _, fun _ => h.like _, h.finite.subset (Set.range_comp_subset_range ..)⟩

variable [F.Sound] [ChargeAPI]

lemma Shower.coals (h : D.Shower s X f) (t) :
    D.Coals s (X.ge t) (fun i => (f i).ge t) := by
  refine ⟨h.root.fit.cut t, fun i => (h.each i).fit.cut t, fun i => ?_, ?_⟩
  · rcases h.like i with rfl|⟨σ, m, l⟩
    · exact .inl rfl
    · exact .inr ⟨σ, m, (l t).symm⟩
  · exact (h.finite.image (fun x => x.ge t)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)

lemma Kindled.norm (h : D.Kindled s X) : dist X 0 ≤ s 2 :=
  bound_norm (s.nn _) ⟨(Score.constant_mono (neg_nonpos.mpr (s.nn _))).trans h.brief.range.1,
    h.brief.range.2⟩

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
