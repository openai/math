module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarCore

/-!
# Plans to extend scalar systems

At a new twist D we specify a valid summand of the sections at an
old upper bound U. The plan can specify many such summands (possibly
at different upper bounds). We require that the summands nest
after mapping to any common upper bound.

In families we require *some* choice of an old upper bound and
an idempotent, pointwise valid. This requirement is at every support
containing that of the new family. We do not require choices
compatible with reindexing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log

variable {C D : Type*} [Category* C] [Category* D]
variable {X Y Z A B : C}

/-- Range inclusion by an actual factorization (principal sieve
inclusion). -/
def RangeLE (f : X ⟶ A) (g : Y ⟶ A) : Prop :=
  ∃ h, h ≫ g = f

/-- Factorization both ways. -/
def SameRange (f : X ⟶ A) (g : Y ⟶ A) : Prop :=
  RangeLE f g ∧ RangeLE g f

variable {f : X ⟶ A} {g : Y ⟶ A} {k : Z ⟶ A}

namespace RangeLE

lemma refl (f : X ⟶ A) : RangeLE f f := ⟨_, Category.id_comp _⟩

lemma trans (h : RangeLE f g) (j : RangeLE g k) : RangeLE f k := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := j
  exact ⟨_, Category.assoc a b k⟩

lemma comp (h : RangeLE f g) (l : A ⟶ B) : RangeLE (f ≫ l) (g ≫ l) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, (Category.assoc a g l).symm⟩

lemma cancel (l : A ⟶ B) [Mono l] (h : RangeLE (f ≫ l) (g ≫ l)) : RangeLE f g := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, (cancel_mono l).mp ((Category.assoc ..).trans ha)⟩

lemma map (h : RangeLE f g) (F : C ⥤ D) : RangeLE (F.map f) (F.map g) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, (F.map_comp a g).symm⟩

lemma of_idem {p : A ⟶ A} (h : f ≫ p = f) : RangeLE f p := ⟨f, h⟩

lemma idem {p : A ⟶ A} (h : RangeLE f p) (hp : p ≫ p = p) : f ≫ p = f := by
  obtain ⟨a, rfl⟩ := h
  rw [Category.assoc, hp]

lemma via (h : RangeLE f g) {r : A ⟶ Y} (hr : g ≫ r = 𝟙 _) : f ≫ r ≫ g = f := by
  obtain ⟨a, rfl⟩ := h
  rw [Category.assoc, ← Category.assoc g, hr, Category.id_comp]

end RangeLE

namespace SameRange

lemma refl (f : X ⟶ A) : SameRange f f := ⟨.refl _, .refl _⟩

lemma symm (h : SameRange f g) : SameRange g f := ⟨h.2, h.1⟩

lemma trans (h : SameRange f g) (j : SameRange g k) : SameRange f k :=
  ⟨h.1.trans j.1, j.2.trans h.2⟩

lemma comp (h : SameRange f g) (l : A ⟶ B) : SameRange (f ≫ l) (g ≫ l) :=
  ⟨h.1.comp l, h.2.comp l⟩

lemma cancel (l : A ⟶ B) [Mono l] (h : SameRange (f ≫ l) (g ≫ l)) : SameRange f g :=
  ⟨h.1.cancel l, h.2.cancel l⟩

lemma map (h : SameRange f g) (F : C ⥤ D) : SameRange (F.map f) (F.map g) :=
  ⟨h.1.map F, h.2.map F⟩

lemma pre_iso (a : X ⟶ Y) [IsIso a] (g : Y ⟶ A) : SameRange (a ≫ g) g :=
  ⟨⟨a, rfl⟩, ⟨_, IsIso.inv_hom_id_assoc a g⟩⟩

lemma of_retract {r : A ⟶ X} (h : f ≫ r = 𝟙 _) : SameRange f (r ≫ f) :=
  ⟨⟨f, by rw [← Category.assoc, h, Category.id_comp]⟩, ⟨r, rfl⟩⟩

end SameRange

end BSD.Log

namespace BSD.P2
open CategoryTheory Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}
variable {G H : Layout A P S r} {L : Plot R} {M : Support A R}
variable {ι : Type} {b : Budget ι} {Ω : ι → Set A}

namespace ScalarCore

variable {D U : Twist A P S} {W : ScalarCore G L M} {V : ScalarCore H L M} {h : G ≤ H}

namespace Eqv

variable (e : (V.restrict h).Eqv W)

/-- Include into sections at an old upper bound. -/
def rawInc (hD : H.Good D) (hU : G.Good U) (hu : D ≤ U) :
    V.raw hD ⟶ W.raw hU :=
  V.rawMap hD (h.good hU) hu ≫ e.rawApp hU

instance (hD : H.Good D) (hU : G.Good U) (hu : D ≤ U) : IsSplitMono (e.rawInc hD hU hu) := by
  unfold rawInc
  infer_instance

@[simp] lemma rawInc_self (hU : G.Good U) : e.rawInc (h.good hU) hU le_rfl = e.rawApp hU := by
  rw [rawInc, V.rawMap_id, Category.id_comp]

@[reassoc] lemma rawInc_in {E} (hD : H.Good D) (hE : H.Good E) (hU : G.Good U)
    (i : D ≤ E) (j : E ≤ U) :
    V.rawMap hD hE i ≫ e.rawInc hE hU j = e.rawInc hD hU (i.trans j) :=
  V.rawMap_comp_assoc _ _ _ _ _ _

@[reassoc] lemma rawInc_out {Z} (hD : H.Good D) (hU : G.Good U) (hZ : G.Good Z)
    (i : D ≤ U) (j : U ≤ Z) :
    e.rawInc hD hU i ≫ W.rawMap hU hZ j = e.rawInc hD hZ (i.trans j) := by
  rw [rawInc, Category.assoc, ← e.naturality]
  exact V.rawMap_comp_assoc ..

def inc {D U} (d : H.Fits b Ω D) (u : G.Fits b Ω U) (i : D ≤ U) :
    V.obj d ⟶ W.obj u :=
  V.map d (h.fits u) i ≫ e.app u

@[simp] lemma raw_inc {D U} (d : H.Fits b Ω D) (u : G.Fits b Ω U) (i : D ≤ U) (j) :
    (e.inc d u i).raw j = e.rawInc (d.good j) (u.good j) (i j) := rfl

instance {D U} (d : H.Fits b Ω D) (u : G.Fits b Ω U) (i : D ≤ U) :
    IsSplitMono (e.inc d u i) := by
  unfold inc
  infer_instance

end Eqv

/-- Plan for extending W from G to H. To use, we will also need
`G.HasBounds`; and, to extend external products too, compatibility
of valid summands with external products. -/
structure Plan (W : ScalarCore G L M) (h : G ≤ H) where
  Valid : ∀ {D U}, H.Good D → (hU : G.Good U) → D ≤ U → (W.raw hU ⟶ W.raw hU) → Prop
  idem : ∀ {D U} {hD : H.Good D} {hU : G.Good U} {i : D ≤ U} {p},
    Valid hD hU i p → p ≫ p = p
  id : ∀ {U} (hU : G.Good U), Valid (h.good hU) hU le_rfl (𝟙 _)
  nest : ∀ {D E U V} {hD : H.Good D} {hE : H.Good E}
    {hU : G.Good U} {hV : G.Good V} {i : D ≤ U} {j : E ≤ V} {p q},
    Valid hD hU i p → Valid hE hV j q → D ≤ E →
    ∀ {Z} (hZ : G.Good Z) (a : U ≤ Z) (b : V ≤ Z),
    RangeLE (p ≫ W.rawMap hU hZ a) (q ≫ W.rawMap hV hZ b)
  exists_valid : ∀ {ι : Type} {b : Budget ι} {Ω D} (d : H.Fits b Ω D),
    ∃ U, ∃ u : G.Fits b Ω U, ∃ i : D ≤ U, ∃ p : W.obj u ⟶ W.obj u,
      ∀ j, Valid (d.good j) (u.good j) (i j) (p.raw j)

/-- An extension realizes the plan if the new sections have exactly
the prescribed images in old sections. -/
def Plan.Realizes (T : Plan W h) (e : (V.restrict h).Eqv W) : Prop :=
  ∀ ⦃D U⦄ ⦃hD : H.Good D⦄ ⦃hU : G.Good U⦄ ⦃i : D ≤ U⦄ ⦃p⦄,
    T.Valid hD hU i p → SameRange (e.rawInc hD hU i) p

end ScalarCore

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
