module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Page
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# View of formal faces

Interface between a Table on arbitrary axes incl auxiliary origin,
and a formal-face model on a sequence of ordinary axes.

We need formal-face universal property on each fixed face: a map into
the formal face is given by projections to all venues at that face
(i.e., stars with finite depth) compatible along all admitted turns.
Under face extension, these projections intertwine the corresponding
turns. Projections to the tiny stars already jointly monic.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open CategoryTheory Limits

variable {ι : Type} {k : Schedule ι}

structure Track (k : Schedule ι) where
  seq : ℕ ↪ ι
  lands (n : ℕ) : seq n ∈ k.regularAxes

namespace Track

variable (t : Track k) {I J : Finset ℕ}

abbrev face (I : Finset ℕ) : Finset ι := I.map t.seq

lemma sub (s : I ⊆ J) : t.face I ⊆ t.face J := Finset.map_subset_map.mpr s

lemma live (I) : (t.face I : Set ι) ⊆ k.axes := by
  intro i hi
  obtain ⟨n,_,rfl⟩ := Finset.mem_map.mp hi
  exact (t.lands n).1

lemma avoids (I) : k.o ∉ t.face I := by
  intro h
  obtain ⟨n,_,e⟩ := Finset.mem_map.mp h
  exact (t.lands n).2 e

/-- On-sequence short-star venue at face I. -/
structure At (I : Finset ℕ) (S : Venue k) : Prop where
  face : S.face = t.face I
  short : S.Short
  junk (i : ι) : i ∉ Set.range t.seq → S.wind i = fun _ => 0

abbrev Cell (I : Finset ℕ) := k.Cell (t.face I)

namespace At

variable {t} {S T : Venue k}

lemma avoids (a : t.At I S) : k.o ∉ S.face := a.face.symm ▸ t.avoids I

lemma root (a : t.At I S) : S.root ∈ t.face I := a.face ▸ S.root_mem

lemma nonempty (a : t.At I S) : I.Nonempty := by
  obtain ⟨n,h,_⟩ := Finset.mem_map.mp a.root
  exact ⟨n,h⟩

lemma repin (a : t.At I S) (n) : t.At I (S.repin n) := ⟨a.face,a.short,a.junk⟩

lemma turn (a : t.At I S) (b : t.At J T) (e : S.toAster ≤ T.toAster) : S.Turn T :=
  ⟨a.short,b.short,iff_of_false a.avoids b.avoids,e⟩

lemma sub [DecidableEq ι] (a : t.At I S) : t.face I ⊆ k.active S.face :=
  a.face.symm.subset.trans k.active_sub

lemma reads_of (a : t.At I S) {c : t.Cell I} {r m}
    (hr : r ∈ k.region c) (h : k.Meets S.toAster m r) :
    k.Reads S.toAster (k.region c) m := by
  suffices ∀ {U}, S.face = U → ∀ c : k.Cell U, r ∈ k.region c →
      k.Reads S.toAster (k.region c) m from this a.face c hr
  rintro _ rfl _ hr
  exact Schedule.Short.reads a.short hr h

lemma exists_reads (a : t.At I S) (c : t.Cell I) :
    ∃ m, k.Reads S.toAster (k.region c) m := by
  suffices ∀ {U}, S.face = U → ∀ c : k.Cell U,
      ∃ m, k.Reads S.toAster (k.region c) m from this a.face c
  rintro _ rfl c'
  exact ⟨_, Schedule.Short.reads_lift a.short c'⟩

end At

/-- Indices agree on this face up to the indicated translation. -/
def Shift (I : Finset ℕ) (m m' : ι → ℤ) (w : ℤ) : Prop :=
  ∀ i ∈ t.face I, m' i = m i + w

lemma Shift.symm {t : Track k} {m m' : ι → ℤ} {w} (h : t.Shift I m m' w) :
    t.Shift I m' m (-w) := by intro i hi; rw [h i hi]; omega

lemma Shift.reads {t : Track k} {m m' : ι → ℤ} {w U} {S : Venue k}
    (h : t.Shift I m m' w) (a : t.At I S) (r : k.Reads S.toAster U m) :
    k.Reads S.toAster U m' := by
  intro s n hs g i hi
  rw [r hs g hi, h i (a.face.subset hi), h S.root a.root]
  omega

lemma shift_of_reads {t : Track k} {m m' : ι → ℤ} {S : Venue k}
    (a : t.At I S) {U} (hh : k.Hits S.toAster U)
    (r : k.Reads S.toAster U m) (r' : k.Reads S.toAster U m') :
    t.Shift I m m' (m' S.root - m S.root) := by
  intro i hi
  have := r.uniq r' hh (a.face.symm.subset hi)
  omega

end Track

variable {C : Type*} [Category* C]

structure View (L : Ledger k C) (t : Track k) (F : Finset ℕ ⥤ C) where
  proj {I S} : t.At I S → (F.obj I ⟶ L.star S)
  square {I J S T} (s : I ⊆ J) (a : t.At I S) (b : t.At J T) (r : L.admits S T) :
    proj a ≫ L.step r = F.map (homOfLE s) ≫ proj b
  lift {I X} (f : ∀ S, t.At I S → (X ⟶ L.star S))
      (h : ∀ S T a b (r : L.admits S T), f S a ≫ L.step r = f T b) :
    ∃ g : X ⟶ F.obj I, ∀ S a, g ≫ proj a = f S a
  detect {I X} (f g : X ⟶ F.obj I)
      (h : ∀ S, Tiny S.toAster → ∀ a : t.At I S, f ≫ proj a = g ≫ proj a) : f = g

attribute [reassoc] View.square

namespace View

variable {L : Ledger k C} {t : Track k} {F : Finset ℕ ⥤ C} (v : View L t F)

def Compatible (α : L.Operator) (β : F ⟶ F) : Prop :=
  ∀ (I S) (a : t.At I S), β.app I ≫ v.proj a = v.proj a ≫ α.star S

include v in
lemma empty [HasZeroMorphisms C] : IsZero (F.obj ∅) := by
  rw [IsZero.iff_id_eq_zero]
  exact v.detect _ _ (fun _ _ a => False.elim (a.nonempty.ne_empty rfl))

end View

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
