module

public import OAI.CategoryTheory.Langlands.Dock
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Ports

The fully faithful left adjoint to local evaluation in the mono comma category.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.CategoryTheory.Langlands.Dock

open scoped Ac

variable {I : Type} {C : Ac.{0}} {D : I → Ac.{0}} [∀ i, Abel (D i)]
    {W : ∀ i, AF C (D i)}

structure Supported (i : I) (X : cat W) : Prop where
  rowZero : IsZeroA (row W X)
  off {j} (hne : j ≠ i) : IsZeroA (loc W j X)

namespace Supported

variable {i : I} {X Y : cat W} (h : Supported i X)

include h

theorem ext {f g : Mor X Y} (e : (loc W i).map f = (loc W i).map g) : f = g := by
  apply Dock.ext
  · exact (h.rowZero.eq_from _).trans (h.rowZero.eq_from _).symm
  · intro j
    by_cases he : j = i
    · rwa [he]
    · exact ((h.off he).eq_from _).trans ((h.off he).eq_from _).symm

open Classical in
theorem exists_map (u : Mor (loc W i X) (loc W i Y)) :
    ∃ f : Mor X Y, (loc W i).map f = u := by
  let w (j : I) : Mor (loc W j X) (loc W j Y) :=
    if hj : i = j then hj ▸ u else 0
  refine ⟨arrow 0 w ?_, ?_⟩
  · intro j
    rw [AF.map_zero, Mor.zero_seq]
    exact (((W j).map_isZero h.rowZero).eq_from _).symm
  · simp [arrow_loc, w]

def realize (u : Mor (loc W i X) (loc W i Y)) : Mor X Y :=
  (h.exists_map u).choose

theorem realize_map (u : Mor (loc W i X) (loc W i Y)) :
    (loc W i).map (h.realize u) = u :=
  (h.exists_map u).choose_spec

def iso (k : Supported i Y) (e : IsoA (loc W i X) (loc W i Y)) : IsoA X Y :=
  ⟨h.realize e.hom, k.realize e.inv, h.ext (by simp [realize_map]),
    k.ext (by simp [realize_map])⟩

theorem iso_map (k : Supported i Y) (e) :
    (loc W i).map (h.iso k e).hom = e.hom :=
  h.realize_map _

universe u

omit h

variable {B : Ac.{u}} {F G : AF B (cat W)}
    (hf : ∀ x, Supported i (F x)) (hg : ∀ x, Supported i (G x))
    (e : AI (F.seq (loc W i)) (G.seq (loc W i)))

def ai : AI F G where
  app x := (hf x).iso (hg x) (e.app x)
  natural {x y} f := (hf x).ext <| by
    rw [AF.map_seq, AF.map_seq, iso_map, iso_map]
    exact e.natural f

theorem ai_map (x) :
    (loc W i).map ((ai hf hg e).app x).hom = (e.app x).hom :=
  (hf x).iso_map (hg x) _

end Supported

variable (W)

/-- Copy of a local category. -/
structure Port (i : I) where
  put : AF (D i) (cat W)
  supp x : Supported i (put x)
  idLoc : AI (put.seq (loc W i)) (.id _)

namespace Port

private def zeros (X Y : Ac) : AF X Y where
  obj _ := 0
  map _ := 0
  map_aid _ := (Mor.aid_zero _).symm
  map_seq _ _ := (Mor.zero_seq ..).symm
  map_add _ _ := (add_zero _).symm

instance (i : I) : Nonempty (Port W i) := by
  classical
  let lane (j : I) : AF (D i) (D j) :=
    if hij : i = j then by subst j; exact .id _ else zeros _ _
  refine ⟨(AF.pi lane).seq (shore W), ?_, ?_⟩
  · intro x
    refine ⟨IsZeroA.zero _, fun {j} hne => ?_⟩
    change IsZeroA (lane j x)
    rw [show lane j = zeros .. from dite_eq_right (Ne.symm hne)]
    exact IsZeroA.zero _
  · apply AI.ofEq
    change lane i = _
    simp [lane]

variable {W} {i : I} (p : Port W i)

def counit : AT ((loc W i).seq p.put) (.id _) where
  app X := (p.supp _).realize (p.idLoc.app (loc W i X)).hom
  natural {X Y} f := (p.supp _).ext <| by
    rw [AF.map_seq, AF.map_seq, Supported.realize_map, Supported.realize_map]
    exact p.idLoc.natural ((loc W i).map f)

theorem counit_map (X) : (loc W i).map (p.counit.app X) = (p.idLoc.app _).hom :=
  (p.supp _).realize_map _

def beam {X} (U : Sb (loc W i X)) : Mor (p.put U.obj) X :=
  p.put.map U.incl ≫ₐ p.counit.app X

theorem beam_map {X} (U : Sb (loc W i X)) :
    (loc W i).map (p.beam U) = (p.idLoc.app U.obj).hom ≫ₐ U.incl := by
  rw [beam, AF.map_seq, counit_map]
  exact p.idLoc.natural _

theorem beam_range {X} (U : Sb (loc W i X)) :
    ((loc W i).map (p.beam U)).range = U := by
  rw [beam_map, (p.idLoc.app _).hom_epic.range_seq, Sb.range_incl]

theorem beam_range_off {X} (U : Sb (loc W i X)) {j} (h : j ≠ i) :
    ((loc W j).map (p.beam U)).range = ⊥ := by
  rw [((p.supp U.obj).off h).eq_from ((loc W j).map _), Mor.range_zero]

end Port

end OAI.CategoryTheory.Langlands.Dock

namespace OAI.CategoryTheory.Langlands

open scoped Ac

/-- A finite family can be collected into one arrow giving the same
image under any additive realization. -/
theorem exists_image_stack {I : Type*} {C : Ac} {Y : I → C} {X : C}
    (s : Finset I) (f : ∀ i, Mor (Y i) X) :
    ∃ Z, ∃ g : Mor Z X, ∀ {D : Ac} [Abel D] (F : AF C D),
      (F.map g).range = s.sup (fun i => (F.map (f i)).range) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨X, 0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨Z,g,h⟩ := ih
    refine ⟨_, bip.desc (f i) g, fun F => ?_⟩
    rw [← (F.bipIso _ _).inv_epic.range_seq, AF.bipIso_desc, bip.range_desc,
      Finset.sup_insert, h]

namespace Dock.Port

variable {I : Type} [Fintype I] {C : Ac.{0}} {D : I → Ac.{0}} [∀ i, Abel (D i)]
    {W : ∀ i, AF C (D i)} (p : ∀ i, Port W i) {X : cat W}
    (U : ∀ i, Sb (loc W i X))

theorem stack {B : Ac.{0}} [Abel B] (F : AF (cat W) B) :
    ∃ Z, ∃ g : Mor Z X,
      (∀ j, ((loc W j).map g).range = U j) ∧
      (F.map g).range = Finset.univ.sup fun i =>
        (F.map ((p i).counit.app X)).push (((p i).put.seq F).sub (U i)) := by
  obtain ⟨Z,g,h⟩ := exists_image_stack Finset.univ (fun i => (p i).beam (U i))
  refine ⟨Z,g,fun j => ?_,?_⟩
  · rw [h]
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · by_cases hj : j = i
      · rw [hj, beam_range]
      · rw [beam_range_off _ _ hj]; exact bot_le
    · exact Finset.le_sup_of_le (Finset.mem_univ j) ((p j).beam_range (U j)).ge
  · rw [h]
    refine congrArg _ (funext fun i => ?_)
    rw [beam, AF.map_seq, Mor.range_seq]; rfl

end Dock.Port

end OAI.CategoryTheory.Langlands
