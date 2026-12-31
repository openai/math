module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMap
public import OAI.NumberTheory.Langlands.CutsPi

/-!
# Representing families of cuts by cuts on a product system

Precisely those families uniformly bounded in coordinates are represented.
Evaluation `ev` is an abbreviation for `map` along the projection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
variable {ι : Type} {S : ι → PP Mat} {T : PP Mat} {a : Mat}

/-- Predicate projection. -/
def evHom (S : ι → PP Mat) (i : ι) : (PP.pi S).Hom (S i) :=
  RawPP.proj (fun i => (S i).toRawPP) i

@[simp] theorem evHom_app (i : ι) (p : (PP.pi S).pred a) : evHom S i p = p i := rfl

/-- Evaluate at a coordinate. -/
abbrev Cut.ev (i : ι) (X : Cut (PP.pi S)) : Cut (S i) := X.map (evHom S i)

/-- Evaluate at a coordinate. -/
abbrev Ivl.ev (i : ι) (I : Ivl (PP.pi S)) : Ivl (S i) := I.map (evHom S i)

namespace Cut
variable {X Y : Cut (PP.pi S)} {I J : Ivl (PP.pi S)}

example (i : ι) : (X ≫ₖ Y).ev i = X.ev i ≫ₖ Y.ev i := by simp

theorem le_ev_iff : X ≤ Y ↔ ∀ i, X.ev i ≤ Y.ev i := by
  obtain ⟨a, e, p, q, rfl, rfl⟩ := exists_joint X Y
  simp only [map_place, place_le_place, evHom_app]
  rfl

theorem eq_ev_iff : X = Y ↔ ∀ i, X.ev i = Y.ev i := by
  rw [le_antisymm_iff, le_ev_iff, le_ev_iff, ← forall_and]
  exact forall_congr' fun _ => le_antisymm_iff.symm

theorem le_of_ev (h : ∀ i, X.ev i ≤ Y.ev i) : X ≤ Y := le_ev_iff.mpr h
theorem ev_ext (h : ∀ i, X.ev i = Y.ev i) : X = Y := eq_ev_iff.mpr h

theorem in_ev_iff {s} : X.In s ↔ ∀ i, (X.ev i).In s := by
  classical
  constructor
  · exact fun h i => h.map _
  intro h
  let K := X.keys.filter (· ∈ s)
  suffices X.In K from this.mono (fun _ hk => (Finset.mem_filter.mp hk).2)
  rw [← le_axis]
  apply le_of_ev
  intro i
  simp only [Cut.map_axis, le_axis, in_iff]
  have hi : (X.ev i).In X.keys := X.in_keys.map _
  exact fun k hk => Finset.mem_filter.mpr ⟨in_iff.mp hi hk, in_iff.mp (h i) hk⟩

theorem bare_ev_iff : X.Bare ↔ ∀ i, (X.ev i).Bare := in_ev_iff

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.has_ev_iff :
    I.Has X ↔ ∀ i, (I.ev i).Has (X.ev i) := by
  rw [Ivl.Has, le_ev_iff, le_ev_iff, ← forall_and]; rfl

theorem rel_ev_iff :
    X.Rel I J ↔ ∀ i, (X.ev i).Rel (I.ev i) (J.ev i) := by
  rw [Rel, Ivl.has_ev_iff]
  simp only [Ivl.map_prod, Rel]

theorem hom_ev_iff :
    X.Hom I J ↔ ∀ i, (X.ev i).Hom (I.ev i) (J.ev i) := by
  constructor
  · exact fun h i => h.map _
  intro h
  refine ⟨rel_ev_iff.mpr (fun i => (h i).rel), ev_ext (fun i => ?_), ev_ext (fun i => ?_)⟩
  · simpa only [Cut.map_dom, Ivl.map_hi] using (h i).dom
  · simpa only [Cut.map_mulVal, Ivl.map_lo] using (h i).mulVal

theorem iso_ev_iff :
    X.Iso I J ↔ ∀ i, (X.ev i).Iso (I.ev i) (J.ev i) := by
  constructor
  · exact fun h i => h.map _
  intro h
  refine ⟨hom_ev_iff.mpr (fun i => (h i).hom), hom_ev_iff.mpr (fun i => ?_)⟩
  simpa only [Cut.map_rev] using (h i).rev_hom

/-- A uniformly coordinate-bounded family lifts. -/
theorem exists_ev (f : ∀ i, Cut (S i)) {K : Finset Key}
    (h : ∀ i, (f i).In K) :
    ∃ X : Cut (PP.pi S), ∀ i, X.ev i = f i := by
  let e := Frame.keys K
  refine ⟨place e (fun i => shadow e (f i)), fun i => ?_⟩
  simp only [map_place, evHom_app]
  apply place_shadow
  simpa [e] using h i

theorem exists_ev_le (f : ∀ i, Cut (S i)) (h : ∀ i, f i ≤ Y.ev i) :
    ∃ X : Cut (PP.pi S), ∀ i, X.ev i = f i :=
  exists_ev f (fun i => (Y.in_keys.map _).of_le (h i))

end Cut

namespace Ivl
variable {I J : Ivl (PP.pi S)}

theorem eq_ev_iff : I = J ↔ ∀ i, I.ev i = J.ev i := by
  constructor
  · rintro rfl _; rfl
  intro h
  exact Ivl.ext (Cut.ev_ext fun i => congrArg Ivl.lo (h i))
    (Cut.ev_ext fun i => congrArg Ivl.hi (h i))

theorem ev_ext (h : ∀ i, I.ev i = J.ev i) : I = J := eq_ev_iff.mpr h

theorem in_ev_iff {s} : I.In s ↔ ∀ i, (I.ev i).In s := Cut.in_ev_iff

theorem bare_ev_iff : I.Bare ↔ ∀ i, (I.ev i).Bare := Cut.bare_ev_iff

theorem exists_ev (f : ∀ i, Ivl (S i)) {K : Finset Key}
    (h : ∀ i, (f i).In K) :
    ∃ I : Ivl (PP.pi S), ∀ i, I.ev i = f i := by
  obtain ⟨Y, hY⟩ := Cut.exists_ev (fun i => (f i).hi) h
  obtain ⟨X, hX⟩ := Cut.exists_ev (fun i => (f i).lo)
    (fun i => Cut.In.of_le (h i) (f i).le)
  have hXY : X ≤ Y := Cut.le_of_ev fun i => by rw [hX, hY]; exact (f i).le
  exact ⟨⟨X, Y, hXY⟩, fun i => Ivl.ext (hX i) (hY i)⟩

theorem exists_has_ev (f : ∀ i, Cut (S i)) (h : ∀ i, (I.ev i).Has (f i)) :
    ∃ X : Cut (PP.pi S), I.Has X ∧ ∀ i, X.ev i = f i := by
  obtain ⟨X, hX⟩ := Cut.exists_ev_le f (Y := I.hi) (fun i => (h i).2)
  exact ⟨X, has_ev_iff.mpr (fun i => by rw [hX]; exact h i), hX⟩

end Ivl

/-- Bundle maps into a product. -/
def piHom (F : ∀ i, T.Hom (S i)) : T.Hom (PP.pi S) :=
  RawPP.Hom.pi (S := fun i => (S i).toRawPP) F

@[simp] theorem piHom_app (F : ∀ i, T.Hom (S i)) (p : T.pred a) (i) :
    piHom F p i = F i p := rfl

@[simp] theorem Cut.ev_map_piHom (F : ∀ i, T.Hom (S i)) (X : Cut T) (i : ι) :
    (X.map (piHom F)).ev i = X.map (F i) := by
  rw [Cut.ev, ← Cut.map_comp]
  rfl

@[simp] theorem Ivl.ev_map_piHom (F : ∀ i, T.Hom (S i)) (I : Ivl T) (i : ι) :
    (I.map (piHom F)).ev i = I.map (F i) := by
  rw [Ivl.ev, ← Ivl.map_comp]
  rfl

/-- Repeat a cut. -/
abbrev Cut.rep (ι : Type) (X : Cut T) : Cut (PP.pi fun _ : ι => T) :=
  X.map (piHom fun _ => .id T.toRawPP)

/-- Repeat an interval. -/
abbrev Ivl.rep (ι : Type) (I : Ivl T) : Ivl (PP.pi fun _ : ι => T) :=
  I.map (piHom fun _ => .id T.toRawPP)

example (X : Cut T) (i : ι) : (X.rep ι).ev i = X := by simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
