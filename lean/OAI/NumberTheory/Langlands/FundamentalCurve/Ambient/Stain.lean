module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Catenation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display.Inside

/-!
Check membership on site sightings; compatibility across dense bridges.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Display
variable {k l m : Type} [Field k] [Field l] [Field m]
variable {D : Display k} {E : Display l} {B : Display m}

/-- Sightings of a proposed section (over some domain) on site tests. -/
abbrev Stain (D : Display k) := (X : D.Test) → X.base.unop → Prop

namespace Stain

/-- Sightings are in the ideal. -/
def In (P : Stain D) (I : D.Eqn) : Prop :=
  ∀ X x, P X x → x ∈ I.on X

/-- Domain is within the open. -/
def Within (P : Stain D) (U : D.Patch) : Prop :=
  ∀ X x, P X x → U.truth X

/-- Detecting membership at a test. -/
structure Detects (P : Stain D) (X : D.Test) (x : X.base.unop) : Prop where
  mem (I : D.Eqn) : In P I ↔ x ∈ I.on X
  within (U : D.Patch) : Within P U ↔ U.truth X

theorem detects [IsSite D] (P : Stain D) (X : D.Test) (x : X.base.unop)
    (s : P X x) (all : ∀ Y y, P Y y → ∃ f : Y ⟶ X, coeff (baseMap f) x = y) :
    Detects P X x where
  mem I := by
    refine ⟨fun h => h _ _ s,fun h Y y hy => ?_⟩
    obtain ⟨f,rfl⟩ := all Y y hy
    exact I.ordinary.pull f h
  within U :=
    ⟨fun h => h _ _ s,fun h Y y hy => U.isLocus.pull (all Y y hy).choose h⟩

/-- Two sightings agree on membership. -/
structure Coheres (P : Stain D) (Q : Stain E) (r : TraceIso D E) : Prop where
  mem (I : D.Eqn) : In P I ↔ In Q (r.eqn I)
  within (U : D.Patch) : Within P U ↔ Within Q (r.patch U)

def Stable (P : Stain D) : Prop :=
  ∀ {X Y} (f : X ⟶ Y) {y}, P Y y → P X (coeff (baseMap f) y)

variable {e : Retag k m} {d : Retag l m}
variable {i : View e D B} {j : View d E B}

def Along (s : Stain B) (i : View e D B) (p : Stain D) : Prop :=
  ∀ X x, s (i.obj X) x ↔ p X x

variable [IsSite D] [IsSite E] [IsSite B]
variable [IsDenseView i] [IsDenseView j]
variable {s : Stain B} {p : Stain D} {q : Stain E}

lemma Stable.follow (hs : Stable s) (h : Along s i p) :
    Coheres s p (overView i) where
  mem I := by
    refine ⟨fun a X x hx => a _ _ ((h X x).2 hx),fun b Y y hy => I.ordinary.loc ?_⟩
    refine (i.hit Y).mono ?_
    rintro _ _ ⟨X,g,f,rfl⟩
    rw [baseMap_comp]
    exact I.ordinary.pull g (b X _ ((h X _).1 (hs f hy)))
  within U := by
    refine ⟨fun a X x hx => a _ _ ((h X x).2 hx),fun b Y y hy => U.isLocus.loc ?_⟩
    refine (i.hit Y).mono ?_
    rintro _ _ ⟨X,g,f,rfl⟩
    exact U.isLocus.pull g (b X _ ((h X _).1 (hs f hy)))

lemma Stable.simultaneous (hs : Stable s) (h : Along s i p) (k : Along s j q) :
    Coheres p q (across i j) where
  mem I := by
    obtain ⟨I,rfl⟩ := (Eqn.view_bijective i).2 I
    rw [across_eqn]
    exact ((hs.follow h).mem I).symm.trans ((hs.follow k).mem I)
  within U := by
    obtain ⟨U,rfl⟩ := (Patch.view_bijective i).2 U
    rw [across_patch]
    exact ((hs.follow h).within U).symm.trans ((hs.follow k).within U)

lemma Stable.detects (hs : Stable s) (h : Along s i p) {X : D.Test} {x : X.base.unop}
    (t : Detects s (i.obj X) x) : Detects p X x where
  mem I := by
    obtain ⟨I,rfl⟩ := (Eqn.view_bijective i).2 I
    exact ((hs.follow h).mem I).symm.trans (t.mem I)
  within U := by
    obtain ⟨U,rfl⟩ := (Patch.view_bijective i).2 U
    exact ((hs.follow h).within U).symm.trans (t.within U)
