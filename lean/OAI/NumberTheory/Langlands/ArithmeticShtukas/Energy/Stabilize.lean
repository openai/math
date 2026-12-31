module

public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.TriCat.TriBiprod
import OAI.NumberTheory.Langlands.MassSplit

/-! Stable cone calculus. A one-step triangular grading; matching cones by shears. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

open CategoryTheory Category Limits

variable {C : TriCat.{0}} {P X Y B : C}

def up (X : C) := (C.exists_susp X).choose

theorem shifted (X : C) : C.susp X (up X) := (C.exists_susp X).choose_spec

private theorem split {f : X ⟶ B} {i : B ⟶ Y} (t : C.tri f i) (h : f = 0) :
    Nonempty (Y ≅ B ⊞ up X) := by
  obtain ⟨_, r⟩ := t.rot (shifted _)
  obtain ⟨_, s⟩ := t.zero_iff.1.mp h
  exact ⟨(r.iso_biprod s).choose⟩

theorem cone_zero :
    Nonempty (C.coneObj (0 : X ⟶ B) ≅ B ⊞ up X) :=
  split (C.coneObj_tri _).choose_spec rfl

private theorem graph {z : X ⟶ B} {i : B ⟶ P} (t : C.tri z i) (p : B ⟶ Y) :
    ∃ j : Y ⊞ P ⟶ C.coneObj (z ≫ p), C.tri (biprod.lift p i) j := by
  obtain ⟨W, _, s⟩ := C.fiber (biprod.lift p i)
  obtain ⟨_, b, r, _, h⟩ := s.coct (C.biprod_tri ..)
    (j := z) (by rw [biprod.lift_snd]; exact t)
  have eq : z ≫ p = b := by simpa using h =≫ biprod.fst
  exact s.rot (r.susp (by rw [← eq]; exact (C.coneObj_tri _).choose_spec))

def Under (u : P ⟶ B) (z : X ⟶ B) : Prop := ∃ a, a ≫ z = u

private theorem kill {z : X ⟶ B} {i : B ⟶ Y} (t : C.tri z i)
    {u : P ⟶ B} (h : Under u z) : u ≫ i = 0 := by
  obtain ⟨_, rfl⟩ := h
  rw [assoc, t.comp, comp_zero]

theorem step {z : X ⟶ B} {u : P ⟶ B} (h : Under u z)
    {p : B ⟶ Y} (hz : u ≫ p = 0) :
    C.ext (C.coneObj u) ((Y ⊞ C.coneObj z) ⊞ up P) (C.coneObj (z ≫ p)) := by
  obtain ⟨_, t⟩ := C.coneObj_tri u
  obtain ⟨i, r⟩ := C.coneObj_tri z
  obtain ⟨_, s⟩ := graph r p
  obtain ⟨_, v⟩ := C.coneObj_tri (u ≫ biprod.lift p i)
  have e := split v (by ext <;> simp [hz, kill r h])
  exact (t.oct_ext s v).of_iso (.refl _) e.some (.refl _)

/-- Two arrows under each other have isomorphic cones up to shifted sources.
Think: shear on direct sum of sources. -/
theorem shear {z : X ⟶ B} {u : P ⟶ B} (h : Under u z) (g : Under z u) :
    Nonempty ((C.coneObj u ⊞ up X) ≅ (C.coneObj z ⊞ up P)) := by
  obtain ⟨i, r⟩ := C.coneObj_tri u
  obtain ⟨j, t⟩ := C.coneObj_tri z
  obtain ⟨a, v⟩ := graph t i
  obtain ⟨_, s⟩ := graph r j
  let b := biprod.braiding (C.coneObj u) (C.coneObj z)
  have v' : C.tri (biprod.lift j i) (b.inv ≫ a) :=
    v.of_iso (.refl _) b (.refl _) (by ext <;> simp [b])
  refine ⟨?_ ≪≫ (v'.cone_iso s).choose ≪≫ ?_⟩
  · rw [kill r g]; exact cone_zero.some.symm
  · rw [kill t h]; exact cone_zero.some

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy
