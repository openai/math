module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film

/-!
# Light: growth

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


namespace Film
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D]
  {p : Film K E A D} {F : Profile K} {a : Bool → Pole K} {d : D}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]
variable (p : Film K E A D)

@[simp] lemma cut_zero : p.cut 0 = 0 := by simp [cut]

lemma cut_add (a b) : p.cut (a + b) = p.cut a + p.cut b := by
  simp only [cut, Pi.add_apply, map_add]
  abel

@[simp] lemma cut_x (x) : p.cut (Pi.single false x) = p.x x := by simp [cut]

@[simp] lemma cut_y (y) : p.cut (Pi.single true y) = p.y y := by simp [cut]

end

namespace Lit

variable (l : p.Lit R)
include l

lemma shrink (ha : 0 ≤ a) (d) : p.w (d - p.cut a) ≤ p.w d := by
  have h := l.meet (inf_eq_right.mpr ha) d
  simp only [cut_zero,sub_zero, inf_eq_left] at h
  exact h

lemma grow (ha : 0 ≤ a) (d) : p.w d ≤ p.w (d + p.cut a) := by
  simpa using l.shrink ha (d + p.cut a)

lemma z_le (g : Gentle F) (d) : p.z F d ≤ p.w d :=
  ((l.read g d _).mp le_rfl).1

lemma z_shrink (g : Gentle F) (ha : 0 ≤ a) (d) :
    p.z F (d - p.cut a) ≤ p.z F d :=
  (l.pull g ha d).ge.trans inf_le_right

lemma z_grow (g : Gentle F) (ha : 0 ≤ a) (d) :
    p.z F d ≤ p.z F (d + p.cut a) := by
  simpa using l.z_shrink g ha (d + p.cut a)


lemma enlarge (ha : 0 ≤ a) (g : Gentle F) (d) :
    p.w d ⊓ p.z F (d + p.cut a) = p.z F d := by
  simpa using l.pull g ha (d + p.cut a)

end Lit

end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
