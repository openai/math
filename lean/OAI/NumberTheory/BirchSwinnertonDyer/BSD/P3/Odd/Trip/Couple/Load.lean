module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Sight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde.Scalar

/-!
# Family export task

For a family of couples, take the plain integral scalar frame on the pair.
At wide rectangular twists its global sections are projective; any arrow
between two such section objects yields, pointwise, actual arrows over
the pair supports between the corresponding wire objects. Moreover these
are jointly tame, and match the sensor interpretation (`tube`) of the wires.
These facts are packaged in `Load`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple
open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Log

variable {α : Type} {r : Budget α} {R : Realization} [R.World] {q : α → Couple}
variable {D E : OTb r Bool} {a b a' b' : Ctrl r.u Pole}

abbrev blocks (q : α → Couple) := fun i => (q i).block
abbrev Floor (R : Realization) [R.World] (r : Budget α) (q : α → Couple) :=
  Plain R r (blocks q)
abbrev Probe (R : Realization) (r : Budget α) (q : α → Couple) :=
  Sonde R r (blocks q)

structure Wide (D : OTb r Bool) (a b : Ctrl r.u Pole) : Prop where
  eq : D = .unary false a + .unary true b
  mx : 0 ≤ mass a
  my : 0 ≤ mass b

variable (s : Probe R r q)

abbrev atSight := (q s.i).sight R s.p s.n

abbrev up := s.tw (.ord r Bool)

omit [R.World] in
lemma Wide.axis (w : Wide D a b) : up s D = shape s.p (a s.i) (b s.i) := by
  simp [w.eq, up, Sonde.tw_apply, shape]

  rfl

abbrev probeTube (w : Wide D a b) :=
  (atSight s).tube (w.axis s)

/-- Sensor realization of a section arrow. -/
def shoot (f : (Γ (Floor R r q)).obj D ⟶ (Γ (Floor R r q)).obj E) :
    (Γ (s.sense.X 1)).obj (up s D) ⟶ (Γ (s.sense.X 1)).obj (up s E) :=
  (s.scalarTest.app D).inv ≫ (Obj.change s.change).map f ≫ (s.scalarTest.app E).hom

structure Load (R : Realization) [R.World] (r : Budget α) (q : α → Couple) : Prop where
  proj {D : OTb r Bool} {a b : Ctrl r.u Pole} (w : Wide D a b) : Projective ((Γ (Floor R r q)).obj D)
  pull {D E : OTb r Bool} {a b a' b' : Ctrl r.u Pole} (w : Wide D a b) (w' : Wide E a' b')
      (f : (Γ (Floor R r q)).obj D ⟶ (Γ (Floor R r q)).obj E) :
    ∃ g : ∀ i, (q i).web R (a i) (b i) ⟶ (q i).web R (a' i) (b' i),
      R.plot.Good r (fun i => (g i).raw.matrix) ∧
      ∀ s : Probe R r q, (atSight s).δ.map (g s.i) ≫ (probeTube s w').hom =
        (probeTube s w).hom ≫ shoot s f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple
