module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.MatrixCost
import OAI.NumberTheory.Transcendence.Groups.RSys.Rect

/-!
# Working in gauges (especially §§F2,L8)

Gauges are frames: the columns are to be orthonormal, and (more
precisely) a vector is deemed small when its coordinates in those columns
are small.

The gauge norm of a map is small iff the entries relative to the two
gauges are all small. Here the notion of smallness ("cheap") can vary;
for our application, often subpower. Two gauges are similar if the identity
map in both directions is cheap.

`Inherit` (resp. `Descend`) ask that the map be cheap with some left
(resp. right) inverse cheap too. Thus gauge on the domain (resp. target)
is induced, modulo similarity.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [Field K] [Readout V K]
variable {p q r : V → Prop}
variable {i j k l : Type}
variable [Fintype i] [DecidableEq i]
variable [Fintype j] [DecidableEq j]
variable [Fintype k] [DecidableEq k]
variable [Fintype l] [DecidableEq l]

/-- Cost estimate in gauges. -/
def ComparisonGauge (p : V → Prop) (D : GL i K) (E : GL j K) (f : Matrix j i K) : Prop :=
  MaxEntry p (E⁻¹.val * f * D.val)

/-- Gauge similarity. -/
def GaugeClose (p : V → Prop) (D E : GL i K) : Prop :=
  Both p (D⁻¹ * E)

structure Inherit (p : V → Prop) (D : GL i K) (E : GL j K) (f : Matrix j i K) : Prop where
  gaze : ComparisonGauge p D E f
  split : ∃ g : Matrix i j K, g * f = 1 ∧ ComparisonGauge p E D g

structure Descend (p : V → Prop) (D : GL i K) (E : GL j K) (f : Matrix j i K) : Prop where
  gaze : ComparisonGauge p D E f
  split : ∃ g : Matrix i j K, f * g = 1 ∧ ComparisonGauge p E D g

variable {D D' D'' : GL i K} {E E' : GL j K} {F : GL k K} {G : GL l K}
variable {f : Matrix j i K} {g : Matrix k j K} {h : Matrix l k K}

namespace ComparisonGauge

lemma entry (a : ComparisonGauge p D E f) : MaxEntry p (E⁻¹.val * f * D.val) := a

lemma iff : ComparisonGauge p D E f ↔
    ∃ m, MaxEntry p m ∧ f * D.val = E.val * m := by
  constructor
  · exact fun a => ⟨_,a.entry,by rw [Matrix.mul_assoc _ f, ← Matrix.mul_assoc, E.mul_inv,
      Matrix.one_mul]⟩
  · rintro ⟨m,a,b⟩
    rwa [ComparisonGauge, Matrix.mul_assoc, b, ← Matrix.mul_assoc, E.inv_mul, Matrix.one_mul]

lemma unit : ComparisonGauge p 1 1 f ↔ MaxEntry p f := by simp [ComparisonGauge]

lemma id [Alcove p] : ComparisonGauge p D D 1 :=
  iff.mpr ⟨1,.one,by simp⟩

lemma zero [AddCut p] : ComparisonGauge p D E 0 :=
  iff.mpr ⟨0,.zero,by simp⟩

lemma mul [MulTo p q r] [AddCut r] (b : ComparisonGauge p E F g) (a : ComparisonGauge q D E f) :
    ComparisonGauge r D F (g * f) := by
  obtain ⟨_,hb,b⟩ := iff.mp b
  obtain ⟨_,ha,a⟩ := iff.mp a
  exact iff.mpr ⟨_,hb.mul ha,msq_comp b a⟩

lemma mul' [MulTo q p r] [AddCut r] (b : ComparisonGauge p E F g) (a : ComparisonGauge q D E f) :
    ComparisonGauge r D F (g * f) := by
  obtain ⟨_,hb,b⟩ := iff.mp b
  obtain ⟨_,ha,a⟩ := iff.mp a
  exact iff.mpr ⟨_,hb.mul' ha,msq_comp b a⟩

lemma sum [AddCut p] (a : ComparisonGauge p D E f) (b : ComparisonGauge p F G h) :
    ComparisonGauge p (glSum (D,F)) (glSum (E,G)) (fromBlocks f 0 0 h) := by
  obtain ⟨_,ha,a⟩ := iff.mp a
  obtain ⟨_,hb,b⟩ := iff.mp b
  exact iff.mpr ⟨_,ha.fromBlocks .zero .zero hb,msq_sum a b⟩

lemma tens [MulTo p q r] (a : ComparisonGauge p D E f) (b : ComparisonGauge q F G h) :
    ComparisonGauge r (glTens (D,F)) (glTens (E,G)) (f ⊗ₖ h) := by
  obtain ⟨_,ha,a⟩ := iff.mp a
  obtain ⟨_,hb,b⟩ := iff.mp b
  exact iff.mpr ⟨_,ha.kron hb,msq_tens a b⟩

lemma dual (a : ComparisonGauge p D E f) :
    ComparisonGauge p (glDual E) (glDual D) fᵀ := by
  obtain ⟨_,ha,a⟩ := iff.mp a
  exact iff.mpr ⟨_,ha.transpose,msq_dual a⟩

end ComparisonGauge

namespace GaugeClose

lemma both (a : GaugeClose p D D') : Both p (D⁻¹ * D') := a

lemma unit : GaugeClose p 1 D ↔ Both p D := by simp [GaugeClose]

lemma refl [Alcove p] (D : GL i K) : GaugeClose p D D := by
  rw [GaugeClose,inv_mul_cancel]
  exact Both.one

lemma symm (a : GaugeClose p D D') : GaugeClose p D' D := a.both.inv

lemma trans [MulTo p q r] [AddCut r] (a : GaugeClose p D D') (b : GaugeClose q D' D'') :
    GaugeClose r D D'' := by
  have h := a.both.mul b.both
  rwa [_root_.mul_assoc, mul_inv_cancel_left] at h

lemma iff : GaugeClose p D D' ↔ ComparisonGauge p D D' 1 ∧ ComparisonGauge p D' D 1 := by
  simp only [ComparisonGauge, Matrix.mul_one]
  exact ⟨fun h => ⟨h.both.back,h.both.val⟩, fun h => ⟨h.2,h.1⟩⟩

lemma gaze (a : GaugeClose p D D') : ComparisonGauge p D D' 1 := (iff.mp a).1

lemma inherit (a : GaugeClose p D D') : Inherit p D D' 1 :=
  ⟨a.gaze,1,one_mul _,a.symm.gaze⟩

lemma descend (a : GaugeClose p D D') : Descend p D D' 1 :=
  ⟨a.gaze,1,one_mul _,a.symm.gaze⟩

lemma reindex (a : GaugeClose p D D') (e : i ≃ j) :
    GaugeClose p (glReindex e D) (glReindex e D') := by
  rw [GaugeClose, ← map_inv, ← map_mul]
  exact a.both.reindex e

lemma sum [AddCut p] (a : GaugeClose p D D') (b : GaugeClose p E E') :
    GaugeClose p (glSum (D,E)) (glSum (D',E')) := by
  rw [GaugeClose, ← map_inv, ← map_mul]
  exact a.both.sum b.both

lemma tens [MulTo p q r] (a : GaugeClose p D D') (b : GaugeClose q E E') :
    GaugeClose r (glTens (D,E)) (glTens (D',E')) := by
  rw [GaugeClose, ← map_inv, ← map_mul]
  exact a.both.tens b.both

lemma dual (a : GaugeClose p D D') : GaugeClose p (glDual D) (glDual D') := by
  rw [GaugeClose, ← map_inv, ← map_mul]
  exact a.both.dual

end GaugeClose

namespace Inherit

lemma id [Alcove p] : Inherit p D D 1 := (GaugeClose.refl D).inherit

lemma inj (a : Inherit p D E f) : Function.Injective f.mulVec := by
  obtain ⟨_,h,_⟩ := a.split
  exact minj_of_leftInverse h

lemma mul [MulTo p q r] [AddCut r] (b : Inherit p E F g) (a : Inherit q D E f) :
    Inherit r D F (g * f) := by
  obtain ⟨_,hb,v⟩ := b.split
  obtain ⟨_,ha,u⟩ := a.split
  refine ⟨b.gaze.mul a.gaze, _, ?_, u.mul' v⟩
  rwa [Matrix.mul_assoc, ← Matrix.mul_assoc _ g, hb, Matrix.one_mul]

lemma dual (a : Inherit p D E f) :
    Descend p (glDual E) (glDual D) fᵀ := by
  obtain ⟨_,ha,u⟩ := a.split
  exact ⟨a.gaze.dual, _, by rw [← transpose_mul,ha,transpose_one], u.dual⟩

/-- Cancel the inherited gauge. -/
lemma cancel [MulTo p q r] [AddCut r] (a : Inherit p D E f)
    {t : Matrix i k K} (b : ComparisonGauge q F E (f * t)) : ComparisonGauge r F D t := by
  obtain ⟨_,ha,u⟩ := a.split
  have h := u.mul b
  rwa [← Matrix.mul_assoc, ha, Matrix.one_mul] at h

lemma like [MulTo p q q] [AddCut q] (a : Inherit p D E f) (b : Inherit p D' E' f)
    (l : GaugeClose q E E') : GaugeClose q D D' := by
  refine GaugeClose.iff.mpr ⟨b.cancel (q := q) ?_,a.cancel (q := q) ?_⟩
  · rw [Matrix.mul_one, ← Matrix.one_mul f]; exact l.gaze.mul' a.gaze
  · rw [Matrix.mul_one, ← Matrix.one_mul f]; exact l.symm.gaze.mul' b.gaze

lemma bound [MulTo p q q] [AddCut q] (a : Inherit p D E f) (h : Inherit p 1 1 f)
    (b : Both q E) : Both q D :=
  GaugeClose.unit.mp (h.like a (GaugeClose.unit.mpr b))

end Inherit

namespace Descend

lemma id [Alcove p] : Descend p D D 1 := (GaugeClose.refl D).descend

lemma surj (a : Descend p D E f) : Function.Surjective f.mulVec := by
  obtain ⟨_,h,_⟩ := a.split
  exact msurj_of_rightInverse h

lemma dual (a : Descend p D E f) :
    Inherit p (glDual E) (glDual D) fᵀ := by
  obtain ⟨_,ha,u⟩ := a.split
  exact ⟨a.gaze.dual, _, by rw [← transpose_mul,ha,transpose_one], u.dual⟩

lemma mul [MulTo p q r] [AddCut r] (b : Descend p E F g) (a : Descend q D E f) :
    Descend r D F (g * f) := by
  obtain ⟨_,hb,v⟩ := b.split
  obtain ⟨_,ha,u⟩ := a.split
  refine ⟨b.gaze.mul a.gaze, _, ?_, u.mul' v⟩
  rwa [Matrix.mul_assoc, ← Matrix.mul_assoc f, ha, Matrix.one_mul]

lemma cancel [MulTo p q r] [AddCut r] (a : Descend p D E f)
    (b : ComparisonGauge q D F (g * f)) : ComparisonGauge r E F g := by
  obtain ⟨_,ha,u⟩ := a.split
  have h := b.mul' u
  rwa [Matrix.mul_assoc,ha,Matrix.mul_one] at h

lemma like [MulTo p q q] [AddCut q] (a : Descend p D E f) (b : Descend p D' E' f)
    (l : GaugeClose q D D') : GaugeClose q E E' :=
  (a.dual.like b.dual l.dual).dual

lemma bound [MulTo p q q] [AddCut q] (a : Descend p D E f) (h : Descend p 1 1 f)
    (b : Both q D) : Both q E :=
  GaugeClose.unit.mp (h.like a (GaugeClose.unit.mpr b))

end Descend

end OAI.AlgebraicGeometry.ZilberPink.Availability
