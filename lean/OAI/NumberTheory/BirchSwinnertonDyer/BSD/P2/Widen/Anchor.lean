module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Widen.Double
public import Mathlib.Topology.UnitInterval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestGeometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Pad

@[expose] public section
noncomputable section

/-!
# Scene: Length estimates in a common ambient subobject lattice
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

open WidthVol GreenDiagram Twist

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

/-- Common green cap and a choice of axes. -/
structure Scene (S : Seed L M hr C) (I : Type) where
  k : I ↪ A
  a : J
  i : I
  j : I
  ne : i ≠ j
  cap : Twist I P Seam
  green : cap.Green

namespace Scene
variable (c : Scene S I)

abbrev V := S.view c.k c.a
abbrev space := c.V.sec c.green
abbrev fil := c.V.fil c.green

lemma meas : c.V.Measured (mass r) := S.measured ..

abbrev h (D : Twist I P Seam) (p : Cut P) := D - unary c.i p.val
abbrev v (D : Twist I P Seam) (q : Cut P) := D - unary c.j q.val
abbrev s (D : Twist I P Seam) (t : Cut Seam) := D - Twist.pair c.i c.j t.val

abbrev cost (D : Twist I P Seam) := spect (mass r) D.width c.i c.j
abbrev hor (D : Twist I P Seam) (p : Cut P) := c.fil (c.h D p)
abbrev vert (D : Twist I P Seam) (q : Cut P) := c.fil (c.v D q)
abbrev sep (D : Twist I P Seam) (t : Cut Seam) := c.fil (c.s D t)

variable {D E F : Twist I P Seam} {p q : Cut P}

lemma h_le {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I)
    (D : Twist I P Seam) (p : Cut P) : c.h D p ≤ D := sub_le_self _ (unary_nonneg _ p.2)

lemma v_le {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I)
    (D : Twist I P Seam) (p : Cut P) : c.v D p ≤ D := sub_le_self _ (unary_nonneg _ p.2)

lemma s_le {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I)
    (D : Twist I P Seam) (t : Cut Seam) : c.s D t ≤ D := sub_le_self _ (seamCut _ _ t).2

lemma h_anti {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I) {p q : Cut P} (D : Twist I P Seam) (l : p ≤ q) : c.h D q ≤ c.h D p :=
  sub_le_sub_left (unary_mono _ (show p.val ≤ q.val from l)) _

lemma v_anti {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I) {p q : Cut P} (D : Twist I P Seam) (l : p ≤ q) : c.v D q ≤ c.v D p :=
  sub_le_sub_left (unary_mono _ (show p.val ≤ q.val from l)) _

@[simp] lemma h_zero {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I) (D : Twist I P Seam) : c.h D 0 = D := by simp [h]

@[simp] lemma v_zero {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I) (D : Twist I P Seam) : c.v D 0 = D := by simp [v]

@[simp] lemma cost_h {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I) (D : Twist I P Seam) (p : Cut P) : c.cost (c.h D p) = c.cost D :=
  spect_congr _ (fun k hi _ => by simp [h,hi])

@[simp] lemma cost_v {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I) (D : Twist I P Seam) (p : Cut P) : c.cost (c.v D p) = c.cost D :=
  spect_congr _ (fun k _ hj => by simp [v,hj])

@[simp] lemma cost_s {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I) (D : Twist I P Seam) (t : Cut Seam) : c.cost (c.s D t) = c.cost D :=
  spect_congr _ (fun k hi hj => by simp [s,hi,hj])

@[simp] lemma v_i {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I)
    (D : Twist I P Seam) (p : Cut P) : (c.v D p).width c.i = D.width c.i := by simp [v,c.ne]

@[simp] lemma v_j {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I)
    (D : Twist I P Seam) (p : Cut P) : (c.v D p).width c.j = D.width c.j - mass p.val := by simp [v]

@[simp] lemma s_i {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I)
    (D : Twist I P Seam) (t : Cut Seam) : (c.s D t).width c.i = D.width c.i - t.val.mu :=
  by simp [s,c.ne]; rfl

@[simp] lemma s_j {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I)
    (D : Twist I P Seam) (t : Cut Seam) : (c.s D t).width c.j = D.width c.j - t.val.nu :=
  by simp [s,c.ne,Seam.mass_rev]

structure Good (D : Twist I P Seam) : Prop where
  gr : D.Green
  le : D ≤ c.cap

lemma good {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (c : Scene S I) : c.Good c.cap := ⟨c.green,le_rfl⟩

namespace Good
variable {c} (d : c.Good D)
include d

omit d in
lemma cost_nonneg {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    {c : Scene S I} {D : Twist I P Seam} (d : c.Good D)
    : 0 ≤ c.cost D := spect_nonneg hr d.gr.nn _ _

lemma hor (hp : mass p.val ≤ D.width c.i) : c.Good (c.h D p) :=
  ⟨d.gr.sub_unary _ _ hp,(c.h_le _ _).trans d.le⟩

lemma vert (hp : mass p.val ≤ D.width c.j) : c.Good (c.v D p) :=
  ⟨d.gr.sub_unary _ _ hp,(c.v_le _ _).trans d.le⟩

lemma sep {t : Cut Seam} (n : t.val ∈ nulls Seam)
    (hi : t.val.mu ≤ D.width c.i) (hj : t.val.nu ≤ D.width c.j) :
    c.Good (c.s D t) := by
  refine ⟨⟨d.gr.null.sub (Null.pair _ _ n), fun k => ?_⟩,(c.s_le _ _).trans d.le⟩
  by_cases ei : k = c.i
  · simpa [ei]
  by_cases ej : k = c.j
  · simpa [ej]
  simpa [s,ei,ej] using d.gr.nn k

omit d in
lemma fil_le {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    {c : Scene S I} {D E : Twist I P Seam} (d : c.Good D) (l : E ≤ D) : c.fil E ≤ c.fil D :=
  c.V.fil_le c.green d.gr l d.le

omit d in
lemma image {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    {c : Scene S I} {D : Twist I P Seam} (d : c.Good D)
    : c.fil D = imageSubobject (c.V.inc d.gr c.green d.le) :=
  c.V.fil_eq ..

omit d in
lemma push {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    {c : Scene S I} {D E : Twist I P Seam} (d : c.Good D) (e : c.Good E) (l : E ≤ D) :
    (c.V.fil d.gr E).push (c.V.inc d.gr c.green d.le) = c.fil E :=
  c.V.fil_push _ _ e.gr l _

lemma crt (o : apart p.val q.val) (w : mass (p+q).val ≤ D.width c.i) :
    c.hor D p ⊓ c.hor D q = c.hor D (p+q) ∧
      c.hor D p ⊔ c.hor D q = c.fil D :=
  c.meas.crt c.green d.gr d.le o w

lemma lower_push (a : Cut (Twist I P Seam)) (e : c.Good (D-a.val)) :
    (imageSubobject (c.V.lower d.gr a e.gr)).push (c.V.inc d.gr c.green d.le) =
      c.fil (D-a.val) := by
  rw [← Subobject.image_comp, lower, inc_inc, e.image]

lemma cover {t : Cut Seam} (hs : c.Good (c.s D t)) (hh : c.Good (c.h D p))
    (hv : c.Good (c.v D q)) (n : t.val ∈ nulls Seam)
    (cvr : covers p.val q.val t.val) :
    c.sep D t ≤ c.hor D p ⊔ c.vert D q := by
  unfold Scene.sep Scene.hor Scene.vert
  erw [← d.lower_push (seamCut ..) hs, ← d.lower_push (unaryCut ..) hh,
    ← d.lower_push (unaryCut ..) hv, ← Subobject.push_sup]
  apply Subobject.push_mono
  exact (S.guards ..).anchor c.ne n cvr _ _ _ _ _

end Good

/-- Clean decrease: the horizontal filtrations intersect properly. -/
structure Clean (E D : Twist I P Seam) : Prop where
  src : c.Good E
  tgt : c.Good D
  le : E ≤ D
  inf (p : Cut P) (w : mass p.val ≤ E.width c.i) :
    c.fil E ⊓ c.hor D p = c.hor E p

variable {c}

lemma Good.clean_s (d : c.Good D) {t : Cut Seam}
    (n : t.val ∈ nulls Seam) (e : c.Good (c.s D t)) :
    c.Clean (c.s D t) D :=
  ⟨e,d,c.s_le _ _, fun p w => S.meet_seam _ _ c.ne n c.green d.gr e.gr d.le
    (sub_add_cancel _ _) p w⟩

lemma Good.clean_v (d : c.Good D) (w : mass q.val ≤ D.width c.j) :
    c.Clean (c.v D q) D :=
  ⟨d.vert w,d,c.v_le _ _, fun p wp =>
    c.meas.meet_same _ d.gr (d.vert w).gr d.le (c.v_le _ _) (c.v_i ..) (by simpa using wp)⟩

lemma mass_le {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {p q : Cut P} {z : ℝ} (l : p ≤ q) (w : mass q.val ≤ z) : mass p.val ≤ z :=
  (mass.monotone' (show p.val ≤ q.val from l)).trans w

namespace Clean
variable (k : c.Clean E D)
include k

lemma subset : c.fil E ≤ c.fil D := k.tgt.fil_le k.le

omit k in
lemma fits {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    {c : Scene S I} {D E : Twist I P Seam} {p : Cut P}
    (k : c.Clean E D) (w : mass p.val ≤ E.width c.i) : mass p.val ≤ D.width c.i :=
  w.trans (Twist.width_mono k.le _)

lemma comp (k' : c.Clean F E) : c.Clean F D :=
  ⟨k'.src,k.tgt,k'.le.trans k.le, fun p w => by
    rw [← k'.inf p w, ← k.inf p (k'.fits w), ← inf_assoc, inf_eq_left.mpr k'.subset]⟩

lemma gap (w : mass p.val ≤ E.width c.i) :
    dirDist (c.fil E) (c.hor D p) = mass p.val * (E.width c.j * c.cost E) := by
  rw [← dirDist_inf_of_le _ (le_refl (c.fil E)), k.inf _ w]
  exact (c.meas.gap_u _ k.src.gr k.src.le _ _ w).trans (by rw [two_axis _ c.ne])

lemma layer (l : p ≤ q) (w : mass q.val ≤ E.width c.i) :
    dirDist (c.hor E p) (c.hor D q) =
      (mass q.val - mass p.val) * (E.width c.j * c.cost E) := by
  have wp := mass_le l w
  have h : c.hor D q ≤ c.hor D p :=
    (k.tgt.hor (k.fits wp)).fil_le (c.h_anti D l)
  have e := dirDist_inf (c.fil E) (c.hor D p) (c.hor D q)
  rw [inf_eq_right.mpr h, k.gap w, k.gap wp, k.inf _ wp] at e
  rw [sub_mul,e]
  abel

/-- Horizontal CRT, mod a clean decrease. First one summand version. -/
lemma crt1 (o : apart p.val q.val) (w : mass (p+q).val ≤ E.width c.i) :
    c.hor D p ⊓ (c.hor D q ⊔ c.fil E) = c.hor D (p+q) ⊔ c.hor E p := by
  have wp := mass_le (show p ≤ p+q from le_add_of_nonneg_right q.2) w
  have wq := mass_le (show q ≤ p+q from le_add_of_nonneg_left p.2) w
  have hp : c.hor E p ≤ c.hor D p := by rw [← k.inf p wp]; exact inf_le_right
  have hq : c.hor E q ≤ c.hor D q := by rw [← k.inf q wq]; exact inf_le_right
  rw [← (k.src.crt o w).2, sup_comm (c.hor E p), ← sup_assoc, sup_eq_left.mpr hq,
    ← inf_sup_assoc_of_le _ hp, (k.tgt.crt o (k.fits w)).1]

lemma crt2 (o : apart p.val q.val) (w : mass (p+q).val ≤ E.width c.i) :
    (c.hor D p ⊔ c.fil E) ⊓ (c.hor D q ⊔ c.fil E) = c.hor D (p+q) ⊔ c.fil E := by
  have hp : c.hor E p ≤ c.fil E := k.src.fil_le (c.h_le E p)
  rw [inf_comm, ← inf_sup_assoc_of_le _ le_sup_right, inf_comm, k.crt1 o w,
    sup_assoc, sup_eq_right.mpr hp]

lemma cells {N : Type*} [Fintype N] {pieces : N → Cut P}
    (cells : Cells pieces p) (w : mass p.val ≤ E.width c.i)
    (X : Subobject c.space) (hx : X ≤ c.fil D) (z : ℝ)
    (cost : ∀ n, dirDist X (c.hor D (pieces n) ⊔ c.fil E) ≤ mass (pieces n).val * z) :
    dirDist X (c.hor D p ⊔ c.fil E) ≤ mass p.val * z := by
  refine cells.fold (Q := fun p => dirDist X (c.hor D p ⊔ c.fil E) ≤ mass p.val * z)
    ?_ ?_ cost
  · intro a b l o x y
    rw [← k.crt2 o (mass_le l w), dirDist_inf, Nonneg.coe_add, map_add, add_mul]
    exact add_le_add x ((dirDist_mono inf_le_left le_rfl).trans y)
  · simp [Scene.hor,dirDist_of_le (hx.trans le_sup_left)]

end Clean
end Scene
end Widen
end BSD.P2


namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

open WidthVol GreenDiagram Twist

private lemma backwards (P : unitInterval → Prop) (top : P 1)
    (δ : ℝ) (d : 0 < δ)
    (step : ∀ a b : unitInterval, a < b → (b : ℝ)-a ≤ δ → P b → P a) :
    P 0 := by
  have aux (n : ℕ) (a : unitInterval) (h : 1 - (a : ℝ) ≤ n * δ) : P a := by
    induction n generalizing a with
    | zero =>
      have : a = 1 := le_antisymm a.property.2 (by change 1 ≤ (a : ℝ); simpa using h)
      exact this.symm ▸ top
    | succ n ih =>
      rcases eq_or_lt_of_le (show a ≤ 1 from a.property.2) with h|h'
      · exact h.symm ▸ top
      rcases le_total (1 - (a : ℝ)) δ with l | l
      · exact step a 1 h' l top
      · refine step a ⟨(a : ℝ)+δ, add_nonneg a.2.1 d.le, by linarith⟩
          (lt_add_of_pos_right _ d) (by simp) (ih _ ?_)
        push_cast at h
        simp only
        linarith
  obtain ⟨n,h⟩ := exists_nat_gt (1/δ)
  exact aux n 0 (by simpa using ((div_lt_iff₀ d).mp h).le)

section Lattice
variable {M : Type*} [Lattice M] [BoundedOrder M] [MetricSpace M] [LengthLattice M]
  [IsModularLattice M]

private lemma staircase (h y z : unitInterval → M) (B G : M)
    (hz : ∀ a, z a ≤ B) (zh : ∀ a, z a ≤ h a)
    (constraint : ∀ a b, a < b → z a ≤ h b ⊔ y b)
    (chain : Antitone h) (last : h 1 ≤ B)
    (first : G ≤ h 0) (gy : ∀ b, G ≤ y b)
    (value : unitInterval → ℝ) (δ : ℝ) (d : 0 < δ)
    (cost : ∀ a b : unitInterval, a < b → (b : ℝ) - a ≤ δ →
      dirDist (y b ⊓ h a) (h b) - dirDist (z a) (h b) ≤ value b - value a) :
    dirDist G B ≤ value 1 - value 0 := by
  refine backwards (fun a => ∀ U, U ≤ h a → (∀ b, a < b → U ≤ h b ⊔ y b) →
      dirDist U B ≤ value 1 - value a)
    ?_ δ d ?_ G first (fun b _ => (gy b).trans le_sup_right)
  · intro U l _
    simp [dirDist_of_le (l.trans last)]
  intro a b l close ih U uh hu
  rw [← dirDist_sup_of_le U (hz a)]
  let X := U ⊔ z a
  change dirDist X B ≤ _
  have xh : X ≤ h a := sup_le uh (zh a)
  have hx : ∀ b, a < b → X ≤ h b ⊔ y b :=
    fun b l => sup_le (hu b l) (constraint a b l)
  have ih' := ih (X ⊓ h b) inf_le_right (fun c r => inf_le_left.trans (hx c (l.trans r)))
  have low : dirDist (z a) (h b) ≤ dirDist (X ⊓ B) (h b) :=
    dirDist_mono (le_inf le_sup_right (hz a)) le_rfl
  have high : dirDist X (h b) ≤ dirDist (y b ⊓ h a) (h b) := by
    rw [← dirDist_sup_of_le (y b ⊓ h a) (le_refl (h b)), inf_comm,
      inf_sup_assoc_of_le _ (chain l.le), sup_comm (y b)]
    exact dirDist_mono (le_inf xh (hx b l)) le_rfl
  have chain := dirDist_inf X B (h b)
  rw [inf_comm B,dirDist_inf] at chain
  linarith only [ih',low,high,cost a b l close,chain]

end Lattice

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

/-- Staircase interpolating the horizontal and vertical depths.
Shadow coverage may use any vertical cut bringing x(a) up to at
least y(b). -/
structure Stair (p g : Cut P) (t : Cut Seam) (slope : ℝ) where
  h : unitInterval → Cut P
  x : unitInterval → Cut P
  y : unitInterval → Cut P
  zero : h 0 = 0
  one : h 1 = p
  mono : Monotone h
  x_le (a) : x a ≤ g
  y_le (a) : y a ≤ g
  covers (a b) (l : a < b) : ∃ q : Cut P, y b ≤ x a + q ∧ x a + q ≤ g ∧
    covers (Cut.diff (mono l.le)).val q.val t.val
  rate : ∃ δ : ℝ, 0 < δ ∧ ∀ a b : unitInterval, a < b → (b : ℝ)-a ≤ δ →
    slope ≤ mass (y b).val - mass (x a).val

lemma Stair.le {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {p g : Cut P} {t : Cut Seam} {u : ℝ}
    (e : Stair p g t u) (a) : e.h a ≤ p :=
  (e.mono (show a ≤ 1 from a.property.2)).trans e.one.le

namespace Scene
variable (c : Scene S I)

/-- Room to fit all decreases in the staircase. -/
structure Room (D : Twist I P Seam) (t : Cut Seam) (p g : Cut P) : Prop where
  d : c.Good D
  n : t.val ∈ nulls Seam
  e : c.Good (c.s D t)
  wi : mass p.val ≤ (c.s D t).width c.i
  wj : mass g.val ≤ (c.s D t).width c.j

namespace Room
variable {c} {D : Twist I P Seam} {p g : Cut P} {t : Cut Seam}
    (r₀ : c.Room D t p g)
include r₀

lemma clean : c.Clean (c.s D t) D := r₀.d.clean_s r₀.n r₀.e

omit r₀ in
lemma shrink {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    {c : Scene S I} {D : Twist I P Seam} {p g : Cut P} {t : Cut Seam}
    (r₀ : c.Room D t p g) {q : Cut P} (l : q ≤ p) : c.Room D t q g :=
  ⟨r₀.d,r₀.n,r₀.e,mass_le l r₀.wi,r₀.wj⟩

lemma wx : mass p.val ≤ D.width c.i := r₀.clean.fits r₀.wi

lemma wy : mass g.val ≤ D.width c.j := r₀.wj.trans (Twist.width_mono r₀.clean.le _)

variable {a b x y : Cut P}

lemma ha (m : a ≤ p) : c.Good (c.h D a) := r₀.d.hor (mass_le m r₀.wx)

lemma cy (l : y ≤ g) : c.Clean (c.v D y) D := r₀.d.clean_v (mass_le l r₀.wy)

lemma cz (l : x ≤ g) : c.Clean (c.v (c.s D t) x) D :=
  r₀.clean.comp (r₀.e.clean_v (mass_le l r₀.wj))

lemma fit_y (m : a ≤ p) (y) : mass a.val ≤ (c.v D y).width c.i := by
  rw [v_i]; exact mass_le m r₀.wx

lemma fit_z (m : a ≤ p) (x) : mass a.val ≤ (c.v (c.s D t) x).width c.i := by
  rw [v_i]; exact mass_le m r₀.wi

lemma rect (m : a ≤ p) (l : y ≤ g) : c.Good (c.h (c.v D y) a) :=
  (r₀.cy l).src.hor (r₀.fit_y m y)

lemma shadow (m : a ≤ p) (l : x ≤ g) : c.Good (c.h (c.v (c.s D t) x) a) :=
  (r₀.cz l).src.hor (r₀.fit_z m x)

/-- Use anchor incidence on the shifted twist. -/
lemma constraint (ab : a ≤ b) (bp : b ≤ p) (xg : x ≤ g)
    (cov : ∃ q : Cut P, y ≤ x + q ∧ x + q ≤ g ∧ covers (Cut.diff ab).val q.val t.val) :
    c.hor (c.v (c.s D t) x) a ≤ c.hor D b ⊔ c.vert D y := by
  obtain ⟨q,m,l,cov⟩ := cov
  have ap := ab.trans bp
  let F := c.h (c.v D x) a
  have e : c.s F t = c.h (c.v (c.s D t) x) a := by unfold F h v s; abel
  have e₁ : c.h F (Cut.diff ab) = c.h (c.v D x) b := by
    rw [show c.h F (Cut.diff ab) = c.h (c.v D x) (a + Cut.diff ab) by simp only [F,h,Nonneg.coe_add,unary_add,sub_add_eq_sub_sub],
      Cut.add_diff]
  have e₂ : c.v F q = c.h (c.v D (x+q)) a := by
    simp only [F,h,v,Nonneg.coe_add,unary_add]
    abel
  have k := (r₀.rect ap xg).cover
    (e.symm ▸ r₀.shadow ap xg)
    (e₁.symm ▸ r₀.rect bp xg)
    (e₂.symm ▸ r₀.rect ap l)
    r₀.n cov
  unfold sep hor vert at k
  rw [e,e₁,e₂] at k
  exact k.trans (sup_le_sup
    ((r₀.ha bp).fil_le (sub_le_sub_right (c.v_le _ _) _))
    ((r₀.cy (m.trans l)).src.fil_le ((c.h_le _ _).trans (c.v_anti _ m))))

lemma step (ab : a ≤ b) (bp : b ≤ p) (xg : x ≤ g) (yg : y ≤ g)
    (u : ℝ) (slope : u ≤ mass y.val - mass x.val) :
    dirDist (c.vert D y ⊓ c.hor D a) (c.hor D b) -
        dirDist (c.hor (c.v (c.s D t) x) a) (c.hor D b) ≤
      mass b.val * ((t.val.nu - u) * c.cost D) -
      mass a.val * ((t.val.nu - u) * c.cost D) := by
  rw [Scene.vert, (r₀.cy yg).inf _ (r₀.fit_y (ab.trans bp) y),
    (r₀.cy yg).layer ab (r₀.fit_y bp y), (r₀.cz xg).layer ab (r₀.fit_z bp x),
    cost_v,cost_v,cost_s,v_j,v_j,s_j]
  rw [← mul_sub, ← sub_mul, ← sub_mul (mass b.val)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (mass.monotone' (show a.val ≤ b.val from ab)))
  exact mul_le_mul_of_nonneg_right (by linarith only [slope]) r₀.d.cost_nonneg

theorem estimate {u : ℝ} (e : Stair p g t u) :
    dirDist (c.vert D g) (c.hor D p ⊔ c.sep D t) ≤
      mass p.val * ((t.val.nu - u) * c.cost D) := by
  obtain ⟨δ,d,rate⟩ := e.rate
  apply le_trans (staircase (fun a => c.hor D (e.h a)) (fun a => c.vert D (e.y a))
    (fun a => c.hor (c.v (c.s D t) (e.x a)) (e.h a)) _ _
    (fun a => le_sup_of_le_right
      (r₀.e.fil_le ((c.h_le _ _).trans (c.v_le _ _))))
    (fun a => (r₀.ha (e.le a)).fil_le (sub_le_sub_right (r₀.cz (e.x_le a)).le _))
    (fun a b l => r₀.constraint (e.mono l.le) (e.le b) (e.x_le a) (e.covers a b l))
    (fun a _ l => (r₀.ha (e.le a)).fil_le (c.h_anti _ (e.mono l)))
    (by rw [e.one]; exact le_sup_left)
    (by rw [e.zero, Scene.hor,h_zero]; exact (r₀.cy le_rfl).subset)
    (fun a => (r₀.cy (e.y_le a)).src.fil_le (c.v_anti _ (e.y_le _)))
    (fun a => mass (e.h a).val * ((t.val.nu - u) * c.cost D)) δ d
    (fun a b l m => r₀.step (e.mono l.le) (e.le b) (e.x_le a) (e.y_le b) u (rate a b l m)))
  simp [e.zero,e.one]

end Room
end Scene

variable (P) in
/-- Ordinary pole, as a cut. -/
def ordCut (p : Pole) (hp : 0 ≤ p) : Cut P :=
  ⟨ordinary P p, map_nonneg _ hp⟩

@[simp] lemma ordCut_val {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    (p : Pole) (hp : 0 ≤ p) :
    (ordCut P p hp).val = ordinary P p := rfl

/-- Linear-interpolation staircase on one horizontal tick. -/
private lemma linear {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {p g b : Pole} (hp : 0 ≤ p) (hb : 0 ≤ b) (h : b ≤ g)
    {t : Cut Seam} (cov : ∀ r : ℝ, 0 ≤ r → t.val.Covers (r • p) (b - r • (g-b))⁺)
    {u : ℝ} (hu : u < b.width) :
    Nonempty (Stair (ordCut P p hp) (ordCut P g (hb.trans h)) t u) := by
  let r := g-b
  have n : 0 ≤ r := sub_nonneg.mpr h
  let x (a : unitInterval) := (1 - (a : ℝ)) • r
  have hx (a) : 0 ≤ x a := smul_nonneg (sub_nonneg.mpr a.2.2) n
  have xg (a) : x a + b ≤ g := add_le_of_le_sub_right
    ((smul_le_smul_of_nonneg_right (sub_le_self _ a.2.1) n).trans_eq (one_smul ℝ r))
  refine ⟨⟨(fun a => ordCut P _ (smul_nonneg a.2.1 hp)),
    (fun a => ordCut P _ (hx a)), (fun a => ordCut P _ (add_nonneg (hx a) hb)),
    Subtype.ext (by simp),Subtype.ext (by simp),
    (fun _ _ l => (ordinary P).monotone' (smul_le_smul_of_nonneg_right l hp)),
    (fun a => (ordinary P).monotone' ((le_add_of_nonneg_right hb).trans (xg a))),
    (fun a => (ordinary P).monotone' (xg a)), ?_, ?_⟩⟩
  · intro a e l
    let d := (e : ℝ) - a
    have m : 0 ≤ d := sub_nonneg.mpr l.le
    have hdiff : x e + b = x a + (b - d • r) := by
      simp only [d,x,sub_smul]; abel
    refine ⟨ordCut P _ (posPart_nonneg (b - d • r)), ?_, ?_,
      d • p, _, ?_, rfl, smul_nonneg m hp, posPart_nonneg _, cov d m⟩
    · change ordinary P (x e + b) ≤ ordinary P (x a) + ordinary P _
      rw [← map_add,hdiff]
      exact (ordinary P).monotone' (add_le_add le_rfl (le_posPart _))
    · change ordinary P (x a) + ordinary P _ ≤ ordinary P g
      rw [← map_add]
      exact (ordinary P).monotone' ((add_le_add le_rfl
        (sup_le (sub_le_self _ (smul_nonneg m n)) hb)).trans (xg a))
    · simp [d,sub_smul]
  · refine ⟨(b.width - u) / (|r.width|+1), div_pos (sub_pos.mpr hu) (by positivity),
      fun a e l k => ?_⟩
    rw [le_div_iff₀ (by positivity)] at k
    have h := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      (sub_nonneg.mpr (show (a : ℝ) ≤ e from l.le))).trans k
    simp [x]
    linarith only [h]

namespace Scene.Room

/-- Side-shaped layer estimate, using the thin interpolation on ticks. -/
theorem side_estimate {c : Scene S I} {D : Twist I P Seam} {p g : Cut P} {s t : Cut Seam}
    (r₀ : c.Room D t p g)
    (h : side s.val p.val g.val) (l : s.val ≤ t.val)
    {u : ℝ} (us : u < s.val.nu) :
    dirDist (c.vert D g) (c.hor D p ⊔ c.sep D t) ≤
      mass p.val * ((t.val.nu - u) * c.cost D) := by
  obtain ⟨p',g',ep,eg,hp,hg,test⟩ := h
  have ge : g = ordCut P g' hg := Subtype.ext eg.symm
  subst g
  let ε := (s.val.nu-u)/2
  obtain ⟨F,δ,d,f⟩ := test.thin hg s.val.smooth s.2
    (show 0 < ε from half_pos (sub_pos.mpr us))
  obtain ⟨a,rfl,ha⟩ := test.left.fine_run hp F d
  have cells : Cells (fun i => ordCut P _ (a.tick i).nonneg) p :=
    ⟨Subtype.ext (by rw [coe_cut_sum, ← ep]; exact (map_sum (ordinary P) _ _).symm),
      fun _ _ h => RefinesPole.apart_ordinary (a.tick_forall_apart h)⟩
  apply r₀.clean.cells cells r₀.wi _ (r₀.cy le_rfl).subset
  intro i
  obtain ⟨b,hb,_,w,bg,cov⟩ := f _ (ha i).1 (ha i).2 (a.tick_le i)
  have bu : u < b.width := by
    rw [w]; exact lt_of_lt_of_le (by dsimp [ε]; linarith only [us]) (le_posPart _)
  exact (r₀.shrink (cells.le i)).estimate
    (linear _ hb bg (fun r h =>
      (cov r h).mono l le_rfl le_rfl (cov r h).left (cov r h).right) bu).some

end Scene.Room
end Widen
end BSD.P2

/-!
# Anchor: Anchor incidence (side-shaped case)
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

open GreenDiagram WidthVol Twist

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

namespace Scene
variable {c : Scene S I} {D : Twist I P Seam} {t a f : Cut Seam} {p g z : Cut P}

lemma room_after
    (nf : f.val ∈ nulls Seam) (nt : t.val ∈ nulls Seam)
    (wx : f.val.mu + t.val.mu + mass p.val ≤ c.cap.width c.i)
    (wy : f.val.nu + t.val.nu + mass g.val ≤ c.cap.width c.j) :
    c.Room (c.s c.cap f) t p g := by
  have tx : 0 ≤ t.val.mu := map_nonneg mass t.2
  have ty : 0 ≤ t.val.nu := by rw [← Seam.mass_rev]; exact map_nonneg _ (map_nonneg _ t.2)
  have mp : 0 ≤ mass p.val := map_nonneg _ p.2
  have mg : 0 ≤ mass g.val := map_nonneg _ g.2
  have d := c.good.sep nf (by linarith) (by linarith)
  exact ⟨d,nt,d.sep nt (by rw [s_i]; linarith) (by rw [s_j]; linarith),
    by rw [s_i,s_i]; linarith, by rw [s_j,s_j]; linarith⟩

lemma back (e : c.h c.cap z = D)
    (o : apart z.val p.val) (na : a.val ∈ nulls Seam)
    (wi : a.val.mu + mass p.val ≤ D.width c.i) (wj : a.val.nu ≤ D.width c.j) :
    c.Good (c.s c.cap a) ∧ c.Good (c.h c.cap p) ∧
    c.fil D ⊓ (c.hor c.cap p ⊔ c.sep c.cap a) = c.hor D p ⊔ c.sep D a := by
  subst D
  have m : mass (z+p).val ≤ (c.s c.cap a).width c.i := by
    rw [Nonneg.coe_add,map_add,s_i]
    simp only [h,width_sub,Pi.sub_apply] at wi
    simp at wi
    linarith
  have g := c.good.sep na (by
    rw [← sub_nonneg, ← s_i]
    exact (map_nonneg mass (z+p).2).trans m)
    (wj.trans (width_mono (c.h_le _ _) _))
  have k := c.good.clean_s na g
  have mp := k.fits (mass_le (show p ≤ z+p from le_add_of_nonneg_left z.2) m)
  refine ⟨g,c.good.hor mp, (k.crt1 o m).trans ?_⟩
  unfold hor sep h s
  rw [Nonneg.coe_add,unary_add,sub_add_eq_sub_sub,sub_right_comm c.cap (Twist.pair ..)]

lemma descend {s₀ : Cut Seam} (r₀ : c.Room (c.s c.cap f) t p g)
    (test : side s₀.val p.val g.val) (st : s₀.val ≤ t.val)
    (af : a.val - s₀.val ≤ f.val) (na : a.val ∈ nulls Seam)
    (d : c.Good D) (e : c.h c.cap z = D) (o : apart z.val p.val)
    (wi : a.val.mu + mass p.val ≤ D.width c.i) (wj : a.val.nu ≤ D.width c.j)
    {u : ℝ} (us : u < s₀.val.nu) :
    dirDist (c.vert (c.s D f) g) (c.hor D p ⊔ c.sep D a) ≤
      mass p.val * ((t.val.nu - u) * c.cost D) := by
  obtain ⟨a₀,p₀,k⟩ := back e o na wi wj
  have le := d.fil_le ((c.v_le _ g).trans (c.s_le _ f))
  have ce : c.cost D = c.cost (c.s c.cap f) := by simp [← e]
  rw [← k, dirDist_inf_of_le _ (show c.vert (c.s D f) g ≤ _ from le), ce]
  refine le_trans (dirDist_mono
    ((r₀.cy le_rfl).src.fil_le
      (sub_le_sub_right (sub_le_sub_right d.le _) _))
    (sup_le_sup
      (p₀.fil_le (sub_le_sub_right (c.s_le _ _) _)) (a₀.fil_le ?_)))
      (r₀.side_estimate test st us)
  have : a.val ≤ f.val + t.val := (sub_le_iff_le_add.mp af).trans (add_le_add le_rfl st)
  unfold s
  rw [← sub_add_eq_sub_sub, ← pair_add]
  exact sub_le_sub_left (pair_mono _ _ this) _

lemma distance (d : c.Good D) (x y z : Cut (Twist I P Seam))
    (dx : (D-x.val).Green) (dy : (D-y.val).Green) (dz : (D-z.val).Green) :
    dirDist (imageSubobject (c.V.lower d.gr z dz))
      (imageSubobject (c.V.lower d.gr x dx) ⊔ imageSubobject (c.V.lower d.gr y dy)) =
    dirDist (c.fil (D-z.val)) (c.fil (D-x.val) ⊔ c.fil (D-y.val)) := by
  have := c.meas.split d.gr c.green d.le
  rw [← dirDist_push_of_mono (c.V.inc d.gr c.green d.le), Subobject.push_sup,
    d.lower_push x ⟨dx,(sub_le_self _ x.2).trans d.le⟩,
    d.lower_push y ⟨dy,(sub_le_self _ y.2).trans d.le⟩,
    d.lower_push z ⟨dz,(sub_le_self _ z.2).trans d.le⟩]

end Scene

lemma exists_close_mu (s : Cut Seam) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Cut Seam, s.val ≤ t.val ∧ t.val ∈ nulls Seam ∧ t.val.mu ≤ s.val.mu + ε := by
  let x := (-s.val).pad ε 0
  have n : 0 ≤ x := Seam.pad_nonneg _ _ _
  refine ⟨⟨s.val + x, add_nonneg s.2 n⟩, le_add_of_nonneg_right n, ?_, ?_⟩
  · change s.val + x ∈ nulls Seam
    rw [add_comm, ← sub_neg_eq_add]
    exact Seam.pad_nulls ..
  · change mass (s.val + x) ≤ _
    rw [map_add]; exact add_le_add le_rfl ((-s.val).pad_mu ε 0 he)

lemma exists_close_nu (s : Cut Seam) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Cut Seam, s.val ≤ t.val ∧ t.val ∈ nulls Seam ∧ t.val.nu ≤ s.val.nu + ε := by
  obtain ⟨t,l,n,w⟩ := exists_close_mu (revCut s) he
  refine ⟨revCut t, by simpa using rev.monotone' l, Seam.rev_mem_nulls.mpr n, ?_⟩
  change mass t.val ≤ mass (rev s.val) + ε at w
  rwa [← Seam.mass_rev, ← Seam.mass_rev s.val, coe_revCut, SeamFlip.rev_rev]

open Filter Topology

private lemma squeeze (A B C : ℝ) (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → A ≤ B * (2*ε*C)) :
    A ≤ 0 := by
  let f (ε : ℝ) := B * (2 * ε * C)
  have t : Continuous f := continuous_const.mul ((continuous_const.mul continuous_id).mul continuous_const)
  have t' : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using (t.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact ge_of_tendsto t' (by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε e using h ε e.1 e.2)

namespace Seed
variable (S : Seed L M hr C) (k : I ↪ A) (b : J)
variable {i j : I} {s : Cut Seam} {p g : Cut P}

theorem side_high (ij : i ≠ j) (test : side s.val p.val g.val) :
    (S.view k b).Side i j s p g := by
  intro a f na nf _ af _
  refine ⟨max (a.val.mu + mass p.val)
    (max a.val.nu (f.val.nu + (s.val.nu + 1) + mass g.val)),
    fun D _ w d da dp dg => dirDist_eq_zero.mp (le_antisymm ?_ (dirDist_nonneg ..))⟩
  have wi := (max_le_iff.mp (w i)).1
  obtain ⟨wj,wg⟩ := max_le_iff.mp (max_le_iff.mp (w j)).2
  apply squeeze _ (mass p.val) (spect (mass r) D.width i j)
  intro ε he one
  obtain ⟨t,st,nt,ν⟩ := exists_close_nu s he
  let x := f.val.mu + t.val.mu + mass p.val
  obtain ⟨q,nq,oq,mq⟩ := PoleSite.fresh p.2 (posPart_nonneg x)
  let z : Cut P := ⟨q,nq⟩
  let c : Scene S I :=
    ⟨k,b,i,j,ij,D + unary i q,d.add (.of_nonneg (.unary _ _) (unary_nonneg _ nq))⟩
  have good : c.Good D := ⟨d,le_add_of_nonneg_right (unary_nonneg _ nq)⟩
  have e : c.h c.cap z = D := add_sub_cancel_right ..
  have room : c.Room (c.s c.cap f) t p g := by
    refine Scene.room_after nf nt ?_ ?_
    · simp only [c,width_add,Pi.add_apply]
      have h : x ≤ mass q := mq.symm ▸ le_posPart x
      simpa using h.trans (le_add_of_nonneg_left (d.nn i))
    · apply le_trans _ (wg.trans (width_mono good.le _))
      linarith only [ν,one]
  apply le_trans (Scene.distance good (seamCut i j a) (unaryCut i p)
    (seamCut i j f + unaryCut j g) da dp dg).le
  rw [sup_comm, Nonneg.coe_add,sub_add_eq_sub_sub]
  apply le_trans (Scene.descend room test st af na good e (Apart.symm oq) wi wj
    (sub_lt_self _ he))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith only [ν]) good.cost_nonneg)
    (map_nonneg _ p.2)

end Seed
end Widen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
