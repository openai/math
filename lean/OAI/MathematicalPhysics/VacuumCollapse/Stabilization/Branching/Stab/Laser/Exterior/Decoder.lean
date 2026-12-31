module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Audio
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Press
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Register
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Input
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Raw slow modulation data

To solve the formal matching problem for the exterior we work in linear
data spaces. Here we specify raw data for the slow part and a decoder.
Even for an inaccurate tiny perturbation, the decoded profile has valid
background geometry and in particular follows the slot law exactly. Thus
there is no error linear in the cusp size obstructing differentiation of
the residual to high orders.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances

open Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next

/-- Raw data for a slow modulation: two fields, a frame perturbation
and pages. -/
def Slow (θ : Turf) := Soft × (ℝ → Frame.Slot θ.a) × RunList

variable {θ : Turf}

instance : AddCommGroup (Slow θ) := by unfold Slow; infer_instance
instance : Module ℝ (Slow θ) :=
  (inferInstance : Module ℝ (Soft × (ℝ → Frame.Slot θ.a) × RunList))

namespace Slow

def mk (f : Soft) (s : ℝ → Frame.Slot θ.a) (p : RunList) : Slow θ := (f, s, p)

abbrev field (x : Slow θ) : TenField := x.1.1
abbrev shadow (x : Slow θ) : TenField := x.1.2
abbrev frame (x : Slow θ) : ℝ → Frame.Slot θ.a := x.2.1
abbrev pages (x : Slow θ) : RunList := x.2.2

end Slow

/-! ## Screens -/

namespace Board

variable (B : Board θ)

/-- Pages respond only in non-pinned jobs. -/
def Tagged (pin : Bool) (p : RunList) : Prop :=
  (∀ j, Function.support (p j) ⊆ Page.box B.venue) ∧ (pin = true → p = 0)

theorem tagged_stable (pin : Bool) : Screen.Stable (B.Tagged pin) where
  zero := ⟨fun _ _ h => (h rfl).elim, fun _ => rfl⟩
  add {p q} hp hq := by
    refine ⟨fun j => ?_, fun h => by rw [hp.2 h, hq.2 h, add_zero]⟩
    exact (Function.support_add (p j) (q j)).trans (Set.union_subset (hp.1 j) (hq.1 j))
  smul t {p} hp := by
    refine ⟨?_, fun h => by rw [hp.2 h, smul_zero]⟩
    intro j x hx
    exact hp.1 j (fun h => hx (show t • p j x = 0 by rw [h, smul_zero]))

def notesWindow (z : ℂ) : Window (ℤ × V 3) (V 3) :=
  (fun y : ℤ × V 3 => ⟨Prod.mk y.1, y.2, fare B.P z (y.1 * B.P)⟩) '' Set.univ

def notesScreen (z : Hy ℂ) : Screen RunList :=
  (Screen.window (B.notesWindow z)).pull (fun p x => p x.1 x.2)

theorem notesScreen_valid (z : Hy ℂ) : (B.notesScreen z).Valid :=
  .pull .window (.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩)

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {B} {z : Hy ℂ} {β : Budget} {A : Hy ℝ}

theorem notesScreen_test {p : Hy RunList} :
    (B.notesScreen z).test β A p ↔
      ∀ (j : Hy ℤ) (x : Hy (V 3)), AllJetAt β (A * fare B.P z (j * B.P)) (p j) x := by
  refine Iff.trans (tests_image (f := fun y : ℤ × V 3 => p y.1 y.2)) ?_
  exact ⟨fun h j x => h (j, x) (.of_forall trivial), fun h y _ => h y.1 y.2⟩

theorem notesScreen_family {p : Hy (P → RunList)} {U : Set P} :
    (B.notesScreen z).family β A U p ↔ B.Notes β A z U p := by
  refine Iff.trans (family_image (f := fun a (y : ℤ × V 3) => p a y.1 y.2)) ?_
  exact ⟨fun h a ha j x => h a ha (j, x) (.of_forall trivial),
    fun h a ha y _ => h a ha y.1 y.2⟩

end

def pagesSolo (pin : Bool) (z : Hy ℂ) : Screen RunList :=
  (B.notesScreen z).and (.require (B.Tagged pin))

def pagesPair (pin : Bool) (z : Hy ℂ) : Screen (Duo RunList) :=
  ((B.pagesSolo pin z).tup Bool).and (.require (Repeats z 1 Set.univ))

theorem pagesSolo_valid (pin : Bool) (z : Hy ℂ) : (B.pagesSolo pin z).Valid :=
  .and (B.notesScreen_valid z) (.require (.of_forall (B.tagged_stable pin)))

theorem pagesPair_valid (pin : Bool) (z : Hy ℂ) : (B.pagesPair pin z).Valid :=
  .and (B.pagesSolo_valid pin z).tup (.require (.of_forall (Repeats.stable ..)))

section
variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

def timesScreen (z : Hy ℂ) : Screen (ℝ → R) :=
  .window (.flat Set.univ (fare B.P z))

def timesPair (z : Hy ℂ) : Screen (Duo (ℝ → R)) :=
  ((B.timesScreen z).tup Bool).and (.require (Repeats z B.P Set.univ))

theorem timesPair_valid (z : Hy ℂ) : (B.timesPair z (R := R)).Valid :=
  .and (.tup .window) (.require (.of_forall (Repeats.stable ..)))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {B} {z : Hy ℂ} {β : Budget} {A : Hy ℝ}

theorem timesScreen_test {f : Hy (ℝ → R)} :
    (B.timesScreen z).test β A f ↔
      ∀ t : Hy ℝ, AllJetAt β (A * fare B.P z t) f t := by
  refine tests_flat.trans ?_
  exact ⟨fun h t => h t (.of_forall trivial), fun h t _ => h t⟩

theorem timesScreen_family {f : Hy (P → ℝ → R)} {U : Set P} :
    (B.timesScreen z).family β A U f ↔ B.Times β A z U f := by
  refine family_flat.trans ?_
  exact ⟨fun h a ha t => h a ha t (.of_forall trivial), fun h a ha t _ => h a ha t⟩

end

def slowPair (pin : Bool) (z : Hy ℂ) (d : ℝ) : Screen (Duo (Slow θ)) :=
  .and ((B.softPair z d Set.univ).pull (fun x i => (x i).1))
    (.and ((B.timesPair z).pull (fun x i => (x i).frame))
      ((B.pagesPair pin z).pull (fun x i => (x i).pages)))

theorem slowPair_valid (pin : Bool) (z : Hy ℂ) (d : ℝ) :
    (B.slowPair pin z d).Valid := by
  refine .and (.pull (B.softPair_valid ..) ?_)
    (.and (.pull (B.timesPair_valid ..) ?_) (.pull (B.pagesPair_valid ..) ?_))
  all_goals exact .of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## Lifting linear songs -/

open Branching.Wedge SmoothBranching.Wedge

section
variable [Tracks]

abbrev SingleNote (z : ℂ) (u : Song θ) :=
  WInput .base B.τ B.M.lo u (fare B.P z)

/-- A pair of linear songs to insert, together with primitive pages. -/
structure Chime (pin : Bool) (z : Hy ℂ) (β : Budget) (u : Hy (Duo (Song θ)))
    (pages : Hy (Duo RunList)) : Prop where
  shift : Ev (Turns z u (fun i => Song.shift B.P 1 (u i)))
  rates : Ev (∀ i, (u i).rates = 0)
  tape : Ev (∀ i j, (u i).tape j = Page.long θ (pages i j))
  ok : (B.pagesPair pin z).Ok β 1 pages
  input (i) : WInput β B.τ B.M.lo (u i) (fare B.P z)
  single : Ev (∀ i, B.SingleNote z (u i))

end

/-- Read back the Eulerian linear data in our decoder. -/
def Shows (u : Song θ) (l : Lilt θ) : Prop :=
  B.Reads (u.u.uncurry, u.slots) l

/-! ## Decoder criteria -/

structure Line (f : ℝ → Lilt θ) (h : Lilt θ) : Prop where
  slots (t) : HasDerivAt (fun y => (f y).slots t) (h.slots t) 0
  pages (j x) : HasDerivAt (fun y => (f y).pages j x) (h.pages j x) 0
  ξ (x) : HasDerivAt (fun y => (f y).ξ x) (h.ξ x) 0
  ζ (x) : HasDerivAt (fun y => (f y).ζ x) (h.ζ x) 0
  under (x) : HasDerivAt (fun y => (f y).under x) (h.under x) 0
  g : ∀ x ∈ B.E, HasDerivAt (fun y => (f y).g x) (h.g x) 0
  cusp : ∀ x ∈ B.E, HasDerivAt (fun y => (f y).cusp x) (h.cusp x) 0

/-- Ordinary decoder's medium certificate (use in `Ev`). -/
abbrev MediumStd [Cusp.Engine]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set X) (l : X → Lilt θ) := B.Medium U l

abbrev MediumPairStd [Cusp.Engine]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (z : ℂ) (U : Set X) (l : X → Lilt θ) (dl : X → Duo (Lilt θ)) :=
  B.MediumPair z U l dl

end Board

set_option genInjectivity false
set_option genSizeOf false

/-- Decode raw slow data. The second function produces the Eulerian
variation in a given direction (we always use a pair for this variation).
We need a curve differentiation property only at the root and unit twist. -/
structure Organ (θ : Turf) where
  run : Slow θ → Lilt θ
  drun : ℂ → Slow θ → Duo (Slow θ) →ₗ[ℝ] Duo (Lilt θ)

namespace Board

variable (B : Board θ)
variable [Cusp.Engine]
variable (o : Organ θ)

local notation "H" => (θ.prominence : ℝ)

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Hums (U : Set X) (s : Hy (X → Slow θ)) : Prop where
  medium : B.Medium U (fun p => o.run (s p))
  std : Ev (B.MediumStd U (fun p => o.run (s p)))
  tracks : B.capsule.Tracks U (fun p => B.muted (o.run (s p)))
  off : Ev (∀ p ∈ U, Set.EqOn (o.run (s p)).g (B.key.base + (s p).field) (B.E \ B.chip))

structure HumsPair (pin : Bool) (z : Hy ℂ) (U : Set X) (s : Hy (X → Slow θ))
    (v : Hy (X → Duo (Slow θ))) : Prop where
  medium : B.MediumPair z U (fun p => o.run (s p)) (fun p => o.drun z (s p) (v p))
  std : Ev (B.MediumPairStd z U (fun p => o.run (s p)) (fun p => o.drun z (s p) (v p)))
  off : Ev (∀ p ∈ U, ∀ i, Set.EqOn (o.drun z (s p) (v p) i).g (v p i).field (B.E \ B.chip))
  pinned : pin = true → Ev (∀ p ∈ U, ∀ i, (o.drun z (s p) (v p) i).pages = 0)

end

/-- Properties needed from the slow decoder. Here `d` is the order
of the sector error (difference of raw field and raw shadow). -/
structure Tuned [Tracks] (p₀ : Page) : Prop where
  root : B.Root p₀ (o.run 0)
  lens : (B.stem (o.run 0)).lens (Cusp.focus θ) = B.τ.tip.lens (Cusp.focus θ)
  play {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {r : ℝ} (hr : 0 < r) {s : Hy (X → Slow θ)} {ε : Hy ℝ}
      (hpos : Ev (0 < ε)) (he : ε ≺ 1)
      (hs : (B.slowPair false 1 (H + 4)).FamilyOk .base ε (Metric.ball 0 r) (fun p _ => s p)) :
      B.Hums o (Metric.ball 0 r) s ∧
      ∀ {pin : Bool} {z : Hy ℂ} {v : Hy (X → Duo (Slow θ))} {d : ℝ},
      B.Allowed pin z → (d = H ∨ d = H + 4) →
      (B.slowPair pin z d).FamilyOk .base 1 (Metric.ball 0 r) v →
      B.HumsPair o pin z (Metric.ball 0 r) s v
  line {v : Hy (Duo (Slow θ))} {ε : Hy ℝ}
      (hpos : Ev (0 < ε)) (he : ε ≺ 1)
      (hv : (B.slowPair false 1 (H + 4)).Ok .base ε v) :
      Ev (∀ i, B.Line (fun y => (o.run (y • v i)).film)
        ((o.run 0).dfilm (o.drun 1 0 v i)))
  insert_song {pin : Bool} {z : Hy ℂ} {β : Budget} {d : ℝ} (hz : B.Allowed pin z)
      (hd : d = H ∨ d = H + 4) {u : Hy (Duo (Song θ))} {pages : Hy (Duo RunList)}
      (h : B.Chime pin z β u pages) :
      ∃ v : Hy (Duo (Slow θ)), (B.slowPair pin z d).Ok β 1 v ∧
        Ev (∀ i, B.Shows (u i) (o.drun z 0 v i))
  insert_field {pin : Bool} {z : Hy ℂ} {β : Budget} {d : ℝ} (hz : B.Allowed pin z)
      (hd : d = H ∨ d = H + 4) {f : Hy (Duo TenField)}
      (h : (B.softPair z d Set.univ).Ok β 1 (fun i => (f i, 0))) :
      ∃ v : Hy (Duo (Slow θ)), (B.slowPair pin z d).Ok β 1 v ∧
        Ev (∀ i, B.Reads (f i, 0) (o.drun z 0 v i))

end Board

class Decoder where
  organ (e : Cal.Env) : Organ e.θ

class Decoder.API [Decoder] [Requested] [Keys] [Album.Base] [Port.Control.Base]
    [Ray.Layout] [Plan] [Mount] [Cusp.Engine] [Tracks] : Prop where
  tuned {e} (he : Requested.valid e) :
    (board e).Tuned (organ e) (Album.Base.zero e).band.page

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
