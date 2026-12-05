module

public import OAI.DifferentialTopology.Handles.StableTransport
public import OAI.DifferentialTopology.Handles.PatchNeighborhoods

/-! Detecting commutation by path transport on local patches. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

structure SheetPatch (U R W : Set X) : Prop where
   productPatch : IsProductPatch U W
   subset : W ⊆ R
   nonempty : W.Nonempty

/-- Relative commutativity against every comparison path between eligible patches. -/
def PatchCommutation (U R B : Set X) (H : (timeParameter → X) → G) :=
 ∀ {W V}, SheetPatch U R W → SheetPatch U B V →∀ {p : timeParameter → X}, ContinuousInto p U → p 0 ∈ W → p 1 ∈ V →
       CommutesAfterTransport (U ∩ W) (U ∩ V) H (p 0) (p 1) (H p)

variable {R V W : Set X} {b : X}

/-- All regular sheet patches sampled in R. -/
structure CoveredByPatches (U V R : Set X) : Prop extends ThinDifference U V R where
 covers :∀ x ∈ V\U, x ∈ R →∃ W, SheetPatch U R W ∧ x ∈ W

structure TransportedPatchValues (U R : Set X) (D : Set G) (H : (timeParameter → X) → G)
    (b : X) : Prop where
 transportedValues : ∀ {W}, SheetPatch U R W →∀ {x t}, t ∈ transportValues U H b x →
    ∀ q ∈ transportValues (U ∩ W) H x x, (t ◩ q) ∈ D

variable {D : Set G}

lemma CoveredByPatches.of_complement_chart
 (k : ThinDifference U V R) (r : IsOpen R)
 (a :∀ x ∈ V\U, x ∈ R → HasProductPatch U x) : CoveredByPatches U V R := by
  refine ⟨k,?_⟩
  intro x i j
  obtain ⟨_, n, t⟩ := a x i j
  obtain ⟨_, s, w, d⟩ := t.shrink n i.2 (r.mem_nhds j)
  exact ⟨_, ⟨s, d, ⟨x, w⟩⟩, w⟩

lemma TransportedPatchValues.allowedMeridians (m : TransportedPatchValues U R D H b)
 (k : CoveredByPatches U V R) :
 AllowedMeridians (R ∩ V) U D H b := by
 intro f z j t
 obtain ⟨_, x⟩ := t.hasDefiningFunction
 have n : f z ∉ U := (x.exterior_iff.self_of_nhds).mpr x.zero
 obtain ⟨W, a, v⟩ := k.covers (f z) ⟨j.2, n⟩ j.1
 exact (eventually_mem_complement t.smoothAt (a.productPatch.isOpen.mem_nhds v) t.isolated).mono fun _ i _ u =>
  m.transportedValues a u _ ⟨_, i, rfl, by simp[localSquareLoop_closed], rfl⟩

def commutant (q : G) := {a|Commute a q}
lemma conjClosed_centralizer (q : G) : ConjugationClosedSubmonoid (commutant q) :=
    ⟨Commute.one_left _, fun u v => Commute.mul_left u v⟩

variable {B Z : Set X}

lemma PatchCommutation.leads (l : PatchCommutation U R B H)
 {V : Set X} (d : SheetPatch U R W) (e : SheetPatch U B V)
 {g : G} {x y : X} (i : g ∈ transportValues U H x y) (p : x ∈ W) (q : y ∈ V) :
  CommutesAfterTransport (U ∩ W) (U ∩ V) H x y g := by
 obtain ⟨t, j, rfl, rfl, rfl⟩ := i
 exact l d e j p q

lemma PatchCommutation.transportedPatchValues_conj (l : PatchCommutation U R B H)
    (h : IsPathTransport U H)
   (d : SheetPatch U B V) {y : X} {u v : G} (i : u ∈ transportValues U H b y) (j : v ∈ transportValues (U ∩ V) H y y) :
   TransportedPatchValues U R (commutant (u ◩ v)) H b := by
 constructor
 intro W a x t r g s
 have p : x ∈ W := by obtain ⟨_, k, rfl,-⟩ := s; exact (k.mapsInto _).2
 have q : y ∈ V := by obtain ⟨_, k, rfl,-⟩ := j; exact (k.mapsInto _).2
 have w := ((l.leads a d (h.chain (h.inv_mem r) i) p q).commute s j).map (MulAut.conj t)
 rw[←conj_mul, mul_inv_cancel_left] at w
 exact w

theorem PatchCommutation.commute_of_patch_relations (l : PatchCommutation U R B H)
 (h : IsPathTransport U H) (a : CoveredByPatches U V R) (d : CoveredByPatches U Z B)
 {p q : timeParameter → X} (i : ContinuousInto p U) (j : ContinuousInto q U)
 (w : p 0 = p 1) (u : q 0 = q 1) (v : p 0 = q 0)
 (p': TrivialForAllTransports V p) (q': TrivialForAllTransports Z q) : Commute (H p) (H q) := by
  have m : TransportedPatchValues U B (commutant (H p)) H (p 0) :=
    by
      constructor
      intro _ k _ t y r s
      apply Commute.symm
      exact loop_value_generated_by_meridians h a.toThinDifference (conjClosed_centralizer (t ◩ r)) ((l.transportedPatchValues_conj h k y s).allowedMeridians a) i rfl w.symm p'
  exact Commute.symm
    (loop_value_generated_by_meridians h d.toThinDifference (conjClosed_centralizer _) (m.allowedMeridians d) j v.symm (u.symm.trans v.symm) q')

variable {T : Set (timeParameter → X)}
def VanishesUnderCommutation (U R B : Set X) (T : Set (timeParameter → X)) : Prop :=
   ∀ {G : Type}[Group G] (H : (timeParameter → X) → G), IsPathTransport U H → PatchCommutation U R B H →∀ p ∈ T, H p = 1

end DifferentialTopology.Handles

end

end

end OAI
