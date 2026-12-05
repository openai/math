module

public import OAI.DifferentialTopology.InducedOrientations
public import OAI.DifferentialTopology.AvoidancePaths

namespace OAI

@[expose] public section

/-! Extend an orientation over a thin set. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def inducedSign (b : Orientation Y E) (f : X → Y) (x : X) (A : E →L[ℝ] Ambient X) :=
   b.frameSign (f x) (differential f x ∘L A)

variable {b : Orientation Y E} {f : X → Y} {K : Set X}

def OrientationGerm (b : Orientation Y E) (f : X → Y) (K : Set X)
  (A : X → E →L[ℝ] Ambient X) (L : X → Ambient X →L[ℝ] E) (s : ℤˣ) (x : X) :=
    ∀ᶠ u in 𝓝 x, TangentFrame u (A u) (L u) ∧
      ContinuousAt A u ∧ ContinuousAt L u ∧ (u ∉ K → inducedSign b f u (A u) = s)

lemma eventually_inducedSign_eq
   {U : Set X} {A : X → E →L[ℝ] Ambient X} {L : X → Ambient X →L[ℝ] E}
   (v : ∀ u ∈ U, TangentFrame u (A u) (L u))
   (c : ∀ u ∈ U, ContinuousAt A u)
   (m : ∀ u ∈ U, LocalDiffeoAt f u)
   (d : IsPreconnected U) (b : Orientation Y E) :
   ∀ x ∈ U,∀ y ∈ U, inducedSign b f y (A y) = inducedSign b f x (A x) := by
 intro x k y g
 refine d.induction₂'
    (fun x y => inducedSign b f y (A y) = inducedSign b f x (A x))
    (fun u j => ?_)
    (fun _ _ _ _ _ _ p q => q.trans p) k g

 exact (b.orientation ((v u j).forward (m u j))
   (m u j).smoothAt.continuousAt.continuousWithinAt
   ((m u j).smoothAt.differential_smooth.continuousAt.continuousWithinAt.clm_comp (c u j).continuousWithinAt)
   (l:=fun z => L z ∘L inverseDifferential f z)
   (by filter_upwards [self_mem_nhdsWithin] with z i; exact (v z i).forward (m z i))).mono fun _ r => ⟨r, r.symm⟩

lemma CountablyParametrized.exists_orientationGerm {k} (t : CountablyParametrized k K)
   (small : 1+k<finrank ℝ E)
   (d : HasDimension X (finrank ℝ E))
   (b : Orientation Y E)
   (e : ∀ x, x ∉ K → LocalDiffeoAt f x)
   (x : X) :
   ∃ A L s, OrientationGerm b f K A L s x := by
 obtain ⟨p, _, u⟩ := has_chart x E (d x)
 obtain ⟨U, ⟨o, m, c⟩, r⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp u.localDiffeoAt.near
 obtain a := t.isPathConnected_complement d small o c
 obtain ⟨y, q⟩ := a.nonempty
 have h := eventually_inducedSign_eq (L := differential p) (A := inverseDifferential p)
    (fun _ i => (r i.1).coordinate)
    (fun _ i => (r i.1).smoothAt_inverseDifferential.continuousAt)
    (fun _ j => e _ j.2)
    a.isConnected.2 b y q
 exact ⟨_, _, _, (o.eventually_mem m).mono fun z n =>
    ⟨(r n).coordinate, (r n).smoothAt_inverseDifferential.continuousAt, (r n).smoothAt.differential_smooth.continuousAt,
       fun k => h z ⟨n, k⟩⟩⟩

variable {A C : X → E →L[ℝ] Ambient X} {L M : X → Ambient X →L[ℝ] E} {x : X} {s u : ℤˣ}

lemma OrientationGerm.center (a : OrientationGerm b f K A L s x) : TangentFrame x (A x) (L x) :=
  (show ∀ᶠ u in 𝓝 x, TangentFrame u _ _ ∧ _ from a).self_of_nhds.1

lemma OrientationGerm.compare
    (t : ∃ᶠ z in 𝓝 x,z∉K)
    (e : ∀ x, x ∉ K → LocalDiffeoAt f x)
    (a : OrientationGerm b f K A L s x)
    (c : OrientationGerm b f K C M u x) :
    u = s * detSign (L x ∘L C x) := by
 have r := a.center.link c.center
 unfold OrientationGerm at a c
 obtain ⟨z, k, ⟨v, w, h, j⟩, ⟨p, o, n, d⟩, l⟩ :=
    (t.and_eventually (a.and (c.and <|
      (a.self_of_nhds.2.2.1.clm_comp c.self_of_nhds.2.1).eventually (detSign_near r)))).exists
 change detSign _ = detSign (L x ∘L C x) at l
 rw [← l,←d k,←j k, inducedSign, inducedSign, b.change_frame (v.forward (e z k)) (p.forward (e z k)), p.glue v (e z k)]

lemma CountablyParametrized.extends_orientation {k}
    (t : CountablyParametrized k K) (small : 1+k<finrank ℝ E)
    (d : HasDimension X (finrank ℝ E))
    (b : Orientation Y E)
    (e : ∀ x, x ∉ K → LocalDiffeoAt f x) :
    Nonempty (Orientation X E) := by
 choose A L s h using t.exists_orientationGerm small d b e
 exact ⟨{
    frameSign := frameSign (fun x => L x x) s
    transformationRule := fun {x _ _} v {_} w => frameSign_comp (L := fun x => L x x) (h x).center _ v w
    localFrame := fun x => by
      have m := h x
      unfold OrientationGerm at m
      refine ⟨A x, L x, m.self_of_nhds.2.1, m.self_of_nhds.2.2.1,?_⟩
      filter_upwards [eventually_eventually_nhds.mpr m] with y a
      have n : ∃ᶠ z in 𝓝 y,z∉K := by
        intro w
        obtain ⟨W, q, o, j⟩ := _root_.mem_nhds_iff.mp w
        obtain ⟨_, z₁, z₂⟩ := t.point d (by omega) o ⟨_, j⟩
        exact q z₁ z₂
      exact ⟨a.self_of_nhds.1, (OrientationGerm.compare n e (h y)
         (show OrientationGerm b f K (A x) (L x) (s x) y from a)).symm.trans
         (frameSign_self (L := fun x => L x x) (h x).center s).symm⟩
 }⟩

end DifferentialTopology

end

end

end OAI
