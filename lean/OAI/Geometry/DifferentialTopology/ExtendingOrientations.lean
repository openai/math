import OAI.Geometry.DifferentialTopology.IsotopyByOrientation

/-!
An orientation pulled back by a regular map extends across an exceptional set of smooth codimension
at least two.
-/

/-! Extend an orientation over a thin set. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def pullbackSign (b : Orientation Y E) (f : X → Y) (x : X) (A : E →L[ℝ] Ambient X) :=
   b.read (f x) (ambientDeriv f x ∘L A)

variable {b : Orientation Y E} {f : X → Y} {K : Set X}

def OrientedFrameOff (b : Orientation Y E) (f : X → Y) (K : Set X)
  (A : X → E →L[ℝ] Ambient X) (L : X → Ambient X →L[ℝ] E) (s : ℤˣ) (x : X) :=
    ∀ᶠ u in 𝓝 x, IsFrame u (A u) (L u) ∧
      ContinuousAt A u ∧ ContinuousAt L u ∧ (u ∉ K → pullbackSign b f u (A u) = s)

lemma pullbackSign_along
   {U : Set X} {A : X → E →L[ℝ] Ambient X} {L : X → Ambient X →L[ℝ] E}
   (v : ∀ u ∈ U, IsFrame u (A u) (L u))
   (c : ∀ u ∈ U, ContinuousAt A u)
   (m : ∀ u ∈ U, DifferentialTopology.RegularAt f u)
   (d : IsPreconnected U) (b : Orientation Y E) :
   ∀x ∈ U, ∀y ∈ U, pullbackSign b f y (A y) = pullbackSign b f x (A x) := by
 intro x k y g
 refine d.induction₂'
    (fun x y => pullbackSign b f y (A y) = pullbackSign b f x (A x))
    (fun u j => ?_)
    (fun _ _ _ _ _ _ p q => q.trans p) k g

 exact (b.eventually_sign_eq ((v u j).forward (m u j))
   (m u j).smoothAt.cont.continuousWithinAt
   ((m u j).smoothAt.ambientDeriv.cont.continuousWithinAt.clm_comp (c u j).continuousWithinAt)
   (l := fun z => L z ∘L inverseDeriv f z)
   (by filter_upwards [self_mem_nhdsWithin] with z i; exact (v z i).forward (m z i))).mono fun _ r => ⟨r,r.symm⟩

lemma SmoothDimLE.exists_orientedFrameOff {k} (t : SmoothDimLE k K)
   (small : 1+k < finrank ℝ E)
   (d : HasDimension X (finrank ℝ E))
   (b : Orientation Y E)
   (e : ∀x, x ∉ K → DifferentialTopology.RegularAt f x)
   (x : X) :
   ∃ A L s, OrientedFrameOff b f K A L s x := by
 obtain ⟨p, _, u⟩ := has_chart x E (d x)
 obtain ⟨U, ⟨o, m, c⟩, r⟩ :=
   (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp u.regularAt.eventually
 obtain a := t.isPathConnected_diff d small o c
 obtain ⟨y, q⟩ := a.nonempty
 have h := pullbackSign_along (L := ambientDeriv p) (A := inverseDeriv p)
    (fun _ i => (r i.1).coordinate)
    (fun _ i => (r i.1).smoothAt_inverseDeriv.cont)
    (fun _ j => e _ j.2)
    a.isConnected.2 b y q
 exact ⟨_, _, _, (o.eventually_mem m).mono fun z n =>
    ⟨(r n).coordinate, (r n).smoothAt_inverseDeriv.cont, (r n).smoothAt.ambientDeriv.cont,
       fun k => h z ⟨n, k⟩⟩⟩

variable {A C : X → E →L[ℝ] Ambient X} {L M : X → Ambient X →L[ℝ] E} {x : X} {s u : ℤˣ}

lemma OrientedFrameOff.center (a : OrientedFrameOff b f K A L s x) : IsFrame x (A x) (L x) :=
  (show ∀ᶠ u in 𝓝 x, IsFrame u _ _ ∧ _ from a).self_of_nhds.1

lemma OrientedFrameOff.compare
    (t : ∃ᶠ z in 𝓝 x, z ∉ K)
    (e : ∀x, x ∉ K → DifferentialTopology.RegularAt f x)
    (a : OrientedFrameOff b f K A L s x)
    (c : OrientedFrameOff b f K C M u x) :
    u = s * detSign (L x ∘L C x) := by
 have r := a.center.invertible_changeBasis c.center
 unfold OrientedFrameOff at a c
 obtain ⟨z, k, ⟨v, w, h, j⟩, ⟨p, o, n, d⟩, l⟩ :=
    (t.and_eventually (a.and (c.and <|
      (a.self_of_nhds.2.2.1.clm_comp c.self_of_nhds.2.1).eventually (detSign_eventually r)))).exists
 change detSign _ = detSign (L x ∘L C x) at l
 rw [← l, ←d k, ←j k, pullbackSign, pullbackSign, b.sign_eq_mul (v.forward (e z k))
     (p.forward (e z k)), p.glue v (e z k)]

lemma SmoothDimLE.pullbackSign {k}
    (t : SmoothDimLE k K) (small : 1+k < finrank ℝ E)
    (d : HasDimension X (finrank ℝ E))
    (b : Orientation Y E)
    (e : ∀x, x ∉ K → DifferentialTopology.RegularAt f x) :
    Nonempty (Orientation X E) := by
 choose A L s h using t.exists_orientedFrameOff small d b e
 exact ⟨{
    read := frameSign (fun x => L x x) s
    changeBasis := fun {x _ _} v {_} w => frameSign_comp (L := fun x => L x x) (h x).center _ v w
    locallyConstant := fun x => by
      have m := h x
      unfold OrientedFrameOff at m
      refine ⟨A x, L x, m.self_of_nhds.2.1, m.self_of_nhds.2.2.1, ?_⟩
      filter_upwards [eventually_eventually_nhds.mpr m] with y a
      have n : ∃ᶠ z in 𝓝 y, z ∉ K := by
        intro w
        obtain ⟨W, q, o, j⟩ := _root_.mem_nhds_iff.mp w
        obtain ⟨_, z₁, z₂⟩ := t.point d (by omega) o ⟨_, j⟩
        exact q z₁ z₂
      exact ⟨a.self_of_nhds.1, (OrientedFrameOff.compare n e (h y)
         (show OrientedFrameOff b f K (A x) (L x) (s x) y from a)).symm.trans
         (frameSign_self (L := fun x => L x x) (h x).center s).symm⟩
 }⟩

end

end OAI.Geometry.DifferentialTopology
