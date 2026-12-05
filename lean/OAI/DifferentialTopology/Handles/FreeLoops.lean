module

public import OAI.DifferentialTopology.Handles.SeparatingTransport
public import OAI.DifferentialTopology.CircleCoordinates
public import OAI.DifferentialTopology.Handles.DiskCriterion

namespace OAI

@[expose] public section

/-! Based and free loops. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]

def circleIsometry : ℂ ≃ₗᵢ[ℝ] euclidean 2 :=
  (splitOfDim (by simp) : OrthogonalSplit ℂ (euclidean 1) ℝ).transition (splitLastAxis 1)

def planeCircleParam (t : timeParameter) := sphereIsometry circleIsometry (circleParam t)

@[fun_prop] lemma planeCircleParam_cont : Continuous planeCircleParam :=
  (continuous_iff_continuousAt.mpr fun x => (smoothAt_sphereIsometry circleIsometry x).continuousAt).comp
    ((continuous_iff_continuousAt.mpr fun x => (smoothAt_circleParam x).continuousAt).comp continuous_subtype_val)

lemma planeCircleParam_surj : Surjective planeCircleParam := by
 intro x
 obtain ⟨t, l, d⟩ := circleParam_Ico 0 (sphereIsometry circleIsometry.symm x)
 exact ⟨⟨t, l.1, by simpa using l.2.le⟩,
   Eq.trans (congr_arg (sphereIsometry circleIsometry) d) (symm_sphereIsometry _ _)⟩

omit [TopologicalSpace X] in
lemma planeCircleParam_once {p : timeParameter → X} (e : p 0 = p 1) {x y}
    (d : planeCircleParam x = planeCircleParam y) :
   p x = p y := by
 have w : circleParam x.val = circleParam y.val :=
   (sphereIsometry_symm circleIsometry _).symm.trans ((congr_arg (sphereIsometry circleIsometry.symm) d).trans (sphereIsometry_symm ..))
 rcases circleParam_iff.mp w with ⟨i, j⟩
 have l : -1 ≤ i := by
   exact_mod_cast (show (-1 : ℝ) ≤ (i : ℝ) from by linarith [x.prop.1, y.prop.2])
 have h : i ≤ 1 := by
   exact_mod_cast (show (i : ℝ) ≤ 1 from by linarith [x.prop.2, y.prop.1])
 interval_cases i <;> norm_num at j
 · rwa [show x = 0 from Subtype.ext (by show x.val = 0; linarith [x.prop.1, y.prop.2]),
    show y = 1 from Subtype.ext (by show y.val = 1; linarith [x.prop.1, y.prop.2])]
 · exact congr_arg p (Subtype.ext (by linarith))
 rw [show y = 0 from Subtype.ext (by show y.val = 0; linarith [x.prop.2, y.prop.1]),
    show x = 1 from Subtype.ext (by show x.val = 1; linarith [x.prop.2, y.prop.1]), e]

lemma planeCircleParam_ends : planeCircleParam 1 = planeCircleParam 0 := by simp [planeCircleParam]

lemma exists_circle_factorization {p : timeParameter → X}
   (c : Continuous p) (e : p 1 = p 0) :
   ∃ k : unitEuclideanSphere 2 → X, Continuous k ∧ p = k ∘ planeCircleParam := by
 choose g v using planeCircleParam_surj
 have t : p ∘ g ∘ planeCircleParam = p := funext fun x => planeCircleParam_once e.symm (v _)
 exact ⟨_, ((planeCircleParam_cont.isClosedMap.isQuotientMap planeCircleParam_cont planeCircleParam_surj).continuous_iff
       (g := p ∘ g)).mpr (by rwa [comp_assoc, t]), t.symm⟩

lemma TrivialForAllTransports.hasDiskExtension {f : unitEuclideanSphere 2 → X}
    (h : TrivialForAllTransports univ (f ∘ planeCircleParam))
    (c : Continuous f) : HasDiskExtension f := by
 let p := f ∘ planeCircleParam
 obtain ⟨u, v⟩ := TransportEquivalent.exists_relative_homotopy (p := p)
    (q := fun _ => p 0) (U := univ) (fun H a => (h H a).trans (a.const _ trivial).symm)
    ⟨c.comp planeCircleParam_cont, by simp⟩ (.const trivial) rfl (congr_arg f planeCircleParam_ends)
 choose g w using planeCircleParam_surj
 let P := u ∘ Prod.map (id (α := timeParameter)) g
 have j : Continuous P := by
   let F := Prod.map (id (α := timeParameter)) planeCircleParam
   have t : Continuous F := continuous_id.prodMap planeCircleParam_cont
   apply (t.isClosedMap.isQuotientMap t ?_).continuous_iff.mpr
   convert! v.continuous
   ext ⟨r, t⟩
   refine planeCircleParam_once (p := fun t => u (r, t))
      ((v.startFixed r).trans ((congr_arg f planeCircleParam_ends).symm.trans (v.endFixed r).symm)) (w _)
   exact Function.surjective_id.prodMap planeCircleParam_surj
 exact HasDiskExtension.edges (homotopicOn_of_unitInterval j (fun x => (v.left _).trans (congr_arg f (w x)))
    (fun x => v.right _)) (HasDiskExtension.const (p 0))

lemma HasDiskExtension.trivialForAllTransports {f : unitEuclideanSphere 2 → X}
    (c : HasDiskExtension f) :
  TrivialForAllTransports univ (f ∘ planeCircleParam) := by
 obtain ⟨x, u, a⟩ := c.trivialTransport
 intro G _ H h
 have m := h.squareLaw (p := fun z => u (z.1.val, planeCircleParam z.2))
   ⟨a.continuousOn.comp_continuous (f := fun z : timeParameter × timeParameter => (z.1.val, planeCircleParam z.2)) (by fun_prop)
    (fun z => ⟨z.1.prop, trivial⟩), by simp⟩
 simp only [(show (0 : timeParameter).val = 0 from rfl), (show (1 : timeParameter).val = 1 from rfl),
    a.initial (mem_univ _), a.final (mem_univ _), h.const x trivial, planeCircleParam_ends, mul_one] at m
 exact mul_right_cancel (m.symm.trans (one_mul _).symm)

lemma SphereExtensionProperty.trivialForAllTransports (v : SphereExtensionProperty X 2)
    {p : timeParameter → X} (c : Continuous p) (e : p 0 = p 1) :
  TrivialForAllTransports univ p := by
 obtain ⟨k, d, rfl⟩ := exists_circle_factorization c e.symm
 exact (v k d).trivialForAllTransports

/-- Loop transport is trivial on K for every ambient path transport. -/
def TrivialHolonomyOn (H : (timeParameter → X) → Y) [One Y] (K : Set X) :=
    ∀ {p}, ContinuousInto p K → p 0 = p 1 → H p = 1

def InessentialIn (V K : Set X) :=
    ∀ {G : Type} [Group G], ∀ H : (timeParameter → X) → G, IsPathTransport V H → TrivialHolonomyOn H K

lemma InessentialIn.restrict {V K W L : Set X} (a : InessentialIn V K)
   (d : V ⊆ W) (m : L ⊆ K) : InessentialIn W L :=
  fun _ h _ b => a _ (h.restrict d) (b.mono m)

lemma InessentialIn.fill (a : InessentialIn (univ : Set X) univ) : SphereExtensionProperty X 2 :=
   fun f c => TrivialForAllTransports.hasDiskExtension
      (fun H h => a H h ⟨c.comp planeCircleParam_cont, by simp⟩ (congr_arg f planeCircleParam_ends.symm)) c

end DifferentialTopology.Handles

end

end

end OAI
