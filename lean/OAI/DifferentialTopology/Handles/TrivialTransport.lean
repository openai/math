module

public import OAI.DifferentialTopology.Handles.LocalizeContour

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {U : Set coordinatePlane} {G : Type} [Group G] {H : (timeParameter → coordinatePlane) → G}

lemma singleton_one : ConjugationClosedSubmonoid ({1} : Set G) :=
    ⟨rfl, fun p q => by simp[mem_singleton_iff.mp p, mem_singleton_iff.mp q]⟩

lemma InessentialIn.trivialTransport {X : Type}[TopologicalSpace X] {V W : Set X}
    {p : timeParameter → X}
   (q : InessentialIn V W) (i : ContinuousInto p W) (e : p 1 = p 0) : TrivialForAllTransports V p :=
   fun _ h => q _ h i e.symm

variable {E : Type}[NormedAddCommGroup E][NormedSpace ℝ E]
lemma convex_inessentialIn {V : Set E} (a : Convex ℝ V) : InessentialIn V V := by
  intro G _ J h p i e
  have := i.continuous
  let f : timeParameter×timeParameter → E := fun z => (1-z.2.val) • p z.1+z.2.val • p 0
  have u : ContinuousInto f V := ⟨by unfold f; fun_prop, fun z => a (i.mapsInto _) (i.mapsInto _)
     (sub_nonneg.mpr z.2.prop.2) z.2.prop.1 (by ring)⟩
  obtain ⟨l,-, d⟩ := h.conjugate_of_homotopy u (fun t => by simp [f, e])
  simpa[f, h.const _ (i.mapsInto 0)] using d

lemma diff_singleton_mem_nhdsWithin {X : Type}[TopologicalSpace X] {x : X} {A : Set X}
   (u:A∈𝓝 x):A\{x}∈𝓝[≠]x:=eventually_punctured_iff.mpr ((show ∀ᶠy in 𝓝 x,y∈A from u).mono fun _ i j=>⟨i,j⟩)

lemma concentric_loops_conjugate (h : IsPathTransport U H) (k : U ∈ 𝓝[≠] (0 : coordinatePlane)) :
    ∀ᶠr in 𝓝[>]0,∀ᶠs in 𝓝[>]0, ∃g∈transportValues U H (localSquareLoop 0 r 0) (localSquareLoop 0 s 0),
       H (localSquareLoop 0 r) = g ◩ H (localSquareLoop 0 s) := by
    obtain ⟨δ, m, j⟩ := nhds_basis_closedBall.mem_iff.mp (eventually_punctured_iff.mp k)
    filter_upwards[self_mem_nhdsWithin, (eventually_le_nhds m).filter_mono nhdsWithin_le_nhds] with r (d : 0<r) a
    filter_upwards[self_mem_nhdsWithin, (eventually_le_nhds d).filter_mono nhdsWithin_le_nhds] with s (e : 0<s) b
    have w : PuncturedRectangle U {0} (centeredInterval (0 : coordinatePlane).1 r d) (centeredInterval (0 : coordinatePlane).2 r d) := by
       constructor
       · simp [openRectangle, round_interior, d]
       rw [rectangle_round]
       intro x i
       exact j (closedBall_subset_closedBall a i.1) (by simpa using i.2)
    simp only [localSquareLoop]
    rw [rectangleLoop_rescaleSquare _ d, rectangleLoop_zero, rectangleLoop_val h w.admissibleBoundary]
    exact contour_transportValue h w s e (by rw [rectangle_round]; exact closedBall_subset_closedBall b)

def punctureOrigin (U : Set coordinatePlane) := U\{0}
lemma definingSubmersion_id (u : U ∈ 𝓝 (0 : coordinatePlane)) : DefiningSubmersion
    (punctureOrigin U) id 0 := by
   exact ⟨SmoothAt.id _, (InverseGerms.identity (0 : coordinatePlane)).localDiffeoAt.surjectiveDifferential, rfl, by
     filter_upwards [u] with x i
     simp[punctureOrigin, i]⟩

lemma pinP_thinDifference (o : IsOpen U) (w : (0 : coordinatePlane) ∈ U) : ThinDifference
    (punctureOrigin U) U {0} := by
   refine ⟨o.sdiff isClosed_singleton, o, sdiff_subset, fun x _ i => by
    obtain rfl := mem_singleton_iff.mp i
    exact ⟨_, definingSubmersion_id (o.mem_nhds w)⟩, 0,?_,?_⟩
   · exact CountablyParametrized.empty.subset (fun _ i => i.1.2 ⟨i.1.1, i.2⟩)
   intro x i
   exact (i.1.2 ⟨i.1.1, i.2⟩).elim

lemma Pin.trivialHolonomy (o : IsOpen U) (w : (0 : coordinatePlane) ∈ U) (v : Convex ℝ U)
 (h : IsPathTransport (punctureOrigin U) H)
 (a:∃ᶠr in 𝓝[>]0, H (localSquareLoop 0 r)=1):TrivialHolonomyOn H (punctureOrigin U):=by
  intro p i e
  have n := o.mem_nhds w
  let u := diff_singleton_mem_nhdsWithin n
  have y:∀ᶠr in 𝓝[>]0,H (localSquareLoop 0 r)=1:= (concentric_loops_conjugate h u).mono fun r d=>
    let ⟨_, l, m, _, j⟩ := (a.and_eventually d).exists
    by rw [j, l, map_one]
  refine mem_singleton_iff.mp (loop_value_generated_by_meridians h (pinP_thinDifference o w) singleton_one ?_ i rfl e.symm
      (InessentialIn.trivialTransport (convex_inessentialIn v) (i.mono sdiff_subset) e.symm))
  intro f z j m
  have eq : f z = 0 := j.1
  have r : LocalDiffeoAt f z := m.transverse id (eq.symm ▸ definingSubmersion_id n)
  filter_upwards [localSquareLoop_detSign h u r eq, y] with t T L
  intro g _
  obtain ⟨_,-, j⟩ := T
  rw[j, L, one_zpow, map_one, map_one]
  exact rfl

end DifferentialTopology.Handles

end

end

end OAI
