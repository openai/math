module

public import OAI.DifferentialTopology.Handles.ExteriorCondition
public import OAI.DifferentialTopology.Handles.AccessPaths
public import OAI.DifferentialTopology.Handles.TransverseSquare

/-! Local complements of regular sheets and triviality of meridian transport. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma localDiffeoAt_realProdToComplex (t : coordinatePlane) :
    LocalDiffeoAt Complex.equivRealProdCLM.symm t :=
  InverseGerms.localDiffeoAt (g := Complex.equivRealProdCLM)
   ⟨⟨SmoothAt.lin Complex.equivRealProdCLM.symm.toContinuousLinearMap _,
       SmoothAt.lin Complex.equivRealProdCLM.toContinuousLinearMap _, Eventually.of_forall (by simp)⟩,
       Eventually.of_forall (fun _ => ContinuousLinearEquiv.symm_apply_apply ..)⟩

variable {A U V W B L : Set complexTwoSpace} {x : complexTwoSpace}

lemma RegularSheetPoint.exhibit
    (s : RegularSheetPoint W x)
    (a : A ∈ 𝓝 x) (l : L ∈ 𝓝 x) :
    ∃ M, x ∈ M ∧ IsProductPatch (A\W) M ∧ M ⊆ L := by

 obtain ⟨f, ⟨z, _⟩, rfl, t, rfl, e⟩ := s
 let y : coordinatePlane := Complex.equivRealProdCLM z
 let j := Prod.map Complex.equivRealProdCLM.symm Complex.equivRealProdCLM.symm
 have w : j (y, 0) = (z, 0) := Prod.ext (ContinuousLinearEquiv.symm_apply_apply ..) (map_zero _)
 have r : LocalDiffeoAt j (y, 0) := (localDiffeoAt_realProdToComplex _).prodMap (localDiffeoAt_realProdToComplex _)
 have v := r.join (w.symm ▸ t)
 have m:∀ᶠq in 𝓝 (y,0), (f∘j) q ∉A\W ↔ q.2=0:=by
    filter_upwards[r.smoothAt.continuousAt.eventually (w.symm ▸ e),
       v.smoothAt.continuousAt.eventually (show ∀ᶠp in 𝓝 (f (j (y,0))),p∈A from congrArg f w ▸ a)] with q t h
    exact ((not_congr (and_iff_right h)).trans not_not).trans
       (t.trans <| map_eq_zero_iff _ Complex.equivRealProdCLM.symm.injective)
 obtain ⟨C, D, u, k, b⟩ := patchData_of_chart v m ((congrArg f w).symm ▸ l : L ∈ 𝓝 (f (j (y, 0))))
 exact ⟨patchImage (f ∘ j) C D, ⟨(y, 0), ⟨mem_of_mem_nhds u, k.containsZero⟩, congrArg f w⟩, k.productPatch, b⟩

lemma RegularSheetPoint.hasLocalComplementChart (s : RegularSheetPoint W x) (a : A ∈ 𝓝 x) :
    HasProductPatch (A\W) x := by
  obtain ⟨_, m, w,-⟩ := s.exhibit a a
  exact ⟨_, m, w⟩

/-- The meridian has trivial transport in the specified open set A. -/
def HasTrivialMeridian (A W : Set complexTwoSpace) (x : complexTwoSpace) : Prop :=
    RegularSheetPoint W x ∧ x ∈ A ∧
    ∀ {D : Type}[Group D] {H : (timeParameter → complexTwoSpace) → D}, IsPathTransport (A\W) H → LocallyTrivialHolonomy (A\W) H x

lemma HasTrivialMeridian.exists_inessential_neighborhood (g : HasTrivialMeridian A W x)
    (o : IsOpen A) (u : IsOpen (A\W)) :
    ∃ N ∈ 𝓝 x, HasInessentialNeighborhood (A\W) (N\W) := by
 obtain ⟨M, p, l, v⟩ := g.1.exhibit (o.mem_nhds g.2.1) (o.mem_nhds g.2.1)
 refine ⟨M, l.isOpen.mem_nhds p, A\W ∩ M, u.inter l.isOpen,
    fun _ y => ⟨⟨v y.1, y.2⟩, y.1⟩, inter_subset_left,?_⟩
 intro _ _ _ h
 exact l.trivialHolonomy h p (fun n => n.2 g.1.mem_support) (g.2.2 h)

variable {D : Type}[Group D] {H : (timeParameter → complexTwoSpace) → D}

lemma LocallyTrivialHolonomy.restrict_ambient (t : LocallyTrivialHolonomy U H x) (s : A ⊆ U) :
    LocallyTrivialHolonomy A H x := by
 obtain ⟨a, n, h⟩ := t
 exact ⟨a, n, fun i => h (i.mono (inter_subset_inter_left _ s))⟩

lemma HasTrivialMeridian.propagate_connected
    (o : IsOpen A)
    (c : IsPreconnected V) (v : V ⊆ A ∩ regularLocus W)
    (t : x ∈ V) (g : HasTrivialMeridian A W x) :
    ∀ y ∈ V, HasTrivialMeridian A W y := by
 intro y m
 exact ⟨(v m).2, (v m).1, fun h =>
    locallyTrivialHolonomy_along c (fun z u => ⟨RegularSheetPoint.hasLocalComplementChart (v u).2 (o.mem_nhds (v u).1),
     fun j => j.2 (regularLocus_sub (v u).2)⟩) h t (g.2.2 h) _ m⟩

lemma thinDifference_of_regularLocus
    (o : IsOpen A) (v : IsOpen (A\W))
    (d : CountablyParametrized 1 ((A ∩ W)\regularLocus W)) :
    ThinDifference (A\W) A (regularLocus W) := by
 refine ⟨v, o, sdiff_subset,?_, 1, d.subset (by grind),?_⟩
 · intro y n a
   obtain ⟨m, z, b⟩ := RegularSheetPoint.hasLocalComplementChart a (o.mem_nhds n.1)
   exact b.definingSubmersion z (fun j => j.2 (regularLocus_sub a))
 intro _ _
 rw[localDim_complexTwoSpace]; decide

lemma regularSheetPoint_trivialTransport (o : IsOpen A) (v : IsOpen (A\W))
    (d : CountablyParametrized 1 ((A ∩ W)\regularLocus W))
    (g :∀ x ∈ A ∩ regularLocus W, HasTrivialMeridian A W x) :
    LiftsMeridians (A\W) A := by
 refine ⟨sdiff_subset, fun f m a => ⟨m, fun _ h => mem_singleton_iff.mp
    (loop_value_generated_by_meridians h (thinDifference_of_regularLocus o v d) singleton_one ?_ m.continuousInto_circlePath rfl (by simp [circlePath]) a.trivialTransport)⟩⟩
 intro f z n w
 obtain ⟨_, q⟩ := w.hasDefiningFunction
 have y := (g _ ⟨n.2, n.1⟩).2.2 h
 exact (y.eventually_trivial_meridian w.smoothAt w.isolated).mono fun _ e _ _ => by simp[e]

lemma local_trivialTransport
    (u : IsOpen (A\W)) {M : Set complexTwoSpace}
    (n : IsOpen M) (l : M ⊆ A) (q : InessentialIn M M)
    (g :∀ x ∈ M ∩ W, HasTrivialMeridian A W x) :
   InessentialIn (A\W) (M\W) := by
 intro D _ H h
 have v : IsOpen (M\W) := by rw[show M\W = M ∩ (A\W) by grind]; exact n.inter u
 have d : CountablyParametrized 1 ((M ∩ W)\regularLocus W) := CountablyParametrized.empty.subset (fun _ y => (y.2 (g _ y.1).1).elim)
 intro p; exact trivialHolonomyOn_of_local_meridians (h.restrict (sdiff_subset_sdiff_left l)) (thinDifference_of_regularLocus n v d) q
    (fun _ m t => LocallyTrivialHolonomy.restrict_ambient ((g _ ⟨m.1, regularLocus_sub t⟩).2.2 h) (sdiff_subset_sdiff_left l))

end DifferentialTopology.Handles

end

end

end OAI
