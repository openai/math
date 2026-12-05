module

public import OAI.DifferentialTopology.Handles.PerturbCaps

namespace OAI

@[expose] public section

/-! Simultaneous separation. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma trim_pair
   {P:ℂ× ℂ→Prop}(h:∀x∈unitCircleSet,∀ y∈unitCircleSet, ∀ᶠz in 𝓝 (x,y),P z):
   ∀ᶠr:ℝ in 𝓝 1,∀u∈closedUnitAnnulus r,∀v∈closedUnitAnnulus r,P (u,v):=by
 obtain ⟨a, e, c⟩ := Metric.eventually_nhds_iff.mp <|
    (isCompact_closedUnitDisk.prod isCompact_closedUnitDisk).eventually_forall_fiber ((continuous_fst.norm.add continuous_snd.norm).continuousOn)
       (p := P) (y := 2)
        (by
          rintro ⟨x, y⟩ ⟨i, j⟩ k; dsimp at k
          refine (h _ (mem_unitCircleSet.mpr ?_) _ (mem_unitCircleSet.mpr ?_)).filter_mono nhdsWithin_le_nhds
          all_goals linarith[mem_closedUnitDisk_iff.mp i, mem_closedUnitDisk_iff.mp j])
 filter_upwards [lt_mem_nhds <| sub_lt_self (1 : ℝ) (half_pos e)] with r i z w x y
 exact c (show dist (‖z‖+‖x‖) 2 < a by rw[Real.dist_eq, abs_lt]; constructor <;>
       linarith [w.1, w.2, y.1, y.2]) _ ⟨mem_closedUnitDisk_iff.mpr w.2, mem_closedUnitDisk_iff.mpr y.2⟩ rfl

lemma HasBoundaryModel.close {g : FramedCircle} {V : Set complexTwoSpace}
    (h : HasBoundaryModel g V) :
   ∀ᶠr:ℝ in 𝓝 1,∀v∈closedUnitAnnulus r,‖v‖<1→diskMap g.chart v∉V:=
  eventually_on_closedAnnulus fun _ i => (h _ i).filter_mono nhdsWithin_le_nhds

variable {g h : FramedCircle} {f : ambientSelfMap}

lemma OppositeCollars.close (d : OppositeCollars g h) :
    ∀ᶠr:ℝ in 𝓝 1, ∀x∈closedUnitAnnulus r,∀y∈closedUnitAnnulus r,
        ‖x‖<1 →‖y‖<1 → diskMap g.chart x ≠ diskMap h.chart y :=
  trim_pair d

lemma FramedCircle.diffeoOn_close (g : FramedCircle) :
   ∀ᶠr:ℝ in 𝓝 1, DiffeoOn g.chart (zeroSlice (closedUnitAnnulus r)):= by
  obtain ⟨A, o, i, p⟩ := g.diffeoOn.extends_to_open isCompact_attachingCircle
  exact (eventually_zeroSlice_subset <| o.mem_nhdsSet.mpr i).mono fun _ d => p.mono d

lemma FramedCircle.inj_close (g : FramedCircle) :
    ∀ᶠr:ℝ in 𝓝 1,InjOn (diskMap g.chart) (closedUnitAnnulus r):= g.diffeoOn_close.mono fun _ p a i b j e=>
   congr_arg Prod.fst <| @p.injOn (a, 0) ⟨i, rfl⟩ (b, 0) ⟨j, rfl⟩ e

lemma FramedCircle.open_close (g : FramedCircle) {U : Set complexTwoSpace}
   (u : U ∈ 𝓝ˢ g.support) :
    ∀ᶠr:ℝ in 𝓝 1,MapsTo g.chart (zeroSlice (closedUnitAnnulus r)) U:=
  eventually_zeroSlice_subset (mem_nhdsSet_iff_forall.mpr fun _ m =>
         (g.diffeoOn.smoothAt _ m).continuousAt
          (mem_nhdsSet_iff_forall.mp u _ (mem_image_of_mem _ m)))
lemma SameBoundaryGerm.close {f g : ambientSelfMap} (h : SameBoundaryGerm f g) :
   ∀ᶠr:ℝ in 𝓝 1, EqOn (diskMap f) (diskMap g) (closedUnitAnnulus r):= (eventually_zeroSlice_subset h).mono fun _ p _ m=>p ⟨m,mem_singleton 0⟩

variable {J : Type}[Finite J] {z : J → FramedCircle} {d : J → ambientSelfMap} {V : Set complexTwoSpace}

/-- Caps headed immediately into V from outside have disjoint short collars in V. -/
lemma intact_eventually
    (s :∀ j, SameBoundaryGerm (d j) (z j).chart)
    (p : Pairwise (fun i j => OppositeCollars (z i) (z j)))
    (w :∀ j, Disjoint (z j).support V) :
   ∀ᶠr:ℝ in 𝓝 1, PreservesBoundaryCollars d r V:=by
 filter_upwards [eventually_all.mpr fun i => (s i).close,
   eventually_all.mpr fun i => (z i).inj_close,
   eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h : i ≠ j =>
     (p h).close] with r f a D
 have l (i x) (m : x ∈ closedUnitAnnulus r) (v : diskMap (z i).chart x ∈ V) : ‖x‖<1 :=
    lt_of_le_of_ne m.2 fun e => disjoint_left.mp (w _)
      ((z i).base_rim (mem_unitCircleSet.mpr e)) v
 rintro ⟨i, x⟩ t ⟨j, y⟩ u v h
 change diskMap (d i) x = _ at h
 change diskMap (d i) x ∈ V at v
 have b := (f i t.2).symm.trans (h.trans (f j u.2))
 rw[f i t.2] at v

 by_cases n : i = j
 · subst j
   exact Prod.ext rfl <| a _ t.2 u.2 b
 exact (D i j n x t.2 y u.2 (l _ _ t.2 v) (l _ _ u.2 (b ▸ v)) b).elim

end DifferentialTopology.Handles

end

end

end OAI
