module

public import OAI.DifferentialTopology.Handles.FingerCoordinates

/-! A path for a finger move with prescribed endpoint data. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {U R B A : Set X} {d : FingerRequest U R B} {f : timeParameter → X} {x y : X}

def RealizesRequests (d : FingerRequest U R B) (g : timeParameter → X) :=
  ∀ {G : Type}[Group G] (H : (timeParameter → X) → G), IsPathTransport U H →
    CommutesAfterTransport (U ∩ d.leftRegion) (U ∩ d.rightRegion) H (g 0) (g 1) (H g) → d.chord.tests H

omit [SmoothRetract X] in lemma exists_path_in_set {x y : X} (i : JoinedIn A x y) :
    ∃ p : timeParameter → X, ContinuousInto p A ∧ p 0 = x ∧ p 1 = y :=
  let ⟨r, c⟩ := i; ⟨⇑r, ⟨by fun_prop, c⟩, by simp, by simp⟩

lemma FingerRequest.exists_path_for_request (d : FingerRequest U R B) (a : x ∈ U ∩ d.leftRegion)
    (b : y ∈ U ∩ d.rightRegion) :
 ∃ f, ContinuousInto f U ∧ f 0 = x ∧ f 1 = y ∧ RealizesRequests d f := by
 obtain ⟨p, l, c, e⟩ := exists_path_in_set (d.leftPatch.productPatch.joinedIn_inter a ⟨d.liesIn.mapsInto _, d.start_mem⟩)

 obtain ⟨q, r, g, s⟩ := exists_path_in_set (d.rightPatch.productPatch.joinedIn_inter ⟨d.liesIn.mapsInto _, d.end_mem⟩ b)
 let u := (l.mono inter_subset_left).link d.liesIn e
 have n : (p |>+ d.path) 1 = q 0 := by simp[g]
 refine ⟨_, u.link (r.mono inter_subset_left) n, by simp[c], by simp[s],?_⟩
 intro G _ H t m
 have v := l.leads (H := H)
 have z := (t.restrict inter_subset_left).inv_mem (r.leads)
 rw[e] at v
 rw[g] at z
 simp only[concatPath_zero, concatPath_one] at m
 rw[FingerRequest.test_iff_commutesAfterTransport]
 exact m.slide t inter_subset_left inter_subset_left v z
   (by rw[t.map_concat u (r.mono inter_subset_left) n, mul_inv_cancel_right,
       t.map_concat (l.mono inter_subset_left) d.liesIn e])

def restrictToInterval {Y : Type} (j : ℝ → Y) : timeParameter → Y := fun t => j t.val
omit [SmoothRetract X] in lemma extend_path_to_real_line {a b : timeParameter} (l : a<b)
   (k : ContinuousInto f U) :
 ∃ j : ℝ → X, Continuous j ∧ (∀ t, j t ∈ U) ∧ restrictToInterval j ∘ intervalSegment a b = f := by
   let p : Path (f 0) (f 1) := ⟨⟨f, k.continuous⟩, rfl, rfl⟩
   have v : b.val-a.val ≠ 0 := mt sub_eq_zero.mp (show a.val<b.val from l).ne.symm
   refine ⟨fun t => p.extend ((t-a.val)/(b.val-a.val)), by fun_prop,?_,?_⟩
   · intro t
     exact range_subset_iff.mp (show range p.extend ⊆ U from (p.extend_range.symm ▸
        show (range ⇑p) ⊆ U from range_subset_iff.mpr k.mapsInto)) _
   ext t
   have j : ((intervalSegment a b t).val-a.val)/(b.val-a.val) = t.val := by
     rw[div_eq_iff v]
     unfold intervalSegment; ring
   simp only[comp_apply, restrictToInterval, j, p.extend_apply t.prop]
   rfl

variable {l r : ℝ} {a b : timeParameter} {g h j p q : ℝ → X}

structure EndSegment (U A : Set X) (g : ℝ → X) (e : ℝ) (K : Set ℝ) : Prop where
 continuousOn : ContinuousOn g K
 mapsTo : MapsTo g K A
 isolatedEndpoint :∀ t ∈ K, g t ∉ U ↔ t = e

variable {y : fingerCoordinates → X} {e : ℝ} {Z : Set fingerCoordinates}

lemma EndpointChart.exists_short_endSegment {N : ℝ → Prop}
  (x:EndpointChart U A y e Z)(o:IsOpen A)(n:∀ᶠt in 𝓝 e,N t):
  ∃ l m : ℝ, l<e ∧ e<m ∧ N l ∧ N m ∧ EndSegment U A (arcParam y) e (Icc l m) := by
 obtain ⟨l, m, t, u, h⟩ := interval_nhds
    ((((x.thickening.immersionAt.smoothAt.eventually).and (x.thickening.immersionAt.smoothAt.continuousAt.eventually
       (o.eventually_mem x.center_mem))).and x.eventually_outside_iff_endpoint).and n)
 have r : l ≤ m := (t.trans u).le
 exact ⟨l, m, t, u, (h _ (left_mem_Icc.mpr r)).2, (h _ (right_mem_Icc.mpr r)).2,
    ⟨fun z i => (h _ i).1.1.1.continuousAt.continuousWithinAt,
     fun _ i => (h _ i).1.1.2, fun _ i => (h _ i).1.2⟩⟩

structure FingerPath (d : FingerRequest U R B) (p : ℝ → X) : Prop where
  continuousOn : ContinuousOn p timeInterval
  chord : RegularChord U (restrictToInterval p)
  imposes : d.ForcesCommutation (restrictToInterval p)

lemma exists_path_with_endpoint_germs (u : l<0) (m : a ∈ interiorTimes) (n : b ∈ interiorTimes)
    (k : 1<r) (s : a<b)
 (i : EndSegment U d.leftRegion g 0 (Icc l a.val))
 (j : EndSegment U d.rightRegion h 1 (Icc b.val r)) :
 ∃p:ℝ→X,FingerPath d p ∧ p=ᶠ[𝓝 0]g ∧ p=ᶠ[𝓝 1]h:=by
 have v : 0<a.val := m.1
 have w : b.val<1 := n.2
 have y : a.val ∈ Icc l a.val := ⟨(u.trans v).le, le_rfl⟩
 have z : b.val ∈ Icc b.val r := ⟨le_rfl, (w.trans k).le⟩
 obtain ⟨f, A, c, e, t⟩ := d.exists_path_for_request
    ⟨by_contra fun o => v.ne' ((i.isolatedEndpoint _ y).1 o), i.mapsTo y⟩
    ⟨by_contra fun o => w.ne ((j.isolatedEndpoint _ z).1 o), j.mapsTo z⟩
 obtain ⟨p, P, Q, F⟩ := extend_path_to_real_line s A
 have S : g a.val = p a.val := by simpa[restrictToInterval, c] using congr_fun F.symm 0
 have T : p b.val = h b.val := by simpa[restrictToInterval, e] using congr_fun F 1
 obtain ⟨q, D, L, M, G⟩ := glue_over_intervals y.1 (show a.val<b.val from s) z.2
     i.continuousOn j.continuousOn P.continuousOn S T

 have C : ContinuousOn q timeInterval := D.mono (Icc_subset_Icc u.le k.le)
 have X : EndpointSegment d.leftRegion (restrictToInterval q) 0 a :=
    ⟨m, fun x h => by
      have t : x.val ∈ Icc l a.val := ⟨u.le.trans x.prop.1,
          ((uIcc_of_le m.1.le) ▸ h : x ∈ Icc _ _).2⟩
      unfold restrictToInterval
      exact (L t).symm ▸ i.mapsTo t⟩
 have Y : EndpointSegment d.rightRegion (restrictToInterval q) 1 b :=
    ⟨n, fun x h => by
      have t : x.val ∈ Icc b.val r := ⟨((uIcc_of_ge n.2.le) ▸ h : x ∈ Icc _ _).1,
             x.prop.2.trans k.le⟩
      unfold restrictToInterval
      exact (M t).symm ▸ j.mapsTo t⟩
 have E0 : q 0 ∉ U := by
    rw[L ⟨u.le, v.le⟩]
    exact (i.isolatedEndpoint _ ⟨u.le, v.le⟩).2 rfl
 have E1 : q 1 ∉ U := by
    rw[M ⟨w.le, k.le⟩]
    exact (j.isolatedEndpoint _ ⟨w.le, k.le⟩).2 rfl

 have W : ExteriorChord U (restrictToInterval q) := by
    refine ⟨C.domRestrict, E0, E1,?_⟩
    intro x r'
    change q x.val ∈ U
    by_cases V : x ≤ a
    · rw[L ⟨u.le.trans x.prop.1, V⟩]
      exact by_contra fun o =>
           (show 0<x.val from r'.1).ne' ((i.isolatedEndpoint _ ⟨u.le.trans x.prop.1, V⟩).1 o)
    by_cases Z : b ≤ x
    · rw[M ⟨Z, x.prop.2.trans k.le⟩]
      exact by_contra fun o =>
          (show x.val<1 from r'.2).ne ((j.isolatedEndpoint _ ⟨Z, x.prop.2.trans k.le⟩).1 o)
    rw[G ⟨le_of_not_ge V, le_of_not_ge Z⟩]
    exact Q _
 have E : restrictToInterval q ∘ intervalSegment a b = f := by
   exact Eq.trans (funext fun t => G
        (show (intervalSegment a b t).val ∈ Icc a.val b.val from
           ((uIcc_of_le s.le) ▸ (intervalSegment_in a b t) : intervalSegment a b t ∈ Icc a b))) F

 refine ⟨q, ⟨C, ⟨W, ⟨_, X.start, d.leftPatch.productPatch⟩, ⟨_, Y.start, d.rightPatch.productPatch⟩⟩,?_⟩,
    mem_of_superset (Icc_mem_nhds u v) (fun {_} i => L i),
    mem_of_superset (Icc_mem_nhds w k) (fun {_} i => M i)⟩
 intro G _ H h r
 apply t H h
 rw[←E, comp_apply, comp_apply, intervalSegment_l, intervalSegment_r]
 exact (r.chordRestriction d.leftPatch.productPatch d.rightPatch.productPatch X Y h W).toCommutesAfterTransport

lemma FingerRequest.exists_path_with_endpoint_frames (d : FingerRequest U R B)
 {y z : fingerCoordinates → X}
 (i : EndpointChart U d.leftRegion y 0 fixedPanel) (j : EndpointChart U d.rightRegion z 1 movingPanel) :
 ∃ p : ℝ → X, FingerPath d p ∧ ThickeningAt y p 0 ∧ ThickeningAt z p 1 := by
 obtain ⟨l, a, u, w, _, h, q⟩ := i.exists_short_endSegment d.leftPatch.productPatch.isOpen
    (Iio_mem_nhds (show (0 : ℝ)<1/2 by norm_num) :
       ∀ᶠt:ℝ in 𝓝 (0:ℝ),t<1/2)
 obtain ⟨b, r, t, m, v, _, e⟩ := j.exists_short_endSegment d.rightPatch.productPatch.isOpen
    (Ioi_mem_nhds (show (1 : ℝ)/2<1 by norm_num) :
       ∀ᶠt:ℝ in 𝓝 (1:ℝ),1/2<t)
 have k : a<b := h.trans v
 obtain ⟨p, g, s, n⟩ := exists_path_with_endpoint_germs u
     (a := ⟨a, w.le, (k.trans t).le⟩) ⟨w, k.trans t⟩
     (b := ⟨b, (w.trans k).le, t.le⟩) ⟨w.trans k, t⟩ m k q e
 exact ⟨p, g, ⟨i.localDiffeoAt, s.symm⟩, ⟨j.localDiffeoAt, n.symm⟩⟩

end DifferentialTopology.Handles

end

end

end OAI
