module

public import OAI.DifferentialTopology.Handles.FlatComplement

namespace OAI

@[expose] public section

/-! Along an incident sheet. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- An embedded sphere extending a scaled disk with a prescribed thickening. -/
structure EmbeddedThickening (f : modelSphere → complexTwoSpace) (χ t : ambientSelfMap)
   (r : ℝ) (A L : Set complexTwoSpace) : Prop where
  embeddingOn : EmbeddingOn f univ
  mapsTo : MapsTo f univ L
  agreesOnDisk :∀ z ∈ closedUnitDisk, f (splitSphere.stereographic z) = χ (r • z, 0)
  avoids :∀ v ∈ A, 0<v.2.re → χ v ∉ range f
  framed :∀ z ∈ closedUnitDisk, ThickeningAt (t ∘ radialScaling r) (f ∘ splitSphere.stereographic) z

variable {χ t : ambientSelfMap} {A L : Set complexTwoSpace}
lemma eventually_exists_embeddedThickening
   (s : DiffeoOn χ A) (o : A ∈ 𝓝 (0 : complexTwoSpace))
   (k : ThickeningAt t (diskMap χ) (0 : ℂ))
   (h : L ∈ 𝓝 (χ 0)) :
   ∀ᶠr in 𝓝[>] (0:ℝ),∃f,EmbeddedThickening f χ t r A L:= by
 obtain ⟨p, v, j, u⟩ := exists_flat_sphere_in_hyperplane
 have ca := s.localDiffeoAt _ (mem_of_mem_nhds o)
 let e(x):=x∈A ∧ χ x∈L
 have i := homothety_small (isCompact_univ.image_of_continuousOn v.cont)
    (show ∀ᶠx in 𝓝 (0:complexTwoSpace),e x from inter_mem o (ca.smoothAt.continuousAt h))
 have n := homothety_small isCompact_closedUnitDisk k.near
 simp only [homothety, smul_zero, zero_add] at i n

 filter_upwards [i.filter_mono nhdsWithin_le_nhds, n.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
   with r i n (d : 0<r)
 have m (x) : e (r • p x) := i.self_of_nhdsSet _ (mem_image_of_mem _ trivial)
 let f := χ ∘ homothety (0 : complexTwoSpace) r ∘ p

 have a (x) : homothety (0 : complexTwoSpace) r (p x) = r • p x := by simp [homothety]
 have b : MapsTo (homothety (0 : complexTwoSpace) r ∘ p) univ A := by
   intro x _; rw[comp_apply, a]; exact (m x).1

 have l:f∘splitSphere.stereographic=ᶠ[𝓝ˢ closedUnitDisk] (fun z=>χ (r • z,0)):=by
   filter_upwards[j] with z w
   change χ (homothety (0 : complexTwoSpace) r ((p ∘ splitSphere.stereographic) z)) = _
   rw[w]
   simp [homothety]

 refine ⟨f, (v.join ((diffeo_homothety _ d.ne').diffeoOn univ).embeddingOn (mapsTo_univ ..)).join
    s.embeddingOn b,?_, l.self_of_nhdsSet,?_,?_⟩
 · intro x _; unfold f; rw[comp_apply, comp_apply, a]; exact (m x).2

 · rintro y t v ⟨x, u1⟩
   have g := s.injOn (b (mem_univ x)) t u1
   rw[comp_apply, a] at g; rw[←g] at v
   simp [u] at v
 intro z kz
 have p := n.self_of_nhdsSet z kz
 refine ⟨(radialScaling_localDiffeoAt d.ne' _).join p.localDiffeoAt,?_⟩
 apply EventuallyEq.trans _ ((l.symm).filter_mono (nhds_le_nhdsSet kz))
 exact p.agreesOnZero.comp_tendsto (continuousAt_const.smul continuousAt_id)

lemma HasInessentialNeighborhood.trivial_boundary_transport {X : Type}[TopologicalSpace X]
    {K V : Set X} {f : unitCircle → X}
    (s : HasInessentialNeighborhood V K) (i : ContinuousInto f K) : TrivialBoundaryTransport V f := by
 obtain ⟨_, _, v, w, p⟩ := s
 exact ⟨i.mono (v.trans w), fun _ t => p _ t ((i.mono v).continuousInto_circlePath) (by simp [circlePath])⟩

def radialTranslation (r d : ℝ) (t : ℝ) (x : unitCircle) : complexTwoSpace :=
    (r • ((1/2 : ℝ) • x.val), ↑(t*d))

def transversePoint (r : ℝ) : complexTwoSpace := (0, r)
@[simp] lemma transversePoint_zero : transversePoint 0 = 0 := by simp [transversePoint]

variable {d r : ℝ} {F : modelSphere → complexTwoSpace} {M O U K V J N W : Set complexTwoSpace}

/-- Construct a stage by translating the surface away from a compact obstruction. -/
lemma exists_towerStage_of_translation (m : StageType)
    (p : EmbeddingOn F univ)
    {j : modelSphere× ℂ → complexTwoSpace}
    (s :∀ x, ThickeningAt j F x)
    (k : SameBoundaryGerm (j ∘ Prod.map splitSphere.stereographic id) (t ∘ radialScaling r))
    (o : IsOpen U)
    (u : MapsTo F complementaryDisk Uᶜ)
    (a : ∀ z : ℂ, 1/2 ≤‖z‖→‖z‖<1 → F (splitSphere.stereographic z) ∈ U)
    (c : ∀ v ∈ timeInterval,∀ x, SmoothAt χ (radialTranslation r d v x))
    (start :∀ x : unitCircle, F (splitSphere.stereographic ((1/2 : ℝ) • x.val)) = χ (radialTranslation r d 0 x))
    (rail :∀ v ∈ timeInterval,∀ x, χ (radialTranslation r d v x) ∈ U)
    (hit : HasInessentialNeighborhood U (range (χ ∘ radialTranslation r d 1))) :
   ∃ z : TowerStage m, SameBoundaryGerm z.surface.attachingBoundary.chart (t ∘ radialScaling r) ∧ z.interiorSupport ⊆ U := by

 have g : Continuous (fun q : ℝ×unitCircle => radialTranslation r d q.1 q.2) := by unfold radialTranslation; fun_prop
 let v := χ ∘ radialTranslation r d 1
 have h : HomotopicOn (fun x : unitCircle => F (splitSphere.stereographic ((1/2 : ℝ) • x.val))) v univ U :=
  ⟨_, ⟨show ContinuousOn (χ ∘ fun q : ℝ×unitCircle => radialTranslation r d q.1 q.2) _
         from fun q y => ((c _ y.1 q.2).continuousAt.comp (f := fun q : ℝ×unitCircle => radialTranslation r d q.1 q.2) g.continuousAt).continuousWithinAt,
     fun q y => rail _ y.1 q.2, fun _ _ => (start _).symm, fun _ _ => rfl, by simp⟩⟩
 have b := TrivialBoundaryTransport.of_homotopic h (hit.trivial_boundary_transport ⟨continuousOn_univ.mp h.swap.cont, mem_range_self⟩)

 have P : FramedDisk (j ∘ Prod.map splitSphere.stereographic id) univ := by
    refine ⟨?_, by simp⟩
    rintro ⟨x, _⟩ ⟨_, rfl⟩
    exact ((splitSphere.inverseGerms_stereographic _).localDiffeoAt.prodMap (LocalDiffeoAt.id (0 : ℂ))).join (s _).localDiffeoAt
 obtain ⟨y, w, l⟩ := exists_stage_from_complementary_disk (r := 1/2) (by norm_num) (by norm_num) p o u a b m
    (fun x _ => s x) P.nullFrameLoop
 exact ⟨_, w.trans k, l⟩

namespace EmbeddedThickening
lemma half_circle_mem_disk (x : unitCircle) :
   (1/2 : ℝ) • x.val ∈ closedUnitDisk := mem_closedUnitDisk_iff.mpr (by rw[norm_smul, unitSphere.unit]; norm_num)

lemma exists_towerStage_avoiding (m : StageType)
    (l : EmbeddedThickening F χ t r A L)
    (hd : 0<d) (yr : 0<r)
    (v : L ⊆ O) (u : IsOpen (O\M))
    (fa :∀ z : ℂ, z ≠ 0 →‖z‖<r → χ (z, 0) ∉ M)
    (g : J ⊆ O\M) (free : Disjoint J L)
    (pay : HasInessentialNeighborhood J (range (χ ∘ radialTranslation r d 1)))
    (c : DiffeoOn χ A)
    (safe :∀ y ∈ timeInterval,∀ x, radialTranslation r d y x ∈ A ∧ χ (radialTranslation r d y x) ∈ O)
    (wall :∀ z : complexTwoSpace, z ∈ A → z.1 ≠ 0 → 0<z.2.re → χ z ∉ M) :
   ∃ z : TowerStage m, SameBoundaryGerm z.surface.attachingBoundary.chart (t ∘ radialScaling r) ∧ z.interiorSupport ⊆ O\M := by
 let V := (O\M) \ (F '' complementaryDisk)
 have o : IsOpen V := u.sdiff
    (isCompact_complementaryDisk.image_of_continuousOn (l.embeddingOn.cont.mono (subset_univ _))).isClosed
 have w : HasInessentialNeighborhood V (range (χ ∘ radialTranslation r d 1)) := pay.mono Subset.rfl (fun _ h => ⟨g h,
    by rintro ⟨_, _, rfl⟩; exact disjoint_left.mp free h (l.mapsTo (mem_univ _))⟩)

 have a (z : ℂ) (i : 1/2 ≤‖z‖) (b :‖z‖<1) : F (splitSphere.stereographic z) ∈ V := by
    refine ⟨⟨v (l.mapsTo trivial), ?_⟩,?_⟩
    · rw[l.agreesOnDisk _ (mem_closedUnitDisk_iff.mpr b.le)]
      exact fa _ (smul_ne_zero yr.ne' (norm_pos_iff.mp (by linarith)))
          (by rw[norm_smul, Real.norm_eq_abs, abs_of_pos yr]; simpa using
            mul_lt_mul_of_pos_left b yr)
    rintro ⟨q, h, e⟩
    rw[l.embeddingOn.injOn trivial trivial e] at h
    exact h (mem_image_of_mem _ (mem_ball_zero_iff.mpr b))
 have n (x : unitCircle) : F (splitSphere.stereographic ((1/2 : ℝ) • x.val)) = χ (radialTranslation r d 0 x) :=
    (l.agreesOnDisk _ (half_circle_mem_disk x)).trans (by simp [radialTranslation])

 have rail :∀ y ∈ timeInterval,∀ x, χ (radialTranslation r d y x) ∈ V := by
   intro y t x
   rcases t.1.eq_or_lt with q|q
   · subst y; rw[←n]
     exact a _ (by rw[norm_smul, unitSphere.unit]; norm_num)
          (by rw[norm_smul, unitSphere.unit]; norm_num)
   have p : 0<(radialTranslation r d y x).2.re := by simp [radialTranslation, q, hd]
   obtain ⟨b, e⟩ := safe y t x
   exact ⟨⟨e, wall _ b (smul_ne_zero yr.ne'
     (smul_ne_zero (show (1/2 : ℝ) ≠ 0 by norm_num) (unitSphere.ne _))) p⟩,
      fun h => l.avoids _ b p (image_subset_range _ _ h)⟩

 obtain ⟨j, s, t⟩ := stereographic_frame l.embeddingOn l.framed
 obtain ⟨z, h, k⟩ := exists_towerStage_of_translation m l.embeddingOn s t o
   (fun _ w t => t.2 (mem_image_of_mem _ w)) a
   (fun _ i x => c.smoothAt _ (safe _ i x).1) n rail w
 exact ⟨z, h, k.trans sdiff_subset⟩

end EmbeddedThickening

/--
Every open neighborhood of K trivializes local meridian transport near z in the complement of W.
-/
def KillsLocalMeridian (W K : Set complexTwoSpace) (z : complexTwoSpace) : Prop :=
   ∀ T, IsOpen T → K ⊆ T →∃ N ∈ 𝓝 z, HasInessentialNeighborhood (T\W) (N\W)

theorem kills_local_meridian
    (m : StageType)
    (c : DiffeoOn χ A) (a : IsOpen A)
    (k : ThickeningAt t (diskMap χ) 0)
    (wall : ∀ z : complexTwoSpace, z ∈ A → z.1 ≠ 0 → 0<z.2.re → χ z ∉ W)
    (hd : 0<d)
    (e : IsOpen O)
    (p :∀ s ∈ timeInterval, transversePoint (s*d) ∈ A ∧ χ (transversePoint (s*d)) ∈ O)
    (v : IsCompact K) (u : K ⊆ O) (h : χ 0 ∉ K)
    (pay : KillsLocalMeridian W K (χ (transversePoint d))) :
    ∀ᶠr in 𝓝[>] (0:ℝ),
      ∀ M ⊆ W, IsOpen (O\M) →
        (∀ z : ℂ, z ≠ 0 →‖z‖<r → χ (z, 0) ∉ M) →
        ∃ z : TowerStage m, SameBoundaryGerm z.surface.attachingBoundary.chart (t ∘ radialScaling r) ∧ z.interiorSupport ⊆ O\M := by
 have o : (0 : complexTwoSpace) ∈ A ∧ χ 0 ∈ O := by simpa using p 0 zero_mem_timeInterval
 obtain ⟨L, b, y, g⟩ := exists_mem_nhds_isClosed_subset
    ((e.sdiff v.isClosed).mem_nhds ⟨o.2, h⟩)
 obtain ⟨N, n, w⟩ := pay (O\L) (e.sdiff y)
    (fun x t => ⟨u t, fun a => (g a).2 t⟩)

 have safe:∀ᶠr:ℝ in 𝓝 0,∀z∈(timeInterval ×ˢ (univ:Set unitCircle)),
   radialTranslation r d z.1 z.2 ∈ A ∧ χ (radialTranslation r d z.1 z.2) ∈ O := by
   apply (isCompact_Icc.prod isCompact_univ).eventually_uniform_on_compact
   rintro ⟨s, x⟩ ⟨t, _⟩
   have i : radialTranslation 0 d s x ∈ A ∧ χ (radialTranslation 0 d s x) ∈ O := by simpa [radialTranslation, transversePoint] using p s t
   exact (show Continuous (fun z : ℝ×ℝ×unitCircle => radialTranslation z.1 d z.2.1 z.2.2) from by
     unfold radialTranslation; fun_prop).tendsto (0, s, x) |>.eventually <|
     Eventually.and (a.eventually_mem i.1)
      ((c.smoothAt _ i.1).continuousAt.eventually (e.eventually_mem i.2))
 have nw:∀ᶠr:ℝ in 𝓝 0,MapsTo (χ∘radialTranslation r d 1) univ N:=by
   conv => enter [1, r]; unfold MapsTo
   -- implicit binder
   apply isCompact_univ.eventually_uniform_on_compact
   intro x _
   have i : radialTranslation 0 d 1 x = transversePoint d := by simp [radialTranslation, transversePoint]
   exact ((c.smoothAt _ (show radialTranslation 0 d 1 x ∈ A by rw[i]; simpa using (p 1 one_mem_timeInterval).1)).continuousAt.comp
     (f := fun z : ℝ×unitCircle => radialTranslation z.1 d 1 z.2)
     (by unfold radialTranslation; fun_prop)).tendsto (show N ∈ 𝓝 (χ (radialTranslation 0 d 1 x)) from i.symm ▸ n)

 filter_upwards [self_mem_nhdsWithin, safe.filter_mono nhdsWithin_le_nhds,
     nw.filter_mono nhdsWithin_le_nhds, eventually_exists_embeddedThickening c (a.mem_nhds o.1) k b]
     with r (i : 0<r) z nw f
 obtain ⟨_, l⟩ := f
 intro M u x d'
 apply l.exists_towerStage_avoiding m hd i (g.trans sdiff_subset) x d' (J := (O\L)\W)
    (fun _ t => ⟨t.1.1, fun r => t.2 (u r)⟩)
    (disjoint_left.mpr fun _ t => t.1.2)
    (w.mono (range_subset_iff.mpr ?_) Subset.rfl)
     c (fun y i x => z (y, x) ⟨i, trivial⟩) (fun _ i k e j => wall _ i k e (u j))

 intro y
 exact ⟨nw (mem_univ y), wall _ (z (1, y) ⟨one_mem_timeInterval, trivial⟩).1
    (smul_ne_zero i.ne' (smul_ne_zero (show (1/2 : ℝ) ≠ 0 by norm_num)
      (unitSphere.ne _))) (by simp [radialTranslation, hd])⟩

end DifferentialTopology.Handles

end

end

end OAI
