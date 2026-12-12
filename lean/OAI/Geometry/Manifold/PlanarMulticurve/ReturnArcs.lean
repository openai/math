import OAI.Geometry.Manifold.PlanarIsotopy.HalfDiskIsotopies
import OAI.Geometry.Manifold.PlanarMulticurve.FourEnds

/-!
A transverse representative cuts into arcs returning to the boundary. Radial models detect essential
returns.
-/

namespace OAI.Geometry.Manifold.PlanarMulticurve.PageCharts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily PlanarIsotopy Skein.FramedCurve ExoticSphere.Pages.PlanarCurves
open Set Function Filter
open scoped _root_.Topology

variable (M : PageCharts)

namespace MinimalPosition

variable {γ : Set ℂ}

lemma reg (b z) (h : z ∈ twicePuncturedDisk) :
    Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (M.map b) z :=
  (M.oriented b h).regular

lemma compact_cutCurve (p : Multicurve 3 γ) (b) : IsCompact (M.cutCurve γ b) := by
 obtain ⟨ε, pos, u⟩ := M.pole_avoid p.compact p.sub
 let K := closedDisk (radius b) ∩ ⋂ i : Bool, {z | ε ≤ ‖z - pole i‖}
 have c : IsCompact K :=
   (isCompact_closedBall ..).inter_right (isClosed_iInter fun _ =>
     isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
 have d : K ⊆ twicePuncturedDisk := by
   intro z m
   refine twicePuncturedDisk_iff.mpr ⟨(mem_closedDisk.mp m.1).trans_lt (radius_bounds b).2,
       fun i => ?_⟩
   exact sub_ne_zero.mp (norm_pos_iff.mp (pos.1.trans_le (mem_iInter.mp m.2 i)))
 have e : M.cutCurve γ b = K ∩ M.map b ⁻¹' γ := Set.ext fun z =>
   ⟨fun m => ⟨⟨m.1.1, mem_iInter.mpr fun i => (u b i z m.1.2 m.2).le⟩, m.2⟩,
     fun m => ⟨⟨m.1.1, d m.1⟩, m.2⟩⟩
 have ct : ContinuousOn (M.map b) K := fun z m =>
   (reg M b z (d m)).continuous.continuousWithinAt
 rw [e]
 exact c.of_isClosed_subset (ct.preimage_isClosed_of_isClosed c.isClosed p.closed) inter_subset_left

def localCopy (γ : Set ℂ) (b : Bool) := twicePuncturedDisk ∩ M.map b ⁻¹' γ

lemma local_cutCurve (b) : localCopy M γ b ∩ closedDisk (radius b) = M.cutCurve γ b :=
 Set.ext fun _ => ⟨fun m => ⟨⟨m.2, m.1.1⟩, m.1.2⟩, fun m => ⟨⟨m.1.2, m.2⟩, m.1.1⟩⟩

lemma radiusAtHeight_heightOfRadius (b) {r} (h : 10 ≤ r) :
    radiusAtHeight b (heightOfRadius b r) = r := by
 cases b
 · dsimp [radiusAtHeight, heightOfRadius]; ring
 · dsimp [radiusAtHeight, heightOfRadius]
   rw [max_eq_left h, add_sub_cancel, div_div_eq_mul_div]; ring

lemma cut_inner (b) : cut b ∈ Ioo (-4 : ℝ) 4 := by cases b <;> norm_num [cut]

open _root_.Topology

structure TransverseRepresentative (γ : Set ℂ) (F : Set Circle) : Prop extends Multicurve 3 γ where
 axis : ∀ᶠ s in 𝓝ˢ (Icc (-1 : ℝ) 1), ∀ y, M.centralAnnulus (y, s) ∈ γ ↔ y ∈ F
 finiteCutAngles : F.Finite
 card : F.ncard = minIntersections 3 M.centralClass (label 3 γ)

namespace TransverseRepresentative
variable {M} {F : Set Circle} (p : TransverseRepresentative M γ F)
include p

lemma at_cut (b) :
    ∀ᶠ s in 𝓝 (cut b), ∀ y, M.centralAnnulus (y, s) ∈ γ ↔ y ∈ F :=
 p.axis.filter_mono (nhds_le_nhdsSet (cut_small b))

lemma cutAngles (b y) : cutCircle b y ∈ M.cutCurve γ b ↔ y ∈ F :=
 M.cutCircle_cutCurve.trans ((p.at_cut b).self_of_nhds y)

lemma local_marked (b) : MarkedCurve (radius b) (localCopy M γ b) := by
 refine ⟨radius_oriented b, by rw [local_cutCurve]; exact compact_cutCurve M p.toMulticurve b, ?_, ?_⟩
 · intro z m
   refine (mid_pre (reg M b z m.1) (p.mid _ m.2)).congr ?_
   filter_upwards [twicePuncturedDisk_open.mem_nhds m.1] with x hx
   exact propext (and_iff_right hx).symm

 have t : Tendsto (heightOfRadius b) (𝓝 (radius b)) (𝓝 (cut b)) := by
   nth_rw 1 [← heightOfRadius_radiusAtHeight b (cut_mem b)]
   exact (heightOfRadius_continuous b).continuousAt
 have e : ∀ᶠ r in 𝓝 (radius b), ∀ x,
     polarPoint x r ∈ localCopy M γ b ↔ orientAngle b x ∈ F := by
   filter_upwards [t.eventually (p.at_cut b),
     t (Icc_mem_nhds (cut_inner b).1 (cut_inner b).2),
     eventually_gt_nhds (show 10 < radius b from lt_of_lt_of_le (by norm_num) (radius_bounds b).1)]
       with r g mem h x
   have E : annulusCoords b (orientAngle b x, heightOfRadius b r) = polarPoint x r := by
     rw [annulusCoords_polarPoint, orientAngle_inv, radiusAtHeight_heightOfRadius b h.le]
   rw [← E, ← g, ← M.map_annulusCoords b _ mem]
   exact and_iff_right (annulusCoords_twicePuncturedDisk b _ mem)
 exact e.mono fun _ g x => (g x).trans (e.self_of_nhds x).symm

lemma radialCurve (b) : RadialCurve (radius b) (M.cutCurve γ b) :=
 local_cutCurve M b ▸ (p.local_marked b).radialCurve

variable {b : Bool}

lemma barrier {W} (sub : W ⊆ puncturedPlane 3) {q : CompactIsotopy ComplexPlane} (w : q.Within W)
    (miss : ∀ z ∈ W ∩ γ, atTime q 1 z ∉ M.centralCircle (cut b)) :
    ∀ y ∈ F, M.centralAnnulus (y, cut b) ∉ W := by
 let : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
 let η := atTime q 1 '' γ
 have d : IsotopicWithin ComplexPlane (puncturedPlane 3) γ η := ⟨q, w.mono sub, rfl⟩
 have m (y) (g : M.centralAnnulus (y, cut b) ∈ η) : y ∈ F ∧ M.centralAnnulus (y, cut b) ∉ W := by
   obtain ⟨z, h, e⟩ := g
   have t : z ∉ W := fun f => miss z ⟨f, h⟩ ⟨y, e.symm⟩
   have l : z = M.centralAnnulus (y, cut b) := (w.fixed 1 t).symm.trans e
   subst z; exact ⟨((p.at_cut b).self_of_nhds y).mp h, t⟩

 suffices le : minIntersections 3 M.centralClass (label 3 η) ≤ {y | M.centralAnnulus (y,cut b) ∈ η}.ncard by
   rw [← p.label_isotopicWithin d, ← p.card] at le
   rw [← Set.eq_of_subset_of_ncard_le (fun y g => (m y g).1) le p.finiteCutAngles]
   exact fun y g => (m y g).2

 refine (M.minIntersections_le_section (cut_inner b) (p.isotopicWithin d) ?_).2
 intro y g
 refine ⟨fun _ => y, rfl, smoothAt_const _, ?_⟩

 obtain ⟨hy, h⟩ := m y g
 have ct : ContinuousAt M.centralAnnulus (y, cut b) :=
   (show Skein.FramedFamily.LocalDiffeoAt (Surface.smoothCircle.prod R) ComplexPlane M.centralAnnulus _ from (M.centralAnnulus_oriented y (cut_mem b)).regular).continuous
 have t :
     Tendsto (fun s => M.centralAnnulus (y, s)) (𝓝 (cut b)) (𝓝 (M.centralAnnulus (y, cut b))) :=
   ct.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
 filter_upwards [p.at_cut b, t.eventually (w.near.filter_mono (nhds_le_nhdsSet h))]
   with s a f
 exact ⟨_, (a y).mpr hy, f 1⟩

lemma essential {c} (ch : DiskArc (radius b) c) (sub : c ⊆ M.cutCurve γ b) :
    SeparatesPoles (radius b) c := by
 have d {z} (m : z ∈ c) : z ∈ twicePuncturedDisk := (sub m).1.2
 have mx : 1 ∈ openDisk (radius b) \ c :=
   ⟨(one_east (radius_one b)).1, fun m => (d m).2.2 rfl⟩
 have my : -1 ∈ openDisk (radius b) \ c :=
   ⟨(neg_east (one_east (radius_one b))).1, fun m => (d m).2.1 rfl⟩
 by_contra bad
 obtain ⟨V, cv, v, r, w, peel⟩ := (p.local_marked b).peel ch
   (fun _ m => ⟨d m, (sub m).2⟩) mx my bad twicePuncturedDisk_open
   (fun _ m e f => ⟨(mem_closedDisk.mp m).trans_lt (radius_bounds b).2, f, e⟩)

 let : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
 obtain ⟨q, g, E⟩ := w.through (B := ComplexPlane) twicePuncturedDisk_open v (reg M b) (M.inj b)

 have miss : ∀ z ∈ (M.map b '' V) ∩ γ, atTime q 1 z ∉ M.centralCircle (cut b) := by
   rintro _ ⟨⟨z, m, rfl⟩, s⟩ ⟨y, e⟩
   have a : cutCircle b y = atTime r 1 z :=
     M.inj b (cutCircle_cutDisk ..).2 (v (w.maps 1 m))
       ((M.map_cutCircle b y).trans (e.trans (E 1 z (v m))))
   exact peel z ⟨m, v m, s⟩ (a ▸ (cutCircle_cutDisk b y).1)

 obtain ⟨z, m, n⟩ := ch.tipped
 obtain ⟨y, rfl⟩ := lip_cutCircle (mem_boundaryCircle.mpr
    (le_antisymm (mem_closedDisk.mp (ch.sub m)) (le_of_not_gt (mt mem_openDisk.mpr n))))
 exact p.barrier (image_subset_iff.mpr fun _ mv => M.sub _ (v mv)) g miss y
   ((p.cutAngles b y).mp (sub m)) ⟨_, cv m, M.map_cutCircle b y⟩

lemma returns (meet : ∀ c ∈ components γ, (M.centralCircle (cut b) ∩ c).Nonempty) :
    ComponentsSeparatePoles (radius b) (M.cutCurve γ b) := by
 refine ⟨p.radialCurve b, fun c h => ?_⟩
 have k : RadialCurve (radius b) c := by
   obtain ⟨_, m, rfl⟩ := h; exact (p.radialCurve b).component m
 have sub := component_sub h
 have d : c ⊆ twicePuncturedDisk := fun _ z => (sub z).1.2
 refine p.essential ⟨k, component_connected h, ?_⟩ sub
 by_contra no
 have pool : c ⊆ openDisk (radius b) :=
   fun _ m => by_contra fun n => no ⟨_, m, n⟩
 have plate : Multicurve 0 c :=
   ⟨k.toCompactCurve, fun _ m => k.mid ⟨m, pool m⟩, by rintro _ _ ⟨i, -⟩; exact Fin.elim0 i⟩
 have hoop :=
   plate.smoothJordanCurve ((components_singleton (component_connected h)).symm.subset
       (mem_singleton c))
 obtain ⟨_, ⟨y, rfl⟩, z, m, e⟩ := meet _ (p.component_of
   (smoothJordanCurve_image twicePuncturedDisk_open (reg M b) (M.inj b) hoop d)
   (image_subset_iff.mpr fun _ t => (sub t).2))
 have a := M.inj b (d m) (cutCircle_cutDisk b y).2 (e.trans (M.map_cutCircle b y).symm)
 exact boundaryCircle_not (cutCircle_lip b y) (a ▸ pool m)

lemma return_component {Q} (h : SeparatesPoles (radius b) Q)
    (sub : Q ⊆ M.cutCurve γ b) : Q ∈ components (M.cutCurve γ b) :=
 let ⟨_, m⟩ := h.connected.nonempty
 ⟨_, sub m, ((p.radialCurve b).eq_component h.toProperCurve h.connected.isPreconnected m sub).symm⟩

end TransverseRepresentative

end MinimalPosition

end

end OAI.Geometry.Manifold.PlanarMulticurve.PageCharts

namespace OAI.Geometry.Manifold.PlanarMulticurve.PageCharts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily PlanarIsotopy Skein.FramedCurve ExoticSphere.Pages.PlanarCurves
open Set Function Filter
open scoped _root_.Topology

variable (M : PageCharts)

namespace MinimalPosition

local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
local instance : SecondCountableTopology ComplexPlane.X := inferInstanceAs (SecondCountableTopology ℂ)

variable {b : Bool} {p : CompactIsotopy ComplexPlane} {w : ℝ → CircleLift}

lemma localizeRadialIsotopy (k : RadialIsotopy (radius b) p w)
    (pin : ∀ t, atTime p t 1 = 1 ∧ atTime p t (-1) = -1)
    {K : Set ℂ} (c : IsCompact K) (sub : K ⊆ twicePuncturedDisk) :
    ∃ q : CompactIsotopy ComplexPlane, q.Within (puncturedPlane 3) ∧
      ∀ z ∈ K, atTime q 1 (M.map b z) = M.map b (k.radialExtension 1 z) := by
 have m (t : ℝ) : MapsTo (k.radialExtension t) twicePuncturedDisk twicePuncturedDisk := by
   intro z hz
   rcases lt_or_ge (radius b) ‖z‖ with h|h
   · rw [k.far t h]
     exact mem_twicePuncturedDisk_of (by rw [polarPoint_norm _ (norm_nonneg _)]; exact (radius_one b).trans h)
       (by rw [polarPoint_norm _ (norm_nonneg _)]; exact hz.1)
   rw [k.agrees_on_disk t (mem_closedDisk.mpr h)]
   exact ⟨(mem_closedDisk.mp ((k.atTime_radialNearCircle t).closedDisk_iff.mpr
     (mem_closedDisk.mpr h))).trans_lt (radius_bounds b).2,
     fun e => hz.2.1 ((atTime p t).injective (e.trans (pin t).2.symm)),
     fun e => hz.2.2 ((atTime p t).injective (e.trans (pin t).1.symm))⟩

 have sl : IsotopicNear ComplexPlane twicePuncturedDisk (𝓝ˢ K) id (k.radialExtension 1) := by
   rw [← k.zero]
   exact isotopicNear_path (A := ComplexPlane) (B := ComplexPlane) k.radialExtension c
     twicePuncturedDisk_open isPreconnected_univ
     (fun _ _ _ g => m _ (sub g))
     (fun _ _ _ _ => k.smoothAt_radialExtension _)
     (fun _ _ _ _ => k.localDiffeoAt_radialExtension _ _)
     (fun _ _ => (k.left _).injective.injOn) trivial trivial

 obtain ⟨r, w, g⟩ := sl
 obtain ⟨q, u, E⟩ :=
   w.through (B := ComplexPlane) twicePuncturedDisk_open Subset.rfl (reg M b) (M.inj b)
 refine ⟨q, u.mono (M.sub b).image_subset, fun z hz => (E 1 z (sub hz)).trans ?_⟩
 exact congrArg (M.map b) ((g.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds)

lemma align {c Q} (h : SeparatesPoles (radius true) c) (g : SeparatesPoles (radius true) Q) :
    ∃ (q : CompactIsotopy ComplexPlane) (w : CircleLift), q.Within (puncturedPlane 3) ∧
      atTime q 1 '' (M.map true '' c) = M.map true '' Q ∧
      ∀ᶠ s in 𝓝ˢ (Icc (-1 : ℝ) 1), ∀ y,
        atTime q 1 (M.centralAnnulus (y, s)) = M.centralAnnulus (w.act y, s) := by
 obtain ⟨p, f, k, e, pin⟩ := anchor h g
 let B := closedDisk 20 ∩ {z : ℂ | 12 ≤ ‖z‖}
 have cb : IsCompact B := (isCompact_closedBall ..).inter_right
   (isClosed_le continuous_const continuous_norm)
 have sub : B ⊆ twicePuncturedDisk := fun z m => mem_twicePuncturedDisk_of
   (lt_of_lt_of_le (by norm_num) m.2) ((mem_closedDisk.mp m.1).trans_lt (by norm_num))

 obtain ⟨q, u, E⟩ := localizeRadialIsotopy M k pin (h.compact.union cb)
   (union_subset (fun _ m => (return_cutDisk h m).2) sub)
 refine ⟨q, f 1, u, ?_, ?_⟩
 · rw [← e, ← image_comp, ← image_comp]
   exact image_congr fun z hz =>
     (E z (.inl hz)).trans (congrArg _ (k.agrees_on_disk 1 (h.sub hz)))

 rw [eventually_nhdsSet_iff_forall]
 rintro x ⟨l, r⟩
 have pos : 0 < 16 + x := by linarith
 have bounds : radius true ≤ radiusAtHeight true x ∧ radiusAtHeight true x < 20 := by
   dsimp [radius, radiusAtHeight, cut]; exact ⟨(le_div_iff₀ pos).mpr (by linarith),
     (div_lt_iff₀ pos).mpr (by linarith)⟩
 have T : ContinuousAt (radiusAtHeight true) x :=
   continuousAt_const.div (continuousAt_const.add continuousAt_id) pos.ne'
 filter_upwards [T.tendsto.eventually (k.radialExtensionApply_near bounds.1),
   T.tendsto.eventually (eventually_lt_nhds bounds.2),
   Icc_mem_nhds (show -4 < x by linarith) (show x < 4 by linarith)]
   with s waves hi mem y
 rw [← M.map_annulusCoords true _ mem, ← M.map_annulusCoords true _ mem]
 have m : annulusCoords true (y, s) ∈ B :=
   ⟨mem_closedDisk.mpr ((annulusCoords_norm _ _ mem).le.trans hi.le),
      (radiusAtHeight_bounds true mem).1.trans (annulusCoords_norm _ _ mem).ge⟩
 rw [E _ (.inr m), annulusCoords_polarPoint, waves, annulusCoords_polarPoint]; rfl

variable {γ : Set ℂ} {F : Set Circle}

lemma TransverseRepresentative.align {M} (s : TransverseRepresentative M γ F) {c Q}
    (h : SeparatesPoles (radius true) c) (g : SeparatesPoles (radius true) Q)
    (sub : c ⊆ M.cutCurve γ true) :
    ∃ η G, TransverseRepresentative M η G ∧ IsotopicWithin ComplexPlane (puncturedPlane 3) γ η ∧ Q ∈
      components (M.cutCurve η true) := by
 obtain ⟨q, w, v, e, k⟩ := MinimalPosition.align M h g
 let η := atTime q 1 '' γ
 have d : IsotopicWithin ComplexPlane (puncturedPlane 3) γ η := ⟨q, v, rfl⟩
 have i : Injective w.act := LeftInverse.injective w.act_left
 have new : TransverseRepresentative M η (w.act '' F) := by
   refine ⟨s.isotopicWithin d, ?_, s.finiteCutAngles.image _, ?_⟩
   · filter_upwards [s.axis, k] with t a wave y
     obtain ⟨z, rfl⟩ := (show Surjective w.act from fun _ => ⟨_, w.act_right _⟩) y
     have j : Injective (atTime q 1) := (atTime q 1).injective
     unfold η
     rw [← wave, j.mem_set_image, a, i.mem_set_image]
   · rw [ncard_image_of_injective _ i, s.card, s.label_isotopicWithin d]
 have m : M.map true '' Q ⊆ η :=
   e ▸ image_mono (image_subset_iff.mpr fun _ z => (sub z).2)
 exact ⟨_, _, new, d, new.return_component g fun _ z =>
   ⟨return_cutDisk g z, m (mem_image_of_mem _ z)⟩⟩

end MinimalPosition

open MinimalPosition

theorem normalPosition [BoundaryClassification] : M.NormalPosition := by
 intro lab g pos Q h
 obtain ⟨γ, F, p, e, ax, fin, num⟩ := M.attain_nonperipheralPart g
 have u := minIntersections_nonperipheralPart oneToThree_three M.centralClass_essentialClass g
 have s : TransverseRepresentative M γ F := by
   refine ⟨p.toMulticurve, ?_, fin, by rw [num, e, u]⟩
   rw [eventually_nhdsSet_iff_forall]
   rintro x ⟨l, r⟩
   filter_upwards [Icc_mem_nhds (show -4 < x by linarith) (show x < 4 by linarith)]
     with t ht using ax t ht

 obtain ⟨y, hy⟩ := (ncard_pos fin).mp (num.symm ▸ pos)
 obtain ⟨c, mc, -⟩ := component_exists ((s.cutAngles true y).mpr hy)
 have k :=
   (s.returns (fun _ m => M.nonperipheralPart_meets g pos p e (cut_mem true) m)).separatesPoles_arc
     c mc

 obtain ⟨η, G, t, d, r⟩ := s.align k h (component_sub mc)
 have a := p.isotopicWithin d
 have b := (p.label_isotopicWithin d).symm.trans e
 exact ⟨η,G,a,b,t.finiteCutAngles,by rw [t.card,b,u],
   fun _ m => (t.axis.filter_mono (nhds_le_nhdsSet m)).self_of_nhds,
   fun b' => ⟨t.returns (fun _ m => M.nonperipheralPart_meets g pos a b (cut_mem _) m), t.cutAngles _⟩, r⟩

end

end OAI.Geometry.Manifold.PlanarMulticurve.PageCharts
