module

public import OAI.GeometricTopology.TorusInsertion.AttachingCharts

namespace OAI

@[expose] public section

/-! Rescaling linear embeddings of the closed disk for attachment. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology.TorusInsertion
open TorusSubdivision DifferentialTopology
open DifferentialTopology.Handles (TorusFactor)
open TorusEmbedding (circleEquiv)
open scoped CircleHomeomorphism

/-- Map the unit disk into the shorter-than-unit part of the local transverse coords. -/
structure LinearContraction where
    L:ℂ≃L[ℝ]Plane
    image_unitBall_subset {x} : ‖x‖ ≤ 1 →‖L x‖<1

namespace LinearContraction
variable (p : LinearContraction)
open RadialCoordinates

def radialFactor (s : Directions Plane) : ℝ := ‖p.L.symm s.val‖⁻¹

lemma norm_inverse_pos (s : Directions Plane) :
    0<‖p.L.symm s.val‖ := norm_pos_iff.mpr fun n =>
  have q : s.val = 0 := p.L.symm.injective (by simp[n])
  zero_ne_one ((norm_zero).symm.trans ((q ▸ norm_direction s) : ‖(0 : Plane)‖= 1))

lemma inverse_rescaled_norm_eq_one (s : Directions Plane) : 0<p.radialFactor s ∧ ‖p.L.symm
    (p.radialFactor s • s.val)‖= 1 :=
 have h := (p.norm_inverse_pos s)
 ⟨inv_pos.mpr h, by unfold radialFactor; rw[map_smul, norm_smul_of_nonneg (inv_pos.mpr h).le, inv_mul_cancel₀ h.ne']⟩

lemma radialFactor_bounds : PositiveRadii p.radialFactor (fun _ => chartRadius) :=
  ⟨Continuous.inv₀ ((p.L.symm.continuous.comp continuous_subtype_val).norm)
     (fun _ => (p.norm_inverse_pos _).ne'), fun s => (p.inverse_rescaled_norm_eq_one s).1, fun s => by
    have t := p.image_unitBall_subset (p.inverse_rescaled_norm_eq_one s).2.le
    rw[p.L.apply_symm_apply, norm_smul_direction _ _ (p.inverse_rescaled_norm_eq_one s).1.le] at t
    exact t.trans (by norm_num [chartRadius]),
   continuous_const⟩
lemma one_good : PositiveRadii (fun _ : Directions Plane => 1) (fun _ => chartRadius) :=
  ⟨continuous_const, fun _ => zero_lt_one, fun _ => by norm_num [chartRadius], continuous_const⟩

def radialExtension:Plane≃ₜPlane:=shift p.radialFactor_bounds one_good
def rescaledMap:ℂ≃ₜ Plane:=p.L.toHomeomorph.trans p.radialExtension

lemma radialExtension_spec : ∀ x : Plane,
  (chartRadius ≤ ‖x‖ → p.radialExtension x = x) ∧
   (‖p.radialExtension x‖ ≤ chartRadius ↔ ‖x‖ ≤ chartRadius) ∧
   (‖p.radialExtension x‖<1 ↔ ‖p.L.symm x‖<1) ∧
   (‖p.radialExtension x‖= 1 ↔ ‖p.L.symm x‖= 1) := by
 intro x
 rcases eq_or_ne x 0 with rfl|n
 · simp [radialExtension, chartRadius]
 let s := direction n
 rw[show x =‖x‖ • s.val from show_dir n]

 unfold radialExtension
 rw[norm_smul_direction s _ (norm_nonneg _), shift_mag _ _ _ _ (norm_nonneg x), shift_axis _ _ _ _ (norm_nonneg x)]
 let h := p.norm_inverse_pos s
 have b := strictMono_adjustment (p.radialFactor_bounds.pos s) (p.radialFactor_bounds.lt s) (one_good.pos s) (one_good.lt s)
 have v {r} := adjust_hi (r := r) (p.radialFactor_bounds.pos s) (p.radialFactor_bounds.lt s) (b := (1 : ℝ))
 have z := radiusAdjustment_apply (1 : ℝ) (p.radialFactor_bounds.pos s) (p.radialFactor_bounds.lt s)
 refine ⟨fun m => by rw [v m], ?_,?_,?_⟩
 · have d := b.le_iff_le (a :=‖x‖) (b := chartRadius); rwa[v le_rfl] at d
 · rw [map_smul, norm_smul_of_nonneg (norm_nonneg _)]
   exact (show _ from z ▸ b.lt_iff_lt (a :=‖x‖) (b := p.radialFactor s)).trans
     (by rw [radialFactor,←one_div]; exact (lt_div_iff₀ h))
 rw [map_smul, norm_smul_of_nonneg (norm_nonneg _)]
 exact (show _ from z ▸ (b.injective.eq_iff (a :=‖x‖) (b := p.radialFactor s))).trans
     (by rw [radialFactor,←one_div]; exact eq_div_iff h.ne')

lemma open_unit (x) :‖p.rescaledMap x‖<1 ↔ ‖x‖<1 :=
 ((p.radialExtension_spec (p.L x)).2.2.1).trans (by rw[p.L.symm_apply_apply])
lemma edge_unit (x) :‖p.rescaledMap x‖= 1 ↔ ‖x‖= 1 :=
 ((p.radialExtension_spec (p.L x)).2.2.2).trans (by rw[p.L.symm_apply_apply])

def boundaryMap : CircleHomeomorphism := circleEquiv |>.trans
    ((Homeomorph.subtype (p := fun z => z ∈ sphere 0 1) (q := fun z => z ∈ sphere 0 1)
       p.rescaledMap (fun _ => by simp [p.edge_unit])).trans boundaryEquivSphere.symm)
lemma boundary_rescaling (x : SquareBoundary) : p.radialExtension
    (p.L (circleEquiv x).val) = circlePoint (p.boundaryMap x) := rfl

def fiberMap: OpenSolidTorus≃ₜ OpenSolidTorus:=p.radialExtension.prodCongr (Homeomorph.refl _)
lemma mem_neighborhood_iff (x) : p.fiberMap x ∈ chartClosure ↔ x ∈ chartClosure :=
    (mem_closedSlot _ _).trans ((p.radialExtension_spec _).2.1 |>.trans (mem_closedSlot _ _).symm)
lemma fixes_exterior {x : OpenSolidTorus} (g : x ∉ chartInterior) : p.fiberMap x = x :=
    Prod.ext ((p.radialExtension_spec _).1
   (le_of_not_gt (mt (mem_openSlot _ x).mpr g))) rfl
lemma image_neighborhood : p.fiberMap '' chartClosure = chartClosure := by
  apply p.fiberMap.surjective.preimage_injective
  rw[preimage_image_eq _ p.fiberMap.injective]
  exact Set.ext (fun _ => (p.mem_neighborhood_iff _).symm)
end LinearContraction

structure InsertionScales where
  contractions:attachmentIndex→LinearContraction

namespace InsertionScales
variable (p : InsertionScales)

def do_slot (i : attachmentIndex) : CompactGraph (attachingChart i '' chartClosure)
    (attachingChart i '' chartClosure) :=
  CompactGraph.ofImages (isCompact_closedSlot _) (attachingChart i) (attachingChart i ∘ (p.contractions i).fiberMap) (cont_attachingChart i).continuousOn
    ((cont_attachingChart i).comp (p.contractions i).fiberMap.continuous).continuousOn rfl (by rw [image_comp, LinearContraction.image_neighborhood])
    (fun _ v _ w => (attachingChart_inj i |>.eq_iff v w).trans
       (((attachingChart_inj _).comp (p.contractions i).fiberMap.injective.injOn (mapsTo_iff_image_subset.mpr
            (p.contractions i).image_neighborhood.le)).eq_iff v w).symm)

def cut := ⋃i ∈ (univ : Set attachmentIndex), attachingChart i '' chartClosure
def localGraph : CompactGraph cut cut := CompactGraph.glueFamily finite_univ p.do_slot (by
 intros i _ j _
 rcases eq_or_ne i j with rfl|k
 · intro _ _ _ _ x y; exact (p.do_slot i).injective_iff x y
 intro x y u v l r
 exact iff_of_false (fun d => disjoint_left.mp (disjoint_portImages k) ((p.do_slot i).mem_source l) (d.symm ▸ (p.do_slot j).mem_source r))
   (fun d => disjoint_left.mp (disjoint_portImages k) ((p.do_slot i).mem_target l) (d.symm ▸ (p.do_slot j).mem_target r)))

def untouchedRegion : Set modelSpace := (⋃i, attachingChart i '' chartInterior)ᶜ
lemma compact_untouchedRegion : IsCompact untouchedRegion :=
   (isOpen_iUnion (fun i => isOpen_portImage i le_rfl)).isClosed_compl.isCompact

lemma union_eq_univ : cut ∪ untouchedRegion = univ := by
 apply eq_univ_of_forall
 intro x
 apply or_iff_not_imp_right.mpr
 intro u
 obtain ⟨i, w, d, rfl⟩ := mem_iUnion.mp (notMem_compl_iff.mp u)
 exact mem_iUnion₂.mpr ⟨_, trivial, w, (mem_closedSlot _ _).mpr ((mem_openSlot _ _).mp d).le, rfl⟩

lemma identity_on_overlap (x : modelSpace) (u : x ∈ untouchedRegion) (q : x ∈ cut) :
    p.localGraph.rel x x := by
 obtain ⟨i, _, z, k, rfl⟩ := mem_iUnion₂.mp q
 have e : z ∉ chartInterior := fun l => u (mem_iUnion.mpr ⟨_, z, l, rfl⟩)
 exact ⟨i, trivial, z, k, rfl, congr_arg _ ((p.contractions _).fixes_exterior e)⟩

def globalGraph : CompactGraph (univ : Set modelSpace) (univ : Set modelSpace) :=
   (p.localGraph.glueUnion (CompactGraph.refl compact_untouchedRegion)
    (by
     intro x y z t u a
     obtain ⟨l, rfl⟩ := CompactGraph.refl_iff.mp a
     constructor <;> rintro rfl
     · exact p.localGraph.unique_right u (p.identity_on_overlap x l (p.localGraph.mem_source u))
     exact p.localGraph.unique_left u (p.identity_on_overlap y l (p.localGraph.mem_target u)))).cast union_eq_univ union_eq_univ

def localParametrization (i : attachmentIndex) (x : ℂ) (y : SquareBoundary) : modelSpace :=
    attachingChart i ((p.contractions i).L x, y)
lemma image_mem_neighborhood (i : attachmentIndex) (y : SquareBoundary) {x : ℂ} (d : ‖x‖ ≤ 1) :
   ((p.contractions i).L x, y) ∈ chartClosure := into_wide ((mem_closedSlot _ _).mpr ((p.contractions i).image_unitBall_subset d).le)

lemma port_injective {i k x x' y y'}
 (d :‖x‖ ≤ 1) (a :‖x'‖ ≤ 1) (e : p.localParametrization i x y = p.localParametrization k x' y') : i = k ∧ x = x' ∧ y = y' := by
 obtain rfl : i = k := Classical.byContradiction <| fun t =>
    disjoint_left.mp (disjoint_portImages t) (mem_image_of_mem _ (p.image_mem_neighborhood _ y d)) ⟨_, p.image_mem_neighborhood _ y' a, e.symm⟩
 have l := attachingChart_inj i (p.image_mem_neighborhood i y d) (p.image_mem_neighborhood i y' a) e
 exact ⟨rfl, (p.contractions _).L.injective (congrArg Prod.fst l), congrArg Prod.snd l⟩

lemma graph_on_port (i : attachmentIndex) (x : ℂ) (y : SquareBoundary) (d :‖x‖ ≤ 1) :
   p.globalGraph.rel (p.localParametrization i x y) (attachingChart i ((p.contractions i).rescaledMap x, y)) :=
   Or.inl ⟨i, trivial, _, p.image_mem_neighborhood i y d, rfl, rfl⟩

def Hole (i : attachmentIndex) : Set modelSpace :=
    {g|∃ z : ℂ,‖z‖<1 ∧∃ x, p.localParametrization i z x = g}

lemma matches_holes (i : attachmentIndex) : p.globalGraph.Matches (p.Hole i)
    (attachingChart i '' openCylinder 1) := by
 intro _ _ e
 constructor
 · rintro ⟨z, l, x, rfl⟩
   exact ⟨_, (mem_openSlot _ _).mpr (((p.contractions i).open_unit z).mpr l),
      p.globalGraph.unique_right (p.graph_on_port i z x l.le) e⟩
 rintro ⟨⟨z, y⟩, q, rfl⟩
 obtain ⟨x, rfl⟩ :∃ x, (p.contractions i).rescaledMap x = z := (p.contractions i).rescaledMap.surjective z
 have t := ((p.contractions i).open_unit x).mp ((mem_openSlot _ _).mp q)
 exact ⟨x, t, y, p.globalGraph.unique_left (p.graph_on_port _ _ _ t.le) e⟩

/-- Chip with actual markers. -/
def modelAttachments : AttachingMaps TorusFactor modelSpace where
   boundarySet := (⋃i, p.Hole i)ᶜ
   outerMap x y := p.localParametrization none (circleEquiv x).val y
   innerMaps r x y := p.localParametrization (some r) (circleEquiv y).val x

lemma matches_boundaries :
    p.globalGraph.Matches p.modelAttachments.boundarySet standardAttachments.boundarySet := by
 exact fun _ _ e => not_congr (mem_iUnion.trans ((exists_congr fun i => p.matches_holes i e).trans mem_iUnion.symm))

def marks : BoundaryMarkings TorusFactor :=
    ⟨(p.contractions none).boundaryMap, Homeomorph.refl _, fun _ => angleChange, fun i => (p.contractions (some i)).boundaryMap⟩

theorem exists_decoration :
  ∃ C, MarkedReplacement p.modelAttachments C p.marks ∧ C.HasEdgeAngles ∧ ∀ i, Nonempty (CoreParametrization (C.e i)) := by
 obtain ⟨C, w, t, o⟩ := exists_model_replacement
 obtain ⟨b, h, u⟩ := w.exists_marked_correspondence
 let z := p.globalGraph.symm.restrict (subset_univ standardAttachments.boundarySet) (subset_univ _)
   (p.globalGraph.matchesSymm p.matches_boundaries) isCompact_modelBoundary.isClosed
 refine ⟨C,
   ⟨b.trans z, ?_, ?_⟩,
   t, o⟩

 · intro x y
   let g := h ((p.contractions none).boundaryMap x) y
   exact ⟨_, g,
    p.graph_on_port none (circleEquiv x).val y (RadialCoordinates.norm_direction (circleEquiv x)).le, b.mem_target g⟩
 intro i x y
 let g := u i x ((p.contractions (some i)).boundaryMap y)
 exact ⟨_, g, p.graph_on_port (some i) (circleEquiv y).val x (RadialCoordinates.norm_direction _).le, b.mem_target g⟩

end InsertionScales

end GeometricTopology.TorusInsertion

end

end

end OAI
