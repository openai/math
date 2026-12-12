import OAI.Geometry.ExoticSphere.WesternCollar

/-!
Product charts on the inset collar fix the angular and transverse coordinates of each slot.
Transition determinants compare the orientations of the two sheets.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.PartialDiffeomorph
open ExoticSphere Manifold.Gluing Manifold.TorusGluing Manifold.Surface _root_.OAI.Geometry.ExoticSphere.Lattice
  Lattice.AttachingRegions CapGluing ExoticSphere
open Skein Cap
noncomputable section
namespace SlotChart

abbrev Index := Slot
abbrev wideInterval : Set ℝ := Ioo (-2) 2
abbrev unitInterval : Set ℝ := Ioo (-1) 1
abbrev cut := WestCorner.split West.attachment
local notation "K" => (tori Slot)

abbrev endTurn (k : Index) := target.matrix k

abbrev firstEnd (k : Index) : Manifold.TorusModel.Torus → boundary.X := charts.chart (source.index k)

open Classical in
def retract (u : ℝ) : Band := if h:u∈ unitInterval then ⟨u,h⟩ else 0
lemma retract_val {u : ℝ} (h : u ∈ unitInterval) : (retract u).val=u := by rw [retract,dite_eq_left h]
@[simp] lemma retract_id (v : Band) : retract v.val=v := Subtype.ext (retract_val v.property)

/-- Exposed torus coordinates `(z.1,z.2)=(x,y)` in this function. -/
def sourceSide (k : Index) (z : Manifold.TorusModel.Torus) (u : ℝ) := cut.tube (gluing.left (k,z),retract (u+1))
def targetSide (k : Index) (z : Manifold.TorusModel.Torus) (u : ℝ) := cut.tube (gluing.right (k,z),retract (1-u))
def gap (k : Index) (z : Manifold.TorusModel.Torus) (u : ℝ) := cut.j ((k,z),ClosedBand.into (retract u))

open Classical in
def width (k : Index) (z : Manifold.TorusModel.Torus) (u : ℝ) : WesternCollar.Boundary :=
  if u<0 then sourceSide k z u else if 0<u then targetSide k z u else gap k z u

lemma overlapL {k : Index} {z : Manifold.TorusModel.Torus} {u : ClosedBand} (h : u.val<0) :
    width k z u.val=cut.j ((k,z),u) := by
  have l := u.property.1
  let α : Half := ⟨u.val+1, by constructor <;> linarith⟩
  rw [width,ite_eq_left h]; change sourceSide k z u.val=_
  unfold sourceSide; erw [retract_id (Band.pos α), cut.tube_pos, PairedCylinder.left_collar gluing]
  exact congrArg (fun p:ClosedBand => cut.j ((k,z),p)) (Subtype.ext (add_sub_cancel_right (u.val) 1))
lemma overlapR {k : Index} {z : Manifold.TorusModel.Torus} {u : ClosedBand} (h : 0<u.val) :
    width k z u.val=cut.j ((k,z),u) := by
  have l := u.property.2
  let α : Half := ⟨1-u.val, by constructor <;> linarith⟩
  rw [width,ite_eq_right (not_lt_of_ge h.le),ite_eq_left h]; change targetSide k z u.val=_
  unfold targetSide; erw [retract_id (Band.pos α),cut.tube_pos, PairedCylinder.right_collar gluing]
  exact congrArg (fun p:ClosedBand => cut.j ((k,z),p)) (Subtype.ext ((ClosedBand.right_apply _).trans (by simp [α])))

lemma width_on_pipe (k) (z) (u : ClosedBand) : width k z u.val=cut.j ((k,z),u) := by
  rcases lt_trichotomy u.val 0 with l|l|l
  · exact overlapL l
  · have a : (0:ℝ) ∈ unitInterval := by norm_num
    rw [l,width, ite_eq_right (lt_irrefl _),ite_eq_right (lt_irrefl _)]; change gap k z 0=_
    exact congrArg (fun p:ClosedBand => cut.j ((k,z),p)) (Subtype.ext ((retract_val a).trans l.symm))
  exact overlapR l
lemma width_eq_gap (k) (z) {u} (h : u ∈ unitInterval) : width k z u=gap k z u := by
  exact Eq.trans (congrArg (width k z) (retract_val h).symm) (width_on_pipe _ _ (ClosedBand.into (retract u)))

private lemma mem_unitInterval_left {u : ℝ} (h : u∈wideInterval) (l : u<0) : u+1∈ unitInterval := by rcases h with ⟨h,i⟩; constructor <;> linarith
private lemma mem_unitInterval_right {u : ℝ} (h : u∈wideInterval) (l : 0<u) : 1-u∈ unitInterval := by rcases h with ⟨h,i⟩; constructor <;> linarith
private lemma midpoint_notMem_collar {k : Index} {z : Manifold.TorusModel.Torus} : ((k,z),ClosedBand.into 0) ∉ range corridors.collar.map := by
  rintro ⟨⟨a,t⟩,h⟩; obtain ⟨a,rfl⟩ := (PairedCylinder.boundaryDiffeo gluing).surjective a
  replace h := ((PairedCylinder.preservesCollar gluing).map_collar a t).trans h
  rcases a with a|a
  · have g : (↑(ClosedBand.left t) : ℝ)=0 := congrArg (fun w : Cylinder.Space K => w.2.val) h
    exact (sub_neg.mpr t.property.2).ne g
  have g : (↑(ClosedBand.right t) : ℝ)=0 := congrArg (fun w : Cylinder.Space K => w.2.val) h
  exact (sub_pos.mpr t.property.2).ne' ((ClosedBand.right_apply _).symm.trans g)

private lemma midpoint_notMem_exterior {k : Index} {z : Manifold.TorusModel.Torus} : width k z 0 ∉ range cut.tube := by
  intro h
  rw [← cut.range_tube_swap] at h
  have t : width k z 0=cut.swap.i ((k,z),ClosedBand.into 0) := width_on_pipe k z (ClosedBand.into 0)
  rw [t] at h
  exact midpoint_notMem_collar ((cut.swap.mem_tube_left _).1 h)

lemma width_injective {i j : Index} {x y : Manifold.TorusModel.Torus} {u v : ℝ} (a : u∈wideInterval) (b : v∈wideInterval) (h : width i x u=width j y v) :
    i=j ∧ x=y ∧ u=v := by
  have t {i j : Index} {x y : Manifold.TorusModel.Torus} {u v : ℝ}
      (a : u<0) (b : 0<v) : width i x u≠width j y v := fun p => by
    rw [width,ite_eq_left a,width,ite_eq_right (not_lt_of_ge b.le),ite_eq_left b] at p
    exact gluing.left_ne_right (i,x) (j,y) (Prod.mk.inj (cut.isOpenEmbedding_tube.injective p)).1
  have r {i j:Index} {x y : Manifold.TorusModel.Torus} {u : ℝ} (a : u≠0) : width i x 0≠ width j y u := fun p => by
    rcases lt_or_gt_of_ne a with h|h
    · exact midpoint_notMem_exterior (show width i x 0∈ _ from by
        rw [p,width,ite_eq_left h]; exact Set.mem_range_self _)
    exact midpoint_notMem_exterior (show width i x 0∈ _ from by
      rw [p,width,ite_eq_right (not_lt_of_ge h.le),ite_eq_left h]; exact Set.mem_range_self _)
  rcases lt_trichotomy u 0 with l|l|l <;> rcases lt_trichotomy v 0 with p|p|p
  · rw [width,ite_eq_left l,width,ite_eq_left p] at h
    obtain ⟨w,y⟩ := Prod.mk.inj (cut.isOpenEmbedding_tube.injective h)
    have g := Prod.mk.inj (gluing.closed_left.injective w)
    exact ⟨g.1,g.2,add_right_cancel ((retract_val (mem_unitInterval_left a l)).symm.trans ((congrArg Subtype.val y).trans (retract_val (mem_unitInterval_left b p))))⟩
  · exact False.elim (r l.ne (p▸ h.symm))
  · exact False.elim (t l p h)
  · exact False.elim (r p.ne (l▸ h))
  · subst u; subst v; have g := Prod.mk.inj (Prod.mk.inj (cut.pushout.closed_right.injective ((width_on_pipe i x (ClosedBand.into 0)).symm.trans (h.trans (width_on_pipe j y (ClosedBand.into 0)))))).1
    exact ⟨g.1,g.2,rfl⟩
  · exact False.elim (r p.ne' (l▸h))
  · exact False.elim (t p l h.symm)
  · exact False.elim (r l.ne' (p▸ h.symm))
  rw [width,ite_eq_right (not_lt_of_ge l.le),ite_eq_left l,width,ite_eq_right (not_lt_of_ge p.le),ite_eq_left p] at h
  obtain ⟨w,y⟩ := Prod.mk.inj (cut.isOpenEmbedding_tube.injective h)
  have g := Prod.mk.inj (gluing.closed_right.injective w)
  exact ⟨g.1,g.2,(sub_right_inj).mp ((retract_val (mem_unitInterval_right a l)).symm.trans ((congrArg Subtype.val y).trans (retract_val (mem_unitInterval_right b p))))⟩

lemma retraction {u : ℝ} (h : u∈unitInterval) : realLine.LocalDiffeoAt bandAtlas retract u := by
  refine SmoothStructure.cancel_left (localDiffeo_val (-1) 1 (retract u)) Subtype.val_injective (SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (realLine.id_local u) ?_)
  filter_upwards [isOpen_Ioo.mem_nhds h] with x k using (retract_val k).symm

lemma width_smooth (k : Index) (x : Manifold.TorusModel.Torus × ℝ) (h : x.2∈wideInterval) : (torusAtlas.prod realLine).LocalDiffeoAt WesternCollar.atlas (uncurry (width k)) x := by
  have g {u : ℝ} (l : u∈unitInterval) : (torusAtlas.prod realLine).LocalDiffeoAt WesternCollar.atlas (uncurry (gap k)) (x.1,u) :=
    SmoothStructure.LocalDiffeoAt.comp (SmoothStructure.LocalDiffeoAt.prod ((DiscreteProduct.includeFiber_local torusAtlas k) _) (retraction l))
      ((WestCorner.compatibleAtlas West.attachment).blue ((k,x.1),retract u))
  have td : Continuous (Prod.snd : Manifold.TorusModel.Torus × ℝ → ℝ) := continuous_snd
  rcases lt_trichotomy x.2 0 with l|l|l
  · have r : realLine.LocalDiffeo realLine (fun t : ℝ => t+1) := by simpa only [one_mul] using (localDiffeo_affine 1 1 one_ne_zero)
    let m := SmoothStructure.LocalDiffeoAt.comp (SmoothStructure.LocalDiffeoAt.prod (SmoothStructure.LocalDiffeo.comp (DiscreteProduct.includeFiber_local torusAtlas k) gluing.left_local x.1)
                               (SmoothStructure.LocalDiffeoAt.comp (r x.2) (retraction (mem_unitInterval_left h l))))
              ((WestCorner.compatibleAtlas West.attachment).tube_local _)
    refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (f:=uncurry (sourceSide k)) (show (torusAtlas.prod realLine).LocalDiffeoAt WesternCollar.atlas (uncurry (sourceSide k)) x from m) ?_
    filter_upwards [td.continuousAt.eventually (gt_mem_nhds l)] with t p using (show width k t.1 t.2=sourceSide k t.1 t.2 from ite_eq_left p).symm
  · have i : x.2∈unitInterval := by rw [l]; norm_num
    refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (g i) ?_
    filter_upwards [td.continuousAt.eventually (isOpen_Ioo.mem_nhds i)] with w v using (width_eq_gap _ _ v).symm
  have r : realLine.LocalDiffeo realLine (fun t:ℝ => 1-t) := by simpa only [neg_mul,one_mul,add_comm, sub_eq_add_neg] using (localDiffeo_affine (-1) 1 (by norm_num))
  let H:= SmoothStructure.LocalDiffeoAt.prod (SmoothStructure.LocalDiffeo.comp (DiscreteProduct.includeFiber_local torusAtlas k) gluing.right_local x.1) (SmoothStructure.LocalDiffeoAt.comp (r x.2) (retraction (mem_unitInterval_right h l)))
  refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (f:=uncurry (targetSide k)) (SmoothStructure.LocalDiffeoAt.comp H ((WestCorner.compatibleAtlas West.attachment).tube_local _)) ?_
  filter_upwards [td.continuousAt.eventually (lt_mem_nhds l)] with t w
  change _ = width k t.1 t.2
  rw [width,ite_eq_right (not_lt_of_ge (show 0<t.2 from w).le),ite_eq_left w]; rfl

abbrev planeModel := SmoothStructure.self (Skein.Euclidean 2) (finrank_euclideanSpace_fin)
abbrev tubeModel := torusAtlas.prod planeModel
abbrev boundaryModel := WesternCollar.atlas.changeModel (𝓡 3) finrank_euclideanSpace_fin
abbrev collarModel := realLine.prod boundaryModel

def timeLane : Skein.Euclidean 2 ≃L[ℝ] ℝ × ℝ := toPlane.trans Complex.equivRealProdCLM
lemma norm_timeLane (x : Skein.Euclidean 2) : ‖toPlane x‖=‖x‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map _
lemma toPlane_apply (x : Skein.Euclidean 2) : (toPlane x).re=x 0 ∧ (toPlane x).im=x 1 := by simp [toPlane,Complex.orthonormalBasisOneI_repr_symm_apply]
lemma fst_timeLane (x) : (timeLane x).1=(toPlane x).re := rfl
lemma snd_timeLane (x) : (timeLane x).2=(toPlane x).im := rfl

set_option backward.isDefEq.respectTransparency false in
lemma smooth_timeLane : planeModel.LocalDiffeo (realLine.prod realLine) timeLane := by
  have v:= timeLane.toDiffeomorph |>.isLocalDiffeomorph
  change IsLocalDiffeomorph _ ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ ℝ)) ∞ _
  rw [← modelWithCornersSelf_prod]
  convert! v using 1
  exact chartedSpaceSelf_prod
lemma swaps : torusAtlas.LocalDiffeo torusAtlas Prod.swap := (SmoothStructure.prodComm circleStructure circleStructure).isLocalDiffeomorph

def collarCoords (k : Index) : TorusTube → ℝ × WesternCollar.Boundary := fun (yx,v) => ((timeLane v).1,width k (Prod.swap yx) (timeLane v).2)
def grid : Set (Skein.Euclidean 2) := timeLane ⁻¹' (wideInterval ×ˢ wideInterval)
lemma isLocalDiffeomorphAt_atY (k : Index) (p : TorusTube) (h : p.2∈grid) : tubeModel.LocalDiffeoAt collarModel (collarCoords k) p := by

  have F : tubeModel.LocalDiffeo (torusAtlas.prod (realLine.prod realLine)) (Prod.map Prod.swap timeLane) := SmoothStructure.LocalDiffeo.prod swaps smooth_timeLane
  let G := (SmoothStructure.prodAssoc torusAtlas realLine realLine).symm.trans (SmoothStructure.swapLast torusAtlas realLine realLine)
  let R := Prod.map Prod.swap timeLane p
  let T := SmoothStructure.prodComm boundaryModel realLine
  let A:= SmoothStructure.LocalDiffeoAt.comp (width_smooth k (G R).1 (show (G R).1.2∈wideInterval from h.2)) (SmoothStructure.localDiffeo_changeModel (𝓡 3) finrank_euclideanSpace_fin WesternCollar.atlas _)
  exact SmoothStructure.LocalDiffeoAt.comp (F p) (SmoothStructure.LocalDiffeoAt.comp (G.isLocalDiffeomorph R) (SmoothStructure.LocalDiffeoAt.comp (A.prod (realLine.id_local _)) (T.isLocalDiffeomorph _)))

open scoped WesternCollar

local instance : ChartedSpace (ℝ × Skein.Euclidean 3) (ℝ × WesternCollar.Boundary) := prodChartedSpace ℝ ℝ _ _
abbrev domain : Set TorusTube := univ ×ˢ grid
abbrev chartMap (k : Index) : TorusTube → CappedManifold := fun p=>WesternCollar.parametrize (collarCoords k p)
lemma isLocalDiffeomorphAt_chartMap (k : Index) (p : TorusTube) (h : p ∈ domain) : IsLocalDiffeomorphAt 𝓘(ℝ,TubeModel) (𝓡 4) ∞ (chartMap k) p := by
  have v: IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) ((modelWithCornersSelf ℝ ℝ).prod (𝓡 3)) ∞ (collarCoords k) p := isLocalDiffeomorphAt_atY k p h.2
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod] at v
  rw [← modelWithCornersSelf_prod] at v
  exact IsLocalDiffeomorphAt.comp _ _ v (show IsLocalDiffeomorphAt _ (𝓡 4) ∞ WesternCollar.parametrize _ from ⟨WesternCollar.collar,h.2.1,fun _ _=>rfl⟩)
lemma height_chartMap (k : Index) (p : TorusTube) (h : p∈domain) : WesternCollar.height (chartMap k p)=(timeLane p.2).1 := WesternCollar.height_parametrize (collarCoords k p) h.2.1
lemma grid_open : IsOpen grid := timeLane.continuous.isOpen_preimage _ (isOpen_Ioo.prod isOpen_Ioo)
lemma unique_point {k j : Index} {p q : TorusTube} (a : p∈domain) (d : q∈domain) (w : chartMap k p=chartMap j q) : k=j ∧ p=q := by
  have f : collarCoords k p=collarCoords j q := WesternCollar.collar.injOn_source a.2.1 d.2.1 w
  let ⟨h,z,u⟩:= width_injective a.2.2 d.2.2 (Prod.mk.inj f).2
  exact ⟨h,Prod.ext (Prod.swap_injective z) (timeLane.injective (Prod.ext (Prod.mk.inj f).1 u))⟩

section Art
variable {M N E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N] [Nonempty M]

def patch (T : Set M) (t : IsOpen T) (w : M → N)
    (u : ∀ x∈T, IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ w x) (j : InjOn w T) : Manifold.SmoothPartialEquiv E F M N := by
  let r := invFunOn w T
  have a : InvOn r w T (w '' T) := ⟨j.leftInvOn_invFunOn, by rintro _ ⟨p,o,rfl⟩; rw [show r (w p)=p from j.leftInvOn_invFunOn o]⟩
  refine {
    toFun := w
    invFun := r
    source := T
    target := w '' T
    open_source := t
    open_target := isOpen_iff_mem_nhds.mpr ?_
    map_source' := mapsTo_image ..
    map_target' := fun y h=> by obtain ⟨p,o,rfl⟩:=h; rwa [a.1 o]
    left_inv' := a.1
    right_inv' := a.2
    contMDiffOn_toFun := fun _ h => (u _ h).contMDiffAt.contMDiffWithinAt
    contMDiffOn_invFun := ?_ }
  · rintro _ ⟨p,h,rfl⟩
    let L:=u p h
    filter_upwards [L.localInverse.open_source.mem_nhds L.localInverse_mem_source,
      L.localInverse_contMDiffAt.continuousAt (t.mem_nhds (show L.localInverse (w p)∈T from by
        rw [L.localInverse_left_inv L.localInverse_mem_target]; exact h))] with y e T
    exact ⟨_,T,L.localInverse_right_inv e⟩
  rintro _ ⟨p,k,rfl⟩
  let l:=u p k
  apply ContMDiffAt.contMDiffWithinAt
  refine l.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [l.localInverse.open_source.mem_nhds l.localInverse_mem_source,
    l.localInverse_contMDiffAt.continuousAt (t.mem_nhds
    (show l.localInverse (w p)∈T from by rw[l.localInverse_left_inv l.localInverse_mem_target]; exact k))] with y e t
  exact (congrArg r (l.localInverse_right_inv e).symm).trans (a.1 t)
end Art

def chart (k : Index) := patch domain (isOpen_univ.prod grid_open) (chartMap k) (isLocalDiffeomorphAt_chartMap k) (fun _ a _ b h=>(unique_point a b h).2)

lemma disjoint_targets (k j) (h : k ≠ j) : Disjoint (chart k).target (chart j).target := by
  rw [Set.disjoint_left]; rintro _ ⟨x,l,i⟩ ⟨u,s,e⟩; exact h (unique_point l s (i.trans e.symm)).1
lemma height_chart (k) (p) (h : p∈ (chart k).source) : WesternCollar.height ((chart k) p)=(timeLane p.2).1 := height_chartMap k p h
lemma chart_eq_strip (k : Index) (v : ℝ) (p : Manifold.TorusModel.Torus × ℝ) : chart k (p.1,timeLane.symm (v,p.2))=WesternCollar.parametrize (v,width k p.1.swap p.2) := by
  change WesternCollar.parametrize ((timeLane (timeLane.symm (v,p.2))).1, width k p.1.swap (timeLane (timeLane.symm (v,p.2))).2)=_
  rw [timeLane.apply_symm_apply]

end SlotChart

end

end OAI.Geometry.ExoticSphere

/-! ## Orientation tests -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold Manifold.PartialDiffeomorph
open Skein Cap
open ExoticSphere Manifold.TorusGluing Manifold.Gluing Lattice.AttachingRegions Manifold.Surface
  CapGluing ExoticSphere

namespace SlotChart
open Skein.SeparatingCut
namespace Framing
section Orientation
variable {M : Type} [TopologicalSpace M] [ChartedSpace AmbientSpace M]

def PositiveAt (o : Manifold.ChartOrientation AmbientSpace M) (f : AmbientSpace → M) (x : AmbientSpace) : Prop :=
    ∃ a : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace M, x∈a.source ∧ (f =ᶠ[𝓝 x] a) ∧ o.positive a.symm (a x)

end Orientation
open _root_.OAI.Geometry.ExoticSphere.WesternCollar.Orientation (realCoordinates induced)
open _root_.OAI.Geometry.ExoticSphere.SlotChart (planeModel tubeModel domain timeLane)

/-- Order comparison with `AmbientSpace`. -/
def coordinates : (ℂ × Skein.Euclidean 2) ≃L[ℝ] AmbientSpace := ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr toPlane).trans WesternCollar.Orientation.realCoordinates

def torusExp (t : ℂ) : Torus := (Circle.exp t.re, Circle.exp t.im)

def tubeCover : AmbientSpace → TorusTube := (Prod.map torusExp id) ∘ coordinates.symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace AmbientSpace M]
variable (o : Manifold.ChartOrientation AmbientSpace M) (a : Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube M)

def ChartPositive (u : ℂ) (p : Skein.Euclidean 2) := PositiveAt o (a ∘ tubeCover) (coordinates (u,p))

end Framing

open _root_.OAI.Geometry.ExoticSphere.WesternCollar.Orientation (realCoordinates induced)
open Framing

def firstCenter (_ : Index) : Skein.Euclidean 2 := timeLane.symm (0,-1)

/-- The hypothesis to send to 03, once per `nt` exterior slot. -/
def AllPositive (o : Manifold.ChartOrientation AmbientSpace CappedManifold) := ∀ k : Index, ChartPositive o (chart k) 0 (firstCenter k)

end SlotChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function ComplexConjugate
open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold Manifold.PartialDiffeomorph
open Skein Cap
open ExoticSphere Manifold.TorusGluing Manifold.Gluing Lattice.AttachingRegions Manifold.Surface
  CapGluing ExoticSphere

namespace SlotChart
open Framing

inductive End
| source
| target
 deriving DecidableEq
instance : Fintype End :=
  ⟨{End.source, End.target}, fun x => by cases x <;> simp⟩
open End
local notation "E" => Skein.Euclidean 2

/-- Parameter conversion to the common slot. `yx → (yx at source flags)`. -/
def peerTurn (k : Index) := TorusMatrix.swap * ((endTurn k)⁻¹* TorusMatrix.swap)
def endAction (k : Index) (b : End) := if b=End.source then (1:TorusMatrix) else peerTurn k

lemma transpose_apply (z:Manifold.TorusModel.Torus) : TorusMatrix.swap.act z=z.swap := by simp [TorusMatrix.swap,TorusMatrix.act]; rfl
lemma peerTurn_apply (k) (z:Manifold.TorusModel.Torus) : (peerTurn k).act z= ((endTurn k)⁻¹.act z.swap).swap := by
  rw [peerTurn,TorusMatrix.mul_act,TorusMatrix.mul_act,transpose_apply,transpose_apply]

@[simp] lemma endAction_second (k : Index) : endAction k End.target=peerTurn k := rfl

-- Angle linear coordinates (on arbitrary universal-cover points).
def angleMap (g : TorusMatrix) : ℂ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (((g.a:ℝ) • Complex.reCLM+(g.b:ℝ)•Complex.imCLM).prod
    ((g.c:ℝ)•Complex.reCLM+(g.d:ℝ)•Complex.imCLM))

def invertWidth : E ≃L[ℝ] E := toPlane.trans (Complex.conjCLE.trans toPlane.symm)
lemma invertWidth_eq_conjugate (x : E) : toPlane (invertWidth x) = conj (toPlane x) := by simp [invertWidth]
lemma det_invertWidth : invertWidth.toContinuousLinearMap.det = -1 := by
  change LinearMap.det _=_
  refine (LinearMap.det_conj (Complex.conjCLE.toContinuousLinearMap.toLinearMap) toPlane.symm.toLinearEquiv).trans ?_
  rw [SeparatingCut.OppositeFramings.det]; norm_num

open Skein.SeparatingCut hiding Band

def shrink (b : End) : E ≃L[ℝ] E :=
    (if b=End.source then ContinuousLinearEquiv.refl ℝ E else invertWidth).trans
      (ContinuousLinearEquiv.smulLeft (M₁:=E) (Units.mk0 ((1/8):ℝ) (by norm_num)))
def ε (b : End) : ℝ := if b=End.source then 1 else -1
def endCenter (b : End) := timeLane.symm (1/4, -(ε b*(3/2)))
def nearLeg (b : End) (v : E) := endCenter b + shrink b v
lemma det_shrink (b : End) : (shrink b).toContinuousLinearMap.det=ε b/64 := by
  let f : E ≃L[ℝ] E := if b=End.source then ContinuousLinearEquiv.refl ℝ E else invertWidth
  let a : Module.End ℝ E:= f.toLinearEquiv.toLinearMap
  change LinearMap.det ((1/8:ℝ) • a)=_
  rw [LinearMap.det_smul]
  have t : Module.finrank ℝ E=2 := finrank_euclideanSpace_fin
  rw [t]; cases b
  · rw [show a.det=1 from (LinearMap.det_id (A:=ℝ) (M:=E))]; norm_num [ε]
  rw [show a.det= -1 from det_invertWidth, show ε End.target= -1 from rfl]; norm_num
lemma timeLane_shrink (b : End) (v : E) : timeLane (shrink b v) = ((timeLane v).1/8, ε b*(timeLane v).2/8) := by
  cases b
  · change timeLane ((1/8:ℝ)•v)=_
    rw [map_smul]; ext <;> first | (change (1/8:ℝ)*_=1*_/8; ring) | (change (1/8:ℝ)*_=_/8; ring)
  change timeLane ((1/8:ℝ)•invertWidth v)=((timeLane v).1/8,-1*(timeLane v).2/8)
  have h : timeLane (invertWidth v)= ((timeLane v).1,-(timeLane v).2) := by ext <;> simp only [fst_timeLane,snd_timeLane,invertWidth_eq_conjugate,Complex.conj_re,Complex.conj_im]
  rw [map_smul,h]; ext
  · change (1/8:ℝ)*_=_/8; ring
  change (1/8:ℝ)*-_=-1*_/8; ring
lemma timeLane_nearLeg (b : End) (v : E) : timeLane (nearLeg b v) = (1/4+(timeLane v).1/8, ε b*(-(3/2)+(timeLane v).2/8)) := by
  rw [nearLeg,map_add,endCenter,timeLane.apply_symm_apply,timeLane_shrink]; refine Prod.ext rfl ?_; change -(_*(_/_))+ _ = ε b*_ ; ring
lemma near_smooth (b) : ContDiff ℝ ∞ (nearLeg b) := contDiff_const.add (shrink b).contDiff

/- Rectangles closed/free (a node for comparing cylinders). -/
def closedRect := timeLane ⁻¹' (Icc 0 (1/2) ×ˢ Icc (-(7/4)) (7/4))
def openRect := timeLane ⁻¹' (Ioo 0 (1/2) ×ˢ Ioo (-(7/4)) (7/4))
lemma isOpen_rect : IsOpen openRect := timeLane.continuous.isOpen_preimage _ (isOpen_Ioo.prod isOpen_Ioo)
lemma openRect_subset : openRect⊆ closedRect := preimage_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
lemma closedRect_subset_grid : closedRect⊆grid := by
  refine preimage_mono (f:=timeLane) (Set.prod_mono ?_ ?_) <;> (apply Icc_subset_Ioo <;> norm_num)
lemma isCompact_rect : IsCompact closedRect := (timeLane.toHomeomorph.isCompact_preimage).mpr (isCompact_Icc.prod isCompact_Icc)
lemma convex_openRect : Convex ℝ openRect := ((convex_Ioo _ _).prod (convex_Ioo _ _)).linear_preimage timeLane.toLinearMap
lemma nearLeg_mem_openRect (b : End) (v : E) (h : ‖v‖≤1) : nearLeg b v∈openRect := by
  have g : ‖timeLane v‖ ≤ 1 := (Complex.equivRealProd_apply_le (toPlane v)).trans (by rwa [norm_timeLane])
  have l := le_trans (norm_fst_le (timeLane v)) g
  have r := le_trans (norm_snd_le (timeLane v)) g
  rw [Real.norm_eq_abs,abs_le] at l r
  rw [openRect,Set.mem_preimage,timeLane_nearLeg]; cases b <;> unfold ε <;> simp <;> constructor
  all_goals constructor <;> linarith [l.1,l.2,r.1,r.2]

local notation "Iu" => 𝓘(ℝ,TubeModel)
local notation "It" => 𝓘(ℝ,TorusModel)

def torusDiffeomorph (g : TorusMatrix) : Torus ≃ₘ⟮It,It⟯ Torus where
  toEquiv:=g.diffeomorph.toEquiv
  contMDiff_toFun:=by
    change ContMDiff It It ∞ g.act
    rw [modelWithCornersSelf_prod]; exact g.diffeomorph.contMDiff
  contMDiff_invFun:=by
    change ContMDiff It It ∞ (g⁻¹.act)
    rw [modelWithCornersSelf_prod]; exact g.diffeomorph.symm.contMDiff

def affineDiffeomorph (a : E) (b : E ≃L[ℝ] E) : E ≃ₘ[ℝ] E where
  toFun v:= a+b v
  invFun v:= b.symm (v-a)
  left_inv v := by simp
  right_inv v := by simp
  contMDiff_toFun:=(contDiff_const.add b.contDiff).contMDiff
  contMDiff_invFun:=(b.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff

def tubeDiffeomorph (a : E) (b : E ≃L[ℝ] E) (g : TorusMatrix) : TorusTube ≃ₘ⟮Iu,Iu⟯ TorusTube where
  toEquiv := Equiv.prodCongr (torusDiffeomorph g).toEquiv (affineDiffeomorph a b).toEquiv
  contMDiff_toFun:=by
    rw [modelWithCornersSelf_prod]; exact ((torusDiffeomorph g).prodCongr (affineDiffeomorph a b)).contMDiff
  contMDiff_invFun:=by
    rw [modelWithCornersSelf_prod]; exact ((torusDiffeomorph g).prodCongr (affineDiffeomorph a b)).symm.contMDiff

abbrev leg (k : Index) (b : End) := tubeDiffeomorph (endCenter b) (shrink b) (endAction k b)
def legTube (k : Index) (b : End) : FramedTube CappedManifold where
  chart := (leg k b).toPartialDiffeomorph.trans (chart k)
  source_contains p q := ⟨trivial,trivial,closedRect_subset_grid (openRect_subset (nearLeg_mem_openRect b p.2 (mem_ball_zero_iff.mp q.2).le))⟩

def collarDepth (p : TorusTube) := (1/2:ℝ)-(timeLane p.2).2/8

open scoped WesternCollar

local instance : ChartedSpace (ℝ × Skein.Euclidean 3) (ℝ × WesternCollar.Boundary) := prodChartedSpace ℝ ℝ _ _

end SlotChart

end

end OAI.Geometry.ExoticSphere

/-!
## Leg is leg (not handle)

Transport elementary parallel traces in the unlifted patch of an actual X.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold Manifold.PartialDiffeomorph
open Skein Cap Skein.Isotopy
open ParallelCore Skein.Sector
namespace SlotChart.Framing

open Skein.SeparatingCut Skein.Isotopy.ParallelTori

variable {M : Type} [TopologicalSpace M] [ChartedSpace AmbientSpace M]

theorem sameSheet {a b : Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube M}
    {x : FramedSlice a} {d : FramedSlice b}
    (e : Torus → Torus) (t : Surjective e) (u : NormalPlane → NormalPlane) (_exact : u x.center=d.center) (v : ContDiffAt ℝ ∞ u x.center)
    (w : ∀ z : Torus, ∀ᶠ p in 𝓝 (z,x.center), b.symm (a p)=(e p.1, u p.2))
    (σ : ∀ z : Torus, a (z,x.center)=b (e z,d.center))
    (r : d.frame.toContinuousLinearMap=(fderiv ℝ u x.center).comp x.frame.toContinuousLinearMap) : x.sheet=d.sheet := by
  let h : x.param=d.param ∘ e := funext σ
  have q : x.sheet.support=d.sheet.support := by rw [FramedSlice.support_eq_range,FramedSlice.support_eq_range,h,range_comp,t.range_eq,image_univ]
  apply FramedSubmanifold.ext q
  intro p j; rw [FramedSlice.support_eq_range] at j
  obtain ⟨z,rfl⟩ := j
  let X : TorusTube := (z,x.center); let g := (a.trans b.symm)
  let k : a X=d.param (e z) := σ z
  have m : X∈a.source := x.mem_source z
  have i' : a X∈b.target := k.symm ▸ b.mem_target (d.mem_source _)
  have μ : X∈g.source := ⟨m,i'⟩
  have θ : g X=(e z,d.center) := (congrArg b.symm k).trans (b.symm_apply_apply (d.mem_source _))
  apply ContinuousLinearMap.ext; intro y
  obtain ⟨l,rfl⟩:=(a.tangentIso m).surjective y
  rw [tangentIso_apply]
  change x.sheet.frame _ (a.tangent X l)= d.sheet.frame (a X) (a.tangent X l)
  rw [FramedSlice.frame_apply]
  have A : d.sheet.frame (b (g X)) (b.tangent (g X) (g.tangent X l))=d.frame.symm (g.tangent X l).2 := by rw [θ]; exact d.frame_apply _ _
  have C : a X=b (g X) := (b.apply_symm_apply i').symm
  have B : a.tangent X l=b.tangent (g X) (g.tangent X l) := by
    rw [show _=_ from (ContinuousLinearMap.comp_apply (b.tangent (g X)) (g.tangent X) l).symm,← tangent_trans g b (show X∈ (g.trans b).source from ⟨μ,b.mem_source i'⟩)]
    refine DFunLike.congr_fun (tangent_congr a (g.trans b) ?_) l
    filter_upwards [(a.continuousAt m).eventually (b.comp_symm_eventuallyEq_id i')] with p h using h.symm
  rw [B, C,A]; erw [normal_component (g:=g) (p:=X) (g.mdifferentiableAt (by simp) μ) v (show Prod.snd ∘ g =ᶠ[𝓝 X] u ∘ Prod.snd from (show (g : TorusTube→TorusTube) =ᶠ[𝓝 X] Prod.map e u from w z).fun_comp Prod.snd)]
  apply d.frame.injective
  rw [d.frame.apply_symm_apply]; change d.frame.toContinuousLinearMap _=_
  rw [r]; exact congrArg (fderiv ℝ u x.center) (x.frame.apply_symm_apply _)

variable (T : FramedTube M)
def track (i : Bool) : FramedSlice T.chart := ⟨(parallelPoint i).val,(basisOn i).symm,fun z=> T.mem_source (parallelPoint i) z⟩
lemma track_eq_actual (i : Bool) : (track T i).sheet=(T.parallelTorus (parallelPoint i)).changeFrame (basisOn i) := rfl
lemma detTrack_pos : (track T true).frame.toContinuousLinearMap.det=1 := LinearMap.det_id
lemma detTrack_neg : (track T false).frame.toContinuousLinearMap.det < 0 := by
  have k := LinearEquiv.det_coe_symm (basisOn false).toLinearEquiv
  exact lt_of_eq_of_lt k (inv_lt_zero.mpr basisOn_det)

namespace AmbientSlide
variable {S : Ambient} {M E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] {V : Set M}
variable (b : ChartFamily S E M V) (Z : Set S.X) (K : Set M)

def Slides (t s : ℝ) : Prop := ∃ m : PositiveDiffeomorph S, m.IsotopicIn Z ∧ ∀ x∈K,m.f ∘ b.chart t =ᶠ[𝓝 x] b.chart s

variable {b Z K}
lemma Slides.symm {t s : ℝ} (w : Slides b Z K t s) : Slides b Z K s t :=
  let ⟨m,h,f⟩ := w
  ⟨m.symm,h.symm, fun _ i => (f _ i).symm.mono fun _ a =>
    (congrArg m.f.symm a).trans (m.f.symm_apply_apply _)⟩
lemma Slides.trans {t s d : ℝ} (w : Slides b Z K t s) (g : Slides b Z K s d) : Slides b Z K t d :=
  let ⟨m,h,f⟩ := w
  let ⟨n,j,z⟩ := g
  ⟨m.trans n,h.trans j,fun _ i => ((f _ i).fun_comp n.f).trans (z _ i)⟩

theorem slides_eventually (k : IsCompact K) (e : K ⊆ V) (t : ℝ) (W : IsOpen Z) (w : b.chart t '' K⊆Z) :
    ∀ᶠ s in 𝓝 t, Slides b Z K t s := by
  classical
  let U := b.chart t '' V
  let P := b.chart t '' K
  have p : IsClosed P :=
    (k.image_of_continuousOn ((b.chart t).continuousOn.mono (e.trans (b.subset_source _)))).isClosed
  have l : P⊆U∩Z := subset_inter (image_mono e) w
  obtain ⟨ρ,r,_,d,f⟩ :=
    Manifold.exists_smooth_cutoff (𝓡 4) ((b.target t).inter W).isClosed_compl p
      (Set.disjoint_left.mpr fun _ a j => a (l j))
  filter_upwards [FamilyInverse.exists_local_route (t := t) (a := b.near t ρ)
    (fun _ => Eventually.of_forall (b.near_sm r (fun x h=>d x (fun c=> h c.1))))
    (fun _ => b.near_id t _ (Or.inl rfl))] with s u
  obtain ⟨γ,a,m⟩ := u
  refine ⟨γ.step 1, SmoothFamily.isotopicIn a ?_,?_⟩
  · intro x h; filter_upwards [d x (fun c=>h c.2)] with y i s
    exact (m s y).trans (b.near_id t _ (Or.inr i))
  intro x hx
  have hy : b.chart t x ∈ P := mem_image_of_mem _ hx
  filter_upwards [(b.chart t).continuousAt (b.subset_source t (e hx)) |>.eventually (f _ hy),
    b.isOpen.mem_nhds (e hx)] with y l q
  simp only [comp_apply,m,smoothInterpolate_one,ChartFamily.near,
    ite_eq_left (mem_image_of_mem _ q),l, towards, (b.chart t).symm_apply_apply (b.subset_source t q)]
  ring_nf

theorem slides_of_isPreconnected (k : IsCompact K) (e : K ⊆ V) (W : IsOpen Z) (w : ∀ t, b.chart t '' K⊆Z) (t s) : Slides b Z K t s := by
  let H := {x | Slides b Z K t x}
  have u : IsOpen H := isOpen_iff_mem_nhds.mpr fun x h =>
    (slides_eventually k e x W (w x)).mono fun _ r => Slides.trans h r
  have v : IsOpen Hᶜ := isOpen_iff_mem_nhds.mpr fun x h =>
    (slides_eventually k e x W (w x)).mono fun _ r g => h (Slides.trans g r.symm)
  have a : IsClopen H := ⟨isOpen_compl_iff.mp v, u⟩
  exact (Set.mem_of_subset_of_mem (a.eq_univ ⟨t,(slides_eventually k e t W (w t)).self_of_nhds⟩).ge
    trivial : s ∈ H)
end AmbientSlide

end SlotChart.Framing

end

end OAI.Geometry.ExoticSphere
