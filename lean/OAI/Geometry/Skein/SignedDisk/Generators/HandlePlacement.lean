import OAI.Geometry.Skein.SignedDisk.Generators.Handle
import OAI.Geometry.Skein.SignedDisk.Generators.MinimalMovie

/-!
The local handle surface can be inserted at the endpoint of a strand.
-/

/-! An actual geometric handle on any strand with one foot. Implicit model. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

namespace Handle

open Metric

structure Location where
  center : TransversePlane
  eps : ℝ
  pos : 0 < eps

def baseCoord : SpaceTime →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ ℝ Space).prod
      ((ContinuousLinearMap.fst ℝ ℝ TransversePlane).comp (ContinuousLinearMap.snd ℝ ℝ Space)))

namespace Location

variable (d : Location)

def scaledHeight (z : SpaceTime) := (z.2.2.1 - d.center.1)/d.eps - 3

def definingMap (z : SpaceTime) : TransversePlane :=
  ((cubic (d.scaledHeight z) - Handle.profile (baseCoord z)) * d.eps / 24,
   z.2.2.2 - d.center.2)

lemma clear {z} : d.definingMap z = 0 ↔
    cubic (d.scaledHeight z) = Handle.profile (baseCoord z) ∧ z.2.2.2 = d.center.2 := by
  simp [definingMap, Prod.ext_iff, d.pos.ne', sub_eq_zero]

lemma cd : ContDiff ℝ ∞ d.definingMap := by
  have s := profile_cd
  unfold definingMap scaledHeight cubic; fun_prop

lemma jet (z u : SpaceTime) :
    fderiv ℝ d.definingMap z u =
      (((3 * (d.scaledHeight z)^2 - 3) * u.2.2.1 -
        fderiv ℝ Handle.profile (baseCoord z) (baseCoord u) * d.eps) / 24, u.2.2.2) := by

  let g (t : ℝ) := z + t • u
  have h : HasDerivAt g u 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z)
  have e : g 0 = z := by simp [g]
  have s := ((profile_cd.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0
    (baseCoord.hasFDerivAt.comp_hasDerivAt 0 h)
  have q := (ContinuousLinearMap.snd ℝ ℝ TransversePlane).hasFDerivAt.comp_hasDerivAt 0
    ((ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt 0 h)
  have qy := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 q
  have qz := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 q
  have y : HasDerivAt (d.scaledHeight ∘ g) (u.2.2.1/d.eps) 0 :=
    ((qy.sub_const _).div_const _).sub_const _
  have j := ((y.pow 3).sub (y.const_mul 3))
  refine Eq.trans (touch_curve ((cd d).differentiable (by simp) z)
    e u h ((((j.sub s).mul_const d.eps).div_const 24).prodMk
      (qz.sub_const d.center.2))) ?_
  refine Prod.ext ?_ rfl
  simp only [comp_apply, e]
  field_simp [d.pos.ne']; ring

lemma rank (z) (m : d.definingMap z = 0) : Surjective (fderiv ℝ d.definingMap z) := by
  rintro ⟨a, b⟩
  by_cases h : 3*(d.scaledHeight z)^2 - 3 = 0
  swap
  · refine ⟨(0, 0, a*24/(3*(d.scaledHeight z)^2 - 3), b), ?_⟩
    rw [d.jet, show baseCoord (0, 0, _, _) = 0 from rfl, map_zero]
    refine Prod.ext ?_ rfl
    dsimp only; rw [mul_div_cancel₀ _ h]; ring

  have w : Handle.profile (baseCoord z) = -2 ∨ Handle.profile (baseCoord z) = 2 := by
    rw [← (d.clear.mp m).1]
    have k : (d.scaledHeight z - 1)*(d.scaledHeight z + 1) = 0 := by linarith
    rcases mul_eq_zero.mp k with k|k
    · left; rw [show d.scaledHeight z = 1 by linarith]; norm_num [cubic]
    · right; rw [show d.scaledHeight z = -1 by linarith]; norm_num [cubic]
  obtain ⟨x, ex⟩ := profile_rank w (-a*24/d.eps)
  refine ⟨(x.re, x.im, 0, b), ?_⟩
  rw [d.jet, show baseCoord (x.re, x.im, 0, b) = x from rfl, ex]
  refine Prod.ext ?_ rfl
  dsimp only; field_simp [d.pos.ne']; ring

lemma collar {z : SpaceTime} (l : 3/4 < ‖baseCoord z‖) :
    (d.definingMap z = 0 ↔ z.2.2 = d.center) ∧
      (d.definingMap z = 0 → ∀ u : SpaceTime, fderiv ℝ d.definingMap z u = u.2.2) := by
  rw [d.clear, profile_edge l.le, cubic_base]
  have k : d.scaledHeight z = -3 ↔ z.2.2.1 = d.center.1 := by
    simp [scaledHeight, sub_eq_iff_eq_add, d.pos.ne']
  refine ⟨by rw [k, Prod.ext_iff], fun m u => ?_⟩
  have s : Handle.profile =ᶠ[𝓝 (baseCoord z)] (fun _ => -18) :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds l)).mono fun _ h => profile_edge (le_of_lt h)
  rw [jet, s.fderiv_eq, fderiv_fun_const, m.1]

  refine Prod.ext ?_ rfl
  simp; ring

def heightEmbedding (y : ℝ) : TransversePlane :=
  (d.center.1 + d.eps * (y+3), d.center.2)

lemma heightEmbedding_scaledHeight {z} (m : d.definingMap z = 0) :
    z.2.2 = d.heightEmbedding (d.scaledHeight z) := by
  refine Prod.ext ?_ (d.clear.mp m).2
  unfold heightEmbedding scaledHeight; dsimp only
  field_simp [d.pos.ne']; ring

def sheetEmbedding (p : ℂ × ℝ) : SpaceTime := (p.1.re, p.1.im, d.heightEmbedding p.2)

lemma scaledHeight_sheetEmbedding (p) : d.scaledHeight (d.sheetEmbedding p) = p.2 := by
  unfold scaledHeight sheetEmbedding heightEmbedding; dsimp only
  field_simp [d.pos.ne']; ring

lemma sheetEmbedding_bij : BijOn d.sheetEmbedding handleSurface ({z | d.definingMap z = 0} ∩ closedBox) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p m
    exact ⟨d.clear.mpr ⟨by rw [scaledHeight_sheetEmbedding]; exact m.2, rfl⟩, m.1⟩
  · intro p _ q _ e
    exact Prod.ext (congrArg baseCoord e)
      (by rw [← d.scaledHeight_sheetEmbedding p, e, scaledHeight_sheetEmbedding])
  · rintro z ⟨m, h⟩
    exact ⟨(baseCoord z, d.scaledHeight z), ⟨h, (d.clear.mp m).1⟩,
        Prod.ext rfl (Prod.ext rfl (d.heightEmbedding_scaledHeight m).symm)⟩

lemma patch_info :
    IsConnected ({z | d.definingMap z = 0} ∩ closedBox) ∧
      Topology.AlexanderSpanier.HasEuler ({z | d.definingMap z = 0} ∩ closedBox : Set SpaceTime) (-1) := by
  have := isCompact_iff_compactSpace.mp handleSurface_compact
  have c : Continuous d.sheetEmbedding := by unfold sheetEmbedding heightEmbedding; fun_prop
  exact ⟨d.sheetEmbedding_bij.image_eq ▸ handleSurface_main.1.image _ c.continuousOn,
    Topology.AlexanderSpanier.hasEuler_homeomorph (Continuous.homeoOfEquivCompactToT2 (f := d.sheetEmbedding_bij.equiv _)
      ((c.comp continuous_subtype_val).subtype_mk _)) handleSurface_main.2⟩

def handleFrame (p : Boundary) : ConormalField SpaceTime := fun z =>
  p.ends.field d.center ∘L zeroSetFrame d.definingMap z

lemma supportFrame {p : Boundary} (e : MovieMap.support p.ends.field = {d.center}) (z : SpaceTime)
    (l : 3/4 < ‖baseCoord z‖) :
    d.handleFrame p z = productRegion (productRegion p.ends.field) z := by
  apply ContinuousLinearMap.ext; intro u
  change p.ends.field d.center (zeroSetFrame d.definingMap z u) = p.ends.field z.2.2 u.2.2
  by_cases m : d.definingMap z = 0
  · rw [zeroSetFrame, ite_eq_left m, (d.collar l).2 m, (d.collar l).1.mp m]
  have n : z.2.2 ∉ MovieMap.support p.ends.field := by
    rw [e]; exact mt (d.collar l).1.mpr m
  rw [zeroSetFrame, ite_eq_right m, off_support.mp n]; simp

lemma supportFrame_extendsCollars {p : Boundary} (e : MovieMap.support p.ends.field = {d.center}) :
    ExtendsCollars p.strand p.strand (d.handleFrame p) := by
  have ray_hi (b) : ∀ᶠ x in endFilter b, 3/4 < |x| := by
    refine eventually_orderedSlices.mpr ⟨3/4, by norm_num, ?_⟩
    cases b
    · intro x h
      change 3/4 < -1*x at h
      linarith [neg_le_abs x]
    · intro x h
      change 3/4 < 1*x at h
      linarith [le_abs_self x]
  constructor
  · intro b
    filter_upwards [ray_hi b] with t ht v
    rw [show endTangle p.strand p.strand b = p.strand by cases b <;> rfl]
    exact d.supportFrame e _ (ht.trans_le (Complex.abs_re_le_norm (baseCoord (t, v))))
  · intro b
    filter_upwards [ray_hi b] with x hx t v
    rw [cornerFrame, show taper p p b = p.ends.field by cases b <;> rfl]
    exact d.supportFrame e _ (hx.trans_le (Complex.abs_im_le_norm (baseCoord (t, x, v))))

lemma roll {p : Boundary} (e : MovieMap.support p.ends.field = {d.center})
    (w : MapsTo d.heightEmbedding (Icc (-3) 3) openDisk) :
    ∃ m : BasedMovie p.strand p.strand, MovieMap.support m.field = {z | d.definingMap z = 0} := by
  have m : d.center ∈ MovieMap.support p.ends.field := by rw [e]; rfl
  have r : (p.ends.field d.center).det ≠ 0 := frameEnd_inj.mpr (p.ends.ker m)

  have k := regular_zeroSetFrame d.cd d.rank
  have g : RegularField (d.handleFrame p) := fun i z =>
    local_post (k i z) (.of_forall fun _ => contDiffAt_const) r
      (.of_forall fun _ => rfl)
  have eq : MovieMap.support (d.handleFrame p) = {z | d.definingMap z = 0} := by
    ext z
    exact (comp_mark r _).trans (mark_zeroSetFrame (d.rank z))
  have wet : MapsTo (fun z => z.2.2) (MovieMap.support (d.handleFrame p)) openDisk := by
    rw [eq]
    intro z hz
    change z.2.2 ∈ openDisk
    rw [d.heightEmbedding_scaledHeight hz]
    exact w (cubic_mem (d.clear.mp hz).1)
  obtain ⟨M, h⟩ := (d.supportFrame_extendsCollars e).make g wet
  exact ⟨M, h.symm ▸ eq⟩

end Location
end Handle

lemma boundaryArity_self (A : OrientedBoundary) : boundaryCard A A = A.n := by
  open Lee.Diagram in
    exact congrArg Nat.cast ((Fintype.card_congr (endpointEquiv A.n)).trans (Fintype.card_fin _))

open Handle

lemma handle_near (p : Boundary) (l : p.boundary.n = 1)
    (U : Set TransversePlane) (o : IsOpen U) (sub : MovieMap.support p.ends.field ⊆ U) :
    ∃ m : BasedMovie p.strand p.strand,
      m.BoundaryDetermined ∧ m.degree = 2 ∧
      IsConnected (MovieMap.support m.field ∩ closedBox) ∧
      MapsTo (fun z => z.2.2) (MovieMap.support m.field) U := by
  let v := p.ends.pts ⟨0, by omega⟩
  have mv := p.ends.support_pt (⟨0, by omega⟩)
  have ev : MovieMap.support p.ends.field = {v} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr mv)
    rw [p.ends.marked]
    rintro _ ⟨i, rfl⟩
    have : i = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    subst i; rfl
  let K := Icc (-3 : ℝ) 3
  have h : ∀ᶠ e : ℝ in 𝓝 0, ∀ y ∈ K, (v.1 + e*(y+3), v.2) ∈ openDisk ∩ U := by
    refine UpperCompactAt.near_uniform isCompact_Icc fun y _ => ?_
    have c : Continuous (fun z : ℝ × ℝ => (v.1 + z.1*(z.2+3), v.2)) := by fun_prop
    exact (c.continuousAt (x := (0, y))) ((openDisk_open.inter o).mem_nhds (by
      simpa using (show v ∈ openDisk ∩ U from ⟨p.inDisk mv, sub mv⟩)))

  obtain ⟨e, w, g⟩ := (h.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  let d : Location := ⟨v, e, g⟩
  obtain ⟨m, q⟩ := d.roll ev (fun y my => (w y my).1)
  obtain ⟨k, b⟩ := d.patch_info
  rw [← q] at k b
  refine ⟨m, boundaryDetermined_meetsBoundary ?_, ?_, k, ?_⟩
  · let z : SpaceTime := (1, 1, v)
    have mz : z ∈ MovieMap.support m.field ∩ closedBox := by
      refine ⟨?_, by norm_num [closedBox, z, band]⟩
      rw [q]; apply (d.collar (z := z) ?_).1.mpr
      · rfl
      exact (show 3/4 < |(1:ℝ)| by norm_num).trans_le
        (Complex.abs_re_le_norm (baseCoord z))
    exact fun _ x => ⟨_, Subset.rfl, k.isPreconnected, x, z, mz, fun j =>
      (lt_irrefl (1 : ℝ)) j.1.2⟩
  · exact (degree_counts b).trans (by rw [boundaryArity_self, l]; norm_num)
  · rw [q]
    intro z mz
    change z.2.2 ∈ U
    rw [d.heightEmbedding_scaledHeight mz]
    exact (w _ (cubic_mem (d.clear.mp mz).1)).2

lemma handle (p : Boundary) (l : p.boundary.n = 1) :
    ∃ m : BasedMovie p.strand p.strand, m.BoundaryDetermined ∧ m.degree = 2 :=
  let ⟨m, h, e, _⟩ := handle_near p l _ isOpen_univ (subset_univ _)
  ⟨m, h, e⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators
