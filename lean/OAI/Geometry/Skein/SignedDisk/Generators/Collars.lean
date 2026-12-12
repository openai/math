import OAI.Geometry.Skein.SignedDisk.Generators.FrameTransition

/-!
Smooth cutoff functions extend movies with prescribed products along the collars of a box.
-/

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

abbrev band := Icc (-1 : ℝ) 1

abbrev basin := Ioo (-1 : ℝ) 1

def endTangle (X Y : MovieMap.BasedTangle p q) : Bool → MovieMap.BasedTangle p q
  | false => X
  | true => Y

def cornerFrame (p q : Boundary) (b : Bool) : ConormalField SpaceTime :=
  productRegion (productRegion (taper p q b))

lemma cornerFrame_regular (p q : Boundary) (b : Bool) :
    RegularField (cornerFrame p q b) := by
  cases b
  · exact p.strand.toTangle.regularFamily.productRegion
  · exact q.strand.toTangle.regularFamily.productRegion

lemma endTangle_corner (X Y : MovieMap.BasedTangle p q) (b : Bool) :
    ∀ᶠ x in endFilter b, ∀ t v k, productRegion (endTangle X Y k).field (t, x, v) =
      cornerFrame p q b (t, x, v) := by
  have h : ∀ᶠ x in endFilter b, ∀ k, IsProductAt (endTangle X Y k).field x (taper p q b) :=
    eventually_all.mpr fun k => taper_rod _ b
  filter_upwards [h] with x a t v k
  exact congrArg (fun f : Space →L[ℝ] TransversePlane => f.comp (ContinuousLinearMap.snd ℝ ℝ Space))
    (a k v)

def sideSign : ℝ → Bool := fun x => decide (0 < x)

lemma sideSign_ray (b : Bool) : ∀ᶠ x in endFilter b, sideSign x = b := by
  refine eventually_orderedSlices.mpr ⟨0, zero_lt_one, ?_⟩
  cases b
  · intro x hx; change 0 < -1 * x at hx; exact decide_eq_false (by linarith)
  · intro x hx; exact decide_eq_true (by change 0 < 1*x at hx; linarith)

def NearEnds (M : ℝ → Prop) := ∀ b, ∀ᶠ x in endFilter b, M x

lemma NearEnds.exit {M : ℝ → Prop} (h : NearEnds M)
    {x} (k : x ∉ basin) : M x :=
  on_tail h (by by_contra! a; exact k ⟨a.1, a.2⟩)

def RegularAt (s : ConormalField SpaceTime) (z : SpaceTime) :=
  ∀ i : ℝ, MovieMap.RegularAt (fun _ => s) i z

lemma locallyRegular_regular {s : ConormalField SpaceTime} (h : RegularField s) (z : SpaceTime) :
    Generators.RegularAt s z := fun i => h i z

lemma locallyRegular_congr {s u : ConormalField SpaceTime} {z : SpaceTime}
    (h : Generators.RegularAt s z) (e : s =ᶠ[𝓝 z] u) :
    Generators.RegularAt u z :=
  fun i => RegularAt.congr (h i) ((show ContinuousAt Prod.snd (i,
          z) from continuousAt_snd).eventually e)

/-- Prescribed exterior. -/
def boundaryData (X Y : MovieMap.BasedTangle p q) : ConormalField SpaceTime :=
  fun z => productRegion (endTangle X Y (sideSign z.1)).field z

lemma boundaryData_inDisk (X Y : MovieMap.BasedTangle p q) :
    MapsTo (fun z : SpaceTime => z.2.2) (MovieMap.support (boundaryData X Y)) openDisk :=
  fun z m => (endTangle X Y (sideSign z.1)).inDisk ((productRegion_holds _ z.1).mem.mp m)

variable {X Y : MovieMap.BasedTangle p q}

structure ExtendsCollars (X Y : MovieMap.BasedTangle p q) (s : ConormalField SpaceTime) : Prop where
  hor : ∀ b, ∀ᶠ t in endFilter b, ∀ w,
    s (t, w) = productRegion (endTangle X Y b).field (t, w)
  vert : ∀ b, ∀ᶠ x in endFilter b, ∀ t v,
    s (t, x, v) = cornerFrame p q b (t, x, v)

lemma boundaryData_extendsCollars (X Y : MovieMap.BasedTangle p q) :
    ExtendsCollars X Y (boundaryData X Y) where
  hor b := (sideSign_ray b).mono (by intro t e w; unfold boundaryData; rw [e])
  vert b := (endTangle_corner X Y b).mono fun _ a t v => a t v _

variable {s : ConormalField SpaceTime}

lemma ExtendsCollars.hor_locallyRegular (h : ExtendsCollars X Y s) :
    NearEnds (fun t => ∀ w, Generators.RegularAt s (t, w)) := by
  intro b
  filter_upwards [orderedSlices_regularAt (h.hor b)] with t ht w
  refine locallyRegular_congr (locallyRegular_regular
      (endTangle X Y b).toTangle.regularFamily.productRegion _) ?_
  filter_upwards [continuousAt_fst.eventually ht] with z hz using (hz z.2).symm

lemma ExtendsCollars.vert_locallyRegular (h : ExtendsCollars X Y s) :
    NearEnds (fun x => ∀ t v, Generators.RegularAt s (t, x, v)) := by
  intro b
  filter_upwards [orderedSlices_regularAt (h.vert b)] with x hx t v
  refine locallyRegular_congr (locallyRegular_regular (cornerFrame_regular p q b) _) ?_
  filter_upwards [continuousAt_snd.fst.eventually hx] with z hz using (hz z.1 z.2.2).symm

lemma ExtendsCollars.make (h : ExtendsCollars X Y s) (r : RegularField s)
    (w : MapsTo (fun z : SpaceTime => z.2.2) (MovieMap.support s) openDisk) :
    ∃ m : BasedMovie X Y, m.field = s := by
  have l (b) : ∀ᶠ t in endFilter b, IsProductAt s t (endTangle X Y b).field := h.hor _
  have i (b) : ∀ᶠ x in endFilter b, IsProductAt (transpose s) x (productRegion (taper p q b)) := by
    filter_upwards [h.vert b] with x hx
    rintro ⟨t, v⟩

    change (s (t, x, v)).comp swapTimeSpace = _
    rw [hx]
    rfl
  have west : left s = productRegion p.ends.field := (orderedSlices_here (i false)).eq
  have east : right s = productRegion q.ends.field := (orderedSlices_here (i true)).eq
  obtain ⟨K, k, d⟩ := exists_compact_superset_openDisk
  have squares : MovieFamily (fun _ : ℝ => s) :=
    ⟨⟨r, K, k, fun _ _ m => d (w m)⟩,
      ProductEnds.of_rays fun b => refine_orderedSlices (fun _ => (endTangle X Y b).field)
        ((l b).mono fun _ a _ => a),
      ProductEnds.of_rays fun b => refine_orderedSlices (fun _ => productRegion (taper p q b))
        ((i b).mono fun _ a _ => a)⟩
  exact ⟨⟨⟨s, squares, west.symm ▸ p.ends.edge.via, east.symm ▸ q.ends.edge.via,
      (orderedSlices_here (l false)).eq, (orderedSlices_here (l true)).eq⟩, west, east, w⟩, rfl⟩

structure SpanningMovie (X Y : MovieMap.BasedTangle p q) (s : ConormalField SpaceTime) : Prop where
  reg : ∀ z : SpaceTime, z.1 ∈ basin → z.2.1 ∈ basin → Generators.RegularAt s z
  inDisk : ∀ z : SpaceTime, z.1 ∈ band → z.2.1 ∈ band → z ∈ MovieMap.support s → z.2.2 ∈ openDisk
  hor : ∀ b, ∀ᶠ t in 𝓝 (endpt b),
    t ∈ band → ∀ x ∈ band, ∀ v,
      s (t, x, v) = productRegion (endTangle X Y b).field (t, x, v)

  vert : ∀ b, ∀ᶠ x in 𝓝 (endpt b),
    x ∈ band → ∀ t ∈ band, ∀ v, s (t, x, v) = cornerFrame p q b (t, x, v)

lemma ray_inside {M : ℝ → Prop} {b} (h : ∀ᶠ x in 𝓝 (endpt b), x ∈ band → M x) :
    ∀ᶠ x in endFilter b, x ∈ band → M x := by
  obtain ⟨ε, l, r⟩ := Metric.eventually_nhds_iff.mp h
  refine eventually_orderedSlices.mpr ⟨1-ε, by linarith, fun x p q => r ?_ q⟩
  obtain ⟨a, c⟩ := q
  rw [Real.dist_eq, abs_lt]
  cases b
  · change 1-ε < -1*x at p
    change -ε < x - -1 ∧ x - -1 < ε
    constructor <;> linarith
  · change 1-ε < 1*x at p
    change -ε < x - 1 ∧ x - 1 < ε
    constructor <;> linarith

def closedBox := {z : SpaceTime | z.1 ∈ band ∧ z.2.1 ∈ band}

lemma SpanningMovie.roll (h : SpanningMovie X Y s) :
    ∃ m : BasedMovie X Y, EqOn m.field s closedBox := by
  let u (z) := if z ∈ closedBox then s z else boundaryData X Y z
  have e : EqOn u s closedBox := fun _ m => ite_eq_left m
  have b : ExtendsCollars X Y u := by
    constructor <;> intro a
    · filter_upwards [ray_inside (h.hor a), (boundaryData_extendsCollars X Y).hor a] with t i j w
      dsimp only [u]
      split
      · rename_i g; exact i g.1 _ g.2 _
      exact j _

    · filter_upwards [ray_inside (h.vert a), (boundaryData_extendsCollars X Y).vert a] with x i j t
        v
      dsimp only [u]
      split
      · rename_i g; exact i g.2 _ g.1 _
      exact j _ _
  have r : RegularField u := by
    rintro i ⟨t, x, v⟩
    by_cases l : t ∈ basin
    swap
    · exact b.hor_locallyRegular.exit l _ i
    by_cases k : x ∈ basin
    swap
    · exact b.vert_locallyRegular.exit k _ _ i
    refine locallyRegular_congr (h.reg _ l k) ?_ i
    filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds l),
      continuousAt_snd.fst.eventually (isOpen_Ioo.mem_nhds k)] with z a c using
      (e (show z ∈ closedBox from ⟨Ioo_subset_Icc_self a, Ioo_subset_Icc_self c⟩)).symm
  have w : MapsTo (fun z : SpaceTime => z.2.2) (MovieMap.support u) openDisk := by
    intro z
    rw [MovieMap.mem_support]; dsimp only [u]
    split
    · rename_i g; exact h.inDisk z g.1 g.2
    exact fun t => boundaryData_inDisk X Y (show z ∈ _ from t)
  obtain ⟨m, k⟩ := b.make r w
  exact ⟨m, by rw [k]; exact e⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators

/-! The boundary sphere in box coordinates. -/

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

set_option backward.isDefEq.respectTransparency false

private abbrev toComplex := Complex.equivRealProdCLM.symm

def planarNorm (v : TransversePlane) := ‖toComplex v‖

lemma planarNorm_ct : Continuous planarNorm := toComplex.continuous.norm

lemma planarNorm_sq (v : TransversePlane) : planarNorm v ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  rw [planarNorm, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rfl

lemma mem_disk_iff_norm_lt_one {v} : v ∈ openDisk ↔ planarNorm v < 1 := by
  unfold openDisk
  rw [mem_ofPred_eq, ← planarNorm_sq]
  have : 0 ≤ planarNorm v := norm_nonneg _
  constructor <;> intro <;> nlinarith

def boxNorm (z : SpaceTime) : ℝ :=
  max |z.1| (max |z.2.1| (planarNorm z.2.2))

lemma boxNorm_ct : Continuous boxNorm :=
  continuous_fst.abs.max (continuous_snd.fst.abs.max (planarNorm_ct.comp continuous_snd.snd))

lemma boxNorm_mul (z : SpaceTime) (a : ℝ) (p : 0 ≤ a) :
    boxNorm (a • z) = a * boxNorm z := by
  simp [boxNorm, planarNorm, mul_max_of_nonneg _ _ p, abs_of_nonneg p]

lemma boxNorm_pos {z : SpaceTime} : 0 < boxNorm z ↔ z ≠ 0 := by
  rcases z with ⟨t, x, v⟩
  change _ ↔ (t, x, v) ≠ (0, 0, 0)
  simp [boxNorm, planarNorm]
  tauto

def boxBoundary : Set SpaceTime := {z | boxNorm z = 1}

lemma boxNorm_le {z : SpaceTime} :
    boxNorm z ≤ 1 ↔ z.1 ∈ band ∧ z.2.1 ∈ band ∧ planarNorm z.2.2 ≤ 1 := by
  simp [boxNorm, band, abs_le]

lemma boxNorm_lt {z : SpaceTime} :
    boxNorm z < 1 ↔ z.1 ∈ basin ∧ z.2.1 ∈ basin ∧ z.2.2 ∈ openDisk := by
  simp [boxNorm, basin, abs_lt, mem_disk_iff_norm_lt_one]

lemma on_boxBoundary {t x v} (ht : t ∈ band) (hx : x ∈ band) (hv : planarNorm v ≤ 1)
    (n : t ∉ basin ∨ x ∉ basin ∨ v ∉ openDisk) : (t, x, v) ∈ boxBoundary :=
  (boxNorm_le.mpr ⟨ht, hx, hv⟩).antisymm (not_lt.mp (fun k => by
    obtain ⟨i, j, l⟩ := boxNorm_lt.mp k
    exact n.elim (· i) (·.elim (· j) (· l))))

abbrev AmbientEuclidean := EuclideanSpace ℝ (Fin (Module.finrank ℝ SpaceTime))

def boundaryHomeo : boxBoundary ≃ₜ Metric.sphere (0 : AmbientEuclidean) 1 := by
  let L : SpaceTime ≃L[ℝ] AmbientEuclidean := toEuclidean
  have p (z : boxBoundary) : 0 < ‖L z.val‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff L L.injective).mpr
      (boxNorm_pos.mp (z.2 ▸ zero_lt_one)))
  have s (z : Metric.sphere (0 : AmbientEuclidean) 1) : ‖z.val‖ = 1 := by simp
  have g (z : Metric.sphere (0 : AmbientEuclidean) 1) : 0 < boxNorm (L.symm z.val) :=
    boxNorm_pos.mpr ((map_ne_zero_iff _ L.symm.injective).mpr
      (norm_pos_iff.mp ((s z).symm ▸ zero_lt_one)))
  refine {
    toFun := fun z => ⟨‖L z.val‖⁻¹ • L z.val, by simp [norm_smul, (p z).ne']⟩
    invFun := fun z => ⟨(boxNorm (L.symm z.val))⁻¹ • L.symm z.val, by
      change boxNorm _ = _
      rw [boxNorm_mul _ _ (inv_nonneg.mpr (g z).le), inv_mul_cancel₀ (g z).ne']⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact (((L.continuous.comp continuous_subtype_val).norm.inv₀
            (fun z => (p z).ne')).smul (L.continuous.comp continuous_subtype_val))
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact (((boxNorm_ct.comp (L.symm.continuous.comp continuous_subtype_val)).inv₀
            (fun z => (g z).ne')).smul (L.symm.continuous.comp continuous_subtype_val))
  }
  · intro z
    apply Subtype.ext
    dsimp
    rw [map_smul, L.symm_apply_apply, boxNorm_mul _ _ (inv_nonneg.mpr (p z).le),
      show boxNorm z.val = 1 from z.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ (p z).ne', one_smul]
  · intro z
    apply Subtype.ext
    dsimp
    rw [map_smul, L.apply_symm_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (g z).le), s z, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ (g z).ne', one_smul]

lemma boxBoundary_compact : IsCompact boxBoundary :=
  isCompact_iff_compactSpace.mpr boundaryHomeo.symm.compactSpace

variable (X Y : MovieMap.BasedTangle p q)

lemma boundaryData_regular (z : SpaceTime) (hz : z ∈ boxBoundary) :
    Generators.RegularAt (boundaryData X Y) z := by
  rcases z with ⟨t, x, v⟩
  by_cases ht : t ∈ basin
  swap
  · exact (boundaryData_extendsCollars X Y).hor_locallyRegular.exit ht _
  by_cases hx : x ∈ basin
  swap
  · exact (boundaryData_extendsCollars X Y).vert_locallyRegular.exit hx t v
  have hv : v ∉ openDisk := fun k => (boxNorm_lt.mpr ⟨ht, hx, k⟩).ne hz
  let f (b) := productRegion (endTangle X Y b).field
  have r b : RegularField (f b) := (endTangle X Y b).toTangle.regularFamily.productRegion
  have e : ∀ᶠ z in 𝓝 (t, x, v), ∀ b, f b z = 0 := by
    refine eventually_all.mpr fun b => ?_
    have u : (t, x, v) ∉ MovieMap.support (f b) :=
      fun k => hv ((endTangle X Y b).inDisk ((productRegion_holds _ t).mem.mp k))
    filter_upwards [(r b).closed.isOpen_compl.mem_nhds u] with z k using not_ne_iff.mp k
  exact locallyRegular_congr (locallyRegular_regular (r false) _)
    (e.mono fun z k => (k _).trans (k (sideSign _)).symm)

def endpoints (p q : Boundary) : Set Space :=
  (Prod.mk (-1)) '' MovieMap.support p.s ∪ (Prod.mk 1) '' MovieMap.support q.s

lemma endpoints_finite (p q : Boundary) : (endpoints p q).Finite := by
  unfold endpoints
  rw [p.ends.marked, q.ends.marked]
  exact ((finite_range _).image _).union ((finite_range _).image _)

def edgeTracks (p q : Boundary) : Set SpaceTime :=
  band ×ˢ endpoints p q

lemma edgeTracks_compact (p q : Boundary) : IsCompact (edgeTracks p q) :=
  isCompact_Icc.prod (endpoints_finite p q).isCompact

lemma edgeTracks_mesh : edgeTracks p q ⊆ boxBoundary ∩ MovieMap.support (boundaryData X Y) := by
  rintro ⟨t, w⟩ ⟨ht, h⟩
  rcases h with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
  · refine ⟨on_boxBoundary ht (by constructor <;> norm_num)
      (mem_disk_iff_norm_lt_one.mp (p.inDisk hv)).le (.inr (.inl (fun h => lt_irrefl _ h.1))), ?_⟩
    change boundaryData X Y (t, endpt false, v) ≠ 0
    rw [orderedSlices_here ((boundaryData_extendsCollars X Y).vert false)]
    exact (productRegion_holds _ _).mem.mpr ((productRegion_holds _ _).mem.mpr hv)
  · refine ⟨on_boxBoundary ht (by constructor <;> norm_num)
      (mem_disk_iff_norm_lt_one.mp (q.inDisk hv)).le (.inr (.inl (fun h => lt_irrefl _ h.2))), ?_⟩
    change boundaryData X Y (t, endpt true, v) ≠ 0
    rw [orderedSlices_here ((boundaryData_extendsCollars X Y).vert true)]
    exact (productRegion_holds _ _).mem.mpr ((productRegion_holds _ _).mem.mpr hv)

lemma edgeTracks_all (b : Bool) {t v} (ht : t ∈ band)
    (m : (t, endpt b, v) ∈ MovieMap.support (boundaryData X Y)) :
    (t, endpt b, v) ∈ edgeTracks p q := by
  have w : (t, endpt b, v) ∈ MovieMap.support (cornerFrame p q b) :=
    fun e => m ((orderedSlices_here ((boundaryData_extendsCollars X Y).vert b) t v).trans e)
  have n : v ∈ MovieMap.support (taper p q b) :=
    (productRegion_holds _ _).mem.mp ((productRegion_holds _ _).mem.mp w)
  refine ⟨ht, ?_⟩
  cases b
  · exact Or.inl ⟨_, n, rfl⟩
  · exact Or.inr ⟨_, n, rfl⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators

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

structure Cutoff where
  reparam : ℝ → ℝ
  smooth : ContDiff ℝ ∞ reparam
  banded : ∀ x, reparam x ∈ band
  constantNearEnds : ∀ b, ∀ᶠ x in endFilter b, reparam x = endpt b
  pos : ∀ x, reparam x ∈ basin → 0 < deriv reparam x

namespace Cutoff

def Preserves (k : Cutoff) (X : MovieMap.BasedTangle p q) :=
  ∀ x v s (w : TransversePlane),
    X.field (k.reparam x, v) (deriv k.reparam x * s, w) = X.field (x, v) (s, w) ∧
    ((k.reparam x, v) ∈ MovieMap.support X.field ↔ (x, v) ∈ MovieMap.support X.field)

private lemma clamp {a : ℝ} (p : 0 < a) (l : a < 1) :
    ∃ k : Cutoff, ∀ x, (k.reparam x = x ∧ deriv k.reparam x = 1) ∨
      (a ≤ x ∧ a ≤ k.reparam x) ∨ (x ≤ -a ∧ k.reparam x ≤ -a) := by
  obtain ⟨b, h, t⟩ := exists_between l
  let g (x) := Real.smoothTransition ((x-a)/(b-a))
  have d : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have m : Monotone g :=
    fun _ _ e => Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have n x : 0 ≤ g x := Real.smoothTransition.nonneg _
  have u x : g x ≤ 1 := Real.smoothTransition.le_one _
  have z x (i : x ≤ a) : g x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have o x (i : b ≤ x) : g x = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).mpr (by linarith))
  let f (x) := x + g x * (1-x) - g (-x)*(1+x)
  have odd x : f (-x) = -f x := by dsimp [f]; rw [neg_neg]; ring
  have center x (i : -a < x) (j : x < a) : f x = x ∧ deriv f x = 1 := by
    have e : f =ᶠ[𝓝 x] id := by
      filter_upwards [lt_mem_nhds i, gt_mem_nhds j] with y hy ky
      simp [f, z y ky.le, z (-y) (by linarith)]
    exact ⟨e.eq_of_nhds, by rw [e.deriv_eq, deriv_id]⟩
  have high x (i : b ≤ x) : f x = 1 := by
    dsimp [f]
    rw [o x i, z _ (by linarith)]; ring

  have low x (i : x ≤ -b) : f x = -1 := by
    have e := high (-x) (by linarith); rw [odd] at e; linarith
  have le x (i : a ≤ x) : a ≤ f x ∧ f x ≤ 1 := by
    rcases le_total b x with j|j
    · rw [high _ j]; exact ⟨l.le, le_rfl⟩
    dsimp [f]
    rw [z (-x) (by linarith)]
    constructor <;> nlinarith [n x, u x]
  have ge x (i : x ≤ -a) : -1 ≤ f x ∧ f x ≤ -a := by
    have e := le (-x) (by linarith); rw [odd] at e
    constructor <;> linarith
  refine ⟨⟨f, by unfold f; fun_prop, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    rcases le_or_gt x (-a) with i|i
    · exact ⟨(ge x i).1, (ge x i).2.trans (by linarith)⟩
    rcases le_or_gt a x with j|j
    · exact ⟨(by linarith : (-1 : ℝ) ≤ a).trans (le x j).1, (le x j).2⟩
    rw [(center x i j).1]
    exact ⟨by linarith, by linarith⟩
  · intro s
    refine eventually_orderedSlices.mpr ⟨b, t, ?_⟩
    cases s
    · exact fun x i => low x (by change b < -1 * x at i; linarith)
    · exact fun x i => high x (by change b < 1 * x at i; linarith)
  · rintro x ⟨i, j⟩
    have e : x < b := not_le.mp (fun r => j.ne (high x r))
    have k : -b < x := not_le.mp (fun r => i.ne' (low x r))
    have v : g x + g (-x) < 1 := by
      dsimp [f] at i j
      rcases le_total 0 x with r|r
      · rw [z (-x) (by linarith)] at j ⊢
        by_contra! q; nlinarith
      · rw [z x (by linarith)] at i ⊢
        by_contra! q; nlinarith
    have dd y := (d.differentiable (by simp) y).hasDerivAt
    have id := hasDerivAt_id' x
    have law : deriv f x = _ :=
      ((id.add ((dd x).mul (id.const_sub 1))).sub
        (((dd (-x)).comp x id.neg).mul (id.const_add 1))).deriv
    rw [law]
    dsimp
    nlinarith [mul_nonneg (m.deriv_nonneg (x := x)) (show 0 ≤ 1-x by linarith),
      mul_nonneg (m.deriv_nonneg (x:=-x)) (show 0 ≤ 1+x by linarith)]
  · intro x
    rcases le_or_gt x (-a) with i|i
    · exact .inr (.inr ⟨i, (ge x i).2⟩)
    rcases le_or_gt a x with j|j
    · exact .inr (.inl ⟨j, (le x j).1⟩)
    exact .inl (center x i j)

lemma still (X Y : MovieMap.BasedTangle p q) :
    ∃ k : Cutoff, ∀ b, k.Preserves (endTangle X Y b) := by
  have h (w) : ∀ᶠ x in endFilter w, ∀ b, IsProductAt (endTangle X Y b).field x (taper p q w) :=
    eventually_all.mpr fun _ => taper_rod _ _
  obtain ⟨l, a, i⟩ := eventually_orderedSlices.mp (h true)
  obtain ⟨r, d, j⟩ := eventually_orderedSlices.mp (h false)
  obtain ⟨c, u, t⟩ := exists_between (max_lt (max_lt a d) zero_lt_one)
  simp only [max_lt_iff] at u
  obtain ⟨k, s⟩ := clamp u.2 t
  refine ⟨k, fun b x v y w => ?_⟩
  rcases s x with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · rw [f, e, one_mul]; exact ⟨rfl, Iff.rfl⟩
  · have m z (g : c ≤ z) := i z (by change l < 1 * z; linarith) b
    exact ⟨by rw [(m _ f).apply,(m _ e).apply],
      (m _ f).mem.trans (m _ e).mem.symm⟩
  · have m z (g : z ≤ -c) := j z (by change r < -1 * z; linarith) b
    exact ⟨by rw [(m _ f).apply,(m _ e).apply],
      (m _ f).mem.trans (m _ e).mem.symm⟩

def warp (k : Cutoff) (z : SpaceTime) : SpaceTime := (k.reparam z.1, k.reparam z.2.1, z.2.2)

lemma warp_cd (k : Cutoff) : ContDiff ℝ ∞ k.warp :=
  (k.smooth.comp contDiff_fst).prodMk ((k.smooth.comp contDiff_snd.fst).prodMk contDiff_snd.snd)

lemma warp_d (k : Cutoff) (t x v a b w) :
    fderiv ℝ k.warp (t, x, v) (a, b, w) = (deriv k.reparam t * a, deriv k.reparam x * b, w) := by
  have d y := (k.smooth.differentiable (by simp) y).hasDerivAt.hasFDerivAt
  have i := hasFDerivAt_id (𝕜 := ℝ) ((t, x, v) : SpaceTime)
  have e : HasFDerivAt k.warp _ (t, x, v) :=
    ((d t).comp _ i.fst).prodMk (((d x).comp _ i.snd.fst).prodMk i.snd.snd)
  rw [e.fderiv]
  simp [mul_comm]

lemma warp_surj (k : Cutoff) {t x v} (u : k.reparam t ∈ basin) (b : k.reparam x ∈ basin) :
    Surjective (fderiv ℝ k.warp (t, x, v)) := by
  rintro ⟨a, s, w⟩
  exact ⟨(a / deriv k.reparam t, s / deriv k.reparam x, w), by
    rw [warp_d, mul_div_cancel₀ _ (k.pos t u).ne', mul_div_cancel₀ _ (k.pos x b).ne']⟩

end Cutoff

end

end OAI.Geometry.Skein.SignedDisk.Generators
