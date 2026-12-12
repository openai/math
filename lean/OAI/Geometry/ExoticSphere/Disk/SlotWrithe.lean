import OAI.Geometry.ExoticSphere.Disk.ClosedTwist
import OAI.Geometry.ExoticSphere.Disk.CrossingIndex

/-!
Using a common lift on the top of the barrel, we compute the crossing contributions separately in
each slot.
-/

/-! `LocalLift` in a round barrel, including common roof lift. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Writhe
open Set Function Filter _root_.Topology Skein.FramedCurve
open Manifold.Gluing Skein Skein.TangleCategory Skein.FramedFamily
open Manifold.Cutting
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Diagram Barrel

namespace BarrelChart

abbrev baseSquare : Set Base := Icc (-1) 1 ×ˢ Icc (-1) 1

def height (r : ℝ) := Real.sqrt (1-r^2)

def upperFace (b : Base) : Solid := (b, height b.2)

def verticalDistance (x : Solid) := height x.1.2 - x.2

def verticalSegment (z : Solid × ℝ) : Solid := (z.1.1, z.1.2 + z.2 * verticalDistance z.1)

lemma upperFace_continuousOn : Continuous upperFace := by unfold upperFace height; fun_prop

lemma norm_normalCoords_sq (x : Solid) : ‖normalCoords x‖ ^ 2 = x.1.2^2 + x.2^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [normalCoords, zip2_fst, zip2_snd]

lemma height_sq {r} (m : r ∈ Icc (-1) 1) : height r ^ 2 = 1-r^2 :=
  Real.sq_sqrt (by nlinarith [m.1, m.2])

variable {x y : Solid}

lemma projects (m : x ∈ barrel) : x.1 ∈ baseSquare := by
  refine ⟨abs_le.mp m.1, ?_⟩
  have k := pow_le_pow_left₀ (norm_nonneg _) m.2 2
  rw [norm_normalCoords_sq] at k
  constructor <;> nlinarith [sq_nonneg x.2]

lemma upperFace_height {b} (m : b ∈ baseSquare) : ‖normalCoords (upperFace b)‖ = 1 := by
  have k := norm_normalCoords_sq (upperFace b)
  dsimp only [upperFace] at k ⊢
  rw [height_sq m.2] at k
  nlinarith [norm_nonneg (normalCoords (b, height b.2))]

lemma upperFace_rim {b} (m : b ∈ baseSquare) : upperFace b ∈ rim :=
  ⟨⟨abs_le.mpr m.1, (upperFace_height m).le⟩,
    fun e => (upperFace_height m).not_lt e.2⟩

lemma heights (m : x ∈ barrel) :
    -height x.1.2 ≤ x.2 ∧ x.2 ≤ height x.1.2 := by
  have k := pow_le_pow_left₀ (norm_nonneg _) m.2 2
  rw [norm_normalCoords_sq] at k
  have p : 0 ≤ height x.1.2 := Real.sqrt_nonneg _
  constructor <;> nlinarith [height_sq (projects m).2]

lemma verticalSegment_ok (m : x ∈ barrel) {t} (mt : t ∈ seg) :
    verticalSegment (x, t) ∈ barrel := by
  refine ⟨m.1, ?_⟩
  have h := heights m
  have e :
      -height x.1.2 ≤ (verticalSegment (x, t)).2 ∧ (verticalSegment (x, t)).2 ≤ height x.1.2 := by
    dsimp only [verticalSegment, verticalDistance]
    constructor <;> nlinarith [mt.1, mt.2]
  suffices ‖normalCoords (verticalSegment (x,t))‖^2 ≤ 1 by nlinarith
  rw [norm_normalCoords_sq]
  change x.1.2 ^ 2 + _ ≤ _
  nlinarith [height_sq (projects m).2]

lemma verticalDistance_pos (m : x ∈ bore) : 0 < verticalDistance x := by
  have p := bore_subset m
  refine sub_pos.mpr ((heights p).2.lt_of_ne fun e => ?_)
  apply (upperFace_rim (projects p)).2
  simpa [show upperFace x.1 = x from Prod.ext rfl e.symm]

lemma verticalSegment_base (x) : verticalSegment (x, 0) = x := by simp [verticalSegment]

lemma verticalSegment_tip (x) : verticalSegment (x, 1) = upperFace x.1 := by
  simp [verticalSegment, verticalDistance, upperFace]

lemma verticalSegment_hit (m : x ∈ bore) (n : y ∈ bore) (e : x.1 = y.1) (lt : x.2 < y.2) :
    ∃ t ∈ Ioo (0 : ℝ) 1, verticalSegment (x, t) = y := by
  have p := verticalDistance_pos m
  have q := verticalDistance_pos n
  refine ⟨(y.2-x.2)/verticalDistance x,
    ⟨div_pos (sub_pos.mpr lt) p, (div_lt_one p).mpr ?_⟩, Prod.ext e ?_⟩
  · unfold verticalDistance at *
    rw [e]
    linarith
  · dsimp only [verticalSegment]
    rw [div_mul_cancel₀ _ p.ne']
    ring

lemma verticalSegment_unique (m : x ∈ bore) : Injective (fun t => verticalSegment (x, t)) :=
  fun _ _ e => mul_right_cancel₀ (verticalDistance_pos m).ne'
    (add_left_cancel (congrArg Prod.snd e))

lemma verticalSegment_lt (m : x ∈ bore) {t} (p : 0 < t) : x.2 < (verticalSegment (x, t)).2 :=
  lt_add_of_pos_right _ (mul_pos p (verticalDistance_pos m))

lemma height_smoothAt (m : x ∈ bore) : SmoothAt R R height x.1.2 := by
  have p : 0 < 1 - x.1.2 ^ 2 := by
    have k := norm_normalCoords_sq x
    nlinarith [m.2, norm_nonneg (normalCoords x), sq_nonneg x.2]
  rw [smoothAt_self_iff]
  have ct : Continuous (fun r : ℝ => 1-r^2) := by fun_prop
  filter_upwards [ct.continuousAt.eventually (lt_mem_nhds p)] with r hr
  change 0 < 1-r^2 at hr
  unfold height
  exact ContDiffAt.sqrt (by fun_prop) hr.ne'

lemma verticalSegment_smoothAt (m : x ∈ bore) (t) :
    SmoothAt (ambientSpace.prod R) ambientSpace verticalSegment (x, t) :=
  have a : SmoothAt (ambientSpace.prod R) R
      (height ∘ fun z => z.1.1.2) (x, t) :=
    SmoothAt.comp (B := R) (height_smoothAt m) smoothAt_fst.fst.snd
  smoothAt_fst.fst.pair (smoothAt_fst.snd.add (smoothAt_snd.mul (a.sub smoothAt_fst.snd)))

lemma verticalSegment_shear (m : x ∈ bore) (t) (v : Solid) (w : ℝ) :
    ∃ r : ℝ, derivAt (ambientSpace.prod R) ambientSpace verticalSegment (x, t) (v, w) = v +
      r • Diagram.vertical := by
  let k : Solid := derivAt (ambientSpace.prod R) ambientSpace verticalSegment (x, t) (v, w)
  have eq : k.1 = v.1 := by
    have d := smoothAt_fst.d_comp (verticalSegment_smoothAt m t)
    change derivAt (ambientSpace.prod R) floorPlane (Prod.fst ∘ Prod.fst) _ = _ at d
    rw [smoothAt_fst.d_comp smoothAt_fst, d_fst, d_fst, d_fst] at d
    exact DFunLike.congr_fun d.symm (v, w)
  let r := (k.2 : ℝ) - v.2
  refine ⟨r, Prod.ext ?_ ?_⟩
  · change k.1 = v.1 + r • (0 : Base)
    rw [eq, smul_zero, add_zero]
  · change k.2 = v.2 + r * (1 : ℝ)
    simp [r]

lemma verticalSegment_slice (x : Solid) (t : ℝ) :
    derivAt R ambientSpace (fun r => verticalSegment (x, r)) t (1 : ℝ) =
      verticalDistance x • Diagram.vertical := by
  let F := fun r : ℝ => x.2 + r * verticalDistance x
  have c : SmoothAt R R F t :=
    (smoothAt_const _).add (smoothAt_id.mul (smoothAt_const _))
  have d : HasDerivAt F (verticalDistance x) t := by
    simpa only [one_mul] using!
      (((hasDerivAt_id' t).mul_const (verticalDistance x)).const_add x.2)
  erw [(smoothAt_const (B := floorPlane) x.1).d_pair c, d_const, d_self,
    d.hasFDerivAt.fderiv]
  exact Prod.ext (show verticalDistance x • (0 : Base) = 0 from smul_zero _).symm
    (mul_comm (1 : ℝ) (verticalDistance x))

lemma verticalSegment_up (m : x ∈ bore) (t) :
    derivAt (ambientSpace.prod R) ambientSpace verticalSegment (x, t) (0, (1 : ℝ)) =
      verticalDistance x • Diagram.vertical := by
  have e := DFunLike.congr_fun ((verticalSegment_smoothAt m t).d_comp smoothAt_slice) (1 : ℝ)
  erw [ContinuousLinearMap.comp_apply, d_slice_apply] at e
  exact e.symm.trans (verticalSegment_slice ..)

variable {X : Manifold.Collars.OrientedManifold 3} (c : Chart X.orientation)
  {m : ColoredLink X.toOpenManifold} {u : X.X → Circle}

def coords : X.X → Solid := invFunOn c.f barrel

lemma coords_eq (a : x ∈ barrel) : coords c (c.f x) = x :=
  c.inj.leftInvOn_invFunOn a

lemma coords_smoothAt (a : x ∈ bore) :
    SmoothAt X.toOpenManifold ambientSpace (coords c) (c.f x) := by
  let h := c.regular (bore_subset a)
  apply h.localDiffeoAt_inv.smoothAt.congr
  filter_upwards [h.tendsto_inv.eventually (open_bore.mem_nhds a), h.right]
    with z m e
  exact (coords_eq c (bore_subset m)).symm.trans (congrArg _ e)

abbrev pulledFrame (m : ColoredLink X.toOpenManifold) := c.read (combinedFrame m)

lemma mem (a : x ∈ barrel) : x ∈ TangleCategory.support (pulledFrame c m) ↔ c.f x ∈ m.s := by
  rw [← flag_s]
  exact (c.regular a).supp_iff

abbrev localSupport (m : ColoredLink X.toOpenManifold) : Set X.X := m.s ∩ c.slot

def verticalPath (p : X.X × ℝ) :=
  c.f (verticalSegment (coords c p.1, p.2))

lemma verticalPath_eq (a : x ∈ barrel) (t) :
    verticalPath c (c.f x, t) = c.f (verticalSegment (x, t)) := by
  simp only [verticalPath, coords_eq c a]

lemma verticalPath_smoothAt (a : x ∈ bore) {t} (mt : t ∈ seg) :
    SmoothAt (X.toOpenManifold.prod R) X.toOpenManifold (verticalPath c) (c.f x, t) := by
  let g := fun p : X.X × ℝ => (coords c p.1, p.2)
  have s : SmoothAt (X.toOpenManifold.prod R) (ambientSpace.prod R) g (c.f x, t) :=
    ((coords_smoothAt c a).comp smoothAt_fst).pair smoothAt_snd
  have gx : g (c.f x, t) = (x, t) := Prod.ext (coords_eq c (bore_subset a)) rfl
  exact ((c.regular (gx.symm ▸ verticalSegment_ok (bore_subset a) mt)).smoothAt.comp
    (show SmoothAt (ambientSpace.prod R) ambientSpace verticalSegment (g (c.f x, t)) from gx.symm ▸ verticalSegment_smoothAt a t)).comp s

lemma verticalPath_vector (a : x ∈ bore) :
    vector m (verticalPath c) (c.f x) = verticalDistance x • pulledFrame c m x vertical := by
  have p := bore_subset a
  have j := (verticalPath_smoothAt c a seg_zero).d_comp smoothAt_slice
  have d := DFunLike.congr_fun j (1 : ℝ)
  erw [ContinuousLinearMap.comp_apply, d_slice_apply] at d
  have sx : SmoothAt R ambientSpace (verticalSegment ∘ Prod.mk x) 0 :=
    (verticalSegment_smoothAt a _).comp smoothAt_slice
  have eq : verticalPath c ∘ Prod.mk (c.f x) = c.f ∘ (verticalSegment ∘ Prod.mk x) :=
    funext (verticalPath_eq c p)
  have q := verticalSegment_ok p seg_zero
  have w : SmoothAt ambientSpace X.toOpenManifold c.f ((verticalSegment ∘ Prod.mk x) 0) :=
    (c.regular q).smoothAt
  rw [vector, ← d, eq, w.d_comp sx]
  erw [ContinuousLinearMap.comp_apply, verticalSegment_slice, map_smul, map_smul,
    comp_apply, verticalSegment_base]
  rfl

lemma verticalSegment_below (a : x ∈ bore) (b : c.f x ∈ m.s)
    {t} (mt : t ∈ seg) (pt : 0 < t) (h : verticalPath c (c.f x, t) ∈ m.s) :
    Below (pulledFrame c m) x (verticalSegment (x, t)) := by
  have p := bore_subset a
  rw [verticalPath_eq c p] at h
  have q := verticalSegment_ok p mt
  exact ⟨p, (mem c p).mpr b, q, (mem c q).mpr h, rfl, verticalSegment_lt a pt⟩

/-- Shared real lift on the roof. -/
structure TopLift (u : X.X → Circle) (L : X.X → ℝ) : Prop where
  continuousOn : ContinuousOn L c.slot
  agreesAtTop (x : X.X) : x ∈ c.slot → spin (L x) = u (verticalPath c (x, 1))

lemma topLift_exists (h : Phase m u) (f : TransverseBoundary (pulledFrame c m)) :
    ∃ L, TopLift c u L := by
  have ct : ContinuousOn (u ∘ (c.f ∘ upperFace)) baseSquare := by
    intro b mb
    have k := upperFace_rim mb
    have off : c.f (upperFace b) ∉ m.s := fun e =>
      (upperFace_height mb).not_lt (f _ k ((mem c k.1).mpr e)).1
    exact ((h.off off).comp (f := c.f ∘ upperFace) ((c.regular k.1).smoothAt.continuous.comp
      upperFace_continuousOn.continuousAt)).continuousWithinAt
  obtain ⟨A, s, v⟩ := lift_convex ((convex_Icc _ _).prod (convex_Icc _ _)) ct
  refine ⟨A ∘ (Prod.fst ∘ coords c), ?_, ?_⟩
  · apply s.comp
    · rintro _ ⟨x, a, rfl⟩
      exact (coords_smoothAt c a).continuous.fst.continuousWithinAt
    · rintro _ ⟨x, a, rfl⟩
      rw [comp_apply, coords_eq c (bore_subset a)]
      exact projects (bore_subset a)
  · rintro _ ⟨x, a, rfl⟩
    have b := bore_subset a
    rw [verticalPath_eq c b, verticalSegment_tip, comp_apply, comp_apply, coords_eq c b]
    exact v (projects b)

variable {c} {L : X.X → ℝ}

lemma TopLift.transfer {v} (h : TopLift c u L) (e : u =ᶠ[𝓝ˢ c.slotᶜ] v) :
    TopLift c v L := by
  refine ⟨h.continuousOn, fun z mz => (h.agreesAtTop _ mz).trans (subset_of_mem_nhdsSet e ?_)⟩
  obtain ⟨x, a, rfl⟩ := mz
  have p := bore_subset a
  rw [verticalPath_eq c p, verticalSegment_tip]
  have r := upperFace_rim (projects p)
  exact (c.mem_slot r.1).not.mpr r.2

lemma TopLift.localLift (h : TopLift c u L) (l : Phase m u)
    (nz : ∀ x ∈ bore, x ∈ TangleCategory.support (pulledFrame c m) → pulledFrame c m x Diagram.vertical ≠ 0) :
    LocalLift m u (localSupport c m) (verticalPath c) L := by
  refine ⟨l, inter_subset_left, ?_, ?_, ?_, ?_, h.continuousOn.mono inter_subset_right,
    fun _ b => h.agreesAtTop _ b.2⟩
  · exact fun _ b => inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (c.open_slot.mem_nhds b.2))
  · rintro _ ⟨_, x, a, rfl⟩ _ mt
    exact verticalPath_smoothAt c a mt
  · rintro _ ⟨_, x, a, rfl⟩
    rw [verticalPath_eq c (bore_subset a), verticalSegment_base]
  · rintro _ ⟨b, x, a, rfl⟩
    rw [verticalPath_vector c a]
    exact smul_ne_zero (verticalDistance_pos a).ne' (nz x a ((mem c (bore_subset a)).mpr b))

end BarrelChart
end Disk.Writhe

end

end OAI.Geometry.ExoticSphere

/-! ## Excision on a slot -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Writhe
open Set Function Filter _root_.Topology Skein.FramedCurve
open Manifold.Gluing Skein Skein.TangleCategory Skein.FramedFamily
open Manifold.Cutting
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Diagram Barrel

namespace BarrelChart
variable {X : Manifold.Collars.OrientedManifold 3} {c : Chart X.orientation}
  {m n : ColoredLink X.toOpenManifold}
  {u v : X.X → Circle} {L : X.X → ℝ} {a b : ℤ}

abbrev axisCoord (c : Chart X.orientation) := Barrel.axisCoord ∘ coords c

lemma axisCoord_band {x} (m : x ∈ c.slot) : BarrelChart.axisCoord c x ∈ Band := by
  obtain ⟨y, s, rfl⟩ := m
  rw [BarrelChart.axisCoord, comp_apply, coords_eq c (bore_subset s)]
  exact abs_lt.mp s.1

lemma axisCoord_continuousOn (c : Chart X.orientation) :
    ContinuousOn (BarrelChart.axisCoord c) c.slot := by
  rintro _ ⟨x, s, rfl⟩
  exact (continuous_axisCoord.continuousAt.comp (coords_smoothAt c s).continuous).continuousWithinAt

lemma avoid (f : TransverseBoundary (pulledFrame c m)) {K} (k : IsClosed K) (s : K ⊆ Band) :
    ∀ᶠ x in 𝓝ˢ c.slotᶜ, x ∈ localSupport c m → BarrelChart.axisCoord c x ∉ K := by
  let A := c.f '' (barrel ∩ Barrel.axisCoord ⁻¹' K)
  have cl : IsClosed A :=
    ((compact_barrel.inter_right (k.preimage continuous_axisCoord)).image_of_continuousOn
      (fun x hx => (c.regular hx.1).smoothAt.continuous.continuousWithinAt)).isClosed
  have ms : IsClosed m.s := flag_s m ▸ (flag_tidy m).compact.isClosed
  have sub : A ∩ m.s ⊆ c.slot := by
    rintro _ ⟨⟨x, ⟨a, r⟩, rfl⟩, b⟩
    rw [c.mem_slot a]
    by_contra e
    exact e ⟨abs_lt.mpr (s r), (f _ ⟨a, e⟩ ((mem c a).mpr b)).1⟩
  filter_upwards [(cl.inter ms).isOpen_compl.mem_nhdsSet.mpr (compl_subset_compl.mpr sub)]
    with y z
  rintro ⟨b, x, a, rfl⟩ r
  rw [BarrelChart.axisCoord, comp_apply, coords_eq c (bore_subset a)] at r
  exact z ⟨⟨_, ⟨bore_subset a, r⟩, rfl⟩, b⟩

lemma edge (f : TransverseBoundary (pulledFrame c m)) {P : ℝ → Prop}
    (l : ∀ᶠ x in 𝓝 (-1 : ℝ), P x) (r : ∀ᶠ x in 𝓝 (1 : ℝ), P x) :
    ∀ᶠ x in 𝓝ˢ c.slotᶜ, x ∈ localSupport c m → P (BarrelChart.axisCoord c x) := by
  let U := interior {x | P x}
  have s : Icc (-1 : ℝ) 1 \ U ⊆ Band := fun x h =>
    ⟨h.1.1.lt_of_ne (fun e => h.2 (e ▸ mem_interior_iff_mem_nhds.mpr l)),
     h.1.2.lt_of_ne (fun e => h.2 (e.symm ▸ mem_interior_iff_mem_nhds.mpr r))⟩
  filter_upwards [avoid f (isClosed_Icc.sdiff isOpen_interior) s] with x hx m
  exact interior_subset (show _ ∈ U from not_not.mp fun e =>
    hx m ⟨Ioo_subset_Icc_self (axisCoord_band m.2), e⟩)

lemma same_verticalPath (f : TransverseBoundary (pulledFrame c m)) (e : u =ᶠ[𝓝ˢ c.slotᶜ] v) :
    ∀ᶠ x in 𝓝ˢ c.slotᶜ, x ∈ localSupport c m →
      ∀ t ∈ seg, u (verticalPath c (x, t)) = v (verticalPath c (x, t)) := by
  let U := interior {x | u x = v x}
  have s : Uᶜ ⊆ c.slot := compl_subset_comm.mp fun _ mx =>
    mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet mx e)
  have k : IsCompact Uᶜ := c.compact_area.of_isClosed_subset
    isOpen_interior.isClosed_compl (s.trans c.subset_area)
  have sub : BarrelChart.axisCoord c '' Uᶜ ⊆ Band :=
    image_subset_iff.mpr fun _ mx => axisCoord_band (s mx)
  filter_upwards [avoid f (k.image_of_continuousOn
    ((axisCoord_continuousOn c).mono s)).isClosed sub] with y hy my t mt
  have p : BarrelChart.axisCoord c (verticalPath c (y, t)) = BarrelChart.axisCoord c y := by
    obtain ⟨_, x, a, rfl⟩ := my
    have q := bore_subset a
    rw [verticalPath_eq c q, BarrelChart.axisCoord, comp_apply, comp_apply,
      coords_eq c q, coords_eq c (verticalSegment_ok q mt)]
    rfl
  have h : verticalPath c (y, t) ∈ U := not_not.mp fun z => hy my ⟨_, z, p⟩
  exact show _ ∈ {x | u x = v x} from interior_subset h

lemma phaseChange_eqOn {f g} (e : EqOn f g seg) : phaseChange f = phaseChange g := by
  by_cases c : ContinuousOn f seg
  · exact phaseChange_congr c e
  rw [phaseChange, dite_eq_right (fun h => c h.choose_spec.continuous),
    phaseChange, dite_eq_right (fun h => c (h.choose_spec.continuous.congr e))]

abbrev orientedSupport (m : ColoredLink X.toOpenManifold) :=
  orientedCurve X.orientation (combinedFrame m)

lemma orientedSupport_s (m : ColoredLink X.toOpenManifold) : (orientedSupport m).s = m.s := flag_s m

def localLift (c : Chart X.orientation) (m : ColoredLink X.toOpenManifold) (u : X.X → Circle)
    (L : X.X → ℝ) :=
  field m u (verticalPath c) L (frameAngle m (verticalPath c))

/-- `CrossingCount` for one side of a barrel replacement. -/
def CrossingCount (c : Chart X.orientation) (m : ColoredLink X.toOpenManifold) (u : X.X → Circle)
    (L : X.X → ℝ) (a : ℤ) : Prop :=
  ∃ (P : X.X → ℝ) (F : Set X.X), F.Finite ∧ F ⊆ c.slot ∧
    (∀ x ∈ localSupport c m, HasSideLimits (orientedSupport m) (weightedPhase m u) P x) ∧
    (∀ U, F ⊆ U → U ⊆ c.slot →
      a = ∑ᶠ x ∈ (orientedSupport m).s ∩ U, jump (orientedSupport m) P x) ∧
    (∀ᶠ x in 𝓝ˢ c.slotᶜ, x ∈ localSupport c m → P x = localLift c m u L x)

private lemma finsum_mem_subset {s t : Set X.X} (i : s ⊆ t)
    {w : X.X → ℤ} (z : ∀ x ∈ t \ s, w x = 0) :
    (∑ᶠ x ∈ s, w x) = ∑ᶠ x ∈ t, w x := by
  rw [finsum_mem_def, finsum_mem_def]
  congr 1
  funext x
  by_cases hx : x ∈ s
  · simp [hx, i hx]
  by_cases ht : x ∈ t
  · simp [hx, ht, z x ⟨ht, hx⟩]
  simp [hx, ht]

lemma crossingCount_of (B : X.X → ℝ) (s : Finset Solid) (d : Solid → ℤ)
    (inside : ∀ x ∈ s, x ∈ bore ∧ c.f x ∈ m.s)
    (on_s : ∀ x ∈ s, LocalIndexAt m u (field m u (verticalPath c) L B) (c.f x) (d x))
    (off_s : ∀ x ∈ bore, c.f x ∈ m.s → x ∉ s →
      LocalIndexAt m u (field m u (verticalPath c) L B) (c.f x) 0)
    (bd : ∀ᶠ x in 𝓝ˢ c.slotᶜ, x ∈ localSupport c m → B x = frameAngle m (verticalPath c) x)
    (sum : a = ∑ x ∈ s, d x) :
    CrossingCount c m u L a := by
  have sub : (s : Set Solid) ⊆ bore := fun x h => (inside x h).1
  refine ⟨field m u (verticalPath c) L B, c.f '' s, s.finite_toSet.image _,
    image_mono sub, ?_, ?_, ?_⟩
  · rintro _ ⟨b, x, p, rfl⟩
    by_cases h : x ∈ s
    · exact (on_s x h).1
    · exact (off_s x p b h).1
  · intro U lo hi
    rw [sum, orientedSupport_s]
    have s' : c.f '' s ⊆ m.s ∩ U :=
      subset_inter (image_subset_iff.mpr fun x h => (inside x h).2) lo
    rw [← finsum_mem_subset s', finsum_mem_image (c.inj.mono (sub.trans bore_subset)),
      finsum_mem_coe_finset]
    · exact Finset.sum_congr rfl (fun x h => (on_s x h).2.symm)
    · rintro z ⟨⟨b, w⟩, o⟩
      obtain ⟨x, p, rfl⟩ := hi w
      exact (off_s x p b (fun e => o ⟨_, e, rfl⟩)).2
  · filter_upwards [bd] with x h mx
    simp only [localLift, field, h mx]

lemma agrees_outside (out : Outside c.slot m n) (f : TransverseBoundary (pulledFrame c n))
    (e : u =ᶠ[𝓝ˢ c.slotᶜ] v) (L) :
    ∀ᶠ x in 𝓝ˢ c.slotᶜ,
      combinedFrame m x = combinedFrame n x ∧ weightedPhase m u x = weightedPhase n v x ∧
      (x ∈ localSupport c n → localLift c m u L x = localLift c n v L x) := by
  filter_upwards [out.1, out.2, e, same_verticalPath f e] with x b r a q
  have fg : combinedFrame m x = combinedFrame n x := congrArg₂ (· + ·) b r
  have gr : weight m x = weight n x := by
    simp [weight, TangleCategory.support]
    erw [r]
  refine ⟨fg, by rw [weightedPhase, weightedPhase, a, gr], fun mx => ?_⟩
  have vx : vector m (verticalPath c) x = vector n (verticalPath c) x := by
    rw [vector, vector, fg]
  have rx : pathLift m u (verticalPath c) x = pathLift n v (verticalPath c) x :=
    phaseChange_eqOn fun t mt => by simp only [pathPhase,a,vx,gr,q mx t mt]
  simp only [localLift, field, frameAngle, rx, gr, vx]

lemma glue (S : RedCorrectionInvariant) (out : Outside c.slot m n)
    (f : TransverseBoundary (pulledFrame c n))
    (p : Phase m u) (q : Phase n v) (e : u =ᶠ[𝓝ˢ c.slotᶜ] v)
    (r : CrossingCount c m u L a) (s : CrossingCount c n v L b) :
    writhe X m - a = writhe X n - b := by
  obtain ⟨P, F, ff, fs, pa, sa, r⟩ := r
  obtain ⟨Q, G, gg, gs, pb, sb, s⟩ := s
  let same := fun x =>
    combinedFrame m x = combinedFrame n x ∧ weightedPhase m u x = weightedPhase n v x ∧
      (x ∈ localSupport c n → P x = Q x)
  have h : ∀ᶠ x in 𝓝ˢ c.slotᶜ, same x := by
    filter_upwards [agrees_outside out f e L, r, s] with x hx ep eq
    refine ⟨hx.1, hx.2.1, fun m => (ep ⟨?_, m.2⟩).trans
      ((hx.2.2 m).trans (eq m).symm)⟩
    have k : x ∈ TangleCategory.support (combinedFrame n) := (flag_s n).symm ▸ m.1
    rw [← flag_s]
    exact fun z => k (hx.1.symm.trans z)
  let bad := (interior {x | same x})ᶜ
  let U := bad ∪ (F ∪ G)
  have cl : IsClosed U :=
    isOpen_interior.isClosed_compl.union (ff.isClosed.union gg.isClosed)
  have sub : U ⊆ c.slot := union_subset
    (compl_subset_comm.mp fun _ mx =>
      mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet mx h))
    (union_subset fs gs)
  have ok {x} (nt : x ∉ U) : same x :=
    show x ∈ {x | same x} from interior_subset (not_not.mp (mt Or.inl nt))
  have near := c.open_slot.mem_nhdsSet.mpr sub

  rw [writhe_eq S p, writhe_eq S q, weightedWinding_weightedPhase p.continuousOn,
      weightedWinding_weightedPhase q.continuousOn,
    sa U (fun _ m => Or.inr (Or.inl m)) sub, sb U (fun _ m => Or.inr (Or.inr m)) sub,
    sub_eq_sub_iff_sub_eq_sub]
  apply excise (orientedCurve_isClosedCurve X.orientation (flag_tidy m))
    (orientedCurve_isClosedCurve X.orientation (flag_tidy n)) cl
  · exact (orientedSupport_s m).symm ▸ weightedPhase_continuousOn p.continuousOn
  · ext x
    exact and_congr_left fun nt => not_congr (by rw [(ok nt).1])
  · rintro x ⟨mx, nt⟩
    exact ⟨(ok nt).2.1, orientedCurve_side X.orientation (flag_tidy m) mx
      (mem_of_superset (cl.isOpen_compl.mem_nhds nt) fun _ z => (ok z).1)⟩
  · exact mem_of_superset near fun x mx k => pa x ⟨orientedSupport_s m ▸ k, mx⟩
  · exact fun x k => pb x ⟨orientedSupport_s n ▸ k.1, sub k.2⟩
  · exact mem_of_superset near fun _ mx k => (ok k.2).2.2 ⟨orientedSupport_s n ▸ k.1, mx⟩

end BarrelChart
end Disk.Writhe

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Writhe
open Set Function Filter _root_.Topology Skein.FramedCurve
open Manifold.Gluing Skein Skein.TangleCategory Skein.FramedFamily
open Manifold.Cutting
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Diagram Barrel

namespace BarrelChart
variable {X : Manifold.Collars.OrientedManifold 3} {c : Chart X.orientation}
  {m : ColoredLink X.toOpenManifold}
  {u : X.X → Circle} {L : X.X → ℝ} {x y v : Solid}

lemma isolated_crossing {g : ℝ → Solid} (a : g 0 ∈ bore)
    (r : Rises spaceOrientation (pulledFrame c m) (g 0) v)
    (s : SmoothAt R ambientSpace g 0) (j : derivAt R ambientSpace g 0 (1 : ℝ) = v)
    (ent : ∀ᶠ t in 𝓝 0, c.f (g t) ∈ m.s) :
    IsolatedCrossing m (localSupport c m) (c.f ∘ g) 0 := by
  have b := bore_subset a
  have t := (c.regular b).smoothAt.comp s
  have hd :
      CompatibleOrientation Manifold.Orientation.realOrientation X.orientation (combinedFrame m)
        (c.f ∘ g) 0 := by
    rw [CompatibleOrientation.post_iff _ _ s (c.pos _ b), CompatibleOrientation]
    have e : derivAt R ambientSpace g 0 = .toSpanSingleton ℝ v :=
      ContinuousLinearMap.ext_ring (j.trans (one_smul ℝ v).symm)
    rw [e]
    exact r
  refine ⟨⟨t, hd, by simpa only [flag_s, comp_apply]⟩,
    ⟨ent.self_of_nhds, _, a, rfl⟩, ?_⟩
  obtain ⟨U, h, i⟩ := (hd.imm t).local_inj
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with z m n
  exact fun e => n (i m (mem_of_mem_nhds h) e)

lemma exists_path_through_crossing (a : x ∈ bore) (b : c.f x ∈ m.s)
    (r : Rises spaceOrientation (pulledFrame c m) x v) :
    ∃ g : ℝ → Solid, g 0 = x ∧ SmoothAt R ambientSpace g 0 ∧
      derivAt R ambientSpace g 0 (1 : ℝ) = v ∧ IsolatedCrossing m (localSupport c m)
        (c.f ∘ g) 0 := by
  obtain ⟨f, s, p, e⟩ := positiveParam X.orientation (flag_tidy m) ((flag_s m).symm ▸ b)
  let g := coords c ∘ f
  have ba := bore_subset a
  have gx : g s = x := (congrArg (coords c) e.symm).trans (coords_eq c ba)
  have t : SmoothAt R ambientSpace g s := (e ▸ coords_smoothAt c a).comp p.smoothAt
  have eg : f =ᶠ[𝓝 s] c.f ∘ g := by
    have m : f s ∈ c.slot := ⟨_, a, e⟩
    filter_upwards [p.smoothAt.continuous.eventually (c.open_slot.mem_nhds m)] with z hz
    obtain ⟨y, h, eq⟩ := hz
    simp [g, ← eq, coords_eq c (bore_subset h)]
  have hd := (CompatibleOrientation.post_iff _ _ t (c.pos _ (gx.symm ▸ ba))).mp (p.head.congr eg)
  have kill : pulledFrame c m (g s) v = 0 := by
    rw [gx]
    have j := PositiveNormalForm.kill r (1 : ℝ)
    change pulledFrame c m x ((1 : ℝ) • v) = 0 at j
    rwa [one_smul] at j
  obtain ⟨w, dw⟩ := hd.ribbonFamily.kernel kill

  let k : ℝ := w
  let h := fun z : ℝ => (s : ℝ) + z * k
  have z : h 0 = s := by simp [h]
  have th : SmoothAt R R h 0 :=
    (smoothAt_const _).add (smoothAt_id.mul (smoothAt_const _))
  have j : derivAt R R h 0 (1 : ℝ) = w := by
    have d : HasDerivAt h k 0 := by
      simpa only [one_mul] using!
        (((hasDerivAt_id' (0 : ℝ)).mul_const k).const_add s)
    rw [d_self, d.hasFDerivAt.fderiv]
    exact one_mul k
  have hz : (g ∘ h) 0 = x := (congrArg g z).trans gx
  have ts : SmoothAt R ambientSpace g (h 0) := z.symm ▸ t
  have vel : derivAt R ambientSpace (g ∘ h) 0 (1 : ℝ) = v := by
    rw [ts.d_comp th, ContinuousLinearMap.comp_apply, z, j, dw]
  refine ⟨_, hz, ts.comp th, vel, isolated_crossing (hz.symm ▸ a) (hz.symm ▸ r) (ts.comp th) vel ?_⟩
  have hh : Tendsto h (𝓝 0) (𝓝 s) := z ▸ th.continuous.tendsto
  filter_upwards [hh.eventually eg, hh.eventually p.enters] with t et mt
  rw [et] at mt
  rw [←flag_s]
  exact mt

lemma crossing_det {g : ℝ → Solid} (a : g 0 ∈ bore)
    (s : SmoothAt R ambientSpace g 0) (j : derivAt R ambientSpace g 0 (1 : ℝ) = v)
    {t} (mt : t ∈ seg) (hit : verticalSegment (g 0, t) = y) :
    determinant (crossingDerivative m (sweptPath (verticalPath c) (c.f ∘ g)) 0 t) =
      verticalDistance (g 0) * wedge (pulledFrame c m y v)
        (pulledFrame c m y Diagram.vertical) := by
  subst y
  let A := R.prod R
  let G := fun z : ℝ × ℝ => (g z.1, z.2)
  let p : ℝ × ℝ := (0, t)
  let Y := verticalSegment (g 0, t)
  let L := derivAt A (ambientSpace.prod R) G p
  let D := derivAt (ambientSpace.prod R) ambientSpace verticalSegment (g 0, t)

  have eq : sweptPath (verticalPath c) (c.f ∘ g) =ᶠ[𝓝 p] c.f ∘ (verticalSegment ∘ G) := by
    have t := s.continuous.comp (f := Prod.fst) (continuous_fst.continuousAt (x := p))
    filter_upwards [t.eventually (open_bore.mem_nhds a)] with z hz
    exact verticalPath_eq c (bore_subset hz) _
  have sg : SmoothAt A ambientSpace (g ∘ Prod.fst) p := s.comp smoothAt_fst
  have st : SmoothAt A (ambientSpace.prod R) G p := sg.pair smoothAt_snd
  have sr : SmoothAt (ambientSpace.prod R) ambientSpace verticalSegment (G p) :=
    verticalSegment_smoothAt a _
  have sh : SmoothAt ambientSpace X.toOpenManifold c.f ((verticalSegment ∘ G) p) :=
    (c.regular (verticalSegment_ok (bore_subset a) mt)).smoothAt

  have l (x y : ℝ) :
      L (x, y) = (derivAt R ambientSpace g 0 x, y) := by
    unfold L G
    erw [sg.d_pair smoothAt_snd,
      s.d_comp (show SmoothAt A R Prod.fst p from smoothAt_fst), d_fst, d_snd]
    rfl
  have slope (x y : ℝ) :
      crossingDerivative m (sweptPath (verticalPath c) (c.f ∘ g)) 0 t (x, y) =
        pulledFrame c m Y (D (derivAt R ambientSpace g 0 x, y)) := by
    rw [←l, crossingDerivative, eq.eq_of_nhds, d_congr eq, sh.d_comp (sr.comp st), sr.d_comp st]
    rfl
  obtain ⟨r, rh⟩ : ∃ r : ℝ, D (v, 0) = v + r • Diagram.vertical :=
    verticalSegment_shear a t v 0
  have up : D (0, (1 : ℝ)) = verticalDistance (g 0) • Diagram.vertical := verticalSegment_up a t
  rw [determinant, slope, slope, j, map_zero, rh, up, map_smul, map_add, map_smul]
  simpa only [one_smul, one_mul] using!
    wedge_shear (pulledFrame c m Y v) (pulledFrame c m Y Diagram.vertical) 1 r (verticalDistance (g 0))

lemma localIndexOfChart {B}
    (h : AlignedLift m u (localSupport c m) (verticalPath c) L B)
      (ct : ContinuousOn B (localSupport c m))
    (sp : IsolatedHits m (verticalPath c) (localSupport c m) (c.f x)) {n}
    (k : CrossingSign (pulledFrame c m) (weight m ∘ c.f) x n) :
    LocalIndexAt m u (field m u (verticalPath c) L B) (c.f x) n := by
  obtain ⟨y, ⟨px, sx, py, sy, e, lt⟩, uniq, a, b, v, r, nz, fee⟩ := k
  have mx := (mem c px).mp sx
  obtain ⟨g, rfl, s, j, p⟩ := exists_path_through_crossing a mx r
  obtain ⟨t, mt, e⟩ := verticalSegment_hit a b e lt
  have hit : verticalPath c (c.f (g 0),t) = c.f y := by rw [verticalPath_eq c px,e]
  have d := crossing_det (c := c) (m := m) a s j (Ioo_subset_Icc_self mt) e

  have w := h.crossing p sp (ct _ p.mem) mt
    (show verticalPath c (c.f (g 0), t) ∈ m.s by rw [hit]; exact (mem c py).mp sy)
    (fun t' z pt ms => verticalSegment_unique a ((uniq _ (verticalSegment_below c a mx z pt ms)).trans e.symm))
    (by rw [d]; exact mul_ne_zero (verticalDistance_pos a).ne' nz)

  rw [orientationSign, d, comp_apply, hit] at w
  simp only [mul_pos_iff_of_pos_left (verticalDistance_pos a)] at w
  rw [fee]
  split <;> rename_i sign
  · simpa only [ite_eq_left sign, mul_one] using! w
  · simpa only [ite_eq_right sign, mul_neg_one] using! w

lemma cross_crossingCount (l : Phase m u) (roof : TopLift c u L)
    {a} (f : CrossingWritheCount (pulledFrame c m) (weight m ∘ c.f) a) :
    CrossingCount c m u L a := by
  obtain ⟨_, w, s, d, allBelow, cost, sum⟩ := f
  have lamp := roof.localLift l (fun x p mx e =>
    (w x (bore_subset p) mx).ne' (by rw [e];rfl))
  have ct := lamp.frameAngle_continuousOn (by
    rintro _ ⟨mx, x, p, rfl⟩
    rw [verticalPath_vector c p]
    have q := bore_subset p
    exact mul_ne_zero (verticalDistance_pos p).ne' (w x q ((mem c q).mpr mx)).ne')
  have safe (x) (p : x ∈ bore) (mx : c.f x ∈ m.s) (n : x ∉ s) :
      AvoidsSupport m (verticalPath c) (c.f x) :=
    fun _ mt pt mz => n (allBelow _ _ (verticalSegment_below c p mx mt pt mz))
  have sparse (z) : IsolatedHits m (verticalPath c) (localSupport c m) z := by
    let K := (c.f '' s) \ {z}
    have cl : IsClosed K := ((s.finite_toSet.image _).sdiff).isClosed
    have e : z ∈ Kᶜ := fun b => b.2 rfl
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [cl.isOpen_compl.mem_nhds e] with y hy my n
    obtain ⟨mx, x, p, rfl⟩ := my
    exact safe x p mx (fun m => hy ⟨⟨_, m, rfl⟩, n⟩)
  apply crossingCount_of (frameAngle m (verticalPath c)) s d _ _ _ _ sum
  · intro x mx
    obtain ⟨y, ⟨p, h, _⟩, _, b, _⟩ := cost x mx
    exact ⟨b, (mem c p).mp h⟩
  · exact fun x mx => localIndexOfChart lamp.alignedLift ct (sparse _) (cost x mx)
  · intro x p mx n
    have z : c.f x ∈ localSupport c m := ⟨mx, _, p, rfl⟩
    exact lamp.alignedLift.index_zero z (sparse _) (safe x p mx n) (ct _ z)
  · exact Eventually.of_forall (fun _ _ => rfl)

end BarrelChart
end Disk.Writhe

end

end OAI.Geometry.ExoticSphere

/-! ## Weighted writhe bundle -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Writhe
open Set Function Filter _root_.Topology Skein.FramedCurve
open Manifold.Gluing Skein Skein.TangleCategory Skein.FramedFamily
open Manifold.Cutting
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Diagram Barrel

namespace BarrelChart
open Skein.SeparatingCut.Phases PageFibration

variable {X : Manifold.Collars.OrientedManifold 3} {c : Chart X.orientation}
  {m : ColoredLink X.toOpenManifold}
  {u : X.X → Circle} {L : X.X → ℝ}

lemma spine_bore {r} (h : r ∈ Band) : spine r ∈ bore := by
  have e : normalCoords (spine r) = 0 := map_zero zip2
  exact ⟨abs_lt.mpr h, by rw [e, norm_zero]; exact zero_lt_one⟩

lemma spine_smoothAt : SmoothAt R ambientSpace spine 0 :=
  (smoothAt_id.pair (smoothAt_const _)).pair (smoothAt_const _)

lemma spine_d : derivAt R ambientSpace spine 0 (1 : ℝ) = spine 1 := by
  have c : SmoothAt R R (fun _ => 0) 0 := smoothAt_const _
  have i : SmoothAt R R id 0 := smoothAt_id
  erw [(i.pair c).d_pair c, i.d_pair c, d_id, d_const]
  rfl

lemma helix_ne {w : BarrelFrame} {x}
    (r : Rises spaceOrientation w x (spine 1)) : w x Diagram.vertical ≠ 0 := by
  intro e
  obtain ⟨a, i⟩ := PositiveNormalForm.kernel r e
  have k : 0 = (1 : ℝ) :=
    (mul_zero (show ℝ from a)).symm.trans (congrArg Prod.snd i)
  exact zero_ne_one k

def splice (k : ℤ) (b : ℝ → ℝ) (x : ℝ) :=
  if x < 0 then b x else b x + k

section
variable {k : ℤ} {b : ℝ → ℝ} {x : ℝ}

lemma splice_spin : spin (BarrelChart.splice k b x) = spin (b x) := by
  unfold BarrelChart.splice
  split
  · rfl
  · rw [spin_add, spin_int, mul_one]

lemma splice_continuousOn {s} (ct : ContinuousWithinAt b s x) (n : x ≠ 0) :
    ContinuousWithinAt (BarrelChart.splice k b) s x := by
  rcases lt_or_gt_of_ne n with p|p
  · exact ct.congr_of_eventuallyEq
      (mem_of_superset (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p))
        (fun _ h => ite_eq_left h)) (ite_eq_left p)
  · exact (ct.add continuousWithinAt_const).congr_of_eventuallyEq
      (mem_of_superset (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds p))
        (fun _ h => ite_eq_right (not_lt_of_ge (le_of_lt h)))) (ite_eq_right p.not_gt)

lemma splice_jumpSize (ct : ContinuousAt b 0) : JumpSize 0 (BarrelChart.splice k b) (- (k : ℝ)) :=
  ⟨b 0, b 0+k,
    (ct.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (mem_of_superset self_mem_nhdsWithin (fun _ h => (ite_eq_left h).symm)),
    ((ct.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (mem_of_superset self_mem_nhdsWithin
        (fun _ h => (ite_eq_right (not_lt_of_ge (le_of_lt h))).symm)),by ring⟩

end

lemma helix_crossingCount (l : Phase m u) (roof : TopLift c u L)
    {a} (f : TwistWritheCount (pulledFrame c m) (weight m ∘ c.f) a) :
    CrossingCount c m u L a := by
  obtain ⟨fly, line, k, b, ct, lo, hi, r, sum⟩ := f
  have z : 0 ∈ Band := ⟨by norm_num, by norm_num⟩
  have lamp := roof.localLift l (by
    intro x p mx
    have b := bore_subset p
    rw [(line _ b).mp mx]
    exact helix_ne (r _ (abs_le.mp b.1)).1)

  let B := BarrelChart.splice k b ∘ BarrelChart.axisCoord c
  have lantern : AlignedLift m u (localSupport c m) (verticalPath c) L B := by
    refine ⟨lamp, ?_⟩
    rintro _ ⟨mx, x, p, rfl⟩
    have q := bore_subset p
    rw [verticalPath_vector c p, turn_scale (verticalDistance_pos p)]
    unfold B BarrelChart.axisCoord
    have sx := (line _ q).mp ((mem c q).mpr mx)
    rw [comp_apply, comp_apply, splice_spin, coords_eq c q,
      ← (r _ (abs_le.mp q.1)).2, ← sx]

  have safe : ∀ x ∈ localSupport c m, AvoidsSupport m (verticalPath c) x := by
    rintro _ ⟨mx, x, p, rfl⟩ t mt pt mz
    obtain ⟨q, w, e, h, _, lt⟩ := verticalSegment_below c p mx mt pt mz
    exact lt.ne ((congrArg Prod.snd ((line _ q).mp w)).trans
      (congrArg Prod.snd ((line _ e).mp h)).symm)
  have sparse (x) : IsolatedHits m (verticalPath c) (localSupport c m) x :=
    mem_of_superset self_mem_nhdsWithin fun _ my _ => safe _ my

  have nb := isOpen_Ioo.mem_nhds z
  have p := isolated_crossing (c := c) (spine_bore z)
    (r _ (Ioo_subset_Icc_self z)).1 spine_smoothAt spine_d
    (mem_of_superset nb fun _ ht =>
      let q := bore_subset (spine_bore ht)
      (mem c q).mp ((line _ q).mpr rfl))
  have jump : JumpSize 0 (B ∘ (c.f ∘ spine)) (-(k : ℝ)) := by
    apply (splice_jumpSize (ct.continuousAt (mem_of_superset nb Ioo_subset_Icc_self))).congr
    filter_upwards [nhdsWithin_le_nhds nb] with t ht
    simp [B, BarrelChart.axisCoord, coords_eq c (bore_subset (spine_bore ht)), spine,
        Barrel.axisCoord]

  apply crossingCount_of B {spine 0} (fun _ => k * weight m (c.f (spine 0)) ^ 2)
  · simpa using And.intro (spine_bore z) p.mem.1
  · intro x mx
    rw [Finset.mem_singleton.mp mx]
    exact lantern.index_weighted p (sparse _) (safe _ p.mem) jump
  · intro x b mx n
    have tz : c.f x ∈ localSupport c m := ⟨mx, _, b, rfl⟩
    apply lantern.index_zero tz (sparse _) (safe _ tz)
    have q := bore_subset b
    have ne : BarrelChart.axisCoord c (c.f x) ≠ 0 := by
      rw [BarrelChart.axisCoord, comp_apply, coords_eq c q]
      intro e
      exact n (Finset.mem_singleton.mpr
        (((line _ q).mp ((mem c q).mpr mx)).trans (congrArg _ e)))
    exact (splice_continuousOn (ct _ (Ioo_subset_Icc_self (axisCoord_band tz.2))) ne).comp
      (((axisCoord_continuousOn c).mono inter_subset_right) _ tz)
      (fun _ h => Ioo_subset_Icc_self (axisCoord_band h.2))
  · have near {x} (m : x ∈ Icc (-1 : ℝ) 1) (n : x ≠ 0)
        (e : BarrelChart.splice k b x = 0) :
        ∀ᶠ y in 𝓝 x, y ∈ Icc (-1) 1 →
          argumentOffset (spin (BarrelChart.splice k b y)) = BarrelChart.splice k b y :=
      have t : Tendsto (BarrelChart.splice k b) (𝓝[Icc (-1) 1] x) (𝓝 0) :=
        e ▸ (splice_continuousOn (ct x m) n).tendsto
      eventually_nhdsWithin_iff.mp (t.eventually argumentOffset_spin)
    filter_upwards [edge fly
      (near (by norm_num) (by norm_num) (by simp [BarrelChart.splice, lo]))
      (near (by norm_num) (by norm_num) (by simp [BarrelChart.splice,hi]))] with x h mx
    rw [frameAngle, ← lantern.heading x mx]
    exact (h mx (Ioo_subset_Icc_self (axisCoord_band mx.2))).symm
  · simpa using sum

lemma crossingCount {a} (f : WritheCount c m a) (l : Phase m u) (roof : TopLift c u L) :
    CrossingCount c m u L a :=
  match f with
  | .inl h => cross_crossingCount l roof h
  | .inr h => helix_crossingCount l roof h

lemma transverseBoundary_of_writheCount {a} (f : WritheCount c m a) : TransverseBoundary (pulledFrame c m) :=
  match f with
  | .inl h => h.1
  | .inr h => h.1

end BarrelChart

open BarrelChart

lemma writhe_localIndex (S : RedCorrectionInvariant) {X : Manifold.Collars.OrientedManifold 3}
    {m n : ColoredLink X.toOpenManifold}
    (c : Chart X.orientation) {a b} (out : Outside c.slot m n)
    (f : WritheCount c m a) (g : WritheCount c n b) (wt : m.charge = 0) :
    writhe X m - a = writhe X n - b := by
  obtain ⟨u, p⟩ := (phase_iff m).mp wt
  obtain ⟨v, q, e⟩ := (slot_transfer c out).2 p
  obtain ⟨L, h⟩ := topLift_exists c p (transverseBoundary_of_writheCount f)
  exact glue S out (transverseBoundary_of_writheCount g) p q e (crossingCount f p h)
    (crossingCount g q (h.transfer e))

def writheLaws (S : RedCorrectionInvariant) : WritheLaws where
  writhe := writhe
  writhe_empty := writhe_empty S
  writhe_move _ := writhe_move S
  writhe_place f := writhe_place S f
  writhe_pack := writhe_pack S
  writhe_graph := writhe_graph S
  writhe_writheCount := writhe_localIndex S
  writhe_strandExchange := StrandExchange.writhe_contra S

end Disk.Writhe

end

end OAI.Geometry.ExoticSphere
