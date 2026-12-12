import OAI.Geometry.Manifold.PlanarMulticurve.EndParity
import OAI.Geometry.Manifold.PlanarMulticurve.IntersectionNumbers
import OAI.Geometry.Manifold.PlanarMulticurve.PeripheralCircles

/-!
Traces approaching the four ends distinguish peripheral circles from the central essential class.
-/

/-! The four ends in the `PageCharts` atlas. -/

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

namespace PageCharts

variable (M : PageCharts)

def trace (i : Bool × Bool) : Filter ℂ := Filter.map (fun t => M.endChart i (1, t)) (𝓝[>] (0 : ℝ))

private lemma trace_exit (i) :
    ∃ j : Option (Fin 3), AccumulatesAtEnd (M.trace i) j := by
  have : (M.trace i).NeBot := by unfold trace; infer_instance
  apply exists_accumulatesAtEnd
  intro K c s
  obtain ⟨ε, p, d⟩ := M.endCircle_avoid c s
  rw [trace, mem_map]
  exact mem_of_superset (Ioc_mem_nhdsGT p.1)
    (fun _ h => disjoint_right.mp (d i _ h) ⟨1, rfl⟩)

private def endLabel (i : Bool × Bool) : Option (Fin 3) := (M.trace_exit i).choose

private lemma visit_endLabel (i) : AccumulatesAtEnd (M.trace i) (M.endLabel i) :=
  (M.trace_exit i).choose_spec

/-! ## The leaf radius -/

open Classical in
/-- Distance to pole in its chart, capped at one. -/
def endRadius (i : Bool × Bool) (x : ℂ) : ℝ :=
  if x ∈ M.map i.1 '' twicePuncturedDisk then
    min ‖invFunOn (M.map i.1) twicePuncturedDisk x - pole i.2‖ 1
  else 1

variable {z x : ℂ} {r s : ℝ}

lemma endRadius_map (i : Bool × Bool) (hz : z ∈ twicePuncturedDisk) :
    M.endRadius i (M.map i.1 z) = min ‖z - pole i.2‖ 1 := by
  rw [endRadius, ite_eq_left (mem_image_of_mem _ hz), (M.inj i.1).leftInvOn_invFunOn hz]

lemma endRadius_far {i : Bool × Bool} {b : Bool} (h : i.1 ≠ b) (hz : z ∈ twicePuncturedDisk) :
    M.endRadius i (M.map b z) = 1 := by
  by_cases m : M.map b z ∈ M.map i.1 '' twicePuncturedDisk
  · obtain ⟨w, hw, e⟩ := m
    rw [←e, endRadius_map _ _ hw, min_eq_right]
    linarith [M.overlap_large h hw hz e,
      norm_le_norm_sub_add w (pole i.2), norm_pole i.2]
  rw [endRadius, ite_eq_right m]

lemma endRadius_continuous (i) (hx : x ∈ puncturedPlane 3) : ContinuousAt (M.endRadius i) x := by
  obtain ⟨b, z, hz, rfl⟩ := M.cover hx
  have h : Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (M.map b) z :=
    (M.oriented _ hz).regular
  rw [ContinuousAt, ←h.map, tendsto_map'_iff]
  by_cases e : i.1 = b
  · subst b
    rw [endRadius_map _ _ hz]
    exact (((continuous_id'.sub continuous_const).norm.min continuous_const).tendsto z).congr'
      (by filter_upwards [twicePuncturedDisk_open.mem_nhds hz] with w hw using (M.endRadius_map i hw).symm)
  rw [endRadius_far _ e hz]
  exact tendsto_const_nhds.congr'
    (by filter_upwards [twicePuncturedDisk_open.mem_nhds hz] with w hw using (M.endRadius_far e hw).symm)

lemma endRadius_endChart (i y) (hr : r ∈ Ioo (0 : ℝ) 1) :
    M.endRadius i (M.endChart i (y, r)) = r := by
  rw [endChart, endRadius_map _ _ (branch_twicePuncturedDisk _ _ hr), branch_norm _ _ hr.1.le,
    min_eq_left hr.2.le]

lemma endCircle_iff (i) (hr : r ∈ Ioo (0 : ℝ) 1) :
    x ∈ M.endCircle i r ↔ M.endRadius i x = r := by
  constructor
  · rintro ⟨y, rfl⟩
    exact M.endRadius_endChart _ _ hr
  intro e
  by_cases h : x ∈ M.map i.1 '' twicePuncturedDisk
  · obtain ⟨w, hw, rfl⟩ := h
    rw [endRadius_map _ _ hw] at e
    have d : ‖w - pole i.2‖ = r := by
      rcases min_choice ‖w - pole i.2‖ 1 with u | u
      · exact u.symm.trans e
      · exact (hr.2.ne (e.symm.trans u)).elim
    let y : Circle := ⟨r⁻¹ • (w - pole i.2), by
      change _ ∈ Metric.sphere (0 : ℂ) 1
      simp [d, abs_of_pos hr.1, hr.1.ne']⟩
    exact ⟨y, congrArg (M.map i.1)
      ((congrArg (pole i.2 + ·) (smul_inv_smul₀ hr.1.ne' _)).trans (add_sub_cancel ..))⟩
  rw [endRadius, ite_eq_right h] at e
  exact (hr.2.ne' e).elim

lemma endRadius_lower {i} (h : M.endRadius i x < 1) :
    M.endRadius i x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, h⟩
  by_cases k : x ∈ M.map i.1 '' twicePuncturedDisk
  · obtain ⟨w, hw, rfl⟩ := k
    rw [endRadius_map _ _ hw]
    exact lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr ((twicePuncturedDisk_iff.mp hw).2 _))) one_pos
  rw [endRadius, ite_eq_right k]
  exact one_pos

lemma endRadius_unique {i j}
    (h : M.endRadius i x < 1) (g : M.endRadius j x < 1) : i = j := by
  obtain ⟨θ, e⟩ := (M.endCircle_iff i (M.endRadius_lower h)).mpr rfl
  obtain ⟨φ, f⟩ := (M.endCircle_iff j (M.endRadius_lower g)).mpr rfl
  exact (M.endChart_inj (M.endRadius_lower h) (M.endRadius_lower g) (e.trans f.symm)).1

lemma endCircle_smoothJordanCurve (i) (hr : r ∈ Ioo (0 : ℝ) 1) :
    SmoothJordanCurve (M.endCircle i r) :=
  smoothJordanCurve_infiniteAnnulus (fun θ => (M.endChart_oriented i θ hr).regular)
    (fun _ _ e => (M.endChart_inj hr hr e).2.1)

lemma endCircle_sub (i) (hr : r ∈ Ioo (0 : ℝ) 1) :
    M.endCircle i r ⊆ puncturedPlane 3 :=
  range_subset_iff.mpr fun _ => M.endChart_mem _ _ hr

private lemma endCircle_parityFunction (i) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ParityFunction (M.endCircle i r) (puncturedPlane 3) (fun x => if M.endRadius i x <
        r then 1 else 0) := by
  refine parityFunction_level _ _ (open_puncturedPlane _)
    (fun _ => M.endRadius_continuous i) (fun _ _ => M.endCircle_iff i hr) ?_
  rintro _ ⟨y, rfl⟩
  have h : Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus ComplexPlane (M.endChart i) (y, r) :=
    (M.endChart_oriented i y hr).regular
  refine ⟨fun t => M.endChart i (y, t), rfl,
    h.continuous.comp (continuousAt_const.prodMk continuousAt_id), ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hr] with _ m
  exact M.endRadius_endChart _ _ m

private lemma endCircle_compare (i) (hr : r ∈ Ioo (0 : ℝ) 1) (j k) :
    endParity (M.endCircle i r) (M.endLabel j) = endParity (M.endCircle i r) (M.endLabel k) ↔
    (j = i ↔ k = i) := by
  have q (l) : ∀ᶠ x in M.trace l, x ∈ puncturedPlane 3 ∧
      (if M.endRadius i x < r then (1 : ZMod 2) else 0) = if l = i then 1 else 0 := by
    rw [trace, eventually_map]
    filter_upwards [Ioo_mem_nhdsGT hr.1] with t ht
    have u : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hr.2⟩
    have m := M.endRadius_endChart l 1 u
    refine ⟨M.endChart_mem _ _ u, if_congr ⟨fun h =>
      M.endRadius_unique (m.trans_lt u.2) (h.trans hr.2),
      by rintro rfl; exact m.trans_lt ht.2⟩ rfl rfl⟩
  rw [(M.endCircle_parityFunction i hr).accumulatesAtEnd (multicurve_smoothJordanCurve
        (M.endCircle_smoothJordanCurve i hr) (M.endCircle_sub i hr))
    (M.visit_endLabel j) (M.visit_endLabel k) (q j) (q k)]
  by_cases j = i <;> by_cases k = i <;> simp [*]

private lemma endLabel_inj : Injective M.endLabel :=
  fun i j e => ((M.endCircle_compare j (r := 1/2) (by constructor <;> norm_num) i j).mp
    (congrArg _ e)).mpr rfl

/-- The bijection of leaf ends and usual ends. -/
def endEquiv : (Bool × Bool) ≃ Option (Fin 3) :=
  Equiv.ofBijective M.endLabel
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨M.endLabel_inj, by simp⟩)

lemma trace_accumulatesAtEnd (i) : AccumulatesAtEnd (M.trace i) (M.endEquiv i) := M.visit_endLabel i

lemma endCircle_enclosedPunctures (i) (hr : r ∈ Ioo (0 : ℝ) 1) :
    enclosedPunctures 3 (isotopyClass 3 (M.endCircle i r)) = enclosedPunctures 3
      (boundaryClass (M.endEquiv i)) := by
  ext x
  by_cases h : x ∈ punctures 3
  · obtain ⟨a, rfl⟩ := h
    rw [enclosedPunctures_peripheral le_rfl, ←endParity_iff (M.endCircle_smoothJordanCurve i hr)]
    obtain ⟨j, e⟩ := M.endEquiv.surjective (some a)
    obtain ⟨k, f⟩ := M.endEquiv.surjective none
    have ne : j ≠ k := by rintro rfl; simp [e] at f
    rw [←e, ←f, M.endEquiv.injective.eq_iff, M.endEquiv.injective.eq_iff]
    change ¬ (endParity _ (M.endLabel j) = endParity _ (M.endLabel k)) ↔ _
    rw [M.endCircle_compare i hr]
    constructor
    · contrapose!
      rintro ⟨l, r⟩
      exact iff_of_false (Ne.symm r) (Ne.symm l)
    · rintro (rfl | rfl) q
      · exact ne (q.mpr rfl)
      · exact ne.symm (q.mp rfl)
  · exact iff_of_false (fun g => h g.1) (fun g => h g.1)

lemma endCircle_essentialCurve (i) (hr : r ∈ Ioo (0 : ℝ) 1) :
    EssentialCurve 3 (M.endCircle i r) := by
  refine ⟨M.endCircle_smoothJordanCurve _ hr, M.endCircle_sub _ hr, ?_⟩
  rw [inter_comm, ←enclosedPunctures_isotopyClass, M.endCircle_enclosedPunctures _ hr]
  exact (peripheral_essentialClass oneToThree_three _).enclosedPunctures_nonempty

lemma isotopyClass_endCircle [BoundaryClassification] (i) (hr : r ∈ Ioo (0 : ℝ) 1) :
    isotopyClass 3 (M.endCircle i r) = boundaryClass (M.endEquiv i) :=
  BoundaryClassification.perimeter oneToThree_three (M.endCircle_essentialCurve i hr).essentialClass
    _ (M.endCircle_enclosedPunctures i hr)

lemma zero_small : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by constructor <;> norm_num

lemma neg_small (hs : s ∈ Icc (-4 : ℝ) 4) : -s ∈ Icc (-4 : ℝ) 4 :=
  ⟨neg_le_neg hs.2, neg_le.mp hs.1⟩

private lemma centralAnnulus_annularChart :
    ∃ B : AnnularChart 3, ∀ s ∈ Icc (-4 : ℝ) 4, ∀ θ, B (θ, -s) = M.centralAnnulus (θ, s) := by
  have p :=
    (Orientation.PreservesOrientation.identity Orientation.circleOrientation).prod
      IncreasingEmbedding.neg_negmap
  rw [Orientation.rightFirst_neg_right] at p
  obtain ⟨B, e⟩ := annularChart_extend (n := 3) (fun z => M.centralAnnulus (z.1, -z.2))
    (a := -4) (b := 4) (by norm_num)
    (fun _ h => M.centralAnnulus_mem _ (neg_small h.2))
    (fun _ h _ g eq => by
      obtain ⟨t, e⟩ := Prod.mk.inj (M.centralAnnulus_inj
        (p := (_, _)) (q := (_, _)) (neg_small h.2) (neg_small g.2) eq)
      exact Prod.ext t (neg_injective e))
    (fun z h => (p.pointwise z).comp (M.centralAnnulus_oriented _ (neg_small h.2)))
  refine ⟨B, fun s hs θ => ?_⟩
  have m : B (θ, -s) = M.centralAnnulus (θ, - -s) :=
    subset_of_mem_nhdsSet e ⟨trivial, neg_small hs⟩
  simpa only [neg_neg] using m

/-- Belt of height coordinates (reversed t to match `AnnularChart` sign). -/
def centralChart : AnnularChart 3 := M.centralAnnulus_annularChart.choose

lemma centralChart_apply (hs : s ∈ Icc (-4 : ℝ) 4) (θ) :
    M.centralChart (θ, -s) = M.centralAnnulus (θ, s) :=
  M.centralAnnulus_annularChart.choose_spec s hs θ

lemma centralChart_levelCircle (hs : s ∈ Icc (-4 : ℝ) 4) :
    M.centralChart.levelCircle (-s) = M.centralCircle s := by
  simp [AnnularChart.levelCircle, centralCircle, M.centralChart_apply hs]

lemma centralChart_centralClass : M.centralChart.curveClass = M.centralClass := by
  rw [centralClass, ←M.centralChart_levelCircle zero_small, M.centralChart.isotopyClass_levelCircle]

lemma centralCircle_smoothJordanCurve (hs : s ∈ Icc (-4 : ℝ) 4) :
    SmoothJordanCurve (M.centralCircle s) :=
  M.centralChart_levelCircle hs ▸ M.centralChart.smoothJordanCurve _

lemma centralCircle_centralClass (hs : s ∈ Icc (-4 : ℝ) 4) :
    isotopyClass 3 (M.centralCircle s) = M.centralClass := by
  rw [←M.centralChart_levelCircle hs, M.centralChart.isotopyClass_levelCircle,
      M.centralChart_centralClass]

private lemma centralCircle_parityFunction :
    ParityFunction (M.centralCircle 0) (puncturedPlane 3) (fun x => if M.height x <
        0 then 1 else 0) := by
  refine parityFunction_level _ _ (open_puncturedPlane _) (fun _ => M.height_continuous)
    (fun _ hx => (M.centralCircle_iff zero_small).trans (and_iff_right hx)) ?_
  rintro _ ⟨y, rfl⟩
  have h : Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus ComplexPlane M.centralAnnulus (y, 0) :=
    (M.centralAnnulus_oriented y zero_small).regular
  refine ⟨fun t => M.centralAnnulus (y, t), rfl,
    h.continuous.comp (continuousAt_const.prodMk continuousAt_id), ?_⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 4)]
    with _ m using M.centralAnnulus_height _ m

lemma centralCircle_compare (i j) :
    endParity (M.centralCircle 0) (M.endEquiv i) = endParity (M.centralCircle 0) (M.endEquiv j) ↔
      i.1 = j.1 := by
  have q (k) : ∀ᶠ x in M.trace k, x ∈ puncturedPlane 3 ∧
      (if M.height x < 0 then (1 : ZMod 2) else 0) =
        if k.1 then 0 else 1 := by
    rw [trace, eventually_map]
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    refine ⟨M.endChart_mem _ _ ht, ?_⟩
    rcases k with ⟨_|_,l⟩
    · have a : M.height (M.endChart (false, l) (1, t)) < -4 := M.endChart_height (false, l) 1 ht
      rw [ite_eq_left (a.trans (by norm_num))]
      rfl
    · have a : 4 < M.height (M.endChart (true, l) (1, t)) := M.endChart_height (true, l) 1 ht
      rw [ite_eq_right ((lt_trans (by norm_num) a).not_gt)]
      rfl
  rw [M.centralCircle_parityFunction.accumulatesAtEnd
    ((M.centralChart_levelCircle zero_small) ▸ M.centralChart.multicurve_levelCircle _)
    (M.trace_accumulatesAtEnd i) (M.trace_accumulatesAtEnd j) (q i) (q j)]
  cases i.1 <;> cases j.1 <;> simp

lemma centralClass_enclosedPunctures_two :
    (enclosedPunctures 3 M.centralClass).ncard = 2 := by
  obtain ⟨p, e⟩ := M.endEquiv.surjective none
  have aux (k) : ∃ i, M.endEquiv (!p.1, k) = some i := by
    cases q : M.endEquiv (!p.1, k)
    · have m := congrArg Prod.fst (M.endEquiv.injective (q.trans e.symm))
      simp at m
    · exact ⟨_, rfl⟩
  choose f w using aux
  let g (k : Bool) : ℂ := (f k).val
  have inj : Injective g := by
    intro k l h
    have m : f k = f l := Fin.ext (Nat.cast_injective h)
    have z := M.endEquiv.injective
      ((w k).trans ((congrArg some m).trans (w l).symm))
    exact (Prod.mk.inj z).2
  have eq : enclosedPunctures 3 M.centralClass = g '' univ := by
    rw [centralClass]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, rfl⟩ := hx.1
      obtain ⟨⟨b, k⟩, v⟩ := M.endEquiv.surjective (some i)
      rw [←endParity_iff (M.centralCircle_smoothJordanCurve zero_small), ←v, ←e, Ne,
          M.centralCircle_compare] at hx
      have b' : b = !p.1 := by
        change b ≠ p.1 at hx
        revert hx
        cases b <;> cases p.1 <;> decide
      subst b
      rw [←Option.some.inj ((w k).symm.trans v)]
      exact ⟨k, trivial, rfl⟩
    · rintro _ ⟨k, -, rfl⟩
      apply (endParity_iff (M.centralCircle_smoothJordanCurve zero_small) (f k)).mp
      rw [Ne, ←w k, ←e, M.centralCircle_compare]; simp
  rw [eq, ncard_image_of_injective _ inj]
  simp

lemma centralClass_essentialClass : EssentialClass 3 M.centralClass := by
  refine EssentialCurve.essentialClass ⟨M.centralCircle_smoothJordanCurve zero_small,
    range_subset_iff.mpr (fun _ => M.centralAnnulus_mem _ zero_small), ?_⟩
  rw [inter_comm, ←enclosedPunctures_isotopyClass]
  exact (ncard_pos (enclosedPunctures_finite 3 M.centralClass)).mp (by rw [centralClass_enclosedPunctures_two]; decide)

lemma centralClass_nonperipheralClass : NonperipheralClass 3 M.centralClass :=
  nonperipheralClass_of_two M.centralClass_essentialClass M.centralClass_enclosedPunctures_two

lemma centralCircle_essentialCurve (hs : s ∈ Icc (-4 : ℝ) 4) :
    EssentialCurve 3 (M.centralCircle s) := by
  rw [← essentialClass_isotopyClass, M.centralCircle_centralClass hs]
  exact M.centralClass_essentialClass

end PageCharts

end

end OAI.Geometry.Manifold.PlanarMulticurve

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

namespace PageCharts

variable (M : PageCharts) {s : ℝ} {γ : Set ℂ} {F : Set Circle} {a : ClassMultiplicity}

/-- Number of contacts via sections is at least the width. -/
lemma minIntersections_le_section (hs : s ∈ Ioo (-4 : ℝ) 4) (p : Multicurve 3 γ)
    (h : ∀ θ, M.centralAnnulus (θ, s) ∈ γ →
      ∃ f : ℝ → Circle, f s = θ ∧ SmoothAt R Surface.smoothCircle f s ∧ ∀ᶠ t in 𝓝 s, M.centralAnnulus (f t, t) ∈ γ) :
    {θ | M.centralAnnulus (θ,s) ∈ γ}.Finite ∧
    minIntersections 3 M.centralClass (label 3 γ) ≤ {θ | M.centralAnnulus (θ,s) ∈ γ}.ncard := by
  have w := M.centralChart_apply (Ioo_subset_Icc_self hs)
  have eq : {θ | M.centralAnnulus (θ,s) ∈ γ} = M.centralChart.intersectionAngles γ (-s) := by
    simp [AnnularChart.intersectionAngles, w]
  rw [eq, ←M.centralChart_centralClass]
  apply AnnularChart.minIntersections_le_section _ p
  intro θ m
  rw [w] at m
  obtain ⟨f, e, k, u⟩ := h _ m
  have n : Skein.FramedFamily.LocalDiffeoAt R R (Neg.neg : ℝ → ℝ) (-s) :=
    Collars.IncreasingDiffeo.here_neg _
  refine ⟨f ∘ Neg.neg, by simp [e], SmoothAt.comp (by rwa [neg_neg]) n.smoothAt, ?_⟩
  have t : Tendsto Neg.neg (𝓝 (-s)) (𝓝 s) := by simpa using n.continuous.tendsto
  filter_upwards [t.eventually u, t (Icc_mem_nhds hs.1 hs.2)] with y g z
  simpa only [comp_apply, neg_neg] using
    ((M.centralChart_apply z _).symm ▸ g : M.centralChart (f (-y), - -y) ∈ γ)

lemma attain [BoundaryClassification] (g : CompatibleClasses 3 a) :
    ∃ γ F, EssentialMulticurve 3 γ ∧ label 3 γ = a ∧
      M.Axial γ (Icc (-4) 4) F ∧ F.Finite ∧ F.ncard = minIntersections 3 M.centralClass a := by
  obtain ⟨γ, F, p, e, s, f, c⟩ :=
    M.centralChart.attain oneToThree_three (M.centralChart_centralClass ▸ M.centralClass_essentialClass) g (-4) 4
  rw [M.centralChart_centralClass] at c
  refine ⟨_, _, p, e, fun _ t θ => ?_, f, c⟩
  rw [←M.centralChart_apply t]
  exact s _ (neg_small t) θ

lemma attain_nonperipheralPart [BoundaryClassification] (g : CompatibleClasses 3 a) :
    ∃ γ F, EssentialMulticurve 3 γ ∧ label 3 γ = nonperipheralPart 3 a ∧
      M.Axial γ (Icc (-4) 4) F ∧ F.Finite ∧ F.ncard = minIntersections 3 M.centralClass a := by
  rw [← minIntersections_nonperipheralPart oneToThree_three M.centralClass_essentialClass g]
  exact M.attain (g.mono (nonperipheralPart_le 3 a))

lemma nonperipheralPart_meets [BoundaryClassification] (g : CompatibleClasses 3 a)
    (pos : 0 < minIntersections 3 M.centralClass a)
    (p : EssentialMulticurve 3 γ) (e : label 3 γ = nonperipheralPart 3 a)
    (hs : s ∈ Icc (-4 : ℝ) 4) {d} (hd : d ∈ components γ) :
    (M.centralCircle s ∩ d).Nonempty :=
  (M.centralCircle_essentialCurve hs).meets_nonperipheralPart oneToThree_three g
    ((M.centralCircle_centralClass hs).symm ▸ pos) p e hd

lemma zero_nonperipheralPart [BoundaryClassification] (g : CompatibleClasses 3 a)
    (z : minIntersections 3 M.centralClass a = 0) :
    nonperipheralPart 3 a = Finsupp.single M.centralClass (a M.centralClass) := by
  ext k
  by_cases e : k = M.centralClass
  · subst k; simp [nonperipheralPart_apply, M.centralClass_nonperipheralClass]
  rw [Finsupp.single_eq_of_ne e]
  by_contra m
  obtain ⟨hk, h⟩ := in_nonperipheralPart.mp (Finsupp.mem_support_iff.mpr m)
  exact Ne.symm e ((minIntersections_zero_iff oneToThree_three M.centralClass_essentialClass g).mp z
      k hk M.centralClass_nonperipheralClass h)

/-- Rows near node + any extras can be used for zero-width labels. -/
lemma zero_rows [BoundaryClassification] (g : CompatibleClasses 3 a)
    (z : minIntersections 3 M.centralClass a = 0)
    {E : Set ℝ} (s : E ⊆ Icc (-4 : ℝ) 4) (f : E.Finite) (c : E.ncard = a M.centralClass) :
    EssentialMulticurve 3 (⋃ r ∈ E, M.centralCircle r) ∧
    label 3 (⋃ r ∈ E, M.centralCircle r) = nonperipheralPart 3 a := by
  have e : (⋃ r ∈ E, M.centralCircle r) = M.centralChart.circleFamily (Neg.neg '' E) := by
    rw [AnnularChart.circleFamily, biUnion_image]
    exact iUnion₂_congr fun _ hr => (M.centralChart_levelCircle (s hr)).symm
  have t : EssentialClass 3 M.centralChart.curveClass :=
    M.centralChart_centralClass.symm ▸ M.centralClass_essentialClass
  rw [e, M.centralChart.label_circleFamily t (f.image _), ncard_image_of_injective _ neg_injective,
    c, M.zero_nonperipheralPart g z, M.centralChart_centralClass]
  exact ⟨M.centralChart.essentialMulticurve_circleFamily t (f.image _), rfl⟩

def endClass (i : Bool × Bool) : CurveClass := boundaryClass (M.endEquiv i)

lemma not_end_nonperipheralClass (i) : ¬ NonperipheralClass 3 (M.endClass i) :=
  fun h => h.notPeripheral _ rfl

lemma end_inj : Injective M.endClass :=
  (peripheral_inj twoOrThree_three).comp M.endEquiv.injective

def peripheralMultiplicity (m : Bool × Bool → ℕ) : ClassMultiplicity :=
  ∑ i, Finsupp.single (M.endClass i) (m i)

lemma peripheralMultiplicity_at (m : Bool × Bool → ℕ) (i) :
    M.peripheralMultiplicity m (M.endClass i) = m i := by
  rw [peripheralMultiplicity, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · exact Finsupp.single_eq_same
  · intro j _ h
    exact Finsupp.single_eq_of_ne (M.end_inj.ne h.symm)
  · simp

lemma peripheralMultiplicity_else (m : Bool × Bool → ℕ) {k} (h : k ∉ range M.endClass) :
    M.peripheralMultiplicity m k = 0 := by
  rw [peripheralMultiplicity, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun e => h ⟨i, e.symm⟩

lemma peripheralPart_eq (g : CompatibleClasses 3 a) :
    peripheralPart 3 a = M.peripheralMultiplicity (fun i => a (M.endClass i)) := by
  ext k
  by_cases h : k ∈ range M.endClass
  · obtain ⟨i, rfl⟩ := h
    rw [peripheralPart_apply, ite_eq_right (M.not_end_nonperipheralClass i),
        peripheralMultiplicity_at]
  rw [M.peripheralMultiplicity_else _ h]
  by_contra m
  obtain ⟨i, rfl⟩ := g.peripheralPart_cases (Finsupp.mem_support_iff.mpr m)
  obtain ⟨j, rfl⟩ := M.endEquiv.surjective i
  exact h ⟨j, rfl⟩

lemma peripheralMultiplicity_add (m q : Bool × Bool → ℕ) :
    M.peripheralMultiplicity (m + q) = M.peripheralMultiplicity m + M.peripheralMultiplicity q := by
  simp [peripheralMultiplicity, Finsupp.single_add, Finset.sum_add_distrib]

lemma label_endCircle [BoundaryClassification] (i) {r} (hr : r ∈ Ioo (0 : ℝ) 1) :
    label 3 (M.endCircle i r) = Finsupp.single (M.endClass i) 1 := by
  rw [(M.endCircle_essentialCurve i hr).label_eq, M.isotopyClass_endCircle i hr]
  rfl

/-- Any finite set of extras. -/
lemma label_peripheralCircles [BoundaryClassification] {D : Bool × Bool → Set ℝ}
    (d : ∀ i, D i ⊆ Ioo 0 1) (f : ∀ i, (D i).Finite)
    {m} (c : ∀ i, (D i).ncard = m i) :
    EssentialMulticurve 3 (M.peripheralCircles D) ∧ label 3 (M.peripheralCircles D) =
      M.peripheralMultiplicity m := by
  let inst (i) : Fintype (D i) := (f i).fintype
  have clean (i) (r : D i) := (M.endCircle_essentialCurve i (d i r.property)).essentialMulticurve
  have sep (i) : Pairwise (fun r s : D i => Disjoint (M.endCircle i r) (M.endCircle i s)) := by
    intro r s h
    rw [disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, e⟩
    exact h (Subtype.ext (M.endChart_inj (d i r.property) (d i s.property) e.symm).2.2)
  let u i := ⋃ r : D i, M.endCircle i r
  have clean' (i) : EssentialMulticurve 3 (u i) := EssentialMulticurve.iUnion (clean i) (sep i)
  have sep' : Pairwise (fun i j => Disjoint (u i) (u j)) := by
    intro i j h
    rw [disjoint_left]
    intro x g k
    obtain ⟨r, _, rfl⟩ := mem_iUnion.mp g
    obtain ⟨s, _, e⟩ := mem_iUnion.mp k
    exact h (M.endChart_inj (d i r.property) (d j s.property) e.symm).1
  have e : M.peripheralCircles D = ⋃ i, u i := by ext; simp [u,mem_peripheralCircles]
  rw [e, label_iUnion (fun i => (clean' i).toMulticurve) sep', peripheralMultiplicity,
      finsum_eq_sum_of_fintype]
  refine ⟨EssentialMulticurve.iUnion clean' sep', Finset.sum_congr rfl ?_⟩
  intro i _
  have one (r : D i) := M.label_endCircle i (d i r.property)
  dsimp only [u]
  rw [label_iUnion (fun r => (clean i r).toMulticurve) (sep i), ←c]
  simp [finsum_eq_sum_of_fintype, one]

lemma peripheralCircles_peripheralPart [BoundaryClassification] (g : CompatibleClasses 3 a)
    {D : Bool × Bool → Set ℝ}
    (d : ∀ i, D i ⊆ Ioo 0 1) (f : ∀ i, (D i).Finite)
    (c : ∀ i, (D i).ncard = a (M.endClass i)) :
    EssentialMulticurve 3 (M.peripheralCircles D) ∧ label 3 (M.peripheralCircles D) =
      peripheralPart 3 a := by
  rw [M.peripheralPart_eq g]
  exact M.label_peripheralCircles d f c

end PageCharts

lemma separate_points {ι α : Type*} [Finite ι] (m : ι → ℕ)
    {E : Set α} (h : E.Infinite) :
    ∃ D : ι → Set α, (∀ i, D i ⊆ E) ∧
      (∀ i, (D i).Finite) ∧ (∀ i, (D i).ncard = m i) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) := by
  classical
  have : Infinite E := h.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (m i))
  let f := Subtype.val ∘ Infinite.natEmbedding E ∘ Fin.val ∘ e
  have inj : Injective f := Subtype.val_injective.comp
    ((Infinite.natEmbedding E).injective.comp (Fin.val_injective.comp e.injective))
  refine ⟨fun i => range (f ∘ Sigma.mk i),
    fun i => range_subset_iff.mpr fun k => (Infinite.natEmbedding E _).property,
    fun _ => finite_range _, fun i => ?_, ?_⟩
  · dsimp only
    rw [←image_univ, ncard_image_of_injective]
    · simp
    · exact inj.comp (fun _ _ h => by cases h; rfl)
  · intro i j h
    rw [disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨l, w⟩
    exact h (congrArg Sigma.fst (inj w.symm))

lemma classParity_sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → ClassMultiplicity) (x : ℂ) :
    classParity n (∑ i ∈ s, f i) x = ∑ i ∈ s, classParity n (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [classParity_zero]
  | insert i s h ih => simp [h,classParity_add,ih]

lemma classParity_peripherals {n : ℕ} (h : n ≤ 3) (m : Option (Fin n) → ℕ) (i : Fin n) :
    classParity n (∑ k, Finsupp.single (boundaryClass k) (m k)) i.val =
      m none + m (some i) := by
  classical
  rw [classParity_sum]
  simp [classParity_single, enclosedPunctures_peripheral h, Fintype.sum_option]

namespace PageCharts
variable (M : PageCharts)

lemma classParity_peripheralMultiplicity (m : Bool × Bool → ℕ) (i : Fin 3) :
    classParity 3 (M.peripheralMultiplicity m) i.val =
      m (M.endEquiv.symm none) + m (M.endEquiv.symm (some i)) := by
  have eq : M.peripheralMultiplicity m =
      ∑ k, Finsupp.single (boundaryClass k) (m (M.endEquiv.symm k)) := by
    rw [← M.endEquiv.sum_comp]
    simp [peripheralMultiplicity, endClass]
  rw [eq, classParity_peripherals le_rfl]

end PageCharts

end

end OAI.Geometry.Manifold.PlanarMulticurve
