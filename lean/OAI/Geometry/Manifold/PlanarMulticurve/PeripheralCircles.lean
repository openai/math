import OAI.Geometry.Manifold.CircleCharts
import OAI.Geometry.Manifold.PlanarMulticurve.CurveClasses

/-!
Two twice-punctured disk charts cover the four-holed page. Annular coordinates realize prescribed
peripheral multiplicities.
-/

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

namespace PageCharts

def twicePuncturedDisk : Set ℂ := {z | ‖z‖ < 22 ∧ z ≠ -1 ∧ z ≠ 1}

def pole (i : Bool) : ℂ := if i then 1 else -1

def radiusAtHeight (b : Bool) (s : ℝ) : ℝ :=
  if b then 256 / (16 + s) else 16 + s

def annulusCoords (b : Bool) (p : Circle × ℝ) : ℂ :=
  radiusAtHeight b p.2 • (if b then (p.1 : ℂ) else (p.1 : ℂ)⁻¹)

end PageCharts

open PageCharts in
structure PageCharts where
  map : Bool → ℂ → ℂ
  oriented : ∀ b ⦃z⦄, z ∈ twicePuncturedDisk → Orientation.PreservesOrientationAt Orientation.complexOrientation Orientation.complexOrientation (map b) z
  sub : ∀ b, MapsTo (map b) twicePuncturedDisk (puncturedPlane 3)
  inj : ∀ b, InjOn (map b) twicePuncturedDisk
  overlap : ∀ ⦃z w⦄, z ∈ twicePuncturedDisk → w ∈ twicePuncturedDisk →
    (map false z = map true w ↔ z * w = 256)
  cover : ∀ ⦃x⦄, x ∈ puncturedPlane 3 → ∃ b, x ∈ map b '' twicePuncturedDisk

namespace PageCharts

variable (M : PageCharts)

def centralAnnulus (p : Circle × ℝ) : ℂ :=
  M.map false (annulusCoords false p)

def centralCircle (s : ℝ) : Set ℂ := range fun y => M.centralAnnulus (y, s)

def centralClass : CurveClass := isotopyClass 3 (M.centralCircle 0)

def endChart (i : Bool × Bool) (p : Circle × ℝ) : ℂ :=
  M.map i.1 (pole i.2 + p.2 • (p.1 : ℂ))

def endCircle (i : Bool × Bool) (r : ℝ) : Set ℂ :=
  range fun y => M.endChart i (y, r)

def peripheralCircles (D : Bool × Bool → Set ℝ) : Set ℂ :=
  ⋃ i, ⋃ r ∈ D i, M.endCircle i r

def Axial (γ : Set ℂ) (R : Set ℝ) (F : Set Circle) : Prop :=
  ∀ s ∈ R, ∀ y, M.centralAnnulus (y, s) ∈ γ ↔ y ∈ F

variable {s : ℝ} {z w : ℂ} {b : Bool}

lemma twicePuncturedDisk_open : IsOpen twicePuncturedDisk :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isClosed_singleton.isOpen_compl).inter isClosed_singleton.isOpen_compl)

lemma twicePuncturedDisk_iff : z ∈ twicePuncturedDisk ↔ ‖z‖ < 22 ∧ ∀ i, z ≠ pole i := by
  simp [twicePuncturedDisk, pole]

lemma norm_pole (i : Bool) : ‖pole i‖ = 1 := by cases i <;> simp [pole]

lemma mem_twicePuncturedDisk_of (l : 1 < ‖z‖) (u : ‖z‖ < 22) : z ∈ twicePuncturedDisk := by
  refine twicePuncturedDisk_iff.mpr ⟨u, ?_⟩
  rintro i rfl; rw [norm_pole] at l; exact lt_irrefl _ l

lemma radiusAtHeight_bounds (b : Bool) (hs : s ∈ Icc (-4 : ℝ) 4) :
    radiusAtHeight b s ∈ Ico (12 : ℝ) 22 := by
  obtain ⟨l, h⟩ := hs
  have p : 0 < 16+s := by linarith
  cases b
  · change 12 ≤ _ + s ∧ _ + s < 22
    constructor <;> linarith
  · exact ⟨(le_div_iff₀ p).mpr (by linarith), (div_lt_iff₀ p).mpr (by linarith)⟩

lemma radiusAtHeight_oriented (b : Bool) (hs : s ∈ Icc (-4 : ℝ) 4) : 0 < radiusAtHeight b s :=
  lt_of_lt_of_le (by norm_num) (radiusAtHeight_bounds b hs).1

lemma annulusCoords_norm (b : Bool) (y : Circle) (hs : s ∈ Icc (-4 : ℝ) 4) :
    ‖annulusCoords b (y, s)‖ = radiusAtHeight b s := by
  rw [annulusCoords, norm_smul, Real.norm_eq_abs, abs_of_pos (radiusAtHeight_oriented b hs)]
  cases b <;> simp

lemma annulusCoords_twicePuncturedDisk (b : Bool) (y : Circle) (hs : s ∈ Icc (-4 : ℝ) 4) :
    annulusCoords b (y, s) ∈ twicePuncturedDisk := by
  obtain ⟨l, h⟩ := radiusAtHeight_bounds b hs
  apply mem_twicePuncturedDisk_of <;> rw [annulusCoords_norm _ _ hs] <;> linarith

lemma map_annulusCoords (b : Bool) (y : Circle) (hs : s ∈ Icc (-4 : ℝ) 4) :
    M.map b (annulusCoords b (y, s)) = M.centralAnnulus (y, s) := by
  cases b
  · rfl
  have p := radiusAtHeight_oriented false hs
  change 0 < 16+s at p
  apply ((M.overlap (annulusCoords_twicePuncturedDisk false y hs)
        (annulusCoords_twicePuncturedDisk true y hs)).mpr ?_).symm
  have q : (16 + (s : ℂ)) ≠ 0 := by exact_mod_cast p.ne'
  have u : (y : ℂ) ≠ 0 := by simp
  simp [annulusCoords, radiusAtHeight, Complex.real_smul]
  field_simp

lemma centralAnnulus_mem (y : Circle) (hs : s ∈ Icc (-4 : ℝ) 4) :
    M.centralAnnulus (y, s) ∈ puncturedPlane 3 :=
  M.sub false (annulusCoords_twicePuncturedDisk false y hs)

lemma centralAnnulus_oriented (y : Circle) (hs : s ∈ Icc (-4 : ℝ) 4) :
    Orientation.PreservesOrientationAt (Orientation.leftFirst Orientation.circleOrientation
        Orientation.realOrientation) Orientation.complexOrientation M.centralAnnulus (y, s) := by
  have p := Orientation.negative_reflect_circ.negL.prod (Orientation.positive_real_add 16)
  rw [Orientation.rightFirst_neg_left] at p
  have q :=
    (p.pointwise (y, s)).comp (Orientation.positiveAt_polar y⁻¹ (radiusAtHeight_oriented false hs))
  exact q.comp (M.oriented false (annulusCoords_twicePuncturedDisk false y hs))

lemma centralAnnulus_one (hs : s ∈ Icc (-4 : ℝ) 4) {y y' : Circle}
    (e : M.centralAnnulus (y, s) = M.centralAnnulus (y', s)) : y = y' := by
  rw [←M.map_annulusCoords true _ hs, ←M.map_annulusCoords true _ hs] at e
  have eq :=
    M.inj true (annulusCoords_twicePuncturedDisk true _ hs)
      (annulusCoords_twicePuncturedDisk true _ hs) e
  exact Subtype.ext (smul_right_injective ℂ (radiusAtHeight_oriented true hs).ne' eq)

/-! ## Height -/

def heightOfRadius (b : Bool) (t : ℝ) : ℝ :=
  if b then 256 / max t 10 - 16 else t - 16

lemma heightOfRadius_continuous (b : Bool) : Continuous (heightOfRadius b) := by
  cases b
  · exact continuous_id'.sub continuous_const
  · exact (continuous_const.div (continuous_id'.max continuous_const)
      (fun _ => by positivity)).sub continuous_const

lemma heightOfRadius_radiusAtHeight (b : Bool) (hs : s ∈ Icc (-4 : ℝ) 4) :
    heightOfRadius b (radiusAtHeight b s) = s := by
  cases b
  · dsimp [heightOfRadius, radiusAtHeight]; ring
  change 256 / max (radiusAtHeight true s) 10 - 16 = s
  rw [max_eq_left ((by norm_num : (10 : ℝ) ≤ 12).trans (radiusAtHeight_bounds true hs).1)]
  change 256 / (256 / (16 + s)) - 16 = s
  rw [div_div_eq_mul_div]
  ring

lemma overlap_heightOfRadius (hz : z ∈ twicePuncturedDisk) (hw : w ∈ twicePuncturedDisk)
    (e : M.map false z = M.map true w) :
    heightOfRadius false ‖z‖ = heightOfRadius true ‖w‖ := by
  have h : ‖z‖ * ‖w‖ = 256 := by
    rw [←norm_mul, (M.overlap hz hw).mp e]; norm_num
  have p : 10 < ‖w‖ := by nlinarith [hz.1, norm_nonneg w]
  change ‖z‖ - 16 = 256 / max ‖w‖ 10 - 16
  rw [max_eq_left p.le, ← h, mul_div_cancel_right₀ _ (by linarith)]

private lemma height_exists :
    ∃ h : ℂ → ℝ, ∀ (b : Bool) (z : ℂ), z ∈ twicePuncturedDisk → h (M.map b z) =
      heightOfRadius b ‖z‖ := by
  have aux (x : ℂ) :
      ∃ t : ℝ, ∀ (b : Bool) (z : ℂ), z ∈ twicePuncturedDisk → M.map b z = x → t = heightOfRadius b ‖z‖ := by
    by_cases hx : x ∈ puncturedPlane 3
    · obtain ⟨b, z, hz, rfl⟩ := M.cover hx
      refine ⟨heightOfRadius b ‖z‖, ?_⟩
      intro c w hw e
      cases b <;> cases c
      · rw [M.inj false hw hz e]
      · exact M.overlap_heightOfRadius hz hw e.symm
      · exact (M.overlap_heightOfRadius hw hz e).symm
      · rw [M.inj true hw hz e]
    exact ⟨0, fun c w hw e => (hx (e ▸ M.sub c hw)).elim⟩
  choose h hh using aux
  exact ⟨h, fun b z hz => hh _ b z hz rfl⟩

def height : ℂ → ℝ := M.height_exists.choose

lemma height_map (b : Bool) (hz : z ∈ twicePuncturedDisk) :
    M.height (M.map b z) = heightOfRadius b ‖z‖ := M.height_exists.choose_spec b z hz

lemma height_continuous {x} (hx : x ∈ puncturedPlane 3) : ContinuousAt M.height x := by
  obtain ⟨b, z, hz, rfl⟩ := M.cover hx
  have f : Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (M.map b) z :=
    (M.oriented b hz).regular
  rw [ContinuousAt, ← f.map, tendsto_map'_iff, height_map _ _ hz]
  apply ((heightOfRadius_continuous b).comp (continuous_norm (E := ℂ))).continuousAt.tendsto.congr'
  filter_upwards [twicePuncturedDisk_open.mem_nhds hz] with w hw
  exact (M.height_map b hw).symm

lemma centralAnnulus_height (y : Circle) (hs : s ∈ Icc (-4 : ℝ) 4) :
    M.height (M.centralAnnulus (y, s)) = s := by
  rw [centralAnnulus, height_map _ _ (annulusCoords_twicePuncturedDisk _ _ hs),
      annulusCoords_norm _ _ hs, heightOfRadius_radiusAtHeight _ hs]

lemma centralAnnulus_inj {p q : Circle × ℝ} (hp : p.2 ∈ Icc (-4 : ℝ) 4)
    (hq : q.2 ∈ Icc (-4 : ℝ) 4) (e : M.centralAnnulus p = M.centralAnnulus q) : p = q := by
  obtain ⟨y, s⟩ := p
  obtain ⟨z, t⟩ := q
  have eq := congrArg M.height e
  rw [centralAnnulus_height _ _ hp, centralAnnulus_height _ _ hq] at eq
  change s = t at eq
  subst t
  exact Prod.ext (M.centralAnnulus_one hp e) rfl

lemma radiusAtHeight_test_p (hz : z ∈ twicePuncturedDisk) (s : ℝ) :
    ‖z‖ ≤ radiusAtHeight false s ↔ M.height (M.map false z) ≤ s := by
  rw [height_map _ _ hz]
  dsimp [radiusAtHeight, heightOfRadius]; constructor <;> intro <;> linarith

lemma radiusAtHeight_test_q (hz : z ∈ twicePuncturedDisk) (hs : s ∈ Icc (-4 : ℝ) 4) :
    ‖z‖ ≤ radiusAtHeight true s ↔ s ≤ M.height (M.map true z) := by
  rw [height_map _ _ hz]
  have l : 0 < 16+s := by linarith [hs.1]
  have u : 10 ≤ 256/(16+s) :=
    (by norm_num : (10 : ℝ) ≤ 12).trans (radiusAtHeight_bounds true hs).1
  dsimp [radiusAtHeight, heightOfRadius]
  rw [le_sub_iff_add_le, add_comm s 16, le_div_iff₀ (show 0 < max ‖z‖ 10 by positivity), mul_comm,
    ←le_div_iff₀ l, max_le_iff, and_iff_left u]

lemma reach_p {x} (hx : x ∈ puncturedPlane 3) (h : M.height x ≤ 4) :
    x ∈ M.map false '' twicePuncturedDisk := by
  obtain ⟨b, z, hz, rfl⟩ := M.cover hx
  cases b
  · exact ⟨z, hz, rfl⟩
  rw [height_map _ _ hz] at h
  dsimp [heightOfRadius] at h
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)] at h
  have l : 12 ≤ ‖z‖ := by
    rcases le_total ‖z‖ 10 with a|a
    · rw [max_eq_right a] at h; linarith
    · rw [max_eq_left a] at h; linarith
  have p : 0 < ‖z‖ := by linarith
  have m : 256 / z ∈ twicePuncturedDisk := by
    apply mem_twicePuncturedDisk_of
    · norm_num; rw [lt_div_iff₀ p]; linarith [hz.1]
    · norm_num; rw [div_lt_iff₀ p]; linarith
  exact ⟨_, m, (M.overlap m hz).mpr (div_mul_cancel₀ _ (norm_pos_iff.mp p))⟩

lemma reach_q {x} (hx : x ∈ puncturedPlane 3) (h : -4 ≤ M.height x) :
    x ∈ M.map true '' twicePuncturedDisk := by
  obtain ⟨b, z, hz, rfl⟩ := M.cover hx
  cases b
  case true => exact ⟨z,hz,rfl⟩
  rw [height_map _ _ hz] at h
  dsimp [heightOfRadius] at h
  have p : 0 < ‖z‖ := by linarith
  have m : 256 / z ∈ twicePuncturedDisk := by
    apply mem_twicePuncturedDisk_of
    · norm_num; rw [lt_div_iff₀ p]; linarith [hz.1]
    · norm_num; rw [div_lt_iff₀ p]; linarith
  refine ⟨_, m, ((M.overlap hz m).mpr ?_).symm⟩
  rw [mul_comm, div_mul_cancel₀ _ (norm_pos_iff.mp p)]

lemma centralAnnulus_reach {x} (hx : x ∈ puncturedPlane 3)
    (h : M.height x ∈ Icc (-4 : ℝ) 4) :
    ∃ y, M.centralAnnulus (y, M.height x) = x := by
  obtain ⟨z, hz, rfl⟩ := M.reach_p hx h.2
  rw [height_map _ _ hz] at h ⊢
  have p : ‖z‖ ≠ 0 := by
    have l := h.1
    dsimp [heightOfRadius] at l; linarith
  let y : Circle := ⟨‖z‖⁻¹ • z, by
    change ‖z‖⁻¹ • z ∈ Metric.sphere 0 1
    simp [norm_ne_zero_iff.mp p]⟩
  refine ⟨y⁻¹, congrArg (M.map false) ?_⟩
  dsimp [annulusCoords, radiusAtHeight, heightOfRadius]
  rw [show 16 + (‖z‖-16) = ‖z‖ by ring, inv_inv]
  exact smul_inv_smul₀ p z

lemma centralCircle_iff (hs : s ∈ Icc (-4 : ℝ) 4) {x} :
    x ∈ M.centralCircle s ↔ x ∈ puncturedPlane 3 ∧ M.height x = s := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨M.centralAnnulus_mem _ hs, M.centralAnnulus_height _ hs⟩
  · rintro ⟨hx, rfl⟩
    exact M.centralAnnulus_reach hx hs

/-! ## Leaf charts -/

variable {i : Bool × Bool} {r : ℝ}

lemma pole_separate {i j : Bool} (h : i ≠ j) :
    ‖pole i - pole j‖ = 2 := by
  cases i <;> cases j <;> norm_num [pole] at *

lemma pole_unique {i j : Bool} (h : ‖z - pole i‖ < 1)
    (g : ‖z - pole j‖ < 1) : i = j := by
  by_contra ne
  rw [norm_sub_rev] at h
  linarith [pole_separate ne, norm_sub_le_norm_sub_add_norm_sub (pole i) z (pole j)]

lemma pole_twicePuncturedDisk (i : Bool) (h : ‖z - pole i‖ ∈ Ioo (0 : ℝ) 1) :
    z ∈ twicePuncturedDisk := by
  obtain ⟨l, u⟩ := h
  rw [twicePuncturedDisk_iff]
  constructor
  · linarith [norm_le_norm_sub_add z (pole i), norm_pole i]
  · rintro j rfl
    have := pole_unique u (show ‖pole j - pole j‖ < 1 by simp)
    subst j
    simp at l

lemma branch_norm (i : Bool) (y : Circle) (hr : 0 ≤ r) :
    ‖pole i + r • (y : ℂ) - pole i‖ = r := by simp [abs_of_nonneg hr]

lemma branch_twicePuncturedDisk (i : Bool) (y : Circle) (hr : r ∈ Ioo (0 : ℝ) 1) :
    pole i + r • (y : ℂ) ∈ twicePuncturedDisk :=
  pole_twicePuncturedDisk i (by rw [branch_norm _ _ hr.1.le]; exact hr)

lemma endChart_mem (i : Bool × Bool) (y : Circle) (hr : r ∈ Ioo (0 : ℝ) 1) :
    M.endChart i (y, r) ∈ puncturedPlane 3 :=
  M.sub _ (branch_twicePuncturedDisk _ _ hr)

lemma endChart_oriented (i : Bool × Bool) (y : Circle) (hr : r ∈ Ioo (0 : ℝ) 1) :
    Orientation.PreservesOrientationAt (Orientation.rightFirst Orientation.circleOrientation
        Orientation.realOrientation) Orientation.complexOrientation (M.endChart i) (y, r) :=
  (Orientation.positiveAt_polar y hr.1).comp
    (((Orientation.positive_complex_add (pole i.2)).pointwise _).comp
      (M.oriented _ (branch_twicePuncturedDisk _ _ hr)))

lemma height_far (b : Bool) (hz : z ∈ twicePuncturedDisk) (h : ‖z‖ ≤ 2) :
    if b then 4 < M.height (M.map b z) else M.height (M.map b z) < -4 := by
  rw [height_map _ _ hz]
  cases b
  · dsimp [heightOfRadius]; linarith
  · norm_num [heightOfRadius, max_eq_right (show ‖z‖ ≤ 10 by linarith)]

lemma endChart_height (i : Bool × Bool) (y : Circle) (hr : r ∈ Ioo (0 : ℝ) 1) :
    if i.1 then 4 < M.height (M.endChart i (y, r)) else M.height (M.endChart i (y, r)) < -4 :=
  M.height_far _ (branch_twicePuncturedDisk _ _ hr) (by
    apply (norm_add_le _ _).trans
    rw [norm_pole, norm_smul, Real.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]
    linarith [hr.2])

lemma endChart_inj {j : Bool × Bool} {y t : Circle}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (e : M.endChart i (y, r) = M.endChart j (t, s)) :
    i = j ∧ y = t ∧ r = s := by
  obtain ⟨b, i⟩ := i
  obtain ⟨c, j⟩ := j
  have f : b = c := by
    have l := M.endChart_height (b, i) y hr
    have u := M.endChart_height (c, j) t hs
    rw [e] at l
    cases b <;> cases c <;> simp at l u ⊢ <;> linarith
  subst c
  have g := M.inj b (branch_twicePuncturedDisk i y hr) (branch_twicePuncturedDisk j t hs) e
  have v := branch_norm i y hr.1.le
  have w := branch_norm j t hs.1.le
  rw [g] at v
  have a := pole_unique (v.trans_lt hr.2) (w.trans_lt hs.2)
  subst j
  have rs := v.symm.trans w
  subst s
  exact ⟨rfl, Subtype.ext (smul_right_injective ℂ hr.1.ne' (add_left_cancel g)), rfl⟩

lemma overlap_large {c : Bool} (ne : b ≠ c)
    (hz : z ∈ twicePuncturedDisk) (hw : w ∈ twicePuncturedDisk) (e : M.map b z = M.map c w) :
    10 < ‖z‖ := by
  have g : z * w = 256 := by
    cases b <;> cases c
    · contradiction
    · exact (M.overlap hz hw).mp e
    · rw [mul_comm]; exact (M.overlap hw hz).mp e.symm
    · contradiction
  have h : ‖z‖ * ‖w‖ = 256 := by rw [← norm_mul, g]; norm_num
  nlinarith [hw.1, norm_nonneg z]

lemma pole_avoid {K : Set ℂ} (c : IsCompact K) (h : K ⊆ puncturedPlane 3) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ b i, ∀ z ∈ twicePuncturedDisk, M.map b z ∈ K → ε < ‖z - pole i‖ := by
  have aux (b i : Bool) :
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ K, ∀ z ∈ twicePuncturedDisk, M.map b z = x → ε < ‖z - pole i‖ := by
    apply c.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨d, w, hw, rfl⟩ := M.cover (h hx)
    have hp : 0 < ‖w - pole i‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr ((twicePuncturedDisk_iff.mp hw).2 i))
    obtain ⟨δ, hδ, l⟩ := exists_between (lt_min hp (by norm_num : (0 : ℝ) < 1))
    have g : Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (M.map d) w :=
      (M.oriented d hw).regular
    have t : ∀ᶠ y in 𝓝 (M.map d w),
        ∃ v ∈ twicePuncturedDisk, M.map d v = y ∧ δ < ‖v - pole i‖ := by
      apply g.lift
      have u : ∀ᶠ v in 𝓝 w, δ < ‖v - pole i‖ :=
        (isOpen_lt continuous_const (continuous_id'.sub continuous_const).norm).mem_nhds
          (lt_min_iff.mp l).1
      filter_upwards [twicePuncturedDisk_open.mem_nhds hw, u] with v hv hd
      exact ⟨v, hv, rfl, hd⟩
    filter_upwards [(eventually_lt_nhds hδ).prod_nhds t] with p hp'
    obtain ⟨f, v, hv, e, r⟩ := hp'
    intro z hz eq
    by_cases a : b = d
    · subst d
      rw [M.inj b hz hv (eq.trans e.symm)]
      exact f.trans r
    have k := M.overlap_large a hz hv (eq.trans e.symm)
    linarith [norm_le_norm_sub_add z (pole i), norm_pole i, (lt_min_iff.mp l).2]
  obtain ⟨ε, hε, t⟩ := (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1))).and
      ((eventually_all.mpr fun b => eventually_all.mpr fun i => aux b i).filter_mono
        nhdsWithin_le_nhds) |>.exists
  exact ⟨ε, hε, fun b i z hz h => t b i _ h z hz rfl⟩

lemma endCircle_avoid {K : Set ℂ} (c : IsCompact K) (h : K ⊆ puncturedPlane 3) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ i, ∀ r ∈ Ioc (0 : ℝ) ε, Disjoint K (M.endCircle i r) := by
  obtain ⟨ε, hε, t⟩ := M.pole_avoid c h
  refine ⟨ε, hε, ?_⟩
  intro i r hr
  rw [disjoint_right]
  rintro _ ⟨y, rfl⟩ hx
  have u := t i.1 i.2 _ (branch_twicePuncturedDisk i.2 y ⟨hr.1, hr.2.trans_lt hε.2⟩) hx
  rw [branch_norm _ _ hr.1.le] at u
  exact not_lt.mpr hr.2 u

lemma mem_peripheralCircles {D : Bool × Bool → Set ℝ} {x} :
    x ∈ M.peripheralCircles D ↔ ∃ i, ∃ r ∈ D i, x ∈ M.endCircle i r := by
  simp [peripheralCircles]

lemma peripheralCircles_avoid {K : Set ℂ} (c : IsCompact K) (h : K ⊆ puncturedPlane 3) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ D : Bool × Bool → Set ℝ,
      (∀ i, D i ⊆ Ioc 0 ε) → Disjoint K (M.peripheralCircles D) := by
  obtain ⟨ε, hε, t⟩ := M.endCircle_avoid c h
  refine ⟨ε, hε, fun D g => disjoint_left.mpr ?_⟩
  intro x hx u
  obtain ⟨i, r, hr, y⟩ := M.mem_peripheralCircles.mp u
  exact disjoint_left.mp (t i r (g i hr)) hx y

end PageCharts

end

end OAI.Geometry.Manifold.PlanarMulticurve

namespace OAI.Geometry.Manifold.PlanarMulticurve.PageCharts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Skein.FramedFamily PlanarIsotopy Skein.FramedCurve ExoticSphere.Pages.PlanarCurves
open Set Function Filter
open scoped _root_.Topology

variable (M : PageCharts)

def cut (b : Bool) : ℝ := if b then 1 else -1

def radius (b : Bool) := radiusAtHeight b (cut b)

def cutDisk (b : Bool) := closedDisk (radius b) ∩ twicePuncturedDisk

def cutCircle (b : Bool) (y : Circle) := annulusCoords b (y, cut b)

def face (b : Bool) := M.map b '' cutDisk b

def cutCurve (γ : Set ℂ) (b : Bool) := cutDisk b ∩ M.map b ⁻¹' γ

lemma cut_small (b : Bool) : cut b ∈ Icc (-1 : ℝ) 1 := by cases b <;> norm_num [cut]

lemma cut_mem (b : Bool) : cut b ∈ Icc (-4 : ℝ) 4 := by cases b <;> norm_num [cut]

lemma radius_bounds (b : Bool) : radius b ∈ Ico (12 : ℝ) 22 := radiusAtHeight_bounds b (cut_mem b)

lemma radius_one (b : Bool) : 1 < radius b := lt_of_lt_of_le (by norm_num) (radius_bounds b).1

lemma radius_oriented (b : Bool) : 0 < radius b := zero_lt_one.trans (radius_one b)

variable {b : Bool} {z : ℂ}

lemma mem_cutDisk : z ∈ cutDisk b ↔ z ∈ closedDisk (radius b) ∧ z ≠ -1 ∧ z ≠ 1 :=
 ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (mem_closedDisk.mp h.1).trans_lt (radius_bounds b).2, h.2⟩⟩

lemma return_cutDisk {c} (h : SeparatesPoles (radius b) c) : c ⊆ cutDisk b :=
 fun _ m => mem_cutDisk.mpr ⟨h.sub m,fun e => h.second.2 (e ▸ m),fun e => h.first.2 (e ▸ m)⟩

lemma lip_cutDisk : boundaryCircle (radius b) ⊆ cutDisk b := by
 intro z hz
 have e := mem_boundaryCircle.mp hz
 exact ⟨boundaryCircle_closedDisk hz, mem_twicePuncturedDisk_of (e.symm ▸ radius_one b)
     (e.symm ▸ (radius_bounds b).2)⟩

def orientAngle (b : Bool) (y : Circle) : Circle := if b then y else y⁻¹

lemma orientAngle_inv (b : Bool) (y : Circle) : orientAngle b (orientAngle b y) = y := by
  cases b <;> simp [orientAngle]

lemma annulusCoords_polarPoint (b y s) :
    annulusCoords b (y, s) = polarPoint (orientAngle b y) (radiusAtHeight b s) := by
  cases b <;> rfl

lemma cutCircle_eq (b y) : cutCircle b y = polarPoint (orientAngle b y) (radius b) :=
  annulusCoords_polarPoint ..

lemma cutCircle_lip (b y) : cutCircle b y ∈ boundaryCircle (radius b) :=
 mem_boundaryCircle.mpr (annulusCoords_norm b y (cut_mem b))

lemma cutCircle_cutDisk (b y) : cutCircle b y ∈ cutDisk b := lip_cutDisk (cutCircle_lip b y)

lemma cutCircle_inj (b : Bool) : Injective (cutCircle b) := by
 intro x y e; rw [cutCircle_eq, cutCircle_eq] at e
 exact (LeftInverse.injective (orientAngle_inv b))
    (Subtype.ext (smul_right_injective ℂ (radius_oriented b).ne' e))

lemma lip_cutCircle (h : z ∈ boundaryCircle (radius b)) : ∃ y, cutCircle b y = z := by
 obtain ⟨x, rfl⟩ := of_mem_boundaryCircle h
 exact ⟨orientAngle b x, by rw [cutCircle_eq, orientAngle_inv]⟩

lemma map_cutCircle (b y) : M.map b (cutCircle b y) = M.centralAnnulus (y, cut b) :=
 M.map_annulusCoords b y (cut_mem b)

lemma cutCircle_cutCurve {γ : Set ℂ} {y} :
    cutCircle b y ∈ M.cutCurve γ b ↔ M.centralAnnulus (y, cut b) ∈ γ := by
 rw [← M.map_cutCircle]
 exact ⟨fun h => h.2, fun h => ⟨cutCircle_cutDisk b y, h⟩⟩

lemma cutCurve_image (γ b) : M.map b '' (M.cutCurve γ b) = M.face b ∩ γ := by
 ext x; constructor
 · rintro ⟨z, ⟨m, h⟩, rfl⟩; exact ⟨⟨_, m, rfl⟩, h⟩
 · rintro ⟨⟨z, m, rfl⟩, h⟩; exact ⟨_, ⟨m, h⟩, rfl⟩

lemma face_p (h : z ∈ puncturedPlane 3) : z ∈ M.face false ↔ M.height z ≤ -1 := by
 constructor
 · rintro ⟨x, ⟨m, d⟩, rfl⟩
   exact (M.radiusAtHeight_test_p d _).mp (mem_closedDisk.mp m)
 intro l; obtain ⟨x, d, rfl⟩ := M.reach_p h (l.trans (by norm_num))
 exact ⟨_, ⟨mem_closedDisk.mpr ((M.radiusAtHeight_test_p d _).mpr l), d⟩, rfl⟩

lemma face_q (h : z ∈ puncturedPlane 3) : z ∈ M.face true ↔ 1 ≤ M.height z := by
 constructor
 · rintro ⟨x, ⟨m, d⟩, rfl⟩
   exact (M.radiusAtHeight_test_q d (cut_mem true)).mp (mem_closedDisk.mp m)
 intro l; obtain ⟨x, d, rfl⟩ := M.reach_q h ((by norm_num : (-4 : ℝ) ≤ 1).trans l)
 exact ⟨_, ⟨mem_closedDisk.mpr ((M.radiusAtHeight_test_q d (cut_mem true)).mpr l), d⟩, rfl⟩

lemma small_big {s} (h : s ∈ Icc (-1 : ℝ) 1) : s ∈ Icc (-4 : ℝ) 4 :=
 Icc_subset_Icc (by norm_num) (by norm_num) h

lemma face_or_centralAnnulus (h : z ∈ puncturedPlane 3) :
    (∃ b, z ∈ M.face b) ∨
    (∃ s ∈ Icc (-1 : ℝ) 1, ∃ y, M.centralAnnulus (y, s) = z) := by
 rcases le_total (M.height z) (-1) with l|l
 · exact Or.inl ⟨_, (M.face_p h).mpr l⟩
 rcases le_total 1 (M.height z) with u|u
 · exact Or.inl ⟨_, (M.face_q h).mpr u⟩
 exact Or.inr ⟨_, ⟨l, u⟩, M.centralAnnulus_reach h (small_big ⟨l, u⟩)⟩

def NormalPosition : Prop :=
 ∀ ⦃lab : ClassMultiplicity⦄, CompatibleClasses 3 lab → 0 < minIntersections 3 M.centralClass lab →
 ∀ ⦃Q : Set ℂ⦄, SeparatesPoles (radius true) Q →
 ∃ (γ : Set ℂ) (F : Set Circle), EssentialMulticurve 3 γ ∧ label 3 γ = nonperipheralPart 3 lab ∧
    F.Finite ∧ F.ncard = minIntersections 3 M.centralClass lab ∧
    M.Axial γ (Icc (-1 : ℝ) 1) F ∧
    (∀ b, ComponentsSeparatePoles (radius b) (M.cutCurve γ b) ∧
          (∀ y, cutCircle b y ∈ M.cutCurve γ b ↔ y ∈ F)) ∧
    Q ∈ components (M.cutCurve γ true)

def cutAngles (b : Bool) (s : Set ℂ) := (cutCircle b) ⁻¹' s

lemma cutCircle_cutAngles (b : Bool) (s) :
    cutCircle b '' cutAngles b s = s ∩ boundaryCircle (radius b) := by
 ext z
 constructor
 · rintro ⟨y, m, rfl⟩; exact ⟨m, cutCircle_lip b y⟩
 · rintro ⟨m, h⟩; obtain ⟨y, rfl⟩ := lip_cutCircle h; exact ⟨_, m, rfl⟩

lemma cutAngles_cutCurve {γ F} (h : M.Axial γ (Icc (-1 : ℝ) 1) F) (b) :
    cutAngles b (M.cutCurve γ b) = F :=
 Set.ext fun y => M.cutCircle_cutCurve.trans (h _ (cut_small b) y)

lemma cutAngles_card {s} (h : ComponentsSeparatePoles (radius b) s) :
    (cutAngles b s).ncard = 2 * (components s).ncard := by
 rw [← InjOn.ncard_image (cutCircle_inj b).injOn, cutCircle_cutAngles, h.ncard]
 rfl

lemma cutAngles_single {s} (h : ComponentsSeparatePoles (radius b) s)
    (m : (cutAngles b s).ncard = 2) :
    SeparatesPoles (radius b) s ∧ components s = {s} := by
 rw [cutAngles_card h] at m
 obtain ⟨c, e⟩ := ncard_eq_one.mp (show (components s).ncard = 1 by omega)
 have k : c ∈ components s := e.symm.subset rfl
 have eq : c = s := by
   apply Subset.antisymm
   · obtain ⟨_, _, rfl⟩ := k; exact connectedComponentIn_subset _ _
   intro z hz
   have f : connectedComponentIn s z = c := e.subset (mem_image_of_mem _ hz)
   exact f.subset (mem_connectedComponentIn hz)
 subst c
 exact ⟨h.separatesPoles_arc _ k, e⟩

end

end OAI.Geometry.Manifold.PlanarMulticurve.PageCharts
