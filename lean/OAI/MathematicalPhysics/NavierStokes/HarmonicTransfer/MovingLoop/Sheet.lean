module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength
public import OAI.Analysis.AsymptoticField.OpenImage
import OAI.Analysis.AsymptoticField.Implicit
import OAI.Analysis.AsymptoticField.Taylor

/-!
# Straight transversal sheets

A4. Local geometry of the physical-height chart and the cubic to
area coordinates. We invert on the open tube of radius `‖r‖` itself,
onto the open area tube with squared radius.

We also read back the imposed velocity. In the moving area chart
its relative tangential component per arclength is `vstar`. There is
then no freedom left in its transversal component: it is given
by a primitive, using incompressibility. See `move_chartY`. We get
jet bounds on these, with crucial gains at small radii.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.MovingLoop

open Analysis.AsymptoticField Set Meridian
open scoped FastCol

namespace Sheet

variable [Scale]

/-! ## Preliminaries -/

abbrev Box := Plane × 𝓡

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {S : Set X} {x : X} {f j : X → Plane} {A B : ℝ}

theorem jet_wedge (hf : JetBound S f x A) (hj : JetBound S j x B) :
    JetBound S (fun y => wedge (f y) (j y)) x (A * B) :=
  ((hf.fst.mul hj.snd).sub (hf.snd.mul hj.fst)).mono (max_le le_rfl le_rfl)

theorem jet_dot (hf : JetBound S f x A) (hj : JetBound S j x B) :
    JetBound S (fun y => Meridian.dot (f y) (j y)) x (A * B) :=
  ((hf.fst.mul hj.fst).add (hf.snd.mul hj.snd)).mono (max_le le_rfl le_rfl)

theorem jet_sub_of_sq {u : X → 𝓡} {c : 𝓡} (h : JetBound S u x 1)
    (hp : 0 ≤ u x) (hc : 0 < c) (hc' : ‖c‖ = 1) (k : JetBound S (fun y => u y ^ 2 - c ^ 2) x A) :
    JetBound S (fun y => u y - c) x A := by
  have p : JetBound S (fun y => u y + c) x 1 := (h.add (.const _)).mono (by simp [hc'])
  have lo : 1 ≤ ‖u x + c‖ := hc'.symm.trans_le (norm_mono hc.le (le_add_of_nonneg_left hp))
  have nz := (add_pos_of_nonneg_of_pos hp hc).ne'
  refine ((k.div p nz lo).mono (by simp)).congr ?_
  filter_upwards [p.reg.diff.continuousAt.eventually_ne nz] with y hy
  rw [eq_div_iff hy]
  ring

end

/-- Positivity and sharp size persist under a smaller perturbation. -/
theorem pos_norm {x y : 𝓡} (hx : 0 < x) (h : ‖y - x‖ < ‖x‖) :
    0 < y ∧ ‖y‖ = ‖x‖ :=
  ⟨col_pos hx.le h, um_eq_of_near h⟩

theorem dot_nonneg (v : Plane) : 0 ≤ Meridian.dot v v :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-! ## By height -/

variable [MovingLoop]
variable [Wind]

/-- Transversality factor. -/
def d (p : Plane) := wedge (nu p) (tangent p)

/-- Rotation coefficient for the chosen elastic transversal. -/
def k (p : Plane) := wedge (nu p) (dirDerivWithin univ (0, 1) nu p) / g p

theorem area (p : Plane) (h : 𝓡) :
    areaY (p, h) =
      r p * d p * h + (r p * k p + (nu p).1 * d p) * h ^ 2 / 2 +
        (nu p).1 * k p * h ^ 3 / 3 := rfl

theorem area_zero (p : Plane) : areaY (p, 0) = 0 := by simp [area]

variable [Params] [Room]

theorem jet_d (p) : JetBound (cap p) d p 1 :=
  (jet_wedge (Room.jet_nu p) (jet_tangent p)).mono (by simp)

theorem jet_k (p) : JetBound (cap p) k p 1 :=
  let j := Room.jet_nu p
  ((jet_wedge j (jet_dirDerivWithin_label_dir j)).div (jet_g p) (g_pos p).ne' le_rfl).mono (by trop)

theorem d_ok (p) : 0 < d p ∧ ‖d p‖ = 1 :=
  ⟨(half_pos zero_lt_one).trans_le (Room.det_nu p), norm_wedge_nu_tangent p⟩

theorem regular_chart : Regular chart :=
  (regular_Y.after RegularOn.id.fst).add
    (RegularOn.id.snd.smul (Room.regular_nu.after RegularOn.id.fst))

theorem regular_area : Regular areaY := by
  have hd : Regular tangent := regular_tangent
  have hn := Room.regular_nu
  have hx := hn.cd uniqueDiffOn_univ (0, 1)
  have j : Regular d := (hn.fst.mul hd.snd).sub (hn.snd.mul hd.fst)
  have m : Regular k := ((hn.fst.mul hx.snd).sub (hn.snd.mul hx.fst)).div regular_g
    (fun _ _ => (g_pos _).ne')
  have p : Regular (fun w : Box => w.1) := RegularOn.id.fst
  have h : Regular (fun w : Box => w.2) := RegularOn.id.snd
  have mid := ((regular_r.mul m).add (hn.fst.mul j)).after p
  exact ((((regular_r.mul j).after p).mul h).add
    ((mid.mul (h.pow 2)).div (.const 2) (by norm_num))).add
      ((((hn.fst.mul m).after p).mul (h.pow 3)).div (.const 3) (by norm_num))

/-- The signed cross-section Jacobian in physical height and arclength. -/
theorem slope (p h) :
    dirDerivWithin univ (0, 1) areaY (p, h) = (chart (p, h)).1 * (d p + h * k p) := by
  rw [← (regular_area.atPoint (x := (p, h))).dirDerivWithin_right]
  simp_rw [area]
  apply HasRegularDerivAlongAt.eqn
  jets
  simp [chart, r]
  ring

theorem dirDerivWithin_chart (p : Plane) (h) (a : Plane) (b) :
    dirDerivWithin univ (a, b) chart (p, h) =
    dirDerivWithin univ a Y p + (b • nu p + h • dirDerivWithin univ a nu p) := by
  exact ((HasRegularDerivAlongAt.id.fst.after Y regular_Y.atPoint).add
    (HasRegularDerivAlongAt.id.snd.smul
      (HasRegularDerivAlongAt.id.fst.after nu Room.regular_nu.atPoint))).eqn

theorem dirDerivWithin_areaY (w) :
    dirDerivWithin univ (0, 1) areaY w =
      (chart w).1 * wedge (nu w.1) (dirDerivWithin univ ((0, 1), 0) chart w) / g w.1 := by
  obtain ⟨p, h⟩ := w
  rw [slope, dirDerivWithin_chart, zero_smul, zero_add]
  unfold d tangent k
  simp only [wedge_add_right, wedge_smul_right]
  ring

theorem chart_ok {w} (hw : w ∈ heightTube) :
    0 < (chart w).1 ∧ ‖(chart w).1‖ = ‖r w.1‖ := by
  change ‖w.2‖ < ‖r w.1‖ at hw
  refine pos_norm (Room.r_pos w.1) ?_
  change ‖r w.1 + w.2 * (nu w.1).1 - r w.1‖ < _
  rw [add_sub_cancel_left]
  trop [hw, (Room.jet_nu w.1).fst.norm]

theorem slope_ok {w} (hw : w ∈ heightTube) :
    0 < dirDerivWithin univ (0, 1) areaY w ∧ ‖dirDerivWithin univ (0, 1) areaY w‖ = ‖r w.1‖ := by
  obtain ⟨p, h⟩ := w
  obtain ⟨a, b⟩ := chart_ok hw
  change ‖h‖ < ‖r p‖ at hw
  obtain ⟨c, e⟩ := d_ok p
  have diff : ‖d p + h * k p - d p‖ < ‖d p‖ := by
    rw [add_sub_cancel_left]
    trop [hw, e, Room.r_upper p, (jet_k p).norm]
  obtain ⟨i, j⟩ := pos_norm c diff
  rw [slope, norm_mul, b, j, e, mul_one]
  exact ⟨mul_pos a i, rfl⟩

theorem pos_chart {w} (hw : w ∈ heightTube) : 0 < (chart w).1 :=
  (chart_ok hw).1

theorem pos_dirDerivWithin_areaY {w} (hw : w ∈ heightTube) : 0 < dirDerivWithin univ (0, 1) areaY w :=
  (slope_ok hw).1

/-! ## Inversion -/

private theorem area_line (p) :
    ScalarLine.Line (fun h => areaY (p, h)) (fun h => dirDerivWithin univ (0, 1) areaY (p, h)) :=
  ⟨regular_right regular_area p, fun h => hasDerivAt_dirDerivWithin_right
    (p := (p, h)) regular_area.atPoint.diff⟩

private theorem area_mvt {p h h'} (hh : (p, h) ∈ heightTube) (hh' : (p, h') ∈ heightTube) :
    ∃ g, 0 < g ∧ ‖g‖ = ‖r p‖ ∧ areaY (p, h') - areaY (p, h) = g * (h' - h) := by
  obtain ⟨x, hx, e⟩ := (area_line p).mvt' h h'
  have hr : ‖x‖ < ‖r p‖ := (col_between_max hx).trans_lt (max_lt hh hh')
  obtain ⟨a, b⟩ := slope_ok (w := (p, x)) hr
  exact ⟨_, a, b, e⟩

theorem area_strict (p) : StrictMonoOn (fun h => areaY (p, h)) {h | ‖h‖ < ‖r p‖} := by
  intro h hh h' hh' l
  obtain ⟨_, pos, -, e⟩ := area_mvt (p := p) hh hh'
  rw [← sub_pos, e]
  exact mul_pos pos (sub_pos.mpr l)

theorem norm_areaY_sub {p h h'} (hh : (p, h) ∈ heightTube) (hh' : (p, h') ∈ heightTube) :
    ‖areaY (p, h) - areaY (p, h')‖ = ‖r p‖ * ‖h - h'‖ := by
  obtain ⟨_, -, n, e⟩ := area_mvt hh' hh
  rw [e, norm_mul, n]

theorem zero_h (p) : (p, 0) ∈ heightTube :=
  show ‖(0 : 𝓡)‖ < ‖r p‖ by simpa using r_norm_pos p

theorem norm_area {w} (hw : w ∈ heightTube) :
    ‖areaY w‖ = ‖r w.1‖ * ‖w.2‖ := by
  obtain ⟨p, h⟩ := w
  simpa [area_zero] using norm_areaY_sub hw (zero_h p)

theorem area_mem {w} (hw : w ∈ heightTube) : (w.1, areaY w) ∈ areaTube := by
  change ‖areaY w‖ < ‖r w.1‖ ^ 2
  rw [norm_area hw, sq]
  exact mul_lt_mul_of_pos_left hw (r_norm_pos _)

theorem height_open : OpenRep heightTube := by
  let q (w : Box) := w.2 / r w.1
  have hq : Regular q :=
    RegularOn.id.snd.div (regular_r.after RegularOn.id.fst) (fun w _ => (Room.r_pos _).ne')
  have eq : heightTube = q ⁻¹' Metric.ball 0 1 := by
    ext w
    simp [heightTube, q, div_lt_one (r_norm_pos w.1)]
  rw [eq]
  exact (OpenRep.ball ..).preimage hq.ni

omit [Wind] [Params] [Room] in
theorem areaTube_open : IsOpen areaTube := by
  have hf := continuousOn_univ.mp regular_r.continuousOn
  exact isOpen_lt continuous_snd.norm ((hf.comp continuous_fst).norm.pow 2)

theorem zero_mem_areaTube (p) : (p, 0) ∈ areaTube := by
  simpa [area_zero] using area_mem (zero_h p)

theorem height_ok {w} (hw : w ∈ areaTube) :
    (w.1, height w) ∈ heightTube ∧ areaY (w.1, height w) = w.2 := by
  obtain ⟨p, y⟩ := w
  change ‖y‖ < ‖r p‖ ^ 2 at hw
  change ‖height (p, y)‖ < ‖r p‖ ∧ areaY (p, height (p, y)) = y
  apply Classical.epsilon_spec (p := fun h => ‖h‖ < ‖r p‖ ∧ areaY (p, h) = y)
  exact ScalarLine.image_contains (area_line p).reg.ni (area_zero p) (r_norm_pos p)
    (area_strict p).monotoneOn (fun x h => (norm_area (w := (p, x)) h).ge) (by rwa [← sq])

theorem height_mem {w} (hw : w ∈ areaTube) : (w.1, height w) ∈ heightTube :=
  (height_ok hw).1

theorem areaY_height {w} (hw : w ∈ areaTube) : areaY (w.1, height w) = w.2 :=
  (height_ok hw).2

theorem height_area {w} (hw : w ∈ heightTube) : height (w.1, areaY w) = w.2 :=
  let h := area_mem hw
  (area_strict w.1).injOn (height_mem (w := (w.1, areaY w)) h) hw (areaY_height h)

theorem height_zero (p) : height (p, 0) = 0 := by
  simpa [area_zero] using height_area (zero_h p)

theorem height_distance {p a b} (ha : (p, a) ∈ areaTube) (hb : (p, b) ∈ areaTube) :
    ‖r p‖ * ‖height (p, a) - height (p, b)‖ = ‖a - b‖ := by
  rw [← norm_areaY_sub (p := p) (height_mem ha) (height_mem hb), areaY_height ha,
    areaY_height hb]

theorem height_size {p a} (ha : (p, a) ∈ areaTube) :
    ‖r p‖ * ‖height (p, a)‖ = ‖a‖ := by
  simpa [height_zero] using height_distance ha (zero_mem_areaTube p)

theorem reg_height : RegularOn height areaTube := by
  let f (w : Box) := (w.1, areaY w)
  have hf : RegularOn f heightTube :=
    (RegularOn.id.fst.prod regular_area).onSet
  have sub : areaTube ⊆ f '' heightTube :=
    fun w hw => ⟨(w.1, height w), (height_ok hw).1, Prod.ext rfl (height_ok hw).2⟩
  refine (hf.descend ?_ height_open ?_).mono sub
  · exact RegularOn.id.snd.congr (fun w hw => height_area hw)
  rintro ⟨p, h⟩ hw
  refine bijective_fderiv_fiber (p := Function.curry areaY) regular_area.atPoint.diff
    (bijective_fderiv_of_deriv_ne ?_)
  exact ((area_line p).hd h).deriv.trans_ne (slope_ok hw).1.ne'

theorem reg_chartY : RegularOn chartY areaTube :=
  regular_chart.after (RegularOn.id.fst.prod reg_height)

theorem reg_vert : RegularOn vert areaTube :=
  reg_chartY.cds_univ areaTube_open [_]

/-- Derivative of the inversion argument. -/
private theorem liftCD {w} (hw : w ∈ areaTube) (v) :
    HasRegularDerivAlongAt w v (fun z => (z.1, height z)) (v.1, dirDerivWithin univ v height w) :=
  HasRegularDerivAlongAt.id.fst.prod ((reg_height.regAt (areaTube_open.mem_nhds hw)).cdat v)

theorem dirDerivWithin_height {w} (hw : w ∈ areaTube) :
    dirDerivWithin univ (0, 1) height w = (dirDerivWithin univ (0, 1) areaY (w.1, height w))⁻¹ := by
  have h := ((liftCD hw (0, 1)).after areaY regular_area.atPoint).eqn
  have e : (fun z => areaY (z.1, height z)) =ᶠ[nhds w] fun z => z.2 :=
    Filter.eventually_of_mem (areaTube_open.mem_nhds hw) (fun _ hz => (height_ok hz).2)
  set a := dirDerivWithin univ (0, 1) height w
  change _ = dirDerivWithin univ (0, a) areaY _ at h
  rw [dirDerivWithin_univ, e.fderiv_eq, ← dirDerivWithin_univ, HasRegularDerivAlongAt.id.snd.eqn,
    show ((0 : Plane), a) = a • ((0, 1) : Box) by simp, dirDerivWithin_smul_dir] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem dirDerivWithin_chartY {w} (hw : w ∈ areaTube) (v) :
    dirDerivWithin univ v chartY w =
    dirDerivWithin univ (v.1, dirDerivWithin univ v height w) chart (w.1, height w) :=
  ((liftCD hw v).after chart regular_chart.atPoint).eqn

theorem vert_eq {w} (hw : w ∈ areaTube) :
    vert w = (dirDerivWithin univ (0, 1) areaY (w.1, height w))⁻¹ • nu w.1 := by
  rw [vert, dirDerivWithin_chartY hw, dirDerivWithin_chart, dirDerivWithin_height hw]
  simp [dirDerivWithin]

/-- In label-area coordinates the Jacobian of the area chart loses all dependence
on the through-film coordinate. -/
theorem det_chartY {w} (hw : w ∈ areaTube) :
    (chartY w).1 * wedge (vert w) (dirDerivWithin univ ((0, 1), 0) chartY w) = g w.1 := by
  rw [vert_eq hw, wedge_smul_left, mul_left_comm,
    inv_mul_eq_iff_eq_mul₀ (slope_ok (height_ok hw).1).1.ne',
    dirDerivWithin_chartY hw, dirDerivWithin_areaY, div_mul_cancel₀ _ (g_pos w.1).ne']
  unfold chartY
  rw [dirDerivWithin_chart, dirDerivWithin_chart]
  simp

theorem chartY_zero (p) : chartY (p, 0) = Y p := by
  simp [chartY, height_zero, chart]

theorem dirDerivWithin_chartY_zero (p a) :
    dirDerivWithin univ (a, 0) chartY (p, 0) = dirDerivWithin univ a Y p := by
  rw [← (reg_chartY.regAt (areaTube_open.mem_nhds (zero_mem_areaTube p))).dirDerivWithin_left,
    show (fun q => chartY (q, 0)) = Y from funext chartY_zero]

end Sheet

export Sheet (regular_chart pos_chart areaTube_open reg_height height_zero height_mem
  norm_areaY_sub areaY_height dirDerivWithin_areaY pos_dirDerivWithin_areaY reg_chartY det_chartY
  height_distance height_size zero_mem_areaTube)

namespace Sheet
variable [Scale]

/-! ## Jets

Height counted at radius scale, area at radius squared. In particular
we retain the gain in the first component of `chartY`. Where the radius
is small the transversal is exactly radial: then all height corrections
in the axial component vanish, even as Taylor germs.
-/

variable [MovingLoop]

theorem zero_cap (p) : 0 ∈ cap p := by simp [cap]

def heightCap (w : Box) := cap w.1 ×ˢ {h : 𝓡 | ‖h‖ ≤ ‖r w.1‖}
def areaCap (w : Box) := cap w.1 ×ˢ {y : 𝓡 | ‖y‖ ≤ ‖r w.1‖ ^ 2}

theorem area_base (w) : PositiveOrderJetBound (areaCap w) Prod.fst w (cap w.1) :=
  positiveOrderJetBound_fst (zero_cap _) (fun _ h => h.1)

theorem area_linear (w) :
    PositiveOrderJetBound (areaCap w) Prod.snd w {y | ‖y‖ ≤ ‖r w.1‖ ^ 2} :=
  positiveOrderJetBound_snd (by simp) (fun _ h => h.2)

variable [Wind] [Params] [Room]

theorem jet_areaY {w} (hw : w ∈ heightTube) :
    JetBound (heightCap w) areaY w (‖r w.1‖ ^ 2) := by
  have h : JetBound (heightCap w) Prod.snd w ‖r w.1‖ :=
    (positiveOrderJetBound_snd (by simp) (fun _ h => h.2)).cjet (le_of_lt hw)
  have b : PositiveOrderJetBound (heightCap w) Prod.fst w (cap w.1) :=
    positiveOrderJetBound_fst (zero_cap _) (fun _ h => h.1)
  rw [show areaY = _ from funext (fun w => area w.1 w.2)]
  jets [(Room.jet_r _).comp b, (jet_d _).comp b, (jet_k _).comp b, (Room.jet_nu _).comp b]
  all_goals first | rfl | positivity | trop [Room.r_upper w.1]

theorem jet_height {w} (hw : w ∈ areaTube) :
    JetBound (areaCap w) height w ‖r w.1‖ := by
  have h := (height_ok hw).1
  have j := jet_areaY h
  have hi := reg_height.regAt (areaTube_open.mem_nhds hw)
  have e := (area_linear w).congr (g := fun z => areaY (z.1, height z))
    (Filter.eventually_of_mem (areaTube_open.mem_nhds hw) (fun _ hz => (height_ok hz).2))
  refine (PositiveOrderJetBound.implicit_vertical hi (area_base w) j.map e (by simp)
    (fun _ ha _ hb => um_sub ha hb) (by simp) ?_).cjet (le_of_lt h)
  intro v hv
  rw [show ((0, v) : Box) = v • ((0, 1) : Box) by ext <;> simp, dirDerivWithin_smul_dir] at hv
  simp only [mem_ofPred, smul_eq_mul] at hv ⊢
  trop [hv, r_norm_pos w.1, (slope_ok h).2]

def offset (w : Box) := height w • nu w.1

theorem jet_offset {w} (hw : w ∈ areaTube) :
    JetBound (areaCap w) offset w ‖r w.1‖ :=
  ((jet_height hw).smul ((Room.jet_nu _).comp (area_base w))).mono (by simp)

theorem jet_chartY {w} (hw : w ∈ areaTube) :
    JetBound (areaCap w) chartY w 1 :=
  (((Room.jet_Y _).comp (area_base w)).add (jet_offset hw)).mono
    (max_le le_rfl (Room.r_upper _))

theorem jet_chartY_r {w} (hw : w ∈ areaTube) :
    JetBound (areaCap w) (fun z => (chartY z).1) w ‖r w.1‖ :=
  (((Room.jet_r _).comp (area_base w)).add (jet_offset hw).fst).mono (max_le le_rfl le_rfl)

theorem narrow {w : Box} (h : ‖r w.1‖ < 1) :
    (fun z => (chartY z).2) =ᶠ[nhds w] fun z => (Y z.1).2 := by
  have hc : Continuous (fun w : Box => ‖r w.1‖) :=
    ((continuousOn_univ.mp regular_r.continuousOn).comp continuous_fst).norm
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with z hz
  simp [chartY, chart, Room.nu_narrow hz]

theorem narrow_dirDerivWithin {w : Box} (hw : w ∈ areaTube) (h : ‖r w.1‖ < 1) (v : Box) :
    (fun z => (dirDerivWithin univ v chartY z).2) =ᶠ[nhds w]
      fun z => (dirDerivWithin univ v.1 Y z.1).2 := by
  have hn := (narrow h).fderiv (𝕜 := 𝓡)
  filter_upwards [hn, areaTube_open.mem_nhds hw] with z hz hy
  have a := (reg_chartY.regAt (areaTube_open.mem_nhds hy)).cdat v
  have b : HasRegularDerivAlongAt z v _ _ := HasRegularDerivAlongAt.id.fst.after Y regular_Y.atPoint
  rw [← a.snd.eqn, ← b.snd.eqn, dirDerivWithin_univ, dirDerivWithin_univ, hz]

theorem jet_vert_r {w} (hw : w ∈ areaTube) :
    JetBound (areaCap w) (fun z => (vert z).1) w ‖r w.1‖⁻¹ := by
  have hm : r w.1 ^ 2 • ((0, 1) : Box) ∈ areaCap w :=
    ⟨by simpa using zero_cap w.1, by simp⟩
  refine (((jet_chartY_r hw).dirDerivWithin_of_smul_mem (pow_ne_zero _ (Room.r_pos _).ne') hm).mono
    (by trop)).congr ?_
  filter_upwards [areaTube_open.mem_nhds hw] with z hz
  exact ((reg_chartY.regAt (areaTube_open.mem_nhds hz)).cdr.dirDerivWithin_fst _).symm

theorem narrow_vert {w} (hw : w ∈ areaTube) (h : ‖r w.1‖ < 1) :
    (fun z => (vert z).2) =ᶠ[nhds w] fun _ => 0 :=
  (narrow_dirDerivWithin hw h (0, 1)).trans
    (Filter.Eventually.of_forall (fun _ => by simp [dirDerivWithin]))

theorem jet_vert_z {w} (hw : w ∈ areaTube) :
    JetBound (areaCap w) (fun z => (vert z).2) w ‖r w.1‖ := by
  rcases (Room.r_upper w.1).lt_or_eq with h | h
  · exact ((JetBound.const 0).congr (narrow_vert hw h)).mono (by simp)
  · have hm : (0, 1) ∈ areaCap w := ⟨zero_cap _, by simp [h]⟩
    exact ((jet_chartY hw).cd hm).snd.mono (by rw [h])

theorem jet_vert {w} (hw : w ∈ areaTube) :
    JetBound (areaCap w) vert w ‖r w.1‖⁻¹ :=
  ((jet_vert_r hw).prod (jet_vert_z hw)).mono (by trop [Room.r_upper w.1, r_norm_pos w.1])

end Sheet

namespace Sheet
variable [Scale]

/-! ## The pullback flux identity -/

namespace Flux

def t : Box := ((1, 0), 0)
def x : Box := ((0, 1), 0)
def y : Box := (0, 1)

variable [MovingLoop] [Wind]

/-- Chart motion relative to imposed wind. -/
def A (w : Box) := dirDerivWithin univ t chartY w - u (w.1.1, chartY w)
/-- Contract `A` into the area form, pull back, evaluate on `a`. -/
def J (a : Box) (w : Box) := (chartY w).1 * wedge (A w) (dirDerivWithin univ a chartY w)
def vol (w : Box) := (chartY w).1 * wedge (dirDerivWithin univ y chartY w)
    (dirDerivWithin univ x chartY w)

variable [Params] [hr : Room]
include hr

theorem reg_A : RegularOn A areaTube :=
  (reg_chartY.cds_univ areaTube_open [t]).sub
    (Room.regular_u.after (RegularOn.id.fst.fst.prod reg_chartY))

theorem reg_J (a) : RegularOn (J a) areaTube :=
  let j := reg_chartY.cds_univ areaTube_open [a]
  reg_chartY.fst.mul ((reg_A.fst.mul j.snd).sub (reg_A.snd.mul j.fst))

omit [Params] hr in
theorem J_y : J y = vstar := by
  funext w
  change _ * wedge (dirDerivWithin univ t chartY w - _) (vert w) =
    (chartY w).1 * wedge _ (_ - dirDerivWithin univ t chartY w)
  congr 1
  simp only [wedge, Prod.fst_sub, Prod.snd_sub]
  ring

theorem A_zero (p) : A (p, 0) = 0 := by
  rw [A, chartY_zero, t, dirDerivWithin_chartY_zero, Room.move_Y]
  exact sub_self _

theorem J_zero (a p) : J a (p, 0) = 0 := by simp [J, A_zero, wedge]

/-- Differential of the meridian area form. -/
def rate (R R' : 𝓡) (a a' b b' : Plane) :=
  R' * wedge a b + R * (wedge a' b + wedge a b')

section
omit [Params] [MovingLoop] [Wind] hr

private theorem dirDerivWithin_rate {r : Box → 𝓡} {f j : Box → Plane} {w v} {r' : 𝓡} {a b : Plane}
    (h : HasRegularDerivAlongAt w v r r') (hf : HasRegularDerivAlongAt w v f a)
      (hj : HasRegularDerivAlongAt w v j b) :
    dirDerivWithin univ v (fun z => r z * wedge (f z) (j z)) w =
    rate (r w) r' (f w) a (j w) b := by
  apply HasRegularDerivAlongAt.eqn
  unfold wedge rate
  jets
  unfold wedge
  ring

private theorem cancellation (R : 𝓡) (X Y T U Ux Uy Tx Ty M : Plane)
    (he : U.1 * wedge Y X + R * (wedge Uy X + wedge Y Ux) = 0) :
    rate R Y.1 (T - U) (Ty - Uy) X M - rate R X.1 (T - U) (Tx - Ux) Y M =
      rate R T.1 Y Ty X Tx := by
  simp only [rate, wedge, Prod.fst_sub, Prod.snd_sub] at *
  linear_combination -he

end

private theorem divfree (s : 𝓡) (p X Y : Plane) :
    (u (s, p)).1 * wedge Y X +
    p.1 * (wedge (dirDerivWithin univ (0, Y) u (s, p)) X +
      wedge Y (dirDerivWithin univ (0, X) u (s, p))) = 0 := by
  have e v := ((dirDerivWithin_univ _ _).symm.trans
    ((Room.regular_u.atPoint (x := (s, p))).dirDerivWithin_right v)).symm
  have d := Room.div_u s p
  rw [e, e] at d
  rw [e, e, ← div2_wedge, ← mul_assoc, ← add_mul,
    show (u (s, p)).1 + p.1 * div2 (fun q => u (s, q)) p = 0 from d, zero_mul]

/-- Incompressibility equates curl of relative flux to time derivative of
pulled back volume. -/
private theorem balance {w} (hw : w ∈ areaTube) :
    dirDerivWithin univ y (J x) w - dirDerivWithin univ x (J y) w = dirDerivWithin univ t vol w := by
  have h := reg_chartY.regAt (areaTube_open.mem_nhds hw)
  have ha v : HasRegularDerivAlongAt w v A _ :=
    ((h.cd t).cdat v).sub
      ((HasRegularDerivAlongAt.id.fst.fst.prod (h.cdat v)).after u Room.regular_u.atPoint)
  rw [show dirDerivWithin univ y (J x) w = _ from
      dirDerivWithin_rate (h.cdat y).fst (ha y) ((h.cd x).cdat y),
    show dirDerivWithin univ x (J y) w = _ from dirDerivWithin_rate
      (h.cdat x).fst (ha x) ((h.cd y).cdat x),
    show dirDerivWithin univ t vol w = _ from
      dirDerivWithin_rate (h.cdat t).fst ((h.cd y).cdat t) ((h.cd x).cdat t),
    h.dirDerivWithin_comm x y, h.dirDerivWithin_comm y t, h.dirDerivWithin_comm x t]
  exact cancellation _ _ _ _ _ _ _ _ _ _ (divfree _ _ _ _)

theorem curl {w} (hw : w ∈ areaTube) :
    dirDerivWithin univ y (J x) w - dirDerivWithin univ x vstar w =
      dirDerivWithin univ (1, 0) g w.1 := by
  have e : vol =ᶠ[nhds w] fun v => g v.1 :=
    Filter.eventually_of_mem (areaTube_open.mem_nhds hw) (fun _ hv => det_chartY hv)
  rw [← J_y, balance hw, dirDerivWithin_univ, e.fderiv_eq, ← dirDerivWithin_univ]
  exact (HasRegularDerivAlongAt.id.fst.after g regular_g.atPoint).eqn

theorem reg_vstar : RegularOn vstar areaTube := J_y ▸ reg_J y
theorem star_zero (p) : vstar (p, 0) = 0 := J_y ▸ J_zero y p

omit [Params] [Wind] hr in
theorem vertical (p) : Set.OrdConnected {s | (p, s) ∈ areaTube} :=
  ⟨fun _ ha _ hb _ hx =>
    show _ < ‖r p‖ ^ 2 from (col_between_max (Icc_subset_uIcc hx)).trans_lt (max_lt ha hb)⟩

theorem segment {w} (hw : w ∈ areaTube) {s} (hs : s ∈ uIcc 0 w.2) :
    (w.1, s) ∈ areaTube :=
  (vertical w.1).uIcc_subset (zero_mem_areaTube _) hw hs

theorem reg_vprim : RegularOn vprim areaTube :=
  RegularOn.ci (reg_vstar.comp (.prod RegularOn.id.fst.fst RegularOn.id.snd)
    (fun _ h => segment h.1 h.2)) (.const _) RegularOn.id.snd
      (.of_isOpen areaTube_open) areaTube_open.uniqueDiffOn

omit [Params] hr in
theorem prim_zero (p) : vprim (p, 0) = 0 := intervalIntegral_same ..

theorem dirDerivWithin_vprim {w} (hw : w ∈ areaTube) :
    dirDerivWithin univ (0, 1) vprim w = vstar w := by
  obtain ⟨p, s⟩ := w
  rw [← (reg_vprim.regAt (areaTube_open.mem_nhds hw)).dirDerivWithin_right, dirDerivWithin_univ]
  have hc : ContinuousAt (fun s => (p, s)) s := by fun_prop
  exact ((hasDerivWithinAt_intervalIntegral (vertical p)
    (reg_vstar.ni.comp (.prod (.const p) .id) (fun _ h => h)) (zero_mem_areaTube p) hw).hasDerivAt
      (hc (areaTube_open.mem_nhds hw))).deriv

/-- After subtracting the exact part, the only possible flux is
along labels with coefficient `B`. It vanishes on the centerline and is
linear vertically. -/
private def B (w : Box) := J x w - dirDerivWithin univ x vprim w

private theorem reg_B : RegularOn B areaTube :=
  (reg_J x).sub (reg_vprim.cds_univ areaTube_open [x])

private theorem dirDerivWithin_B {w} (hw : w ∈ areaTube) :
    dirDerivWithin univ y B w = dirDerivWithin univ (1, 0) g w.1 := by
  have m := areaTube_open.mem_nhds hw
  have hp := reg_vprim.regAt m
  have he : dirDerivWithin univ y vprim =ᶠ[nhds w] vstar :=
    Filter.eventually_of_mem m (fun _ h => dirDerivWithin_vprim h)
  unfold B
  rw [((reg_J x).regAt m).cdr.dirDerivWithin_sub (hp.cd x).cdr, hp.dirDerivWithin_comm y x,
    show dirDerivWithin univ x (dirDerivWithin univ y vprim) w =
      dirDerivWithin univ x vstar w from cds_congr_nhds he [x], curl hw]

private theorem B_zero (p) : B (p, 0) = 0 := by
  rw [B, J_zero, x, ← (reg_vprim.regAt
    (areaTube_open.mem_nhds (zero_mem_areaTube p))).dirDerivWithin_left]
  simp_rw [prim_zero]
  simp [dirDerivWithin]

theorem integral {w} (hw : w ∈ areaTube) :
    J x w / g w.1 = m w.1 * w.2 + dirDerivWithin univ x vprim w / g w.1 := by
  obtain ⟨p, b⟩ := w
  have hn := reg_B.ni.comp (.prod (.const p) .id) (fun _ => segment hw)
  obtain ⟨_, -, h⟩ := hn.mvt (f' := fun _ => dirDerivWithin univ (1, 0) g p) (fun s hs =>
    let h := reg_B.regAt (areaTube_open.mem_nhds (segment hw hs))
    dirDerivWithin_B (segment hw hs) ▸ hasDerivAt_dirDerivWithin_right h.diff)
  rw [B_zero, sub_zero, sub_zero, B, sub_eq_iff_eq_add] at h
  rw [h, m]
  ring

omit [Params] [MovingLoop] [Wind] hr in
private theorem solve (X Y T U : Plane) (r g : 𝓡)
    (hn : g ≠ 0) (h : r * wedge Y X = g) :
    U = T + (r * wedge (T - U) Y / g) • X - (r * wedge (T - U) X / g) • Y := by
  apply (smul_right_injective _ hn)
  dsimp only
  rw [smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hn,
    mul_div_cancel₀ _ hn, ← h]
  rw [add_sub_assoc, mul_smul r (wedge (T - U) Y), mul_smul r (wedge (T - U) X), ← smul_sub,
    wedge_comm (T - U) X, neg_smul, sub_neg_eq_add, wedge_coords,
    wedge_comm X Y, neg_smul, smul_neg, ← mul_smul, ← sub_eq_add_neg, ← smul_sub,
    sub_sub_cancel]

/-- Components of the imposed wind; `vstar` determines both. -/
theorem move_chartY {w} (hw : w ∈ areaTube) :
    u (w.1.1, chartY w) =
      dirDerivWithin univ ((1, 0), 0) chartY w +
      (vstar w / g w.1) • dirDerivWithin univ ((0, 1), 0) chartY w -
      (m w.1 * w.2 + dirDerivWithin univ ((0, 1), 0) vprim w / g w.1) • vert w := by
  rw [show ((0, 1), 0) = x from rfl, ← integral hw, ← J_y]
  exact solve _ _ _ _ _ _ (g_pos _).ne' (det_chartY hw)

end Flux

/-!
## Area-chart imposed velocity near the axis

By parity the height (axial) component of velocity has only
quadratic variation. We use this to get the sharp smallness
of the tangential component.
-/

namespace Flux

local notation "R(" w ")" => ‖r (Prod.fst w)‖

variable [MovingLoop]

theorem eval_map {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {w} {f : Box → E} (j : JetBound (areaCap w) f w 1) :
    PositiveOrderJetBound (areaCap w) (fun z => (z.1.1, f z)) w {v | ‖v‖ ≤ 1} := by
  have s : PositiveOrderJetBound (areaCap w) (fun z => z.1.1) w {v | ‖v‖ ≤ 1} :=
    (area_base w).clm (.fst ..) (fun _ h => h.1)
  exact (s.prod j.map).mono (fun v h =>
    show ‖v‖ ≤ 1 from (Prod.norm_def v).trans_le (max_le h.1 h.2))

variable [Wind] [Params] [hr : Room]
include hr

/-- Axial velocity varies only quadratically in radius (evenness). -/
private theorem axial (t' : 𝓡) {v : Plane} (hv : ‖v‖ ≤ 1) :
    ‖(u (t', v)).2 - (u (t', 0, v.2)).2‖ ≤ ‖v.1‖ ^ 2 := by
  rcases v with ⟨a, b⟩
  obtain ⟨ha, hb⟩ : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 := max_le_iff.mp hv
  let f := fun p => (u p).2
  have e : f (t', -a, b) = f (t', a, b) := by
    have h : rev 0 (-a, b) = rev cpi (a, b) := by simp [rev]
    have g := congrArg (cgrad univ (fun y => potential (t', y))) h
    rw [Room.grad_potential, Room.grad_potential] at g
    exact congrArg (fun v => v 2) g
  let d := dirDerivWithin univ (0, 1, 0) f (t', 0, b)
  have est r (hr : ‖r‖ ≤ 1) :
      ‖f (t', r, b) - f (t', 0, b) - r * d‖ ≤ ‖r‖ ^ 2 := by
    have q := Room.regular_u.snd.quadratic_open
      (x := (t', 0, b)) (t := r) (v := (0, 1, 0)) (A := 1)
      isOpen_univ (fun _ _ => trivial)
    simp only [smul_eq_mul, Prod.smul_mk, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
      zero_add] at q
    refine q (fun s hs => ?_)
    exact (((Room.jet_u _ (by trop [hb, dc_norm_step hs, hr])).snd.cd
      (by simp)).cd (by simp)).norm
  have m := est (-a) (by simpa)
  rw [norm_neg, e] at m
  have z := um_add m (est a ha)
  rw [neg_mul, sub_neg_eq_add, add_add_sub_cancel, ← two_mul] at z
  simpa using z

theorem A_jet {w} (hw : w ∈ areaTube) : JetBound (areaCap w) A w 1 := by
  have h : t ∈ areaCap w := ⟨⟨by simp [t], by simp [t]⟩, by simp [t]⟩
  have j := jet_chartY hw
  have hj := JetBound.comp (f := fun z : Box => (z.1.1, chartY z))
    (Room.jet_u _ j.norm) (eval_map j)
  exact (j.cd h).sub_same hj

private theorem A_z_val {w} (hw : w ∈ areaTube) : ‖(A w).2‖ ≤ R(w) ^ 2 := by
  rcases (Room.r_upper w.1).lt_or_eq with h | h
  swap
  · simpa [h] using (A_jet hw).snd.norm
  have e := (narrow h (w := w)).self_of_nhds
  have c := (narrow_dirDerivWithin hw h t).self_of_nhds
  dsimp only at e c
  have k := axial w.1.1 (jet_chartY hw).norm
  have g := axial w.1.1 (Room.jet_Y w.1).norm
  rw [e] at k
  rw [A, Prod.snd_sub, c, show t.1 = (1, 0) from rfl, Room.move_Y]
  rw [← sub_sub_sub_cancel_right _ _ (u (w.1.1, 0, (Y w.1).2)).2]
  exact um_sub g (k.trans (pow_le_pow_left₀ (norm_nonneg _) (jet_chartY_r hw).norm 2))

/-- Near the axis the transverse is radial, so the axial component
of relative motion is a difference of wind components with the same
axial base point. Gain two powers by parity. -/
theorem A_z {w} (hw : w ∈ areaTube) :
    JetBound (areaCap w) (fun z => (A z).2) w (R(w) ^ 2) := by
  -- Interpolate from the pointwise bound on an open box.
  let S := (Metric.ball w.1.1 1 ×ˢ Metric.ball w.1.2 ‖g w.1‖⁻¹) ×ˢ Metric.ball (0 : 𝓡) (R(w) ^ 2)
  have thick : JetThick S (areaCap w) := ((JetThick.ball _ _).prod (.ball _ _)).prod (.ball _ _)
  have ht z (h : z ∈ S) : ‖z.1.1 - w.1.1‖ < 1 := by rw [← dist_eq_norm]; exact h.1.1
  have hx z (h : z ∈ S) : ‖z.1.2 - w.1.2‖ < ‖g w.1‖⁻¹ := by rw [← dist_eq_norm]; exact h.1.2
  have rad z (h : z ∈ S) : R(z) = R(w) := norm_r_eq (ht z h) (hx z h)
  have sub : S ⊆ areaTube := by
    intro z h
    change ‖z.2‖ < R(z) ^ 2
    simpa [rad _ h] using h.2
  refine reg_A.snd.interp (B := 1) areaTube_open sub thick.step ?_ ?_ w ?_
  · intro z h
    simpa [areaCap, cap, rad z h, norm_g_eq (ht z h) (hx z h)] using (A_jet (sub h)).snd
  · intro z h
    rw [← rad z h]
    exact A_z_val (sub h)
  · simpa [S, (g_pos _).ne'] using (show ‖w.2‖ < R(w) ^ 2 from hw)

theorem star_jet {w} (hw : w ∈ areaTube) :
    JetBound (areaCap w) vstar w (R(w) ^ 2) := by
  rw [← J_y]
  have j := ((A_jet hw).fst.mul (jet_vert_z hw)).sub ((A_z hw).mul (jet_vert_r hw))
  exact ((jet_chartY_r hw).mul j).mono (by trop)

theorem prim_jet {w} (hw : w ∈ areaTube) :
    JetBound (areaCap w) vprim w (R(w) ^ 4) := by
  let S (s : 𝓡) (z : Box) := (z.1, z.2 * s)
  have step {s} (hs : s ∈ uIcc 0 1) {z} (hz : z ∈ areaTube) : S s z ∈ areaTube := by
    change ‖z.2 * s‖ < R(z) ^ 2
    exact (norm_mul_le ..).trans_lt ((mul_le_of_le_one_right
      (norm_nonneg _) (col_unit_le' hs)).trans_lt hz)
  have jy := (area_linear w).cjet (le_of_lt hw)
  have map {s} (hs : s ∈ uIcc 0 1) : PositiveOrderJetBound (areaCap w) (S s) w (areaCap w) :=
    (area_base w).prod (jy.mul_one_right (.const_of (col_unit_le' hs))).map
  have h : RegularOn (fun p => vstar (S p.2 p.1)) (areaTube ×ˢ uIcc 0 1) :=
    reg_vstar.comp (RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.mul RegularOn.id.snd))
      (fun _ h => step h.2 h.1)
  have j := JetBound.ci (A := R(w) ^ 2) h areaTube_open hw
    (fun s hs => (star_jet (step hs hw)).comp (map hs))
  refine ((jy.mul j).mono (by trop)).congr ?_
  filter_upwards [areaTube_open.mem_nhds hw] with z hz
  have hn : NearlyInternalOn (fun s => vstar (z.1, s)) (uIcc 0 z.2) :=
    reg_vstar.ni.comp (.prod (.const z.1) .id) (fun _ => segment hz)
  simpa [vprim, S, mul_comm z.2] using intervalIntegral_unit hn

end Flux
end Sheet

export Sheet.Flux (move_chartY dirDerivWithin_vprim reg_vprim)

end HarmonicTransfer.MovingLoop

end

end OAI.MathematicalPhysics.NavierStokes
