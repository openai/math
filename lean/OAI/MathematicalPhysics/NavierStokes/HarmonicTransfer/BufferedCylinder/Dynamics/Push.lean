module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.State
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ShellVector


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Dynamics
open Analysis.AsymptoticField Set Voxel Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

/-!
## Jet estimates for columns of the recentered chart
-/

section

open Metric
variable [Params]

abbrev vscale (T : Tube) (x : AsymptoticVector3) := (T.depth x ^ 2 * dn 1e-8)⁻¹

/-- Convenient common direction set for composing the stage with
the recentering map. Includes horizontal unit directions. -/
def dirs (T : Tube) (x : AsymptoticVector3) : Set AsymptoticVector3 :=
  {v | ‖v‖ ≤ 1 ∧ ‖v 2‖ ≤ vscale T x}

lemma closed_dirs {T : Tube} {x : AsymptoticVector3} {a : ℝ} (h : a ≤ min 1 (vscale T x)) :
    closedBall 0 a ⊆ dirs T x := by
  intro v hv
  rw [mem_closedBall, dist_zero_right] at hv
  exact ⟨hv.trans ((le_min_iff.mp h).1), (norm_le_pi_norm ..).trans
    (hv.trans ((le_min_iff.mp h).2))⟩

lemma hori_dirs (T : Tube) (x : AsymptoticVector3)
    {v : AsymptoticVector3} (hv : v 2 = 0) (hv' : ‖v‖ ≤ 1) :
    v ∈ dirs T x :=
  ⟨hv', by
    rw [hv, norm_zero]
    exact inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)⟩

namespace FG
variable [FarApart] {f : Frame} {s : Straight} (h : FG f s)
variable {x : AsymptoticVector3}
include h

omit [FarApart] in
private lemma sub (hx : x ∈ f.tube.space) :
    dirs f.tube x ⊆ {v | ‖v 2‖ ≤ (f.tube.depth x * dn 1e-8)⁻¹} :=
  fun _ hv => hv.2.trans (by trop [h.r.charge_lb hx.1])

lemma C_jet (hx : x ∈ f.tube.space) :
    JetBound (dirs f.tube x) f.C x (dn (-1.2)) :=
  (h.st.plane.jet h.r h.phase hx
    (fun _ hd _ hy _ => (h.vary hd).C_le hy)).mono_set (h.sub hx)

lemma shift_jet (hx : x ∈ f.tube.space) :
    PositiveOrderJetBound (dirs f.tube x) f.shiftX x (Stage.dirs f.tube (f.shiftX x)) := by
  let L : AsymptoticVector3 × AsymptoticVector2 →L[𝓡] AsymptoticVector3 :=
    (ContinuousLinearMap.fst ..) + inj2.comp (.snd ..)
  have z := hori_dirs f.tube x (v := 0) rfl (by simp)
  refine ((PositiveOrderJetBound.id z Subset.rfl).prod (h.C_jet hx).map).clm L ?_
  rintro ⟨v, u⟩ ⟨⟨hv, hv'⟩, hu⟩
  change ‖u‖ ≤ _ at hu
  change v + inj2 u ∈ Stage.dirs _ _
  constructor
  · apply (norm_hor_le _).trans
    trop [hv, hu]
  · have d : f.tube.depth (f.shiftX x) = f.tube.depth x := by
      simp [Tube.depth, Frame.shiftX]
    simp only [Pi.add_apply, inj2_apply, mk3_two, add_zero, d]
    exact hv'.trans (by trop [h.r.charge_lb hx.1])

lemma S_jet (hx : x ∈ f.tube.space) :
    JetBound (dirs f.tube x) f.S x 1 :=
  (h.stage.jet (h.pair (h.shift_mem hx))).comp (f := f.shiftX) (h.shift_jet hx)

lemma slope_jet (hx : x ∈ f.tube.space) :
    JetBound (dirs f.tube x) (dirDerivWithin univ (asymptoticUnitVec 2) f.C) x (dn (-0.16)) := by
  refine ((h.st.plane.diff h.r (asymptoticUnitVec 2)).jet h.r h.phase hx ?_).mono_set (h.sub hx)
  intro δ hd y hy _
  simpa [asymptoticUnitVec] using h.st.dirDerivWithin_shift hd hy (asymptoticUnitVec 2)

private lemma base_col (hx : x ∈ f.tube.space) (i : Fin 3) :
    JetBound (dirs f.tube x) (fun y => (K f (f.shiftX y)).col i) x
      (if i = 2 then stretch f x else (f.width x)⁻¹) := by
  rw [← h.shift_stretch hx, ← h.shift_width hx]
  simp only [K, jacobianWithin_col]
  exact (h.stage.column_jet i (h.pair (h.shift_mem hx))).comp (f := f.shiftX) (h.shift_jet hx)

private lemma base_jet (hx : x ∈ f.tube.space) :
    JetBound (dirs f.tube x) (fun y => K f (f.shiftX y)) x (stretch f x) :=
  .of_entry (zero_le_one.trans (h.stretch_lb hx)) fun i j =>
    ((h.base_col hx j).mono (h.cost_le_stretch hx j)).apply i

private lemma col_expr (hx : x ∈ f.tube.space) (j : Fin 3) :
    (f.J x).col j = (K f (f.shiftX x)).col j + asymptoticUnitVec j 2 •
      (K f (f.shiftX x) *ᵥ inj2 (dirDerivWithin univ (asymptoticUnitVec 2) f.C x)) := by
  have e (A B : M3) : (A * B).col j = A *ᵥ B.col j := rfl
  rw [h.J_expr hx, e, jacobianWithin_col, h.shift_dirDerivWithin hx, Matrix.mulVec_add,
    Matrix.mulVec_smul, K, jacobianWithin_mulVec, jacobianWithin_col]

/-- Sharp column jets: under recentering the two horizontal
columns are just precomposed with the shift; the vertical column
has an error a priori controlled by the *whole* Jacobian. -/
lemma col_jet (hx : x ∈ f.tube.space) (i : Fin 3) :
    JetBound (dirs f.tube x) (fun y => (f.J y).col i) x
      (if i = 2 then stretch f x else (f.width x)⁻¹) := by
  have n := f.tube.isOpen_space.mem_nhds hx
  by_cases e : i = 2
  · subst i
    have a := h.base_col hx 2
    rw [ite_eq_left rfl] at a ⊢
    have b := ((h.base_jet hx).mulVec (CJet.inj2 (h.slope_jet hx))).mono
      (mul_le_of_le_one_right (zero_le_one.trans (h.stretch_lb hx)) (by trop []))
    refine ((a.add b).mono (max_le le_rfl le_rfl)).congr (Eventually.mono n fun y hy => ?_)
    simpa [asymptoticUnitVec] using h.col_expr hy 2
  exact (h.base_col hx i).congr (Eventually.mono n fun y hy => by
    simpa [asymptoticUnitVec, Ne.symm e] using h.col_expr hy i)

lemma J_jet (hx : x ∈ f.tube.space) :
    JetBound (dirs f.tube x) f.J x (stretch f x) :=
  .of_entry (zero_le_one.trans (h.stretch_lb hx)) fun i j =>
    ((h.col_jet hx j).mono (h.cost_le_stretch hx j)).apply i

lemma inv_eq (hx : x ∈ f.tube.space) : (f.J x)⁻¹ = (f.J x).adjugate :=
  inv_of_det_one (h.det hx)

lemma row_jet (hx : x ∈ f.tube.space) (i : Fin 3) :
    JetBound (dirs f.tube x) (fun y => (f.J y)⁻¹ i) x
      (if i = 2 then (stretch f x)⁻¹ else f.width x) := by
  refine (((h.col_jet hx (i+1)).cross (h.col_jet hx (i+2))).mono ?_).congr ?_
  · have e : (f.width x)⁻¹ * stretch f x = f.width x := by trop [h.stats hx]
    fin_cases i
    · exact e.le
    · exact ((mul_comm ..).trans e).le
    · change _ * (f.width x)⁻¹ ≤ (stretch f x)⁻¹
      exact (by rw [← h.width_sq hx, pow_two, mul_inv]; exact le_rfl)
  · exact Eventually.mono (f.tube.isOpen_space.mem_nhds hx)
      fun y hy => by dsimp only; rw [h.inv_eq hy, adjugate_eq_cross]; rfl

lemma inv_jet (hx : x ∈ f.tube.space) :
    JetBound (dirs f.tube x) (fun y => (f.J y)⁻¹) x (f.width x) := by
  refine .of_entry (h.width_pos hx).le fun i j =>
    ((h.row_jet hx i).apply j).mono ?_
  split
  · exact (inv_le_one_of_one_le₀ (h.stretch_lb hx)).trans (h.width_lb hx)
  · exact le_rfl

lemma norm_inv (hx : x ∈ f.tube.space) : ‖(f.J x)⁻¹‖ ≤ dn 0.515 :=
  (h.inv_jet hx).norm.trans (by trop [h.stats hx, h.r.charge_le hx.1])

lemma push_size (hx : x ∈ f.tube.space) (v : AsymptoticVector3) :
    ‖f.J x *ᵥ v‖ ≤ max (‖v‖ / f.width x) (stretch f x * ‖v 2‖) := by
  rw [Matrix.mulVec_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (le_max_of_le_left (div_nonneg (norm_nonneg _) (h.width_pos hx).le)) (fun j _ => ?_)
  rw [op_smul_eq_smul, norm_smul]
  refine (mul_le_mul_of_nonneg_left (h.col_jet hx j).norm (norm_nonneg _)).trans ?_
  split
  · subst j
    rw [mul_comm]
    exact le_max_right ..
  rw [div_eq_mul_inv]
  exact le_max_of_le_left (mul_le_mul_of_nonneg_right (norm_le_pi_norm ..)
    (inv_nonneg.mpr (h.width_pos hx).le))

lemma push_strip (hx : x ∈ f.tube.space) {v : AsymptoticVector3} {A : ℝ}
    (hv : Strip f.tube x v A) (a : dn (-0.04) ≤ A) :
    ‖f.J x *ᵥ v‖ ≤ f.tube.radius x * A / f.width x :=
  (h.push_size hx v).trans (max_le
    (div_le_div_of_nonneg_right hv.size (h.width_pos hx).le)
    (by trop [h.stats hx, h.r.radius_pos hx, hv.vert, a]))

lemma payload_ω (hx : x ∈ f.tube.space) :
    ‖f.payload.ω x‖ ≤ f.tube.radius x * dn 1e-22 / f.width x :=
  h.push_strip hx (h.strip_w hx) (by trop [])

lemma payload_W (hx : x ∈ f.tube.space) :
    ‖f.payload.W x‖ ≤ f.tube.radius x / f.width x :=
  (h.push_strip hx (h.strip_m hx) (by trop [])).trans_eq (by rw [mul_one])

/-- On the guard core the tangent reference length is known; the
row bounds then force the matching lower bound in physical space. -/
lemma payload_W_eq (hx : x ∈ f.tube.space) (e : s.g x = 1) :
    ‖f.payload.W x‖ = f.tube.radius x / f.width x := by
  refine le_antisymm (h.payload_W hx) ((div_le_iff₀' (h.width_pos hx)).mpr ?_)
  have b := norm_mulVec_le_of_le (h.inv_jet hx).norm (le_refl ‖f.J x *ᵥ f.m x‖)
  rwa [inv_mulVec _ (h.unit hx), h.m_eq hx e] at b

end FG

end

/-!
## Physical push-forward and window estimates
-/

section

open Metric

abbrev Cargo := AsymptoticVector3 × AsymptoticVector3 × 𝓡

fast_space 𝓡 Cargo

variable [Params]

namespace FG
variable [FarApart] {f : Frame} {s : Straight} (h : FG f s)
variable {x y : AsymptoticVector3}
include h

lemma change_S : IsChange f.tube.space f.S :=
  ⟨f.tube.openRep_space, h.reg_S, h.inj_S, fun _ hx => (h.unit hx).ne_zero⟩

lemma reg_J : RegularOn f.J f.tube.space := h.reg_S.jacobianWithin_univ f.tube.isOpen_space

lemma reg_payload : RegularOn f.payload f.tube.space :=
  (h.reg_J.mulVec h.field_w.slice).prod ((h.reg_J.mulVec h.field_m.slice).prod h.field_a.slice)

omit [FarApart] in
lemma support_payload : f.tube.space ∩ Function.support f.payload ⊆ f.tube.marked := by
  rintro x ⟨hx, n⟩
  by_contra e
  obtain ⟨a, b, c⟩ := h.null hx e
  apply n
  simp [Frame.payload, a, b, c]

lemma raw_S (hx : x ∈ f.tube.space) : f.raw (f.S x) = f.payload x :=
  h.change_S.chartPush_apply hx

lemma raw_ω (hx : x ∈ f.tube.space) : f.raw.ω (f.S x) = f.payload.ω x :=
  congrArg Prod.fst (h.raw_S hx)

lemma raw_W (hx : x ∈ f.tube.space) : f.raw.W (f.S x) = f.payload.W x :=
  congrArg (fun z => z.2.1) (h.raw_S hx)

lemma raw_a (hx : x ∈ f.tube.space) : f.raw.a (f.S x) = f.a x :=
  congrArg (fun z => z.2.2) (h.raw_S hx)

lemma support : Function.support f.raw ⊆ f.S '' f.tube.marked :=
  h.change_S.support_chartPush h.support_payload

lemma support_ball : Function.support f.raw ⊆ closedBall 0 1 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h.support hy
  rw [mem_closedBall, dist_zero_right]
  exact h.norm_S hx.2.1

lemma raw_out (hy : y ∉ f.S '' f.tube.space) : f.raw =ᶠ[𝓝 y] fun _ => 0 := by
  have k := (f.tube.kSet_support.image (h.reg_S.ni.mono f.tube.support_subset)).isClosed
  refine Eventually.mono (k.isOpen_compl.mem_nhds (show y ∉ _ from
    fun e => hy (image_mono f.tube.support_subset e))) ?_
  intro y' hy'
  exact not_ne_iff.mp fun e => hy' (image_mono inter_subset_left (h.support e))

lemma regular_raw : Regular f.raw :=
  h.change_S.regular_chartPush f.tube.kSet_support f.tube.support_subset h.reg_payload
    (h.support_payload.trans inter_subset_left)

lemma regular_ω : Regular f.raw.ω := h.regular_raw.fst
lemma regular_W : Regular f.raw.W := h.regular_raw.snd.fst

lemma pull_div {q} (hq : Regular q) (hx : x ∈ f.tube.space) :
    cdiv univ (fun y => (f.J y)⁻¹ *ᵥ q (f.S y)) x = cdiv univ q (f.S x) := by
  have e := cdiv_pull (h.at_S hx) (hq.regAt univ_mem)
  have d : (jacobianWithin univ f.S x).det = 1 := h.det hx
  rw [d, one_mul] at e
  rw [← e]
  apply cdiv_congr
  filter_upwards [f.tube.isOpen_space.mem_nhds hx] with y hy
  rw [h.inv_eq hy]
  rfl

private lemma div_push {r q : AsymptoticVector3 → AsymptoticVector3} (hq : Regular q)
    (push : ∀ x ∈ f.tube.space, q (f.S x) = f.J x *ᵥ r x)
    (div : ∀ x ∈ f.tube.space, cdiv univ r x = 0)
    (support : ∀ y, f.raw y = 0 → q y = 0)
    (y) : cdiv univ q y = 0 := by
  by_cases e : y ∈ f.S '' f.tube.space
  · obtain ⟨x, hx, rfl⟩ := e
    rw [← h.pull_div hq hx, ← div x hx]
    apply cdiv_congr
    filter_upwards [f.tube.isOpen_space.mem_nhds hx] with y hy
    rw [push y hy, inv_mulVec _ (h.unit hy)]
  have eq : q =ᶠ[𝓝 y] fun _ => 0 := (h.raw_out e).mono support
  rw [cdiv_congr eq, cdiv_const]

lemma div_ω (y) : cdiv univ f.raw.ω y = 0 :=
  h.div_push (r := f.w) h.regular_ω (fun _ => h.raw_ω) (fun _ => h.w_div)
    (fun _ e => congrArg Prod.fst e) y

lemma div_W (y) : cdiv univ f.raw.W y = 0 :=
  h.div_push (r := f.m) h.regular_W (fun _ => h.raw_W) (fun _ => h.m_div)
    (fun _ e => congrArg (fun z => z.2.1) e) y

lemma norm_ω (hx : x ∈ f.tube.space) :
    ‖f.raw.ω (f.S x)‖ ≤ f.tube.radius x * dn 1e-22 / f.width x := by
  rw [h.raw_ω hx]
  exact h.payload_ω hx

lemma norm_W (hx : x ∈ f.tube.space) :
    ‖f.raw.W (f.S x)‖ ≤ f.tube.radius x / f.width x := by
  rw [h.raw_W hx]
  exact h.payload_W hx

lemma norm_W_eq (hx : x ∈ f.tube.space) (ne : f.a x ≠ 0) :
    ‖f.raw.W (f.S x)‖ = f.tube.radius x / f.width x := by
  rw [h.raw_W hx]
  exact h.payload_W_eq hx (h.guard hx ne)

lemma tiny_dirs (hx : x ∈ f.tube.space) :
    closedBall 0 (dn (-300)) ⊆ dirs f.tube x :=
  closed_dirs (by trop [levels h.r hx])

omit h [FarApart] in
lemma tiny_slice {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {X : Pair → Y} {A : ℝ} {δ}
    (j : JetBound (closedBall 0 (dn (-300))) X (δ, x) A) :
    JetBound (closedBall 0 (dn (-300))) (fun y => X (δ, y)) x A := by
  apply j.right
  intro v hv
  simpa using hv

lemma payload_jet (hx : x ∈ f.tube.space) :
    JetBound (closedBall 0 (dn (-300))) f.payload x (dn 2) := by
  have s := (tiny_slice (h.st.jet (h.pair hx))).snd
  have j := (h.J_jet hx).mono_set (h.tiny_dirs hx)
  refine ((j.mulVec s.fst).prod ((j.mulVec s.snd.fst).prod s.snd.snd)).mono ?_
  trop [h.stats hx, h.r.charge_le hx.1]

private abbrev invS (g : Frame) := Function.invFunOn g.S g.tube.space

private lemma left (hx : x ∈ f.tube.space) : invS f (f.S x) = x :=
  h.inj_S.leftInvOn_invFunOn hx

/-- Coarse control on the inverse chart by implicit jet estimates.
First budget an input radius for the forward chart (`r`); compute
an inverse budget with safety factor (`e`) to cover the inverse
Jacobian; then shrink further to leave the output within the tiny
probe radius for composing with the payload. -/
private lemma invS_jet (hx : x ∈ f.tube.space) :
    PositiveOrderJetBound (closedBall 0 (dn 500)⁻¹) (invS f) (f.S x) (closedBall 0 (dn (-300))) := by
  let r := dn (-3)
  let e := dn (-4)
  let B := {v : AsymptoticVector3 | ‖v‖ ≤ 1}
  have s : PositiveOrderJetBound {v | ‖v‖ ≤ r} f.S (invS f (f.S x)) B := by
    rw [h.left hx]
    refine (h.S_jet hx).map.mono_set ?_
    simpa [closedBall] using
      closed_dirs (show r ≤ min 1 (vscale f.tube x) by trop [levels h.r hx])
  have n := h.change_S.opImage.isOpen.mem_nhds (mem_image_of_mem f.S hx)
  have j : PositiveOrderJetBound B (f.S ∘ invS f) (f.S x) B := by
    refine (PositiveOrderJetBound.id
      (show (0 : AsymptoticVector3) ∈ B by simp [B]) Subset.rfl).congr ?_
    filter_upwards [n]
    rintro _ ⟨y, hy, rfl⟩
    rw [Function.comp_apply, h.left hy]
  have d (v : AsymptoticVector3) : ‖v‖ ≤ dn 0.515 * ‖dirDerivWithin univ v f.S (invS f (f.S x))‖ := by
    rw [h.left hx, ← jacobianWithin_mulVec]
    exact (congrArg norm (inv_mulVec _ (h.unit hx) v)).symm.trans_le
      (norm_mulVec_le_of_le (h.norm_inv hx) le_rfl)
  rw [← um_box_eq, ← um_box_eq]
  exact (PositiveOrderJetBound.of_comp_ball (h.change_S.regularOn_invFunOn.regAt n) s j d
    zero_le_one (Real.exp_pos _).le (show 0 < e from Real.exp_pos _) (by trop []) (by trop [])
    ).narrow (by trop []) (by trop []) (by trop [])

lemma raw_jet (y) : JetBound (closedBall 0 (dn 500)⁻¹) f.raw y (dn 2) := by
  by_cases hy : y ∈ f.S '' f.tube.space
  · obtain ⟨x, hx, rfl⟩ := hy
    have i : invS f (f.S x) ∈ f.tube.space := by rw [h.left hx]; exact hx
    refine ((h.payload_jet i).comp (h.invS_jet hx)).congr ?_
    filter_upwards [h.change_S.opImage.isOpen.mem_nhds (mem_image_of_mem f.S hx)] with y hy
    exact indicator_of_mem hy _
  refine ((JetBound.const 0).mono ?_).congr (h.raw_out hy)
  rw [norm_zero]
  exact (Real.exp_pos _).le

lemma window : f.raw.Window (dn 500) where
  large := by trop []
  reg := h.regular_raw
  jetNorm y := (h.raw_jet y).mono (by trop [])
  support := h.support_ball.trans (closedBall_subset_closedBall (by trop []))
  safe y ne := by
    obtain ⟨x, hx, rfl⟩ := h.support (show y ∈ Function.support f.raw from
      fun e => ne (congrArg (fun z => z.2.2) e))
    rw [h.raw_a hx.2.1] at ne
    rw [h.norm_W_eq hx.2.1 ne]
    trop [h.stats hx.2.1, levels h.r hx.2.1]
  div := h.div_ω

end FG

end

/-!
## Induced velocity and near/far potential
-/

section

open Metric

/-- Physical velocity along the chart. -/
def V (f : Frame) (x : AsymptoticVector3) := f.raw.b (f.S x)

/-- Low physical velocity (far contribution). -/
def low (c : 𝓡) (f : Frame) := NearlyInternal.cBsLo c f.raw.ω

/-- High physical velocity (near contribution). -/
def high (c : 𝓡) (f : Frame) := f.raw.b - low c f

def potential (c : 𝓡) (f : Frame) := NearlyInternal.vHi c f.raw.ω

def Ulo (c : 𝓡) (f : Frame) (x : AsymptoticVector3) := (f.J x)⁻¹ *ᵥ low c f (f.S x)
def Uhi (c : 𝓡) (f : Frame) (x : AsymptoticVector3) := (f.J x)⁻¹ *ᵥ high c f (f.S x)

def pullPot (c : 𝓡) (f : Frame) (x : AsymptoticVector3) := (f.J x)ᵀ *ᵥ potential c f (f.S x)

lemma split_U (c : 𝓡) (f : Frame) : f.U = Ulo c f + Uhi c f := by
  funext x
  simp only [Frame.U, Ulo, Uhi, high, Pi.add_apply, Pi.sub_apply,
    Matrix.mulVec_sub, add_sub_cancel]

namespace FG
variable [Params] [FarApart] {f : Frame} {s} (h : FG f s) {c : 𝓡} {x : AsymptoticVector3}
include h

lemma src : Function.support f.raw.ω ⊆ f.S '' f.tube.marked :=
  fun _ hy => h.support (fun e => hy (congrArg Prod.fst e))

lemma src_ball : Function.support f.raw.ω ⊆ closedBall 0 1 :=
  fun _ hy => h.support_ball (fun e => hy (congrArg Prod.fst e))

lemma src_zero (y : AsymptoticVector3) (hy : 1 < ‖y‖) : f.raw.ω y = 0 :=
  not_ne_iff.mp fun n => hy.not_ge (mem_closedBall_zero_iff.mp (h.src_ball n))

lemma bounded : BoundedSupport f.raw.ω := ⟨1, h.src_zero⟩

lemma bounded_i (i : Fin 3) : BoundedSupport (fun y => f.raw.ω y i) :=
  ⟨1, fun y hy => congrFun (h.src_zero y hy) i⟩

lemma reg_inv : RegularOn (fun x => (f.J x)⁻¹) f.tube.space :=
  h.reg_J.adjugate.congr fun _ hx => h.inv_eq hx

lemma curl_pull {g} (hx : x ∈ f.tube.space) (r : Regular g) :
    ccurl univ (fun y => (f.J y)ᵀ *ᵥ g (f.S y)) x =
      (f.J x)⁻¹ *ᵥ ccurl univ g (f.S x) := by
  rw [h.inv_eq hx]
  exact ccurl_pull (h.at_S hx) (r.regAt univ_mem)

lemma regular_low (p : 0 < c) : Regular (low c f) :=
  (NearlyInternal.regular_vLo p h.regular_ω h.bounded).ccurl_univ isOpen_univ

lemma reg_Ulo (p : 0 < c) : RegularOn (Ulo c f) f.tube.space :=
  h.reg_inv.mulVec ((h.regular_low p).after h.reg_S)

variable [NearlyInternal.ColKernelTheory]

lemma regular_b : Regular f.raw.b := NearlyInternal.cBs_op.reg h.regular_ω h.bounded

lemma crude (y) : ‖f.raw.b y‖ ≤ dn 2 :=
  NearlyInternal.cBs_le_unit h.regular_ω h.src_ball (fun y => (h.raw_jet y).fst.norm) y

lemma curl_b : ccurl univ f.raw.b = f.raw.ω :=
  (NearlyInternal.ccurl_cBs h.regular_ω h.bounded).trans
    (NearlyInternal.cLeray_of_cdiv_zero h.regular_ω h.bounded (funext h.div_ω))

lemma div_U (hx : x ∈ f.tube.space) : cdiv univ f.U x = 0 :=
  (h.pull_div h.regular_b hx).trans (congrFun (NearlyInternal.cdiv_cBs h.regular_ω h.bounded) _)

lemma regular_potential (p : 0 < c) : Regular (potential c f) :=
  NearlyInternal.regular_vHi p h.regular_ω h.bounded

lemma curl_potential (p : 0 < c) : ccurl univ (potential c f) = high c f :=
  NearlyInternal.ccurl_vHi p h.regular_ω h.bounded

lemma curl_pullPot (p : 0 < c) (hx : x ∈ f.tube.space) :
    ccurl univ (pullPot c f) x = Uhi c f x := by
  unfold pullPot
  rw [h.curl_pull hx (h.regular_potential p), h.curl_potential p]
  rfl

end FG

end

end HarmonicTransfer.BufferedCylinder.Dynamics

end

end OAI.MathematicalPhysics.NavierStokes
