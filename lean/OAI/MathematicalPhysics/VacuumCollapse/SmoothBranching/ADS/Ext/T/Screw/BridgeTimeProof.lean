module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Screw.BridgeTimeLaws
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Change of time frame

Proofs of the results collected in `Screw.Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Screw

set_option autoImplicit false

noncomputable section

namespace Proof
open scoped ZoomCalc.ZRead

open ZoomCalc Ultra
open scoped Matrix Matrix.Norms.Elementwise ContDiff

/-! ## The real transformations -/

section
open scoped RealArith

open Ax

variable (c d : Screw ℝ) (z t : ℝ) (x : V 4)

lemma move :
    c.map x = rot (c.b * x 0) (shiftT ((c.a - 1) * x 0) x) := by
  refine congrArg (rot _) (ext4 ?_ rfl rfl rfl)
  change c.a * x 0 = x 0 + _
  rarith

lemma time : c.map x 0 = c.a * x 0 := rfl

lemma one : (1 : Screw ℝ).map x = x := by
  simp [move]

lemma composition : (c.comp d).map x = c.map (d.map x) := by
  rw [move, move c, time, move d, ← rot_shiftT, ← rot_add, ← shiftT_add]
  dsimp only [comp]
  rw [add_mul, mul_assoc c.b]
  congr 2
  rarith

lemma reversal : c.map (rev x) = rev (c.map x) := by
  rw [move, move, rev_rot, rev_shiftT, show rev x 0 = -x 0 from rfl, mul_neg, mul_neg]

lemma rotation : c.map (rot z x) = rot z (c.map x) := by
  rw [move, move, show rot z x 0 = x 0 from rfl, ← rot_shiftT, ← rot_add, ← rot_add, add_comm]

lemma shift : c.map (shiftT t x) = rot (c.b * t) (shiftT (c.a * t) (c.map x)) := by
  rw [move, move, show shiftT t x 0 = x 0 + t from rfl,
    ← rot_shiftT, ← rot_add, ← shiftT_add, ← shiftT_add, add_comm (c.b * t), ← mul_add]
  congr 2
  rarith

lemma polar_eq : c.map (polar x) = polar (c.polarMap x) := by
  rw [move, polar_zero, ← polar_shiftT, ← polar_shiftZ]
  refine congrArg polar (ext4 ?_ rfl rfl rfl)
  change x 0 + _ = c.a * x 0
  rarith

lemma smooth {k : ℕ∞ω} : ContDiff ℝ k c.map :=
  let h := contDiff_pi.mp (contDiff_id : ContDiff ℝ k (@id (V 4)))
  contDiff_rot (contDiff_const.mul (h 0))
    (contDiff_vec4 (contDiff_const.mul (h 0)) (h 1) (h 2) (h 3))

lemma jet_eq : c.jet x = rotM (c.b * x 0) * c.roll x := rfl

lemma deriv {f : ℝ → V 4} {v : V 4} {s : ℝ} (hf : HasDerivAt f v s) :
    HasDerivAt (fun t => c.map (f t)) (c.jet (f s) *ᵥ v) s := by
  have h := hasDerivAt_pi.mp hf
  have g := (h 0).const_mul c.b
  rw [jet_eq, ← Matrix.mulVec_mulVec, rotM_mulVec, hasDerivAt_pi]
  intro i
  fin_cases i
  · refine ((h 0).const_mul c.a).congr_deriv ?_
    simp [rot, roll, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine ((g.cos.mul (h 1)).sub (g.sin.mul (h 2))).congr_deriv ?_
    simp [rot, roll, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rarith
  · refine ((g.sin.mul (h 1)).add (g.cos.mul (h 2))).congr_deriv ?_
    simp [rot, roll, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rarith
  · refine (h 3).congr_deriv ?_
    simp [rot, roll, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma differentiable : Differentiable ℝ c.map :=
  (smooth c).differentiable one_ne_zero

lemma fderiv_eq (v : V 4) : fderiv ℝ c.map x v = c.jet x *ᵥ v := by
  have h : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have e := ((differentiable c _).hasFDerivAt.comp_hasDerivAt 0 h).unique (deriv c h)
  rwa [zero_smul, add_zero] at e

lemma jacmat_map : jacmat c.map x = c.jet x := by
  ext i j
  rw [jacmat_apply, pd, fderiv_eq, Matrix.mulVec_single_one]
  rfl

lemma det_roll : (c.roll x).det = c.a := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [roll, rows4_0, vec4_0, vec4_1, vec4_2, vec4_3, Fin.val_zero,
    pow_zero, one_mul, mul_zero, zero_mul, add_zero]
  have h : (c.roll x).submatrix Fin.succ (Fin.succAbove 0) = 1 :=
    vecExt3 (vecExt3 rfl rfl rfl) (vecExt3 rfl rfl rfl) (vecExt3 rfl rfl rfl)
  unfold roll at h
  rw [h, Matrix.det_one, mul_one]

lemma linear : c.polarMap = matCL 4 4 c.polarJet := by
  funext p
  change _ = c.polarJet *ᵥ p
  apply ext4 <;> simp [polarJet, polarMap, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_comm]

lemma polarD : Differentiable ℝ c.polarMap :=
  (linear c).symm ▸ (matCL 4 4 c.polarJet).differentiable

lemma jacmat_polarMap : jacmat c.polarMap x = c.polarJet := by
  rw [linear]
  ext i j
  rw [jacmat_apply, pd_clm]
  change (c.polarJet *ᵥ _) _ = _
  rw [Matrix.mulVec_single_one]
  rfl

lemma jet_polar :
    c.jet (polar x) * polarJac x = polarJac (c.polarMap x) * c.polarJet := by
  have h := contDiff_polar.differentiable one_ne_zero
  rw [← jacmat_map, ← jacmat_polar, ← jacmat_comp (differentiable c _) (h _),
    show c.map ∘ polar = polar ∘ c.polarMap from funext (polar_eq c),
    jacmat_comp (h _) (polarD c _), jacmat_polar, jacmat_polarMap]

lemma jet_rev : c.jet (rev x) * revM = revM * c.jet x := by
  have h := contDiff_rev.differentiable one_ne_zero
  calc
    _ = jacmat (c.map ∘ rev) x := by
      rw [jacmat_comp (differentiable c _) (h _), jacmat_map, jacmat_rev]
    _ = _ := by
      rw [show c.map ∘ rev = rev ∘ c.map from funext (reversal c),
        jacmat_comp (h _) (differentiable c _), jacmat_map, jacmat_rev]

lemma jet_rot : c.jet (rot z x) * rotM z = rotM z * c.jet x := by
  have h := (contDiff_rot_const z).differentiable one_ne_zero
  calc
    _ = jacmat (c.map ∘ rot z) x := by
      rw [jacmat_comp (differentiable c _) (h _), jacmat_map, jacmat_rot]
    _ = _ := by
      rw [show c.map ∘ rot z = rot z ∘ c.map from funext (rotation c z),
        jacmat_comp (h _) (differentiable c _), jacmat_map, jacmat_rot]

lemma jet_shift : c.jet (shiftT t x) = rotM (c.b * t) * c.jet x := by
  rw [jet_eq, jet_eq, show shiftT t x 0 = x 0 + t from rfl, add_comm, mul_add, rotM_add, mul_assoc]
  rfl

lemma real : BehaviorReal where
  time := time
  height _ _ := rfl
  move := move
  radius c x := by rw [move, srad_rot, srad_shiftT]
  det c x := by rw [jet_eq, Matrix.det_mul, det_rotM, det_roll, one_mul]
  map_polar := polar_eq
  map_comp := composition
  map_one := one
  map_rev := reversal
  map_rot := rotation
  map_shift := shift
  jet_polar := jet_polar
  jet_comp c d x := by
    rw [← jacmat_map, show (c.comp d).map = c.map ∘ d.map from funext (composition c d),
      jacmat_comp (differentiable c _) (differentiable d _), jacmat_map, jacmat_map]
  jet_one x := by
    rw [← jacmat_map, show (1 : Screw ℝ).map = id from funext one, jacmat_id]
  jet_rev := jet_rev
  jet_rot := jet_rot
  jet_shift := jet_shift
  jet_roll := jet_eq
  rot_left z := by rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]
  rot_right z := by rw [transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero]
  rev_self := transpose_revM
  rev_mul := revM_mul_self

lemma nice_real : Cal.niceV c.map x :=
  Cal.niceV_real.mpr (.of_contDiff (smooth c))

lemma jac_real : Cal.Jac c.map x = c.jet x := by
  rw [← jacmat_map]
  ext i j
  exact ((nice_real c x).fderiv_D j i).symm

end

lemma ricci [EE.Theory] {F : Type} [Field F] [Algebra ℚ F] [LinearOrder F] [IsStrictOrderedRing F]
    [Rot F] [Cal.Streets F] [Cal.Spots F F] [Cal.City F] [Cal.Laws F F]
    (c : Screw F) {g : Vector4 F → Matrix4 F} {x : Vector4 F}
    (hn : Cal.niceV c.map x)
    (hj : ∀ y, Cal.Jac c.map y = c.jet y) (hd : (c.jet x).det ≠ 0)
    (hg : EE.Spot.IsMetricAt g (c.map x)) :
    EE.Spot.ricci (c.pull g) x = c.pull (EE.Spot.ricci g) x := by
  have hp : EE.Spot.pull c.map = c.pull := by
    funext g y
    rw [EE.Spot.pull, EE.Spot.jac_self, hj]
    rfl
  have hf : EE.Spot.IsChartAt c.map x := ⟨hn, by rw [hj]; exact hd⟩
  rw [← hp]
  exact hf.ricci_pull hg

variable [Zoom]

/-! ## Stability and fits -/

variable {c d : Screw K} {p q : ℝ}

lemma mild (hp : 0 < p) (h : Close p c 1) : c.Mild where
  a := by
    rw [← add_sub_cancel (1 : K) c.a]
    exact ExactPrice.one.add (h.1.high hp)
  b := by simpa using h.2.mono hp.le

lemma unwind_mild (h : c.Mild) : c.unwind.Mild := by
  have ha := h.a.inv
  rw [neg_zero] at ha
  exact ⟨ha, by simpa only [unwind, zero_add] using (h.b.mul ha.price).neg⟩

lemma unwind_close (hc : c.Mild) (hd : d.Mild) (h : Close p c d) :
    Close p c.unwind d.unwind := by
  have ha : Price p (c.a⁻¹ - d.a⁻¹) := by
    rw [inv_sub_inv hc.ne_zero hd.ne_zero]
    simpa only [add_zero, sub_zero] using h.symm.1.div (hc.a.mul hd.a).low
  refine ⟨ha, ?_⟩
  dsimp only [unwind]
  rw [← neg_sub', ← sub_add_sub_cancel (c.b * _) (d.b * c.a⁻¹) _, ← sub_mul, ← mul_sub]
  exact ((show Price p _ by simpa using h.2.mul hc.a.inv.price).add
    (by simpa only [zero_add] using hd.b.mul ha)).neg

lemma fit_close {f m ν : Fin 2 → K}
    (hf : Price q f) (hm : Price q m) (hd : ExactPrice (q+q) (wedge f m))
    (h : ∀ i, Price (p+q) (ν i - c.freq (f i) (m i))) :
    Close p (fit f m ν) c := by
  unfold freq at h
  unfold Close fit
  constructor
  · have hi := (((h 0).mul (hm 1)).sub ((h 1).mul (hm 0))).div hd.low
    rw [add_assoc, add_sub_cancel_right] at hi
    apply (congrArg (Price p) _).mp hi
    symm
    change wedge ν m / _ - _ = _
    rw [div_sub' hd.ne_zero]
    unfold wedge
    ring
  · have hi := (((h 1).mul (hf 0)).sub ((h 0).mul (hf 1))).div hd.low
    rw [add_assoc, add_sub_cancel_right] at hi
    apply (congrArg (Price p) _).mp hi
    symm
    change wedge f ν / _ - _ = _
    rw [div_sub' hd.ne_zero]
    unfold wedge
    ring

/-! ## Models and algebra -/

open AxK

omit [Zoom] in
@[local zread] lemma rvec {A R : Type} [Reps A R] {a b c d : A}
    {a' b' c' d' : Hy R}
    (ha : Reads a a') (hb : Reads b b') (hc : Reads c c') (hd : Reads d d') :
    Reads (vec4 a b c d) (vec4 a' b' c' d') := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

omit [Zoom] in
lemma reflect {A R : Type} [Reps A R] {a b : A} {a' b' : Hy R}
    (h : ∀ [i : UIdx], @a' i = @b' i) (ha : Reads a a') (hb : Reads b b') :
    a = b := by
  have e : @a' = @b' := by funext; exact h
  subst e
  exact ha.uniq hb

variable {r s : Hy (Screw ℝ)}

@[local zread] lemma ra (h : Reads c @r) : Reads c.a r.a := h.1
@[local zread] lemma rb (h : Reads c @r) : Reads c.b r.b := h.2
@[local zread 1200] lemma rone : Reads (1 : Screw K) (fun [_] => (1 : Screw ℝ)) := ⟨.one, .zero⟩

@[local zread] lemma rcomp (h : Reads c @r) (g : Reads d @s) :
    Reads (c.comp d) (r.comp s) :=
  ⟨h.1.mul g.1, (h.2.mul g.1).add g.2⟩

@[local zread] lemma models_polarMap (h : Reads c @r) : Models c.polarMap r.polarMap := by
  unfold polarMap
  zread [h]

@[local zread] lemma rpolarJet (h : Reads c @r) : Reads c.polarJet r.polarJet := by
  unfold polarJet rows4
  zread [h]

@[local zread] lemma models_roll (h : Reads c @r) : Models c.roll r.roll := by
  unfold roll rows4
  zread [h]

lemma draw_map (h : Reads c @r) (x : KV 4) : DrawsAt c.map r.map x := by
  have u (i : Fin 4) : DrawsAt (fun p => p i) (fun p => p i) x :=
    DrawsAt.id.apply i
  have hb := (DrawsAt.const h.2).mul (u 0)
  apply DrawsAt.pi
  intro i
  fin_cases i
  · exact (DrawsAt.const h.1).mul (u 0)
  · exact (hb.cos.mul (u 1)).sub (hb.sin.mul (u 2))
  · exact (hb.sin.mul (u 1)).add (hb.cos.mul (u 2))
  · exact u 3

@[local zread] lemma models_map (h : Reads c @r) : Models c.map r.map :=
  modelsOn_of_drawsAt fun x _ => draw_map h x

variable [AxK.Theory]

attribute [local zread] model_polar model_polarJac model_srad model_rev reads_revM model_rotM
  Reads.det

@[local zread] lemma models_rot :
    Models (fun x : K × KV 4 => rot x.1 x.2) (fun x => Ax.rot x.1 x.2) :=
  model_rot

@[local zread] lemma models_shift :
    Models (fun x : K × KV 4 => shiftT x.1 x.2) (fun x => Ax.shiftT x.1 x.2) :=
  model_shiftT

@[local zread] lemma models_jet (h : Reads c @r) : Models c.jet r.jet := by
  change Models (fun x => rotM (c.b * x 0) * c.roll x)
    (fun x => Ax.rotM (r.b * x 0) * r.roll x)
  zread [h]

lemma zoom : BehaviorZoom where
  time _ _ := rfl
  height _ _ := rfl
  move c x := by
    apply reflect (real.move (rep c) (rep x)) <;> zread
  radius c x := by
    apply reflect (real.radius (rep c) (rep x)) <;> zread
  det c x := by
    apply reflect (real.det (rep c) (rep x)) <;> zread
  map_polar c x := by
    apply reflect (real.map_polar (rep c) (rep x)) <;> zread
  map_comp c d x := by
    apply reflect (real.map_comp (rep c) (rep d) (rep x)) <;> zread
  map_one x := by
    apply reflect (real.map_one (rep x)) <;> zread
  map_rev c x := by
    apply reflect (real.map_rev (rep c) (rep x)) <;> zread
  map_rot c z x := by
    apply reflect (real.map_rot (rep c) (rep z) (rep x)) <;> zread
  map_shift c t x := by
    apply reflect (real.map_shift (rep c) (rep t) (rep x)) <;> zread
  jet_polar c x := by
    apply reflect (real.jet_polar (rep c) (rep x)) <;> zread
  jet_comp c d x := by
    apply reflect (real.jet_comp (rep c) (rep d) (rep x)) <;> zread
  jet_one x := by
    apply reflect (real.jet_one (rep x)) <;> zread
  jet_rev c x := by
    apply reflect (real.jet_rev (rep c) (rep x)) <;> zread
  jet_rot c z x := by
    apply reflect (real.jet_rot (rep c) (rep z) (rep x)) <;> zread
  jet_shift c t x := by
    apply reflect (real.jet_shift (rep c) (rep t) (rep x)) <;> zread
  rot_left z := by
    apply reflect (real.rot_left (rep z)) <;> zread
  rot_right z := by
    apply reflect (real.rot_right (rep z)) <;> zread
  jet_roll _ _ := rfl
  rev_self := transpose_revM
  rev_mul := revM_mul_self

/-! ## Tameness and differentiation -/

section
variable [TransferTheory]

lemma dif (c : Screw K) (x v : KV 4) : difZ c.map x v = c.jet x *ᵥ v :=
  reflect (fderiv_eq (rep c) (rep x) (rep v))
    ((draw_map (.rep c) x).reads_difZ (.rep x) (.rep v)) (by zread)

lemma jet_ij (c : Screw K) (x : KV 4) (i j : Fin 4) :
    difZ c.map x (Pi.single j 1) i = c.jet x i j := by
  rw [dif, Matrix.mulVec_single_one]
  rfl

lemma draw_jet (h : Reads c @r) (x : KV 4) : DrawsAt c.jet r.jet x := by
  apply DrawsAt.matrix
  intro i j
  have h' := ((draw_map h x).pd j).apply i
  simp only [jet_ij, pd, fderiv_eq, Matrix.mulVec_single_one] at h'
  exact h'

end

/-! ## Width -/

lemma hol_map' (hb : Price p c.b) (x : KV 4) : Hol c.map (disc (-p) x) := by
  have v (i : Fin 4) : Hol (fun y => y i) (disc (-p) x) :=
    Hol.id.apply i
  have shape : Hol (fun y => vec4 (c.a * y 0) (y 1) (y 2) (y 3)) (disc (-p) x) := by
    apply hol_pi_iff.mpr
    intro i
    fin_cases i
    · exact (Hol.const c.a).mul (v 0)
    · exact v 1
    · exact v 2
    · exact v 3
  refine (hol_rot (c.b * x 0)).comp (((Hol.const c.b).mul (v 0)).pair shape) fun y hy =>
    ⟨?_, trivial⟩
  change High 0 (c.b * y 0 - c.b * x 0)
  rw [← mul_sub]
  simpa only [add_neg_cancel] using! hb.mul_high (high_pi_iff.mp hy 0)

lemma nice (c : Screw K) (x : KV 4) : Cal.niceV c.map x :=
  let ⟨_, h⟩ := ZoomCalc.exists_price c.b
  Cal.niceV_zoom.mpr ⟨_, hol_map' h x⟩

lemma hol_map (hb : Price 0 c.b) (x : KV 4) : Hol c.map (disc 0 x) := by
  simpa only [neg_zero] using hol_map' hb x

omit [AxK.Theory] in
lemma hol_mat {f : KV 4 → KMat 4 4} {U : Set (KV 4)}
    (h : ∀ i j, Hol (fun y => f y i j) U) : Hol f U :=
  hol_pi_iff.mpr fun i => hol_pi_iff.mpr (h i)

lemma hol_jet [TransferTheory] [ArcTheory] (hb : Price 0 c.b) (x : KV 4) :
    Hol c.jet (disc 0 x) :=
  hol_mat fun i j =>
    (((hol_map hb x).hol_difZ_const (.disc _ _) (Pi.single j 1)).apply i).congr
      (fun _ _ => jet_ij ..)

lemma jac [TransferTheory] [Cal.ZoomTheory] (c : Screw K) (x : KV 4) :
    Cal.Jac c.map x = c.jet x := by
  ext i j
  exact ((nice c x).difZ_D j i).symm.trans (jet_ij ..)

section
omit [AxK.Theory]

omit [Zoom] in
lemma four {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

lemma hol_roll (c : Screw K) : Hol c.roll Set.univ := by
  apply hol_mat
  apply four <;> apply four <;>
    simp only [roll, rows4_0, rows4_1, rows4_2, rows4_3, vec4_0, vec4_1, vec4_2, vec4_3]
  all_goals try exact .const _
  · exact ((Hol.const _).mul (Hol.id.apply 2)).neg
  · exact (Hol.const _).mul (Hol.id.apply 1)

variable {x : KV 4}

lemma roll_price (hc : c.Mild) (hx : Price 0 (ksp x)) : Price 0 (c.roll x) := by
  have H (i) := hc.b.mul (hx i)
  simp only [zero_add] at H
  exact four (four hc.a.price .zero .zero .zero)
    (four (H 1).neg .one .zero .zero)
    (four (H 0) .zero .one .zero)
    (four .zero .zero .zero .one)

lemma roll_close (h : Close p c d) (hx : Price 0 (ksp x)) :
    Price p (c.roll x - d.roll x) := by
  have H (i) := h.2.mul (hx i)
  simp only [add_zero, sub_mul] at H
  have g (x : K) : Price p (x-x) := sub_self x ▸ Price.zero
  have z := (H 1).neg
  rw [neg_sub'] at z
  exact four
    (four h.1 (g 0) (g 0) (g 0))
    (four z (g 1) (g 0) (g 0))
    (four (H 0) (g 0) (g 1) (g 0))
    (four (g 0) (g 0) (g 0) (g 1))

end

variable {x : KV 4}

lemma jet_price (hc : c.Mild) (hx : Price 0 (ksp x)) : Price 0 (c.jet x) := by
  rw [zoom.jet_roll]
  simpa only [zero_add] using (price_rotM (c.b * x 0)).matMul (roll_price hc hx)

lemma map_price (c : Screw K) (hx : Price 0 (ksp x)) : Price 0 (ksp (c.map x)) := by
  rwa [← price_srad_iff, zoom.radius, price_srad_iff]

lemma map_disc [ArcTheory] (hp : 0 ≤ p) (hc : c.Mild) (hx : Price 0 (ksp x)) :
    Set.MapsTo c.map (disc p x) (disc p (c.map x)) := by
  intro y hy
  rw [mem_disc, high_pi_iff]
  intro i
  induction i using Fin.cases with
  | zero =>
    rw [Pi.sub_apply, zoom.time, zoom.time, ← mul_sub]
    simpa only [zero_add] using! hc.a.price.mul_high (high_pi_iff.mp hy 0)
  | succ i =>
    have h (z) (hz : z ∈ disc 0 x) : Price 0 (c.map z i.succ) := by
      have high : High 0 (z - x) := hz
      have h0 : Price 0 (ksp z) := by
        rw [← sub_add_cancel z x, ksp_add]
        exact high.ksp.price.add hx
      exact map_price c h0 i
    simpa only [zero_add, sub_zero] using!
      ((hol_map hc.b x).apply i.succ).high_sub_disc h
        (disc_anti hp hy) mem_disc_self (q := p) hy

end Proof

open ZoomCalc

open scoped Matrix.Norms.Elementwise

public theorem makeTheory [AxK.Theory] [TransferTheory] [ArcTheory] [EE.Theory]
    [Cal.ZoomTheory] : Theory where
  ricci_real c hc _ x := Proof.ricci c (Proof.nice_real c x) (Proof.jac_real c)
    (by rwa [Proof.real.det])
  ricci c hc _ x := Proof.ricci c (Proof.nice c x) (Proof.jac c)
    (by rwa [Proof.zoom.det])
  smooth c := Proof.smooth c
  jacmat_eq := Proof.jacmat_map
  fit_close := Proof.fit_close
  tame_map h := tameZ_of_drawsAt fun x _ => Proof.draw_map h x
  tame_jet h := tameZ_of_drawsAt fun x _ => Proof.draw_jet h x
  real := Proof.real
  zoom := Proof.zoom
  nice_real := Proof.nice_real
  jac_real := Proof.jac_real
  nice := Proof.nice
  jac := Proof.jac
  dif := Proof.dif
  hol_map := Proof.hol_map
  hol_jet := Proof.hol_jet
  hol_roll := Proof.hol_roll
  jet_price := Proof.jet_price
  roll_price := Proof.roll_price
  roll_close := Proof.roll_close
  map_price c := Proof.map_price c
  map_disc := Proof.map_disc
  mild := Proof.mild
  unwind_mild := Proof.unwind_mild
  unwind_close := Proof.unwind_close
  models_map := Proof.models_map
  models_jet := Proof.models_jet
  models_roll := Proof.models_roll

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Screw.makeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Screw
