module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang.Spectral
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyPeterCompactIntegral

/-!
# Regular spin fields and scalar probes
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching

open SmoothBranching.ADS
open scoped ContDiff

/-!
## Low spin-zero harmonics

Mode zero constants and mode one dipoles. We identify the latter
without delicate phase conventions: the vanishing of weights ±2
determines all second horizontal derivatives; the value and horizontal
gradient thus combine into a constant vector in the rotating frame.
This gives three-point interpolation.
-/

section
open scoped SmoothBranching.KArith.Vector

open Matrix
open Complex (I)

variable {f : Sky}

lemma deg_zero_const (h : S3.HasDegree 0 f) (q p : S3) : f q = f p := by
  rw [← h.2, S3.project_zero_degree, S3.project_zero_degree]

private lemma const_xy (h : Cm S3 2 f) (hx : ex f = 0) (hy : ey f = 0)
    (q p : S3) : f q = f p := by
  have hz : ez f = 0 := by rw [← (brackets h).1, hx, hy]; simp
  have e := casimir h
  rw [hx, hy, hz, map_zero, map_zero, map_zero, add_zero, add_zero] at e
  have hl := (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  exact deg_zero_const (S3.deg_iff.mpr ⟨h, by simp [hl]⟩) q p

lemma inv_x (f : Sky) : ex f = rt • (eth f + bareth f) := by
  simp only [eth, bareth, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
  kmodule ℂ [rt_sq * ex f]

lemma inv_y (f : Sky) : ey f = (-I*rt) • (eth f - bareth f) := by
  simp only [eth, bareth, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
  kmodule ℂ [rt_sq * ey f, Complex.I_sq * ((rt^2) • ey f)]

private lemma hessian (h : Mode 1 0 f) :
    ex (ex f) = -f ∧ ey (ex f) = 0 ∧ ex (ey f) = 0 ∧ ey (ey f) = -f := by
  have x₁ : eth (ex f) = rt • -f := by
    rw [inv_x, map_smul, map_add, h.up.up.vanish (by decide), h.raise_lower]
    norm_num [step]
  have x₂ : bareth (ex f) = rt • -f := by
    rw [inv_x, map_smul, map_add, h.down.down.vanish (by decide), h.lower_raise]
    norm_num [step]
  have xx : ex (ex f) = -f := by
    rw [inv_x (ex f), x₁, x₂]
    kmodule ℂ [rt_sq * f]
  have yx : ey (ex f) = 0 := by rw [inv_y, x₁, x₂, sub_self, smul_zero]
  have xy := (brackets h.cm).1
  rw [yx, sub_zero, h.wt] at xy
  simp only [Int.cast_zero, mul_zero, zero_smul] at xy
  refine ⟨xx, yx, xy, ?_⟩
  have tr := h.trace
  rw [xx] at tr
  norm_num at tr
  kmodule ℂ [tr]

private lemma mul_rule (i : Fin 3) (c : ℂ) {g : Sky}
    (hf : Cm S3 1 f) (hg : Cm S3 1 g) :
    (c • qgrad i) (f*g) = (c • qgrad i) f * g + f * (c • qgrad i) g := by
  have h : qgrad i (f*g) = qgrad i f * g + f * qgrad i g := by
    have hfg : Cm S3 1 (f*g) := hf.mul hg
    rw [qgrad_eq i hfg, qgrad_eq i hf, qgrad_eq i hg]
    exact funext fun q => frD_mul S3.frame (hf q) (hg q) i
  simp only [LinearMap.smul_apply, h]
  rw [smul_add, smul_mul_assoc, mul_smul_comm]

private lemma ex_mul {g : Sky} (hf : Cm S3 1 f) (hg : Cm S3 1 g) :
    ex (f*g) = ex f * g + f * ex g := mul_rule 1 (-1/2) hf hg

private lemma ey_mul {g : Sky} (hf : Cm S3 1 f) (hg : Cm S3 1 g) :
    ey (f*g) = ey f * g + f * ey g := mul_rule 0 (1/2) hf hg

private def dip (f : Sky) (i : Fin 3) : Sky :=
  row i 2 * f + row i 0 * ex f + row i 1 * ey f

private lemma dip_const (h : Mode 1 0 f) (i : Fin 3) (q : S3) :
    dip f i q = dip f i 1 := by
  obtain ⟨xx,yx,xy,yy⟩ := hessian h
  obtain ⟨⟨xu,xv,xn⟩,⟨yu,yv,yn⟩,_⟩ := frame_laws i
  have dx : S3.HasDegree (2*1) (ex f) := deg_cmul (deg_qgrad h.deg 1) (-1/2)
  have dy : S3.HasDegree (2*1) (ey f) := deg_cmul (deg_qgrad h.deg 0) (1/2)
  unfold dip
  apply const_xy
  · exact (((cm_row _ _).mul h.cm).add ((cm_row _ _).mul dx.cm)).add
      ((cm_row _ _).mul dy.cm)
  · rw [map_add, map_add, ex_mul (cm_row _ _) h.cm,
      ex_mul (cm_row _ _) dx.cm, ex_mul (cm_row _ _) dy.cm, xn, xu, xv, xx, xy,
      neg_mul, mul_neg, zero_mul, mul_zero]
    kmodule ℂ
  · rw [map_add, map_add, ey_mul (cm_row _ _) h.cm,
      ey_mul (cm_row _ _) dx.cm, ey_mul (cm_row _ _) dy.cm, yn, yu, yv, yx, yy,
      neg_mul, mul_neg, zero_mul, mul_zero]
    kmodule ℂ

private lemma row_dot (q : S3) (j k : Fin 3) :
    ∑ i, row i j q * row i k q = if j=k then 1 else 0 := by
  have h : (R q)ᵀ * R q = 1 := S3.rotate_transpose_mul _
  have d := congrArg (fun A => (A j k : ℂ)) h
  simpa only [row, Matrix.mul_apply, transpose_apply, Matrix.one_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.ofReal_one] using d

private lemma dip_formula (h : Mode 1 0 f) (q : S3) :
    f q = ∑ i, row i 2 q * dip f i 1 := by
  simp_rw [← dip_const h _ q, dip, Pi.add_apply, Pi.mul_apply, mul_add,
    ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, row_dot]
  simp

private def axis (i : Fin 3) : S2 := ⟨Pi.single i 1, by simp⟩

private lemma row_as_rotate (q : S3) (i j : Fin 3) :
    row i j q = ((S2.rotate q⁻¹ (axis j)).val i : ℂ) := by
  change row i j q = ((R q *ᵥ Pi.single j 1) i : ℂ)
  rw [mulVec_single_one]
  rfl

/-- Sample frames for dipoles. -/
def pole (i : Fin 3) : S3 :=
  (S2.rotate_transitive (axis 2) (axis i)).choose⁻¹

lemma row_pole (i j : Fin 3) : row i 2 (pole j) = if i = j then 1 else 0 := by
  rw [row_as_rotate, pole, inv_inv,
    (S2.rotate_transitive (axis 2) (axis j)).choose_spec]
  simp [axis, Pi.single_apply, apply_ite Complex.ofReal]

lemma row_mode (i : Fin 3) : Mode 1 0 (row i 2) where
  deg := by
    rw [funext (fun q => row_as_rotate q i 2)]
    exact (S3.rotate_deg (axis 2) i).inv.clm Complex.ofRealCLM
  wt := by
    rw [Weight, (frame_laws i).2.2.2.2, Int.cast_zero, mul_zero, zero_smul]

lemma Mode.dipole (h : Mode 1 0 f) (q : S3) :
    f q = ∑ i, row i 2 q * f (pole i) := by
  have e i : f (pole i) = dip f i 1 := by
    rw [dip_formula h]
    simp [row_pole]
  simp_rw [e]
  exact dip_formula h q

namespace Sample

/-- Four low probes: one constant (ℓ=0), three dipole (ℓ=1). -/
def degree : Fin 4 → ℕ := Fin.cases 0 (fun _ => 1)

def point : Fin 4 → S3 := Fin.cases 1 pole

lemma degree_le (i) : degree i ≤ 1 := by
  cases i using Fin.cases <;> simp [degree]

private def atom : Fin 4 → Sky := Fin.cases (fun _ => 1) (fun i => row i 2)

private lemma sample (i j : Fin 4) (h : degree i = degree j) :
    atom i (point j) = if i=j then 1 else 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [degree, atom, point, row_pole] at *

private lemma mode_atom (i : Fin 4) : Mode (degree i) 0 (atom i) := by
  cases i using Fin.cases with
  | zero =>
    refine ⟨S3.hasDegree_const 1, ?_⟩
    have h : qgrad 2 (atom 0) = 0 := by
      change qgrad 2 (fun _ => 1) = 0
      rw [qgrad_eq _ (cm_const (y := (1:ℂ)))]
      exact funext fun q => frD_const _ _ _ _
    rw [Weight, ez, LinearMap.smul_apply, h]
    simp
  | succ i =>
    simpa [degree, atom] using row_mode i

/-- Low synthesis atom for a gauge slot (|s|≤1). -/
def lift (s : ℤ) (i : Fin 4) : Sky :=
  if s = 0 then atom i else if s = 1 then eth (atom i) else bareth (atom i)

lemma mode_lift {s : ℤ} (hs : s.natAbs ≤ 1) (i : Fin 4) :
    Mode (degree i) s (lift s i) := by
  unfold lift
  split
  · subst s; exact mode_atom i
  split
  · subst s; exact (mode_atom i).up
  · have h : s = -1 := by omega
    subst s
    exact (mode_atom i).down

private lemma lower_lift {s : ℤ} {i : Fin 4} (hs : s.natAbs ≤ degree i) :
    lower (degree i) s (lift s i) = atom i := by
  have hi := degree_le i
  unfold lift
  split
  · subst s; rw [lower_zero]; rfl
  have d : (0:ℤ) < degree i := by omega
  have e := raiseCoeff_pos le_rfl d
  split
  · subst s
    simpa [e, lower_zero] using (mode_atom i).lower_eth
  · have h : s = -1 := by omega
    subst s
    simpa [e, lower_zero] using (mode_atom i).lower_bareth

lemma coeff_lift {s : ℤ} {j : Fin 4} (hs : s.natAbs ≤ degree j) (i : Fin 4) :
    coeff (degree j) s (lift s i) (point j) = if i=j then 1 else 0 := by
  rw [coeff, LinearMap.comp_apply,
    proj_of_deg (mode_lift (hs.trans (degree_le j)) i).deg]
  by_cases h : degree j = degree i
  · rw [h] at hs ⊢
    rw [ite_eq_left rfl, lower_lift hs, sample i j h.symm]
  · rw [ite_eq_right (by omega), map_zero, ite_eq_right (fun e => h (congrArg degree e.symm))]
    rfl

lemma high_lift {s : ℤ} (hs : s.natAbs ≤ 1) {ℓ : ℕ} (hl : 2 ≤ ℓ) (i : Fin 4) :
    coeff ℓ s (lift s i) = 0 := by
  have hi := degree_le i
  rw [coeff, LinearMap.comp_apply, proj_of_deg (mode_lift hs i).deg,
    ite_eq_right (by omega), map_zero]

end Sample

open Sample

lemma Weight.zero_of_samples {s : ℤ} (h : Weight s f) (hf : Cm S3 1 f)
    (he : ∀ q, f (-q) = f q)
    (hlo : ∀ i, coeff (degree i) s f (point i) = 0)
    (hhi : ∀ ℓ, 2 ≤ ℓ → coeff ℓ s f = 0) : f = 0 := by
  refine h.zero_of_coeff hf he ?_
  rintro (_|_|ℓ)
  · funext q
    rw [deg_zero_const (h.coeff_mode hf 0).deg q (point 0)]
    exact hlo 0
  · have e (i : Fin 3) : coeff 1 s f (pole i) = 0 := by
      simpa [degree, point] using hlo i.succ
    funext q
    rw [(h.coeff_mode hf 1).dipole]
    simp [e]
  · exact hhi _ (by omega)

end

/-!
## Regular spin fields

Regularity and spin weights under joint operations.
Base differentiation preserves weight by commuting with vertical
differentiation (an instance of the SB product frame bracket rule).
Angular differentiation shifts weight as in the fixed-sphere calculation.
-/

section

variable [Strip] {f g : Y} {s : ℤ} {k : ℕ∞ω}

lemma Spin.weight (h : Spin s f) (c : Base) : Weight s (sky f c) :=
  funext fun q => congrFun h.vert (c,q)

lemma spin_of_weight (h : ∀ c, Weight s (sky f c))
    (he : ∀ c q, f (c,-q) = f (c,q)) : Spin s f :=
  ⟨he, funext fun p => congrFun (h p.1) p.2⟩

lemma Spin.zero (s : ℤ) : Spin s 0 :=
  ⟨fun _ _ => rfl, by rw [map_zero, smul_zero]⟩

lemma Spin.add (h : Spin s f) (g' : Spin s g) : Spin s (f+g) where
  even c q := congrArg₂ (· + ·) (h.even c q) (g'.even c q)
  vert := by rw [map_add, h.vert, g'.vert, smul_add]

lemma Spin.sub (h : Spin s f) (g' : Spin s g) : Spin s (f-g) where
  even c q := congrArg₂ (· - ·) (h.even c q) (g'.even c q)
  vert := by rw [map_sub, h.vert, g'.vert, smul_sub]

lemma Spin.scale (h : Spin s f) (a : Scalar) :
    Spin s ((fun p : Point => a p.1) • f) := by
  refine spin_of_weight (fun c => ?_) (fun c q =>
    congrArg (a c • ·) (h.even c q))
  change ez (a c • sky f c) = _ • (a c • sky f c)
  have e : ez (a c • sky f c) = a c • ez (sky f c) :=
    (ez.restrictScalars ℝ).map_smul _ _
  rw [e, h.weight, smul_comm]

private lemma mixed (hf : Ck 2 f) (i : Fin 2) (j : Fin 3) :
    fromBase (baseDir (dir i)) (up (qgrad j) f) =
      up (qgrad j) (fromBase (baseDir (dir i)) f) := by
  have h₂ : Ck (1+1) f := hf
  have h₁ : Ck 1 f := hf.of_le (by norm_num)
  have le : (1:ℕ∞ω) ≤ ∞ := by simp
  rw [fromBase_baseDir ((first_up_qgrad j).regular h₂ le),
    up_qgrad ((BaseFirst.partials i).first.regular h₂ le),
    up_qgrad h₁, fromBase_baseDir h₁]
  exact funext fun p => frD_prod_comm isDFrame_base S3.isDFrame (hf p) i j

private lemma First.smul_const {d : Y → Y} (hd : First d)
    (hf : Ck 1 f) (a : ℂ) : d (a • f) = a • d f := by
  have h := hd.mul (cm_const (y := a)) hf
  rw [hd.const, zero_mul, zero_add] at h
  exact h

private lemma mixed_z (hf : Ck 2 f) (i : Fin 2) :
    fromBase (baseDir (dir i)) (op none f) =
      op none (fromBase (baseDir (dir i)) f) := by
  have hz : Ck 1 (up (qgrad 2) f) := (first_up_qgrad _).regular hf (by simp)
  change fromBase (baseDir (dir i)) ((-1/2:ℂ) • up (qgrad 2) f) = _
  rw [(BaseFirst.partials i).first.smul_const hz, mixed hf]
  rfl

lemma Spin.base (h : Spin s f) (hf : Ck 2 f) {d} (hd : BaseFirst d) :
    Spin s (fromBase d f) := by
  induction hd with
  | sub _ _ ih₁ ih₂ => exact ih₁.sub ih₂
  | @scale a _ _ _ ih => exact ih.scale a
  | partials i =>
    constructor
    · intro c q
      have e : land f (-q) = land f q := funext fun c => h.even c q
      exact congrArg (fun g => baseDir (dir i) g c) e
    · rw [← mixed_z hf, h.vert]
      exact (BaseFirst.partials i).first.smul_const (hf.of_le (by norm_num)) _

omit [Strip] in
private lemma even_eth {g : Sky} (hf : Cm S3 2 g) (he : ∀ q, g (-q) = g q) (q : S3) :
    eth g (-q) = eth g q ∧ bareth g (-q) = bareth g q := by
  have h₁ : Cm S3 1 g := hf.of_le (by norm_num)
  have e i : qgrad i g (-q) = qgrad i g q := by
    rw [qgrad_eq _ h₁, ← Qderiv_neg_arg (h₁ (-q)), funext he]
  simp only [eth, bareth, ex, ey, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, e, and_self]

lemma sky_up (l : Sky →ₗ[ℂ] Sky) (f : Y) (c : Base) :
    sky (up l f) c = l (sky f c) := rfl

lemma Spin.diff (h : Spin s f) (hf : Ck 2 f) (i : Dir) :
    Spin (i.spin+s) (ops.diff i s f) := by
  cases i with
  | d => simp only [Dir.spin, zero_add]; exact h.base hf BaseFirst.D
  | n => simp only [Dir.spin, zero_add]; exact h.base hf BaseFirst.N
  | p =>
    rw [add_comm]
    change Spin (s+1) (up eth f)
    exact spin_of_weight (fun c => by rw [sky_up]; exact weight_eth (h.weight c) (hf.sky c))
      (fun c q => (even_eth (g := sky f c) (hf.sky c) (h.even c) q).1)
  | q =>
    rw [Dir.spin, add_comm, ← sub_eq_add_neg]
    change Spin (s-1) (up bareth f)
    exact spin_of_weight (fun c => by rw [sky_up]; exact weight_bareth (h.weight c) (hf.sky c))
      (fun c q => (even_eth (g := sky f c) (hf.sky c) (h.even c) q).2)

structure Nice (k : ℕ∞ω) (s : ℤ) (f : Y) : Prop where
  reg : Ck k f
  spin : Spin s f

namespace Nice

lemma of_le (h : Nice k s f) {l : ℕ∞ω} (hl : l ≤ k) : Nice l s f :=
  ⟨h.reg.of_le hl, h.spin⟩

lemma zero : Nice k s 0 := ⟨cm_const, Spin.zero s⟩

lemma add (h : Nice k s f) (h' : Nice k s g) : Nice k s (f+g) :=
  ⟨h.reg.add h'.reg, h.spin.add h'.spin⟩

lemma sub (h : Nice k s f) (h' : Nice k s g) : Nice k s (f-g) :=
  ⟨h.reg.sub h'.reg, h.spin.sub h'.spin⟩

lemma scale (h : Nice k s f) {a : Scalar} (ha : Regular k a) :
    Nice k s ((fun p : Point => a p.1) • f) :=
  ⟨(ha.comp fst_cd).smul h.reg, h.spin.scale _⟩

lemma x (h : Nice k s f) : Nice k s (ops.x f) :=
  h.scale x_regular

lemma diff (h : Nice (k+1) s f) (i : Dir) (hk : 1 ≤ k) (hk' : k ≤ ∞) :
    Nice k (i.spin+s) (ops.diff i s f) :=
  ⟨(first_op (some i)).regular h.reg hk',
    h.spin.diff (h.reg.of_le (show 1+1 ≤ k+1 from add_le_add_left hk _)) i⟩

lemma conj (h : Nice k s f) (hk : 1 ≤ k) : Nice k (-s) (star f) where
  reg := h.reg.postcomp Complex.conjCLE.contDiff
  spin := spin_of_weight
    (fun c => (h.spin.weight c).conj ((h.reg.sky c).of_le hk))
    (fun c q => congrArg star (h.spin.even c q))

end Nice

@[expose]
def niceSub (k : ℕ∞ω) (s : ℤ) : Submodule ℝ Y where
  carrier := {f | Nice k s f}
  zero_mem' := Nice.zero
  add_mem' := Nice.add
  smul_mem' := fun c _ h => Nice.scale h (cm_const (y := c))

end

/-!
## Testing a mode

On continuous fields, any algebraic functional after a spectral
projection is represented by a smooth kernel. Therefore on joint
fields it is bounded, preserves regularity and commutes with both
base derivatives.
-/

section

open MeasureTheory Set

/-- Integral-test representation. -/
@[expose]
def Test (L : Sky →ₗ[ℂ] ℂ) : Prop :=
  ∃ w, Cm S3 ∞ w ∧ ∀ f, Continuous f → L f = ∫ q, w q * f q ∂prob3

theorem test_proj (n : ℕ) (L : Sky →ₗ[ℂ] ℂ) : Test (L.comp (proj n)) := by
  let e := fun i j q => S3.spin n q i j
  let c := (n:ℂ) + 1
  let z := fun i j q => star (e i j q)
  let h := fun i j q => L (e i j) * z i j q
  let w := fun q => c * ∑ i, ∑ j, h i j q
  have hz (i j) : Cm S3 ∞ (z i j) :=
    (S3.cm_spin_apply n i j).postcomp Complex.conjCLE.contDiff
  have hh (i j) : Cm S3 ∞ (h i j) := (cm_const (y := L (e i j))).mul (hz i j)
  have hw : Cm S3 ∞ w :=
    (cm_const (y := c)).mul (Cm.sum fun i _ => Cm.sum fun j _ => hh i j)
  refine ⟨w, hw, fun f hf => ?_⟩
  have hp : proj n f = c • ∑ i, ∑ j, S3.hat n f i j • e i j := by
    rw [proj_eq hf, S3.project_eq_synth (S3.ci hf)]
    funext q
    simp only [S3.synth, Pi.smul_apply, Finset.sum_apply]
    rfl
  rw [LinearMap.comp_apply, hp]
  dsimp only [w]
  simp only [mul_assoc, Finset.sum_mul, map_smul, map_sum, smul_eq_mul]
  have hi (i j) : Integrable (fun q => h i j q * f q) prob3 :=
    S3.ci ((hh i j).continuous.mul hf)
  have hii (i) : Integrable (fun q => ∑ j, h i j q * f q) prob3 :=
    integrable_finsetSum _ fun j _ => hi i j
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hii i)]
  refine congrArg (c * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [h, mul_assoc, integral_const_mul]
  exact mul_comm _ _

theorem Test.bound {L} (h : Test L) :
    ∃ C ≥ (0:ℝ), ∀ f, Continuous f → ∀ M : ℝ, (∀ q, ‖f q‖ ≤ M) → ‖L f‖ ≤ C * M := by
  obtain ⟨w, hw, hL⟩ := h
  refine ⟨∫ q, ‖w q‖ ∂prob3, integral_nonneg fun _ => norm_nonneg _,
    fun f hf M hm => ?_⟩
  rw [hL f hf, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (S3.ci (hw.continuous.norm.mul continuous_const))
    (.of_forall fun q =>
      (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (hm q) (norm_nonneg _)))

variable [Strip] {f : Y}

/-- Test a joint field in its angular variable. -/
@[expose]
def analyze (L : Sky →ₗ[ℂ] ℂ) : Y →ₗ[ℂ] (Base → ℂ) where
  toFun f c := L (sky f c)
  map_add' f g := funext fun c => map_add L (sky f c) (sky g c)
  map_smul' a f := funext fun c => map_smul L a (sky f c)

lemma analyze_scale (L : Sky →ₗ[ℂ] ℂ) (a : Scalar) (f : Y) :
    analyze L ((fun p : Point => a p.1) • f) = a • analyze L f :=
  funext fun c => (L.restrictScalars ℝ).map_smul (a c) (sky f c)

variable {L : Sky →ₗ[ℂ] ℂ}

private lemma analyze_eq {w : Sky}
    (hL : ∀ g, Continuous g → L g = ∫ q, w q * g q ∂prob3)
    {k : ℕ∞ω} (hf : Ck k f) :
    analyze L f = fun c => ∫ q in univ, w q * f (c,q) ∂prob3 := by
  funext c
  rw [setIntegral_univ]
  exact hL _ (hf.sky c).continuous

theorem Test.regular (h : Test L) {k : ℕ∞ω} (hf : Ck k f) (hk : k ≤ ∞) :
    Regular k (analyze L f) := by
  obtain ⟨w, hw, hL⟩ := h
  rw [analyze_eq hL hf]
  intro c
  exact cmAt_setIntegral_compact (M := baseMfd) (N := S3) hk isCompact_univ
    (fun q _ => ((hw.of_le hk).comp snd_cd).mul hf (c,q))

theorem Test.base (h : Test L) {d} (hd : BaseFirst d) (hf : Ck 1 f) :
    analyze L (fromBase d f) = d (analyze L f) := by
  induction hd with
  | sub _ _ ih₁ ih₂ =>
    rw [fromBase_sub, map_sub, ih₁, ih₂]
    rfl
  | @scale a d _ _ ih =>
    exact (analyze_scale L a (fromBase d f)).trans (congrArg (a • ·) ih)
  | partials i =>
    have hc : Ck 0 (fromBase (baseDir (dir i)) f) :=
      (BaseFirst.partials i).first.regular (by simpa) bot_le
    rw [baseDir_eq i (h.regular hf (by simp))]
    obtain ⟨w, hw, hL⟩ := h
    rw [analyze_eq hL hf, analyze_eq hL hc]
    funext c
    have eq := mderiv_setIntegral_compact_apply (M := baseMfd) (N := S3)
      (x := c) (f := fun c q => w q * f (c,q)) (μ := prob3) isCompact_univ
      (fun q _ => ((hw.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp snd_cd).mul hf (c,q)) ((bf c).col i)
    refine Eq.trans ?_ eq.symm
    refine integral_congr_ae (.of_forall fun q => ?_)
    change w q * baseDir (dir i) (land f q) c = frD baseMfd bf i (fun c => w q * f (c,q)) c
    rw [baseDir_eq i (hf.land q)]
    exact (frD_const_smul bf (hf.land q c) (w q) i).symm

theorem Test.bdd (h : Test L) (hf : Ck 1 f) (hb : Bound f) :
    Bdd (analyze L f) := by
  obtain ⟨C, _, hC⟩ := h.bound
  intro l u hl hu
  obtain ⟨M, hM⟩ := hb l u hl hu
  exact ⟨C*M, fun c hc => hC _ (hf.sky c).continuous M (fun q => hM (c,q) hc)⟩

theorem Test.far (h : Test L) (hf : Ck 1 f) {δ : ℝ} (hb : Decay δ f) :
    Far δ (analyze L f) := by
  obtain ⟨C, _, hC⟩ := h.bound
  obtain ⟨x0, hx, M, hM⟩ := hb
  refine ⟨x0, hx, C*M, fun c hc => ?_⟩
  rw [mul_assoc]
  exact hC _ (hf.sky c).continuous _ (fun q => hM (c,q) hc)

end

/-!
## Scalar probes on regular fields

Reading the potential at any point is both a test against a smooth
kernel and a spin-intertwining operation. We retain four such probes
at low frequencies and all probes in higher degrees; they separate
regular spin fields.
-/

@[expose] section

structure Label where
  ℓ : ℕ
  q : S3

def low (i : Fin 4) : Label := ⟨Sample.degree i, Sample.point i⟩

def High (m : Label) : Prop := 2 ≤ m.ℓ

def Probe (m : Label) : Prop := High m ∨ ∃ i, m = low i

lemma probe_low (i) : Probe (low i) := Or.inr ⟨i,rfl⟩

def functional (m : Label) (s : ℤ) : Sky →ₗ[ℂ] ℂ :=
  (LinearMap.proj m.q).comp (coeff m.ℓ s)

lemma test_functional (m : Label) (s : ℤ) : Test (functional m s) :=
  test_proj (2*m.ℓ) ((LinearMap.proj m.q).comp (lower m.ℓ s))

variable [Strip] {f g : Y} {s : ℤ}

def readout (m : Label) (s : ℤ) : Y →ₗ[ℝ] Modal.CScalar :=
  (analyze (functional m s)).restrictScalars ℝ

lemma readout_apply (m : Label) (s : ℤ) (f : Y) (c : Base) :
    readout m s f c = coeff m.ℓ s (sky f c) m.q := rfl

lemma readout_x (m : Label) (s : ℤ) (f : Y) :
    readout m s (ops.x f) = (scalarOps (K := ℂ) m.ℓ).x (readout m s f) :=
  analyze_scale (functional m s) x f

lemma Nice.readout_star (h : Nice 1 s f) (m : Label) :
    readout m (-s) (star f) = star (readout m s f) := by
  funext c
  have e : sky (star f) c = star (sky f c) := rfl
  rw [readout_apply, e, coeff_star (h.reg.sky c).continuous]
  rfl

lemma Nice.readout_diff (h : Nice 1 s f) (m : Label) (i : Dir) :
    readout m (i.spin+s) (ops.diff i s f) =
      (scalarOps (K := ℂ) m.ℓ).diff i s (readout m s f) := by
  cases i with
  | d =>
    simp only [Dir.spin, zero_add]
    exact (test_functional m s).base BaseFirst.D h.reg
  | n =>
    simp only [Dir.spin, zero_add]
    exact (test_functional m s).base BaseFirst.N h.reg
  | p =>
    rw [add_comm]
    funext c
    change readout m (s+1) (up eth f) c = raiseCoeff m.ℓ s • readout m s f c
    rw [readout_apply, readout_apply, sky_up,
      (h.spin.weight c).coeff_eth (h.reg.sky c), Complex.real_smul]
    rfl
  | q =>
    rw [add_comm]
    funext c
    change readout m (s-1) (up bareth f) c = raiseCoeff m.ℓ (-s) • readout m s f c
    rw [readout_apply, readout_apply, sky_up,
      (h.spin.weight c).coeff_bareth (h.reg.sky c), Complex.real_smul]
    rfl

lemma Nice.readout_zero (h : Nice 1 s f) (m : Label) (hs : m.ℓ < s.natAbs) :
    readout m s f = 0 := by
  funext c
  rw [readout_apply, (h.spin.weight c).coeff_vanish (h.reg.sky c) hs]
  rfl

theorem Nice.eq_zero (h : Nice 1 s f)
    (hz : ∀ m, Probe m → readout m s f = 0) : f = 0 := by
  have z c : sky f c = 0 := by
    refine (h.spin.weight c).zero_of_samples (h.reg.sky c) (h.spin.even c)
      (fun i => ?_) (fun ℓ hl => ?_)
    · have e := congrFun (hz (low i) (probe_low i)) c
      rw [readout_apply] at e
      exact e
    · funext q
      have e := congrFun (hz ⟨ℓ,q⟩ (Or.inl hl)) c
      rw [readout_apply] at e
      exact e
  exact funext fun p => congrFun (z p.1) p.2

theorem Nice.ext (h : Nice 1 s f) (hg : Nice 1 s g)
    (he : ∀ m, Probe m → readout m s f = readout m s g) : f = g :=
  sub_eq_zero.mp ((h.sub hg).eq_zero fun m hm => by rw [map_sub, he m hm, sub_self])

/-- Add a prescribed low scalar field at a single low probe. -/
def insertLow (s : ℤ) (i : Fin 4) (a : Modal.CScalar) : Y :=
  fun p => a p.1 * Sample.lift s i p.2

lemma insertLow_nice {a : Modal.CScalar} {k} (ha : Regular k a)
    (hs : s.natAbs ≤ 1) (i) : Nice k s (insertLow s i a) := by
  have h := Sample.mode_lift hs i
  refine ⟨(ha.comp fst_cd).mul (h.cm.comp snd_cd),
    spin_of_weight (fun c => (h.cmul (a c)).wt) ?_⟩
  intro c q
  dsimp only [insertLow]
  rw [h.deg.parity, pow_mul, neg_one_sq, one_pow, one_smul]

private lemma read_insert (m : Label) (s : ℤ) (i : Fin 4) (a : Modal.CScalar) (c : Base) :
    readout m s (insertLow s i a) c =
      a c * coeff m.ℓ s (Sample.lift s i) m.q := by
  rw [readout_apply, show sky (insertLow s i a) c = a c • Sample.lift s i from rfl, map_smul]
  rfl

lemma read_insert_low (j : Fin 4) (hs : s.natAbs ≤ (low j).ℓ)
    (i : Fin 4) (a : Modal.CScalar) :
    readout (low j) s (insertLow s i a) = if i=j then a else 0 := by
  change s.natAbs ≤ Sample.degree j at hs
  funext c
  rw [read_insert]
  simp only [low, Sample.coeff_lift hs i]
  split
  · rw [mul_one]
  · rw [mul_zero]; rfl

lemma read_insert_high (m : Label) (hm : High m) (hs : s.natAbs ≤ 1)
    (i : Fin 4) (a : Modal.CScalar) :
    readout m s (insertLow s i a) = 0 := by
  funext c
  rw [read_insert, Sample.high_lift hs hm, Pi.zero_apply, mul_zero]
  rfl

/-- Patch an already constructed regular field with arbitrary
(mode-supported) low data, preserving all high readings. -/
theorem Nice.patch (h : Nice 2 s f) (hs : s.natAbs ≤ 1)
    (a : Fin 4 → Modal.CScalar) (ha : ∀ i, Regular 2 (a i))
    (hz : ∀ i, (low i).ℓ < s.natAbs → a i = 0) :
    ∃ g : Y, Nice 2 s g ∧ (∀ i, readout (low i) s g = a i) ∧
      ∀ m, High m → readout m s g = readout m s f := by
  let d i := a i - readout (low i) s f
  let g := f + ∑ i, insertLow s i (d i)
  have n : Nice 2 s g := by
    apply (niceSub 2 s).add_mem h
    apply Submodule.sum_mem
    intro i _
    exact insertLow_nice ((ha i).sub
      ((test_functional (low i) s).regular h.reg (by decide))) hs i
  refine ⟨g, n, fun j => ?_, fun m hm => ?_⟩
  · by_cases hs' : s.natAbs ≤ (low j).ℓ
    · simp [g, map_sum, read_insert_low j hs', d]
    · rw [(n.of_le (by norm_num)).readout_zero _ (not_le.mp hs'), hz _ (not_le.mp hs')]
  · simp [g, map_sum, read_insert_high _ hm hs]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang
