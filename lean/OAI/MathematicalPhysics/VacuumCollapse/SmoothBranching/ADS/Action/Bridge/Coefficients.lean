module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Bridge.Normalize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity

/-!
# Packing the action coefficients

We transfer real covariance to the packed cubic and quartic
tensors. For the quadratic increment we work on basis vectors
and compress to the complement of connections; this suffices by
the order gain in connection components.

Part of the ADS raw action construction (xlocal).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open CEFE Pack TensorAPI PairingAPI Reflection
open scoped ComplexConjugate

local notation "E" => enc phase
local notation "B" => vector phase

section

variable {X I : Type} [AddCommGroup X] [Module ℝ X] [Fintype I]
    (d : X ≃ₗ[ℝ] (I → ℝ))

lemma sum_encoded (x : X) {g : X → ℝ} (h : IsLinearMap ℝ g)
    (c : ℝ) {s : I → ℂ}
    (step : ∀ i, s i = ↑((c * d x i) * g (vector d i))) :
    ∑ i, s i = ↑(c * g x) := by
  let l := h.mk' g
  change _ = Complex.ofReal (c * l x)
  conv_rhs => rw [← sum_vector d x, map_sum, Finset.mul_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, ← mul_assoc]
  exact step i

/-- Complexification in one slot. -/
lemma enc_both {f g : (I → ℂ) → ℂ}
    (hf : IsLinearMap ℂ f) (hg : IsLinearMap ℂ g) (z : I → ℂ)
    (h : ∀ x, f (enc d x) = g (enc d x)) : f z = g z := by
  rw [← re_add_im d z, hf.map_add, hg.map_add, hf.map_smul, hg.map_smul, h, h]

lemma mulVec_slot {f : (I → ℂ) → ℂ} (hf : IsLinearMap ℂ f)
    (A : Matrix I I ℂ) : IsLinearMap ℂ (fun z => f (A *ᵥ z)) := by
  constructor
  · intro x y; rw [mulVec_add, hf.map_add]
  · intro c x; rw [mulVec_smul, hf.map_smul]

end

section
variable {X : Type} [AddCommGroup X] [Module ℝ X] {f : X → X → ℝ}

lemma llin (h : IsBilinearMap ℝ f) (y) : IsLinearMap ℝ (fun x => f x y) :=
  ⟨fun _ _ => h.add_left .., fun _ _ => h.smul_left ..⟩

lemma rlin (h : IsBilinearMap ℝ f) (x) : IsLinearMap ℝ (f x) :=
  ⟨h.add_right x, fun _ _ => h.smul_right ..⟩

lemma pack_a (x : Phase) (a) : phase x (.inl a) = packA x.a a := rfl

end

section
variable [Primitive]

lemma tri_coeff [StagePt] (p a i j) :
    triCoeff p a i j = ↑((sideSign p * bias) *
      triple p (bothSolder pump p) (vector packA a) (B i) (B j)) := by
  rw [mul_assoc, Complex.ofReal_mul]
  rfl

lemma quart_coeff (p a b i j) :
    quartCoeff p a b i j = ↑(bias * quart p (vector packA a) (vector packA b) (B i) (B j)) :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma tri_enc [StagePt] [TensorAPI] (p x y z) :
    triAt p (E x) (E y) (E z) =
      ↑((sideSign p * bias) * triple p (bothSolder pump p) x.a y z) := by
  unfold triAt
  refine sum_encoded packA x.a (triple_lin _ _ _ _) _ (fun a => ?_)
  let h := triple_bil p (bothSolder pump p) (vector packA a)
  refine sum_encoded phase y (llin h z) _ fun i => sum_encoded phase z (rlin h (B i)) _ fun j => ?_
  rw [tri_coeff, enc_apply, pack_a, enc_apply, enc_apply]
  simp only [← Complex.ofReal_mul]
  congr 1; ac_rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma quart_enc [TensorAPI] (p x y z w) :
    quartAt p (E x) (E y) (E z) (E w) = ↑(bias * quart p x.a y.a z w) := by
  unfold quartAt
  let hy := quart_lin p z w
  refine sum_encoded packA x.a (llin hy y.a) _ fun a =>
      sum_encoded packA y.a (rlin hy (vector packA a)) _ fun b => ?_
  let h := quart_bil p (vector packA a) (vector packA b)
  refine sum_encoded phase z (llin h w) _ fun i => sum_encoded phase w (rlin h (B i)) _ fun j => ?_
  simp only [quart_coeff, enc_apply, pack_a, ← Complex.ofReal_mul]
  congr 1; ac_rfl

local macro "slot_linear" : tactic => `(tactic|
  (constructor
   · intros
     simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
   · intros
     simp only [Pi.smul_apply, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]))

set_option backward.isDefEq.respectTransparency.types false in
lemma tri1 [StagePt] (p y z) : IsLinearMap ℂ (fun x => triAt p x y z) := by
  unfold triAt
  slot_linear

lemma tri2 [StagePt] (p x z) : IsLinearMap ℂ (fun y => triAt p x y z) := by
  unfold triAt
  slot_linear

lemma tri3 [StagePt] (p x y) : IsLinearMap ℂ (fun z => triAt p x y z) := by
  unfold triAt
  slot_linear

set_option backward.isDefEq.respectTransparency.types false in
lemma quart1 (p y z w) : IsLinearMap ℂ (fun x => quartAt p x y z w) := by
  unfold quartAt
  slot_linear

set_option backward.isDefEq.respectTransparency.types false in
lemma quart2 (p x z w) : IsLinearMap ℂ (fun y => quartAt p x y z w) := by
  unfold quartAt
  slot_linear

lemma quart3 (p x y w) : IsLinearMap ℂ (fun z => quartAt p x y z w) := by
  unfold quartAt
  slot_linear

lemma quart4 (p x y z) : IsLinearMap ℂ (fun w => quartAt p x y z w) := by
  unfold quartAt
  slot_linear

end

/-! ## Doubling and covariance -/

open ReflectionAPI

lemma sign_sq (p) : sideSign p * sideSign p = 1 := by
  unfold sideSign
  split
  · exact one_mul _
  · rw [neg_mul_neg, one_mul]

lemma signed_solder (f p) :
    (sideSign p • doublePhase f p).solder = bothSolder f p := by
  unfold doublePhase doubled bothSolder sideSign
  split
  · rw [one_smul]
  · have h : ((-1 : ℝ) • pullPhase .wall f p).a = otherConn f p := by
      change (-1 : ℝ) • (-1 : ℝ) • otherConn f p = _
      rw [smul_smul, neg_mul_neg, one_mul, one_smul]
    exact congrArg (fun a => legsMat (legs (ESU.A₀ + a))) h

section
variable [ReflectionAPI]

lemma side_via (r : Reflection) {p} (hp : ESU.z p ≠ 0) :
    sideSign (r.map p) = sideSign p * connSign r := by
  cases r with
  | inversion =>
    unfold sideSign
    rw [map_z, connSign, one_mul, mul_one]
  | wall =>
    unfold sideSign
    rw [map_z, connSign, neg_one_mul]
    rcases lt_or_gt_of_ne hp with h|h
    · rw [ite_eq_right h.not_ge, ite_eq_left (neg_nonneg.mpr h.le), neg_mul_neg, one_mul]
    · rw [ite_eq_left h.le, ite_eq_right (mt neg_nonneg.mp h.not_ge), one_mul]

lemma double_via {f} (hi : pullPhase .inversion f = f) (r : Reflection)
    {p} (hp : ESU.z p ≠ 0) :
    viaPhase r p.2 (doublePhase f (r.map p)) = doublePhase f p := by
  unfold doublePhase doubled
  rw [map_z]
  cases r with
  | wall =>
    rw [connSign, neg_one_mul]
    rcases lt_or_gt_of_ne hp with h|h
    · rw [ite_eq_right h.not_ge, ite_eq_left (neg_nonneg.mpr h.le)]
      rfl
    · rw [ite_eq_left h.le, ite_eq_right (mt neg_nonneg.mp h.not_ge)]
      exact congrFun (pull_inv (viaPhase_unit wall).toTurns wall f) p
  | inversion =>
    rw [connSign, one_mul]
    split
    · exact congrFun hi p
    · exact (congrFun (pull_comm viaPhase_comm inversion wall f) p).trans
        (congrFun (congrArg (pullPhase wall) hi) p)

lemma both_via [PairingAPI] [CovarianceAPI] {f} (hi : pullPhase .inversion f = f)
    (r : Reflection) {p} (hp : ESU.z p ≠ 0) :
    turnSolder p.2 (bothSolder f (r.map p)) = bothSolder f p := by
  rw [← signed_solder, ← signed_solder, ← CovarianceAPI.solder_inversion,
      ← double_via hi r hp, side_via r hp, ((viaPhase_unit inversion).lin _).map_smul,
      solder_eq, solder_eq]
  refine congrArg (fun a => 1 + legPart a) ?_
  change (sideSign p * connSign r) • (1 : ℝ) • _ = sideSign p • connSign r • _
  rw [one_smul, smul_smul]

lemma viaEnc (r q x) : viaPhaseMat r q *ᵥ E x = E (viaPhase r q x) :=
  matrix_mulVec_enc _ _ ((viaPhase_unit r).lin q) x

variable [Primitive] [TensorAPI] [SymmetryAPI]

lemma tri_reflect [StagePt] [PairingAPI] [CovarianceAPI]
    (h : pullPhase .inversion pump = pump)
    (r : Reflection) {p : ESU} (hne : ESU.z p ≠ 0) (x y z) :
    let R := viaPhaseMat r p.2
    triAt p (R *ᵥ x) (R *ᵥ y) (R *ᵥ z) = triAt (r.map p) x y z := by
  intro R
  refine enc_both phase (mulVec_slot (tri1 p (R *ᵥ y) (R *ᵥ z)) _)
      (tri1 (r.map p) y z) x fun x => ?_
  refine enc_both phase (mulVec_slot (tri2 p (R *ᵥ (E x)) (R *ᵥ z)) _)
      (tri2 (r.map p) (E x) z) y fun y => ?_
  refine enc_both phase (mulVec_slot (tri3 p (R *ᵥ (E x)) (R *ᵥ (E y))) _)
      (tri3 (r.map p) (E x) (E y)) z fun z => ?_
  unfold R
  rw [viaEnc, viaEnc, viaEnc, tri_enc, tri_enc, side_via r hne, ← both_via h r hne,
    show (viaPhase r _ x).a = viaConn r _ x.a from rfl, SymmetryAPI.triple_via]
  rw [← mul_assoc, mul_right_comm _ bias]

lemma quart_reflect (r : Reflection) (p : ESU) (x y z w) :
    let R := viaPhaseMat r p.2
    quartAt p (R *ᵥ x) (R *ᵥ y) (R *ᵥ z) (R *ᵥ w) =
    quartAt (r.map p) x y z w := by
  intro R
  refine enc_both phase (mulVec_slot (quart1 p (R *ᵥ y) (R *ᵥ z) (R *ᵥ w)) _)
      (quart1 (r.map p) y z w) x fun x => ?_
  refine enc_both phase (mulVec_slot (quart2 p (R *ᵥ (E x)) (R *ᵥ z) (R *ᵥ w)) _)
      (quart2 (r.map p) (E x) z w) y fun y => ?_
  refine enc_both phase (mulVec_slot (quart3 p (R *ᵥ (E x)) (R *ᵥ (E y)) (R *ᵥ w)) _)
      (quart3 (r.map p) (E x) (E y) w) z fun z => ?_
  refine enc_both phase (mulVec_slot (quart4 p (R *ᵥ (E x)) (R *ᵥ (E y)) (R *ᵥ (E z))) _)
      (quart4 (r.map p) (E x) (E y) (E z)) w fun w => ?_
  unfold R
  rw [viaEnc, viaEnc, viaEnc, viaEnc, quart_enc, quart_enc,
    ← SymmetryAPI.quart_via]
  rfl
end

/-! ## Hessian increment -/

lemma unit_eq (i) : Micro.unit i = E (B i) := by
  rw [enc_vector]
  exact funext fun _ => by rw [Micro.unit_apply, Pi.single_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma tail_a (i) : (B (.inr i)).a = 0 := by
  apply packA.injective
  funext a
  rw [map_zero, ← pack_a, apply_vector, ite_eq_right (by simp), Pi.zero_apply]

lemma main_a [Pencil.API] (q i j) : Pencil.main q (.inl i) j = 0 := by
  have h : Pencil.rowA * trimA = 0 := by
    have hh := Pencil.API.rowA_left
    rw [show trimA = 1 - Pencil.rowAᴴ * Pencil.rowA from by rw [hh, sub_sub_cancel],
        Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        Pencil.API.rowA_right, Matrix.one_mul, sub_self]
  rw [← Pencil.API.rowA_mul (Pencil.main q), ← Pencil.API.trim_main, ← Matrix.mul_assoc, h,
    Matrix.zero_mul, Matrix.zero_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma sand [Pencil.API] (q) {A D : Matrix Ix.Phase Ix.Phase ℂ}
    (h : ∀ i j, A (.inr i) (.inr j) = D (.inr i) (.inr j)) :
    (Pencil.main q)ᴴ * A * Pencil.main q = (Pencil.main q)ᴴ * D * Pencil.main q := by
  refine Matrix.ext fun _ _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i
  · rw [main_a, mul_zero, mul_zero]
  · apply congrArg (· * _)
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases j
    · rw [conjTranspose_apply, main_a, star_zero, zero_mul, zero_mul]
    · rw [h]

def hess (p : ESU) (P u v : Phase) :=
  quadratic p P.solder u v - quadratic p 1 u v +
  pairBracket u.b P.a v.a + pairBracket v.b P.a u.a + pairBracket P.b u.a v.a

lemma base_apply (P p i j) : baseCell P p i j = ↑(bias * hess p P (B i) (B j)) := rfl

lemma mass_apply (p : ESU) (e i j) :
    Pencil.mass p.2 e i j = ↑(bias * quadratic p e (B i) (B j)) := rfl

section
variable [PairingAPI]

lemma bracket_zero (b a) : pairBracket b a 0 = 0 :=
  (rlin (pairBracket_bil b) a).map_zero

lemma hess_zero (p u v) : hess p 0 u v = 0 := by
  unfold hess
  have a0 : Phase.a 0 = 0 := rfl
  have b0 : Phase.b 0 = 0 := rfl
  rw [solder_eq, a0, b0, legPart_lin.map_zero, add_zero, sub_self,
    pairBracket_comm _ 0, bracket_zero, pairBracket_comm _ 0, bracket_zero]
  simpa only [zero_add] using (pairBracket_lin u.a v.a).map_zero

lemma hess_tail (p P) {u v : Phase} (hu : u.a = 0) (hv : v.a = 0) :
    hess p P u v = quadratic p P.solder u v - quadratic p 1 u v := by
  simp only [hess, hu, hv, bracket_zero, add_zero]

lemma solder_add [ReflectionAPI] (g f p) :
    bothSolder (g + f) p = bothSolder g p + sideSign p • legPart (doublePhase f p).a := by
  have h : doublePhase (g + f) p = doublePhase g p + doublePhase f p := by
    unfold doublePhase doubled
    split
    · rfl
    · exact ((viaPhase_unit wall).lin _).map_add _ _
  rw [← signed_solder, ← signed_solder, h, smul_add, solder_eq, solder_eq,
    ← legPart_lin.map_smul, add_assoc, ← legPart_lin.map_add]
  rfl

variable [TensorAPI]

lemma hess_comm (p P u v) : hess p P u v = hess p P v u := by
  unfold hess
  rw [quadratic_comm _ _ u, quadratic_comm _ _ u, pairBracket_comm P.b u.a, add_right_comm _ _ (pairBracket v.b _ _)]

lemma base_smooth :
    ContDiff ℝ ∞ (fun x : Tcr × Phase => AtI.baseCell x.1 x.2) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  let u := B i
  let v := B j
  have hs : ContDiff ℝ ∞ (fun x : Tcr × Phase => x.2.solder) := solder_smooth.comp contDiff_snd
  have ha : ContDiff ℝ ∞ (fun x : Tcr × Phase => x.2.a) := contDiff_snd.fst
  have hb : ContDiff ℝ ∞ (fun x : Tcr × Phase => x.2.b) := contDiff_snd.snd.fst
  have hf : ContDiff ℝ ∞ (fun x : Tcr × Phase => x.1) := contDiff_fst
  have h1 := quadratic_smooth.comp (hf.prodMk (hs.prodMk (contDiff_const (c := (u,v)))))
  have h2 := quadratic_smooth.comp (hf.prodMk (contDiff_const (c := (1,u,v))))
  have h3 := pairBracket_smooth.comp
      ((contDiff_const (c := u.b)).prodMk (ha.prodMk (contDiff_const (c := v.a))))
  have h4 := pairBracket_smooth.comp
      ((contDiff_const (c := v.b)).prodMk (ha.prodMk (contDiff_const (c := u.a))))
  have h5 := pairBracket_smooth.comp (hb.prodMk (contDiff_const (c := (u.a,v.a))))
  have hall := Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := bias)).mul
    ((((h1.sub h2).add h3).add h4).add h5))
  simpa only [Function.comp_def] using! hall

end

section
variable [TensorAPI]

lemma triple_zero (p e u v) : triple p e 0 u v = 0 :=
  (triple_lin p e u v).map_zero
lemma quart_zero (p a u v) : quart p 0 a u v = 0 :=
  (llin (quart_lin p u v) a).map_zero

omit [TensorAPI] in
lemma triple_tail [PairingAPI] (p e a) {u v : Phase} (hu : u.a = 0) (hv : v.a = 0) :
    triple p e a u v = current p e (legPart a) u v := by
  unfold triple AtI.triple current
  rw [hu, hv, bracket_zero, bracket_zero, add_zero, zero_div, add_zero]

lemma quad_signed (p e a u v) :
    quadratic p (e + sideSign p • legPart a) u v =
    quadratic p e u v + sideSign p * current p e (legPart a) u v +
      quart p a a u v / 2 := by
  have ht : current p e (sideSign p • legPart a) u v = _ :=
    (current_lin ..).map_smul (sideSign p) (legPart a)
  have hk : contact p (sideSign p • legPart a) (sideSign p • legPart a) u v =
      quart p a a u v := by
    let F := fun x y => contact p x y u v
    have h : IsBilinearMap ℝ F := contact_lin ..
    change F _ _ = F _ _
    rw [h.smul_left, h.smul_right, smul_smul, sign_sq, one_smul]
  rw [quadratic_shift, hk, ht, smul_eq_mul]

variable [PairingAPI] [Primitive] [StagePt]

lemma pow_tail (p x) {i j} (hi : (B i).a = 0) (hj : (B j).a = 0) :
    powMatrix p (E x) i j =
    ↑((sideSign p * bias) * current p (bothSolder pump p) (legPart x.a) (B i) (B j) +
      (bias * quart p x.a x.a (B i) (B j))/2) := by
  simp only [powMatrix, of_apply, unit_eq, triShuffle, quartShuffle,
    tri_enc, quart_enc, hi, hj, triple_zero, quart_zero,
    mul_zero, Complex.ofReal_zero, zero_add]
  rw [triple_tail _ _ _ hi hj, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]

set_option backward.isDefEq.respectTransparency.types false in
lemma base_pow [Pencil.API] [ReflectionAPI] (f : ESU → Phase) (p : ESU) :
    (Pencil.main p.2)ᴴ *
      (baseMatrix p + powMatrix p (E (doublePhase f p))) *
      Pencil.main p.2 =
    (Pencil.main p.2)ᴴ *
      (Pencil.mass p.2 (bothSolder (pump + f) p) - Pencil.mass p.2 1) *
      Pencil.main p.2 := by
  refine sand _ fun i j => ?_
  rw [Matrix.add_apply, Matrix.sub_apply, pow_tail _ _ (tail_a i) (tail_a j),
    baseMatrix, base_apply, hess_tail _ _ (tail_a i) (tail_a j), signed_solder,
    mass_apply p, mass_apply p, solder_add, quad_signed, ← Complex.ofReal_add,
    ← Complex.ofReal_sub]
  rw [mul_sub, mul_add bias (_ + _), mul_add, ← mul_div_assoc, ← mul_assoc bias,
    mul_comm bias (sideSign p), sub_add_eq_add_sub, ← add_assoc]
end

theorem mkRawBasic [Primitive] [Tools] [TensorAPI] [PairingAPI]
    [SymmetryAPI] [CovarianceAPI] : RawBasic where
  k_dag := k_dag
  k_bar := cov_k.bar
  phase_bar := cov_phase.bar
  conn_bar := by intro; rw [raw_conn]; exact cov_conn.bar
  k_reflect := cov_k.reflect
  phase_reflect := cov_phase.reflect
  conn_reflect r := by rw [raw_conn, reflectConn, CoreAPI.pull_conn]; exact cov_conn.reflect r
  triCoeff_eq _ _ _ _ := rfl
  quartCoeff_eq _ _ _ _ _ := rfl
  tri_real _ _ _ _ := by rw [tri_coeff]; exact Complex.conj_ofReal _
  quart_real _ _ _ _ _ := by rw [quart_coeff]; exact Complex.conj_ofReal _
  tri_comm _ _ _ _ := by rw [tri_coeff, tri_coeff, triple_comm]
  quart_comm _ _ _ _ _ := by rw [quart_coeff, quart_coeff, quart_comm]
  quart_swap _ _ _ _ _ := by rw [quart_coeff, quart_coeff, quart_symm]
  tri_reflect := tri_reflect
  quart_reflect := quart_reflect
  baseCell_smooth := base_smooth
  baseCell_zero p := Matrix.ext fun _ _ => by
    rw [base_apply, hess_zero, mul_zero, Complex.ofReal_zero, Matrix.zero_apply]
  baseCell_real _ _ _ _ := by rw [base_apply]; exact Complex.conj_ofReal _
  baseCell_adj _ _ := Matrix.ext fun _ _ => by
    rw [conjTranspose_apply, base_apply, base_apply, hess_comm]
    exact Complex.conj_ofReal _
  base_pow := base_pow

/-! ## Base covariance -/

section
variable [PairingAPI]

lemma hess_second (p P u v κ η) :
    hess p P u v = second p P u κ v η - second p 0 u κ v η := by
  rw [← sub_zero (hess ..), ← hess_zero p u v]
  unfold hess second
  abel

lemma hess_congr (p) {P Q : Phase} (ha : P.a = Q.a) (hb : P.b = Q.b) (u v) :
    hess p P u v = hess p Q u v := by
  unfold hess
  rw [solder_eq, solder_eq, ha, hb]

variable [TensorAPI]

lemma hess_rlin (p P u) : IsLinearMap ℝ (hess p P u) := by
  let a : Phase →ₗ[ℝ] Frm TAlg := ⟨⟨Phase.a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let b : Phase →ₗ[ℝ] Two TAlg := ⟨⟨Phase.b, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let q e := (rlin (quadratic_bil p e) u).mk' _
  let t x y := ((rlin (pairBracket_bil x) y).mk' _).comp a
  let s := ((pairBracket_lin P.a u.a).mk' _).comp b
  exact (q P.solder - q 1 + t u.b P.a + s + t P.b u.a).isLinear

lemma hess_llin (p P v) : IsLinearMap ℝ (fun u => hess p P u v) := by
  rw [show (fun u => hess p P u v) = hess p P v from funext fun _ => hess_comm ..]
  exact hess_rlin ..

lemma base_enc (p P u v) : E u ⬝ᵥ baseCell P p *ᵥ E v = ↑(bias * hess p P u v) := by
  refine sum_encoded phase u (hess_llin ..) _ fun i => ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine sum_encoded phase v (hess_rlin ..) _ fun j => ?_
  rw [enc_apply, base_apply, enc_apply, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1; ac_rfl

end

section
variable [StagePt] [ReflectionAPI] [SymmetryAPI] [PairingAPI]

def primary (p) := sideSign p • doublePhase pump p

lemma primary_via (h : pullPhase .inversion pump = pump)
    (r : Reflection) {p : ESU} (hne : ESU.z p ≠ 0) (u v) :
    hess p (primary p) (viaPhase r p.2 u) (viaPhase r p.2 v) =
    hess (r.map p) (primary (r.map p)) u v := by
  have h0 := ((viaPhase_unit inversion).lin p.2)
  symm
  calc
    _ = hess p (viaPhase inversion p.2 (primary (r.map p))) _ _ := by
      rw [hess_second _ _ _ _ 0 0, ← SymmetryAPI.second_via, ← SymmetryAPI.second_via r p 0,
          h0.map_zero, ← hess_second]
    _ = _ := by
      unfold primary
      rw [h0.map_smul, side_via r hne, ← double_via h r hne]
      refine hess_congr _ ?_ ?_ _ _
      · change _ • (1:ℝ) • _ = sideSign p • connSign r • _
        rw [one_smul, smul_smul]
      · change _ • (-1:ℝ) • _ = sideSign p • (-connSign r) • _
        rw [smul_smul, smul_smul, mul_neg_one, mul_neg]

lemma base_reflect [TensorAPI] [Period] (hp : Background pump)
    (r : Reflection) {p : ESU} (hne : ESU.z p ≠ 0) :
    baseMatrix p * viaPhaseMat r p.2 = viaPhaseMat r p.2 * baseMatrix (r.map p) := by
  have h : (viaPhaseMat r p.2)ᵀ = viaPhaseMat r (r.space p.2) := by
    unfold viaPhaseMat
    rw [← matrix_adjoint]
    exact (swing (viaPhase_unit r)).adjoint ..
  refine matrix_ext_dot_enc phase phase fun x y => ?_
  rw [dotProduct_comm _ (E y), dotProduct_comm (_ *ᵥ _) (E y), ← mulVec_mulVec,
      viaEnc, ← mulVec_mulVec, dotProduct_mulVec _ (viaPhaseMat r p.2),
      ← mulVec_transpose, h, viaEnc, baseMatrix, baseMatrix, base_enc, base_enc,
      ← primary, ← primary, ← primary_via hp.inversion r hne,
      (viaPhase_unit r).inv]
end

/-! ## Periodic, piecewise continuous representatives -/

open MeasureTheory

lemma memLp_if [Period] [BaseAPI] {X : Type} [NormedAddCommGroup X] {f g : ESU → X}
    (hf : Continuous f) (hg : Continuous g) (p) :
    MemLp (fun x => if 0 ≤ ESU.z x then f x else g x) p cylVol := by
  have hz₀ : Continuous S3.z := (continuous_apply _).comp continuous_subtype_val
  have hz : Continuous ESU.z := hz₀.comp continuous_snd
  have hs : MeasurableSet {x | 0 ≤ ESU.z x} :=
    (isClosed_le continuous_const hz).measurableSet
  exact MemLp.piecewise (s := {x | 0 ≤ ESU.z x}) hs ((memLp_cylVol hf).restrict _) ((memLp_cylVol hg).restrict _)

section
variable [Period] [BaseAPI] [StagePt] [ReflectionAPI]

lemma lives {X : Type} [NormedAddCommGroup X]
    (hp : Background pump) (g : Tcr × ℝ × Phase → X)
    (hg : Continuous g)
    {f : ESU → X} (h : ∀ p, f p = g (ESU.I₀ p, sideSign p, primary p)) :
    Per f ∧ MemLp f ⊤ cylVol := by
  let u := pump
  let v := pullPhase wall u
  have pu : Per u := hp.per
  have pv : Per v := fun p => congrArg (viaPhase wall p.2) (pu (wall.map p))
  have cu : Continuous u := hp.smooth.continuous
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun _ =>
    (pull_smooth le_rfl (viaPhase_unit wall).toTurns wall hp.smooth.cmAt).continuousAt
  let r p := g (ESU.I₀ p, 1, u p)
  let s p := g (ESU.I₀ p, -1, -v p)
  have hf : f = fun p => if 0 ≤ ESU.z p then r p else s p := by
    funext p
    rw [h]
    unfold primary sideSign doublePhase doubled
    split
    · rw [one_smul]
    · rw [neg_one_smul]; rfl
  rw [hf]
  constructor
  · intro p
    dsimp only
    rw [show ESU.z (ESU.shift _ p) = ESU.z p from rfl]
    unfold r s
    rw [pu p, pv p]
    rfl
  · have ci := (I₀_cm (k := 0)).continuous
    exact memLp_if (hg.comp (ci.prodMk (continuous_const.prodMk cu)))
      (hg.comp (ci.prodMk (continuous_const.prodMk cv.neg))) ⊤

lemma base_lives [PairingAPI] [TensorAPI] (hp : Background pump) :
    Per baseMatrix ∧ MemLp baseMatrix ⊤ cylVol :=
  lives hp _ (base_smooth.continuous.comp (continuous_fst.prodMk continuous_snd.snd))
    (fun _ => rfl)

lemma tri_lives [PairingAPI] [Pencil.API] [Primitive] (hp : Background pump) (a i j) :
    Per (fun p => triCoeff p a i j) ∧ MemLp (fun p => triCoeff p a i j) ⊤ cylVol := by
  apply lives hp (fun x => x.2.1 * AtI.triCell x.1 x.2.2.solder a i j)
  · refine (Complex.continuous_ofReal.comp continuous_snd.fst).mul ?_
    have ht := continuous_pi_iff.mp (continuous_pi_iff.mp
      (continuous_pi_iff.mp Pencil.API.triCell_smooth.continuous a) i) j
    have hs : Continuous (fun x : Tcr × ℝ × Phase => (x.1,x.2.2.solder)) :=
      continuous_fst.prodMk (solder_smooth.continuous.comp continuous_snd.snd)
    simpa only [Function.comp_def] using (ht.comp hs)
  · intro p
    rw [primary, signed_solder]
    rfl
end

lemma quart_cont [Pencil.API] [Primitive] (a b i j) :
    Continuous (fun p => quartCoeff p a b i j) := by
  have ht := continuous_pi_iff.mp (continuous_pi_iff.mp (continuous_pi_iff.mp
    (continuous_pi_iff.mp Pencil.API.quartCell_smooth.continuous a) b) i) j
  change Continuous (fun p : ESU => AtI.quartCell (ESU.I₀ p) a b i j)
  simpa only [Function.comp_def] using (ht.comp (I₀_cm (k := 0)).continuous)

theorem mkCoeffLiving [Primitive] [Tools] [TensorAPI] [PairingAPI]
    [SymmetryAPI] : CoeffLiving where
  base_per hp := (base_lives hp).1
  base_memLp hp := (base_lives hp).2
  base_reflect := base_reflect
  tri_per hp a i j := (tri_lives hp a i j).1
  tri_memLp hp a i j := (tri_lives hp a i j).2
  quart_per _ _ _ _ _ := rfl
  quart_memLp a b i j := memLp_cylVol (quart_cont a b i j)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.Bridge.mkRawBasic SmoothBranching.ADS.Action.Bridge.mkCoeffLiving

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Bridge
