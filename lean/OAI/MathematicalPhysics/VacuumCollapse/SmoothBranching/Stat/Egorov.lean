module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatEgAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.HardProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PropEngine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignBracket

/-!
# Transport hierarchy for long Egorov

Egorov theorems for V.D1.3.

* Match Weyl terms to transport and estimate error locally via jets.
  For real symbols we also estimate **real part** of the error to higher order.
* In a tube of good trajectories, build symbols with controlled spacetime
  supports and jets by solving transport successively. Apply error of
  matching as the next source. This iterates to any fixed precision.
* Also for the first correction to a real scalar, take only the purely
  imaginary part (the real projection of the source being smaller).
  Its local estimates can use sharper budgets.
* These parametrices let us deduce both Egorov statements assuming a
  more direct operator defect calculation, `Quantizes`, proved last.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Egorov

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Extensions.Matrix

section
open Micro.Extensions
open scoped Ultra.Grow

open Ultra Micro Set Filter Function
open scoped Topology Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC
sb_fix_matrix

variable {n : ℕ} {I E : Type} [Fintype I]
local notation "M" => Matrix I I ℂ
local notation "W" => MSym n I I
local notation "σ" => Mix.comp (1/2) (1/2) (1/2)

/-! ### Real/imaginary projections -/

def liftR : Matrix I I ℝ →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => a.map Complex.ofReal
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp [Complex.real_smul] }

def im : M →L[ℝ] Matrix I I ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => a.map Complex.im
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }

def tr : M →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => a.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun _ _ => rfl }

def C : M →L[ℝ] M := tr.comp cmatStarL

/-- Select real (`d=1`) or purely imaginary (`d=-1`) part. -/
def sel (d : ℝ) : M →L[ℝ] M :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ M + d • C)

theorem sel_eq (d) (m : M) : sel d m = (2:ℝ)⁻¹ • (m + d • C m) := rfl

theorem C_apply (m : M) i j : C m i j = conj (m i j) := rfl

theorem liftR_apply (m : Matrix I I ℝ) : liftR m = m.map Complex.ofReal := rfl

theorem im_apply (m : M) : im m = m.map Complex.im := rfl

theorem C_mul (m n : M) : C (m*n) = C m * C n := by
  ext; simp [C_apply, Matrix.mul_apply]

theorem C_smul (c : ℂ) (m : M) : C (c • m) = conj c • C m := by
  ext; simp [C_apply]

theorem sel_mv {c : ℂ} {d : ℝ} (hc : conj c = c * d) (m : M) :
    sel 1 (c • m) = c • sel d m := by
  rw [sel_eq, sel_eq, C_smul, one_smul, hc, smul_comm c, smul_add c, mul_smul, Complex.coe_smul]

theorem sel_star (d : ℝ) (m : M) : sel d mᴴ = (sel d m)ᴴ := by
  have h : C mᴴ = (C m)ᴴ := by ext; rfl
  simp only [sel_eq, h, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, star_trivial]

theorem sel_mul {m : M} (hm : C m = m) (d : ℝ) (n : M) :
    sel d (m*n) = m * sel d n := by
  rw [sel_eq, sel_eq, C_mul, hm, mul_smul_comm, mul_add, mul_smul_comm]

theorem sel_mul' {n : M} (hn : C n = n) (d : ℝ) (m : M) :
    sel d (m*n) = sel d m * n := by
  rw [sel_eq, sel_eq, C_mul, hn, smul_mul_assoc, add_mul, smul_mul_assoc]

theorem sel_re (m : M) : sel 1 m = liftR (m.map Complex.re) := by
  ext
  apply Complex.ext <;> simp [sel_eq, C_apply, liftR_apply]
  ring

theorem sel_im (m : M) : sel (-1) m = Complex.I • liftR (im m) := by
  ext
  apply Complex.ext <;> simp [sel_eq, C_apply, liftR_apply, im_apply]
  ring

theorem split (m : M) : sel (-1) m = m - sel 1 m := by
  ext
  apply Complex.ext <;> simp [sel_re, sel_im, liftR_apply, im_apply]

theorem C_skew (m : M) : C (egSkew m) = egSkew m := by
  ext
  simp only [C_apply, egSkew, Matrix.map_apply, Complex.conj_ofReal]

theorem skew_star (m : M) : (egSkew m)ᴴ = -egSkew m := by ext; simp [egSkew]; ring

/-! ### Action of a given degree; parity -/

def term (j : ℕ) (F b : W) : W :=
  fun z => mixTerm σ j F b z + mixTerm σ j b (fun x => (F x)ᴴ) z

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {a : PS n → E} {z : PS n} {k : ℕ}

theorem path_map (L : E →L[ℝ] J) (ha : ContDiffAt ℝ k a z)
    (l : List (PhaseDir n)) (hl : l.length ≤ k) :
    pzs l (fun x => L (a x)) z = L (pzs l a z) := by
  induction l generalizing z with
  | nil => rfl
  | cons d l ih =>
    have h : ContDiffAt ℝ 1 (pzs l a) z :=
      pzs_cda ha l (by rw [add_comm]; exact_mod_cast hl)
    have e : pzs l (fun x => L (a x)) =ᶠ[𝓝 z] L ∘ pzs l a :=
      (ha.eventually (by simp)).mono fun x hx => ih hx (Nat.le_of_succ_le hl)
    rw [pzs, pzs, pz, pz, e.fderiv_eq,
      (L.hasFDerivAt.comp z (h.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    rfl

theorem path_add {b : PS n → E} (ha : ContDiffAt ℝ k a z) (hb : ContDiffAt ℝ k b z)
    (l : List (PhaseDir n)) (hl : l.length ≤ k) :
    pzs l (a+b) z = pzs l a z + pzs l b z := by
  let fst := ContinuousLinearMap.fst ℝ E E
  let snd := ContinuousLinearMap.snd ℝ E E
  exact (path_map (fst+snd) (ha.prodMk hb) l hl).trans
    (congrArg₂ (· + ·) (path_map fst (ha.prodMk hb) l hl).symm
      (path_map snd (ha.prodMk hb) l hl).symm)
end

theorem parity {j : ℕ} (t : MixTrace n j) :
    conj (t.coeff σ) = t.coeff σ * ↑((-1:ℝ)^j) := by
  have h (u : MixStep n) : conj (u.coeff σ) = u.coeff σ * (-1) := by
    simp [MixStep.coeff]
  simp only [MixTrace.coeff, map_prod, h, Finset.prod_mul_distrib]
  simp

/-- To take real part, move selector onto `F`, with sign by degree.
Uses conjugation parity of each trace coefficient (one purely
imaginary factor per differentiation step). -/
theorem term_real (j : ℕ) {F b : W} {z : PS n}
    (hF : ContDiffAt ℝ (↑(2*j : ℕ)) F z)
    (hb : ContDiffAt ℝ (↑(2*j : ℕ)) b z)
    (hr : ∀ x, C (b x) = b x) :
    sel 1 (term j F b z) = term j (fun x => sel ((-1)^j) (F x)) b z := by
  let d := (-1:ℝ)^j
  have fact (m : M) : sel 1 ((j.factorial:ℂ)⁻¹ • m) = (j.factorial:ℂ)⁻¹ • sel 1 m :=
    sel_mv (by simp) _
  have cr (l : List (PhaseDir n)) (hl : l.length ≤ 2*j) : C (pzs l b z) = pzs l b z := by
    rw [← path_map C hb l hl]
    simp_rw [hr]
  have p (l : List (PhaseDir n)) (hl : l.length ≤ 2*j) :
      pzs l (fun x => (sel d (F x))ᴴ) z = sel d (pzs l (fun x => (F x)ᴴ) z) := by
    simp_rw [← sel_star]
    exact path_map (sel d) hF.cmat_star l hl
  simp only [term, mixTerm_eq, map_add, fact, map_sum]
  congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun t _ => ?_
  · rw [sel_mv (parity t), sel_mul' (cr _ t.right_le), path_map _ hF _ t.left_le]
  · rw [sel_mv (parity t), sel_mul (cr _ t.left_le), p _ t.right_le]

theorem term_add (j : ℕ) (F : W) {a b : W} {z : PS n}
    (ha : ContDiffAt ℝ (↑(2*j : ℕ)) a z)
    (hb : ContDiffAt ℝ (↑(2*j : ℕ)) b z) :
    term j F (a+b) z = term j F a z + term j F b z := by
  unfold term
  rw [add_add_add_comm (mixTerm _ _ F a z)]
  congr 1 <;> rw [mixTerm_eq, mixTerm_eq, mixTerm_eq, ← smul_add, ← Finset.sum_add_distrib] <;>
    congr 1 <;> refine Finset.sum_congr rfl fun t _ => ?_
  · rw [path_add ha hb _ t.right_le, mul_add, smul_add]
  · rw [path_add ha hb _ t.left_le, add_mul, smul_add]

theorem action_succ (m : ℕ) (F b : W) :
    egAction (m+1) F b = egAction m F b + term m F b := by
  simp only [egAction, mixTaylor_succ]
  rw [add_add_add_comm]; rfl

theorem action_add (m : ℕ) (F : W) {a b : W} {z : PS n}
    (ha : ContDiffAt ℝ (↑(2*m : ℕ)) a z)
    (hb : ContDiffAt ℝ (↑(2*m : ℕ)) b z) :
    egAction m F (a+b) z = egAction m F a z + egAction m F b z := by
  induction m with
  | zero => simp [egAction, mixTaylor_zero]
  | succ m ih =>
    have h : (↑(2*m : ℕ) : WithTop ℕ∞) ≤ ↑(2*m.succ : ℕ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 m.le_succ
    replace ha := ha.of_le h
    replace hb := hb.of_le h
    simp only [action_succ, Pi.add_apply, ih ha hb, term_add m F ha hb]
    rw [add_add_add_comm]

variable [DecidableEq I]

def lower (h : PS n → ℝ) (F : W) : W :=
  F + Complex.I • (fun z => h z • (1 : M))

def tail (h : PS n → ℝ) (F : W) : W :=
  fun z => lower h F z - egSkew (F z)

theorem star_lower (h : PS n → ℝ) (F : W) :
    (fun z => (lower h F z)ᴴ) = (fun z => (F z)ᴴ) + (-Complex.I) • (fun z => h z • (1 : M)) := by
  funext z
  simp [lower]

theorem principal_zero (h : PS n → ℝ) (F b : W) (z : PS n) :
    term 0 (tail h F) b z =
      term 0 F b z - (egSkew (F z) * b z - b z * egSkew (F z)) := by
  simp only [term, mixTerm_zero, tail, Matrix.conjTranspose_sub, skew_star]
  rw [show (lower h F z)ᴴ = _ from congrFun (star_lower h F) z]
  simp only [lower, Pi.add_apply, Pi.smul_apply, add_mul, sub_mul, mul_sub, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_neg, neg_smul, Pi.neg_apply]
  abel

omit [Fintype I] [DecidableEq I] in
theorem double (x : M) :
    (2*Complex.I)⁻¹ • (Complex.I • x) + (2*Complex.I)⁻¹ • (Complex.I • x) = x := by
  rw [smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, ← add_smul]
  norm_num

theorem principal_one {h : PS n → ℝ} {F : W} {z : PS n}
    (hh : DifferentiableAt ℝ h z)
    (hf : DifferentiableAt ℝ F z) (b : W) :
    term 1 (lower h F) b z = term 1 F b z + hamApply h b z := by
  have hf' : DifferentiableAt ℝ (fun w => (F w)ᴴ) z :=
    (cmatStarL (𝕜 := ℂ)).differentiableAt.comp z hf
  simp only [term, mixTerm_one_weyl, Pi.smul_apply]
  rw [star_lower, lower, pbracket_add_left hf ((hh.smul_const _).const_smul _),
    pbracket_add_right _ hf' ((hh.smul_const _).const_smul _),
    pbracket_const_smul_left, pbracket_const_smul_right, Pi.smul_apply, Pi.smul_apply,
    pbracket_ham_left hh, pbracket_ham_right _ hh, smul_add, smul_add,
    neg_smul, smul_neg Complex.I, neg_neg, add_add_add_comm, double]

theorem match_two {h : PS n → ℝ} {F : W} {z : PS n}
    (hz : z.2 ≠ 0) (hh : DifferentiableAt ℝ h z)
    (hf : DifferentiableAt ℝ F z) (b : W) :
    egError 2 h F b z = term 0 (tail h F) b z + term 1 (lower h F) b z := by
  rw [egError, ite_eq_right hz, action_succ, action_succ, principal_zero, principal_one hh hf]
  simp only [Pi.add_apply, egAction, mixTaylor_zero, Pi.zero_apply, egLead]
  abel

omit [DecidableEq I] in
theorem match_step (m : ℕ) (h : PS n → ℝ) (F b : W) {z : PS n} (hz : z.2 ≠ 0) :
    egError (m+1) h F b z = egError m h F b z + term m F b z := by
  rw [egError, egError, ite_eq_right hz, ite_eq_right hz, action_succ, Pi.add_apply]
  abel

/-! ### Matched bounds -/

theorem sel_lower (h : PS n → ℝ) (F : W) (z : PS n) :
    sel (-1) (lower h F z) = Complex.I • liftR ((F z).map Complex.im + h z • 1) := by
  rw [sel_im]
  have e : im (lower h F z) = (F z).map Complex.im + h z • 1 := by
    ext i j
    by_cases i = j <;> simp [*, im_apply, lower]
  rw [e]

theorem re_lower (h : PS n → ℝ) (F : W) (z : PS n) :
    sel 1 (lower h F z) = sel 1 (F z) := by
  ext i j
  by_cases i = j <;> simp [*, sel_re, liftR_apply, lower]

theorem sel_tail (h : PS n → ℝ) (F : W) (z : PS n) :
    sel 1 (tail h F z) =
      (2:ℝ)⁻¹ • liftR (((F z) + (F z).transpose).map Complex.re) := by
  rw [tail, map_sub, re_lower]
  ext
  simp [sel_re, liftR_apply, egSkew]
  ring

theorem im_tail (h : PS n → ℝ) (F : W) (z : PS n) :
    sel (-1) (tail h F z) = sel (-1) (lower h F z) := by
  have e : sel (-1) (egSkew (F z)) = 0 := by simp [sel_eq, C_skew]
  rw [tail, map_sub, e, sub_zero]

section
variable {c : Budget} {p D t A B : Hy ℝ} {z : Hy (PS n)}
variable {h : Hy (ℝ → PS n → ℝ)} {F b : Hy (ℝ → MSym n I I)}

local notation "Q[" a "]" f:arg => TGoodAt c D p 1 a f t (Prod.fst z) (Prod.snd z)

variable (hm : Matches c D p h F t z)
include hm

theorem degreeZero : Q[D] (fun r x => sel 1 (F r x)) :=
  (hm.re.map (liftR (I := I))).congr (.of_forall (fun [_] => .of_forall fun _ => sel_re _))

theorem minusOne : Q[D/p] (fun r x => sel (-1) (lower (h r) (F r) x)) :=
  ((hm.im.map (liftR (I := I))).const_smul_std Complex.I).congr
    (.of_forall (fun [_] => .of_forall fun _ => sel_lower ..))

theorem minusTwo : Q[D / p^2] (fun r x => sel 1 (tail (h r) (F r) x)) :=
  ((hm.sym.map (liftR (I := I))).const_smul_std ((2:ℝ)⁻¹)).congr
    (.of_forall (fun [_] => .of_forall fun _ => sel_tail ..))

variable (hp : 1 ≲[c] p)
include hp

theorem gradeTail : Q[D/p] (fun r => tail (h r) (F r)) :=
  ((minusOne hm).add ((minusTwo hm).mono (by ugrow [hp]))).congr
    (.of_forall (fun [_] => .of_forall fun _ => by
      dsimp only [uncurry]; rw [← im_tail, split, sub_add_cancel]))

theorem gradeLower : Q[D] (fun r => lower (h r) (F r)) :=
  (((minusOne hm).mono (B := D) (by ugrow [hp])).add (degreeZero hm)).congr
    (.of_forall (fun [_] => .of_forall fun _ => by
      simp only [uncurry, split, re_lower, sub_add_cancel]))

theorem gradeSkew : Q[D] (fun r x => egSkew (F r x)) :=
  ((gradeLower hm hp).sub ((gradeTail hm hp).mono (by ugrow [hp]))).congr
    (.of_forall (fun [_] => .of_forall fun _ => by simp [uncurry, tail]))

theorem gradeFull : Q[D*p] F :=
  let prin := ((hm.ham.smul (TGoodAt.const (Budget.Bound.const ‖(1:M)‖))).const_smul_std
    Complex.I).mono (B := D*p) (by ugrow [])
  (((gradeLower hm hp).mono (by ugrow [hp])).sub prin).congr
    (.of_forall (fun [_] => .of_forall fun _ => by simp [uncurry, lower]))

variable (hD : Ev (D ≠ 0))
include hD

omit hm [DecidableEq I] in
theorem gradeTerm (hf : Q[A] F) (hb : Q[B] b) (j : ℕ) :
    Q[A * B * (1/p)^j] (fun r => term j (F r) (b r)) :=
  have pn : Ev (p ≠ 0) := by ugrow [hp]
  (hf.mixTerm hb hD pn ev_one_ne σ j).add
    ((hb.mixTerm (hf.map cmatStarL) hD pn ev_one_ne σ j).mono (by ugrow []))

omit hm [DecidableEq I] [Fintype I] in
theorem germCd [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy (ℝ → PS n → E)}
    (ha : Q[A] a) (k : ℕ) :
    Ev (∀ᶠ w in 𝓝 (t,z), ContDiffAt ℝ k (a w.1) w.2) := by
  filter_upwards [ha.cd hD (by ugrow [hp]) ev_one_ne k] with _ h
  exact (h.eventually (by simp)).mono fun w hw =>
    hw.comp (g := uncurry a) (f := fun x => (w.1,x)) w.2 ((contDiffAt_const (c := w.1)).prodMk contDiffAt_id)

variable (hz : Ev (z.2 ≠ 0))
include hz

theorem germTwo (b : Hy (ℝ → W)) :
    Ev (∀ᶠ w in 𝓝 (t,z), egError 2 (h w.1) (F w.1) (b w.1) w.2 =
      term 0 (tail (h w.1) (F w.1)) (b w.1) w.2 +
      term 1 (lower (h w.1) (F w.1)) (b w.1) w.2) := by
  filter_upwards [germCd hp hD hm.ham 1, germCd hp hD (gradeFull hm hp) 1, hz] with _ hh hf hz
  filter_upwards [hh, hf, continuousAt_snd.snd.eventually_ne hz] with w hh hf hz
  exact match_two hz (hh.differentiableAt (by simp)) (hf.differentiableAt (by simp)) _

theorem gradeError (hb : Q[A] b) {m : ℕ} (hj : 2 ≤ m) :
    Q[D * A / p] (fun r => egError m (h r) (F r) (b r)) := by
  induction m, hj using Nat.le_induction with
  | base =>
    exact (((gradeTerm hp hD (gradeTail hm hp) hb 0).mono (B := D*A/p) (by ugrow [])).add
      ((gradeTerm hp hD (gradeLower hm hp) hb 1).mono (by ugrow []))).congr
      (germTwo hm hp hD hz b)
  | succ j hj ih =>
    have bound : D*p*A * (1/p)^j ≲[c] D*A/p := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      have e : 1/p ≲[c] 1 := by ugrow [hp]
      simp only [pow_add]
      ugrow [e.pow d]
    exact (ih.add ((gradeTerm hp hD (gradeFull hm hp) hb j).mono bound)).congr
      (hz.mono fun hz => (continuousAt_snd.snd.eventually_ne hz).mono fun _ hw =>
        match_step _ _ _ _ hw)

omit hm hz [DecidableEq I] in
theorem realTerm (j : ℕ)
    (hf : Q[A] F) (hb : Q[1] b) (hr : Ev (∀ r x, C (b r x) = b r x))
    (hsel : Q[B] (fun r x => sel ((-1)^j) (F r x)))
    (hcost : B * 1 * (1/p)^j ≲[c] D / p^2) :
    Q[D / p^2] (fun r x => sel 1 (term j (F r) (b r) x)) := by
  refine ((gradeTerm hp hD hsel hb j).mono hcost).congr ?_
  filter_upwards [germCd hp hD hf (2*j), germCd hp hD hb (2*j), hr] with _ hf hb hr
  filter_upwards [hf, hb] with _ hf hb
  exact term_real j hf hb (hr _)

theorem realError (hb : Q[1] b) (hr : Ev (∀ r x, C (b r x) = b r x)) :
    Q[D / p^2] (fun r x => sel 1 (egError 3 (h r) (F r) (b r) x)) := by
  have i := realTerm hp hD 0 (gradeTail hm hp) hb hr (B := D/p^2)
    (by simpa only [pow_zero] using minusTwo hm) (by ugrow [])
  have j := realTerm hp hD 1 (gradeLower hm hp) hb hr (B := D/p)
    (by simpa only [pow_one] using minusOne hm) (by ugrow [])
  have k := realTerm hp hD 2 (gradeFull hm hp) hb hr (B := D)
    (by simpa only [neg_one_sq] using degreeZero hm) (by ugrow [])
  refine ((i.add j).add k).congr ?_
  filter_upwards [hz, germTwo hm hp hD hz b] with _ hz hg
  filter_upwards [hg, continuousAt_snd.snd.eventually_ne hz] with w hg hw
  dsimp only [uncurry]
  rw [match_step 2 _ _ _ hw, hg, map_add, map_add]

end

/-! ### Locality -/

def err (m : ℕ) (h : ℝ → PS n → ℝ) (F b : ℝ → W) (t : ℝ) :=
  egError m (h t) (F t) (b t)

section
variable {h : ℝ → PS n → ℝ} {F b : ℝ → MSym n I I}
variable {u : ℝ} {z : PS n}

omit [DecidableEq I]

theorem lead_zero (hb : uncurry b =ᶠ[𝓝 (u,z)] 0) :
    egLead (h u) (F u) (b u) z = 0 := by
  have e : b u =ᶠ[𝓝 z] 0 :=
    hb.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto z)
  simp [egLead, hamApply, e.eq_of_nhds, e.fderiv_eq]

theorem action_zero (hb : uncurry b =ᶠ[𝓝 (u,z)] 0) (m : ℕ) :
    egAction m (F u) (b u) z = 0 := by
  induction m with
  | zero => simp [egAction, mixTaylor_zero]
  | succ m ih =>
    rw [action_succ, Pi.add_apply, ih, zero_add, term]
    have h₁ : mixTerm σ m (F u) (b u) z = 0 :=
        (mixTerm_germ_zero (a := F) (.inr hb) σ m).eq_of_nhds
    have h₂ : mixTerm σ m (b u) (fun x => (F u x)ᴴ) z = 0 :=
        (mixTerm_germ_zero (g := fun u x => (F u x)ᴴ) (.inl hb) σ m).eq_of_nhds
    rw [h₁, h₂, zero_add]

theorem err_zero (hb : uncurry b =ᶠ[𝓝 (u,z)] 0) (m : ℕ) :
    uncurry (err m h F b) =ᶠ[𝓝 (u,z)] 0 := by
  filter_upwards [eventually_eventually_nhds.mpr hb] with ⟨u,z⟩ hd
  simp only [uncurry, err, egError, action_zero hd m, lead_zero hd, sub_zero, ite_self,
    Pi.zero_apply]

theorem err_per (hh : HPath univ 4 1 h) (hf : XPer (F u)) (hb : XPer (b u)) (m : ℕ) :
    XPer (err m h F b u) := by
  intro ξ x k
  dsimp only [err, egError]
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hf' : XPer (fun w => (F u w)ᴴ) :=
    fun η y l => congrArg Matrix.conjTranspose (hf η y l)
  have e : egAction m (F u) (b u) (x + grid k, ξ) = egAction m (F u) (b u) (x, ξ) := by
    induction m with
    | zero => simp [egAction, mixTaylor_zero]
    | succ m ih =>
      simp only [action_succ, Pi.add_apply, ih, term]
      exact congrArg₂ (· + ·) rfl (congrArg₂ (· + ·)
        (tper_xy_mixTerm hf hb _ _ ξ x k)
        (tper_xy_mixTerm (g := fun w => (F u w)ᴴ) hb hf' _ _ ξ x k))
  have vf : hamVF (h u) (x + grid k, ξ) = hamVF (h u) (x, ξ) :=
    HPath.hamVF_deck (k := 3) (z := (x,ξ)) hh trivial hξ k
  simp only [ite_eq_right hξ, e, egLead, hamApply, vf]
  rw [show F u (x + grid k, ξ) = _ from hf ξ x k,
      show b u (x + grid k, ξ) = _ from hb ξ x k,
      show fderiv ℝ (b u) (x + grid k, ξ) = _ from tper_xy_fderiv hb ξ x k]

end

/-! ### Rays -/

variable {p s t u : Hy ℝ} {h : Hy (ℝ → PS n → ℝ)}
variable {S : Hy (Set (Λ n × I))} {F : Hy (ℝ → MSym n I I)}
variable {z : Hy (PS n)}

def Reach (h : ℝ → PS n → ℝ) (s : ℝ) (Z : Set (PS n)) (u : ℝ) (z : PS n) :=
  z.2 ≠ 0 ∧ ray h u z s ∈ Z

omit [Fintype I] [DecidableEq I] in
theorem ham (hh : HamSmooth h) : Ev (Hamilton univ 3 h) :=
  (hh 4).mono fun hh => ⟨isOpen_univ, isPreconnected_univ, by decide, hh⟩

structure Site (b : Budget) (D p s t : Hy ℝ) (h : Hy (ℝ → PS n → ℝ))
    (S : Hy (Set (Λ n × I))) (F : Hy (ℝ → W)) (u : Hy ℝ) (z : Hy (PS n)) : Prop where
  freq : ‖z.2‖ ≐[b] p
  clear : ClearGate p S z.2
  symbol : Matches b D p h F u z
  flow (v : Hy ℝ) (hv : Ev (v ∈ uIcc s t)) : FlowJet b D p h u z v

theorem site {b : Budget} {D : Hy ℝ} {y : Hy (PS n)}
    (hg : GoodRay b D p h S F s y t)
    (hu : Ev (u ∈ uIcc s t)) (he : Ev (ray h s y u = z)) :
    Site b D p s t h S F u z where
  freq := by ugrow [hg.freq u hu, he.mono (fun e => congrArg (fun x => ‖x.2‖) e)]
  clear := (he.and (hg.clear u hu)).mono fun q => by dsimp only; rw [← q.1]; exact q.2
  symbol := by
    obtain ⟨a,b,c,d⟩ := hg.symbol u hu
    refine ⟨AllJetAt.congr a ?_, AllJetAt.congr b ?_, AllJetAt.congr c ?_, AllJetAt.congr d ?_⟩
    all_goals exact he.mono fun e => by dsimp only; rw [e]
  flow v hv := AllJetAt.congr (hg.flow u v hu hv) (he.mono fun e => by dsimp only; rw [e])

variable [Freq]

/-- All the good-ray estimates at reachable sites. -/
structure Scene (p s t : Hy ℝ) (h : Hy (ℝ → PS n → ℝ))
    (S : Hy (Set (Λ n × I))) (F : Hy (ℝ → W)) (Z : Hy (Set (PS n))) : Prop where
  high : High p
  short {u : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) : u - s ≲ₛ 1
  ham : HamSmooth h
  periodic : Ev (∀ r, XPer (F r))
  good {u : Hy ℝ} {z : Hy (PS n)}
    (hu : Ev (u ∈ uIcc s t)) (hz : Ev (Reach h s Z u z)) :
    Site subpow 1 p s t h S F u z

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Through the time window: joint support within the reachable tube,
and joint symbol bounds there. -/
structure Track (p s t : Hy ℝ) (h : Hy (ℝ → PS n → ℝ))
    (Z : Hy (Set (PS n))) (A : Hy ℝ) (b : Hy (ℝ → PS n → E)) : Prop where
  per : Ev (∀ r, XPer (b r))
  off : Ev (∀ u ∈ uIcc s t, ∀ z, ¬ Reach h s Z u z → uncurry b =ᶠ[𝓝 (u,z)] 0)
  bound {u : Hy ℝ} {z : Hy (PS n)}
    (hu : Ev (u ∈ uIcc s t)) (hz : Ev (Reach h s Z u z)) :
    TGoodAt subpow 1 p 1 A b u z.1 z.2

variable {Z : Hy (Set (PS n))} {A B : Hy ℝ}

namespace Track

variable {b c : Hy (ℝ → PS n → E)}

theorem mono (hb : Track p s t h Z A b) (hv : A ≲ₛ B) : Track p s t h Z B b :=
  ⟨hb.per, hb.off, fun hu hz => (hb.bound hu hz).mono hv⟩

theorem zero : Track p s t h Z A (fun _ _ => (0 : E)) :=
  ⟨.of_forall (fun [_] _ _ _ _ => rfl), .of_forall (fun [_] _ _ _ _ => .rfl), fun _ _ => .zero⟩

theorem add (hb : Track p s t h Z A b) (hc : Track p s t h Z A c) :
    Track p s t h Z A (b+c) where
  per := (hb.per.and hc.per).mono fun q r ξ x k =>
    congrArg₂ (· + ·) (q.1 r ξ x k) (q.2 r ξ x k)
  off := (hb.off.and hc.off).mono fun q _ hu _ hz =>
    ((q.1 _ hu _ hz).and (q.2 _ hu _ hz)).mono fun _ h =>
      (congrArg₂ (· + ·) h.1 h.2).trans (zero_add _)
  bound hu hz := (hb.bound hu hz).add (hc.bound hu hz)

theorem map {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (L : E →L[ℝ] E') (hb : Track p s t h Z A b) :
    Track p s t h Z A (fun u z => L (b u z)) where
  per := hb.per.mono fun f r ξ x k => congrArg L (f r ξ x k)
  off := hb.off.mono fun e _ hu _ hz =>
    (e _ hu _ hz).mono fun _ h => (congrArg L h).trans (map_zero L)
  bound hu hz := (hb.bound hu hz).map L

theorem zeroNear (hb : Track p s t h Z A b) (hu : Ev (u ∈ uIcc s t))
    (hz : ¬ Ev (Reach h s Z u z)) :
    Ev (uncurry b =ᶠ[𝓝 (u,z)] 0) := by
  filter_upwards [hu, ev_not.mpr hz, hb.off] with _ hu hz ho
  exact ho _ hu _ hz

theorem supports (hb : Track p s t h Z A b) :
    Ev (∀ u ∈ uIcc s t, ∀ z, (u,z) ∈ tsupport (uncurry b) → Reach h s Z u z) :=
  hb.off.mono fun he _ hu _ hs =>
    by_contra fun hn => (notMem_tsupport_iff_eventuallyEq.mpr (he _ hu _ hn)) hs

theorem good (hb : Track p s t h Z A b) (hu : Ev (u ∈ uIcc s t)) (z : Hy (PS n)) :
    TGoodAt subpow 1 p 1 A b u z.1 z.2 := by
  by_cases hz : Ev (Reach h s Z u z)
  · exact hb.bound hu hz
  · exact TGoodAt.zero.congr (hb.zeroNear hu hz)

theorem cd (hb : Track p s t h Z A b) (hp : High p) (hu : Ev (u ∈ uIcc s t))
    (z : Hy (PS n)) (k : ℕ) : Ev (ContDiffAt ℝ k (uncurry b) (u,z)) :=
  (hb.good hu z).cd ev_one_ne hp.tame.nz ev_one_ne k

theorem compact (hb : Track p s t h Z A b) (H : Scene p s t h S F Z)
    (hu : Ev (u ∈ uIcc s t)) : TCompactBand p 1 A b u :=
  ⟨hb.per, fun x ξ => hb.good hu (x,ξ),
    fun {x ξ} hs => (H.good (z := (x,ξ)) hu ((hb.supports.and (hu.and hs)).mono fun e => e.1 _ e.2.1 _ e.2.2)).freq⟩

end Track

variable {a : Hy (MSym n I I)} {b c : Hy (ℝ → MSym n I I)}

theorem Track.error (hb : Track p s t h Z A b)
    (H : Scene p s t h S F Z) {m : ℕ} (hm : 2 ≤ m) :
    Track p s t h Z (p⁻¹ * A) (err m h F b) where
  per := ((H.ham 4).and (H.periodic.and hb.per)).mono fun hh r =>
    err_per hh.1 (hh.2.1 r) (hh.2.2 r) m
  off := hb.off.mono fun hb u hu z hz => err_zero (hb u hu z hz) m
  bound hu hz := (gradeError (H.good hu hz).symbol H.high.large.bound ev_one_ne
    (hz.mono fun hz => hz.1) (hb.bound hu hz) hm).mono (by fgrow [])

theorem Track.re_err (hb : Track p s t h Z 1 b)
    (H : Scene p s t h S F Z) (hr : Ev (∀ u z, C (b u z) = b u z)) :
    Track p s t h Z (p⁻¹^2) (fun u z => sel 1 (err 3 h F b u z)) := by
  have T := (hb.error H (m := 3) (by decide)).map (sel (I := I) 1)
  refine ⟨T.per, T.off, fun hu hz => ?_⟩
  have e := realError (H.good hu hz).symbol H.high.large.bound ev_one_ne
    (hz.mono fun hz => hz.1) (hb.bound hu hz) hr
  unfold err
  exact e.mono (by fgrow [])

/-! ### Response and symbolic equation -/

def kappa (F : ℝ → W) : ℝ → W := fun u z => egSkew (F u z)

def Forcing (h : ℝ → PS n → ℝ) (F : ℝ → W)
    (s t : ℝ) (b c : ℝ → W) : Prop :=
  ∀ u ∈ uIcc s t, ∀ z, hTime b u z = egLead (h u) (F u) (b u) z + c u z

def Defect (m : ℕ) (F : ℝ → W) (s t : ℝ) (b c : ℝ → W) : Prop :=
  ∀ u ∈ uIcc s t, ∀ z, hTime b u z = egAction m (F u) (b u) z - c u z

structure Start (p : Hy ℝ) (Z : Hy (Set (PS n))) (A : Hy ℝ) (a : Hy (MSym n I I)) : Prop where
  per : Ev (XPer a)
  supp : Ev (∀ z ∈ tsupport a, z.2 ≠ 0 ∧ z ∈ Z)
  good (z : Hy (PS n)) : GoodAt subpow p 1 A a z.1 z.2

omit [DecidableEq I] in
theorem Start.zero : Start (I := I) p Z A 0 :=
  ⟨.of_forall (fun [_] _ _ _ => rfl), .of_forall (by simp), fun _ => .zero⟩

section
variable [TransportAPI] (H : Scene p s t h S F Z)

omit [Freq] [Fintype I] [DecidableEq I] [TransportAPI] in
theorem within (hu : Ev (u ∈ uIcc s t)) {v : Hy ℝ} (hv : Ev (v ∈ uIcc s u)) :
    Ev (v ∈ uIcc s t) :=
  (hu.and hv).mono fun q => uIcc_subset_uIcc left_mem_uIcc q.1 q.2

include H
omit [TransportAPI] in
theorem kGood (hu : Ev (u ∈ uIcc s t)) (hz : Ev (Reach h s Z u z))
    {v : Hy ℝ} (hv : Ev (v ∈ uIcc s u)) :
    TGoodAt subpow 1 p 1 1 (kappa F) v (ray h u z v).1 (ray h u z v).2 := by
  have reach : Ev (Reach h s Z v (ray h u z v)) := by
    filter_upwards [hz, ham H.ham] with _ hz hh
    exact ⟨hh.ray_ne trivial hz.1 trivial, by rw [hh.ray_ray trivial hz.1 trivial trivial]; exact hz.2⟩
  exact gradeSkew (H.good (within hu hv) reach).symbol H.high.large.bound

theorem response (ha : Start p Z A a) (hc : Track p s t h Z A c) :
    let d : Hy (ℝ → W) := respond h (kappa F) s a c
    Track p s t h Z A d ∧ Ev (d s = a) ∧ Ev (Forcing h F s t d c) := by
  intro d
  have ini : Ev (∀ x, (x,0) ∉ tsupport a) :=
    ha.supp.mono fun h _ hz => (h _ hz).1 rfl
  have track : Track p s t h Z A d := by
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [H.ham 4, H.periodic, ha.per, hc.per] with _ hh hf ha hc
      exact respond_per hh (fun r ξ x k => congrArg egSkew (hf r ξ x k)) ha hc s
    · filter_upwards [ham H.ham, ha.per, hc.per, ini, ha.supp, hc.supports]
        with _ hh pa pc ini sa sc u hu z hz
      have sub := uIcc_subset_uIcc left_mem_uIcc hu
      refine notMem_tsupport_iff_eventuallyEq.mp (fun he => ?_)
      obtain ⟨ne, ha|⟨v,hv,hc⟩⟩ :=
        respond_support hh.path pa pc ini (fun _ hv _ h => (sc _ (sub hv) _ h).1 rfl) he
      · exact hz ⟨ne, (sa _ ha).2⟩
      · have r := (sc _ (sub hv) _ hc).2
        rw [hh.ray_ray trivial ne trivial trivial] at r
        exact hz ⟨ne, r⟩
    · intro u z hu hz
      exact respond_good ev_one_ne H.high.tame.nz (by fgrow [H.short hu]) H.ham
        (hz.mono fun q => q.1) (fun v hv => (H.good hu hz).flow v (within hu hv))
        (fun _ hv => kGood H hu hz hv) (fun _ _ => .of_forall fun [_] => skew_star _)
        (ha.good _) (fun _ hv => (hc.good (within hu hv) _).mono (by fgrow []))
  refine ⟨track, ini.mono fun h => respond_initial _ _ _ _ _
    (fun x => (notMem_tsupport_iff_eventuallyEq.mp (h x)).eq_of_nhds), ?_⟩
  unfold Forcing
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_forall.mpr fun z => ?_
  by_cases hz : Ev (Reach h s Z u z); swap
  · filter_upwards [track.zeroNear hu hz, hc.zeroNear hu hz] with _ hd hc
    rw [lead_zero hd, show c u z = 0 from hc.eq_of_nhds, add_zero]
    exact (hTime_germ_zero hd).eq_of_nhds
  have kd : Ev (∀ v ∈ uIcc s u, ContDiffAt ℝ 1 (uncurry (kappa F)) (v,ray h u z v)) :=
    ev_forall.mpr fun v => ev_imp.mpr fun hv =>
      (kGood H hu hz hv).cd ev_one_ne H.high.tame.nz ev_one_ne 1
  have cd : Ev (∀ v ∈ uIcc s u, ContDiffAt ℝ 1 (uncurry c) (v,ray h u z v)) :=
    ev_forall.mpr fun v => ev_imp.mpr fun hv => hc.cd H.high (within hu hv) _ 1
  filter_upwards [hz, H.ham 4, kd, cd, (ha.good (ray h u z s)).cd H.high.tame.nz ev_one_ne 1]
    with _ hz hh kd cd ad
  rw [egLead, sub_add_eq_add_sub, eq_sub_iff_add_eq]
  exact respond_eq hh hz.1 kd ad cd

end

omit [DecidableEq I] in
theorem actionEq (hb : Track p s t h Z A b) (m : ℕ) :
    Ev (∀ u ∈ uIcc s t, ∀ z, egAction m (F u) (b u) z =
      egLead (h u) (F u) (b u) z + err m h F b u z) := by
  filter_upwards [hb.off] with _ hb u hu z
  by_cases hz : z.2 = 0
  · have hc := hb u hu z (fun hn => hn.1 hz)
    rw [action_zero hc, lead_zero hc, err, egError, ite_eq_left hz, zero_add]
  · rw [err, egError, ite_eq_right hz, add_sub_cancel]

omit [DecidableEq I] in
theorem base (hb : Track p s t h Z A b) (eqn : Ev (Forcing h F s t b 0)) (m : ℕ) :
    Ev (Defect m F s t b (err m h F b)) := by
  filter_upwards [eqn, actionEq (F := F) hb m] with _ eqn e u hu z
  rw [e u hu z, add_sub_cancel_right, eqn u hu z, Pi.zero_apply, Pi.zero_apply, add_zero]

omit [DecidableEq I] in
/-- Add a correction that addresses the current defect, except for a smaller part `rest`.
This yields an improved defect: `rest` plus the error acting on the correction. -/
theorem correct {m : ℕ} {r force rest : Hy (ℝ → W)}
    (hp : High p) (hb : Track p s t h Z A b) (hc : Track p s t h Z B c)
    (hd : Ev (Defect m F s t b r)) (hf : Ev (Forcing h F s t c force))
    (he : Ev (∀ u z, force u z = r u z - rest u z)) :
    Ev (Defect m F s t (b+c) (err m h F c + rest)) := by
  unfold Defect
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_forall.mpr fun z => ?_
  filter_upwards [hd, hf, he, hu, actionEq (F := F) hc m,
    (hb.good hu z).slice.cd hp.tame.nz ev_one_ne (2*m),
    (hc.good hu z).slice.cd hp.tame.nz ev_one_ne (2*m),
    hb.cd hp hu z 1, hc.cd hp hu z 1] with _ hd hf he hu act bd cd db dc
  have dx : DifferentiableAt ℝ (fun v => b v z) u :=
    (db.comp u (g := uncurry b) (contDiffAt_id.prodMk (contDiffAt_const (c := z)))).differentiableAt
      (by simp)
  have dy : DifferentiableAt ℝ (fun v => c v z) u :=
    (dc.comp u (g := uncurry c) (contDiffAt_id.prodMk (contDiffAt_const (c := z)))).differentiableAt
      (by simp)
  have e : hTime (b+c) u z = hTime b u z + hTime c u z := deriv_add dx dy
  rw [e, Pi.add_apply, Pi.add_apply, Pi.add_apply, action_add m _ bd cd,
    hd u hu z, hf u hu z, act u hu z, he]
  abel

omit [Freq] [DecidableEq I] in
theorem differentiate (L : E →L[ℝ] M) {f : ℝ → PS n → E} (g : PS n → ℝ)
    {r : ℝ} {x : PS n} (hf : ContDiffAt ℝ 1 (uncurry f) (r,x)) :
    hTime (fun u z => L (f u z)) r x = L (hTime f r x) ∧
      hamApply g (fun z => L (f r z)) x = L (hamApply g (f r) x) := by
  have dx : DifferentiableAt ℝ (fun v => f v x) r :=
    (hf.comp r (g := uncurry f) (contDiffAt_id.prodMk (contDiffAt_const (c := x)))).differentiableAt
      one_ne_zero
  exact ⟨(L.hasFDerivAt.comp_hasDerivAt r dx.hasDerivAt).deriv,
    hamApply_map L g ((hf.comp x (g := uncurry f)
      ((contDiffAt_const (c := r)).prodMk contDiffAt_id)).differentiableAt one_ne_zero)⟩

omit [DecidableEq I] in
theorem select (hc : Track p s t h Z A c) (hp : High p) (hf : Ev (Forcing h F s t c b)) (d : ℝ) :
    Ev (Forcing h F s t (fun u z => sel d (c u z)) (fun u z => sel d (b u z))) := by
  unfold Forcing
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_forall.mpr fun z => ?_
  filter_upwards [hf, hu, hc.cd hp hu z 1] with _ hf hu hc
  obtain ⟨t',x⟩ := differentiate (sel d) (h u) hc
  rw [t', hf u hu z, egLead, egLead, x, map_add, map_sub, map_sub,
    sel_mul (C_skew _), sel_mul' (C_skew _)]

/-! ### Operator interface -/

/-- Sufficient input for the covariance conclusion at precision `p^(-j)`.
Symbol has tracked support (here only need gate condition), and symbolic
defect of that order through Taylor depth `m > j`. -/
def Quantizes : Prop :=
  ∀ [Freq] {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {p s t : Hy ℝ} {S : Hy (Set (Λ n × I))}
    {F : Hy (ℝ → MSym n I I)} {G : Hy (ℝ → FOp n I I)}
    {b r : Hy (ℝ → MSym n I I)} {m j : ℕ},
    RingEvolution p S F G →
    Ev (s ∈ propInterval) → Ev (t ∈ propInterval) → j < m →
    (∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → TCompactBand p 1 1 b u) →
    (∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → TCompactBand p 1 (p⁻¹^j) r u) →
    (∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → ∀ z : Hy (PS n), Ev (b u z ≠ 0) → ClearGate p S z.2) →
    Ev (∀ u ∈ uIcc s t, hTime b u = egAction m (F u) (b u) - r u) →
    OBd subpow 1 1
      (op capFreq (1/2) (b t) - transmit G G t s (op capFreq (1/2) (b s))) (p⁻¹^j)

variable {G : Hy (ℝ → FOp n I I)}
variable (cov : Quantizes) (hr : RingEvolution p S F G)
variable (hs : Ev (s ∈ propInterval)) (ht : Ev (t ∈ propInterval))

include cov hr hs ht in
theorem quant (H : Scene p s t h S F Z)
    {m j : ℕ} (hj : j < m) (hb : Track p s t h Z 1 b)
    (hc : Track p s t h Z (p⁻¹^j) c) (init : Ev (b s = a))
    (hd : Ev (Defect m F s t b c)) :
    OBd subpow 1 1
      (op capFreq (1/2) (b t) - transmit G G t s (op capFreq (1/2) a)) (p⁻¹^j) := by
  refine (cov hr hs ht hj (fun _ hu => hb.compact H hu) (fun _ hu => hc.compact H hu) ?_
    (hd.mono fun e u hu => funext (e u hu))).congr (init.mono fun e => by dsimp only; rw [e])
  intro u hu z hz
  exact (H.good hu ((hb.supports.and (hu.and hz)).mono
    fun e => e.1 _ e.2.1 _ (subset_closure e.2.2))).clear

include hr hs ht in
theorem mkScene (hh : HamSmooth h)
    (hg : ∀ {v : Hy ℝ} {y : Hy (PS n)}, Ev (v ∈ uIcc s t) → Ev (Reach h s Z v y) →
      Site subpow 1 p s t h S F v y) :
    Scene p s t h S F Z := by
  refine ⟨hr.high, fun hu => ?_, hh, (hr.ring _ hs).symbol.reg.per, hg⟩
  rename_i v
  have h : Ev (|v - s| ≤ 1) := by
    filter_upwards [hs, ht, hu] with _ hs ht hu
    have hv := isPreconnected_Icc.ordConnected.uIcc_subset hs ht hu
    exact abs_le.mpr ⟨le_trans (by norm_num) (sub_le_sub hv.1 hs.2),
      (sub_le_sub hv.2 hs.1).trans (by norm_num)⟩
  fgrow [h]

theorem awayZero (hp : High p) {x : Hy (PS n)}
    (hx : ‖x.2‖ ≐ₛ p) : Ev (x.2 ≠ 0) :=
  (show Ev (‖x.2‖ ≠ 0) from by fgrow [hx, hp.large]).mono fun h => norm_ne_zero_iff.mp h

variable [TransportAPI]

/-! ### All orders -/

theorem hierarchy (H : Scene p s t h S F Z)
    (ha : Start p Z 1 a) {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    ∃ b c : Hy (ℝ → W), Track p s t h Z 1 b ∧ Track p s t h Z (p⁻¹^j) c ∧
      Ev (b s = a) ∧ Ev (Defect m F s t b c) := by
  have hp : p⁻¹ ≲ₛ 1 := by fgrow [H.high.large]
  induction j with
  | zero =>
    obtain ⟨hb,ini,hf⟩ := response H ha .zero
    exact ⟨_, _, hb, (hb.error H hm).mono (by fgrow [hp]), ini, base hb hf m⟩
  | succ j ih =>
    obtain ⟨b,c,hb,hc,ini,hd⟩ := ih
    obtain ⟨hd',ini',hf⟩ := response H .zero hc
    have defect := correct (rest := 0) H.high hb hd' hd hf (.of_forall (by simp))
    simp only [add_zero] at defect
    have cheap : p⁻¹^j ≲ₛ 1 := by simpa only [one_pow] using hp.pow j
    exact ⟨_, _, hb.add (hd'.mono cheap),
      (hd'.error H hm).mono (by simp only [pow_succ']; exact .rfl),
      (ini.and ini').mono (fun e => (congrArg₂ (· + ·) e.1 e.2).trans (add_zero _)),
      defect⟩

include cov hr hs ht in
theorem allOrders (hh : HamSmooth h) (ha : CompactBand p 1 1 a)
    (hg : ∀ z : Hy (PS n), Ev (z ∈ tsupport a) → GoodRay subpow 1 p h S F s z t)
    (j : ℕ) :
    ∃ B : Hy W, CompactBand p 1 1 B ∧
      Ev (∀ z ∈ tsupport B, z.2 ≠ 0 ∧ ray h t z s ∈ tsupport a) ∧
      OBd subpow 1 1
        (op capFreq (1/2) B - transmit G G t s (op capFreq (1/2) a)) (p⁻¹ ^ j) := by
  have H : Scene p s t h S F (tsupport a) := mkScene hr hs ht hh fun hu hz =>
    site (hg _ (hz.mono fun q => q.2)) hu ((hz.and (ham hh)).mono fun q =>
      q.2.ray_back trivial q.1.1 trivial)
  have start : Start p (tsupport a) 1 a := by
    refine ⟨ha.per, ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_, fun z => ha.good _ _⟩
    exact (awayZero hr.high (ha.tsupp hz)).and hz
  obtain ⟨b,c,hb,hc,ini,hd⟩ := hierarchy H start (m := j+2) (by omega) j
  refine ⟨b t, (hb.compact H (.of_forall right_mem_uIcc)).slice, ?_,
    quant cov hr hs ht H (by omega : j < j+2) hb hc ini hd⟩
  exact hb.supports.mono fun e z hz => e t right_mem_uIcc z
    (tsupport_comp_subset_preimage (uncurry b) (continuous_const.prodMk continuous_id) hz)

/-! ### Refined first correction -/

def scalar : ℝ →L[ℝ] M :=
  ContinuousLinearMap.toSpanSingleton ℝ 1

omit [Freq] [TransportAPI] in
theorem C_scalar (x : ℝ) : C (scalar x) = scalar (I := I) x := by
  change C (x • (1 : M)) = x • (1 : M)
  rw [map_smul, show C (1:M) = 1 from by ext; simp [C_apply, Matrix.one_apply]]

def seed (q : ℝ → PS n → ℝ) : ℝ → W := fun u z => scalar (I := I) (q u z)

def origins (h q : ℝ → PS n → ℝ) (s t : ℝ) : Set (PS n) :=
  {y | ∃ u ∈ uIcc s t, (u, ray h s y u) ∈ tsupport (uncurry q)}

def correction (h : ℝ → PS n → ℝ) (F : ℝ → W)
    (s : ℝ) (q : ℝ → PS n → ℝ) : ℝ → W :=
  respond h (kappa F) s 0 (err 3 h F (seed q))

variable {q : Hy (ℝ → PS n → ℝ)}

omit [TransportAPI] [Freq] in
theorem echo (h : ℝ → PS n → ℝ) (F : ℝ → W)
    (s : ℝ) (q : ℝ → PS n → ℝ) :
    echoTerm h F s q = fun u z => im (correction h F s q u z) := by
  unfold echoTerm
  rfl

omit [TransportAPI] in
theorem scalar_forcing (hp : High p) (hq : Track p s t h Z 1 q)
    (htr : Ev (∀ u ∈ uIcc s t, ∀ z, hTime q u z + hamApply (h u) (q u) z = 0)) :
    Ev (Forcing h F s t (seed q) 0) := by
  unfold Forcing
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_forall.mpr fun z => ?_
  filter_upwards [hq.cd hp hu z 1, htr, hu] with _ cd eqn hu
  obtain ⟨t',x⟩ := differentiate (scalar (I := I)) (h u) cd
  rw [egLead, Pi.zero_apply, Pi.zero_apply, add_zero]
  unfold seed
  rw [t', x, eq_sub_iff_add_eq, ← map_add, eqn u hu z, map_zero]
  rw [show scalar (I := I) (q u z) = q u z • (1 : M) from rfl,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]

include hr hs ht in
omit [TransportAPI] in
theorem echo_scene (hh : HamSmooth h)
    (hq : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → TCompactBand p 1 1 q u)
    (hray : ∀ (u : Hy ℝ), Ev (u ∈ uIcc s t) →
      ∀ z : Hy (PS n), Ev ((u, z) ∈ tsupport (uncurry q)) →
        GoodRay subpow 1 p h S F s (ray h u z s) t) :
    Scene p s t h S F (origins h q s t) ∧
      Track p s t h (origins h q s t) 1 q := by
  refine ⟨mkScene hr hs ht hh ?_,
    ⟨(hq s (.of_forall left_mem_uIcc)).per, ?_, fun hu _ => (hq _ hu).good _ _⟩⟩
  · intro v z hv hz
    have e : Ev (∃ u ∈ uIcc s t, (u, ray h s (ray h v z s) u) ∈ tsupport (uncurry q)) :=
      hz.mono fun q => q.2
    obtain ⟨u, he⟩ := ev_exists.mp e
    refine site (hray u (he.mono And.left) _ (he.mono And.right)) hv ?_
    filter_upwards [ham hh, hz] with _ hh hz
    rw [hh.ray_ray trivial hz.1 trivial trivial, hh.ray_ray trivial hz.1 trivial trivial,
      hh.ray_back trivial hz.1 trivial]
  · refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_forall.mpr fun z => ?_
    suffices Ev ((u,z) ∈ tsupport (uncurry q) → Reach h s (origins h q s t) u z) from
      this.mono fun e hn => notMem_tsupport_iff_eventuallyEq.mp (mt e hn)
    refine ev_imp.mpr fun hz => ?_
    filter_upwards [awayZero hr.high ((hq u hu).supp hz), hz, ham hh, hu] with _ hn hz hh hu
    exact ⟨hn, u, hu, by rw [hh.ray_back trivial hn trivial]; exact hz⟩

include cov hr hs ht in
theorem echo_cov (H : Scene p s t h S F Z)
    (hq : Track p s t h Z 1 q)
    (htr : Ev (∀ u ∈ uIcc s t, ∀ z, hTime q u z + hamApply (h u) (q u) z = 0)) :
    let r : Hy (ℝ → PS n → Matrix I I ℝ) := fun u z => im (correction h F s q u z)
    Track p s t h Z p⁻¹ r ∧
    OBd subpow 1 1
      (op capFreq (1/2) (fun z => q t z • 1 + Complex.I • (r t z).map Complex.ofReal) -
        transmit G G t s (op capFreq (1/2) (fun z => q s z • 1))) (p⁻¹ ^ 2) := by
  let b : Hy (ℝ → W) := seed q
  let e : Hy (ℝ → W) := err 3 h F b
  let d : Hy (ℝ → W) := correction h F s q
  let rest : Hy (ℝ → W) := fun u z => sel 1 (e u z)
  let c : Hy (ℝ → W) := fun u z => sel (-1) (d u z)
  have hb : Track p s t h Z 1 b := hq.map (scalar (I := I))
  have he : Track p s t h Z p⁻¹ e :=
    (hb.error H (m := 3) (by decide)).mono (by fgrow [])
  have hrest : Track p s t h Z (p⁻¹^2) rest :=
    hb.re_err H (.of_forall fun [_] _ _ => C_scalar _)
  have aux : Track p s t h Z p⁻¹ d ∧ Ev (d s = 0) ∧ Ev (Forcing h F s t d e) :=
    response H .zero he
  obtain ⟨hd,ini,hf⟩ := aux
  refine ⟨hd.map im, ?_⟩
  have hc : Track p s t h Z p⁻¹ c := hd.map (sel (-1))
  have defect : Ev (Defect 3 F s t (b+c) (err 3 h F c + rest)) :=
    correct H.high hb hc (base hb (scalar_forcing H.high hq htr) 3)
      (select hd H.high hf (-1)) (.of_forall fun [_] _ _ => split _)
  have cost := (hc.error H (m := 3) (by decide)).mono (B := p⁻¹^2) (by fgrow [])
  have init : Ev ((b+c) s = b s) := by
    filter_upwards [ini] with _ ini
    ext z : 1
    simp [c, ini]
  have qcov := quant cov hr hs ht H (by decide : 2 < 3)
    (hb.add (hc.mono (by fgrow [H.high.large]))) (cost.add hrest) init defect
  simp only [Pi.add_apply, c, sel_im] at qcov
  exact qcov

theorem fine (hp : High p) (hh : HamSmooth h)
    {b : Budget} {D : Hy ℝ} (hD : Ev (D ≠ 0)) (hst : D * (t - s) ≲[b] 1)
    (hz : Ev (z.2 ≠ 0))
    (hray : GoodRay b D p h S F s (ray h t z s) t)
    (hq : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) →
      TGoodAt b D p 1 1 q u (ray h t z u).1 (ray h t z u).2) :
    TGoodAt b D p 1 p⁻¹ (correction h F s q) t z.1 z.2 := by
  have there (u : Hy ℝ) (hu : Ev (u ∈ uIcc s t)) :=
    site hray hu ((hz.and (ham hh)).mono fun a => a.2.ray_ray trivial a.1 trivial trivial)
  have here := site hray (.of_forall right_mem_uIcc)
    ((hz.and (ham hh)).mono fun a => a.2.ray_back trivial a.1 trivial)
  have lp : 1 ≲[b] p := by fgrow [hp.large]
  unfold correction
  refine respond_good hD hp.tame.nz hst hh hz here.flow
    (fun u hu => gradeSkew (there u hu).symbol lp)
    (fun _ _ => .of_forall (fun [_] => skew_star _)) .zero (fun u hu => ?_)
  exact (gradeError (there u hu).symbol lp hD
    ((hz.and (ham hh)).mono fun a => a.2.ray_ne trivial a.1 trivial)
    ((hq u hu).map (scalar (I := I))) (m := 3) (by decide)).mono (by ugrow [])

omit [Freq] in
theorem via (cov : Quantizes) : EgorovAPI where
  egorov hr hh hs ht := allOrders cov hr hs ht hh
  two_term hr hh hs ht hq htr hray := by
    simp only [echo]
    obtain ⟨H,track⟩ := echo_scene hr hs ht hh hq hray
    obtain ⟨r,qcov⟩ := echo_cov cov hr hs ht H track htr
    refine ⟨qcov, r.compact H (.of_forall right_mem_uIcc), ?_,
      fun _ hD hst hz hg h => (fine hr.high hh hD hst hz hg h).map im⟩
    filter_upwards [ham hh, r.supports] with _ hh supp
    intro z hz
    obtain ⟨ne,u,hu,hs⟩ := supp _ right_mem_uIcc _ hz
    rw [hh.ray_ray trivial ne trivial trivial] at hs
    exact ⟨ne,u,hu,hs⟩

end

/-!
## Quantizing long Egorov

We prove `Quantizes`, estimating the operator defect of an
approximate solution to the Taylor equation and integrating.
For the generator's gate cutoff, visibility of a mode path
through a symbol in the Egorov expansion forces any adjacent
mode, or neighboring mode through the generator, inside the gate.
Thus the cutoff costs only dust (negligible error in operator norm).

This completes `EgorovAPI`.
-/

open Ultra Micro HardProof Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {I : Type}
local notation "K" => capFreq
local notation "θ" => (1/2 : ℝ)

theorem defect_eq (A B G X Y R : Op I I) :
    (((A-G) ∘ₗ B) + (B ∘ₗ adj (A-G))) -
      (((A ∘ₗ B) - X) + ((B ∘ₗ adj A) - Y)) - R =
    X + Y - R - twistBoth G G B := by
  rw [show adj (A-G) = adj A - adj G from map_sub adjLin A G,
      LinearMap.comp_sub, LinearMap.sub_comp,
      show twistBoth G G B = (G ∘ₗ B) + (B ∘ₗ adj G) from rfl]
  abel

section
variable [Freq] {p : Hy ℝ} {S : Hy (Set (Λ n × I))}
variable {k l : Hy (Λ n × I)}

/-- All short moves admitted. -/
def Deep (S : Hy (Set (Λ n × I))) (l : Hy (Λ n × I)) : Prop :=
  ∀ k : Hy (Λ n × I), ‖freq k.1 - freq l.1‖ ≲ₛ 1 → Ev (k ∈ S)

theorem deep_of_clear (hp : High p) {ξ : Hy (V n)}
    (hc : ClearGate p S ξ) (h : ‖ξ - freq l.1‖ ≲ₛ 1) :
    Deep S l := by
  intro k hk
  have g : ‖freq k.1 - ξ‖ ≲ₛ 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (by
      intro
      simpa using norm_sub_le (freq k.1 - freq l.1) (ξ - freq l.1)))) (hk.add h)
  have hlt : ‖freq k.1 - ξ‖^2 ≺ₛ p := by fgrow [g, hp.large]
  filter_upwards [hc, hlt.strict.lt, hp.pos] with _ hc hlt hp
  rw [abs_of_nonneg (sq_nonneg _), abs_of_pos hp] at hlt
  exact hc _ (Real.le_sqrt (norm_nonneg _) hp.le |>.mpr hlt.le) _

variable [Fintype I] {a b : Hy (MSym n I I)}

theorem visible_op (hp : High p) (hb : SymReg 1 b)
    (hc : ∀ z : Hy (PS n), Ev (b z ≠ 0) → ClearGate p S z.2)
    (hv : ¬ Tiny ‖mat (op K θ b) k l‖) :
    Deep S k ∧ Deep S l := by
  obtain ⟨h,x,hx⟩ := mat_visible' hb .one θ hv
  obtain ⟨hl,hk⟩ := qtCenter_close θ h
  have hc' := hc _ (HardProof.visible_ne hx)
  exact ⟨deep_of_clear hp hc' hk, deep_of_clear hp hc' hl⟩

theorem visible_diff (ha : SymReg 1 a)
    (hv : ¬ Tiny ‖mat (op K θ a - boxGen K S a) k l‖) :
    ¬ Deep S l := by
  have e : Ev (mat (op K θ a - boxGen K S a) k l = mat (op K θ a) k l ∧
      ¬ (k ∈ S ∧ l ∈ S)) := by
    filter_upwards [HardProof.visible_ne hv] with _ h
    rw [mat_sub] at h ⊢
    by_cases hk : k ∈ S; swap
    · rw [(box_boxGen ..).out.mat_eq_zero hk, sub_zero]
      exact ⟨rfl, fun g => hk g.1⟩
    by_cases hl : l ∈ S; swap
    · rw [(box_boxGen ..).inp.mat_eq_zero _ hl, sub_zero]
      exact ⟨rfl, fun g => hl g.2⟩
    rw [mat_boxGen hk hl, sub_self] at h
    exact (h rfl).elim
  have hg := (mat_visible' ha .one θ (visible_congr hv (e.mono And.left))).1
  exact fun hd => ev_not.mp (e.mono And.right)
    ((hd k hg).and (hd l (by simp only [sub_self, norm_zero]; exact .const _)))

theorem dust_comp {T U : Hy (FOp n I I)}
    (hT : Ev (Box (portBox K) (portBox K) T)) (ht : OBd poly 1 1 T 1)
    (hU : Ev (Box (portBox K) (portBox K) U)) (hu : OBd poly 1 1 U 1)
    (h : ∀ k l m : Hy (Λ n × I), (¬ Tiny ‖mat T k l‖) → (¬ Tiny ‖mat U l m‖) → False) :
    DustOp (T ∘ₗ U) := by
  refine HardProof.dustOp_of_mat ((hT.and hU).mono fun e => e.1.comp e.2) fun k m => ?_
  by_contra hv
  obtain ⟨l,i,hl,hm⟩ := visible_ap (hT.mono Box.inp) ht (hu.ap_one (oBall_unit 1 m)) hv
  exact h k (l,i) m hl hm

theorem gate_dust (hp : High p) (hs : Ev (S ⊆ portBox K))
    (ha : SymReg 1 a) (hb : SymReg 1 b)
    (hc : ∀ z : Hy (PS n), Ev (b z ≠ 0) → ClearGate p S z.2) :
    let D : Hy (FOp n I I) := op K θ a - boxGen K S a
    DustOp ((D ∘ₗ op K θ b) + (op K θ b ∘ₗ adj D)) := by
  intro D
  have boxD : Ev (Box (portBox K) (portBox K) D) :=
    hs.mono fun h => (box_op ..).sub ((box_boxGen ..).mono h h)
  have bdD : OBd poly 1 1 D 1 := by
    have h := op_crude ha .one θ
    refine h.sub ?_
    simpa only [mul_one] using! (oBd_projOp 1 S).comp (h.comp (oBd_projOp 1 S))
  have boxB := box_ev b θ
  have bdB := op_crude hb .one θ
  apply RBd.add
  · exact dust_comp boxD bdD boxB bdB fun k l m ht hu =>
      visible_diff ha ht (visible_op hp hb hc hu).1
  · refine dust_comp boxB bdB (boxD.mono Box.adjoint) (by simpa using bdD.adj) ?_
    intro k l m ht hu
    simp only [mat_adj, Complex.norm_conj] at hu
    exact visible_diff ha hu (visible_op hp hb hc ht).2

theorem defect [SymbolAPI] {m j : ℕ} {r : Hy (MSym n I I)}
    (hp : High p) (hs : Ev (S ⊆ portBox K)) (hj : j < m)
    (ha : Band p 1 p a) (hb : CompactBand p 1 1 b)
    (hr : CompactBand p 1 (p⁻¹^j) r)
    (hc : ∀ z : Hy (PS n), Ev (b z ≠ 0) → ClearGate p S z.2) :
    OBd subpow 1 1
      (op K θ (egAction m a b - r) -
        twistBoth (boxGen K S a) (boxGen K S a) (op K θ b))
      (p⁻¹ ^ j) := by
  have hb' := hb.band hp.scale .one .one
  have ht := hp.tame.inv.pow j
  have cost := (hr.band hp.scale .one ht).op_bd hp.gap ht hr.concentrated θ
  have left := ha.op_comp hb' hp.gap hp.tame .one (.inr hb.concentrated) θ θ θ m
  have right := hb'.op_comp ha.conjTranspose hp.gap .one hp.tame (.inl hb.concentrated) θ θ θ m
  simp only [mul_one] at left
  simp only [one_mul] at right
  have he : p * (1/p) ^ m ≲ₛ p⁻¹ ^ j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    have h : p⁻¹ ^ k ≲ₛ 1 := by
      simpa only [one_pow] using (show p⁻¹ ≲ₛ 1 by fgrow [hp.large]).pow k
    simp only [one_div, pow_add, pow_succ]
    fgrow [h]
  have dust := DustOp.pay (b := subpow) (gate_dust hp hs ha.reg hb'.reg hc) ht
  refine ((dust.sub ((left.add right).trans he)).sub cost).congr (.of_forall ?_)
  intro
  rw [map_sub, egAction, map_add, ← adj_op_half]
  exact defect_eq ..

theorem deriv {s t : Hy ℝ} {b : Hy (ℝ → MSym n I I)}
    (h : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → TSymReg 1 b u) :
    Ev (OpDerivOn (uIcc s t) (fun u => op K θ (b u)) (fun u => op K θ (hTime b u))) := by
  have h' : Ev (∀ u ∈ uIcc s t, ∀ k l, HasDerivAt (fun v => mat (op K θ (b v)) k l)
      (mat (op K θ (hTime b u)) k l) u) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => (h u hu).mat_op_deriv .one θ
  filter_upwards [h'] with _ h
  exact .of_entry (fun k l u hu => (h u hu k l).hasDerivWithinAt) (portBox_finite _)
    (fun _ _ => (box_op ..).inp) (fun _ _ => (box_op ..).inp)

end

theorem quantizes [SymbolAPI] : Quantizes := by
  intro _ n I _ _ p s t S F G b r m j H hs ht hj hb hr hc eqn
  have prop : PropEngine subpow propInterval G :=
    ⟨H.fGenOn.mono (fun h => ⟨_,h⟩), fun _ _ hu hv => H.prop_bound _ hv hu⟩
  have he : Ev (uIcc s t ⊆ propInterval) :=
    (hs.and ht).mono fun h => isPreconnected_Icc.ordConnected.uIcc_subset h.1 h.2
  have prop' := prop.restrict (.of_forall isPreconnected_uIcc) he
  have len : Ev (|t - s| ≤ 1) := by
    filter_upwards [hs,ht] with _ hs ht
    exact abs_le.mpr ⟨le_trans (by norm_num) (sub_le_sub ht.1 hs.2),
      (sub_le_sub ht.2 hs.1).trans (by norm_num)⟩
  refine (prop'.duhamel (c := p⁻¹^j) prop' (.of_forall left_mem_uIcc) (.of_forall right_mem_uIcc)
    (deriv fun u hu => ((hb u hu).band H.high.scale .one .one).reg) ?_).trans (by fgrow [len])
  intro u hu
  have hv : Ev (u ∈ propInterval) := (he.and hu).mono fun h => h.1 h.2
  refine (defect H.high H.sub_cap hj (H.ring u hv).symbol.slice (hb u hu).slice
    (hr u hu).slice (hc u hu)).congr ?_
  filter_upwards [eqn, hu, H.gen, hv] with _ eqn hu gen hv
  rw [gen u hv, eqn u hu]

public section

theorem make [TransportAPI] [SymbolAPI] : EgorovAPI :=
  via quantizes

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Egorov.make

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Egorov
