module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Diagonal.SignAcceleration
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Building the sign change
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped Extensions.Matrix

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
## RootChain — Time jets of powers of the radial symbol

Ordinary-stream chain rule. Only finite depth is needed.

-/

namespace Diagonal

def Stream.prepend {A : Type} (x : A) (y : Stream A) : Stream A :=
  ⟨fun i => match i with | 0 => x | j+1 => y.term j⟩

abbrev Scalar (n : ℕ) := Stream (PS n → ℝ)

variable {n : ℕ} {I : Type} {b : Budget} {k : ℕ}

noncomputable def powStream (x : Scalar n) : (k : ℕ) → (r : ℝ) → Scalar n
| 0, r => Stream.const (fun z => x.val z ^ r)
| j+1, r =>
  Stream.prepend (fun z => x.val z ^ r)
    ((Stream.const (fun _ => r) * powStream x j (r-1)) * x.d)

lemma val_powStream (x : Scalar n) (k : ℕ) (r : ℝ) :
    (powStream x k r).val = fun z => x.val z ^ r := by
  cases k <;> rw [powStream] <;> rfl

lemma d_powStream (x : Scalar n) (k : ℕ) (r : ℝ) :
    (powStream x (k+1) r).d = (Stream.const (fun _ => r) * powStream x k (r-1)) * x.d := by
  rw [powStream]; rfl

/-! ### Grades -/

def Graded (b : Budget) (k : ℕ) (m : ℝ) (x : Hy (Scalar n)) :=
  ∀ i : ℕ, i ≤ k → UnitGrade b 1002 m (x.term i)

namespace Graded

variable {x y : Hy (Scalar n)} {m l : ℝ}

lemma val (h : Graded b k m x) : UnitGrade b 1002 m x.val := h 0 k.zero_le

lemma cut (h : Graded b (k+1) m x) : Graded b k m x :=
  fun _ hi => h _ (Nat.le_succ_of_le hi)
lemma d (h : Graded b (k+1) m x) : Graded b k m x.d :=
  fun i hi => h (i+1) (by omega)

lemma add (h : Graded b k m x) (g : Graded b k m y) : Graded b k m (x+y) :=
  fun _ hi => (h _ hi).add (g _ hi)

lemma mul (h : Graded b k m x) (g : Graded b k l y) : Graded b k (m+l) (x*y) := by
  induction k generalizing x y with
  | zero => rintro (_|i) hi; exact h.val.mul g.val; omega
  | succ k ih =>
    rintro (_|i) hi
    · exact h.val.mul g.val
    simp only [Stream.term_succ, Stream.d_mul]
    exact (ih h.d g.cut).add (ih h.cut g.d) i (by omega)

lemma const (r : ℝ) : Graded b k 0 (Stream.const fun _ : PS n => r) := by
  rintro (_|i) hi
  · exact .const r
  · exact .const 0

lemma pow (h : Graded b k m x)
    (hp : ∀ r : ℝ, UnitGrade b 1002 (r*m) (fun z => x.val z ^ r)) (r : ℝ) :
    Graded b k (r*m) (powStream x k r) := by
  induction k generalizing r with
  | zero =>
    rintro (_|i) hi
    · simp only [Stream.term_zero, val_powStream]; exact hp r
    · omega
  | succ k ih =>
    rintro (_|i) hi
    · simp only [Stream.term_zero, val_powStream]; exact hp r
    simp only [Stream.term_succ, d_powStream]
    exact (((const r).mul (ih h.cut (r-1))).mul h.d i (by omega)).order (by ring)

end Graded

/-! ### Time differentiation -/

def Chain (T : Set ℝ) (k : ℕ) (x : ℝ → Scalar n) :=
  SymChain T k (fun t => (x t).term)

namespace Chain
variable {T : Set ℝ} {x y : ℝ → Scalar n}

lemma val (h : Chain T k x) :
    ContinuousOn (fun p => (x p.1).val p.2) (T ×ˢ freqExterior n) :=
  h.cont 0 k.zero_le

lemma base (h : ContinuousOn (fun p => (x p.1).val p.2) (T ×ˢ freqExterior n)) :
    Chain T 0 x := by
  constructor
  · rintro (_|i) hi; exact h; omega
  · intro i hi; omega

lemma cut (h : Chain T (k+1) x) : Chain T k x :=
  ⟨fun i _ => h.cont i (by omega), fun i _ => h.deriv i (by omega)⟩

lemma d (h : Chain T (k+1) x) : Chain T k (fun t => (x t).d) :=
  ⟨fun i _ => h.cont (i+1) (by omega), fun i _ => h.deriv (i+1) (by omega)⟩

lemma glue (h : ContinuousOn (fun p => (x p.1).val p.2) (T ×ˢ freqExterior n))
    (g : ∀ t ∈ T, ∀ z ∈ freqExterior n,
      HasDerivWithinAt (fun s => (x s).val z) ((x t).d.val z) T t)
    (r : Chain T k (fun t => (x t).d)) :
    Chain T (k+1) x := by
  constructor
  · rintro (_|i) hi; exact h; exact r.cont i (by omega)
  · rintro (_|i) hi; exact g; exact r.deriv i (by omega)

lemma slope (h : Chain T (k+1) x) {t z} (ht : t ∈ T) (hz : z ∈ freqExterior n) :
    HasDerivWithinAt (fun s => (x s).val z) ((x t).d.val z) T t :=
  h.deriv 0 (Nat.zero_lt_succ _) t ht z hz

lemma const (r : ℝ) : Chain T k (fun _ => Stream.const fun _ : PS n => r) := by
  constructor
  · rintro (_|i) _
    · exact continuousOn_const
    · exact continuousOn_const
  · intro i _ t _ _ _; exact hasDerivWithinAt_const ..

lemma add (h : Chain T k x) (g : Chain T k y) : Chain T k (fun t => x t + y t) :=
  ⟨fun _ hi => (h.cont _ hi).add (g.cont _ hi), fun _ hi _ ht _ hz =>
    (h.deriv _ hi _ ht _ hz).add (g.deriv _ hi _ ht _ hz)⟩

lemma mul (h : Chain T k x) (g : Chain T k y) : Chain T k (fun t => x t * y t) := by
  induction k generalizing x y with
  | zero => exact base (h.val.mul g.val)
  | succ k ih =>
    apply glue (h.val.mul g.val)
    · intro t ht z hz; rw [Stream.d_mul]
      exact (h.slope ht hz).mul (g.slope ht hz)
    · simp only [Stream.d_mul]
      exact (ih h.d g.cut).add (ih h.cut g.d)

lemma pow (h : Chain T k x)
    (hp : ∀ t ∈ T, ∀ z ∈ freqExterior n, 0 < (x t).val z) (r : ℝ) :
    Chain T k (fun t => powStream (x t) k r) := by
  induction k generalizing r with
  | zero =>
    apply base
    simp only [val_powStream]
    exact h.val.rpow_const fun _ p => Or.inl (hp _ p.1 _ p.2).ne'
  | succ k ih =>
    apply glue
    · simp only [val_powStream]
      exact h.val.rpow_const fun _ p => Or.inl (hp _ p.1 _ p.2).ne'
    · intro t ht z hz
      simp only [val_powStream, d_powStream, Stream.val_mul, Stream.val_const, Pi.mul_apply]
      rw [mul_comm _ ((x t).d.val z), ← mul_assoc]
      exact (h.slope ht hz).rpow_const (Or.inl (hp t ht z hz).ne')
    · simp only [d_powStream]
      exact ((const r).mul (ih h.cut _)).mul h.d

end Chain

/-! ### Applying to wave symbols -/

def shiftSpeed (w : ℕ → WC n I) : Scalar n := ⟨fun j => (w j).D⟩

def quadratic (w : ℕ → WC n I) : Scalar n :=
  ⟨fun j z => z.2 ⬝ᵥ ((w j).c z.1 *ᵥ z.2)⟩

noncomputable def radial (w : ℕ → WC n I) : Scalar n :=
  shiftSpeed w * shiftSpeed w + quadratic w

noncomputable def speedPower (w : ℕ → WC n I) (k : ℕ) (r : ℝ) : Scalar n :=
  powStream (radial w) k (r/2)

lemma radial_val (w : ℕ → WC n I) : (radial w).val = (w 0).Hsq := by
  funext z
  rw [WC.Hsq,sq]; rfl

variable [Fintype I]

section
variable {w : Hy (ℕ → WC n I)} (hw : WaveJetOK b k w)
include hw

lemma space (i) (hi : i ≤ k+1) : SpaceGrade b 1002 (w i) :=
  .of_tor hw.base.dim (hw.tor i hi)

lemma radial_power (r : ℝ) :
    Ev ((fun z => (radial w).val z ^ r) = (fun z => (w 0).H z ^ (r*2))) := by
  obtain ⟨_,_,h⟩ := hw.base.hyp
  exact h.mono fun p => funext fun z => by
    rw [radial_val, WC.H, Real.sqrt_eq_rpow, ← Real.rpow_mul (p.Hsq_nonneg z),
      show 1/2*(r*2) = r by ring]

lemma speed_val (r : ℝ) :
    Ev ((speedPower w (k+1) r).val = (fun z => (w 0).H z ^ r)) := by
  simpa only [speedPower,val_powStream,div_mul_cancel₀ _ (two_ne_zero' ℝ)]
    using radial_power hw (r/2)

lemma speed_grade (r : ℝ) :
    Graded b (k+1) r (speedPower w (k+1) r) := by
  have a : Graded b (k+1) 1 (shiftSpeed w) := fun _ hi => (space hw _ hi).D
  have c : Graded b (k+1) 2 (radial w) :=
    Graded.add (by simpa only [one_add_one_eq_two] using a.mul a)
      (show Graded b (k+1) 2 (quadratic w) from fun _ hi => (space hw _ hi).cFreq)
  intro i hi
  exact (c.pow (fun s => (hw.base.gradeHpow _).congr
    ((radial_power hw s).mono fun e => e.symm)) (r/2) i hi).order (by ring)
end

section
variable {T : Set ℝ}

lemma sym_sum {x : Fin n → ℝ → ℕ → PS n → ℝ} (h : ∀ i, SymChain T k (x i)) :
    SymChain T k (fun t j z => ∑ i, x i t j z) where
  cont _ hj := continuousOn_finsetSum _ fun i _ => (h i).cont _ hj
  deriv _ hj _ ht _ hz :=
    HasDerivWithinAt.fun_sum (fun i _ => (h i).deriv _ hj _ ht _ hz)

lemma sym_freq {x : ℝ → ℕ → PS n → ℝ} (h : SymChain T k x) (i) :
    SymChain T k (fun t j z => x t j z * z.2 i) where
  cont _ hj := (h.cont _ hj).mul (by fun_prop)
  deriv _ hj _ ht _ hz := (h.deriv _ hj _ ht _ hz).mul_const _

variable {w : ℝ → ℕ → WC n I}

lemma shift_chain (h : SymChain T k (fun t j z => w t j z.1)) :
    Chain T k (fun t => shiftSpeed (w t)) :=
  sym_sum fun i => sym_freq (h.map (WC.pickA 0 i.succ)) i

lemma quadratic_chain (h : SymChain T k (fun t j z => w t j z.1)) :
    Chain T k (fun t => quadratic (w t)) := by
  unfold Chain quadratic Matrix.mulVec dotProduct
  exact sym_sum fun i => by
    simp only [mul_comm _ (∑ j, _)]
    exact sym_freq (sym_sum fun j => sym_freq (h.map (WC.pickA i.succ j.succ)) j) i

end

lemma speed_chain {T : Hy (Set ℝ)} {w : Hy (ℝ → ℕ → WC n I)}
    (hw : WaveJetOn b k T w) (r : ℝ) :
    Ev (Chain T (k+1) (fun t => speedPower (w t) (k+1) r)) := by
  have hp : Ev (∀ t ∈ T, ∀ z ∈ freqExterior n, 0 < (radial (w t)).val z) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
      let ⟨_,_,h⟩ := (hw.ok ht).base.hyp
      h.mono fun p z hz => by
        have ne : z.2 ≠ 0 := rad_eq_zero.not.mp ((zero_lt_one.trans hz).ne')
        rw [radial_val]
        exact Real.sqrt_pos.mp (p.H_pos ne)
  exact (hw.chain.and hp).mono fun p =>
    (((shift_chain p.1).mul (shift_chain p.1)).add (quadratic_chain p.1)).pow p.2 _

end Diagonal

/-!
## Level — Changing Sobolev level in sign diagonalization
-/

section

variable {n : ℕ} {I : Type} {b : Budget} {k : ℕ}

lemma SignFrame.Edot_shift (F : SignFrame n I) (r : ℝ) :
    (F.shift r).Edot = F.Edot ∘ₗ weightOp (vsob (-r)) := by
  simp only [Edot, shift, LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc _ (weightOp (vsob r)), wcomp,
    neg_add_cancel, wzero, LinearMap.id_comp]
  rfl

lemma FrameRegular.shift {T : Set ℝ} {F : ℝ → SignFrame n I}
    (h : FrameRegular T F) (r : ℝ) :
    FrameRegular T (fun t => (F t).shift r) := by
  constructor <;> intro i j
  · intro t ht
    simp only [SignFrame.shift, weightOp, mat_diagOp_comp]
    exact (h.derivD i j _ ht).const_mul _
  · simp only [SignFrame.shift, weightOp, mat_diagOp_comp]
    exact continuousOn_const.mul (h.contDdot i j)
  · intro t ht
    simp only [SignFrame.Edot_shift]
    simp only [SignFrame.shift, weightOp, mat_comp_diagOp]
    exact (h.derivE i j _ ht).mul_const _
  · simp only [SignFrame.Edot_shift, weightOp, mat_comp_diagOp]
    exact (h.contEdot i j).mul continuousOn_const

lemma bentry_weight_left (r : ℝ) (A : FOp n (Bool × I) (Bool × I)) (i j) :
    bentry (weightOp (vsob r) ∘ₗ A) i j =
    weightOp (vsob r) ∘ₗ bentry A i j :=
  bentry_bdiag_comp (fun _ => weightOp (vsob r)) ..

lemma bentry_weight_right (r : ℝ) (A : FOp n (Bool × I) (Bool × I)) (i j) :
    bentry (A ∘ₗ weightOp (vsob r)) i j =
    bentry A i j ∘ₗ weightOp (vsob r) :=
  bentry_comp_bdiag A (fun _ => weightOp (vsob r)) ..

lemma signLevel_add (r s : ℝ) (v : Bool) :
    signLevel (r+s) v = r + signLevel s v := by
  cases v
  · rfl
  · exact add_sub_assoc ..

lemma WC.enc_add (w : WC n I) (r s : ℝ) (i j) {z : PS n} (hz : z.2 ≠ 0) :
    w.encSym (r+s) i j z = ↑(freqRad r z) * w.encSym s i j z := by
  rw [encSym, encSym, add_sub_assoc, freqRad_add hz,
    mul_assoc _ _ (pol i), mul_div_assoc, Complex.ofReal_mul, mul_assoc]

lemma WC.dec_add (w : WC n I) (r s : ℝ) (i j) {z : PS n} (hz : z.2 ≠ 0) :
    w.decSym (r+s) i j z = ↑(freqRad (-r) z) * w.decSym s i j z := by
  rw [decSym, decSym, show (1/2)-(r+s) = -r+(1/2-s) by ring, freqRad_add hz,
    mul_div_assoc, Complex.ofReal_mul, mul_assoc]

variable [Fintype I] [DecidableEq I] [QuantAPI] {w : Hy (WC n I)} {s : ℝ} {F : Hy (SignFrame n I)}

lemma GoodFrame.shift (h : GoodFrame b s w F) (r : ℝ) :
    GoodFrame b (r+s) w (F.shift r) where
  base := h.base
  qD i j := by
    simp only [SignFrame.shift, bentry_weight_left, signLevel_add]
    have a := ((h.base.gradeEnc s i j).smul (.const (1 : Matrix I I ℂ))).order (add_zero _)
    exact (((Quant.weightRad r).gain 1).comp₁ (h.qD i j)
      (highJet_freqRad r).smul_one (a.jet.of_le (by decide))).congrHigh fun _ hz =>
        (freq_ne_high hz).mono fun p => by
          rw [WC.enc_add _ _ _ _ _ p, Matrix.smul_mul, Matrix.one_mul, mul_smul,
            Complex.coe_smul]
  qE i j := by
    simp only [SignFrame.shift,bentry_weight_right,signLevel_add,neg_add_rev]
    have a := ((h.base.gradeDec s i j).smul (.const (1 : Matrix I I ℂ))).order (add_zero _)
    exact ((h.qE i j).comp₁ ((Quant.weightRad (-r)).gain 1)
      (a.jet.of_le (by decide)) (highJet_freqRad _).smul_one).congrHigh fun _ hz =>
        (freq_ne_high hz).mono fun p => by
          rw [WC.dec_add _ _ _ _ _ p, Matrix.mul_smul, Matrix.mul_one, mul_smul,
            Complex.coe_smul]
  psDdot i j := by
    simp only [SignFrame.shift,bentry_weight_left,signLevel_add]
    exact (Quant.weightRad r).ps.comp (h.psDdot i j)
  psEdot i j := by
    simp only [SignFrame.Edot_shift,bentry_weight_right,signLevel_add,neg_add_rev]
    exact (h.psEdot i j).comp (Quant.weightRad (-r)).ps

lemma Quant.lift_one {m : ℝ} {a : Hy (MSym n I I)} {A : Hy (FOp n I I)}
    (h : Quant b m 1 a A true) (j : HighJet b 1 0 m 2 a) (r : ℝ) :
    Quant b m 1 a (liftSob r A) true := by
  have hr := h.comp₁ ((Quant.weightRad (-r)).gain 1) j (highJet_freqRad _).smul_one
  have jr : HighJet b 1 0 (m + -r) 2 (fun z => a z * freqRad (-r) z • (1 : Matrix I I ℂ)) := by
    simp only [Matrix.mul_smul, Matrix.mul_one]
    exact ((highJet_freqRad (-r)).smul j).cong_order (add_comm ..)
  exact (((Quant.weightRad r).gain 1).comp₁ hr (highJet_freqRad _).smul_one jr).order.congrHigh
    fun _ hz => (freq_ne_high hz).mono fun p => by
      rw [Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,
        smul_smul, ← freqRad_add p, add_neg_cancel, freqRad_zero, Pi.one_apply, one_smul]

lemma DeepSigned.shift [EgAPI] {l : Hy (Bool → MSym n I I)}
    {A : Hy (FOp n (Bool × I) (Bool × I))}
    (h : DeepSigned b k w l A) (r : ℝ) :
    DeepSigned b k w (fun i => sobShift r (w.p i) (l i)) (liftSob r A) where
  jp := h.jp
  principal := h.principal.lift_one (.sdiag fun i => ((h.jp i).of_le (by decide)).oscSym) r
  multi hk := (h.multi hk).shift r
  off {i j} ne := by
    simp only [liftSob,bentry_weight_left,bentry_weight_right]
    exact ((Quant.weightRad r).ps.comp ((h.off ne).comp (Quant.weightRad (-r)).ps)).order

omit [QuantAPI] in
lemma WC.boostedRate_add_fun (w w' : WC n I) (m u : MSym n I I) (r s : ℝ) :
    w.boostedRate w' m u (r+s) = fun i => sobShift r (w.p i) (w.boostedRate w' m u s i) :=
  funext fun _ => WC.boostedRate_add ..

theorem BoostModel.shift [EgAPI] {m u : Hy (MSym n I I)} {w' : Hy (WC n I)}
    (h : BoostModel b k s w w' m u F) (r : ℝ) :
    BoostModel b k (r+s) w w' m u (F.shift r) where
  toGoodFrame := h.toGoodFrame.shift r
  clean0 := h.clean0
  clean1 := h.clean1
  signed := by
    simp only [SignFrame.signed_shift, WC.boostedRate_add_fun]
    exact h.signed.shift r

end

/-!
## Choice — The sign change

Define streams of the ingredient operators from time jets and
apply the construction.

-/

namespace Diagonal

variable {n : ℕ} {I : Type} [Fintype I]

noncomputable def idMat : ℝ →L[ℝ] Matrix I I ℂ :=
  WC.eye.toContinuousLinearMap

noncomputable def iMat : ℝ →L[ℝ] Matrix I I ℂ :=
  Complex.I • idMat

noncomputable def scalarOp (L : ℝ →L[ℝ] Matrix I I ℂ) (x : Scalar n) : S n I :=
  ⟨fun j => requant (fun z => L (x.term j z))⟩

abbrev Wave (n : ℕ) (I : Type) := ℕ → WC n I
abbrev Extra (n : ℕ) (I : Type) := ℕ → MSym n I I

section
variable (k : ℕ) (w : Wave n I)

noncomputable def xOp : S n I := scalarOp idMat (speedPower w (k+1) (1/2))
noncomputable def yOp : S n I := scalarOp idMat (speedPower w (k+1) (-(1/2)))
noncomputable def dOp : S n I := scalarOp iMat (shiftSpeed w)
noncomputable def aOp (m : Extra n I) : S n I := ⟨fun j => (w j).modelA (m j)⟩
noncomputable def bOp (u : Extra n I) : S n I := ⟨fun j => (w j).modelB (u j)⟩

noncomputable def choose (m u : Extra n I) : SignFrame n I :=
  frame (transform k (xOp k w) (yOp k w) (dOp w) (aOp w m) (bOp w u))

end

@[instance_reducible]
noncomputable def choice : SignChoice where
  chooseBase := choose

lemma generator (w : Wave n I) (m u : Extra n I) :
    base (system (aOp w m) (bOp w u)) = (w 0).boostedModel (m 0) (u 0) := by
  apply bentry_ext
  intro i j
  rw [bentry_base,WC.bentry_boostedModel]
  cases i <;> cases j <;> rfl

variable [QuantAPI] {b : Budget} {k : ℕ}

section
variable {x : Hy (Scalar n)} {r : ℝ} (L : ℝ →L[ℝ] Matrix I I ℂ)

lemma scalar_quant (h : Graded b k r x) (j) (hj : j ≤ k) :
    Quant b r 2 (fun z => L (x.term j z)) ((scalarOp L x).term j) true :=
  (((h j hj).map L).clean (by decide)).quant

lemma scalar_firm (h : Graded b k r x) :
    Firm b k r (scalarOp L x) :=
  .of_flat fun _ hj => (scalar_quant L h _ hj).ps

end

/-! ### Estimates -/

section
variable [DecidableEq I]

omit [QuantAPI] in
lemma idMat_apply (v : ℝ) : idMat v = (v : ℂ) • (1 : Matrix I I ℂ) := by
  rw [Complex.coe_smul]; exact WC.eye_eq v

omit [QuantAPI] in
lemma iMat_apply (v : ℝ) : iMat v = (Complex.I * v) • (1 : Matrix I I ℂ) := by
  rw [mul_smul, ← idMat_apply]; rfl

variable {w : Hy (Wave n I)} (hw : WaveJetOK b k w)
include hw

omit [DecidableEq I] [QuantAPI] in
lemma shift_grade :
    Graded b (k+1) 1 (shiftSpeed w) :=
  fun _ hj => (space hw _ hj).D

lemma d_quant (j) (hj : j ≤ k+1) :
    Quant b 1 2 (fun z => drift (w j) z • 1) ((dOp w).term j) true :=
  (scalar_quant iMat (shift_grade hw) j hj).congrHigh fun _ _ =>
    .of_forall (iMat_apply _)

lemma radical :
    Radical b k (w 0) (xOp k w) (yOp k w) (dOp w) where
  base := hw.base
  fx := scalar_firm _ (speed_grade hw _)
  fy := scalar_firm _ (speed_grade hw _)
  fd := scalar_firm _ (shift_grade hw)
  qx := ((scalar_quant idMat (speed_grade hw (1/2)) 0 (Nat.zero_le _)).gain _).congrHigh
    fun _ _ => (speed_val hw (1/2)).mono fun e => by
      rw [idMat_apply,Stream.term_zero,e,root,Real.sqrt_eq_rpow]
  qy := ((scalar_quant idMat (speed_grade hw (-(1/2))) 0 (Nat.zero_le _)).gain _).congrHigh
    fun z _ => (speed_val hw (-(1/2))).mono fun e => by
      rw [idMat_apply,Stream.term_zero,congrFun e z]
      rw [Real.rpow_neg,Complex.ofReal_inv,root,Real.sqrt_eq_rpow]
      exact Real.sqrt_nonneg _
  qd := (d_quant hw 0 (Nat.zero_le _)).gain _

omit [DecidableEq I] in
lemma a_firm {m : Hy (Extra n I)} (hm : ExtraJetOK b k 1 m) :
    Firm b (k+1) 2 (aOp w m) := by
  classical
  exact .of_flat fun _ hj => (modelA_lead (space hw _ hj) (hm _ hj)).ps

omit [DecidableEq I] in
lemma b_firm {u : Hy (Extra n I)} (hu : ExtraJetOK b k 0 u) :
    Firm b (k+1) 1 (bOp w u) := by
  classical
  exact .of_flat fun _ hj => (modelB (space hw _ hj) (hu _ hj)).ps

theorem choose_boost [EgAPI] {m u : Hy (Extra n I)}
    (hm : ExtraJetOK b k 1 m) (hu : ExtraJetOK b k 0 u) :
    BoostModel b k (1/2) (w 0) (w 1) (m 0) (u 0) (choose k w m u) := by
  apply Snapshot.boost
  have c := hm 0 (Nat.zero_le _)
  have d := hu 0 (Nat.zero_le _)
  exact ⟨radical hw, space hw 1 (by omega), c, d,
    (d_quant hw 1 (by omega)).gain _, (a_firm hw hm).cut, (b_firm hw hu).cut,
    modelA hw.base c _, modelB hw.base.spaceGrade d, generator ..⟩

end

/-! ### Honest jets -/

section
open scoped FilterAll
variable {T : Hy (Set ℝ)}

lemma honest {x : Hy (ℝ → S n I)} {m : ℝ}
    (h : ∀ t : Hy ℝ, Ev (t ∈ T) → Firm b k m (x t))
    (hx : Ev (EntryChain T k (fun t => (x t).term))) :
    Honest b T k x where
  bound := ⟨m, fun _ ht => (h _ ht).loose⟩
  cont _ hj := hx.mono fun e => e.cont _ hj
  deriv _ hj _ := hx.mono fun e => e.deriv _ hj

lemma scalar_honest (hT : Ev (IsPreconnected T))
    {x : Hy (ℝ → Scalar n)} {m : ℝ}
    (h : ∀ t : Hy ℝ, Ev (t ∈ T) → Graded b k m (x t))
    (hx : Ev (Chain T k x)) (L : ℝ →L[ℝ] Matrix I I ℂ) :
    Honest b T k (fun t => scalarOp L (x t)) :=
  honest (fun _ ht => scalar_firm _ (h _ ht))
    ((hT.and hx).mono fun p => (SymChain.map p.2 L).requant p.1)

theorem choose_regular {w : Hy (ℝ → Wave n I)} {m u : Hy (ℝ → Extra n I)}
    (hw : WaveJetOn b k T w)
    (hm : ExtraJetOn b k 1 T m) (hu : ExtraJetOn b k 0 T u) :
    Ev (FrameRegular T (fun t => choose k (w t) (m t) (u t))) := by
  have hT : Ev (Convex ℝ T) := hw.conn.mono fun c => c.convex
  have e (r) := scalar_honest hw.conn (fun _ ht => speed_grade (hw.ok ht) r)
    (speed_chain hw r) (idMat (I := I))
  have hd := scalar_honest hw.conn (fun _ ht => shift_grade (hw.ok ht))
    (hw.chain.mono fun c => shift_chain c) (iMat (I := I))
  have ha : Honest b T (k+1) (fun t => aOp (w t) (m t)) :=
    honest (fun _ ht => a_firm (hw.ok ht) (hm.ok ht))
      (filter_all _ => WC.chainA ¡(hw.conn) ¡(hw.chain) ¡(hm.chain))
  have hc : Honest b T (k+1) (fun t => bOp (w t) (u t)) :=
    honest (fun _ ht => b_firm (hw.ok ht) (hu.ok ht))
      (filter_all _ => WC.chainB ¡(hw.conn) ¡(hw.chain) ¡(hu.chain))
  exact (acts_transform (e (1/2)) (e (-(1/2))) hd ha.cut hc.cut).regular (by decide) hT

end

/-! ### Truncating the jets -/

section
omit [QuantAPI]

def trim {X : Type} (k : ℕ) (f : ℕ → X) (j : ℕ) := f (min j (k+1))

lemma trim_le {X : Type} (f : ℕ → X) {j : ℕ} (hj : j ≤ k+1) :
    trim k f j = f j := congrArg f (min_eq_left hj)

lemma trim_one {X : Type} (f : ℕ → X) : trim k f 1 = f 1 := trim_le f (by omega)
lemma trim_zero {X : Type} (f : ℕ → X) : trim k f 0 = f 0 := rfl

lemma trim_wave {w : Hy (Wave n I)} (hw : WaveJetOK b k w) :
    WaveJetOK b k (trim k w) :=
  ⟨hw.base, fun _ _ => hw.tor _ (min_le_right ..)⟩

lemma trim_extra {r} {m : Hy (Extra n I)} (hm : ExtraJetOK b k r m) :
    ExtraJetOK b k r (trim k m) :=
  fun _ _ => hm _ (min_le_right ..)

lemma trim_wave_on {T : Hy (Set ℝ)} {w : Hy (ℝ → Wave n I)} (hw : WaveJetOn b k T w) :
    WaveJetOn b k T (fun t => trim k (w t)) where
  conn := hw.conn
  ok ht := trim_wave (hw.ok ht)
  cont _ _ := hw.cont _ (min_le_right ..)
  deriv j hj := by
    simp only [trim_le _ (show j ≤ k+1 by omega), trim_le _ (Nat.succ_le_succ hj)]
    exact hw.deriv _ hj

lemma trim_extra_on {T : Hy (Set ℝ)} {r} {m : Hy (ℝ → Extra n I)} (hm : ExtraJetOn b k r T m) :
    ExtraJetOn b k r T (fun t => trim k (m t)) where
  ok ht := trim_extra (hm.ok ht)
  cont _ _ := hm.cont _ (min_le_right ..)
  deriv j hj := by
    simp only [trim_le _ (show j ≤ k+1 by omega), trim_le _ (Nat.succ_le_succ hj)]
    exact hm.deriv _ hj

end
attribute [local instance] choice

omit [QuantAPI] in
lemma jet_formula (k : ℕ) (s : ℝ) (w : Wave n I) (m u : Extra n I) :
    jetBoostFrame k s w m u =
      (choose k (trim k w) (trim k m) (trim k u)).shift (s - 1/2) := by
  rw [jetBoostFrame]; rfl

theorem signAPI [EgAPI] : SignAPI where
  boost hw hm hu s := by
    simp only [jet_formula]
    have h := choose_boost (trim_wave hw) (trim_extra hm) (trim_extra hu)
    simpa only [sub_add_cancel,trim_one,trim_zero] using h.shift (s - 1/2)
  boost_regular hw hm hu s := by
    simp only [jet_formula]
    exact (choose_regular (trim_wave_on hw) (trim_extra_on hm)
      (trim_extra_on hu)).mono fun e => e.shift _

end Diagonal

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Micro.Diagonal.choice SmoothBranching.Micro.Diagonal.signAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
