module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Diagonal.SignTrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignBracket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignSymbolCalc

/-!
# Centered defects for sign transport
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Diagonal

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
## Radical — Symbols for scaling and drift

Here we isolate the radial and drift quantizations used to build
the change of basis, and prove the resulting frame symbols.

-/

section

variable {n : ℕ} {I : Type}

def root (w : WC n I) (z : PS n) : ℂ := Real.sqrt (w.H z)
def drift (w : WC n I) (z : PS n) : ℂ := Complex.I * w.D z

lemma root_mul (w : WC n I) (z : PS n) :
    root w z * root w z = w.H z := by
  rw [root, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (show 0 ≤ w.H z from Real.sqrt_nonneg _)]

lemma root_ne {w : WC n I} {z : PS n} (h : 0 < w.H z) : root w z ≠ 0 := by
  rw [root]
  exact_mod_cast (Real.sqrt_pos.mpr h).ne'

variable [Fintype I] {b : Budget} {k : ℕ} {w : Hy (WC n I)}

lemma root_grade (hw : SignBase b w) :
    UnitGrade b 1002 (1/2) (root w) := by
  unfold root
  simp only [Real.sqrt_eq_rpow]
  exact (hw.gradeHpow _).ofReal

lemma reciprocal_grade (hw : SignBase b w) :
    UnitGrade b 1002 (-(1/2)) (fun z => (root w z)⁻¹) := by
  simp only [root, ← Complex.ofReal_inv]
  exact hw.gradeY.ofReal

lemma drift_grade (hw : SpaceGrade b k w) :
    UnitGrade b k 1 (drift w) :=
  hw.D.ofReal.const_smul Complex.I

variable [DecidableEq I]

lemma tensor_one {a : Hy (PS n → ℂ)} {m : ℝ} (ja : UnitGrade b 1002 m a) :
    HighJet b 1 0 m 2 (fun z => a z • (1 : Matrix I I ℂ)) :=
  ((ja.smul (.const 1)).order (add_zero _)).jet.of_le (by decide)

lemma quant_square [QuantAPI] {a : Hy (PS n → ℂ)} {m : ℝ} {A : Hy (Op n I)}
    (ja : UnitGrade b 1002 m a)
    (ha : Quant b m (198/100) (fun z => a z • 1) A true) :
    Quant b (m+m) (198/100) (fun z => (a z * a z) • 1) (A*A) true := by
  have j := ja.jet.of_le (k' := 2) (by decide)
  refine (ha.comp₂_classic ha (tensor_one ja) (tensor_one ja)).congrHigh fun z hz =>
    (j.differentiableAt_of_one hz).mono fun h => ?_
  have aux {x : Matrix I I ℂ} (e : x = -x) : x = 0 :=
    Matrix.ext fun i j => self_eq_neg.mp (congrArg (fun y => y i j) e)
  have zero : pbracket (fun z => a z • (1 : Matrix I I ℂ)) (fun z => a z • 1) z = 0 :=
    aux (pbracket_smul_one _ h)
  rw [weylProd, zero, smul_zero, add_zero, Matrix.smul_mul, Matrix.one_mul, smul_smul]

structure Radical (b : Budget) (k : ℕ) (w : Hy (WC n I)) (x y d : Hy (S n I)) : Prop where
  base : SignBase b w
  fx : Firm b (k+1) (1/2) x
  fy : Firm b (k+1) (-(1/2)) y
  fd : Firm b (k+1) 1 d
  qx : Quant b (1/2) (198/100) (fun z => root w z • 1) x.val true
  qy : Quant b (-(1/2)) 1 (fun z => (root w z)⁻¹ • 1) y.val true
  qd : Quant b 1 (198/100) (fun z => drift w z • 1) d.val true

namespace Radical

variable {x y d : Hy (S n I)} (h : Radical b k w x y d)
include h

lemma pos (z : Hy (PS n)) (hz : 1 ≺[b] brk z.2) :
    Ev (0 < w.H z) := by
  obtain ⟨_,_,a⟩ := h.base.hyp
  exact (a.and (freq_ne_high hz)).mono fun p => p.1.H_pos p.2

lemma jx : HighJet b 1 0 (1/2) 2 (fun z => root w z • (1 : Matrix I I ℂ)) :=
  tensor_one (root_grade h.base)
lemma jy : HighJet b 1 0 (-(1/2)) 2 (fun z => (root w z)⁻¹ • (1 : Matrix I I ℂ)) :=
  tensor_one (reciprocal_grade h.base)
lemma jd : HighJet b 1 0 1 2 (fun z => drift w z • (1 : Matrix I I ℂ)) :=
  tensor_one (drift_grade h.base.spaceGrade)

variable [QuantAPI]

lemma xx :
    Quant b 1 (198/100) (fun z => (w.H z : ℂ) • 1) (x*x).val true :=
  (quant_square (root_grade h.base) h.qx).order.congrHigh
    fun _ _ => .of_forall (by intro; rw [root_mul])

lemma fourth :
    Quant b 2 (198/100) (fun z => ((w.H z : ℂ) * w.H z) • 1)
      ((x*x)*(x*x)).val true :=
  (quant_square h.base.gradeH.ofReal h.xx).order

lemma dd :
    Quant b 2 (198/100) (fun z => (drift w z * drift w z) • 1) (d*d).val true :=
  (quant_square (drift_grade h.base.spaceGrade) h.qd).order

lemma deltaVal : Ps b (1/2) (delta x d).val := by
  have q : Quant b (1/2+1) 1 0 (x*d - d*x).val true := by
    have a := (h.qx.gain 1).comp₁ (h.qd.gain 1) h.jx h.jd
    have c := (h.qd.gain 1).comp₁ (h.qx.gain 1) h.jd h.jx
    exact (a.sub c.order).congrHigh fun _ _ => .of_forall (by
      intro
      simp only [Pi.sub_apply, Matrix.smul_mul, Matrix.one_mul, smul_smul]
      rw [mul_comm, sub_self]; rfl)
  exact (h.fx.slope 0 (by omega)).val.add q.psZero.order

lemma improved :
    Radical b k w x (polished x y) d ∧ Pair b (k+1) x (polished x y) := by
  have a : Quant b 0 1 0 (rem x y).val true := by
    have t := (h.qx.gain 1).comp₁ h.qy h.jx h.jy
    exact ((Quant.id (g := 1)).sub t.order).congrHigh fun z hz =>
      (h.pos z hz).mono fun p => by
        simp only [Pi.sub_apply, Matrix.smul_mul, Matrix.one_mul, smul_smul,
          mul_inv_cancel₀ (root_ne p), one_smul, sub_self, Pi.zero_apply]
  have c : Quant b 0 1 0 (rem y x).val true := by
    have t := h.qy.comp₁ (h.qx.gain 1) h.jy h.jx
    exact ((Quant.id (g := 1)).sub t.order).congrHigh fun z hz =>
      (h.pos z hz).mono fun p => by
        simp only [Pi.sub_apply, Matrix.smul_mul, Matrix.one_mul, smul_smul,
          inv_mul_cancel₀ (root_ne p), one_smul, sub_self, Pi.zero_apply]
  obtain ⟨p,e⟩ := polish h.fx h.fy a.psZero.order c.psZero.order
  refine ⟨{ h with fy := p.small, qy := ?_ },p⟩
  simpa only [add_sub_cancel] using h.qy.addPs e

end Radical

noncomputable def gapMaker (y : S n I) (i : Bool) : S n I := (-ip i / 2) • (y*y)

lemma Radical.gap [QuantAPI] {x y d : Hy (S n I)} (h : Radical b k w x y d) (i) :
    Gap b k w i (gapMaker y i) := by
  refine ⟨h.pos, ?_, ((h.fy.cut.mul h.fy.cut).smul _).order⟩
  have q := (h.qy.comp₁ h.qy h.jy h.jy).smul_const (-ip i / 2)
  exact q.weaken.congrHigh fun _ _ => .of_forall (by
    intro
    simp only [Pi.smul_apply, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      ← mul_inv, root_mul, invSym, ip, div_eq_mul_inv]
    congr 1
    ring)

omit [DecidableEq I] in
lemma Honest.gap [QuantAPI] {T : Hy (Set ℝ)} {y : Hy (ℝ → S n I)} (h : Honest b T k y) (i) :
    Honest b T k (fun t => gapMaker (y t) i) :=
  (h.mul h).smul _

/-! ### Encoder and decoder -/

omit [Fintype I] [DecidableEq I] in
lemma ideal_codec (w : WC n I) (i) (z : PS n) (p : 0 < w.H z) :
    w.encSym (1/2) i false z =
      1/2 * (root w z + ip i * ((root w z)⁻¹ * drift w z)) ∧
    w.encSym (1/2) i true z =
      1/2 * (-(ip i * (root w z)⁻¹)) ∧
    w.decSym (1/2) false i z = (root w z)⁻¹ ∧
    w.decSym (1/2) true i z =
      drift w z * (root w z)⁻¹ + ip i * root w z := by
  simp only [WC.encSym, WC.decSym, WC.p, sub_self, freqRad, Real.rpow_zero,
    one_mul, Bool.false_eq_true, ite_false, ite_true, pol_not, ip, drift]
  push_cast
  rw [← root, ← root_mul]
  have n := root_ne p
  have pp : (pol i : ℂ)^2 = 1 := by exact_mod_cast pol_sq i
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring_nf
  simp [Complex.I_sq,pp]

namespace Radical
open scoped RealArith
variable [QuantAPI] {x y d : Hy (S n I)} (h : Radical b k w x y d)
include h

lemma enc (i j : Bool) :
    Firm b (k+1) (level j) (encoder x y d i j) ∧
    Quant b (level j) 1 (fun z => w.encSym (1/2) i j z • 1)
      (encoder x y d i j).val true := by
  cases j
  · simp only [encoder_apply, level, signLevel_false]
    refine ⟨(h.fx.add ((h.fy.mul h.fd).smul _).order).smul _, ?_⟩
    have a := (h.qy.comp₁ (h.qd.gain 1) h.jy h.jd).smul_const (ip i)
    have q := ((h.qx.gain 1).add a.order).smul_const (1/2)
    exact q.congrHigh fun z hz => (h.pos z hz).mono fun p => by
      simp only [(ideal_codec _ _ _ p).1, Pi.smul_apply, Pi.add_apply,
        Matrix.smul_mul, Matrix.one_mul, smul_smul, ← add_smul]
  · simp only [encoder_apply, level, signLevel_true]
    refine ⟨(((h.fy.smul _).neg).smul _).order, ?_⟩
    have q := ((h.qy.smul_const (ip i)).neg.smul_const (1/2))
    exact q.order.congrHigh fun z hz => (h.pos z hz).mono fun p => by
      simp only [(ideal_codec _ _ _ p).2.1, Pi.smul_apply, neg_mul,
        smul_smul, ← neg_smul]

lemma dec (i j : Bool) :
    Firm b (k+1) (-level i) (decoder x y d i j) ∧
    Quant b (-level i) 1 (fun z => w.decSym (1/2) i j z • 1)
      (decoder x y d i j).val true := by
  cases i
  · simp only [decoder_apply]
    refine ⟨h.fy, h.qy.congrHigh fun z hz => (h.pos z hz).mono fun p => ?_⟩
    rw [(ideal_codec _ _ _ p).2.2.1]
  · simp only [decoder_apply,level,signLevel_true]
    refine ⟨(h.fd.mul h.fy).order.add (h.fx.smul _).order, ?_⟩
    have a := (h.qd.gain 1).comp₁ h.qy h.jd h.jy
    have q := a.add (((h.qx.gain 1).smul_const (ip j)).order)
    exact q.order.congrHigh fun z hz => (h.pos z hz).mono fun p => by
      simp only [(ideal_codec _ _ _ p).2.2.2, Pi.smul_apply, Pi.add_apply,
        Matrix.smul_mul, Matrix.one_mul, smul_smul, ← add_smul]

omit h [DecidableEq I] in
lemma transfer {x₀ y₀ : Hy (S n I)} {a : Hy (MSym n I I)} {m : ℝ}
    (e : Firm b (k+1) (2-10) (x₀-y₀))
    (hy : Firm b (k+1) m y₀ ∧ Quant b m 1 a y₀.val true)
    (hm : -1 ≤ m) :
    Firm b 1 m x₀ ∧ Quant b m 1 a x₀.val true := by
  constructor
  · apply Firm.cut (k := k+1)
    simpa only [add_sub_cancel] using hy.1.add (e.order (by rarith [hm]))
  · simpa only [Stream.val_sub,add_sub_cancel] using hy.2.addPs e.val (by rarith [hm])

lemma codec (p : Pair b (k+1) x y) : Codec b w (initial x y d) := by
  have a (i j) := transfer ((p.encoder h.fd).error i j) (h.enc i j)
    (by cases j <;> norm_num [level,signLevel])
  have c (i j) := transfer ((p.decoder h.fd).error i j) (h.dec i j)
    (by cases i <;> norm_num [level,signLevel])
  exact ⟨fun i j => (a i j).2, fun i j => (c i j).2, fun i j => (a i j).1, fun i j => (c i j).1⟩

end Radical

end

/-!
## Transport — Diagonalization: centered transport symbols

The acceleration coefficients and the two center defects are
quantized through subprincipal order. Putting together with the trace
calculation yields the half-density transport.

-/

section

section

variable {A : Type} [Ring A]

def system (a b : A) : Mat A := two 0 1 a b
def lOp (d b : A) := b - (d+d)
def fOp (x d a b : Stream A) :=
  a + d*d + lOp d b * d - d.d + (x*x)*(x*x)

lemma centered (x d a b : Stream A) :
    change (shear true (-d)) (system a b) =
    center x d (lOp d b) (fOp x d a b) := by
  ext i j : 1
  cases i <;> cases j <;>
    simp [change, shear, mul_two, D_apply, system, center, fOp, lOp]
  · rw [sub_mul, add_mul]
    simp only [add_mul,neg_mul]
    abel
  · abel

lemma initial_change [Algebra ℂ A] (x y d a b : Stream A) :
    change (initial x y d) (system a b) =
    change splitBasis (change (scale x y) (center x d (lOp d b) (fOp x d a b))) := by
  rw [initial, change_mul, change_mul, centered x]

end

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

/-! ### Symbols -/

section
variable (w w' : WC n I) (m u : MSym n I I)

def spatial : MSym n I I := fun z =>
  (∑ i, z.2 i • w.correctedSpace w' z.1 i) + m z

def temporal (w : WC n I) (u : MSym n I I) : MSym n I I := fun z =>
  w.correctedTime z.1 + u z

def fRaw : MSym n I I := fun z =>
  Complex.I • (spatial w w' m z + w.D z • temporal w u z)

def aRaw : MSym n I I := fun z =>
  -((z.2 ⬝ᵥ (w.c z.1 *ᵥ z.2)) • (1 : Matrix I I ℂ)) +
    Complex.I • spatial w w' m z + drift w' z • 1

def bRaw (w : WC n I) (u : MSym n I I) : MSym n I I := fun z =>
  (drift w z • 1 + drift w z • 1) + temporal w u z

lemma defect_formula (z : PS n) (hp : 0 < w.H z) :
    aRaw w w' m z + (drift w z * drift w z) • 1 +
      temporal w u z * (drift w z • 1) - drift w' z • 1 +
      ((w.H z : ℂ) * w.H z) • 1 = fRaw w w' m u z := by
  have he : ((w.H z : ℂ) * w.H z) = ↑(w.D z ^ 2 + z.2 ⬝ᵥ (w.c z.1 *ᵥ z.2)) := by
    rw [← Complex.ofReal_mul]
    exact congrArg _ (Real.mul_self_sqrt (Real.sqrt_pos.mp hp).le)
  have hd : drift w z * drift w z = -↑((w.D z)^2) := by
    rw [drift, mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul,
      sq, Complex.ofReal_mul]
  rw [he, hd, aRaw, Matrix.mul_smul, Matrix.mul_one, neg_smul, Complex.coe_smul,
    Complex.coe_smul, add_smul, show drift w z = Complex.I * w.D z from rfl,
    mul_smul, Complex.coe_smul,
    fRaw, smul_add]
  abel

lemma rate_formula (i) (z : PS n) :
    w.boostedRate w' m u (1/2) i z = (2 * (pol i * w.H z))⁻¹ •
      (spatial w w' m z - w.p i z • temporal w u z) := by
  simp only [WC.boostedRate, WC.rate, sub_self, sobShift_zero,
    Pi.add_apply, WC.rayRate, WC.addRate, ← smul_add, spatial, temporal]
  congr 1
  rw [smul_add]
  abel

lemma transport (i) (z : PS n) (hp : 0 < w.H z) :
    (1/2 : ℂ) • (temporal w u z -
      ip i • (((root w z)⁻¹ • (1 : Matrix I I ℂ)) *
        fRaw w w' m u z * ((root w z)⁻¹ • (1 : Matrix I I ℂ)))) =
    w.boostedRate w' m u (1/2) i z := by
  have id : -(ip i * ((root w z)⁻¹ * ((root w z)⁻¹ * Complex.I))) =
      ↑((pol i * w.H z)⁻¹) := by
    rw [ip, ← mul_assoc (root w z)⁻¹, ← mul_inv, root_mul, mul_inv (pol i),
      show (pol i)⁻¹ = pol i from by cases i <;> simp [pol],
      Complex.ofReal_mul, Complex.ofReal_inv]
    rw [mul_comm _ Complex.I, mul_mul_mul_comm, Complex.I_mul_I,
      neg_one_mul, neg_neg]
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, fRaw,
    smul_smul (root w z)⁻¹ Complex.I, smul_smul (root w z)⁻¹, smul_smul,
    sub_eq_add_neg, ← neg_smul, id, Complex.coe_smul]
  have hr : pol i * w.H z ≠ 0 := mul_ne_zero (pol_ne _) hp.ne'
  rw [show (1/2 : ℂ) = ↑((2:ℝ)⁻¹) by simp, Complex.coe_smul,
    rate_formula, mul_inv 2, mul_smul (2:ℝ)⁻¹,
    show w.p i z = -(w.D z + pol i * w.H z) by rw [WC.p]; ring,
    neg_smul, sub_neg_eq_add, add_smul, ← add_assoc]
  conv => rhs; rw [smul_add (pol i * w.H z)⁻¹, inv_smul_smul₀ hr]
  rw [add_comm]

end

structure Snapshot (b : Budget) (k : ℕ) (w w' : Hy (WC n I))
    (m u : Hy (MSym n I I)) (x y d a c : Hy (S n I)) : Prop where
  rad : Radical b k w x y d
  slope : SpaceGrade b 1002 w'
  cm : CleanSym b 1 m
  cu : CleanSym b 0 u
  qdt : Quant b 1 (98/100) (fun z => drift w' z • 1) d.d.val true
  fa : Firm b k 2 a
  fc : Firm b k 1 c
  qa : Quant b 2 (198/100) (aRaw w w' m) a.val true
  qc : Quant b 1 (198/100) (bRaw w u) c.val true
  gen : ∀ [UIdx], base (system a c) = w.boostedModel m u

variable {b : Budget} {k : ℕ} {w w' : Hy (WC n I)} {m u : Hy (MSym n I I)}
  {x y d a c : Hy (S n I)}

namespace Snapshot
variable (s : Snapshot b k w w' m u x y d a c)
include s

lemma cleanT : CleanSym b 0 (temporal w u) :=
  (s.rad.base.spaceGrade.correctedTime.clean (by decide)).add s.cu

lemma cleanS : CleanSym b 1 (spatial w w' m) := by
  have j : UnitGrade b 1001 1 (fun z => ∑ i, z.2 i • w.correctedSpace w' z.1 i) :=
    .sum fun i _ => ((UnitGrade.freq i).smul
      (s.rad.base.spaceGrade.correctedSpace s.slope i)).order (add_zero _)
  exact (j.clean (by decide)).add s.cm

lemma cleanF : CleanSym b 1 (fRaw w w' m u) :=
  (s.cleanS.add (((s.rad.base.spaceGrade.D.clean (by decide)).smul s.cleanT).order
    (add_zero _))).const_smul Complex.I

lemma cleanRate (i) : CleanSym b 0 (w.boostedRate w' m u (1/2) i) :=
  ((s.rad.base.gradeRate s.slope _ i).clean (by decide)).add
    (s.rad.base.cleanAdd s.cm s.cu i)

variable [QuantAPI]

lemma ql : Quant b 0 (98/100) (temporal w u) (lOp d c).val true := by
  have q : Quant b 1 (198/100) (temporal w u) (lOp d c).val true :=
    (s.qc.sub (s.rad.qd.add s.rad.qd)).congrHigh fun _ _ =>
      .of_forall (by intro; exact add_sub_cancel_left ..)
  exact q.improve s.cleanT.jet.highBd

lemma qf : Quant b 1 (98/100) (fRaw w w' m u) (fOp x d a c).val true := by
  have q : Quant b 2 (198/100) (fRaw w w' m u) (fOp x d a c).val true :=
    ((((s.qa.add s.rad.dd).addLow (s.ql.comp (s.rad.qd.gain _))).sub
      s.qdt.weaken).add s.rad.fourth).congrHigh fun z hz =>
        (s.rad.pos z hz).mono fun p => defect_formula _ _ _ _ _ p
  exact q.improve s.cleanF.jet.highBd

lemma diagonal (i) :
    SingleGen b (w.p i) (w.boostedRate w' m u (1/2) i)
      (desired x y d (lOp d c) (fOp x d a c) i).val true := by
  have top : Quant b 1 (198/100) (oscSym (w.p i)) (d + ip i • (x*x)).val true :=
    (s.rad.qd.add (s.rad.xx.smul_const (ip i))).congrHigh fun _ _ => .of_forall (by
      intro
      rw [Pi.add_apply, Pi.smul_apply, smul_smul, ← add_smul, drift, ip, oscSym,
        WC.p]
      push_cast
      congr 1
      ring)
  have qy := s.rad.qy.gain (98/100)
  have qv := (qy.comp s.qf).comp qy
  have sub := (s.ql.sub ((qv.smul_const (ip i)).order)).smul_const (1/2)
  refine ⟨(s.rad.base.gradeP i).jet.of_le (by decide),
    (s.cleanRate i).jet.of_le (by decide), ?_⟩
  exact top.addLow (sub.congrHigh fun z hz =>
    (s.rad.pos z hz).mono fun p => transport _ _ _ _ _ _ p)

lemma centered_data (p : Pair b (k+1) x y) :
    Centered b k x y d (lOp d c) (fOp x d a c) := by
  have hx := s.rad.fx.cut (Nat.le_succ k)
  have hd := s.rad.fd.cut (Nat.le_succ k)
  have hl := s.fc.sub (hd.add hd)
  have xx := hx.mul hx
  refine ⟨p, hd, hl, ?_, s.ql.ps, s.qf.ps, s.rad.deltaVal, ?_⟩
  · exact (((s.fa.add (hd.mul hd).order).add (hl.mul hd).order).sub
      s.rad.fd.d.order).add (xx.mul xx).order
  · intro _ _ hu
    have q := s.rad.qy.gain (99/100)
    exact hu.comm (a := fun z => (root w z)⁻¹) q q

lemma seed (p : Pair b (k+1) x y) :
    Reduced b k w (w.boostedRate w' m u (1/2)) (1/2)
      (change (initial x y d) (system a c)) := by
  simp only [initial_change]
  exact (s.centered_data p).reduced s.diagonal

lemma boost_pair [EgAPI] (p : Pair b (k+1) x y) :
    BoostModel b k (1/2) w w' m u
      (frame (finish (gapMaker y) (system a c) k (initial x y d))) := by
  obtain ⟨g,q⟩ := eliminate (s.rad.codec p) s.rad.base (s.seed p) s.rad.gap
  have e : ∀ [UIdx], base (system a c) = w.boostedModel m u := s.gen
  simp only [@e] at q
  exact ⟨g,s.cm,s.cu,q⟩

end Snapshot

noncomputable def transform (k : ℕ) (x y d a c : S n I) : Change n I :=
  let z := polished x y
  finish (gapMaker z) (system a c) k (initial x z d)

variable [QuantAPI]

theorem Snapshot.boost [EgAPI] (s : Snapshot b k w w' m u x y d a c) :
    BoostModel b k (1/2) w w' m u (frame (transform k x y d a c)) := by
  obtain ⟨h,p⟩ := s.rad.improved
  have sp : Snapshot b k w w' m u x (polished x y) d a c := { s with rad := h }
  exact sp.boost_pair p

omit [DecidableEq I] in
theorem acts_transform {T : Hy (Set ℝ)} {x y d a c : Hy (ℝ → S n I)}
    (hx : Honest b T (k+1) x) (hy : Honest b T (k+1) y)
    (hd : Honest b T (k+1) d) (ha : Honest b T k a) (hc : Honest b T k c) :
    Acts b T 1 (fun t => transform k (x t) (y t) (d t) (a t) (c t)) :=
  let hp := hx.polish hy
  (Acts.initial hx hp hd).finish (.two .zero .one ha hc) hp.cut.gap

end

/-!
## Acceleration — Subprincipal symbol of the acceleration

Weyl calculus for regularized spatial coefficients multiplying a
first or second derivative.

-/

section

variable {n : ℕ} {I : Type}

def freq1 (i : Fin n) (z : PS n) := Complex.I * z.2 i
def freq2 (i j : Fin n) (z : PS n) := freq1 i z * freq1 j z

section
variable (i j k : Fin n) (z : PS n)

def freq1L (i : Fin n) : PS n →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj i).comp (.snd ..)))

lemma df1 : DifferentiableAt ℝ (freq1 i) z := (freq1L i).differentiableAt
lemma df2 : DifferentiableAt ℝ (freq2 i j) z := (df1 ..).mul (df1 ..)

lemma fd1 (v) : fderiv ℝ (freq1 i) z v = Complex.I * v.2 i :=
  DFunLike.congr_fun (freq1L i).hasFDerivAt.fderiv _

lemma freq1_step :
    pξ k (freq1 i) z = if k = i then Complex.I else 0 := by
  rw [pξ,fd1]
  split
  · subst i; simp
  · rename_i h; simp [Ne.symm h]

lemma freq2_step :
    pξ k (freq2 i j) z =
      (if k = i then Complex.I * freq1 j z else 0) +
      (if k = j then Complex.I * freq1 i z else 0) := by
  unfold freq2
  rw [pξ,fderiv_fun_mul (df1 ..) (df1 ..)]
  simp

  change _ * pξ k (freq1 j) z + _ * pξ k (freq1 i) z = _
  rw [freq1_step,freq1_step,add_comm]
  simp only [ite_mul,zero_mul,mul_comm (freq1 _ z)]

lemma px_freq1 [Fintype I] [DecidableEq I] :
    px k (fun z => freq1 i z • (1 : Matrix I I ℂ)) z = 0 := by
  simp [px, fderiv_smul_const (df1 i z),fd1]

end

variable [Fintype I] [DecidableEq I]

section
variable (f : V n → ℝ) (z : PS n)
    (hf : DifferentiableAt ℝ (fun z : PS n => f z.1) z)
include hf

lemma px_real (k : Fin n) :
    px k (fun z => f z.1 • (1 : Matrix I I ℂ)) z = ((pd k f z.1 : ℝ):ℂ) • 1 := by
  rw [px, fderiv_smul_const hf, ContinuousLinearMap.smulRight_apply,
    fderiv_space, Complex.coe_smul]
  rfl

lemma weyl_freq (F : PS n → ℂ) (hF : DifferentiableAt ℝ F z) :
    weylProd (fun z => f z.1 • (1 : Matrix I I ℂ)) (fun z => F z • (1 : Matrix I I ℂ)) z =
      (f z.1 * F z - (2*Complex.I)⁻¹ * ∑ k, pd k f z.1 * pξ k F z) • 1 := by
  have e (k) : pξ k (fun z => F z • (1 : Matrix I I ℂ)) z = pξ k F z • 1 := by
    rw [pξ,fderiv_smul_const hF]
    rfl
  have g (k) : pξ k (fun z => f z.1 • (1 : Matrix I I ℂ)) z = 0 :=
    congrFun (pξ_space (fun x => f x • (1 : Matrix I I ℂ)) k) _
  simp only [weylProd, pbracket, g, px_real f z hf, e, zero_mul, zero_sub,
    Finset.sum_neg_distrib, Matrix.smul_mul, Matrix.one_mul]
  rw [← Complex.coe_smul (f z.1)]
  simp only [smul_smul, ← Finset.sum_smul, smul_neg, add_smul, neg_smul, sub_eq_add_neg]

end

def first (f : V n → ℝ) (i : Fin n) : MSym n I I := fun z =>
  (Complex.I * ↑(f z.1 * z.2 i : ℝ) - (1/2) * pd i f z.1) • 1

def second (f : V n → ℝ) (i j : Fin n) : MSym n I I := fun z =>
  let corr := pd i f z.1 * z.2 j + pd j f z.1 * z.2 i
  (-(↑(z.2 i * (f z.1 * z.2 j) : ℝ) : ℂ) - Complex.I * (1/2) * corr) • 1

section
variable (f : V n → ℝ) (z : PS n)
    (hf : DifferentiableAt ℝ (fun z : PS n => f z.1) z)
include hf

lemma weyl_first (i) :
    weylProd (fun z => f z.1 • (1 : Matrix I I ℂ))
      (fun z => freq1 i z • (1 : Matrix I I ℂ)) z = first f i z := by
  rw [weyl_freq f z hf _ (df1 i z), first]
  congr 1
  simp only [freq1_step, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [freq1,Complex.ofReal_mul]
  field_simp

lemma weyl_second (i j) :
    weylProd (fun z => f z.1 • (1 : Matrix I I ℂ))
      (fun z => freq2 i j z • (1 : Matrix I I ℂ)) z = second f i j z := by
  rw [weyl_freq f z hf _ (df2 i j z), second]
  congr 1
  simp only [freq2_step, mul_add,mul_ite,mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

  rw [freq2,freq1,freq1,mul_mul_mul_comm,Complex.I_mul_I]
  push_cast
  field_simp

end

variable {b : Budget} {k : ℕ}

lemma freq1_grade (i : Fin n) : UnitGrade b k 1 (freq1 i) :=
  (UnitGrade.freq i).ofReal.const_smul Complex.I

lemma freq2_grade (i j : Fin n) : UnitGrade b k 2 (freq2 i j) :=
  ((freq1_grade i).mul (freq1_grade j)).order (by norm_num)

variable [QuantAPI]

lemma double_diff (i j : Fin n) :
    Quant b 2 (198/100) (fun z => freq2 i j z • (1 : Matrix I I ℂ))
      (vdiffOp i ∘ₗ vdiffOp j) true :=
  ((Quant.vdiff (g := 198/100) i).comp₂_classic (Quant.vdiff j)
    (tensor_one (freq1_grade i)) (tensor_one (freq1_grade j))).order.congrHigh fun z _ =>
    .of_forall (by
      intro
      change weylProd (fun z => freq1 i z • _) (fun z => freq1 j z • _) z = _
      simp only [weylProd,pbracket,px_freq1,zero_mul,mul_zero,sub_self,
        Finset.sum_const_zero,smul_zero,add_zero]
      rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,freq2])

section
variable {f : Hy (V n → ℝ)} (h : UnitGrade b 1002 0 (fun z => f z.1))
include h

lemma first_diff (i : Fin n) :
    Quant b 1 (198/100) (first f i)
      (rmult (fun x => f x • (1 : Matrix I I ℂ)) ∘ₗ vdiffOp i) true := by
  have c := ((h.smul (.const (1 : Matrix I I ℂ))).order (add_zero _)).clean (by decide)
  exact ((c.quant.gain (198/100)).comp₂_classic (Quant.vdiff i)
    (c.jet.of_le (by decide)) (tensor_one (freq1_grade i))).order.congrHigh fun _ hz =>
    (h.jet.differentiableAt_of_one hz).mono fun g => weyl_first _ _ g i

lemma second_diff (i j : Fin n) :
    Quant b 2 (198/100) (second f i j)
      (rmult (fun x => f x • (1 : Matrix I I ℂ)) ∘ₗ (vdiffOp i ∘ₗ vdiffOp j)) true := by
  have c := ((h.smul (.const (1 : Matrix I I ℂ))).order (add_zero _)).clean (by decide)
  exact ((c.quant.gain (198/100)).comp₂_classic (double_diff i j)
    (c.jet.of_le (by decide)) (tensor_one (freq2_grade i j))).order.congrHigh fun _ hz =>
    (h.jet.differentiableAt_of_one hz).mono fun g => weyl_second _ _ g i j

end

lemma lower_diff {f : Hy (V n → Matrix I I ℂ)}
    (h : UnitGrade b 1002 0 (fun z => f z.1)) (i) :
    Quant b 1 (98/100) (fun z => Complex.I • z.2 i • f z.1)
      (rmult f ∘ₗ vdiffOp i) true :=
  (((h.clean (by decide)).quant.gain (98/100)).comp (Quant.vdiff i)).order.congrHigh
    fun _ _ => .of_forall (by
      intro
      rw [Matrix.mul_smul,Matrix.mul_one,mul_smul,Complex.coe_smul])

/-! ### Summing the symbols -/

section
omit [QuantAPI]
variable (w w' : WC n I) (z : PS n)

def lead : MSym n I I := ∑ i, ∑ j, second (fun x => w.c x i j) i j

def lower : MSym n I I := ∑ i, fun z => Complex.I • z.2 i • w.L z.1 i

def advection : MSym n I I := ∑ i, first (fun x => w.d x i) i

def divC (w : WC n I) (x : V n) (i : Fin n) :=
  ∑ j, pd j (fun x => w.c x j i) x

lemma advection_eval :
    advection w z =
      drift w z • 1 -
      (1/2 : ℂ) • (∑ i, pd i (fun x => w.d x i) z.1) • 1 := by
  simp only [advection, first, Finset.sum_apply, ← Finset.sum_smul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [sub_smul, mul_smul (1/2 : ℂ), Complex.coe_smul]
  rfl

lemma b_equation (u : MSym n I I) :
    advection w z + advection w z + w.L0 z.1 + u z = bRaw w u z := by
  rw [advection_eval, bRaw, temporal, WC.correctedTime,
    sub_add_sub_comm, double]
  abel

variable {M : ℝ} (h : w.Hyp M)
include h

lemma lead_eval :
    lead w z =
      -((z.2 ⬝ᵥ (w.c z.1 *ᵥ z.2)) • (1 : Matrix I I ℂ)) -
      Complex.I • (∑ i, divC w z.1 i * z.2 i) • 1 := by
  let r := ∑ i, divC w z.1 i * z.2 i
  have e : (∑ i, ∑ j, pd i (fun x => w.c x i j) z.1 * z.2 j) = r := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rfl
  have t : (∑ i, ∑ j, pd j (fun x => w.c x i j) z.1 * z.2 i) = r := by
    simp only [← Finset.sum_mul, r, divC]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun x => w.c x i j) = fun x => w.c x j i from
      funext fun x => (h.symm x).apply j.succ i.succ]
  simp only [lead, Finset.sum_apply, second, ← Finset.sum_smul, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]

  simp only [Finset.sum_add_distrib, e,t]
  rw [Complex.ofReal_add,
    show Complex.I * (1/2) * (r + r : ℂ) = Complex.I * r by ring,
    sub_smul, neg_smul, Complex.coe_smul, mul_smul, Complex.coe_smul]
  rfl

lemma a_equation (m : MSym n I I) :
    lead w z + lower w z + Complex.I • m z = aRaw w w' m z := by
  have e (i : Fin n) :
      z.2 i • w.correctedSpace w' z.1 i =
        z.2 i • w.L z.1 i -
        ((w'.d z.1 i * z.2 i) • 1 + (divC w z.1 i * z.2 i) • 1) := by
    rw [WC.correctedSpace, smul_sub, smul_smul, mul_comm (z.2 i), add_mul, add_smul]
    rfl
  rw [lead_eval w z h, lower, Finset.sum_apply, ← Finset.smul_sum,
    aRaw, spatial, drift, mul_smul, Complex.coe_smul]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul,
    smul_add, smul_sub, WC.D, dotProduct]
  abel

end

/-! ### Model blocks -/

variable {w : Hy (WC n I)} {m u : Hy (MSym n I I)}

lemma modelB (hw : SpaceGrade b 1002 w) (hu : CleanSym b 0 u) :
    Quant b 1 (198/100) (bRaw w u) (w.modelB u) true := by
  have q : Quant b 1 (198/100) (advection w)
      (∑ i, rmult (fun x => w.d x i • (1 : Matrix I I ℂ)) ∘ₗ vdiffOp i) true :=
    Quant.sum fun i _ => first_diff (hw.d i) i
  have q₀ := (hw.L0.clean (by decide)).quant
  simp only [WC.modelB, WC.velo_eq, WC.eye_eq, two_smul ℝ]
  exact (((q.add q).addLow q₀).addLow hu.quant).congrHigh
    fun _ _ => .of_forall (b_equation ..)

lemma modelA_lead (hw : SpaceGrade b 1002 w) (hm : CleanSym b 1 m) :
    Quant b 2 (198/100) (lead w + lower w + Complex.I • m) (w.modelA m) true := by
  have q : Quant b 2 (198/100) (lead w)
      (∑ i, ∑ j, rmult (fun x => w.c x i j • (1 : Matrix I I ℂ)) ∘ₗ
        (vdiffOp i ∘ₗ vdiffOp j)) true :=
    Quant.sum fun i _ => Quant.sum fun j _ => second_diff (hw.c i j) i j
  have r : Quant b 1 (98/100) (lower w)
      (∑ i, rmult (fun x => w.L x i) ∘ₗ vdiffOp i) true :=
    Quant.sum fun i _ => lower_diff (f := fun x => w.L x i) (hw.L i) i
  have s : UnitGrade b 1002 0 (fun z => w.pot z.1) :=
    hw.grade.map (.comp (.snd ..) (.snd ..))

  simp only [WC.modelA, WC.disp_eq, WC.eye_eq]
  exact (((q.addLow r).addPs (s.clean (by decide)).quant.ps).addLow
    (hm.const_smul Complex.I).quant)

lemma modelA (hw : SignBase b w) (hm : CleanSym b 1 m)
    (w' : Hy (WC n I)) :
    Quant b 2 (198/100) (aRaw w w' m) (w.modelA m) true := by
  obtain ⟨_,_,h⟩ := hw.hyp
  exact (modelA_lead hw.spaceGrade hm).congrHigh fun _ _ =>
    h.mono fun p => a_equation _ _ _ p _

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Diagonal
