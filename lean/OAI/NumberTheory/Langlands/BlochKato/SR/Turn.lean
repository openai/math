module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Tint

/-!
# A uniform turn

Atlas template for going from (s−a,r+1) to (s,r), around any
limiting value of exp(−a), by looking at a fixed narrow window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Turn

open Probability.Langlands

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius ComplexOrder
open Ink _root_.Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma scale_inv {r : ℝ} (hr : r ≠ 0) (A : Mat ι) :
    (r • A)⁻¹ = r⁻¹ • A⁻¹ := by
  have e : (r • (1 : Mat ι))⁻¹ = r⁻¹ • 1 := by
    apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.one_mul, inv_smul_smul₀ hr]
  rw [show r • A = (r • (1 : Mat ι)) * A by rw [Matrix.smul_mul, Matrix.one_mul],
    Matrix.mul_inv_rev, e, Matrix.mul_smul, Matrix.mul_one]

def start (k : ℝ) : Mat (PairIx ι) :=
  fromBlocks (k • 1) 0 0 (Real.exp 1 • 1)

def counter (k : ℝ) : Mat (PairIx ι) :=
  fromBlocks 1 0 0 (k • Real.exp (-1) • 1)

abbrev Ix (ι : Type) := (ℝ × ℝ) × Hue ι
def center (k : ℝ) : Ix ι := ((k,0), (0,1))
def A (x : Ix ι) := tint x.1.2 x.2
def key (x : Ix ι) := A x * counter x.1.1 * (A x)ᴴ

def heated (x : Ix ι) : Mat (PairIx ι) :=
  start x.1.1 + (Real.exp 1 - x.1.1) • ((A x)ᴴ * (key x)⁻¹ * A x)

def Q (x : Ix ι) : MainCov ι := (point (heated x))⁻¹

omit [Fintype ι] in
lemma ac (k) : A (center k : Ix ι) = fromCols 1 0 := by
  simp [A, center, tint]

lemma kc (k) : key (center k : Ix ι) = 1 := by
  simp [key, ac, counter, fromCols_mul_fromBlocks,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]

lemma hc (k) : heated (center k : Ix ι) = Real.exp 1 • 1 := by
  rw [heated, ac, kc, start, conjTranspose_fromCols_eq_fromRows_conjTranspose]
  conv_rhs => rw [← fromBlocks_one (l := ι) (m := ι)]
  rw [inv_one, Matrix.mul_one, fromRows_mul_fromCols, fromBlocks_smul, fromBlocks_smul,
    fromBlocks_add]
  simp [← add_smul]

lemma pd (k) : (heated (center k : Ix ι)).PosDef := by
  rw [hc]
  exact PosDef.one.smul (Real.exp_pos _)

lemma qsmall (k) : (1 - (Q (center k : Ix ι)).val).PosDef := by
  rw [Q, Cov.Point.val_inv, point_val (pd k), hc, scale_inv (Real.exp_pos _).ne',
    inv_one, ← Real.exp_neg]
  simpa only [sub_smul, one_smul] using (PosDef.one (R := ℂ) (n := PairIx ι)).smul
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0)))

lemma smooth (k) : InkAt (center k : Ix ι) Q := by
  let x : Ix ι := center k
  have sk : Cg x (fun y => y.1.1) := contDiffAt_id.fst.fst
  have st : Cg x (fun y => (start y.1.1 : Mat (PairIx ι))) :=
    block (sk.smul contDiffAt_const) contDiffAt_const contDiffAt_const contDiffAt_const
  have co : Cg x (fun y => (counter y.1.1 : Mat (PairIx ι))) :=
    block contDiffAt_const contDiffAt_const contDiffAt_const (sk.smul contDiffAt_const)
  have a : Cg x A := tint_smooth contDiffAt_id.fst.snd contDiffAt_id.snd
  have b : Cg x key := mm (mm a co) (ct a)
  have j := Ink.inv b (by rw [kc]; exact isUnit_one)
  have h : Cg x heated :=
    st.add ((contDiffAt_const.sub sk).smul (mm (mm (ct a) j) a))
  exact Ink.inv (point_smooth h (pd k)) (Cov.Point.isUnit _)

lemma start_rect (a) :
    start (Real.exp (-a)) = (rect (-a) 1 : MainCov ι).val⁻¹ := by
  rw [← Cov.Point.val_inv, rect_split, Cov.inv_prod, Cov.inv_scale, Cov.inv_scale]
  simp only [Cov.inv_one_point, Cov.Point.val_prod, Cov.val_scale, Cov.Point.val_one, start]
  ring_nf

lemma counter_rect (a) :
    counter (Real.exp (-a)) = Real.exp (-a) • (rect (-a) 1 : MainCov ι).val := by
  rw [rect_split, Cov.Point.val_prod, Cov.val_scale, Cov.val_scale, Cov.Point.val_one,
    fromBlocks_smul, smul_smul, ← Real.exp_add,
    show -a + 2*(- -a / 2) = 0 by ring, show (2 : ℝ)*(-1/2) = -1 by norm_num]
  simp [counter]

lemma called (a) {x : Ix ι} (hk : x.1.1 = Real.exp (-a)) (hb : x.1.2 ≠ 0) :
    Q x = Cov.hot (rect (-a) 1) (A x) ((1+a)/2) := by
  let P := Cov.hot (rect (-a) 1) (A x) ((1+a)/2)
  have hp : heated x = P⁻¹.val := by
    rw [heated, key, hk, start_rect, counter_rect, Matrix.mul_smul, Matrix.smul_mul,
      scale_inv (Real.exp_pos _).ne', Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, Cov.Point.val_inv, Cov.hot_formula _ (A x) (rank_tint hb _)]
    rw [sub_mul, mul_inv_cancel₀ (Real.exp_pos _).ne', ← Real.exp_neg,
      ← Real.exp_add, show 1+ - -a = 2*((1+a)/2) by ring]
  have hp' : point (heated x) = P⁻¹ := by
    rw [hp]
    exact Cov.Point.ext (point_val P⁻¹.posDef)
  rw [Q, hp', inv_inv]

lemma call (R : Spectrum ι) (s r a u) (z : R.Time) :
    R.heated (rect (s-a) (r+1)) s r ((1+a)/2) (R.shift u * z) =
      Q ((Real.exp (-a), vol (s-r+u)), R.hue z) := by
  rw [called a rfl (vol_pos _).ne', sub_eq_add_neg s a, rect_add, heated_frame]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.SR.Turn
