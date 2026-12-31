module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HB

/-!
# Scales for TP quantitative palettes

Large, logarithmic and small fee scales in the QP subring of HR and in
all hyper frames via a monotone ring homomorphism.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Filter

def qpRing : Subring HR where
  carrier := {x | QP x}
  zero_mem' := qp_zero
  one_mem' := qp_one
  add_mem' := QP.add
  mul_mem' := QP.mul
  neg_mem' := QP.neg

/-- QP scalar widths. -/
abbrev QB := ↥qpRing

namespace QB

def N : QB := ⟨Scale.N, qp_N⟩

lemma log_qp : QP Scale.N.log := by growth [huge_N]

def L : QB := ⟨Scale.N.log, log_qp⟩

lemma inv_qp : QP Scale.N⁻¹ := by growth [huge_N]

def invN : QB := ⟨Scale.N⁻¹, inv_qp⟩

lemma cube_qp : QP (-(Scale.N.log ^ 3)).exp := by growth [huge_N]

/-- Fee of order exp(-log^3 N). -/
def cubeFee : QB := ⟨_, cube_qp⟩

/-- Wide rate. -/
def wide : QB := N ^ 12 * L ^ 50

def std (c : ℝ) : QB := ⟨uf.std c, qp_std c⟩

@[simp] lemma val_N : (N : HR) = Scale.N := rfl

lemma N_pos : 0 < N := by
  change 0 < Scale.N
  growth [huge_N]

@[simp] lemma val_L : (L : HR) = Scale.N.log := rfl

lemma L_pos : 0 < L := by
  change 0 < Scale.N.log
  growth [huge_N]

@[simp] lemma val_invN : (invN : HR) = Scale.N⁻¹ := rfl

lemma invN_pos : 0 < invN := by
  change 0 < Scale.N⁻¹
  growth [huge_N]

@[simp] lemma val_cubeFee : (cubeFee : HR) = (-(Scale.N.log ^ 3)).exp := rfl

lemma cubeFee_pos : 0 < cubeFee := by
  change 0 < (-(Scale.N.log ^ 3)).exp
  growth [huge_N]

@[simp] lemma val_wide : (wide : HR) = Scale.N ^ 12 * Scale.N.log ^ 50 := rfl

lemma wide_pos : 0 < wide := by
  change 0 < Scale.N ^ 12 * Scale.N.log ^ 50
  growth [huge_N]

lemma N_ge_one : 1 ≤ N := by
  change 1 ≤ Scale.N
  growth [huge_N]

lemma L_ge_one : 1 ≤ L := by
  change 1 ≤ Scale.N.log
  growth [huge_N]

lemma N_mul_invN : N * invN = 1 :=
  Subtype.ext (mul_inv_cancel₀ (show Scale.N ≠ 0 from
    (show 0 < Scale.N from N_pos).ne'))

end QB

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

variable {I : ℕ → Type}

namespace HB

private lemma qp_rep (x : QB) : QP' x.val.rep := by
  rw [QP', x.val.cls_rep]
  exact x.2

private def ofAux (x : QB) : HB I := HB.mk _ (RowQP.uniform (qp_rep x))

private lemma aux_draw_rep (x : QB) :
    Draw (ofAux (I := I) x) (fun n _ => x.val.rep n) := rfl

private lemma aux_draw (x : QB) (f : ℕ → ℝ) (h : x.val = uf.cls f) :
    Draw (ofAux (I := I) x) (fun n _ => f n) :=
  (aux_draw_rep x).iff.mpr
    ((uf.cls_eq.mp (x.val.cls_rep.trans h)).mono fun _ hn _ => hn)

private lemma aux_ext (x : QB) {y : HB I} {f : ℕ → ℝ}
    (hy : Draw y (fun n _ => f n)) (h : x.val = uf.cls f) : ofAux x = y :=
  ((aux_draw x f h).eq hy).mpr (.of_forall fun _ _ => rfl)

/-- Diagonal scalars. -/
@[no_expose] def ofQB : QB →+* HB I where
  toFun := ofAux
  map_zero' := aux_ext _ draw_zero rfl
  map_one' := aux_ext _ draw_one rfl
  map_add' x y := aux_ext _ (f := fun n => x.val.rep n + y.val.rep n)
    ((aux_draw_rep x).add (aux_draw_rep y))
    (show x.val + y.val = _ from congrArg₂ (· + ·) x.val.eq_cls_rep y.val.eq_cls_rep)
  map_mul' x y := aux_ext _ (f := fun n => x.val.rep n * y.val.rep n)
    ((aux_draw_rep x).mul (aux_draw_rep y))
    (show x.val * y.val = _ from congrArg₂ (· * ·) x.val.eq_cls_rep y.val.eq_cls_rep)

lemma draw_ofQB (x : QB) (f : ℕ → ℝ) (h : x.val = uf.cls f) :
    Draw (ofQB (I := I) x) (fun n _ => f n) := aux_draw x f h

lemma ofQB_mono : Monotone (ofQB (I := I)) := by
  intro x y h
  rw [(draw_ofQB x _ x.val.eq_cls_rep).le (draw_ofQB y _ y.val.eq_cls_rep)]
  change x.val ≤ y.val at h
  rw [x.val.eq_cls_rep, y.val.eq_cls_rep] at h
  exact ((uf.cls_le ..).mp h).mono fun _ hn _ => hn

lemma ofQB_nonneg {x : QB} (h : 0 ≤ x) : 0 ≤ ofQB (I := I) x :=
  (map_zero ofQB).ge.trans (ofQB_mono h)

lemma ofQB_std (c : ℝ) : ofQB (QB.std c) = const I c :=
  aux_ext (QB.std c) (draw_const c) rfl

def natScale : HB I := ofQB QB.N

lemma natScale_nonneg : 0 ≤ (natScale : HB I) :=
  ofQB_nonneg QB.N_pos.le

lemma draw_natScale : Draw (natScale : HB I)
    (fun n _ => (n : ℝ)) :=
  draw_ofQB _ _ rfl

def logScale : HB I := ofQB QB.L

lemma logScale_nonneg : 0 ≤ (logScale : HB I) :=
  ofQB_nonneg QB.L_pos.le

lemma draw_logScale : Draw (logScale : HB I)
    (fun n _ => Real.log (n : ℝ)) :=
  draw_ofQB _ _ rfl

def invScale : HB I := ofQB QB.invN

lemma invScale_nonneg : 0 ≤ (invScale : HB I) :=
  ofQB_nonneg QB.invN_pos.le

lemma draw_invScale : Draw (invScale : HB I)
    (fun n _ => (n : ℝ)⁻¹) :=
  draw_ofQB _ _ rfl

def cubeFee : HB I := ofQB QB.cubeFee

lemma cubeFee_nonneg : 0 ≤ (cubeFee : HB I) :=
  ofQB_nonneg QB.cubeFee_pos.le

lemma draw_cubeFee : Draw (cubeFee : HB I)
    (fun n _ => Real.exp (-(Real.log n ^ 3))) :=
  draw_ofQB _ _ rfl

def wide : HB I := ofQB QB.wide

lemma wide_nonneg : 0 ≤ (wide : HB I) :=
  ofQB_nonneg QB.wide_pos.le

lemma draw_wide : Draw (wide : HB I)
    (fun n _ => (n : ℝ) ^ 12 * Real.log n ^ 50) :=
  draw_ofQB _ _ rfl

lemma natScale_ge_one : 1 ≤ (natScale : HB I) :=
  (map_one ofQB).ge.trans (ofQB_mono QB.N_ge_one)

lemma logScale_ge_one : 1 ≤ (logScale : HB I) :=
  (map_one ofQB).ge.trans (ofQB_mono QB.L_ge_one)

lemma natScale_mul_invScale : (natScale : HB I) * invScale = 1 := by
  rw [natScale, invScale, ← map_mul, QB.N_mul_invN, map_one]

lemma wide_eq : (wide : HB I) = natScale ^ 12 * logScale ^ 50 := by
  rw [wide, natScale, logScale, QB.wide, map_mul, map_pow, map_pow]

end HB

namespace Slices

open HB

@[scoped ultra_rule] lemma reel_natScale :
    (natScale : HB I) = reel draw_natScale := rfl

@[scoped ultra_rule] lemma reel_logScale :
    (logScale : HB I) = reel draw_logScale := rfl

@[scoped ultra_rule] lemma reel_invScale :
    (invScale : HB I) = reel draw_invScale := rfl

@[scoped ultra_rule] lemma reel_cubeFee :
    (cubeFee : HB I) = reel draw_cubeFee := rfl

@[scoped ultra_rule] lemma reel_wide :
    (wide : HB I) = reel draw_wide := rfl

end Slices

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
