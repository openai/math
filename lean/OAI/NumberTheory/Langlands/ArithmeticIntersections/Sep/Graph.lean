module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.BuildAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.PolarCompare
import OAI.NumberTheory.Langlands.AbelShear
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Polar.Central
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.SymBasic

/-!
# Rows of the recovered systems satisfy specialized graph laws

Local calibration and congruence via witness bounds. Geometric scalar
complementarity via polar comparison along nonsingular arrows.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped Ac
set_option autoImplicit false

namespace graphRay

variable {C : Ac.{0}} [Tensor C] [Rows C] {A D : Row C} (T : LMS C)


private theorem zero (h : A.Same D) (t : ℝ) :
    graphRay T h 0 t = T.sum h (shift 0 t) 0 := by
  have e : Row.Iso.shear h 0 = .refl _ :=
    Row.Iso.ext (congrArg IsoA.hom (bip.shear_zero ..))
  rw [graphRay, e, T.act_refl]

private theorem range (h : A.Same D) (f : Mor A.obj D.obj) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ graphRay T h f t ∧ graphRay T h f t ≤ shift 0 t := by
  let e := Row.Iso.shear h f
  constructor
  · rw [← T.act_zero e, ← T.sum_zero_zero h]
    exact T.act_mono _ (T.sum_mono h (le_shift _ ht) le_rfl)
  · rw [← T.act_zero e, ← T.act_shift, ← T.sum_zero_zero h, ← T.sum_shift]
    exact T.act_mono _ (T.sum_mono h le_rfl (le_shift _ ht))

open Polar.Regular in
private theorem toll_gap (h : A.Same D) (f : Mor A.obj D.obj) {t : ℝ} (ht : 0 ≤ t) :
    h.sum.dim * gap (graphRay T h f t) (graphRay T h 0 t) =
      toll T (graphRay T h f t) (rightFork h) := by
  let e := Row.Iso.sumComm h
  have l := T.act_mono e (range T h f ht).1
  have u := T.act_mono e (range T h f ht).2
  rw [T.act_shift, T.act_zero, ← T.sum_zero_zero h.symm, ← T.sum_shift] at u
  rw [T.act_zero, ← T.sum_zero_zero h.symm] at l
  rw [← T.gap_act e, gap_eq, zero, T.act_sumComm, wide_fork T h.symm l u,
    mul_sub, e.dim_eq, T.rk_sum, T.rk_sum, T.rk_zero, mul_zero, zero_add, add_sub_cancel_right]
  rfl

open Polar.Regular in
private theorem complete (f : Mor A.obj A.obj) {t : ℝ} (ht : 0 ≤ t)
    (h : toll T (graphRay T .rfl (aid A.obj) t) (rightFork .rfl) ≤
      toll T (graphRay T .rfl f t) (rightFork .rfl)) :
    graphRay T .rfl f t ⊔ graphRay T .rfl 0 t = shift 0 t := by
  apply eq_of_le_of_rk_ge (sup_le (range T .rfl f ht).2 (range T .rfl 0 ht).2)
  rw [← toll_gap T _ _ ht, ← toll_gap T _ _ ht,
    mul_le_mul_iff_right₀ (Row.Same.refl A).sum.dim_pos,
    gap_eq (graphRay T .rfl f t)] at h
  have g₁ : 2 * gap (graphRay T .rfl (aid A.obj) t) (graphRay T .rfl 0 t) = t := by
    rw [zero, graphRay, T.gap_shear, gap_eq, sup_of_le_left (le_shift _ ht)]
    simp [rk_shift]
  have g₂ : 2 * rk (graphRay T .rfl (0 : Mor A.obj A.obj) t) = t := by
    rw [zero]
    apply mul_left_cancel₀ A.dim_ne_zero
    rw [← mul_assoc, mul_two, ← Row.dim_sum (.refl A), T.rk_sum]
    simp [rk_shift]
  rw [rk_shift, T.mass, T.rk_zero]
  linarith

end graphRay

variable {F B : Type} [Field F] {s : Assay F B} {p : B → ℕ+}
variable {U : Ultrafilter ℕ+}

namespace Panel

private def regular (s : Assay F B) (U : Ultrafilter ℕ+) : Polar.Regular s.C where
  ok A := s.Regular (A := A) (D := A) U
  sum h _ _ hf hg := hf.map hg h h
  mul hf hg := hf.tensor hg

private theorem scalar_regular {f : Mor (tUnit s.C) (tUnit s.C)}
    (ne : ∀ᶠ K in U, s.ev f K ≠ 0) :
    s.Regular (A := 1) (D := 1) U f where
  same := .rfl
  dim_eq := rfl
  eventually := by
    classical
    change ∀ᶠ K in U, ∃ M : Matrix (s.I (tUnit s.C) K) (s.I (tUnit s.C) K) F,
      M * s.ev f K = 1 ∧ s.ev f K * M = 1
    filter_upwards [ne] with K nz
    let := s.oneI K
    have e : s.ev f K default default ≠ 0 := by
      intro h
      exact nz (Matrix.ext fun i j => by rw [Unique.eq_default i, Unique.eq_default j, h]; rfl)
    refine ⟨Matrix.of (fun _ _ => (s.ev f K default default)⁻¹), ?_, ?_⟩ <;>
      ext i j <;>
      rw [Unique.eq_default i, Unique.eq_default j] <;>
      simp [Matrix.mul_apply,e]

variable (P : Panel s p) (R : P.sym.volume.Realization) {A D : Row s.C}

private theorem complete
    (rep : Polar.Repaired P.sym.volume (fun x => toll R.S (R.point x)))
    (triv : P.sheet.Trivial)
    (f : Mor A.obj A.obj) (hf : s.Regular P.sheet.U f)
    {t : ℝ} (ht : 0 ≤ t) :
    graphRay R.S .rfl f t ⊔ graphRay R.S .rfl 0 t = shift 0 t := by
  let m := regular s P.sheet.U
  have hm : m.Mono P.sym.volume :=
    fun _ _ π _ _ h w e => P.sym.regular_proj triv w π.proj π.proj h e.symm
  let H := s.charts p
  have h := m.shear hm rep (H.shift (H.origin A) t) f hf Assay.Regular.aid
  exact graphRay.complete _ _ ht (by simpa only [graphRay,H,R.act,R.sum,R.shift,R.origin] using h)

private theorem agree (h : A.Same D) (f g : Mor A.obj D.obj) (t : ℝ)
    (bound : ∀ᶠ K in P.sheet.U, ∀ i j, s.ev (f-g) K i j ≠ 0 →
      P.sheet.log K (s.ev (f-g) K i j) + t ≤ 0) :
    graphRay R.S h f t = graphRay R.S h g t := by
  let H := s.charts p
  have w : P.sym.volume.W (H.shift (H.origin A) t) (f-g) (H.shift (H.origin D) 0) :=
    P.sheet.witness_base h _ _ _ fun _ he =>
      bound.mono fun _ hx i j ne => (hx i j ne).trans (le_add_of_nonneg_right he.le)
  have carries := R.witness h w
  rw [R.shift,R.shift,shift_zero,R.origin,R.origin] at carries
  have eq : Row.Iso.shear h f = (Row.Iso.shear h (f-g)).trans (Row.Iso.shear h g) := by
    have e := bip.shear_add (f-g) g
    rw [sub_add_cancel] at e
    exact Row.Iso.ext (congrArg IsoA.hom e)
  unfold Charts.Volume.Carries at carries
  rw [graphRay, eq, R.S.act_trans, carries]
  rfl

end Panel
variable [NumberField F] {v : FinPlace F}

/-- Graph laws for all decks given polar-repaired realizations. -/
public theorem Deck.rawGraphs (D : Deck s p U v)
    (R : ∀ i, (D.panel i).sym.volume.Realization)
    (rep : ∀ i, Polar.Repaired (D.panel i).sym.volume
      (fun x => toll (R i).S ((R i).point x))) :
    RawGraphs s U v (fun i => (R i).S) where
  congr h f g eq n t := by
    apply Panel.agree
    rw [D.filter]
    filter_upwards [eq] with K e
    rw [s.ev_sub, e, sub_self]
    exact fun _ _ hx => (hx rfl).elim
  local_eq h f t _ bound n := by
    apply Panel.agree
    rw [D.filter, sub_zero]
    filter_upwards [bound] with K hk i j ne
    rw [Sheet.log, D.local_scale, D.local_abs]
    have b := Real.log_le_log ((v.toPlace.abv.pos_iff).mpr ne) (hk i j)
    rw [Real.log_exp] at b
    have k : 0 < (K.val : ℝ) := by positivity
    have a := mul_le_mul_of_nonneg_left b (div_pos (Step.rate_pos n) k).le
    apply (add_le_add_left a _).trans
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ k.ne', mul_neg, neg_add_cancel]
  complementary f ne n t ht := by
    refine Panel.complete (A := 1) _ _ (rep _) (D.trivial n) f ?_ ht
    rw [D.filter]
    exact Panel.scalar_regular ne

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
