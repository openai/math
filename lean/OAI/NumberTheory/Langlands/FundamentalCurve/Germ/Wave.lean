module

public import OAI.NumberTheory.Langlands.LProfile.Coord
import OAI.NumberTheory.Langlands.Matrix.Frobenius
import OAI.NumberTheory.Langlands.ModeIrred

/-!
# The interval waves (fc:alignment:wave)

Using the concrete model `TimeMode.alg` (normalized real trace).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ
open _root_.MeasureTheory TimeGroup Filter Topology
open scoped Analysis.Langlands.Frobenius ENNReal
variable {G : Type} [Group G] [TopologicalSpace G]
open Set

/-- Open interval of length at least 1. -/
structure Band where
  l : ℝ
  r : ℝ
  long : 1 ≤ r - l

def Band.len (I : Band) : ℝ := I.r - I.l

lemma Band.pos (I : Band) : 0 < I.len := zero_lt_one.trans_le I.long

variable (p : TimeMode G)

/-- Interval wave parameters; `b` the amplitude, `c` in the real algebra. -/
structure Wave where
  I : Band
  b : ℝ
  c : p.Mat
  mem : c ∈ p.alg
  adj : 2 * (‖c‖ / √(p.dim : ℝ)) ≤ b

variable {p}

/-- A sum of waves, including presentation. -/
def Train (p : TimeMode G) := List (Wave p)

namespace Wave

open Analysis.Langlands

variable (w : Wave p)

def delta : ℝ := w.b / √(w.I.len)

lemma b_nn : 0 ≤ w.b := le_trans (by positivity) w.adj

lemma delta_nn : 0 ≤ w.delta := div_nonneg w.b_nn (Real.sqrt_nonneg _)

def cross (z : TimeGroup G) : ℝ := (p.ρ z * star w.c).trace.re / p.dim

def body (z : TimeGroup G) : ℝ :=
  (√(scale z))⁻¹ * (w.I.len⁻¹ * (w.b + w.cross z))

def slab : Set (TimeGroup G) := {z | z.1.toAdd ∈ Ioo w.I.l w.I.r}

def closedSlab : Set (TimeGroup G) := {z | z.1.toAdd ∈ Icc w.I.l w.I.r}

lemma isOpen : IsOpen w.slab := isOpen_Ioo.preimage (by fun_prop)
lemma isClosed : IsClosed w.closedSlab := isClosed_Icc.preimage (by fun_prop)

lemma continuous : Continuous w.body := by
  have := p.continuous_ρ
  have h : Continuous w.cross := by unfold cross; fun_prop
  exact (continuous_scale.sqrt.inv₀ (fun z => (Real.sqrt_pos.mpr (scale_pos z)).ne')).mul
    (continuous_const.mul (continuous_const.add h))

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius in
lemma abs_cross (z : TimeGroup G) : |w.cross z| ≤ w.b / 2 := by
  have hd : 0 < (p.dim : ℝ) := by exact_mod_cast p.dim_pos
  have he := norm_inner_le_norm (𝕜 := ℂ) w.c (p.ρ z)
  rw [Matrix.frobenius_inner_eq_trace, p.norm_ρ] at he
  rw [cross, abs_div, abs_of_pos hd]
  apply le_trans (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans he) hd.le)
  rw [show ‖w.c‖ * √(p.dim : ℝ) / p.dim = ‖w.c‖ / √(p.dim : ℝ) by
    field_simp; rw [Real.sq_sqrt hd.le]]
  linarith [w.adj]

lemma nonneg (z) : 0 ≤ w.body z := by
  have : 0 ≤ w.b + w.cross z := by linarith [(abs_le.mp (w.abs_cross z)).1, w.b_nn]
  have := w.I.pos
  unfold body; positivity

/-- The reversed interval and wave parameters. -/
def rev : Wave p where
  I := ⟨-w.I.r, -w.I.l, by linarith [w.I.long]⟩
  b := w.b
  c := star w.c
  mem := star_mem w.mem
  adj := by simpa using w.adj

lemma rev_len : w.rev.I.len = w.I.len := by simp [Band.len, rev, sub_eq_add_neg, add_comm]

lemma delta_rev : w.rev.delta = w.delta := by rw [delta, delta, rev_len]; rfl

lemma cross_rev (z : TimeGroup G) : w.rev.cross z = w.cross z⁻¹ := by
  unfold cross rev
  simp only [star_star, p.ρ_inv]
  rw [← star_mul, Matrix.trace_mul_comm (p.ρ z)]
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp

lemma compact [CompactSpace G] : IsCompact w.closedSlab := by
  have e : w.closedSlab = (Multiplicative.toAdd ⁻¹' Icc w.I.l w.I.r) ×ˢ univ := by
    ext; simp [closedSlab]
  rw [e]
  exact IsCompact.prod (show IsCompact (Icc w.I.l w.I.r) from isCompact_Icc) isCompact_univ

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

def patch (w : Wave p) (S : Set (TimeGroup G)) (hs : MeasurableSet S) (hc : S ⊆ w.closedSlab) :
    Profile G where
  toFun z := S.indicator (fun _ => (1 : ℝ)) z * w.body z
  isSignal := (IsSignal.indicator_const 1 hs
    (w.compact.of_isClosed_subset isClosed_closure (closure_minimal hc w.isClosed))).mul_continuous
    w.continuous
  nonneg z := mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) z) (w.nonneg z)

def piece (w : Wave p) : Profile G :=
  w.patch w.slab w.isOpen.measurableSet (fun _ h => Ioo_subset_Icc_self h)

/-- The lsc profile of the interval wave. -/
def val (w : Wave p) : LProfile G :=
  .ofProfile w.piece (LProfile.lower_mul (indicator_nonneg fun _ _ => zero_le_one) w.nonneg
    (w.isOpen.lowerSemicontinuous_indicator zero_le_one) w.continuous.lowerSemicontinuous)

/-- Wave formula for the signal (sqrt-scale times profile). -/
lemma signal (z : TimeGroup G) :
    w.val.signal z = if z.1.toAdd ∈ Ioo w.I.l w.I.r then w.I.len⁻¹ * (w.b + w.cross z) else 0 := by
  simp only [LProfile.signal, val, piece, LProfile.ofProfile_apply, patch,
    indicator_apply, slab, mem_ofPred_eq, body]
  split
  · rw [one_mul, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (scale_pos z)).ne']
  · simp

set_option backward.isDefEq.respectTransparency.types false in
lemma val_rev : w.rev.val = w.val.rev := by
  ext z
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr (scale_pos z)).ne'
  change w.rev.val.signal z = w.val.rev.signal z
  rw [LProfile.signal_rev, signal, signal, rev_len, cross_rev]
  simp [rev, and_comm, neg_lt, lt_neg]

end Wave

namespace Train

def nil : Train p := []
def cons (w : Wave p) (u : Train p) : Train p := w :: u

@[elab_as_elim]
lemma induction {motive : Train p → Prop} (u : Train p) (nil : motive nil)
    (cons : ∀ w v, motive v → motive (cons w v)) : motive u :=
  List.rec (motive := motive) nil cons u

def delta (u : Train p) : ℝ := (List.map Wave.delta u).sum

def rev (u : Train p) : Train p := List.map Wave.rev u

variable (w : Wave p) (u : Train p)

@[simp] lemma delta_nil : (nil : Train p).delta = 0 := rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma delta_cons : (cons w u).delta = w.delta + u.delta := by
  simp [delta, cons]

lemma delta_nn : 0 ≤ u.delta := by
  induction u using Train.induction with
  | nil => simp
  | cons w u ih => rw [delta_cons]; exact add_nonneg w.delta_nn ih

set_option backward.isDefEq.respectTransparency.types false in
lemma delta_rev : u.rev.delta = u.delta := by simp [delta, rev, Function.comp_def, Wave.delta_rev]

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Sum of interval waves. -/
def val (u : Train p) : LProfile G := (List.map Wave.val u).sum

@[simp] lemma val_nil : (nil : Train p).val = 0 := rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma val_cons : (cons w u).val = w.val + u.val := by simp [val, cons]

lemma val_rev : u.rev.val = u.val.rev := by
  induction u using Train.induction with
  | nil => exact LProfile.rev_zero.symm
  | cons w u ih =>
    rw [show (cons w u).rev = cons w.rev u.rev from rfl, val_cons, ih,
      w.val_rev, val_cons, LProfile.rev_add]

end Train

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ
