module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail.Port
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev

/-!
# Escape tail: piecewise coefficients

Commutator calculus for patch multipliers given by low-regularity
matrix fields on each side. These will model the transfer of the
order-zero discontinuous part of the PDE.

* `Layer.shear`, `Layer.impulse`: rectangular commutator and
  expansion when multiplied by the time derivative; on one side.
  Use the product estimate (`Slice.product`) with limited estimates
  on the right factor. The reversed product is exact since one
  factor depends only on position.
* `Ladder.shear`, `Ladder.impulse`: two sides together, with
  a crossing correction at the jump. Here we specialize the scalar
  symbol to the patch test `probe`.
* `Material.transport`: transfers of matrix multipliers through
  the chart cutoff are precisely two-sided multipliers.
* `skew_shear`: for the skew term (composite of rectangular
  operators minus adjoint) can still compute the transfer and
  see a gain in the commutator.

This finishes the operator calculations for understanding the
PDE pairing up to negligible terms. We are left with a witness to
`to_deck`, a single-patch, single-halo failure of positivity
in a canonical form with explicit symbol data:

* `Deck.hub` encodes a residual (the leading, undifferentiated
  equation): sum of a smooth-symbol operator and a two-sided multiplier.
* `Deck.strike` encodes the quantity we want to be positive:
  a smooth-symbol operator plus several terms each a product
  of a two-sided multiplier and a scalar smooth-symbol operator;
  and one term with a bridge, involving the jump of the coefficient.
* `load`: explicit Deck in terms of our patch, PDE and test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix RM.Matcalc

open RM Micro Ultra
open Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open MeasureTheory

variable {I J : Type}

/-! ## Matrix multiplication -/

abbrev Pot (I J : Type) := V 4 → Matrix J I ℂ

def paint (g : Pot I J) : TM I J := torMatrixOp g

lemma paint_left (g : Pot I J) : paint g = torLeft (fun z => g z.1) :=
  (torLeft_position g).symm

lemma paint_add (g h : Pot I J) : paint (g+h) = paint g + paint h := by
  rw [paint_left, paint_left, paint_left]
  exact left_add _ _

lemma paint_sub (g h : Pot I J) : paint (g-h) = paint g - paint h := by
  rw [paint_left, paint_left, paint_left]
  exact left_sub _ _

lemma paint_dag [LocalSobAPI] (g : Pot I J) : (paint g)† = paint (fun x => (g x)ᴴ) :=
  dag_torMatrixOp g

def watch (x : V 4) := decide (0 ≤ bar 3 x)

def blend (g : Bool → Pot I J) : Pot I J := fun x => g (watch x) x

def bands (g : Bool → Pot I J) := paint (blend g)

def diffSide (g : Bool → Pot I J) := g false - g true

def delta (g : Bool → Pot I J) := paint (diffSide g)

lemma blend_eq (g : Bool → Pot I J) :
    blend g = g true + fun x => negHalf x • diffSide g x := by
  funext x
  rcases lt_or_ge (bar 3 x) 0 with h|h
  · simp [negHalf, h, diffSide, blend, watch, not_le.mpr h]
  · simp [negHalf, not_lt.mpr h, blend, watch, h]

variable [Fintype I] [Fintype J]

structure Film (g : Pot I J) : Prop where
  per : TPer g
  mem : MemLp g ⊤ tvol

namespace Film
variable {g h : Pot I J} {f : V 4 → ℝ}

lemma add (hg : Film g) (hh : Film h) : Film (g+h) :=
  ⟨fun x p => congrArg₂ (· + ·) (hg.per x p) (hh.per x p), hg.mem.add hh.mem⟩

lemma sub (hg : Film g) (hh : Film h) : Film (g-h) :=
  ⟨fun x p => congrArg₂ (· - ·) (hg.per x p) (hh.per x p), hg.mem.sub hh.mem⟩

lemma smul (hg : Film g) (hf : Screen f) : Film (fun x => f x • g x) :=
  ⟨fun x p => congrArg₂ (· • ·) (hf.per x p) (hg.per x p), hf.mem.smul (r := ⊤) hg.mem⟩

lemma blended [LocalSobAPI] [LocalGeoAPI] {g : Bool → Pot I J} (h : ∀ i, Film (g i)) :
    Film (blend g) := by
  rw [blend_eq]
  exact (h true).add (((h false).sub (h true)).smul curtain_half.toScreen)

variable [LocalSobAPI]

lemma left (hg : Film g) (hf : Screen f) :
    view f ⊚ paint g = paint (fun x => f x • g x) := by
  rw [paint_left, paint_left]
  exact hf.left (fun _ => hg.per) (fun _ => hg.mem)

lemma right (hg : Film g) (hf : Screen f) :
    paint g ⊚ view f = paint (fun x => f x • g x) := by
  rw [paint_left (fun x => _ • g x)]
  exact hf.right hg.per hg.mem

lemma comm (hg : Film g) (hf : Screen f) : paint g ⊚ view f = view f ⊚ paint g :=
  (hg.right hf).trans (hg.left hf).symm

lemma bands_eq [LocalGeoAPI] {g : Bool → Pot I J} (h : Film (diffSide g)) :
    bands g = paint (g true) + shutter ⊚ delta g := by
  rw [bands, blend_eq, paint_add, ← h.left curtain_half.toScreen]
  rfl

end Film

/-! ## Regularity on a side -/

variable {k : ℕ}

private lemma maps_paint {g : Pot I J} (hp : TPer g) (hc : ContDiff ℝ k g)
    (s : ℝ) (hk : |s| + 4 < k) :
    MMaps (torTemp (s+0)) (torTemp s) (paint g) := by
  have h1 : (1 : ℕ) ≤ k := by
    exact_mod_cast (by linarith [abs_nonneg s] : (1 : ℝ) ≤ k)
  obtain ⟨C, hC⟩ := hp.exists_jnorm hc
  have hs : Slice Budget.base 0 k (fun z => g z.1) := by
    refine ⟨.of_forall ((hc.of_le (by exact_mod_cast h1)).comp contDiff_fst),
      .of_forall (fun _ => hp), fun x p => ?_⟩
    simp only [Real.rpow_zero]
    exact ⟨.of_forall hc.contDiffAt,
      .trans (.of_le (.of_forall (jnorm_nonneg ..)) (.of_forall (hC _))) (.const _)⟩
  rw [paint_left]
  obtain ⟨_, h⟩ := (hs.omb s hk).maps.exists_point
  exact h

section

variable [Request] [Design] [Scene]

/-- Smooth, derivatives controlled to finite order. -/
structure Layer (k : ℕ) (g : Hy (Pot I J)) : Prop where
  per : Ev (TPer g)
  cd (l : ℕ) : Ev (ContDiff ℝ l g)
  jet (x : Hy (V 4)) : JetAt coarse k 1 g x

namespace Layer
open SmoothBranching.Extensions

variable {g h : Hy (Pot I J)}

lemma cd₁ (hg : Layer k g) : Ev (ContDiff ℝ 1 g) := by simpa using hg.cd 1

lemma of_le (hg : Layer k g) {j} (hj : j ≤ k) : Layer j g :=
  ⟨hg.per, hg.cd, fun x => (hg.jet x).of_le (.of_forall hj)⟩

lemma film (hg : Layer k g) : Ev (Film g) := by
  filter_upwards [hg.per, hg.cd₁] with _ hp hc
  exact ⟨hp, memLp_tvol hc.continuous _⟩

lemma slice (hg : Layer k g) : Slice coarse 0 k (fun z => g z.1) :=
  ⟨hg.cd₁.mono fun hc => hc.comp contDiff_fst,
    hg.per.mono fun hp _ => hp, fun x _ => by simpa only [Real.rpow_zero] using hg.jet x⟩

lemma sub (hg : Layer k g) (hh : Layer k h) : Layer k (g-h) :=
  ⟨(hg.per.and hh.per).mono fun hp x p => congrArg₂ (· - ·) (hp.1 x p) (hp.2 x p),
    fun l => ((hg.cd l).and (hh.cd l)).mono fun hc => hc.1.sub hc.2,
    fun x => (hg.jet x).sub (hh.jet x)⟩

protected lemma pd (hg : Layer (k+1) g) (i) : Layer k (pd i g) :=
  ⟨hg.per.mono fun hp => hp.pd i,
    fun l => (hg.cd (l+1)).mono fun hc => hc.pd i (by simp),
    fun x => (hg.jet x).pd i⟩

lemma swift (hg : Layer k g) : Swift (paint g) := by
  refine .of_maps 0 fun s => ?_
  obtain ⟨l, hl⟩ := exists_nat_gt (|s|+4)
  filter_upwards [hg.per, hg.cd l] with _ hp hc
  exact maps_paint hp hc s hl

lemma flight (hg : Layer k g) (hk : 12 ≤ k) : Flight 0 0 (paint g) := by
  refine .mk' hg.swift le_rfl le_rfl fun s hs => ?_
  simp only [paint_left]
  exact hg.slice.omb s (by linarith [show (12 : ℝ) ≤ k by exact_mod_cast hk])

lemma dag (hg : Layer k g) :
    Layer k (fun x => (g x)ᴴ) := by
  let L : Matrix J I ℂ →L[ℝ] Matrix I J ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun A => Aᴴ
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun c A => by simp }
  refine ⟨hg.per.mono fun h x p => congrArg L (h x p),
    fun l => (hg.cd l).mono fun hc => L.contDiff.comp hc, fun x => ?_⟩
  simpa only [one_mul] using! (hg.jet x).clm_comp (L := L) (.const _)

lemma smul (hg : Layer k g) {f : Hy (V 4 → ℝ)}
    (hf : TorCoeff coarse 1 f) : Layer k (fun x => f x • g x) := by
  refine ⟨(hf.per.and hg.per).mono fun h x p => congrArg₂ (· • ·) (h.1 x p) (h.2 x p),
    fun l => ((hf.cd l).and (hg.cd l)).mono fun h => h.1.smul h.2, fun x => ?_⟩
  simpa only [one_mul] using (hf.jet x k).smul (hg.jet x) (.const _)

end Layer

def Ladder (k : ℕ) (g : Hy (Bool → Pot I J)) := ∀ i, Layer k (g i)

variable [LocalGeoAPI] [LocalSobAPI]

lemma flight_shutter : Flight 0 0 (shutter (I := I)) :=
  elev_shutter.flight le_rfl

omit [LocalGeoAPI] in
lemma local_paint {g : Hy (Pot I J)} (hp : Ev (Film g)) (hf : Flight 0 0 (paint g)) :
    Local (paint g) := by
  refine ⟨hf, fun hs => Flight.zero.congr ?_⟩
  filter_upwards [hp, screen_of hs] with _ hp hs
  rw [hp.comm hs, sub_self]

namespace Ladder
variable {g : Hy (Bool → Pot I J)}

omit [LocalGeoAPI] [LocalSobAPI] in
lemma diff (hg : Ladder k g) : Layer k (diffSide g) := (hg false).sub (hg true)

omit [LocalGeoAPI] [LocalSobAPI] in
protected lemma pd (hg : Ladder (k+1) g) (i) : Ladder k (fun b => pd i (g b)) :=
  fun b => (hg b).pd i

lemma film (hg : Ladder k g) : Ev (Film (blend g)) :=
  (show Ev (∀ i, Film (g i)) from eventually_all.mpr fun i => (hg i).film).mono Film.blended

lemma bands_eq (hg : Ladder k g) : Ev (bands g = paint (g true) + shutter ⊚ delta g) :=
  hg.diff.film.mono Film.bands_eq

omit [LocalGeoAPI] in
lemma local_delta (hg : Ladder k g) (hk : 12 ≤ k) : Local (delta g) :=
  local_paint hg.diff.film (hg.diff.flight hk)

lemma flight (hg : Ladder k g) (hk : 12 ≤ k) : Flight 0 0 (bands g) :=
  Flight.congr ((hg true).flight hk |>.add (by
    simpa only [add_zero] using flight_shutter.mul (hg.local_delta hk).flight))
    (MC.rev hg.bands_eq)

lemma local_bands (hg : Ladder k g) (hk : 12 ≤ k) : Local (bands g) :=
  local_paint hg.film (hg.flight hk)

end Ladder

end

/-! ## Shear to first order -/

section
omit [Fintype I] [Fintype J]

lemma drum_diag :
    drum (I := I) = (8 : ℂ)⁻¹ • MatOp.diag (fun i => Complex.I * freq i.1 0) := rfl

lemma assoc_drum {K : Type} (A : TM J K) (B : TM I J) :
    (A ⊚ B) ⊚ drum = A ⊚ B ⊚ drum := by
  simp only [drum_diag, MatOp.mul_smul, MatOp.mul_assoc_diag]

lemma drum_assoc {K : Type} (A : TM J K) (B : TM I J) :
    (A ⊚ drum) ⊚ B = A ⊚ drum ⊚ B := by
  simp only [drum_diag, MatOp.mul_smul, MatOp.smul_mul, MatOp.mul_diag_assoc]

lemma paint_get (g : Pot I J) (j i) :
    (paint g).get j i = manalyze g (j.1 - i.1) j.2 i.2 := rfl

variable [DecidableEq I]

private def rod (q : PS 4 → ℝ) (i : Fin 4) : TM I I :=
  (-Complex.I) • quill (pξ i q)

private lemma rod_drum (q : PS 4 → ℝ) (i) :
    rod (I := I) q i ⊚ drum = quill (stepX q i) := by
  unfold rod quill
  rw [MatOp.smul_mul, left_drum, ← left_smul]
  congr 1
  funext z
  have e : -Complex.I * (-Complex.I * tick z.2) = (-tick z.2 : ℝ) := by
    rw [← mul_assoc, neg_mul_neg, Complex.I_mul_I, neg_one_mul, Complex.ofReal_neg]
  rw [Pi.smul_apply, smul_smul, e, Complex.coe_smul, scalar, smul_smul]
  rfl

end

lemma drum_paint {g : Pot I J} (hp : TPer g) (hc : ContDiff ℝ 1 g) :
    drum ⊚ paint g - paint g ⊚ drum = (8 : ℂ)⁻¹ • paint (pd 0 g) := by
  ext j i
  simp only [drum_diag, MatOp.smul_mul, MatOp.mul_smul, MatOp.sub_get, MatOp.smul_get,
    MatOp.mul_diag_get, MatOp.diag_mul_get, paint_get, manalyze_pd hp hc, freq_sub,
    Pi.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub]
  ring

lemma position_px {g : Pot I J} (h : Differentiable ℝ g) (i) (z : PS 4) :
    px i (fun z => g z.1) z = pd i g z.1 := by
  unfold px
  exact DFunLike.congr_fun
    ((h z.1).hasFDerivAt.comp z (hasFDerivAt_fst (p := z))).fderiv (Pi.single i 1, 0)

section
variable [DecidableEq I]

private def sweep (q : PS 4 → ℝ) (g : Pot I J) :=
  ∑ i : Fin 4, paint (pd i g) ⊚ rod q i

private def gliss (q : PS 4 → ℝ) (g : Pot I J) :=
  ∑ i : Fin 4, paint (pd i g) ⊚ quill (stepX q i)

omit [Fintype I] [Fintype J] in
private lemma sweep_drum (q : PS 4 → ℝ) (g : Pot I J) :
    sweep q g ⊚ drum = gliss q g := by
  simp only [sweep, gliss, MatOp.sum_mul, assoc_drum, rod_drum]

end

section
variable [Request] [Design] [Scene] [LocalSobAPI]
variable [DecidableEq I]
variable {g : Hy (Pot I J)} {q : Hy (PS 4 → ℝ)}

lemma paint_quill {m} (hg : Ev (Film g)) (hq : Silk coarse m q) :
    Ev (paint g ⊚ quill q = torLeft (fun z => g z.1 * scalar q z)) := by
  have h := hq.scalar (I := I)
  filter_upwards [hg, h.per, h.cd 1] with _ hg hp hc
  exact torMatrixOp_mul_torLeft hg.per hg.mem hp (fun _ => memLp_tvol
    (hc.continuous.comp (continuous_id.prodMk continuous_const)) _)

omit [LocalSobAPI] in
private lemma flight_sweep (hg : Layer 24 g) (hq : Silk coarse 0 q) :
    Flight (-1) 0 (sweep q g) := by
  refine Flight.sum (fun i _ => ?_) le_rfl
  have h : Flight (-1) 0 (rod (I := I) q i) := by
    have k := (hq.pξ i).scalar (I := I)
    rw [zero_sub] at k
    exact (k.elev.flight (by norm_num)).smul (.const _)
  simpa only [zero_add] using ((hg.pd i).flight (by decide)).mul h

variable [DecidableEq J]

private lemma sweep_eq (hg : Layer 24 g) (hq : Silk coarse 0 q) :
    Ev (sweep q g = torLeft (first (scalar q) (fun z => g z.1))) := by
  have e : Ev (∀ i, paint (pd i g) ⊚ quill (pξ i q) =
      torLeft (fun z => pd i g z.1 * scalar (pξ i q) z)) :=
    eventually_all.mpr fun i => paint_quill (hg.pd i).film (hq.pξ i)
  filter_upwards [e, hg.cd₁, hq.cd 1] with _ e hg hq
  simp only [sweep, rod, MatOp.mul_smul, e, first, ← Finset.smul_sum, ← map_sum, ← left_smul]
  congr 2
  funext z
  simp only [Finset.sum_apply, position_px (hg.differentiable (by simp)), pξ,
    deriv_scalar (hq.differentiable (by simp) z), Matrix.smul_mul, Matrix.one_mul]
  simp [scalar, pξ]

private lemma Layer.err (hg : Layer 24 g) (hq : Silk coarse 0 q) :
    Flight (-2) 0 (shear q (paint g) - sweep q g) := by
  refine Flight.mk' ?_ le_rfl (by norm_num) ?_
  · exact .sub (.sub ((flight_quill hq).swift.mul hg.swift)
      (hg.swift.mul (flight_quill hq).swift)) (flight_sweep hg hq).swift
  · intro s hs
    have h := hg.slice.product hq.scalar s (by norm_num; linarith)
    rw [add_zero, zero_sub] at h
    refine Cost.congr h ?_
    filter_upwards [paint_quill hg.film hq, sweep_eq hg hq] with _ e f
    unfold prodErr shear
    rw [e, f, funext (rectangular q (fun z => g z.1)), paint_left]
    rfl

protected lemma Layer.shear (hg : Layer 24 g) (hq : Silk coarse 0 q) :
    Flight (-1) 0 (shear q (paint g)) :=
  (((hg.err hq).adjust (by norm_num) le_rfl).add (flight_sweep hg hq)).congr
    (.of_forall (sub_add_cancel ..))

private lemma Layer.impulse (hg : Layer 24 g) (hq : Silk coarse 0 q) :
    Flight (-1) 1 (shear q (paint g) ⊚ drum - gliss q g) := by
  refine (((hg.err hq).mul flight_drum).adjust (by norm_num) (by norm_num)).congr ?_
  exact .of_forall (by intro; rw [MatOp.sub_mul, sweep_drum])

end

/-! ## Piecewise commutator -/

def move [DecidableEq I] (q : PS 4 → ℝ) (g : Bool → Pot I J) :=
  ∑ i, bands (fun b => pd i (g b)) ⊚ quill (stepX q i)

section
variable [Request] [Design] [Scene]
variable {g : Hy (Bool → Pot I J)}

lemma Ladder.drum_delta (hg : Ladder 24 g) :
    Flight 0 0 (drum ⊚ delta g - delta g ⊚ drum) := by
  refine (((hg.diff.pd 0).flight (by decide)).smul (c := (8 : ℂ)⁻¹) (.const _)).congr ?_
  filter_upwards [hg.diff.per, hg.diff.cd₁] with _ hp hc
  exact (drum_paint hp hc).symm

variable [DecidableEq I] [LocalGeoAPI] [LocalSobAPI]
variable {q : Hy (PS 4 → ℝ)}

private lemma move_step (hg : Ladder 24 g) (hq : Silk coarse 0 q) (i) :
    Ev (bands (fun b => pd i (g b)) ⊚ quill (stepX q i) =
      paint (pd i (g true)) ⊚ quill (stepX q i) +
        shutter ⊚ paint (pd i (diffSide g)) ⊚ quill (stepX q i)) := by
  have e : Ev (bands (fun b => pd i (g b)) =
      paint (pd i (g true)) + shutter ⊚ paint (pd i (diffSide g))) := by
    filter_upwards [(hg.pd i).bands_eq, (hg false).cd₁, (hg true).cd₁] with _ e h k
    have d : pd i (diffSide g) = diffSide (fun b => pd i (g b)) :=
      funext fun x => pd_sub (h.differentiable (by simp) x) (k.differentiable (by simp) x)
    rw [d]; exact e
  matcalc [e] using [(flight_quill (I := I) (hq.stepX i)).swift,
    (flight_shutter (I := J)).swift, (hg.diff.pd i).swift, ((hg true).pd i).swift,
    ((hg.pd i).flight (by decide)).swift]

private lemma move_eq (hg : Ladder 24 g) (hq : Silk coarse 0 q) :
    Ev (move q g = gliss q (g true) + shutter ⊚ gliss q (diffSide g)) := by
  simp only [move, gliss, MatOp.mul_sum, ← Finset.sum_add_distrib]
  have h : Ev (∀ i, bands (fun b => pd i (g b)) ⊚ quill (stepX q i) =
      paint (pd i (g true)) ⊚ quill (stepX q i) +
        shutter ⊚ paint (pd i (diffSide g)) ⊚ quill (stepX q i)) :=
    eventually_all.mpr (move_step hg hq)
  exact h.mono fun e => Finset.sum_congr rfl (fun i _ => e i)

variable [DecidableEq J]

/-- Gain needed for skew residual terms; even commuting with the jump. -/
lemma Ladder.shear' (hg : Ladder 24 g) (hq : Silk coarse 0 q)
    (hs : Flight (-1) 0 (shear q (shutter (I := J)))) :
    Flight (-1) 0 (shear q (bands g)) := by
  refine (((hg true).shear hq).add (shear_level hq flight_shutter
    (hg.local_delta (by decide)).flight hs (hg.diff.shear hq))).congr ?_
  filter_upwards [hg.bands_eq] with _ e; rw [e, shear_add]

lemma Ladder.impulse' (hg : Ladder 24 g) (hq : Silk coarse 0 q)
    (hs : Flight (-1) 0 (shear q (shutter (I := J)))) :
    Flight (-1) 1 (shear q (bands g) ⊚ drum - move q g -
      (shear q shutter ⊚ drum) ⊚ delta g) := by
  have h := flight_shutter.mul (hg.diff.impulse hq)
  rw [zero_add, zero_add] at h
  have k := hs.mul hg.drum_delta
  refine ((((hg true).impulse hq).add h).sub (k.adjust (by simp) (by norm_num))).congr ?_
  have e := shear_prod hq flight_shutter.swift (hg.local_delta (by decide)).flight.swift
  filter_upwards [hg.bands_eq, move_eq hg hq, e] with _ ha hb hc
  rw [ha, hb, shear_add, hc]
  simp only [MatOp.add_mul, MatOp.mul_sub, assoc_drum, drum_assoc, delta]
  abel

end

section
variable [Request] [Design] [Scene] [Years.Span] [LocalGeoAPI] [LocalSobAPI]
variable [DecidableEq I] [DecidableEq J]
variable {P : Hy Pen} (s : Hy Patch) {g : Hy (Bool → Pot I J)}

lemma wall_gain (hp : Policy P) :
    Flight (-1) 0 (shear (probe P s) (shutter (I := I))) := by
  have h := ((silk_nick hp s).scalar (I := I)).lead.cross
  rw [zero_sub] at h
  exact (h.flight (by norm_num)).congr (MC.rev (probe_spill hp s))

protected lemma Ladder.shear (hg : Ladder 24 g) (hp : Policy P) :
    Flight (-1) 0 (shear (probe P s) (bands g)) :=
  hg.shear' (silk_probe hp s) (wall_gain s hp)

/-- Leading contribution: two ordinary symbol corrections, plus a
crossing term times the jump. -/
lemma Ladder.impulse (hg : Ladder 24 g) (hp : Policy P) :
    Flight (-1) 1 (shear (probe P s) (bands g) ⊚ drum - move (probe P s) g -
      bridge (quill (nick P s)) ⊚ delta g) := by
  refine (hg.impulse' (silk_probe hp s) (wall_gain s hp)).congr ?_
  have e : Ev (shear (probe P s) (shutter (I := J)) = crossing (quill (nick P s))) :=
    probe_spill hp s
  filter_upwards [e] with _ e
  rw [e, bridge]

end

/-! ## Cylinder coefficients -/

abbrev Dye (I J : Type) := Bool → ESU → Matrix J I ℂ

def dip [Period] (M : Dye I J) := matrixOp (fun y => M (face y) y)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def drumDye (M : Bool → ESU → E) := fun b => Ederiv 0 (M b)

variable [Request] [Design] [Scene] {M : Hy (Bool → ESU → E)}

structure Material (M : Hy (Bool → ESU → E)) : Prop where
  halves : Ev (Halves M)
  bound (b) (l : List (Fin 4)) : l.length ≤ 24 → ∀ y : Hy ESU,
    ‖Ederivs l (M b) y‖ ≲[coarse] 1

lemma material (h : ∀ b, LowCoeff (M b)) : Material M :=
  ⟨LowCoeff.halves h, fun b l hl => (h b).bound l (hl.trans (by decide))⟩

lemma material_drum [BaseAPI] (h : ∀ b, LowCoeff (M b)) : Material (drumDye M) := by
  change Material (fun b => Ederivs [0] (M b))
  refine ⟨(LowCoeff.halves h).mono fun hh =>
    ⟨fun b => (hh.per b).ederivs _ ((hh.smooth b).of_le (by simp)),
      fun b => (hh.smooth b).Ederivs _⟩, fun b l hl y => ?_⟩
  refine .trans (.of_ev_eq (.of_forall ?_)) ((h b).bound (l ++ [0]) (by simp; omega) y)
  intro
  unfold Ederivs
  rw [frDs_append]

omit [Request] [Design] [Scene] in
private lemma largest (f : Hy (List (Fin 4) → ℝ)) :
    ∃ l : List (Fin 4), l.length ≤ 24 ∧ Ev (∀ m : List (Fin 4), m.length ≤ 24 → f m ≤ f l) := by
  classical
  let S := {l : List (Fin 4) | l.length ≤ 24}
  let := (List.finite_length_le (Fin 4) 24).fintype
  let : Nonempty S := ⟨⟨[], by decide⟩⟩
  have e : Ev (∃ l : S, ∀ m : S, f m ≤ f l) :=
    .of_forall (by
      intro
      obtain ⟨l, _, h⟩ := Finset.univ.exists_max_image (fun l : S => f l) Finset.univ_nonempty
      exact ⟨l, fun m => h _ (Finset.mem_univ _)⟩)
  obtain ⟨l, hl⟩ := ev_exists.mp e
  obtain ⟨k, hk⟩ := ev_choice l
  refine ⟨k, k.property, ?_⟩
  filter_upwards [hl,hk] with _ h e m hm
  rw [← e]
  exact h ⟨m, hm⟩

namespace Material
variable [LocalGeoAPI] (s : Hy Patch)

lemma cd (h : Material M) (b) (k : ℕ) :
    Ev (ContDiff ℝ k (fun y => M b (s.pt y))) :=
  h.halves.mono fun hh => contDiff_iff_contDiffAt.mpr fun _ =>
    let g : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    (s.cmAt_pt g).mp ((hh.smooth b).of_le g).cmAt

lemma jet (h : Material M) (b) (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 25/64)) :
    JetAt coarse 24 1 (fun y => M b (s.pt y)) x := by
  obtain ⟨l,hl,he⟩ := largest (fun m => ‖Ederivs m (M b) (s.pt x)‖)
  obtain ⟨C,hC⟩ := Patch.jnorm_pt (E := E) 24
  refine ⟨(h.cd s b 24).mono (fun hc => hc.contDiffAt),
    .trans (y := C * ‖Ederivs l (M b) (s.pt x)‖)
      (.of_le (.of_forall (jnorm_nonneg ..)) ?_) ?_⟩
  · filter_upwards [hx, h.halves, he] with _ hx hh he
    exact (hC s x hx (M b) ((hh.smooth b).of_le (WithTop.coe_le_coe.mpr le_top)).cmAt).1 _ he
  · simpa only [one_mul] using
      (Budget.Bound.const C).mul (h.bound b l hl (s.pt x))

end Material

end

/-! ## Extend into patch -/

def wrap (x : V 4) := tent 5 x • intoCube x
def fold (x : V 4) := tent 4 x * tent 4 x

def extend (s : Patch) (M : Dye I J) (b : Bool) : Pot I J :=
  fun x => M b (s.pt (wrap x))

def cover (s : Patch) (M : Dye I J) (b : Bool) : Pot I J :=
  fun x => fold x • extend s M b x

section
variable [LocalGeoAPI]

omit [Fintype I] [Fintype J]

lemma wrap_eq {x} (hx : ‖x‖ ≤ lip 5) : wrap x = x := by
  have h := hx.trans ((lip_rim _).trans (rim_sixth 5)).le
  rw [wrap, tent_eq _ h, intoCube_eq (by linarith), (lease_term 5).inner hx, one_smul]

lemma wrap_norm (x) : ‖wrap x‖ ≤ 25/64 := by
  rw [wrap, tent, norm_smul, Real.norm_eq_abs]
  by_cases h : lease 5 (intoCube x) = 0
  · rw [h, abs_zero, zero_mul]; norm_num
  exact (mul_le_of_le_one_left (norm_nonneg _) ((lease_term _).bound _)).trans
    (((lease_small h).trans (rim_sixth 5)).le.trans (by norm_num))

lemma cover_eq {x} (hx : ‖x‖ ≤ lip 4) (s : Patch) (M : Dye I J) (b) :
    cover s M b x = M b (s.pt x) := by
  have h := hx.trans (lip_rim 4).le
  rw [cover, extend, wrap_eq (h.trans (rim_lip (by decide)).le), fold,
    tent_eq _ (h.trans (rim_sixth _).le), (lease_term _).inner hx, one_mul, one_smul]

lemma watch_eq {x} (hx : ‖x‖ ≤ 1/6) (s : Patch) : watch x = face (s.pt x) := by
  simp only [watch, bar_eq _ hx, face, Patch.z_pt,
    mul_nonneg_iff_of_pos_left (sph.factor_pos _),
    mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 16)]

variable [LocalSobAPI]

lemma coeff_wrap (b) : TorCoeff b 1 wrap := by
  have h (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 25/64)) :
      AllJetAt b 1 (fun y => y) x :=
    .id (.trans (.of_le (.of_forall (norm_nonneg _)) hx) (.const _))
  simpa only [one_mul] using! Patch.torCoeff_of_local (lease_bump 5 b) h

lemma coeff_fold (b) : TorCoeff b 1 fold := by
  have h := coeff_tent 4 b
  refine ⟨h.per.mono (fun hp x p => by simp only [fold, hp x p]), fun x k => ?_⟩
  simpa only [one_mul] using! (h.jet x k).smul (h.jet x k) (.const _)

end

/-! ## Transport -/

namespace Material
variable [LocalGeoAPI] [LocalSobAPI] [Request] [Design] [Scene]
variable {M : Hy (Dye I J)} (s : Hy Patch)

protected lemma extend (h : Material M) : Ladder 24 (extend s M) := by
  have w := coeff_wrap coarse
  refine fun b => ⟨w.per.mono (fun hp x p => by simp only [Tail.extend, hp x p]),
    fun k => ?_, fun x => ?_⟩
  · filter_upwards [h.cd s b k, w.cd k] with _ hm hw
    exact hm.comp hw
  · exact (w.jet x 24).comp_left (h.jet s b _ (.of_forall (wrap_norm _))) (.const _)

protected lemma cover (h : Material M) : Ladder 24 (cover s M) :=
  fun b => (h.extend s b).smul (coeff_fold _)

variable [BaseAPI]

omit [LocalGeoAPI] [LocalSobAPI] in
lemma swift (h : Material M) : Swift (dip M) := by
  refine .of_maps 0 fun r => ?_
  rw [add_zero]
  exact h.halves.mono fun hh => hh.maps 0 r

lemma intertwine (h : Material M) :
    Ev (port s ⊚ dip M = bands (extend s M) ⊚ port s) := by
  filter_upwards [h.halves, (h.extend s).film] with _ hh hf
  refine s.comm_matrix (lease_cut _) (hh.jetPer 0) (hh.memLp 0) hf.per hf.mem (fun x hx => ?_)
  have hx' := lease_small hx
  rw [blend, Tail.extend, wrap_eq (hx'.trans (rim_lip (by decide))).le,
    watch_eq (hx'.trans (rim_sixth 4)).le s]
  rfl

lemma transport (h : Material M) : Ev (ship s (dip M) = bands (cover s M)) := by
  have g : Ev (ship s (dip M) = bands (extend s M) ⊚ port s ⊚ (port s)†) := by
    unfold ship
    matcalc [h.intertwine s] using [h.swift, ((h.extend s).flight (by decide)).swift,
      (flight_port (I := I) s).swift, (flight_port (I := J) s).swift]
  filter_upwards [g, (h.extend s).film, screen_of (coeff_fold coarse)] with _ e hf hw
  have ep : port (I := I) s ⊚ (port s)† = view fold := s.pull_dag (lease_cut 4) (lease_cut 4)
  rw [e, ep]
  exact hf.right hw

end Material

/-! ## Skew term -/

open Years

variable [DecidableEq I]

section
variable [Request] [Design] [Scene] [Span] [LocalGeoAPI] [LocalSobAPI]
variable {P : Hy Pen} (s : Hy Patch)

lemma Ladder.shear_dag [DecidableEq J] {g : Hy (Bool → Pot I J)}
    (hg : Ladder 24 g) (hp : Policy P) :
    Flight (-1) 0 (shear (probe P s) (bands g)†) := by
  have k : Ladder 24 (fun b x => (g b x)ᴴ) := fun b => (hg b).dag
  simp only [bands, paint_dag]
  exact k.shear s hp

variable [BaseAPI] [RoughAPI]
variable {B : Hy (Nib I J)}

omit [DecidableEq I] [Span] in
lemma ship_skew (hb : Nib.OK B) :
    Ev (ship s B.skew =
      bands (extend s B.e) ⊚ ship s B.c - ship s B.c† ⊚ (bands (extend s B.e))†) := by
  have em := material hb.e
  change Ev (ship s (dip B.e ⊚ B.c - (dip B.e ⊚ B.c)†) = _)
  unfold ship
  have d : Ev ((port s ⊚ dip B.e)† = (bands (extend s B.e) ⊚ port s)†) :=
    (em.intertwine s).mono fun e => congrArg _ e
  matcalc [em.intertwine s, d] using [em.swift, ((em.extend s).flight (by decide)).swift,
    (flight_port (I := I) s).swift, (flight_port (I := J) s).swift,
    (Flight.smooth hb.c le_rfl).swift]

lemma skew_shear [BealsAPI] (hb : Nib.OK B) (hp : Policy P) :
    Flight (-1) 0 (shear (probe P s) (ship s B.skew)) := by
  classical
  have q := silk_probe hp s
  have g := (material hb.e).extend s
  have v := g.flight (by decide)
  have a := shear_level q v (flight_ship s (Flight.smooth hb.c le_rfl))
    (g.shear s hp) ((ship_shear s q hb.c).flight (by norm_num))
  have b := shear_level q (flight_ship s (Flight.smooth hb.c.dag le_rfl)) v.dag
    ((ship_shear s q hb.c.dag).flight (by norm_num)) (g.shear_dag s hp)
  refine (a.sub b).congr ?_
  filter_upwards [ship_skew s hb] with _ e; rw [e, shear_sub]

end

/-! ## Canonical form -/

/-- The four position derivatives; also the term coming with 2D+1. -/
abbrev Oar := Option (Fin 4)

structure Deck (I : Type) where
  kernel : MSym 4 I I
  sides : Bool → Pot I I
  essay : MSym 4 I I
  wing : Oar → Bool → Pot I I
  gust : Oar → PS 4 → ℝ
  cut : PS 4 → ℝ

namespace Deck

def hub (d : Deck I) := torLeft d.kernel + bands d.sides

def strike (d : Deck I) :=
  torLeft d.essay +
  (∑ i, bands (d.wing i) ⊚ quill (d.gust i)) +
  bridge (quill d.cut) ⊚ delta d.sides

variable [Request] [Design] [Scene]

structure Good (d : Hy (Deck I)) : Prop where
  kernel : Silk coarse 0 d.kernel
  sides : Ladder 24 d.sides
  essay : Silk coarse 0 d.essay
  wing (i) : Ladder 23 (d.wing i)
  gust (i) : Silk coarse 0 (d.gust i)
  cut : Silk coarse 0 d.cut

variable [LocalGeoAPI] [LocalSobAPI] {d : Hy (Deck I)}

omit [DecidableEq I] in
lemma Good.local_hub (h : Good d) : Local d.hub :=
  (local_left h.kernel).add (h.sides.local_bands (by decide))

lemma Good.local_strike (h : Good d) : Local d.strike :=
  ((local_left h.essay).add (.sum fun i _ =>
    ((h.wing i).local_bands (by decide)).mul (local_left (h.gust i).scalar))).add
    ((local_bridge h.cut.scalar).mul (h.sides.local_delta (by decide)))

end Deck

variable [Request] [Design]

def ratio : ℝ := 2 * D + 1

section
variable [Moment] (B : Nib I J) (P : Pen) (s : Patch)

def load : Deck I where
  kernel := bill s B.k
  sides := cover s B.M
  essay := kick (probe P s) (bill s B.k) - bill s (owed B P s)
  wing
    | some i => fun b => pd i (cover s B.M b)
    | none => cover s (drumDye B.M)
  gust
    | some i => stepX (probe P s) i
    | none => fun z => ratio * probe P s z
  cut := nick P s

omit [Fintype J] in
private lemma gust_none :
    quill (I := I) ((load B P s).gust none) = (2 * (D : ℂ) + 1) • tester P s := by
  rw [quill, tester, ← left_smul]
  congr 1
  funext z
  change (ratio * probe P s z) • _ = _
  rw [mul_smul, ← Complex.coe_smul ratio]
  simp only [Pi.smul_apply, ratio, scalar]
  push_cast; rfl

omit [Fintype J] in
private lemma strike_eq :
    (load B P s).strike =
      (torLeft (kick (probe P s) (bill s B.k)) - torLeft (bill s (owed B P s))) +
      ((2 * (D : ℂ) + 1) • (bands (cover s (drumDye B.M)) ⊚ tester P s) +
        move (probe P s) (cover s B.M)) +
      bridge (quill (nick P s)) ⊚ delta (cover s B.M) := by
  rw [Deck.strike, Fintype.sum_option, gust_none, MatOp.mul_smul, ← left_sub]
  rfl

end

section
open scoped Ultra.Auction

variable [Scene] [LocalGeoAPI] [LocalSobAPI] [BaseAPI]
variable {B : Hy (Nib I J)} {P : Hy Pen} (s : Hy Patch)

omit [DecidableEq I] in
lemma ship_A (hb : Nib.OK B) :
    Ev (ship s B.A = ship s B.vac + bands (cover s B.M)) := by
  filter_upwards [(material hb.M).transport s] with _ e
  rw [← e]
  change ship s (B.vac + dip B.M) = _
  simp only [ship, MatOp.add_mul, MatOp.mul_add]

omit [DecidableEq I] in
lemma ship_Mt (hb : Nib.OK B) :
    Ev (ship s B.Mt = bands (cover s (drumDye B.M))) :=
  (material_drum hb.M).transport s

variable [Span] [RoughAPI] [SymbolAPI] [SymbolAlg] [BealsAPI]

lemma load_good (hb : Nib.OK B) (hp : Policy P) : Deck.Good (load B P s) := by
  have k := silk_bill s (hb.vac.mono_budget f2c)
  have q := silk_probe hp s
  have m := (material hb.M).cover s
  refine ⟨k, m, (q.kick k).sub (silk_bill s (principal_owe hb hp s)),
    ?_, ?_, silk_nick hp s⟩
  · rintro (_|i)
    · exact fun b => ((material_drum hb.M).cover s b).of_le (by decide)
    · exact m.pd i
  · rintro (_|i)
    · exact q.const_smul ratio
    · exact q.stepX i

omit [Span] [RoughAPI] [SymbolAlg] in
lemma hub_gap (hb : Nib.OK B) (P : Hy Pen) :
    Flight (-1) 0 (ship s B.A - (load B P s).hub) := by
  refine ((ship_gap s (hb.vac.mono_budget f2c)).flight (by norm_num)).congr ?_
  filter_upwards [ship_A s hb] with _ e
  rw [e]
  exact (add_sub_add_right_eq_sub ..).symm

lemma strike_gap (hb : Nib.OK B) (hp : Policy P) :
    Flight (-1) 1
      (force (ship s B.A) (ship s B.skew) (ship s B.Mt) (tester P s)
        - ship s (owe B P s) - (load B P s).strike) := by
  have vac := (ship_impulse s (silk_probe hp s) (hb.vac.mono_budget f2c)).flight (by norm_num)
  have m := ((material hb.M).cover s).impulse s hp
  have k := skew_shear s hb hp
  have t := (((material_drum hb.M).cover s).shear s hp).smul (.const ‖(D:ℂ)+1‖)
  have o := (ship_gap s (principal_owe hb hp s)).flight (by norm_num)
  refine ((vac.add k |>.add t |>.sub o |>.adjust le_rfl zero_le_one).add m).congr ?_
  filter_upwards [ship_A s hb, ship_Mt s hb] with _ a f
  rw [a, f, strike_eq]
  unfold force kink shear tester quill
  simp only [MatOp.add_mul, MatOp.mul_add, MatOp.sub_mul]
  abel

variable [Sparse] [Pace] [GoodSpan] [Timing] [PaneAPI]

/-- Reduction to a halo. -/
lemma to_deck {z : Hy (CField I)} (hb : Nib.OK B) (hp : Policy P)
    (hz : Residual B z) (h : ¬ Moot (gate target z)) :
    ∃ s : Hy Patch, Ev (Active s) ∧
      ∃ (u : Hy (FSeq 4 I)), ∃ R y, Halo (rim 2) R y u ∧
        Dust 0 ((load B P s).hub u) ∧ Lit (-form (load B P s).strike u) := by
  obtain ⟨s,hs,x,hx,hl,ha,hf⟩ := to_port hb hp hz h
  have g := load_good s hb hp
  have hr : rim 2 ∈ Set.Icc 0 (1/6) :=
    ⟨(by norm_num : (0 : ℝ) ≤ 1/8).trans ((eighth_lip _).trans (lip_rim _)).le,
      (rim_sixth _).le⟩
  refine ⟨s, hs, halo hr g.local_hub g.local_strike hx ?_ ?_ hl⟩
  · have hv := (hub_gap s hb P).cost (s := 0) (by norm_num)
    rw [zero_add] at hv
    refine (ha.sub (hx.dust.ap hv)).congr ?_
    matcalc
  · have hv := (strike_gap s hb hp).cost (s := 0) (by norm_num)
    rw [zero_add] at hv
    have hd : form _ x ≺[coarse] 1 := pair_dust hx.tier (hx.dust.ap hv)
    simp only [form_sub] at hd hf
    aprice [hd, hf]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail
