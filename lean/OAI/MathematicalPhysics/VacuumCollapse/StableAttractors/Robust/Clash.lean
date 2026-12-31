module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDefectDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI

/-!
# Weyl operators and rough coefficients

A lemma for `Pair`: to control a commutator with a smooth Weyl
observable, it suffices to control commutators with Lipschitz Fourier
multipliers. See `uniform_response`. Independent of the quadratic
correction argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Clash

set_option autoImplicit false

noncomputable section

section

open scoped Accelerate Matrix.Norms.Elementwise
open Set Filter Topology Torus Wave Wave.HF PDO

@[expose] public section

/-! ## Operators on spatial slices

The data live on 𝕋³ in the finitely many channels ι.
Two levels of regularity, `Full` (H¹) and `OK` (L²); we often
consider operators or estimates on regular inputs, but quantitatively
use only the `mass` (L² norm).
-/

abbrev Chan (ι : Type) := V 3 ι
abbrev S (ι : Type) [Fintype ι] := H 3 ι
abbrev Field := X 3 → ℝ
abbrev T := tor 3
abbrev Stereo (ι : Type) := Chan ι → Chan ι

variable {ι : Type}

/-- The two basic operators are multiplication in physical space (adjusting
the gain) and differentiation. -/
def gain (p : Field) (x : Chan ι) : Chan ι := fun j => mulD (fcr p) (x j)
def step (i : Fin 3) (x : Chan ι) : Chan ι := fun j => dp i (x j)

def clash (B : Stereo ι) (q : Field) (x : Chan ι) :=
  B (gain q x) - gain q (B x)

def bracket (i : Fin 3) (B : Stereo ι) (x : Chan ι) :=
  step i (B x) - B (step i x)

variable [Fintype ι] {x : Chan ι}

abbrev Full (x : Chan ι) := (S ι).Has 1 x
abbrev OK (x : Chan ι) := (S ι).Has 0 x
abbrev mass (x : Chan ι) := (S ι).norm 0 x

lemma Full.ok (h : Full x) : OK x := h.lower zero_le_one

lemma step_op (i : Fin 3) (s : ℝ) : (S ι).Op s (S ι) (s-1) (step i) 1 :=
  (op_dp s i).pi ι

lemma step_low (i : Fin 3) : (S ι).Op 1 (S ι) 0 (step i) 1 := by
  simpa using (step_op (ι := ι) i 1)

abbrev MatrixSym (ι : Type) := Symb 3 (EndMat ι)
abbrev test (b : MatrixSym ι) : Stereo ι := opM (1/2) b

/-- The multiplier commutator gains a derivative. -/
def Smooths (B : Stereo ι) (q : Field) (R : ℝ) : Prop :=
  ∀ ⦃x : Chan ι⦄, Full x → (S ι).Bd 1 (clash B q x) (R * mass x)

/-- A commutation cost `P` for multiplication in physical space,
tested with arbitrary Lipschitz Fourier multipliers. -/
structure Tone (q : Field) (P : ℝ) : Prop where
  works : ∃ A, T.Op 0 T 0 (mulD (fcr q)) A
  lip {a u : D 3} {L U} :
    0 ≤ L → (∀ k l, ‖a k - a l‖ ≤ L * ‖lat k - lat l‖) → T.Bd 0 u U →
      T.Bd 0 (a * mulD (fcr q) u - mulD (fcr q) (a*u)) (L*P*U)

/-- Both commutator estimates we need: an order zero error for
differentiation, gain of one derivative for multiplication. -/
structure Responds (B : Stereo ι) (R : ℝ) : Prop where
  step (i) ⦃x : Chan ι⦄ : Full x → (S ι).Bd 0 (bracket i B x) (R * mass x)
  gain ⦃q P⦄ : Tone q P → Smooths B q (R*P)

def ceiling (A D : ℝ) := A * (1 + |D|)^10

lemma ceiling_dom (P : Plan 3) (A D : ℋ ℝ) (k : ℕ) (hk : k ≤ 10) :
    P.g.Dom (A*D^k) (ceiling A D) := by
  refine .of_le (Ev.all ?_)
  intro
  unfold ceiling
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, abs_pow,
    abs_of_nonneg (show 0 ≤ 1 + |D| by positivity)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg A)
  exact (pow_le_pow_left₀ (abs_nonneg D) (show _ ≤ 1 + |D| by linarith) _).trans
    (pow_le_pow_right₀ (show 1 ≤ 1+|D| by linarith [abs_nonneg D]) hk)

end

/-! ## Splitting a Weyl operator along the Fourier diagonals

We split the Weyl operator as a sum over modulations m. Processing
each block separately will cost us a summable `echo m`. We can assemble
the estimates as long as we verify coordinate-wise that the quantity
of interest really is a sum of the blocks.
-/

abbrev Modes := Z 3
abbrev Seqn := D 3

def echo (m : Modes) := (wt m ^ 4)⁻¹

lemma echo_pos (m : Modes) : 0 < echo m := by
  have := wt_pos m
  unfold echo
  positivity

lemma echo_summable : Summable echo := by
  apply (summable_wt (d := 3) (s := -4) (by norm_num)).congr
  intro m
  rw [Real.rpow_neg (wt_pos m).le]
  norm_num [echo]

def total := ∑' m, echo m
lemma total_nn : 0 ≤ total := tsum_nonneg fun _ => (echo_pos _).le

variable {u : Seqn} {F : Modes → Seqn} {s B U : ℝ}

structure Summed (s : ℝ) (F : Modes → Seqn) (u : Seqn) : Prop where
  sums (k) : HasSum (fun m => F m k) (u k)
  map {L : Seqn → Seqn} {t B} : T.Op s T t L B →
    ∀ k, HasSum (fun m => L (F m) k) (L u k)

lemma assemble (h : ∀ m, T.Bd s (F m) (echo m * B)) :
    ∃ u, T.Bd s u (total * B) ∧ Summed s F u := by
  let f (m) : T.Space s := ⟨F m, (h m).has⟩
  have hf (m) : ‖f m‖ ≤ echo m * B := (h m).norm_le
  have hs := ((echo_summable.mul_right B).of_norm_bounded hf).hasSum
  refine ⟨_, (∑' m, f m).bd.mono ?_, fun k => ?_, fun hL k => ?_⟩
  · exact hs.norm_le_of_bounded (echo_summable.hasSum.mul_right B) hf
  · exact hs.mapL (T.coord s k)
  · exact (hs.mapL hL.clm).mapL (T.coord _ k)

lemma bd_assemble (h : ∀ m, T.Bd s (F m) (echo m * B))
    (hu : ∀ k, HasSum (fun m => F m k) (u k)) :
    T.Bd s u (total * B) := by
  obtain ⟨v, hv, hs⟩ := assemble h
  rwa [show u = v from funext fun k => (hu k).unique (hs.sums k)]

def modulate (m : Modes) (u : Seqn) : Seqn := fun k => u (k-m)

lemma modulate_bd (m : Modes) (hu : T.Bd 0 u U) : T.Bd 0 (modulate m u) U :=
  bd_tor_iff.mpr ((bd_tor_iff.mp hu).comp_inj (sub_left_injective (b := m)) (by simp [modulate]))

lemma modulate_mulD (m : Modes) (u v : Seqn) :
    modulate m (mulD u v) = mulD u (modulate m v) := by
  ext k : 1
  simp only [modulate, mulD]
  apply tsum_congr
  intro l
  rw [sub_right_comm]

def lift : Seqn := fun k => wt k

lemma bd_lift (h : T.Bd 0 (lift * u) U) : T.Bd 1 u U := by
  refine (h.tor_shift zero_le_one ?_).mono (one_mul U).le
  intro k
  simp only [one_mul, zero_sub, Real.rpow_neg_one, Pi.mul_apply, lift, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wt_pos k),
    inv_mul_cancel_left₀ (wt_pos k).ne']
  trivial

lemma br_lip (x y : X 3) : |br x - br y| ≤ 2 * ‖x-y‖ := by
  have h (a b : X 3) : br a - br b ≤ 2 * ‖a-b‖ := by
    apply sub_le_iff_le_add'.mpr
    have e := brR_add_le 1 b (a-b)
    rw [add_sub_cancel] at e
    refine e.trans (add_le_add_right ((len_le _).trans ?_) _)
    gcongr
    norm_num [Real.sqrt_le_iff]
  exact abs_sub_le_iff.mpr ⟨h x y, by rw [norm_sub_rev]; exact h y x⟩

lemma lift_lip (k l : Modes) : ‖lift k - lift l‖ ≤ 2 * ‖lat k - lat l‖ := by
  unfold lift
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact br_lip _ _

abbrev Sym := Symb 3 ℂ

def diag (a : Sym) (m : Modes) : Seqn := fun k => kernel (1/2) a k (k-m)

def block (a : Sym) (m : Modes) (u : Seqn) := diag a m * modulate m u

/-- Sufficient decay for each modulated multiplier (diagonal):
an extra degree of decay for amplitude (for commuting with derivatives),
and after lifting a Lipschitz estimate (for commuting with multiplication). -/
structure Rows (a : Sym) (R : ℝ) : Prop where
  nn : 0 ≤ R
  amp (m k) : wt m * ‖diag a m k‖ ≤ echo m * R
  lip (m k l) :
    ‖(lift * diag a m) k - (lift * diag a m) l‖ ≤ echo m * R * ‖lat k - lat l‖

variable {a : Sym} {q : Field} {R P : ℝ}

namespace Rows
variable (h : Rows a R)
include h

lemma amp' (m k) : ‖diag a m k‖ ≤ echo m * R :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_wt m)).trans (h.amp m k)

lemma block_bd (m : Modes) (hu : T.Bd 0 u U) :
    T.Bd 0 (block a m u) (echo m * R * U) :=
  (modulate_bd m hu).tor_multiplier fun k => by
    simpa only [sub_self, Real.rpow_zero, mul_one] using h.amp' m k

lemma split (hu : T.Has 0 u) :
    T.Has 0 (op (1/2) a u) ∧ Summed 0 (fun m => block a m u) (op (1/2) a u) := by
  obtain ⟨v, hv, hs⟩ := assemble (fun m => (h.block_bd m hu.bd).mono (mul_assoc ..).le)
  have e : op (1/2) a u = v := by
    funext k
    rw [op, ← (Equiv.subLeft k).tsum_eq]
    exact (hs.sums k).tsum_eq
  rw [e]; exact ⟨hv.has, hs⟩

/-- Commutator against multiplication q, block-by-block.

Each block has the form D M (a modulation M followed by a Fourier
multiplier D). Λ = `lift` is the multiplier converting H¹ into L².

```
    Λ[DM,q] = [ΛD,q]M - [Λ,q]DM,
```

displaying only commutators against Lipschitz multipliers: `Tone`
controls these. -/
lemma block_lip (g : Tone q P) (m) (hu : T.Bd 0 u U) :
    T.Bd 1 (block a m (mulD (fcr q) u) - mulD (fcr q) (block a m u))
      (echo m * (3*R*P*U)) := by
  apply bd_lift
  have h₁ := g.lip (mul_nonneg (echo_pos m).le h.nn) (h.lip m) (modulate_bd m hu)
  rw [mul_assoc lift _ (modulate m u)] at h₁
  have h₂ := g.lip (by norm_num) lift_lip (h.block_bd m hu)
  unfold block at *
  rw [modulate_mulD, mul_sub, ← mul_assoc]
  have h := h₁.sub h₂
  rw [sub_sub_sub_cancel_right] at h
  exact h.mono (le_of_eq (by ring))

lemma comm (g : Tone q P) (hu : T.Bd 0 u U) :
    T.Bd 1 (op (1/2) a (mulD (fcr q) u) - mulD (fcr q) (op (1/2) a u))
      (total * (3*R*P*U)) := by
  obtain ⟨_, hq⟩ := g.works
  exact bd_assemble (fun m => h.block_lip g m hu) fun k =>
    ((h.split (hq.has hu.has)).2.sums k).sub ((h.split hu.has).2.map hq k)

lemma block_step (m : Modes) (i : Fin 3) (hu : T.Bd 0 u U) :
    T.Bd 0 (dp i (block a m u) - block a m (dp i u)) (echo m * (R*U)) := by
  rw [← mul_assoc]
  refine (modulate_bd m hu).tor_shift (mul_nonneg (echo_pos m).le h.nn) (fun k => ?_)
  rw [sub_self, Real.rpow_zero, mul_one]
  simp only [block, Pi.sub_apply, Pi.mul_apply, modulate, dp, Int.cast_sub]
  calc
    _ = ‖Complex.I * (m i) * diag a m k * u (k-m)‖ := by congr 1; ring
    _ ≤ _ := by
      simp only [norm_mul, Complex.norm_I, one_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply le_trans _ (h.amp m k)
      gcongr
      simpa using abs_apply_le_wt m i

lemma step (i : Fin 3) (hu : T.Bd 0 u U) (hu' : T.Has 0 (dp i u)) :
    T.Bd 0 (dp i (op (1/2) a u) - op (1/2) a (dp i u)) (total * (R*U)) :=
  bd_assemble (fun m => h.block_step m i hu) (fun k =>
    (((h.split hu.has).2.sums k).mul_left _).sub ((h.split hu').2.sums k))

end Rows

def units (ι : Type) [Fintype ι] := (Fintype.card ι : ℝ) ^ 2 * total
lemma units_nn (ι : Type) [Fintype ι] : 0 ≤ units ι := by
  unfold units
  have := total_nn
  positivity

section
variable {ι : Type} [Fintype ι] {b : MatrixSym ι}

lemma via_coeff {f : ι → ι → Seqn} {x : Chan ι}
    (e : ∀ i, x i = ∑ j, f i j) (hf : ∀ i j, T.Bd s (f i j) (total * R)) :
    (S ι).Bd s x (units ι * R) := by
  rw [funext e]
  simpa [units, sq, mul_assoc] using HScale.bd_pi_sum (fun i =>
    HScale.bd_sum (p := Finset.univ) (fun j _ => hf i j))

lemma matrix_gain (hb : ∀ i j, Rows (entry b i j) R) (g : Tone q P) :
    Smooths (test b) q (units ι * (3*R*P)) := by
  obtain ⟨_, hq⟩ := g.works
  intro x hx
  rw [mul_assoc]
  refine via_coeff ?_ (fun i j => (hb i j).comm g (hx.ok.bd.eval j))
  intro i
  simp only [clash, test, opM, gain, Pi.sub_apply]
  rw [hq.sum, Finset.sum_sub_distrib]
  exact fun j _ => ((hb i j).split (hx.ok.eval j)).1

lemma matrix_bracket (hb : ∀ i j, Rows (entry b i j) R)
    (k : Fin 3) {x : Chan ι} (hx : Full x) :
    (S ι).Bd 0 (bracket k (test b) x) (units ι * R * mass x) := by
  rw [mul_assoc]
  have hx' := (step_low k).has hx
  refine via_coeff ?_
    (fun i j => (hb i j).step k (hx.ok.bd.eval j) (hx'.eval j))
  intro i
  funext l
  simp only [bracket, step, test, opM, Pi.sub_apply, dp, Finset.sum_apply, Finset.mul_sum,
    Finset.sum_sub_distrib]

end

/-! ## From ordinary symbol bounds to summable diagonal bounds -/

abbrev Word := List (Fin 3)
def horiz (w : Word) : List (Letter 3) := w.map .inl
abbrev horizontal (a : Sym) (w : Word) := pds (horiz w) a
def fibre (a : Sym) (y : X 3) (x : X 3) := a (x, y)

/-- Symbol bounds on the derivatives we will use to verify `Rows`. -/
structure Score (a : Sym) (R : ℝ) : Prop where
  nn : 0 ≤ R
  cd : ContDiff ℝ 6 a
  per (y) : Per (fibre a y)
  low (w : Word) : w.length ≤ 5 → ∀ z, ‖horizontal a w z‖ ≤ R
  high (w : Word) : w.length ≤ 5 → ∀ i z, br z.2 * ‖pd (.inr i) (horizontal a w) z‖ ≤ R

def offset (m : Modes) := (1/2 : ℝ) • lat m
/-- Lifting factor 〈k〉 in output frequency, expressed in terms of
the (shifted) Weyl frequency argument ξ. This factor is at most
O(〈m〉〈ξ〉), so applying the vertical derivative for a Lipschitz estimate
will cost an extra power of 〈m〉. -/
def rise (m : Modes) (ξ : X 3) := br (ξ + offset m)

lemma rise_le (m : Modes) (ξ : X 3) :
    rise m ξ ≤ 2 * wt m * br ξ := by
  have h := br_shift (x := ξ + offset m) (y := ξ) (s := 1)
  rw [abs_one, Real.rpow_one, Real.rpow_one, Real.rpow_one, add_sub_cancel_left] at h
  refine h.trans ?_
  gcongr
  unfold offset
  apply (br_smul_le ..).trans
  norm_num [wt]

lemma rise_diff (m : Modes) (ξ : X 3) : DifferentiableAt ℝ (rise m) ξ := by
  unfold rise br
  simp_rw [brR_cons]
  apply (differentiableAt_len _).comp ξ (f := fun η => X.cons 1 (η + offset m))
  · fun_prop
  · exact fun h => one_ne_zero (congrFun h 0)

lemma pd_rise (m : Modes) (ξ : X 3) (i : Fin 3) : ‖pd i (rise m) ξ‖ ≤ 2 := by
  refine (norm_pd_le ..).trans ?_
  refine norm_fderiv_le_of_lip' ℝ (by norm_num) (Eventually.of_forall fun y => ?_)
  unfold rise
  exact (br_lip ..).trans (by rw [add_sub_add_right_eq_sub])

namespace Score
variable (h : Score a R)
include h

lemma lip (w : Word) (hw : w.length ≤ 5) (m : Modes) (x ξ η : X 3) :
    ‖rise m ξ • horizontal a w (x, ξ) - rise m η • horizontal a w (x, η)‖ ≤
      12 * wt m * R * ‖ξ - η‖ := by
  have hd (z) : DifferentiableAt ℝ (horizontal a w) z := by
    refine ((show CAt 6 a z from h.cd.contDiffAt).pds _ ?_).diff1
    simp only [horiz, List.length_map]
    exact_mod_cast (show 1 + w.length ≤ 6 by omega)
  let f (y) := horizontal a w (x, y)
  have hf (y) : DifferentiableAt ℝ f y :=
    (hd _).comp y (differentiableAt_const x |>.prodMk differentiableAt_id)
  rw [show 12 * wt m * R = Fintype.card (Fin 3) * (4 * wt m * R) by
    rw [Fintype.card_fin]; ring]
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (rise_diff m y).smul (hf y))
    (fun y _ => norm_fderiv_le_of_pd fun i => ?_) trivial trivial
  change ‖pd i (fun y => rise m y • f y) y‖ ≤ _
  rw [pd_smul i (rise_diff m y) (hf y)]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul]
  calc
    _ ≤ 2*R + 2*wt m*br y * ‖pd i f y‖ := by
      gcongr
      · exact pd_rise ..
      · exact h.low w hw _
      · exact (Real.norm_of_nonneg (br_pos _).le).le.trans (rise_le ..)
    _ ≤ _ := by
      have e := h.high w hw i (x, y)
      rw [pd_inr _ (hd _)] at e
      linarith only [mul_le_mul_of_nonneg_left e (wt_nonneg m),
        show R ≤ wt m * R from le_mul_of_one_le_left h.nn (one_le_wt _)]

lemma slice_eq {w : Word} (hw : w.length ≤ 5) (ξ x) :
    pds w (fibre a ξ) x = horizontal a w (x, ξ) :=
  pds_left _ (CAt.lower (show CAt 6 a _ from h.cd.contDiffAt)
    (by exact_mod_cast hw.trans (by decide : 5 ≤ 6)))

lemma slice_cBd (ξ) : CBd 5 (fibre a ξ) R where
  reg := (h.cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by decide)
  bound w hw x := by rw [h.slice_eq hw]; exact h.low w hw _

/-- Estimate a vertical difference after lifting; retain five
horizontal derivatives for decay of the spatial Fourier coefficients. -/
lemma delta (m : Modes) (ξ η : X 3) : CBdD 5
    (rise m ξ • fc (fibre a ξ) - rise m η • fc (fibre a η))
    (12 * wt m * R * ‖ξ-η‖) := by
  let f z x := rise m z • fibre a z x
  have hf z := h.slice_cBd z
  have hd z := (hf z).const_smul (rise m z)
  have hi z : MeasureTheory.Integrable (f z) (μ 3) := by
    exact integrable_μ (hd z).continuous
  rw [← fc_smul, ← fc_smul, ← fc_sub (hi ξ) (hi η)]
  refine CBdD.of_fc (((h.per ξ).const_smul _).sub ((h.per η).const_smul _)) ?_
  refine ⟨((hd ξ).sub (hd η)).reg, ?_⟩
  intro w hw x
  have hfd z : CAt w.length (f z) x := ((hd z).lower hw).cAt x
  have e z : pds w (f z) x = rise m z • horizontal a w (x, z) := by
    rw [← h.slice_eq hw]
    exact pds_clm (rise m z • ContinuousLinearMap.id ℝ ℂ) w (((hf z).lower hw).cAt x)
  change ‖pds w (fun x => f ξ x - f η x) x‖ ≤ _
  rw [pds_sub _ (hfd ξ) (hfd η), e, e]
  exact h.lip w hw m x ξ η

end Score

def base (m k : Modes) := lat k - offset m

lemma diag_base (a : Sym) (m k) : diag a m k = fc (fibre a (base m k)) m := by
  unfold diag kernel
  rw [sub_sub_cancel, lat_sub, show lat k - lat m + (1/2:ℝ) • lat m = base m k by
    unfold base offset; module]
  rfl

lemma lift_base (a : Sym) (m k) : (lift * diag a m) k =
    (rise m (base m k) • fc (fibre a (base m k))) m := by
  rw [Pi.mul_apply, diag_base, Pi.smul_apply, Complex.real_smul]
  simp only [rise, base, sub_add_cancel]
  rfl

lemma decay (h : CBdD 5 u U) (m : Modes) :
    wt m * ‖u m‖ ≤ echo m * (1024 * U) := by
  unfold echo
  rw [le_inv_mul_iff₀ (pow_pos (wt_pos m) _), ← mul_assoc, ← pow_succ]
  have e := h.bd.coord m
  change wt m ^ _ * ‖u m‖ ≤ _ at e
  norm_num at e ⊢
  exact e

-- 12288 = 12 * 4^5: Lipschitz constant, paying `decay`.

lemma Score.rows (h : Score a R) : Rows a (12288 * R) where
  nn := mul_nonneg (by norm_num) h.nn
  amp m k := by
    rw [diag_base]
    apply (decay (CBdD.of_fc (h.per _) (h.slice_cBd _)) m).trans
    exact mul_le_mul_of_nonneg_left (by linarith [h.nn]) (echo_pos _).le
  lip m k l := by
    rw [lift_base, lift_base]
    apply le_of_mul_le_mul_left _ (wt_pos m)
    apply (decay (h.delta m _ _) m).trans
    rw [show base m k - base m l = lat k - lat l by simp [base]]
    exact le_of_eq (by ring)

end

open scoped Dominance

open scoped Accelerate Matrix.Norms.Elementwise
open Set Filter Topology Torus Wave Wave.HF PDO

/-! ## Uniform estimates

It suffices now to pay for `Score` uniformly in time and across all
entries. Paying any big multiple of the ceiling gives immediate
estimates from the domination facts. Then use underspill.
-/

variable {ι : Type} [Fintype ι] {P : Plan 3} {τ : Clock}
  {A D : ℋ ℝ} {n r : ℕ∞} {B : ℋ (ℝ → MatrixSym ι)}

lemma horiz_count (w : Word) : vcount (horiz w) = 0 := by
  simp [vcount, horiz]

set_option backward.isDefEq.respectTransparency.types false in
lemma big_score {a : ℋ Sym} (h : P.Strong D 10 0 A a)
    {M : ℋ ℝ} (hM : ¬ P.g.Dom M 1) :
    Ev (Score a (|M| * |ceiling A D|)) := by
  have : Finite {w : Word // w.length ≤ 5} := List.finite_length_le _ _
  have lo : Ev (∀ w : {w : Word // w.length ≤ 5}, ∀ z,
      ‖horizontal a w z‖ ≤ |M| * |ceiling A D|) := by
    refine Ev.forall_finite.mpr fun w => Ev.forall_iff.mpr fun z => ?_
    have hw : (horiz w).length ≤ 10 := by
      simpa [horiz] using w.property.trans (by decide : 5 ≤ 10)
    have e := (h (horiz w) (by exact_mod_cast hw)).val z
    simp only [horiz_count, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one] at e
    exact (e.trans (ceiling_dom _ _ _ _ hw)).factor_big hM
  have hi : Ev (∀ w : {w : Word // w.length ≤ 5}, ∀ i z,
      br z.2 * ‖pd (.inr i) (horizontal a w) z‖ ≤ |M| * |ceiling A D|) := by
    refine Ev.forall_finite.mpr fun w => Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun z => ?_
    let l := Sum.inr i :: horiz w
    have hw : l.length ≤ 10 := by
      simp only [l, horiz, List.length_cons, List.length_map]
      omega
    have hv : vcount l = 1 := by simp [vcount, l, horiz]
    have e := (h l (by exact_mod_cast hw)).val z
    simp only [hv, Nat.cast_one, zero_sub, Real.rpow_neg_one] at e
    have e' : P.g.Dom (P.L z.2 * ‖pds l a z‖) (A * D ^ l.length) := by
      refine (e.norm.mul_left _).congr_right ?_
      evt [P.L_pos z.2] with hp
      field_simp
    evt [(e'.trans (ceiling_dom _ _ _ _ hw)).factor_big hM, P.one_le_R] with bound r
    apply le_trans _ ((Real.le_norm_self _).trans bound)
    exact mul_le_mul_of_nonneg_right
      (brR_mono (by simpa using r.trans (le_abs_self _)) _) (norm_nonneg _)
  evt [h.sy.cAt 6 le_top, h.sy.per, lo, hi] with cd per lo hi
  exact ⟨by positivity, contDiff_iff_contDiffAt.mpr cd, per,
    fun w hw => lo ⟨w, hw⟩, fun w hw => hi ⟨w, hw⟩⟩

lemma uniform_rows (hb : P.TStrong τ D n r 0 A B) (hr : 10 ≤ r) :
    ∃ R : ℋ ℝ, P.g.Dom R (ceiling A D) ∧ Ev (0 ≤ R ∧
      ∀ t ∈ τ.dom, ∀ i j, Rows (entry (B t) i j) R) := by
  have big (M : ℋ ℝ) (hM : ¬ P.g.Dom M 1) (_ : Ev (1 ≤ M)) :
      Ev (∀ t ∈ τ.dom, ∀ i j, Score (entry (B t) i j) (|M| * |ceiling A D|)) := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht =>
      Ev.forall_finite.mpr fun i => Ev.forall_finite.mpr fun j => ?_
    exact big_score (((hb.lower hr).eval t ht).entry i j) hM
  obtain ⟨M, hM, e⟩ := Gauge.Dom.underspill
    (p := fun M => ∀ t ∈ τ.dom, ∀ i j, Score (entry (B t) i j) (|M| * |ceiling A D|)) big
  refine ⟨12288 * (|M| * |ceiling A D|), by dominance only [hM], ?_⟩
  evt [e] with e
  exact ⟨by positivity, fun t ht i j => (e.2 t ht i j).rows⟩

/-- Weyl observables obey the commutator estimates uniformly. -/
public theorem uniform_response (hb : P.TStrong τ D n r 0 A B) (hr : 10 ≤ r) :
    ∃ R : ℋ ℝ, P.g.Dom R (ceiling A D) ∧ Ev (0 ≤ R ∧
      ∀ t ∈ τ.dom, Responds (test (B t)) R) := by
  obtain ⟨R, hR, e⟩ := uniform_rows hb hr
  refine ⟨units ι * (3*R), by dominance only [hR], ?_⟩
  evt [e] with e
  have hr := e.1
  have hu := units_nn ι
  refine ⟨by positivity, fun t ht => ⟨fun i x hx => ?_, fun _ _ g => ?_⟩⟩
  · exact (matrix_bracket (e.2 t ht) i hx).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hr]) hu) hx.ok.bd.nonneg)
  · rw [mul_assoc]
    exact matrix_gain (e.2 t ht) g

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Clash
