module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Microscope alignment and apertures

The annular microscope uses a model, with constant-to-leading-order
reciprocal in its working frame. Here we prove it meets the alignment
criterion even for the actual velocity (the one from the pilot). See
`O.Tensor.Scope`.

We construct two probes at each hit, tangent to the real and imaginary
parts of the velocity. The probe rates are read from one differential of
a demodulator. Everything lives at a single point.

* `Point.target` is the alignment lemma; `Fit.of_meridian` passes
  from geometric data to a suitable tilted working frame.
* `Slit` handles the radial cut and angular taper. See `Slit.arc_mask`
  and `Slit.hol_plate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Mic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc
open Lucid
open OpticK (Phase)
open Matrix
open Geo (Vec Mat)

/-! ## Inverse matrix stability -/

/-- A small perturbation preserves invertibility and inverse price. -/
theorem inverse_perturb {n R : Type} [Fintype n] [DecidableEq n] [Field R]
    [Prices R] [PriceGroup R] [PriceFinite R] [PriceMul R]
    {A B : Matrix n n R} {s t : ℝ}
    (ha : IsUnit A.det) (hp : Price s A⁻¹) (hq : Price t (B - A)) (hst : 0 < s + t) :
    IsUnit B.det ∧ Price s B⁻¹ ∧ Price (s + t + s) (B⁻¹ - A⁻¹) := by
  have hb : IsUnit B.det := by
    apply (isUnit_iff_isUnit_det B).mp
    apply mulVec_injective_iff_isUnit.mp
    intro x y e
    by_contra ne
    obtain ⟨r, hr⟩ := exists_exact (sub_ne_zero.mpr ne)
    apply hr.low
    have hk := (hp.mul hq.sub_symm).mulVec hr.price
    rw [← mulVec_mulVec, sub_mulVec, mulVec_sub B, e, sub_self, sub_zero, mulVec_mulVec,
      nonsing_inv_mul _ ha, one_mulVec] at hk
    exact hk.high (lt_add_of_pos_left _ hst)
  have ein := Matrix.inv_sub_inv (iff_of_true ((isUnit_iff_isUnit_det B).mpr hb)
    ((isUnit_iff_isUnit_det A).mpr ha))
  have key {r} (hr : Price r B⁻¹) : Price (r + t + s) (B⁻¹ - A⁻¹) := by
    rw [ein]
    exact (hr.mul hq.sub_symm).mul hp
  suffices Price s B⁻¹ from ⟨hb, this, key this⟩
  by_cases h : B⁻¹ = 0
  · exact h.symm ▸ Price.zero
  obtain ⟨r, hr⟩ := exists_exact h
  have ht := hr.sub ((key hr.price).high (by linarith only [hst]))
  rw [sub_sub_cancel] at ht
  exact hr.price.mono (hp.le ht.low)

/-! ## Velocity -/

variable [Zoom]

theorem q_bilinear (g : MF) :
    Score.Q g = fun z => KC.cvec z.2 ⬝ᵥ (g z.1)⁻¹ *ᵥ KC.cvec z.2 := by
  ext z : 1
  simp only [Score.Q, Score.form, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    by rw [mul_comm ((g z.1)⁻¹ i j), mul_assoc]; rfl

section
variable [ArcTheory] {g : MF} {z : Phase 4}

theorem difZ_Q (hol : HolAt g z.1) (hne : (g z.1).det ≠ 0) (v : Phase 4) :
    difZ (Score.Q g) z v =
      KC.cvec v.2 ⬝ᵥ (g z.1)⁻¹ *ᵥ KC.cvec z.2 +
      KC.cvec z.2 ⬝ᵥ (-((g z.1)⁻¹ * difZ g z.1 v.1 * (g z.1)⁻¹) *ᵥ KC.cvec z.2
        + (g z.1)⁻¹ *ᵥ KC.cvec v.2) := by
  have h := HasDifZ.id (x := z) (v := v)
  rw [q_bilinear]
  exact (h.snd.cvec.dotZ (((h.fst.comp hol).matrix_invZ hne).mulVecZ h.snd.cvec)).difZ

theorem dp_Q (hol : HolAt g z.1) (hne : (g z.1).det ≠ 0) :
    OpticK.dp (Score.Q g) z = ((g z.1)⁻¹ + (g z.1)⁻¹ᵀ) *ᵥ KC.cvec z.2 := by
  funext i
  rw [OpticK.dp, difZ_Q hol hne]
  have aux : KC.cvec (Pi.single i 1) = Pi.single i 1 := by
    funext k
    simp only [KC.cvec_apply, Pi.single_apply]
    split <;> simp
  dsimp only
  rw [difZ_dir_zero, mul_zero, zero_mul, neg_zero, zero_mulVec, zero_add, aux,
    single_dotProduct, one_mul, dotProduct_mulVec, dotProduct_single, mul_one, add_mulVec,
    mulVec_transpose]
  rfl

theorem dx_Q (hol : HolAt g z.1) (hne : (g z.1).det ≠ 0) (i : Fin 4) :
    OpticK.dx (Score.Q g) z i =
      KC.cvec z.2 ⬝ᵥ
        (-((g z.1)⁻¹ * difZ g z.1 (Pi.single i 1) * (g z.1)⁻¹) *ᵥ KC.cvec z.2) := by
  simp only [OpticK.dx, difZ_Q hol hne, KC.cvec_zero, zero_dotProduct, mulVec_zero,
    add_zero, zero_add]

theorem price_velocity (hol : HolAt g z.1) (hne : (g z.1).det ≠ 0) {s t u v : ℝ}
    (hp : Price s z.2) (hg : Price t (g z.1)⁻¹) (hd : ∀ i, Price u (difZ g z.1 (Pi.single i 1)))
    (hv : v ≤ t + s) (hv' : v ≤ s + (t + u + t + s)) :
    Price v (vReal (Score.Q g) z) ∧ Price v (vImag (Score.Q g) z) := by
  have p : Price v (OpticK.dp (Score.Q g) z) := by
    rw [dp_Q hol hne]
    exact ((hg.add hg.transposeZ).mulVec hp.cvec).mono hv
  have x i : Price v (OpticK.dx (Score.Q g) z i) := by
    rw [dx_Q hol hne]
    exact (hp.cvec.dotZ (((hg.mul (hd i)).mul hg).neg.mulVec hp.cvec)).mono hv'
  exact ⟨⟨fun i => (p i).re, fun i => (x i).re.neg⟩,
    ⟨fun i => (p i).im, fun i => (x i).im.neg⟩⟩

end

/-! ## Working frame -/

open Geo.Meridian (nullGram)

/-- The working frame, compared to the nominal geometry.
Here `L` denotes the Gram factor, not its square root. -/
structure Fit (N G : Mat K) (L : K) (P : ℝ) : Prop where
  det : N.det ≠ 0
  g_det : G.det ≠ 0
  ne : L ≠ 0
  metric : L • G⁻¹ = N * nullGram * Nᵀ
  price : Price (-P) N
  price_inv : Price (-3*P) N⁻¹
  g_inv : Price (-P) G⁻¹
  factor : Price 0 L

namespace Fit

variable {N G : Mat K} {L : K} {P : ℝ}

theorem price_covector (h : Fit N G L P) {p : Vec K} {b : ℝ} (hp : Price b (Nᵀ *ᵥ p)) :
    Price (-3*P + b) p := by
  simpa only [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ h.det.isUnit,
    transpose_one, one_mulVec] using h.price_inv.transposeZ.mulVec hp

private theorem nullGram_symm : (nullGram : Mat K)ᵀ = nullGram := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> rfl

theorem symm (h : Fit N G L P) : G⁻¹ᵀ = G⁻¹ := by
  apply smul_right_injective _ h.ne
  dsimp only
  rw [← transpose_smul, h.metric, transpose_mul, transpose_transpose,
    transpose_mul, nullGram_symm, ← mul_assoc]

theorem dv (h : Fit N G L P) (p : Vec K) (s : K) :
    (L / 2 * s) • N⁻¹ *ᵥ ((G⁻¹ + G⁻¹ᵀ) *ᵥ p) = s • nullGram *ᵥ (Nᵀ *ᵥ p) := by
  rw [← mulVec_smul, ← smul_mulVec, h.symm, ← two_smul K, smul_smul,
    show L / 2 * s * 2 = s * L by ring, ← smul_smul, h.metric,
    smul_mulVec, mulVec_smul, mulVec_mulVec, ← mul_assoc, ← mul_assoc,
    nonsing_inv_mul _ h.det.isUnit, one_mul, mulVec_mulVec]

theorem nominal (h : Fit N G L P) (p : Vec K) (s : K) :
    ((L / 2 * s : K) : KC) •
      KC.cmat N⁻¹ *ᵥ (((KC.cmat G)⁻¹ + (KC.cmat G)⁻¹ᵀ) *ᵥ KC.cvec p)
      = KC.cvec (s • nullGram *ᵥ (Nᵀ *ᵥ p)) := by
  rw [← h.dv, KC.cvec_smul, KC.cvec_mulVec, KC.cvec_mulVec, KC.cmat_add, KC.cmat_transpose,
    KC.cmat_inv G]

private theorem price_nullGram : Price 0 (nullGram : Mat K) := by
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first | exact Price.zero | exact Price.one.neg | exact Price.one

private theorem nullGram_basis :
    (nullGram : Mat K) *ᵥ Pi.single 0 1 = -(Pi.single 1 1) := by
  rw [mulVec_single_one]
  funext i
  fin_cases i <;> first | rfl | exact (neg_zero (G := K)).symm

private theorem cusp {q : Vec K} {b ε : ℝ} (he : ExactPrice b (q 0))
    (hc : ∀ j : Fin 4, j ≠ 0 → Price (b + ε) (q j)) :
    Price ε (KC.cvec ((q 0)⁻¹ • nullGram *ᵥ q) + KC.cvec (Pi.single 1 1)) := by
  have h : Price ε ((q 0)⁻¹ • q - Pi.single 0 1) := by
    intro i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split
    · subst i
      rw [inv_mul_cancel₀ he.ne_zero, sub_self]
      exact Price.zero
    · rename_i hi
      rw [sub_zero]
      simpa using he.inv.price.mul (hc i hi)
  have g := (price_nullGram.mulVec h).cvec
  rwa [zero_add, mulVec_sub, mulVec_smul, nullGram_basis, sub_neg_eq_add, KC.cvec_add] at g

theorem price_half (h : Fit N G L P) : Price 0 (L / 2) := by
  have a : ExactPrice 0 (2 : K) := by
    simpa only [map_ofNat] using ExactPrice.real (c := 2) two_ne_zero
  simpa using h.factor.div a.low

end Fit

/-- A single phase point, its geometry, depth-regime costs and covector.
Our scale hierarchy only needs weak separation. -/
structure Point (N G : Mat K) (L : K) (P : ℝ)
    (g : MF) (z : Phase 4) (b d ε : ℝ) : Prop extends Fit N G L P where
  hol : HolAt g z.1
  diff : Price (1000*P) (g z.1 - KC.cmat G)
  deriv : ∀ i, Price (-d/1000) (difZ g z.1 (Pi.single i 1))
  exact : ExactPrice b ((Nᵀ *ᵥ z.2) 0)
  cusp : ∀ j : Fin 4, j ≠ 0 → Price (b + ε) ((Nᵀ *ᵥ z.2) j)
  pos : 0 < ε
  small : ε ≤ P
  width : P ≤ d/100000
  radius : |b| ≤ d/100000

namespace Point

variable {N G : Mat K} {L : K} {P : ℝ}
variable {g : MF} {z : Phase 4} {b d ε : ℝ}
variable (h : Point N G L P g z b d ε)
include h

theorem price_p : Price (-3*P + b) z.2 :=
  h.toFit.price_covector fun j =>
    if hj : j = 0 then hj.symm ▸ h.exact.price
    else (h.cusp j hj).mono (le_add_of_nonneg_right h.pos.le)

theorem inv : (g z.1).det ≠ 0 ∧ Price (-P) (g z.1)⁻¹ ∧
    Price (-P + 1000*P + -P) ((g z.1)⁻¹ - (KC.cmat G)⁻¹) := by
  have ha : IsUnit (KC.cmat G).det := by
    rw [← KC.c_det, isUnit_iff_ne_zero, Ne, KC.ofK_eq_zero]
    exact h.g_det
  have hp : Price (-P) (KC.cmat G)⁻¹ := by
    rw [← KC.cmat_inv]
    exact h.g_inv.cmat
  rw [← isUnit_iff_ne_zero]
  exact inverse_perturb ha hp h.diff (by linarith only [h.pos, h.small])

variable [ArcTheory]

theorem velocity : Price (-d/500) (vReal (Score.Q g) z) ∧
    Price (-d/500) (vImag (Score.Q g) z) := by
  apply price_velocity h.hol h.inv.1 h.price_p h.inv.2.1 h.deriv <;>
    linarith only [h.pos, h.small, h.width, (abs_le.mp h.radius).1]

/-- The central alignment: normalized velocity points along minus
the second coordinate of the frame. -/
theorem normalized {s : K} (hs : s = ((Nᵀ *ᵥ z.2) 0)⁻¹) :
    Price ε (((L / 2 * s : K) : KC) • KC.cmat N⁻¹ *ᵥ OpticK.dp (Score.Q g) z
      + KC.cvec (Pi.single 1 1)) := by
  have hk : Price ε (KC.cvec (s • nullGram *ᵥ (Nᵀ *ᵥ z.2)) + KC.cvec (Pi.single 1 1)) :=
    hs.symm ▸ Fit.cusp h.exact h.cusp
  have ps : Price (-b) s := hs.symm ▸ h.exact.inv.price
  have diff := h.inv.2.2
  have dk := (h.toFit.price_half.mul ps).ofK.smul (h.price_inv.cmat.mulVec
    ((diff.add diff.transposeZ).mulVec h.price_p.cvec))
  have le : ε ≤ 0 + -b + (-3 * P + (-P + 1000 * P + -P + (-3 * P + b))) := by
    linarith only [h.pos, h.small]
  rw [transpose_sub, sub_add_sub_comm, sub_mulVec, mulVec_sub, smul_sub, h.toFit.nominal,
    ← dp_Q h.hol h.inv.1] at dk
  simpa only [← add_assoc, sub_add_cancel] using (dk.mono le).add hk

end Point

/-! ## Probe design and rate -/

open scoped ComplexConjugate

/-- A local oscillator. -/
structure Wave (f : K4 → KC) (x : K4) (w : ℝ) (N : Mat K) (m : Vec K) : Prop where
  unit : ∀ y ∈ disc w x, (f y).abs = 1
  hol : HolAt f x
  deriv : ∀ u, difZ f x (N *ᵥ u) = KC.I * ↑(m ⬝ᵥ u) * f x

/-- A test matching the oscillator, on the given window. -/
structure Lens (f : K4 → KC) (z : Phase 4) (w : ℝ) (p : Probe) : Prop where
  near : ∀ a ∈ delta, p.γ a ∈ disc w z
  mode : ∀ a, p.u a = conj (f (p.γ a).1) * f z.1

def beam (f : K4 → KC) (z v : Phase 4) : Probe where
  γ a := z + a • v
  u a := conj (f (z + a • v).1) * f z.1

theorem beam_zero (f : K4 → KC) (z v : Phase 4) : (beam f z v).γ 0 = z := by simp [beam]

theorem beam_dif (f : K4 → KC) (z v : Phase 4) : HasDifZ (beam f z v).γ 0 1 v := by
  simpa only [zero_smul, one_smul, add_zero, zero_add] using!
    (HasDifZ.const z).add ((HasDifZ.id (x := 0) (v := 1)).smul (HasDifZ.const v))

theorem beam_lens {v : Phase 4} {w : ℝ} (hv : High w v) (f : K4 → KC) (z : Phase 4) :
    Lens f z w (beam f z v) where
  mode _ := rfl
  near a ha := by
    rw [mem_disc]
    change High w (z + a • v - z)
    rw [add_sub_cancel_left]
    simpa using (mem_delta.mp ha).smul hv

namespace Wave

variable {z : Phase 4} {w : ℝ} {f : K4 → KC} {N : Mat K} {m : Vec K}
variable (hf : Wave f z.1 w N m)
include hf

theorem one : conj (f z.1) * f z.1 = 1 := by
  rw [mul_comm, KC.mul_conj, ← KC.sq_abs, hf.unit _ mem_disc_self, one_pow, KC.ofK_one]

private def conjugate : KC →ₗ[K] KC where
  toFun := conj
  map_add' := map_add conj
  map_smul' a b := by
    simp only [KC.smul_def, map_mul, KC.conj_ofK, RingHom.id_apply]

theorem valid [ArcTheory] {Ω : Set (Phase 4)} {v : Phase 4}
    (hv : High w v) (hΩ : disc w z ⊆ Ω) :
    (beam f z v).Valid Ω z := by
  have arc : Arc (beam f z v).γ := (Arc.const _).add (Arc.id.smul (Arc.const _))
  have lens := beam_lens hv f z
  refine ⟨arc, fun a ha => hΩ (lens.near a ha), beam_zero .., ?_, ?_, ?_⟩
  · rw [lens.mode, beam_zero, hf.one]
  · intro a ha
    rw [lens.mode, ← price_norm_iff, KC.abs_mul, KC.abs_conj,
      hf.unit _ (mem_disc.mpr (mem_disc.mp (lens.near a ha)).fst),
      hf.unit _ mem_disc_self, one_mul]
    exact Price.one
  · have hγ := (arc.atZ zero_mem_delta).fst
    have hf' : HolAt (fun a => f ((beam f z v).γ a).1) 0 := by
      apply HolAt.comp _ hγ
      rw [beam_zero]
      exact hf.hol
    exact (hf'.linear conjugate).mul (.const _)

theorem rate [ArcTheory] (hn : N.det ≠ 0) (v : Phase 4) :
    (beam f z v).rate = -KC.I * (KC.cvec m ⬝ᵥ KC.cmat N⁻¹ *ᵥ KC.cvec v.1) := by
  have hf0 : HolAt f ((beam f z v).γ 0).1 := by rw [beam_zero]; exact hf.hol
  have dg := (((beam_dif f z v).fst.comp hf0).linear conjugate).mul (HasDifZ.const (f z.1))
  rw [mul_zero, add_zero, beam_zero] at dg
  have e : (beam f z v).rate = conj (difZ f z.1 v.1) * f z.1 := dg.difZ
  have d := hf.deriv (N⁻¹ *ᵥ v.1)
  rw [mulVec_mulVec, mul_nonsing_inv _ hn.isUnit, one_mulVec] at d
  rw [e, d, map_mul, mul_assoc, hf.one, mul_one, map_mul, KC.conj_I, KC.conj_ofK,
    KC.c_dotProduct, KC.cvec_mulVec]

end Wave

/-! ## Two probes -/

private theorem split_dp (Q : OH) (z : Phase 4) :
    OpticK.dp Q z = KC.cvec (vReal Q z).1 + KC.I • KC.cvec (vImag Q z).1 := by
  funext i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm KC.I]
  exact (KC.re_add_im _).symm

namespace Wave

variable {z : Phase 4} {w : ℝ} {f : K4 → KC} {N : Mat K} {m : Vec K}
variable (hf : Wave f z.1 w N m)
variable [ArcTheory]
include hf

theorem scaled (hn : N.det ≠ 0) (t : K) (v : Phase 4) :
    (beam f z (t • v)).rate =
      ↑t * (-KC.I * (KC.cvec m ⬝ᵥ KC.cmat N⁻¹ *ᵥ KC.cvec v.1)) := by
  rw [hf.rate hn, Prod.smul_fst, KC.cvec_smul, mulVec_smul, dotProduct_smul,
    smul_eq_mul, mul_left_comm]

theorem combined (hn : N.det ≠ 0) (t : K) (Q : OH) :
    (beam f z (t • vReal Q z)).rate + KC.I * (beam f z (t • vImag Q z)).rate =
      ↑t * (-KC.I * (KC.cvec m ⬝ᵥ KC.cmat N⁻¹ *ᵥ OpticK.dp Q z)) := by
  rw [hf.scaled hn, hf.scaled hn, split_dp, mulVec_add, mulVec_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul, mul_add, mul_add]
  rw [mul_left_comm KC.I, mul_left_comm KC.I]

theorem target {Q : OH} {t : K} {T : Set Probe} {Ω : Set (Phase 4)} {r : KC} {ε : ℝ}
    (hn : N.det ≠ 0)
    (window : disc w z ⊆ Ω)
    (test : ∀ p, Lens f z w p → p ∈ T)
    (ht : t ≠ 0)
    (hv : High w (t • vReal Q z) ∧ High w (t • vImag Q z))
    (hr : r ≠ 0)
    (hp : Price ε (r / ↑t))
    (key : Price ε (1 + r * (-KC.I * (KC.cvec m ⬝ᵥ KC.cmat N⁻¹ *ᵥ OpticK.dp Q z)))) :
    Scope.Target T Ω z r Q ε := by
  let v (b : Bool) := t • (if b then vReal Q z else vImag Q z)
  let a (b : Bool) := if b then r / ↑t else r / ↑t * KC.I
  have hvt : ∀ b, High w (v b)
    | true => hv.1
    | false => hv.2
  have tn : (t : KC) ≠ 0 := (KC.ofK_eq_zero _).not.mpr ht
  apply Scope.Target.of_span (fun b => beam f z (v b)) a hr
  · exact fun b => test _ (beam_lens (hvt b) _ _)
  · exact fun b => hf.valid (hvt b) window
  · rintro (_|_)
    · simpa only [add_zero] using! hp.mul Price.I
    · exact hp
  · intro L
    rw [Fintype.sum_bool, atX_eq]
    have dir (w) : (beam f z w).dir = w := (beam_dif f z w).difZ
    simp only [v, a, ite_true, Bool.false_eq_true, ite_false, dir, map_smul, KC.smul_def]
    rw [mul_assoc (r / _), mul_left_comm KC.I, ← mul_add, ← mul_add, ← mul_assoc,
      div_mul_cancel₀ _ tn]
  · rw [Fintype.sum_bool]
    simp only [v, a, ite_true, Bool.false_eq_true, ite_false]
    rwa [mul_assoc, ← mul_add, hf.combined hn, ← mul_assoc, div_mul_cancel₀ _ tn]

end Wave

namespace Point

variable {N G : Mat K} {L : K} {P : ℝ}
variable {g : MF} {z : Phase 4} {b d ε : ℝ}
variable (h : Point N G L P g z b d ε)
include h

variable [ArcTheory] {m : Vec K} {s r₀ : K}

/-- Model reciprocal contracts for the actual velocity. -/
theorem key
    (hs : s = ((Nᵀ *ᵥ z.2) 0)⁻¹)
    (hm : Price 0 (r₀ • m)) (ha : Price ε (r₀ * m 1 - 1)) :
    Price ε (1 + (KC.I * ↑(L / 2 * s) * ↑r₀) *
      (-KC.I * (KC.cvec m ⬝ᵥ KC.cmat N⁻¹ *ᵥ OpticK.dp (Score.Q g) z))) := by
  have he := hm.cvec.dotZ (h.normalized hs)
  rw [zero_add, dotProduct_add, ← KC.c_dotProduct, dotProduct_single, mul_one,
    Pi.smul_apply, smul_eq_mul, KC.cvec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at he
  have hk := he.sub ha.ofK
  rw [KC.ofK_sub, KC.ofK_one, sub_sub_eq_add_sub, add_right_comm,
    add_sub_cancel_right, add_comm _ 1] at hk
  rw [mul_assoc KC.I, mul_assoc KC.I, mul_left_comm KC.I, ← mul_assoc KC.I,
    mul_neg, KC.I_mul_I, neg_neg, one_mul, mul_comm _ (r₀ : KC), mul_assoc]
  exact hk

theorem target
    {w : ℝ} {f : K4 → KC} {T : Set Probe} {Ω : Set (Phase 4)}
    (hf : Wave f z.1 w N m)
    (window : disc w z ⊆ Ω)
    (test : ∀ p, Lens f z w p → p ∈ T)
    (hs : s = ((Nᵀ *ᵥ z.2) 0)⁻¹)
    (hr : Price (w + d/100) r₀)
    (hm : Price 0 (r₀ • m))
    (ha : Price ε (r₀ * m 1 - 1)) :
    Scope.Target T Ω z (KC.I * ↑(L / 2 * s) * ↑r₀) (Score.Q g) ε := by
  have ht := ExactPrice.mon (w + d/250)
  have hk := h.key hs hm ha
  refine hf.target h.det window test ht.ne_zero ?_ ?_ ?_ hk
  · have hw : w < w + d/250 + -d/500 := by linarith only [h.pos, h.small, h.width]
    exact ⟨(ht.price.smul h.velocity.1).high hw, (ht.price.smul h.velocity.2).high hw⟩
  · intro e
    rw [e, zero_mul, add_zero] at hk
    exact ExactPrice.one.low (hk.high h.pos)
  · have ps : Price (-b) s := hs.symm ▸ h.exact.inv.price
    exact (((Price.I.mul (h.toFit.price_half.mul ps).ofK).mul hr.ofK).div ht.ofK.low).mono
      (by linarith only [h.pos, h.small, h.width, (abs_le.mp h.radius).2])

end Point

/-! ## Fitting from a meridian

The geometric data furnishes a meridian frame. Here is the algebra for
applying an additional pitch scale.
-/

/-- Pitch dial of the working frame, a conformal Lorentz boost. -/
def wheel {R : Type} [Field R] (x : R) : Mat R :=
  diagonal ![1, x^2, x, x]

namespace Fit

private theorem conformal (x : K) :
    wheel x * nullGram * (wheel x)ᵀ = x^2 • nullGram := by
  unfold wheel
  rw [diagonal_transpose]
  ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [nullGram, sq]

private theorem basis {M G : Mat K} (e : G⁻¹ = M * nullGram * Mᵀ) (x t : K) :
    (t*x)^2 • G⁻¹ =
      (t • M * wheel x) * nullGram * (t • M * wheel x)ᵀ := by
  rw [transpose_mul, ← mul_assoc, mul_assoc (t • M), mul_assoc (t • M), conformal,
    e, transpose_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, smul_smul, smul_smul]
  congr 1
  ring

theorem price_wheel {x : K} (h : Price 0 x) : Price 0 (wheel x) := by
  have hx : Price 0 (x^2) := by simpa only [sq, zero_add] using h.mul h
  intro i j
  rw [wheel, diagonal_apply]
  split
  · fin_cases i
    · exact Price.one
    · exact hx
    · exact h
    · exact h
  · exact Price.zero

theorem of_meridian {M G : Mat K} {x t : K} {P δ : ℝ}
    (hδ : 0 ≤ δ) (hd : δ ≤ P/4) (hx : ExactPrice P x)
    (ht : Price (-δ) t) (hl : Low δ t)
    (hm : Price 0 M) (e : G⁻¹ = M * nullGram * Mᵀ)
    (hg : Price (-δ) G) (hn : G.det ≠ 0) :
    Fit (t • M * wheel x) G ((t*x)^2) P := by
  let N := t • M * wheel x
  let L := (t*x)^2
  have metric : L • G⁻¹ = N * nullGram * Nᵀ := basis e _ _
  have il : Low (δ + P + (δ + P)) L := by
    unfold L
    rw [sq]
    exact (hl.mul hx.low).mul (hl.mul hx.low)
  have inv : N * (L⁻¹ • (nullGram * Nᵀ * G)) = 1 := by
    rw [Matrix.mul_smul, ← mul_assoc, ← mul_assoc, ← metric, Matrix.smul_mul,
      inv_smul_smul₀ il.ne_zero, nonsing_inv_mul _ hn.isUnit]
  have hP : 0 ≤ P := by linarith only [hd, hδ]
  have hp : Price (-δ) N := by
    unfold N
    simpa using (ht.smul hm).mul (price_wheel (hx.price.mono hP))
  refine ⟨det_ne_zero_of_right_inverse inv, hn, il.ne_zero, metric,
    hp.mono (by linarith only [hδ, hd]), ?_, ?_, ?_⟩
  · change Price _ N⁻¹
    rw [inv_eq_right_inv inv]
    exact (il.inv.smul ((price_nullGram.mul hp.transposeZ).mul hg)).mono
      (by linarith only [hd])
  · rw [e]
    exact ((hm.mul price_nullGram).mul hm.transposeZ).mono (by linarith only [hP])
  · rw [sq]
    exact ((ht.mul hx.price).mul (ht.mul hx.price)).mono (by linarith only [hd, hδ])

end Fit

end

/-!
## Aperture cutoffs

Core angular-radial mechanism of the optical iris. We work on a cone
in momentum space; `q` is the covector in the working frame.
The cutoff has a radial gap and a crown taper. On all the allowed
radial levels, it is exactly homogeneous.

The arc tests matter on certain paths going beyond ordinary holomorphy
scales, in particular for conormal estimates. Our criteria use prices on
the *paths*, including paths entering the taper. This allows a
real-renderable formula from the outset.
-/

section
namespace Slit
open ZoomCalc Ultra Filter

section

variable {R : Type} [Field R]

/-- Round off at scale one. -/
def clip (θ : R → R) (x : R) : R := θ (2 - x ^ 2)

/-- Radial cut on the leading component. -/
def ringlet (θ : R → R) (r x : R) : R :=
  clip θ (x * r) * (1 - clip θ (x / r))

def crown (θ : R → R) (s : R) (q : Fin 4 → R) : R :=
  ∏ j ∈ Finset.univ.erase 0, clip θ (q j / q 0 / s)

/-- Angular cutoff. -/
def mask (θ : R → R) (r s : R) (q : Fin 4 → R) : R :=
  ringlet θ r (q 0) * crown θ s q

end

variable [Zoom]
local notation "θ" => K.smoothTransition
local notation "θR" => Real.smoothTransition

/-! ## One cutoff -/

section
variable {x : K}

theorem clip_neg (x : K) : clip θ (-x) = clip θ x := by rw [clip, clip, neg_sq]

theorem price_clip (x : K) : Price 0 (clip θ x) := Price.smoothTransition _

theorem clip_eq_one (h : |x| ≤ 1) : clip θ x = 1 := by
  apply K.smoothTransition.one_of_one_le
  have : x ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa)
  linarith only [this]

theorem clip_small (h : High 0 x) : clip θ x = 1 :=
  clip_eq_one ((h.abs_lt ExactPrice.one.low).le.trans_eq abs_one)

theorem clip_bound (h : clip θ x ≠ 0) : |x| ≤ 3/2 := by
  by_contra! e
  apply h
  apply K.smoothTransition.zero_of_nonpos
  have : (3/2)^2 ≤ x^2 := sq_le_sq.mpr (by rw [abs_of_pos (by norm_num)]; exact e.le)
  linarith only [this]

theorem clip_price (h : clip θ x ≠ 0) : Price 0 x := by
  have hr : Price 0 (3/2 : K) := by
    simpa only [map_div₀, map_ofNat] using Price.real (3/2)
  exact hr.of_abs_le ((clip_bound h).trans (le_abs_self _))

theorem arc_clip [ElemTheory] {f : K → K} (hf : Arc f) (hp : ∀ t ∈ delta, Price 0 (f t)) :
    Arc (fun t => clip θ (f t)) := by
  simp only [clip, sq]
  have g t (ht : t ∈ delta) : Price 0 (2 - f t * f t) :=
    (Price.ofNat 2).sub (by simpa using (hp t ht).mul (hp t ht))
  exact ((Arc.const _).sub (hf.mul hf)).smoothTransition
    (fun t ht => (g t ht).sub (g _ zero_mem_delta))

theorem arc_clip' [ElemTheory] {f : K → K} (hf : Arc f)
    {p : ℝ} (hp : ∀ t ∈ delta, ExactPrice p (f t)) :
    Arc (fun t => clip θ (f t)) := by
  by_cases h : 0 ≤ p
  · exact arc_clip hf (fun t ht => (hp t ht).price.mono h)
  apply (Arc.const 0).congr
  intro t ht
  exact (not_ne_iff.mp fun ne => h ((clip_price ne).le (hp t ht).low)).symm

theorem reads_clip {X : Hy ℝ} (hx : Reads x X) : Reads (clip θ x) (clip θR X) :=
  ((Reads.ofNat 2).sub (hx.pow 2)).smoothTransition

end

/-! ## Radial factor -/

section
variable {r x : K} {R b : ℝ}

theorem ringlet_neg (r x : K) : ringlet θ r (-x) = ringlet θ r x := by
  rw [ringlet, ringlet, neg_mul, neg_div, clip_neg, clip_neg]

theorem price_ringlet (r x : K) : Price 0 (ringlet θ r x) := by
  unfold ringlet
  simpa using (price_clip (x * r)).mul (Price.one.sub (price_clip (x / r)))

theorem ringlet_support (hr : ExactPrice R r) (hm : ringlet θ r x ≠ 0) :
    ∃ b, |b| ≤ R ∧ ExactPrice b x := by
  rw [ringlet, mul_ne_zero_iff, sub_ne_zero] at hm
  have h : Low R x := by
    intro hi
    apply hm.2
    exact (clip_small (by simpa using hi.div hr.low)).symm
  obtain ⟨b, hb⟩ := exists_exact h.ne_zero
  have g : 0 ≤ b + R := (clip_price hm.1).le (hb.mul hr).low
  exact ⟨b, abs_le.mpr ⟨by linarith only [g], hb.price.le h⟩, hb⟩

theorem ringlet_core (hr : ExactPrice R r) (hx : ExactPrice b x) (hb : |b| < R) :
    ringlet θ r x = 1 := by
  obtain ⟨hn, hp⟩ := abs_lt.mp hb
  have hy : clip θ (x / r) = 0 := by
    by_contra ne
    exact (sub_neg.mpr hp).not_ge ((clip_price ne).le (hx.div hr).low)
  rw [ringlet, hy, sub_zero, mul_one]
  exact clip_small ((hx.mul hr).price.high (by linarith only [hn]))

theorem arc_ringlet [ArcTheory] [ElemTheory] (hr : ExactPrice R r) {f : K → K} (hf : Arc f)
    (hx : ∀ t ∈ delta, ExactPrice b (f t)) : Arc (fun t => ringlet θ r (f t)) :=
  (arc_clip' (hf.mul (.const r)) (fun t ht => (hx t ht).mul hr)).mul
    ((Arc.const 1).sub (arc_clip' (hf.div (.const r) (fun _ _ => hr.price) hr.low)
      (fun t ht => (hx t ht).div hr)))

theorem reads_ringlet {r' x' : Hy ℝ} (hr : Reads r r') (hne : r ≠ 0) (hx : Reads x x') :
    Reads (ringlet θ r x) (ringlet θR r' x') :=
  (reads_clip (hx.mul hr)).mul (Reads.one.sub (reads_clip (hx.div hr hne)))

theorem ringlet_zero (r : K) : ringlet θ r 0 = 0 := by
  rw [ringlet, zero_div, clip_small High.zero, sub_self, mul_zero]

theorem raw_ringlet_zero {r' x' : Hy ℝ} (hr : Reads r r') (hne : r ≠ 0)
    (hx : Reads (0 : K) x') : Ev (ringlet θR r' x' = 0) := by
  refine ((hx.div hr hne).abs.ev_lt Reads.one (by simp)).mono ?_
  intro _ e
  have g : clip θR (x' / r') = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have : (x' / r')^2 ≤ 1^2 := sq_le_sq.mpr (e.le.trans_eq abs_one.symm)
    linarith only [this]
  rw [ringlet, g, sub_self, mul_zero]

end

/-! ## Angular factor -/

variable {s : K} {S b : ℝ} {q : Fin 4 → K}

theorem crown_smul {d : K} (hd : d ≠ 0) (s : K) (q : Fin 4 → K) :
    crown θ s (d • q) = crown θ s q := by
  simp only [crown, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hd]

theorem price_crown (s : K) (q : Fin 4 → K) : Price 0 (crown θ s q) := by
  unfold crown
  rw [show (0 : ℝ) = ∑ _j ∈ Finset.univ.erase (0 : Fin 4), (0 : ℝ) by simp]
  exact Price.prod (fun _ _ => price_clip _)

theorem crown_support (hs : ExactPrice S s) (hq : ExactPrice b (q 0))
    (hm : crown θ s q ≠ 0) (j : Fin 4) (hj : j ≠ 0) : Price (b+S) (q j) := by
  rw [crown, Finset.prod_ne_zero_iff] at hm
  have e := clip_price (hm j (by simpa))
  have g := (e.mul hs.price).mul hq.price
  rwa [zero_add, add_comm, div_mul_cancel₀ _ hs.ne_zero, div_mul_cancel₀ _ hq.ne_zero] at g

theorem crown_core (hs : ExactPrice S s) (hq : ExactPrice b (q 0))
    (hc : ∀ j, j ≠ 0 → High (b+S) (q j)) : crown θ s q = 1 := by
  unfold crown
  refine Finset.prod_eq_one (fun j hj => clip_small ?_)
  simpa using ((hc j (Finset.mem_erase.mp hj).1).div hq.low).div hs.low

theorem arc_crown [ArcTheory] [ElemTheory] (hs : ExactPrice S s)
    {f : K → Fin 4 → K} (hf : Arc f)
    (hx : ∀ t ∈ delta, ExactPrice b (f t 0))
    (hc : ∀ t ∈ delta, ∀ j, j ≠ 0 → Price (b+S) (f t j)) :
    Arc (fun t => crown θ s (f t)) := by
  unfold crown
  refine Arc.prod_finset (fun j hj => arc_clip ?_ (fun t ht => ?_))
  · exact ((hf j).div (hf 0) (fun t ht => (hx t ht).price)
      (hx _ zero_mem_delta).low).div (.const s) (fun _ _ => hs.price) hs.low
  · simpa using ((hc t ht j (Finset.mem_erase.mp hj).1).div (hx t ht).low).div hs.low

theorem reads_crown {s' : Hy ℝ} {q' : Hy (Fin 4 → ℝ)}
    (hs : Reads s s') (hne : s ≠ 0) (hq : Reads q q') (hn : q 0 ≠ 0) :
    Reads (crown θ s q) (crown θR s' q') := by
  unfold crown
  exact Reads.finsetProd (fun j _ => reads_clip (((hq j).div (hq 0) hn).div hs hne))

/-! ## Both factors; reciprocal -/

variable {r : K} {R : ℝ}

theorem price_mask (r s : K) (q : Fin 4 → K) : Price 0 (mask θ r s q) := by
  unfold mask
  simpa using (price_ringlet r (q 0)).mul (price_crown s q)

theorem mask_neg (r s : K) (q : Fin 4 → K) : mask θ r s (-q) = mask θ r s q := by
  unfold mask
  rw [Pi.neg_apply, ringlet_neg, ← neg_one_smul K q, crown_smul (by simp)]

theorem mask_support (hr : ExactPrice R r) (hs : ExactPrice S s)
    (hm : mask θ r s q ≠ 0) :
    ∃ b, |b| ≤ R ∧ ExactPrice b (q 0) ∧ ∀ j, j ≠ 0 → Price (b+S) (q j) := by
  rw [mask, mul_ne_zero_iff] at hm
  obtain ⟨b, h, e⟩ := ringlet_support hr hm.1
  exact ⟨b, h, e, crown_support hs e hm.2⟩

theorem mask_core (hr : ExactPrice R r) (hs : ExactPrice S s)
    (hq : ExactPrice b (q 0)) (hb : |b| < R)
    (hc : ∀ j, j ≠ 0 → High (b+S) (q j)) : mask θ r s q = 1 := by
  rw [mask, ringlet_core hr hq hb, crown_core hs hq hc, one_mul]

theorem price_recip (hr : ExactPrice R r) (s : K) (q : Fin 4 → K) :
    Price (-R) (mask θ r s q / q 0) := by
  by_cases e : mask θ r s q = 0
  · rw [e, zero_div]
    exact Price.zero
  rw [← Ne.eq_def, mask, mul_ne_zero_iff] at e
  obtain ⟨b, h, hx⟩ := ringlet_support hr e.1
  simpa using (price_mask r s q).div (hx.low.mono (abs_le.mp h).2)

theorem mask_smul (hr : ExactPrice R r) (hs : ExactPrice S s)
    (hp : Price (-b) q) (hl : Low b q) (hS : 0 ≤ S)
    {d : K} {D : ℝ} (hd : ExactPrice D d) (hb : |D| + b < R) :
    mask θ r s (d • q) = mask θ r s q := by
  rw [mask, mask, crown_smul hd.ne_zero, Pi.smul_apply, smul_eq_mul]
  by_cases hz : q 0 = 0
  · rw [hz, mul_zero]
  by_cases hc : crown θ s q = 0
  · rw [hc, mul_zero, mul_zero]
  obtain ⟨a, hx⟩ := exists_exact hz
  have hv : Price a q := by
    intro j
    by_cases hj : j = 0
    · exact hj.symm ▸ hx.price
    exact (crown_support hs hx hc j hj).mono (le_add_of_nonneg_right hS)
  have ha : |a| ≤ b := abs_le.mpr ⟨(hp 0).le hx.low, hv.le hl⟩
  have ha' : |D+a| < R :=
    lt_of_le_of_lt ((abs_add_le ..).trans (by gcongr)) hb
  rw [ringlet_core hr (hd.mul hx) ha', ringlet_core hr hx (by linarith only [ha, hb, abs_nonneg D])]

theorem reads_mask {r' s' : Hy ℝ} {q' : Hy (Fin 4 → ℝ)}
    (hr : Reads r r') (hs : Reads s s') (hne : r ≠ 0) (hne' : s ≠ 0) (hq : Reads q q') :
    Reads (mask θ r s q) (mask θR r' s' q') ∧
    Reads (mask θ r s q / q 0) (mask θR r' s' q' / q' 0) := by
  by_cases e : q 0 = 0
  · unfold mask
    rw [e, ringlet_zero, zero_mul, zero_div]
    have ev := raw_ringlet_zero hr hne (e ▸ hq 0)
    exact ⟨Reads.zero.congr (ev.mono fun h => by rw [h, zero_mul]),
      Reads.zero.congr (ev.mono fun h => by rw [h, zero_mul, zero_div])⟩
  · have h := (reads_ringlet hr hne (hq 0)).mul (reads_crown hs hne' hq e)
    exact ⟨h, h.div (hq 0) e⟩

section
variable [ElemTheory] [ArcTheory]

/-- Angular-arc test. We just need a width for *increments* of the
off-axis components, even in the taper. -/
theorem arc_mask (hr : ExactPrice R r) (hs : ExactPrice S s)
    {f : K → Fin 4 → K} (hf : Arc f)
    (hx : ∀ t ∈ delta, ExactPrice b (f t 0))
    (hd : ∀ t ∈ delta, ∀ j, j ≠ 0 → Price (b+S) (f t j - f 0 j)) :
    Arc (fun t => mask θ r s (f t)) ∧
    Arc (fun t => mask θ r s (f t) / f t 0) := by
  suffices hm : Arc (fun t => mask θ r s (f t)) from
    ⟨hm, hm.div (hf 0) (fun t ht => (hx t ht).price) (hx _ zero_mem_delta).low⟩
  refine (arc_ringlet hr (hf 0) hx).mul ?_
  by_cases z : ∀ t ∈ delta, crown θ s (f t) = 0
  · exact (Arc.const 0).congr (fun _ ht => (z _ ht).symm)
  · push Not at z
    obtain ⟨t, ht, ne⟩ := z
    refine arc_crown hs hf hx fun u hu j hj => ?_
    have h := crown_support hs (hx t ht) ne j hj
    have g := ((hd u hu j hj).sub_trans (hd t ht j hj).sub_symm).add h
    rwa [sub_add_cancel] at g

end

end Slit
end

namespace Slit
open ZoomCalc Ultra Filter
open Matrix
open OpticK (Phase)
open Geo (Vec Mat)

/-! ## Apertures on phase space

Besides the radial gap and angular taper, we use a scalar depth gate.
Here are both masks, and their criteria.
-/

section

variable {R : Type} [Field R]

def plate (θ : R → R) (r s x : R) (q : Vec R) : R :=
  clip θ x * mask θ r s q

def reciprocal (θ : R → R) (r s x : R) (q : Vec R) : R :=
  clip θ x * (mask θ r s q / q 0)

end

variable [Zoom]
local notation "θ" => K.smoothTransition
local notation "θR" => Real.smoothTransition

section

variable {r s : K} {R S : ℝ}

theorem price_plate (r s x : K) (q : Vec K) : Price 0 (plate θ r s x q) := by
  unfold plate
  simpa using (price_clip x).mul (price_mask r s q)

theorem price_reciprocal (hr : ExactPrice R r) (s x : K) (q : Vec K) :
    Price (-R) (reciprocal θ r s x q) := by
  unfold reciprocal
  simpa using (price_clip x).mul (price_recip hr s q)

theorem arc_plate [ElemTheory] [ArcTheory]
    (hr : ExactPrice R r) (hs : ExactPrice S s)
    {x : K → K} {q : K → Vec K} {b : ℝ}
    (hx : Arc (fun t => clip θ (x t)))
    (hq : Arc q) (hb : ∀ t ∈ delta, ExactPrice b (q t 0))
    (hd : ∀ t ∈ delta, ∀ j, j ≠ 0 → Price (b+S) (q t j - q 0 j)) :
    Arc (fun t => plate θ r s (x t) (q t)) ∧
    Arc (fun t => reciprocal θ r s (x t) (q t)) :=
  let h := arc_mask hr hs hq hb hd
  ⟨hx.mul h.1, hx.mul h.2⟩

theorem reads_plate {r' s' x' : Hy ℝ} {q' : Hy (Vec ℝ)} {x : K} {q : Vec K}
    (hr : Reads r r') (hs : Reads s s') (hne : r ≠ 0) (hne' : s ≠ 0)
    (hx : Reads x x') (hq : |x| ≤ 3/2 → Reads q q') :
    Reads (plate θ r s x q) (plate θR r' s' x' q') ∧
    Reads (reciprocal θ r s x q) (reciprocal θR r' s' x' q') := by
  unfold plate reciprocal
  by_cases h : |x| ≤ 3/2
  · have hm := reads_mask hr hs hne hne' (hq h)
    exact ⟨(reads_clip hx).mul hm.1, (reads_clip hx).mul hm.2⟩
  · have hx' : clip θ x = 0 := not_ne_iff.mp (fun ne => h (clip_bound ne))
    have ev : Ev (clip θR x' = 0) := by
      have g : Reads (3/2 : K) (3/2) := (Reads.ofNat 3).div (Reads.ofNat 2) two_ne_zero
      refine (g.ev_lt hx.abs (not_le.mp h)).mono ?_
      intro _ e
      apply Real.smoothTransition.zero_of_nonpos
      have : (3/2)^2 ≤ x'^2 := sq_le_sq.mpr (by rw [abs_of_pos (by norm_num)]; exact e.le)
      linarith only [this]
    rw [hx', zero_mul, zero_mul]
    exact ⟨Reads.zero.congr (ev.mono fun h => by rw [h, zero_mul]),
      Reads.zero.congr (ev.mono fun h => by rw [h, zero_mul])⟩

end

/-- Framed covector. -/
def cov (N : K4 → Mat K) (z : Phase 4) : K4 := (N z.1)ᵀ *ᵥ z.2

/-- Chart and price control of frame on a neighborhood. -/
structure Scene (C : ℝ) (N : K4 → Mat K) (x : K4) : Prop where
  nonneg : 0 ≤ C
  hol : Hol N (disc C x)
  price : ∀ y ∈ disc C x, Price (-C) (N y)
  det : (N x).det ≠ 0
  price_inv : Price (-C) (N x)⁻¹

namespace Scene

variable {C : ℝ} {N : K4 → Mat K} {z : Phase 4}
variable (h : Scene C N z.1)
include h

theorem cost {b : ℝ} (hp : Price b z.2) : Price (-C + b) (cov N z) :=
  (h.price _ mem_disc_self).transposeZ.mulVec hp

theorem expense {b : ℝ} (hq : Price b (cov N z)) : Price (-C + b) z.2 := by
  unfold cov at hq
  have g := h.price_inv.transposeZ.mulVec hq
  rwa [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ h.det.isUnit, transpose_one,
    one_mulVec] at g

theorem lower {b : ℝ} (hp : Low b z.2) : Low (C + b) (cov N z) := by
  rintro ⟨_, hb, hv⟩
  exact hp ((h.expense hv).high (by linarith only [hb]))

theorem trace : Hol (cov N) (disc C z) := by
  apply Hol.mulVecZ _ Hol.id.snd
  exact (h.hol.comp Hol.id.fst (fun _ hm => mem_disc.mpr (mem_disc.mp hm).fst)).transposeZ

theorem stability [ArcTheory] {y : Phase 4} {w : ℝ}
    (hw : 32*C ≤ w) (hq : Price (-2*C) (cov N z)) (hy : y ∈ disc w z) :
    High (10*C) (cov N y - cov N z) := by
  have p := h.expense hq
  have price (u : Phase 4) (hu : u ∈ disc C z) : Price (-C + (-C + -2*C)) (cov N u) := by
    apply (h.price _ (mem_disc.mpr (mem_disc.mp hu).fst)).transposeZ.mulVec
    have d : Price (-C + -2*C) (u.2 - z.2) :=
      (mem_disc.mp hu).snd.price.mono (by linarith only [h.nonneg])
    simpa using d.add p
  have g : y ∈ disc C z := mem_disc.mpr ((mem_disc.mp hy).mono (by linarith only [h.nonneg, hw]))
  exact (h.trace.high_sub_disc price g mem_disc_self (mem_disc.mp hy)).mono
    (by linarith only [h.nonneg, hw])

end Scene

theorem reciprocal_eq_zero {r s x : K} {q : Vec K} (h : plate θ r s x q = 0) :
    reciprocal θ r s x q = 0 := by
  unfold reciprocal
  rw [← mul_div_assoc, ← plate, h, zero_div]

/-- Global holomorphy cost. We use whichever support point lies in
the test disc, to certify uniform behavior throughout. -/
theorem hol_plate [ArcTheory] [ElemTheory]
    {N : K4 → Mat K} {D : K4 → K} {r s : K} {C R S w : ℝ}
    (hr : ExactPrice R r) (hs : ExactPrice S s)
    (hR : R ≤ 2*C) (hS : 0 ≤ S) (hSC : S ≤ 2*C) (hw : 32*C ≤ w)
    (hd : ∀ x, |D x| ≤ 3/2 →
      Scene C N x ∧ Hol (fun u => clip θ (D u)) (disc C x))
    (z : Phase 4) :
    Hol (fun y => plate θ r s (D y.1) (cov N y)) (disc w z) ∧
    Hol (fun y => reciprocal θ r s (D y.1) (cov N y)) (disc w z) := by
  by_cases off : ∀ y ∈ disc w z, plate θ r s (D y.1) (cov N y) = 0
  · exact ⟨(Hol.const _).congr (fun _ e => (off _ e).symm),
      (Hol.const _).congr (fun _ e => (reciprocal_eq_zero (off _ e)).symm)⟩
  push Not at off
  obtain ⟨y, hy, h⟩ := off
  rw [plate, mul_ne_zero_iff] at h
  rw [← disc_eq hy]
  obtain ⟨hh, hc⟩ := hd _ (clip_bound h.1)
  obtain ⟨b, hb, he, hq⟩ := mask_support hr hs h.2
  have hl : -2*C ≤ b := by linarith only [hR, (abs_le.mp hb).1]
  have hp : Price (-2*C) (cov N y) := by
    intro j
    by_cases hj : j = 0
    · exact hj.symm ▸ he.price.mono hl
    exact (hq j hj).mono (hl.trans (le_add_of_nonneg_right hS))
  suffices H : Hol (fun u => (plate θ r s (D u.1) (cov N u),
    reciprocal θ r s (D u.1) (cov N u))) (disc w y) from ⟨H.fst, H.snd⟩
  intro f hf hm
  have g t (ht : t ∈ delta) : f t ∈ disc C y :=
    mem_disc.mpr ((mem_disc.mp (hm ht)).mono (by linarith only [hh.nonneg, hw]))
  have d t (ht : t ∈ delta) (j) : High (b+S) (cov N (f t) j - cov N y j) :=
    (high_pi_iff.mp (hh.stability hw hp (hm ht)) j).mono
      (by linarith only [hR, hSC, (abs_le.mp hb).2, hh.nonneg])
  refine arc_plate hr hs (b := b)
    (hc hf.fst (fun _ ht => mem_disc.mpr (mem_disc.mp (g _ ht)).fst))
    (hh.trace hf (fun _ ht => g _ ht)) ?_ ?_
  · intro t ht
    have h1 := (d t ht 0).mono (le_add_of_nonneg_right hS)
    simpa using he.sub h1.sub_symm
  · exact fun _ ht j _ => ((d _ ht j).sub_trans (d _ zero_mem_delta j).sub_symm).price

theorem plate_neg (r s x : K) (q : Vec K) : plate θ r s x (-q) = plate θ r s x q := by
  unfold plate
  rw [mask_neg]

theorem reciprocal_neg (r s x : K) (q : Vec K) :
    reciprocal θ r s x (-q) = -reciprocal θ r s x q := by
  unfold reciprocal
  rw [mask_neg, Pi.neg_apply, div_neg, mul_neg]

theorem plate_smul {r s : K} {q : Vec K} (x : K)
    {R S b : ℝ} (hr : ExactPrice R r) (hs : ExactPrice S s)
    (hp : Price (-b) q) (hl : Low b q) (hS : 0 ≤ S)
    {d : K} {D : ℝ} (hd : ExactPrice D d) (hb : |D| + b < R) :
    plate θ r s x (d • q) = plate θ r s x q ∧
      reciprocal θ r s x (d • q) = d⁻¹ * reciprocal θ r s x q := by
  unfold plate reciprocal
  rw [mask_smul hr hs hp hl hS hd hb]
  refine ⟨rfl, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

end Slit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Mic
