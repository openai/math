module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Short.Frames
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairHoist
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.March
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Jet observations and local covariance

* Evaluation rows (`row`) reading jets of the frozen wave
  at y after propagation from anchor x.
* As a function of y these inherit the dispersion
  estimates, and differentiate into higher jet rows.
* The bounded stable local covariance `K` of such observations.
* `Rig.predict`: localization argument identifying K as
  the result, up to small errors, of testing the global
  target covariance against evaluation rows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow

open SmoothBranching.Ultra SmoothBranching.Micro SmoothBranching.Stat SmoothBranching.Stat.Rf Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

variable {I J : Type} [Fintype I] [Fintype J] {ι : Indices}

open SmoothBranching.Stat.Rf.Freeze

/-!
## Differentiating the frozen wave

A spatial derivative amounts to inserting an iξ, a temporal
derivative to inserting the generator. No individual-mode
parity assumption is needed.
-/

section

public abbrev Word := List (Fin 4)

def order (d : Word) : ℝ := d.length - 1

lemma order_cons (d : Word) (p : Fin 4) : order (p :: d) = order d + 1 := by
  simp [order]

def spMult (i : Fin 3) : V 3 →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))

def nextSlot (s : Sys I ι) (S : Slot I J) (p : Fin 4) : Slot I J :=
  { S with
    top := fun t z => Fin.cases (S.top t z * tree s t z)
      (fun i => spMult i z.2 • S.top t z) p }

/-- Formal differentiated symbol (op field unused). -/
def jetSlot (s : Sys I ι) (S : Slot I J) (d : Word) : Slot I J :=
  d.foldr (fun p S => nextSlot s S p) S

lemma order_nil : order [] = -1 := by simp [order]

omit [Fintype J] in
lemma next_sp (s : Sys I ι) (S : Slot I J) (i : Fin 3) :
    (nextSlot s S i.succ).top = fun t z => spMult i z.2 • S.top t z := by
  simp [nextSlot]

omit [Fintype J] in
lemma next_t (s : Sys I ι) (S : Slot I J) :
    (nextSlot s S 0).top = fun t z => S.top t z * tree s t z := rfl

lemma freq_good : HomGood 1 (fun (_ : ℝ) z => z.2) where
  hom := .of_forall (by intros; rw [Real.rpow_one])
  per := .of_forall (by intros; intro; intros; rfl)
  jet z hz := postShift (x := z) (fun z => z.2.2) (.snd (.snd .id))
    (.id (.of_le (.of_forall (norm_nonneg _))
      (hz.mono (fun h => (norm_le_eucl z.2.2).trans_eq h))))

lemma mul_bound {K : Type} [Fintype K] {a : Hy (Matrix I J ℂ)} {b : Hy (Matrix J K ℂ)}
    {c d : Hy ℝ} (ha : ‖a‖ ≲ c) (hb : ‖b‖ ≲ d) : ‖a * b‖ ≲ c * d := by
  simp only [← mmB_apply]
  exact (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (mmB.le_opNorm₂ a b))).trans
    ((ha.const_mul _).mul hb)

section

variable [Freq] {P : Paint} {s : Hy (Sys I ι)} {S : Hy (Slot I J)}

lemma Rig.jet (h : Rig P s S) (d : Word) :
    HomGood (order d) (jetSlot s S d).top := by
  induction d with
  | nil =>
    rw [order_nil]
    exact h.slot.top
  | cons p d ih =>
    rw [order_cons]
    change HomGood _ (nextSlot s (jetSlot s S d) p).top
    cases p using Fin.cases with
    | zero =>
      exact ih.mm h.sys.tree
    | succ i =>
      simp only [next_sp]
      rw [add_comm]
      exact (freq_good.map (spMult i)).bilinear (ContinuousLinearMap.lsmul ℝ ℂ) ih

lemma TrueTop.next (hs : TrueTop 1 (tree s)) {m : ℝ} (h : TrueTop m S.top) (p : Fin 4) :
    TrueTop (m + 1) (nextSlot s S p).top where
  parity := by
    filter_upwards [hs.parity, h.parity] with _ hs h t ht x ξ hξ
    cases p using Fin.cases with
    | zero => simp only [next_t, hs t ht x ξ hξ, h t ht x ξ hξ, Matrix.map_mul]
    | succ i =>
      simp only [next_sp, h t ht x ξ hξ]
      apply Matrix.ext
      intro a b
      simp [spMult]
  amplitude t ht x ξ hξ := by
    have e : Ev (N ^ (m + 1) = N ^ m * N) :=
      Freq.huge.pos.mono (fun hp => by rw [Real.rpow_add hp, Real.rpow_one])
    have h1 := hs.amplitude t ht x ξ hξ
    simp only [Real.rpow_one] at h1
    have h2 := h.amplitude t ht x ξ hξ
    cases p using Fin.cases with
    | zero =>
      exact (mul_bound h2 h1).trans (.of_ev_eq (e.mono Eq.symm))
    | succ i =>
      simp only [next_sp]
      vgrow [e, h2, hξ]

lemma Rig.true_jet (h : Rig P s S) (d : Word) :
    TrueTop (order d) (jetSlot s S d).top := by
  induction d with
  | nil =>
    rw [order_nil]
    exact h.true_slot
  | cons p d ih =>
    rw [order_cons]
    exact TrueTop.next (s := s) h.true_sys ih p

end

public structure Tuning (s : Sys I ι) (n M : ℝ) : Prop where
  diag : ∀ t w, w.2 ≠ 0 → Diagonal s t w
  safe : Safe n M
  finite : Confined n M
  pos : 0 < n

public lemma Rig.tuning [Freq] [Later] {P : Paint} {s : Hy (Sys I ι)} {S : Hy (Slot I J)}
    (h : Rig P s S) {M : Hy ℝ} (hm : Width M) : Ev (Tuning s N M) := by
  filter_upwards [h.sys.diagonal, hm.safe, hm.one, Freq.huge.one_lt] with _ hd hs hm hp
  exact ⟨hd, hs, confined hp.le hm, lt_trans zero_lt_one hp⟩

lemma unique (b : Matrix I I ℂ) {f g : ℝ → Matrix J I ℂ}
    (hf : ∀ t, HasDerivAt f (f t * b) t)
    (hg : ∀ t, HasDerivAt g (g t * b) t)
    (he : f 0 = g 0) (t : ℝ) : f t = g t := by
  let L := (mmB (I := J)).flip b
  have eqn : (⇑L) = fun a => a * b := funext fun _ => mmB_apply _ _
  have lip := L.lipschitzWith
  rw [eqn] at lip
  apply congrFun _ t
  exact ODE_solution_unique_univ (v := fun _ a => a * b) (s := fun _ => univ)
    (fun _ => lip.lipschitzOnWith)
    (fun x => ⟨hf x, trivial⟩) (fun x => ⟨hg x, trivial⟩) he

namespace Tuning
variable {s : Sys I ι} {n M : ℝ} (h : Tuning s n M) (S : Slot I J) (z : Freeze.Site)

include h

lemma begin (ξ : V 3) :
    song s S n M z 0 ξ = bufSym M n ξ • S.top z.1 (z.2, ξ) := by
  rw [Freeze.start _ _ h.diag h.safe ξ]
  by_cases hn : bufSym M n ξ = 0
  · simp [hn]
  rw [plant, homCut_eq (z := (z.2, ξ)) (h.safe ξ hn).2.1]

lemma deriv (ξ : V 3) (d : ℝ) :
    HasDerivAt (fun t => song s S n M z t ξ)
      (song s S n M z d ξ * tree s z.1 (z.2, ξ)) d := by
  by_cases hn : bufSym M n ξ = 0
  · simp only [fun t => quiet S z s t hn, Matrix.zero_mul]
    exact hasDerivAt_const ..
  have a := song_deriv S z h.diag h.safe ξ d
  rwa [plant, homCut_eq (z := (z.2, ξ)) (h.safe ξ hn).2.1] at a

lemma song_time (ξ : V 3) (d : ℝ) :
    song s (nextSlot s S 0) n M z d ξ =
      song s S n M z d ξ * tree s z.1 (z.2, ξ) := by
  let b := tree s z.1 (z.2, ξ)
  refine unique b (g := fun d => song s S n M z d ξ * b)
    (h.deriv _ _ ξ) (fun t => ?_) ?_ d
  · simpa only [Function.comp_def, ContinuousLinearMap.flip_apply, mmB_apply] using
      (mmB.flip b).hasFDerivAt.comp_hasDerivAt t (h.deriv S z ξ t)
  · simp only [h.begin, next_t, Matrix.smul_mul, b]

lemma song_sp (ξ : V 3) (d : ℝ) (i : Fin 3) :
    song s (nextSlot s S i.succ) n M z d ξ =
      spMult i ξ • song s S n M z d ξ := by
  refine unique _ (g := fun d => spMult i ξ • song s S n M z d ξ)
    (h.deriv _ _ ξ) (fun t => ?_) ?_ d
  · rw [Matrix.smul_mul]
    exact (h.deriv S z ξ t).const_smul (spMult i ξ)
  · simp only [h.begin, next_sp]
    exact smul_comm ..

lemma parity
    (hs : ∀ ξ, ξ ≠ 0 → tree s z.1 (z.2, -ξ) = (tree s z.1 (z.2, ξ)).map conj)
    (hS : ∀ ξ, ξ ≠ 0 → S.top z.1 (z.2, -ξ) = (S.top z.1 (z.2, ξ)).map conj)
    (d : ℝ) (ξ : V 3) :
    song s S n M z d (-ξ) = (song s S n M z d ξ).map conj := by
  have bu : bufSym M n (-ξ) = bufSym M n ξ := by simp [bufSym, lpLowSym_neg]
  by_cases hn : bufSym M n ξ = 0
  · rw [quiet _ _ _ _ (bu.trans hn), quiet _ _ _ _ hn]
    simp
  have ne := (h.safe ξ hn).1
  refine unique _ (g := fun d => (song s S n M z d ξ).map conj) (h.deriv _ _ _) (fun t => ?_) ?_ d
  · rw [hs ξ ne, ← Matrix.map_mul]
    let L : Matrix J I ℂ →L[ℝ] Matrix J I ℂ :=
      Complex.conjCLE.toLinearMap.mapMatrix.toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt t (h.deriv S z ξ t)
  · rw [h.begin, h.begin, bu, hS ξ ne]
    apply Matrix.ext; intros; simp

end Tuning

/-! ## Evaluation rows and differentiation -/

open SmoothBranching.Stat.Rf.Short

@[expose] public def site (x : X) : Freeze.Site := (x 0, sp x)

@[expose] public def lag (x y : X) : ℝ := y 0 - x 0

variable [Freq]

section

variable [UIdx] (s : Sys I ι) (S : Slot I J) (M : ℝ)

/-- Unnormalized frozen symbol (order `order d`). -/
def voice (d : Word) (x y : X) :=
  song s (jetSlot s S d) N M (site x) (lag x y)

/-- Frequency-normalized symbol. -/
def note (d : Word) (x y : X) (ξ : V 3) :=
  N ^ (-order d) • voice s S M d x y ξ

/-- Evaluation row of the normalized frozen wave jet. Propagates data
from anchor x to a later y. -/
public def row (d : Word) (j : J) (x y : X) : FSeq 3 I := fun k =>
  conj (osc k.1 (sp y) * note s S M d x y (freq k.1) j k.2)

lemma note_zero (d : Word) (x y : X) {ξ : V 3} (hn : bufSym M N ξ = 0) :
    note s S M d x y ξ = 0 := by
  rw [note, voice, quiet _ _ _ _ hn, smul_zero]

lemma line_row (d : Word) (j : J) (x y v : X) :
    (fun t : ℝ => row s S M d j x (y + t • v)) =
      (Frame.mk (site x) y v).row (x 0) s (jetSlot s S d) (order d) N M j := by
  funext t k
  rw [row, note, Matrix.smul_apply, mul_smul_comm]
  rfl

variable {s M} (h : Tuning s N M)
include h

lemma Tuning.row_pair (d : Word) (j : J) (x y : X) (u : FSeq 3 I) :
    pair (row s S M d j x y) u =
      N ^ (-order d) • vsynth (play s (jetSlot s S d) N M (site x) (lag x y) u) (sp y) j := by
  simpa only [← line_row, Frame.lag, Frame.y, Frame.pt, zero_smul, add_zero, lag] using
    (Frame.mk (site x) y 0).row_pair (x 0) s (jetSlot s S d) (order d) N M j h.finite u 0

public lemma Tuning.eval (j : J) (x y : X) (u : FSeq 3 I) :
    pair (row s S M [] j x y) u =
      N • vsynth (play s S N M (site x) (lag x y) u) (sp y) j := by
  simpa only [order_nil, neg_neg, Real.rpow_one, jetSlot, List.foldr_nil] using
    h.row_pair S [] j x y u

lemma Tuning.support :
    ∃ R : Finset (Port I), ∀ d j x y, Supported ↑R (row s S M d j x y) := by
  obtain ⟨R, hR⟩ := h.finite
  refine ⟨R ×ˢ Finset.univ, fun d j x y k hk => ?_⟩
  have hn := hR k.1 fun he => hk (Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩)
  simp [row, note_zero _ _ _ _ _ _ hn]

lemma Tuning.row_finite (d : Word) (j : J) (x y : X) :
    FinSupp (row s S M d j x y) :=
  let ⟨_, hR⟩ := h.support S
  (hR d j x y).finSupp (Finset.finite_toSet _)

omit h [Freq] [UIdx] [Fintype J] in
lemma jet_cons (d : Word) (p : Fin 4) :
    jetSlot s S (p :: d) = nextSlot s (jetSlot s S d) p := rfl

lemma wave_deriv (d : Word) (j : J) (x y : X) (k : Λ 3) (i : I)
    (p : Fin 4) (t : ℝ) :
    let w (t : ℝ) := y + t • (Pi.single p 1 : X)
    HasDerivAt (fun t => osc k (sp (w t)) * voice s S M d x (w t) (freq k) j i)
      (osc k (sp (w t)) * voice s S M (p :: d) x (w t) (freq k) j i) t := by
  cases p using Fin.cases <;>
    simp only [sp_add, sp_smul, voice, lag, jet_cons, Pi.add_apply, Pi.smul_apply]
  · simp only [sp_single_zero, Pi.single_eq_same, smul_eq_mul, mul_one, smul_zero, add_zero,
      h.song_time]
    apply HasDerivAt.const_mul
    have a := (h.deriv (jetSlot s S d) (site x) (freq k) _).scomp t
      (((hasDerivAt_id' t).const_add (y 0)).sub_const (x 0))
    rw [one_smul] at a
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp a j) i
  · rename_i q
    simp only [sp_single_succ, Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero q)),
      mul_zero, add_zero, h.song_sp, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm (osc ..) (spMult q _)]
    apply HasDerivAt.mul_const
    change HasDerivAt _ (Complex.I * (freq k q : ℂ) * _) t
    rw [← pd_osc]
    exact ((contDiff_osc (k := 1) k).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id' t).smul_const (Pi.single q 1)).const_add (sp y))

public lemma Tuning.pair_deriv (d : Word) (j : J) (x y : X) (u : FSeq 3 I)
    (p : Fin 4) (t : ℝ) :
    HasDerivAt (fun t => pair (row s S M d j x (y + t • (Pi.single p 1 : X))) u)
      (N • pair (row s S M (p :: d) j x (y + t • (Pi.single p 1 : X))) u) t := by
  obtain ⟨R, hR⟩ := h.support S
  have e d y : pair (row s S M d j x y) u =
      ∑ k ∈ R, conj (row s S M d j x y k) * u k := by
    rw [pair, hsum_eq_sum R]
    intro k hk
    rw [hR d j x y k hk, map_zero, zero_mul]
  simp only [e, Finset.smul_sum, row, starRingEnd_self_apply, note, Matrix.smul_apply]
  apply HasDerivAt.fun_sum
  intro k _
  rw [← smul_mul_assoc]
  apply HasDerivAt.mul_const
  have scale : N * N ^ (-order (p :: d)) = N ^ (-order d) := by
    rw [order_cons]
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add h.pos]
    congr 1
    abel
  simp only [mul_smul_comm]
  rw [smul_smul, scale]
  exact (wave_deriv S h d j x y k.1 k.2 p t).const_smul (N ^ (-order d))

end

section

variable [Later] {P : Paint} {s : Hy (Sys I ι)} {S : Hy (Slot I J)} {M : Hy ℝ}
    (h : Rig P s S) (hm : Width M)
include h hm

public lemma Rig.melody (x y v : Hy X) (hf : Ev (∀ t ∈ band, x 0 ≤ (y + t • v) 0))
    (hl : 1 ≺ₛ N * ‖v‖) (d : Word) (j : J) :
    Melody (fun t => row s S M d j x (y + t • v)) := by
  have a := Frame.melody (p := ⟨site x, y, v⟩) (a := x 0) (S := jetSlot s S d)
    hf hl h.sys.toModes h.quad (h.jet d) hm j
  simpa only [← line_row] using a

lemma Rig.parity (d : Word) :
    Ev (∀ j x y, x 0 ∈ band → vflipConj (row s S M d j x y) = row s S M d j x y) := by
  filter_upwards [h.tuning hm, h.true_sys.parity, (h.true_jet d).parity] with _ ht hs hS j x y hx
  funext k
  change conj (row s S M d j x y (-k.1, k.2)) = _
  simp only [row, note, voice, Matrix.smul_apply, freq_neg, starRingEnd_self_apply,
    ht.parity _ (site x) (hs _ hx _) (hS _ hx _)]
  simp [conj_osc]

lemma Rig.voice_good (d : Word) {x y : Hy X} (hl : lag x y ≲ₛ N⁻¹)
    (hp : Ev (0 ≤ lag x y)) :
    Response (order d) (voice s S M d x y) :=
  song_good (S := jetSlot s S d) h.sys.toModes (h.jet d) hm (site x) hl hp

public lemma Rig.pair_soft [QTAPI] (d : Word) (j : J) {x y : Hy X} (hl : lag x y ≲ₛ N⁻¹)
    (hp : Ev (0 ≤ lag x y)) {u : Hy (FSeq 3 I)} (hu : Carrier u) :
    ‖pair (row s S M d j x y) u‖ ≲ₛ 1 := by
  have std : StdOp subpow (order d) (play s (jetSlot s S d) N M (site x) (lag x y)) :=
    (Leading.freq_mul (h.voice_good hm d hl hp)).std
  vgrow [hu.price std (sp y) j, (h.tuning hm).mono (fun a => a.row_pair S d j x y u),
    Freq.huge.pos.mono (fun h => Real.rpow_neg h.le (order d))]

end

end

variable [Freq]

/-!
## Continuity of a lattice sum

The local second moment is a Fourier sum on the lattice with
amplitude supported at the working frequency scale. For its
off-diagonal decay we use cancellation by shifting to a *half-period*
(up to lattice rounding); this way all we need of the amplitude is
a qualitative continuity.
-/
namespace Lattice
open scoped Real

def Supported (f : Hy (Λ 3 → ℂ)) : Prop :=
  ∀ k : Hy (Λ 3), Ev (f k ≠ 0) → ‖freq k‖ ≲ N

def total [UIdx] (f : Λ 3 → ℂ) : ℂ :=
  ((N ^ 3)⁻¹ : ℝ) • ∑' k, f k

variable {f g : Hy (Λ 3 → ℂ)}

lemma Supported.radius (hf : Supported f) :
    ∃ R : Hy ℝ, Ev (0 ≤ R) ∧ R ≲ N ∧ Ev (∀ k ∉ freqBall 3 R, f k = 0) := by
  obtain ⟨C, hC, hc, h⟩ := Budget.base.uniform (α := Λ 3) (fun k => f k ≠ 0)
    (fun k => ‖freq k‖) (fun _ => N) fun k hk => by ugrow [hf k hk]
  refine ⟨C * |N|, hc.mono (fun h => mul_nonneg h.le (abs_nonneg _)), by ugrow [hC], ?_⟩
  exact h.mono fun h k hk => by_contra fun hk' =>
    hk (mem_freqBall.mpr ((le_abs_self _).trans (h k hk')))

lemma Supported.summable (hf : Supported f) : Ev (Summable f) :=
  let ⟨_, _, _, h⟩ := hf.radius
  h.mono fun h => summable_of_ne_finset_zero h

lemma Supported.max (hf : Supported f) :
    ∃ k : Hy (Λ 3), ‖total f‖ ≲ ‖f k‖ := by
  obtain ⟨R, hr, hR, hs⟩ := hf.radius
  have h : Ev (∃ k, ‖∑' p, f p‖ ≤ (R + 1) ^ 3 * ‖f k‖) := by
    filter_upwards [hr, hs] with i hr hs
    obtain ⟨k, _, hk⟩ := (freqBall 3 R).exists_max_image (fun p => ‖f p‖)
      ⟨0, mem_freqBall.mpr (by simpa using hr)⟩
    refine ⟨k, ?_⟩
    rw [tsum_eq_sum hs]
    apply le_trans (norm_sum_le_of_le _ hk)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_freqBall_le hr) (norm_nonneg _)
  obtain ⟨k, hk⟩ := ev_exists.mp h
  refine ⟨k, ?_⟩
  unfold total
  vgrow [hk, hR, Freq.large]

lemma Supported.sub (hf : Supported f) (hg : Supported g) :
    Supported (fun k => f k - g k) := by
  intro k hk
  by_cases h : Ev (f k = 0)
  · apply hg
    exact (hk.and h).mono fun ⟨h1, h2⟩ hk => h1 (sub_eq_zero.mpr (h2.trans hk.symm))
  · exact hf k (ev_not.mpr h)

lemma Supported.delta (hf : Supported f) (hg : Supported g)
    (h : ∀ k : Hy (Λ 3), ‖f k - g k‖ ≺ₛ 1) :
    ‖total f - total g‖ ≺ₛ 1 := by
  have he : Ev (total f - total g = total (fun k => f k - g k)) := by
    filter_upwards [hf.summable, hg.summable] with i hf hg
    rw [total, total, total, hf.tsum_sub hg, smul_sub]
  obtain ⟨k, hk⟩ := (hf.sub hg).max
  vgrow [he, hk, h k]

lemma Supported.oscillate (hf : Supported f) (d : Hy (V 3)) :
    Supported (fun k => osc k d * f k) :=
  fun k hk => hf k (hk.mono fun h => right_ne_zero_of_mul h)

def transform [UIdx] (f : Λ 3 → ℂ) (d : V 3) : ℂ :=
  total (fun k => osc k d * f k)

/-- Bounds and regularity of the amplitude. -/
structure Profile (f : Hy (Λ 3 → ℂ)) : Prop where
  support : Supported f
  bound (k : Hy (Λ 3)) : ‖f k‖ ≲ 1
  near {k l : Hy (Λ 3)} : ‖freq k - freq l‖ ≺ₛ N → ‖f k - f l‖ ≺ₛ 1

lemma Profile.transform_bound (hf : Profile f) (d : Hy (V 3)) :
    ‖transform f d‖ ≲ 1 := by
  obtain ⟨k, hk⟩ := (hf.support.oscillate d).max
  unfold transform
  simp only [norm_mul, norm_osc, one_mul] at hk
  exact hk.trans (hf.bound k)

variable {d e : Hy (V 3)}

omit [Freq] in
lemma dot_le (x y : V 3) : |x ⬝ᵥ y| ≤ 3 * (‖x‖ * ‖y‖) := by
  simpa only [Real.norm_eq_abs, Nat.cast_ofNat, mul_assoc] using norm_dotProduct_le x y

lemma osc_near {k : Hy (Λ 3)} (hk : ‖freq k‖ ≲ N) (h : ‖d - e‖ ≺ₛ N⁻¹) :
    ‖osc k d - osc k e‖ ≺ₛ 1 := by
  have hb : Ev (‖osc k d - osc k e‖ ≤ 3 * (‖freq k‖ * ‖d - e‖)) :=
    .of_forall ((norm_cis_sub_le ..).trans (by rw [← dotProduct_sub]; exact dot_le ..))
  ugrow [hb, hk, h]

lemma Supported.transform_delta (hf : Supported f) (hg : Supported g)
    (h : ∀ k : Hy (Λ 3), ‖f k - g k‖ ≺ₛ 1) (d : Hy (V 3)) :
    ‖transform f d - transform g d‖ ≺ₛ 1 := by
  refine (hf.oscillate d).delta (hg.oscillate d) fun k => ?_
  simpa only [← mul_sub, norm_mul, norm_osc, one_mul] using h k

lemma Profile.transform_near (hf : Profile f) (h : ‖d - e‖ ≺ₛ N⁻¹) :
    ‖transform f d - transform f e‖ ≺ₛ 1 := by
  refine (hf.support.oscillate d).delta (hf.support.oscillate e) fun k => ?_
  simp only [← sub_mul, norm_mul]
  by_cases hk : Ev (f k = 0)
  · vgrow [hk]
  · ugrow [osc_near (hf.support k (ev_not.mpr hk)) h, hf.bound k]

lemma Supported.shift (hf : Supported f) {p : Hy (Λ 3)} (hp : ‖freq p‖ ≲ N) :
    Supported (fun k => f (k + p)) := by
  intro k hk
  have hl := hf _ hk
  simp only [freq_add] at hl
  vgrow! [hl, hp]

lemma transform_shift [UIdx] (f : Λ 3 → ℂ) (p : Λ 3) (d : V 3) :
    osc p d * transform (fun k => f (k + p)) d = transform f d := by
  unfold transform total
  rw [mul_smul_comm, ← tsum_mul_left]
  simp only [← mul_assoc, ← osc_add, add_comm p]
  exact congrArg _ ((Equiv.addRight p).tsum_eq (fun k => osc k d * f k))

lemma Profile.cancel (hf : Profile f)
    {p : Hy (Λ 3)} (hp : ‖freq p‖ ≺ₛ N) (hw : 1 ≲ ‖osc p d - 1‖) :
    ‖transform f d‖ ≺ₛ 1 := by
  let fp : Hy (Λ 3 → ℂ) := fun k => f (k + p)
  have hfp : Supported fp := hf.support.shift (by ugrow [hp])
  have he := hf.support.transform_delta hfp (fun k =>
    hf.near (by simpa [freq_add] using hp)) d
  have hm : Ev ((osc p d - 1) * transform f d =
      osc p d * (transform f d - transform fp d)) := by
    apply Ev.of_forall
    intro i
    rw [mul_sub, show osc p d * transform fp d = _ from transform_shift f p d, sub_mul, one_mul]
  vgrow [hw, he, hm, show Ev (‖osc p d‖ = 1) from .of_forall (norm_osc ..)]

omit [Freq] in
lemma exists_dual (d : V 3) (hd : ‖d‖ ≠ 0) :
    ∃ v, ‖v‖ = π / ‖d‖ ∧ v ⬝ᵥ d = π := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i => |d i|) Finset.univ_nonempty
  have he : |d i| = ‖d‖ := le_antisymm (norm_le_pi_norm d i)
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => hi j (Finset.mem_univ j))
  have hn : d i ≠ 0 := abs_ne_zero.mp (he.symm ▸ hd)
  refine ⟨Pi.single i (π / d i), ?_, by rw [single_dotProduct, div_mul_cancel₀ _ hn]⟩
  rw [Pi.norm_single, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos, he]

omit [Freq] in
lemma nearest (v : V 3) : ∃ p, ‖freq p - v‖ ≤ π := by
  have h : 0 < 2 * π := by positivity
  obtain ⟨p, hp⟩ := exists_norm_add_grid_le (-((2 * π)⁻¹ • v))
  have e : freq p - v = (2 * π) • (-((2 * π)⁻¹ • v) + grid p) := by
    rw [smul_add, smul_neg, smul_inv_smul₀ h.ne', neg_add_eq_sub, freq_grid]
  refine ⟨p, ?_⟩
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos h]
  exact (mul_le_mul_of_nonneg_left hp h.le).trans (by linarith only)

omit [Freq] in
lemma half (d : V 3) (hd : ‖d‖ ≠ 0) :
    ∃ p, ‖freq p‖ ≤ π + π / ‖d‖ ∧ 2 ≤ ‖osc p d - 1‖ + 3 * (π * ‖d‖) := by
  obtain ⟨v, hv, hd⟩ := exists_dual d hd
  obtain ⟨p, hp⟩ := nearest v
  refine ⟨p, (norm_le_norm_sub_add _ v).trans (add_le_add hp hv.le), ?_⟩
  calc
    _ = ‖1 - cis π‖ := by
      rw [cis, mul_comm, Complex.exp_pi_mul_I]
      norm_num
    _ ≤ ‖1 - osc p d‖ + ‖osc p d - cis π‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by
      rw [norm_sub_rev 1]
      refine add_le_add le_rfl ((norm_cis_sub_le ..).trans ?_)
      nth_rw 1 [← hd]
      rw [← sub_dotProduct]
      exact (dot_le ..).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (by positivity))

lemma Profile.transform_decay (hf : Profile f) (h : ‖d‖ ≺ₛ 1) (hl : N⁻¹ ≺ₛ ‖d‖) :
    ‖transform f d‖ ≺ₛ 1 := by
  have hn : Ev (‖d‖ ≠ 0) := by ugrow [hl]
  obtain ⟨p, hp⟩ := ev_exists.mp (hn.mono (half d))
  exact hf.cancel (p := p) (by ugrow [hp.left, hl, Freq.large]) (by ugrow [hp.right, h])

/-- Uniform power modulus relative to local wavelength + separation. -/
lemma Profile.transform_stable (hf : Profile f)
    (hd : ‖d‖ ≺ₛ 1) (h : ‖d - e‖ ≺ₛ (N⁻¹ + ‖d‖)) :
    ‖transform f d - transform f e‖ ≺ₛ 1 := by
  by_cases hl : N⁻¹ ≺ₛ ‖d‖
  · have he : ‖e‖ ≐ ‖d‖ := by vgrow! [hl, h]
    vgrow [hf.transform_decay hd hl,
      hf.transform_decay (d := e) (by ugrow [he, hd]) (by ugrow [he, hl])]
  · exact hf.transform_near (by ugrow [h, hl])

end Lattice

/-!
## Leading covariance of frozen jets

At lag zero sandwich the local covariance symbol between two
normalized row symbols and take a Fourier sum. This gives a
bounded stable prediction of the second moment. We also show
the same formula can be used at nonzero (common) lag, as the
generator is skew for this covariance.
-/

section

/-! ### Slow variation of rapid symbols -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Hy (ℝ → PS 3 → E)}

def boxFn (a : ℝ → PS 3 → E) (z w : ℝ × PS 3) :=
  a w.1 (symZoom 1 0 z.2 w.2)

omit [Freq] in
lemma box_chain (a : ℝ → PS 3 → E) (z v : ℝ × PS 3)
    (hd : DifferentiableAt ℝ (boxFn a z) (z.1, 0)) :
    fderiv ℝ (Function.uncurry a) z v = fderiv ℝ (boxFn a z) (z.1, 0)
      (v.1, v.2.1, (brk z.2.2)⁻¹ • v.2.2) := by
  let L := boxScale (n := 3) (brk z.2.2 ^ (0 : ℝ)) (brk z.2.2 ^ (-1 : ℝ))
  have u : HasFDerivAt (unzoom 1 0 z.2) L z.2 :=
    L.hasFDerivAt.comp _ ((hasFDerivAt_id ..).sub_const _)
  have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk (u.comp z hasFDerivAt_snd)
  rw [← unzoom_self 1 0 z.2] at hd ⊢
  have c := hd.hasFDerivAt.comp z d
  simpa [Function.comp_def, Real.rpow_neg_one, Prod.map, boxFn, sym_unzoom, L, boxScale] using!
    DFunLike.congr_fun c.fderiv v

variable [Later]

/-- Slow variation. For frequency derivatives use the rapid estimate with
extra factor ⟨ξ⟩ / N to get soft O(1/N) derivatives globally. -/
lemma rapid_near (ha : TRapidSym 0 a) {t u : Hy ℝ} {x y ξ η : Hy (V 3)}
    (ht : t - u ≺ₛ 1) (hx : ‖x - y‖ ≺ₛ 1) (hξ : ‖ξ - η‖ ≺ₛ N) :
    ‖a t (x, ξ) - a u (y, η)‖ ≺ₛ 1 := by
  obtain ⟨z, _, e⟩ := March.segment_speed (x := (u, y, η)) (y := (t, x, ξ)) (G := Function.uncurry a)
    (fun z _ => ha.basic.diff.mono fun h => h z)
  have h (d : ℝ) : AllJetAt subpow ((brk z.2.2 / N) ^ d) (boxFn a z) (z.1, 0) := by
    unfold boxFn
    simpa only [Real.rpow_zero, one_mul] using (ha.jet z.1 z.2 d).mono_budget sharp_le
  have eq := (h 0 1).cd.mono fun g => box_chain a z ((t, x, ξ) - (u, y, η))
    (g.differentiableAt (by simp))
  have h0 := (h 0).fderiv.val
  have h1 := (h 1).fderiv.val
  simp only [Real.rpow_zero] at h0
  simp only [Real.rpow_one] at h1
  simp only [Prod.fst_sub, Prod.snd_sub] at eq
  change ‖a t (x, ξ) - a u (y, η)‖ ≲ _ at e
  vgrow [e.trans (.of_ev_eq (eq.mono (congrArg norm))), ht, hx, hξ, h0, h1]

end

/-! ### Formula and stability -/

section

variable [UIdx] (s : Sys I ι) (S : Slot I J) (M : ℝ)
    (a : ℝ → MSym 3 I I)

def initial (d : Word) (t : ℝ) (z : PS 3) :=
  song s (jetSlot s S d) N M (t, z.1) 0 z.2

def startNote (d : Word) (t : ℝ) (z : PS 3) :=
  N ^ (-order d) • initial s S M d t z

def sandwich (d e : Word) (t : ℝ) (z : PS 3) :=
  startNote s S M d t z * a t z * (startNote s S M e t z)ᴴ

def profile (d e : Word) (i j : J) (x : X) (k : Λ 3) : ℂ :=
  sandwich s S M a d e (x 0) (sp x, freq k) i j

/-- Predicted covariance of two observations, anchor x, second
observation spatially offset by v relative to the first. -/
public def K (d e : Word) (i j : J) (x : X) (v : V 3) : ℂ :=
  Lattice.transform (profile s S M a d e i j x) (-v)

end

namespace Rig

variable [Later] {P : Paint} {s : Hy (Sys I ι)} {S : Hy (Slot I J)}
    {M : Hy ℝ} {a : Hy (ℝ → MSym 3 I I)}
    (h : Rig P s S) (hm : Width M) (ha : LocalTarget s a)
include h hm

lemma initial_sym (d : Word) : TSym (order d) (initial s S M d) := by
  have n : Ev (4 * M < N) := by ugrow [hm.bound, pace]
  have r : Ev (1 ≤ M * N) := by ugrow [hm.one, pace]
  have l : Ev (1 ≤ N / (4 * M)) := by ugrow [hm.one, hm.bound, pace]
  have buf : Symb sharp 1 0 0 (fun z : PS 3 => bufSym M N z.2) := by
    refine ((symb_lpLow (.of_le (.of_forall zero_le_one) r)).sub
      (symb_lpLow (.of_le (.of_forall zero_le_one) l))).congr ?_
    exact n.mono fun hn => funext fun _ => by beta_reduce; rw [bufSym, ite_eq_left hn]; rfl
  refine (((TSym.of_symb buf).smul (Hoist.ts_cut (h.jet d))).cong_order (zero_add _)).congr ?_
  filter_upwards [h.tuning hm] with _ ht
  funext t z
  rw [initial, Freeze.start _ _ ht.diag ht.safe]
  rfl

include ha

lemma sandwich_sym (d e : Word) :
    TRapidSym 0 (sandwich s S M a d e) := by
  have L := ha.rapid.mat_mul_left (h.initial_sym hm d)
  have R := L.mat_mul (h.initial_sym hm e).conjTranspose
  refine (((R.shift (-order d)).shift (-order e)).cong_order (by abel)).congr ?_
  apply Ev.of_forall
  intro
  funext t z
  simp only [Pi.smul_apply, sandwich, startNote, Matrix.conjTranspose_smul, star_trivial,
    Matrix.mul_smul, Matrix.smul_mul]

omit ha in
lemma start_bound (d : Word) {t : Hy ℝ} (ht : Ev (t ∈ band))
    (x : Hy (V 3)) {ξ : Hy (V 3)} (hξ : ‖ξ‖ ≐ N) :
    ‖startNote s S M d t (x, ξ)‖ ≲ 1 := by
  have e := (h.tuning hm).mono fun g => g.begin (jetSlot s S d) (t, x) ξ
  dsimp only [startNote, initial]
  vgrow [e, (h.true_jet d).amplitude t ht x ξ hξ,
    Ev.of_forall (abs_bufSym_le_one M N ξ),
    Freq.huge.pos.mono (fun h => Real.rpow_neg h.le (order d))]

lemma profile_ok (d e : Word) (i j : J) {x : Hy X} (hx : Ev (x 0 ∈ band)) :
    Lattice.Profile (profile s S M a d e i j x) := by
  have ann (k : Hy (Λ 3)) (hk : Ev (profile s S M a d e i j x k ≠ 0)) :
      ‖freq k‖ ≐ N :=
    ha.band _ hx (sp x) _ (hk.mono fun hk hz => hk (by simp [profile, sandwich, hz]))
  refine ⟨fun k hk => (ann k hk).1, fun k => ?_, fun he => ?_⟩
  · by_cases hk : Ev (profile s S M a d e i j x k = 0)
    · vgrow [hk]
    have f := ann k (ev_not.mpr hk)
    unfold profile sandwich
    refine (Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (Matrix.norm_entry_le_entrywise_sup_norm _))).trans ?_
    refine (mul_bound (mul_bound (h.start_bound hm d hx (sp x) f)
      (ha.amplitude _ hx (sp x) (freq k))) (d := 1) ?_).trans (.const _)
    simpa only [Matrix.norm_conjTranspose] using h.start_bound hm e hx (sp x) f
  · exact rapid_near ((h.sandwich_sym hm ha d e).entry i j) (by vgrow [])
      (by simp only [sub_self, norm_zero]; ugrow []) he

public lemma K_bound (d e : Word) (i j : J) {x : Hy X} (hx : Ev (x 0 ∈ band)) (v : Hy (V 3)) :
    ‖K s S M a d e i j x v‖ ≲ 1 :=
  (h.profile_ok hm ha d e i j hx).transform_bound _

public lemma K_stable (d e : Word) (i j : J) {x y : Hy X}
    (hx : Ev (x 0 ∈ band)) (hy : Ev (y 0 ∈ band)) (hxy : ‖x - y‖ ≺ₛ 1)
    {v w : Hy (V 3)} (hv : ‖v‖ ≺ₛ 1) (hw : ‖v - w‖ ≺ₛ (N⁻¹ + ‖v‖)) :
    ‖K s S M a d e i j x v - K s S M a d e i j y w‖ ≺ₛ 1 := by
  have u := h.profile_ok hm ha d e i j hx
  have e₁ := u.transform_stable (d := -v) (e := -w) (by simpa) (by
    simpa only [← neg_sub', norm_neg])
  have he : ∀ k : Hy (Λ 3),
      ‖profile s S M a d e i j x k - profile s S M a d e i j y k‖ ≺ₛ 1 := by
    intro k
    exact rapid_near ((h.sandwich_sym hm ha d e).entry i j)
      (by change (x - y) 0 ≺ₛ _; vgrow [hxy])
      (by change ‖sp (x - y)‖ ≺ₛ _; vgrow [hxy, Ev.of_forall (norm_sp_le (x - y))])
      (by simp only [sub_self, norm_zero]; ugrow [Freq.huge.pos])
  have e₂ := u.support.transform_delta (h.profile_ok hm ha d e i j hy).support he (-w)
  exact e₁.norm_gap_trans e₂

end Rig

/-! ### Cancellation at common lag -/

omit [Freq] in
lemma conserved (b c : Matrix I I ℂ) (hb : b * c + c * bᴴ = 0)
    {f g : ℝ → Matrix J I ℂ}
    (hf : ∀ t, HasDerivAt f (f t * b) t) (hg : ∀ t, HasDerivAt g (g t * b) t)
    (t : ℝ) : f t * c * (g t)ᴴ = f 0 * c * (g 0)ᴴ := by
  have der (r : ℝ) : HasDerivAt (fun t => f t * c * (g t)ᴴ) 0 r := by
    have left : HasDerivAt (fun t => f t * c) (f r * b * c) r := by
      simpa only [Function.comp_def, ContinuousLinearMap.flip_apply, mmB_apply] using
        (mmB.flip c).hasFDerivAt.comp_hasDerivAt r (hf r)
    have right : HasDerivAt (fun t => (g t)ᴴ) ((g r * b)ᴴ) r := by
      simpa only [Function.comp_def, adjL_apply] using adjL.hasFDerivAt.comp_hasDerivAt r (hg r)
    have h := ContinuousLinearMap.hasDerivAt_of_bilinear (B := mmB)
      (fun _ => left) (fun _ => right)
    simp only [mmB_apply] at h
    refine h.congr_deriv ?_
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, add_comm, ← Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc (f r) c, ← Matrix.mul_add, hb,
      Matrix.mul_zero, Matrix.zero_mul]
  exact is_const_of_deriv_eq_zero (fun r => (der r).differentiableAt)
    (fun r => (der r).deriv) t 0

variable [Later] {P : Paint} {s : Hy (Sys I ι)} {S : Hy (Slot I J)}
    {M : Hy ℝ} {a : Hy (ℝ → MSym 3 I I)}
    (h : Rig P s S) (hm : Width M) (ha : LocalTarget s a)
include h hm ha

lemma Rig.at_lag :
    Ev (∀ d e (x y z : X), x 0 ∈ band → y 0 = z 0 → ∀ ξ : V 3,
      note s S M d x y ξ * a (x 0) (sp x, ξ) * (note s S M e x z ξ)ᴴ =
        sandwich s S M a d e (x 0) (sp x, ξ)) := by
  filter_upwards [h.tuning hm, ha.cancel] with _ ht hc d e x y z hx hy ξ
  simp only [sandwich, startNote, initial, note, voice, lag, hy]
  by_cases hn : bufSym M N ξ = 0
  · rw [quiet _ _ _ _ hn, quiet (jetSlot s S d) _ _ _ hn]
    simp
  have der (d : Word) (t : ℝ) := ht.deriv (jetSlot s S d) (site x) ξ t
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
  congr 2
  exact conserved _ _ (hc _ hx _ ξ (ht.safe ξ hn).1) (der d) (der e) _

/-! ### Identification with a multiplier pairing -/

/-- Freeze a symbol as Fourier multiplier. -/
def multiplier (f : MSym 3 I J) (y : V 3) : FOp 3 I J :=
  mmulOp (fun k => f (y, freq k))

omit h hm ha [Freq] [Later] in
lemma mul_entry (f : Λ 3 → Matrix I I ℂ) (u : FSeq 3 I) (k : Λ 3) (i : I) :
    mmulOp f u (k, i) = ∑ j, f k i j * u (k, j) :=
  congrFun (vecAt_mmulOp f u k) i

omit h hm ha [Later] in
lemma pairing_entry [UIdx] (s : Sys I ι) (S : Slot I J) (M : ℝ)
    (d e : Word) (i j : J) (x y z : X) (k : Λ 3) (f : Λ 3 → Matrix I I ℂ) :
    ∑ l, conj (row s S M d i x y (k, l)) * mmulOp f (row s S M e j x z) (k, l) =
      osc k (-(sp z - sp y)) *
        (note s S M d x y (freq k) * f k * (note s S M e x z (freq k))ᴴ) i j := by
  rw [Matrix.mul_assoc, neg_sub, sub_eq_add_neg, osc_at_add, osc_at_neg]
  simp only [mul_entry, row, Matrix.mul_apply, Matrix.conjTranspose_apply,
    starRingEnd_self_apply, Complex.star_def, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)
  rw [map_mul, conj_osc]
  ac_rfl

lemma Rig.K_pair :
    Ev (∀ d e i j (x y z : X), x 0 ∈ band → y 0 = z 0 →
      K s S M a d e i j x (sp z - sp y) =
        (N ^ 3)⁻¹ • pair (row s S M d i x y)
          (multiplier (a (x 0)) (sp x) (row s S M e j x z))) := by
  filter_upwards [h.tuning hm, h.at_lag hm ha] with _ ht he d e i j x y z hx hy
  obtain ⟨R, hR⟩ := ht.finite
  rw [K, Lattice.transform, Lattice.total, tsum_eq_sum (s := R), pair,
    hsum_eq_sum (R ×ˢ Finset.univ), Finset.sum_product]
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [profile, multiplier, pairing_entry, he _ _ x y z hx hy]
  · rintro ⟨k, l⟩ hk
    have hn := hR k (by simpa using hk)
    simp [row, note_zero _ _ _ _ _ _ hn]
  · intro k hk
    rw [profile, ← he _ _ x y z hx hy,
      note_zero _ _ _ _ _ _ (hR k hk), Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_apply, mul_zero]

end

/-!
## Testing the covariance

We test the global target covariance against two observation rows.
By leading-symbol calculus on these rows we can insert localizers,
then use the local symbol hypothesis, freezing it at the anchor.
This gives the predicted covariance K.
-/

/-!
### Localization

The evaluation row is evaluation after an order -1 operator,
with an additional factor of N. Thus if an order zero operator T
has vanishing principal symbol at that location then, modulo lower
order errors, T kills the row: compose the evaluation operator with
T* and use the vanishing at the evaluation point. The error maps
L² to H², hence pointwise controlled. The upshot is an L² error of
size N (up to subpower losses), versus the natural row size N^(3/2).
-/

/-- Microlocal evaluation-row property needed here. -/
structure Resident (u : Hy (FSeq 3 I)) (y : Hy (V 3)) : Prop where
  peak : OBall subpow 1 u (bern N)
  localize {T : Hy (FOp 3 I I)} {b : Hy (MSym 3 I I)} : Leading subpow 0 T b →
    Ev (∀ ξ, b (y, ξ) = 0) → RBall subpow.Little 1 (T u) (bern N)

variable [QTAPI]

lemma zero_eval {T : Hy (FOp 3 I J)} {b : Hy (MSym 3 I J)}
    (ht : Leading subpow (-1) T b) {y : Hy (V 3)} (hy : Ev (∀ ξ, b (y, ξ) = 0))
    {u : Hy (FSeq 3 I)} (hu : Ev (FinSupp u)) (hb : OBall subpow 1 u 1) (j : J) :
    ‖vsynth (T u) y j‖ ≲ₛ 1 := by
  have e : Ev (vsynth ((T - qt 0 b) u) y j = vsynth (T u) y j) := by
    filter_upwards [ht.sym.per, ht.sym.cd (j := 2) le_top, hy, hu] with _ hp hc hz hu
    rw [LinearMap.sub_apply, map_sub, Pi.sub_apply, Pi.sub_apply,
      annihilate hp hc hz hu, sub_zero]
  have op := ht.sub_qt.ord.bd 2
  rw [show (2 : ℝ) + (-1 - 1) = 0 by norm_num, vsob_zero] at op
  vgrow [e, eval_cost (by norm_num) (op.ap hb) y j]

lemma resident_of_eval {u : Hy (FSeq 3 I)} {y : Hy (V 3)}
    (hb : OBall subpow 1 u (bern N)) (hu : Ev (FinSupp u))
    {L : Hy (FOp 3 I J)} {b : Hy (MSym 3 I J)} (hl : Leading subpow (-1) L b)
    (j : J) (he : Ev (∀ w, pair u w = N • vsynth (L w) y j)) :
    Resident u y where
  peak := hb
  localize {T c} ht hz := by
    refine RBall.of_dual ?_
    intro v hv hball
    rw [inv_one] at hball
    have e : Ev (‖pair v (T u)‖ = ‖N‖ * ‖vsynth ((L ∘ₗ adj T) v) y j‖) := by
      filter_upwards [he, hu] with _ he hu
      rw [← conj_pair, Complex.norm_conj, ← hu.pair_adj, he, norm_smul]
      rfl
    have hl' := (hl.comp ht.adj).cong_order (add_zero _)
    have low := zero_eval hl' (y := y) (hz.mono fun h ξ => by simp [h]) hv (.of_ball hball) j
    unfold bern
    vgrow [e, low, Freq.huge.pos, Freq.large]

section

variable [Later] {P : Paint} {s : Hy (Sys I ι)} {S : Hy (Slot I J)}
    {M : Hy ℝ} (h : Rig P s S) (hm : Width M)
include h hm

omit [QTAPI] in
lemma Rig.row_peak (d : Word) (j : J) {x y : Hy X} (hp : Ev (0 ≤ lag x y)) :
    OBall subpow 1 (row s S M d j x y) (bern N) := by
  -- See the row as a special case of a row on an allowable segment.
  let v : X := Pi.single 0 1
  have hf : Ev (∀ t ∈ band, x 0 ≤ (y + t • v) 0) := by
    refine hp.mono fun hp t ht => ?_
    simp [v]
    exact (sub_nonneg.mp hp).trans (le_add_of_nonneg_right ht.1)
  have hl : 1 ≺ₛ N * ‖v‖ := by simpa [v, Pi.norm_single] using Freq.large
  simpa only [zero_smul, add_zero] using
    (h.melody hm x y v hf hl d j).peak (t := 0)
      (.of_forall ⟨le_rfl, zero_le_one⟩)

omit [QTAPI] in
lemma lowered (d : Word) {x y : Hy X}
    (hl : lag x y ≲ₛ N⁻¹) (hp : Ev (0 ≤ lag x y)) :
    Response (-1) (fun ξ => N⁻¹ • note s S M d x y ξ) := by
  refine Freeze.profile _ (fun ξ => ?_)
  by_cases hx : Ev (Patch N M ξ)
  · have r := hm.hard hx
    have rm := r.rpow (Budget.subpow_powers ..) (.const (order d))
      (.of_forall (brk_pos _)) Freq.huge.pos
    refine ((((h.voice_good hm d hl hp).sample ξ).const_smul (.refl _)).const_smul (.refl _)).mono ?_
    ugrow [r, rm, Freq.huge.pos, Ev.of_forall (brk_pos ξ),
      Freq.huge.pos.mono (fun h => Real.rpow_neg h.le (order d))]
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hx, hm.active] with _ hx ha
    have hc : IsClosed {w | Patch N M (check ξ w)} :=
      isClosed_Icc.preimage (continuous_brk.comp (by unfold check; fun_prop))
    filter_upwards [hc.isOpen_compl.mem_nhds (by simpa [check])] with w hw
    rw [note_zero _ _ _ _ _ _ (not_ne_iff.mp (fun h => hw (ha _ h))), smul_zero]

lemma Rig.resident (d : Word) (j : J) {x y : Hy X} (hl : lag x y ≲ₛ N⁻¹)
    (hp : Ev (0 ≤ lag x y)) : Resident (row s S M d j x y) (sp y) := by
  refine resident_of_eval (h.row_peak hm d j hp)
    ((h.tuning hm).mono fun ht => ht.row_finite S d j x y)
    (Leading.freq_mul (f := fun ξ => N⁻¹ • note s S M d x y ξ) (lowered h hm d hl hp)) j ?_
  filter_upwards [h.tuning hm] with _ ht w
  rw [ht.row_pair]
  let f (k : Λ 3) := voice s S M d x y (freq k)
  change N ^ (-order d) • vsynth (mmulOp f w) (sp y) j =
    N • vsynth (mmulOp (N⁻¹ • N ^ (-order d) • f) w) (sp y) j
  simp only [LinearMap.map_smul_of_tower, LinearMap.smul_apply, Pi.smul_apply,
    smul_inv_smul₀ ht.pos.ne']

end

/-! ### Insert cutoffs and freeze a symbol -/

def bracket [UIdx] (u : FSeq 3 I) (T : FOp 3 I I) (v : FSeq 3 I) : ℂ :=
  (N ^ 3)⁻¹ • pair u (T v)

namespace Resident
variable {u v : Hy (FSeq 3 I)} {y : Hy (V 3)}
    {T T' : Hy (FOp 3 I I)} {a : Hy (MSym 3 I I)}

omit [QTAPI] in
lemma change_right (hu : Resident u y)
    (h : RBall subpow.Little 1 (T v - T' v) (bern N)) :
    ‖bracket u T v - bracket u T' v‖ ≺ₛ 1 := by
  have e := RBall.pair_right (x := u) (r := bern N) (by rw [inv_one]; exact hu.peak) h
  unfold bern at e
  simp only [bracket, ← smul_sub, ← pair_sub_right]
  vgrow [e, Freq.huge.pos]

lemma lead_bound (ht : Leading subpow 0 T a) : OBd subpow 1 1 T 1 := by
  simpa only [add_zero, vsob_zero] using ht.ord.bd 0

lemma test_left (hu : Resident u y) (ht : Leading subpow 0 T a)
    (hz : Ev (∀ ξ, a (y, ξ) = 0)) (hv : OBall subpow 1 v (bern N)) :
    ‖bracket u T v‖ ≺ₛ 1 := by
  have e : Ev (pair (adj T u) v = pair u (T v)) := by
    filter_upwards [(lead_bound ht).maps, hv.fits, hu.peak.fits] with _ g hv hu
    exact g.pair_adj_left hv (by rwa [inv_one])
  have d := (hu.localize ht.adj (hz.mono fun h ξ => by simp [h])).pair_one hv
  unfold bern at d
  unfold bracket
  vgrow [d, e, Freq.huge.pos]

lemma insert_both [DecidableEq I] {z : Hy (V 3)} (hu : Resident u y) (hv : Resident v z)
    {L : Hy (FOp 3 I I)} (h : Leading subpow 0 L a) (ht : OBd subpow 1 1 T 1)
    (hy : Ev (∀ ξ, a (y, ξ) = 1)) (hz : Ev (∀ ξ, a (z, ξ) = 1)) :
    ‖bracket u T v - bracket u (L ∘ₗ T ∘ₗ L) v‖ ≺ₛ 1 := by
  have e := Leading.id.sub h
  refine .norm_gap_trans (g := bracket u (T ∘ₗ L) v) ?_ ?_
  · apply hu.change_right
    have d := hv.localize e (hz.mono fun h ξ => by simp [h])
    simpa only [LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      LinearMap.comp_apply, one_mul] using ht.ap_right d
  · have w : OBall subpow 1 (T (L v)) (bern N) := by
      simpa only [one_mul] using ht.ap ((lead_bound h).ap hv.peak)
    have d := hu.test_left e (hy.mono fun h ξ => by simp [h]) w
    simpa only [bracket, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      pair_sub_right, smul_sub] using d

omit [QTAPI] in
lemma frozen_sym {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Hy (PS 3 → E)} (ha : Symb subpow 1 0 0 a) (y : Hy (V 3)) :
    Symb subpow 1 0 0 (fun z => a (y, z.2)) := by
  refine Freeze.profile (fun ξ => a (y, ξ)) (fun ξ => ?_)
  have i := ShiftJet.id (b := subpow) (E := PS 3) (x := 0)
  have hj : AllJetAt subpow (brk ξ ^ (0 : ℝ))
      (fun w => a (symZoom 1 0 (y, ξ) w)) 0 := fun n => ha.jet (y, ξ) n le_top
  simpa only [symZoom, zoom, neg_zero, Real.rpow_zero, Real.rpow_one,
    smul_zero, add_zero, check] using
    ((ShiftJet.const (c := 0)).prodMk i.snd).post hj

omit [QTAPI] in
lemma frozen_lead (ha : Symb subpow 1 0 0 a) (y : Hy (V 3)) :
    Leading subpow 0 (multiplier a y) (fun z => a (y, z.2)) :=
  Leading.freq_mul (f := fun ξ => a (y, ξ)) (frozen_sym ha y)

lemma freeze (hu : Resident u y) (ht : Leading subpow 0 T a) (hv : OBall subpow 1 v (bern N)) :
    ‖bracket u T v - bracket u (multiplier a y) v‖ ≺ₛ 1 := by
  simp only [bracket, ← smul_sub, ← pair_sub_right, ← LinearMap.sub_apply]
  exact hu.test_left (ht.sub (frozen_lead ht.sym y)) (.of_forall (fun _ => sub_self _)) hv

end Resident

variable [Later]

omit [QTAPI] in
lemma rapid_multiplier_near {a : Hy (ℝ → MSym 3 I I)}
    (ha : TRapidSym 0 a) (t : Hy ℝ) {x y : Hy (V 3)} (hxy : ‖x - y‖ ≺ₛ 1) :
    RBd subpow.Little 1 1 (multiplier (a t) x - multiplier (a t) y) 1 := by
  simp only [multiplier, ← map_sub]
  rw [← Wt.fiber_one, rBd_mmulOp_iff]
  intro i j k
  have h := rapid_near (ha.entry i j) (t := t) (u := t) (ξ := freq k) (η := freq k)
    (by ugrow []) hxy (by simp only [sub_self, norm_zero]; ugrow [Freq.huge.pos])
  simp only [Pi.sub_apply, Matrix.sub_apply]
  change 1 * _ ≺₀[subpow] (1 : ℝ) * 1
  ugrow [h]

variable {s : Hy (Sys I ι)} {q : Hy (Spectrum I)} {U : Set (V 3)}
  (W : Window s q U)

lemma Window.localize {u v : Hy (FSeq 3 I)} {x y z : Hy (V 3)}
    (hu : Resident u y) (hv : Resident v z)
    (hy : Ev (y ∈ U)) (hz : Ev (z ∈ U))
    {t : Hy ℝ} (ht : Ev (t ∈ band)) (hxy : ‖y - x‖ ≺ₛ 1) :
    ‖bracket u (targetOp N q t) v - bracket u (multiplier (W.a t) x) v‖ ≺ₛ 1 := by
  classical
  refine .norm_gap_trans (hu.insert_both hv W.leading (W.norm _ ht)
    ((W.identity.and hy).mono (fun h => h.1 y h.2))
    ((W.identity.and hz).mono (fun h => h.1 z h.2))) ?_
  refine .norm_gap_trans (g := bracket u (qt 0 (W.a t)) v) (hu.change_right ?_) ?_
  · simpa only [LinearMap.sub_apply, one_mul] using (W.error t ht).ap hv.peak
  · have h := W.symbol.rapid.basic.at_time t
    refine .norm_gap_trans (hu.freeze ((Leading.qt_left h).mono_budget sharp_le) hv.peak) ?_
    apply hu.change_right
    simpa only [LinearMap.sub_apply, one_mul] using
      (rapid_multiplier_near W.symbol.rapid t hxy).ap hv.peak

/-! ### Apply to the global observation -/

omit [QTAPI] [Freq] [Later] [Fintype I] in
lemma covariance_pair {u v : FSeq 3 I} (hu : FinSupp u) (hv : FinSupp v) (T : FOp 3 I I) :
    pair (outer u v) (toPair T) = pair u (T (vflipConj v)) := by
  classical
  have rev (k : Port I) : reindexOp revFreq (unit k) = unit (revFreq k) := by
    funext l
    change unit k (revFreq l) = _
    have e : k = revFreq l ↔ revFreq k = l :=
      ⟨fun h => by rw [h, revFreq_twice], fun h => by rw [← h, revFreq_twice]⟩
    simp only [unit_apply, eq_comm.trans (e.trans eq_comm)]
  have unit_eq (k : Port I) : asOp (toPair T) (unit k) = T (unit (revFreq k)) := by
    funext l
    change mat _ l k = _
    rw [mat_asOp, toPair_apply]
    rfl
  rw [Stat.Rf.Short.outer_test hu hv]
  congr 1
  change _ = T (reindexOp revFreq (star v))
  rw [← hv.star.sum_unit]
  simp only [map_sum, map_smul, rev, unit_eq]

@[expose] public def test [UIdx] (u v : FSeq 3 I) (C : FPair I I) : ℂ :=
  pair (outer u v) ((N ^ 3)⁻¹ • C)

public lemma Rig.predict {P : Paint} {S : Hy (Slot I J)} {M : Hy ℝ}
    (h : Rig P s S) (hm : Width M) (d e : Word) (i j : J)
    {x y z : Hy X} (hx : Ev (x 0 ∈ band)) (hy : Ev (sp y ∈ U)) (hz : Ev (sp z ∈ U))
    (hp : Ev (0 ≤ lag x y)) (hl : lag x y ≲ₛ N⁻¹) (ht : Ev (y 0 = z 0))
    (hxy : ‖sp y - sp x‖ ≺ₛ 1) :
    ‖test (row s S M d i x y) (row s S M e j x z) (target N (qsum q (x 0))) -
      K s S M W.a d e i j x (sp z - sp y)‖ ≺ₛ 1 := by
  have g : Ev (lag x z = lag x y) := ht.mono fun h => by unfold lag; rw [h]
  have hz' : Resident (row s S M e j x z) (sp z) :=
    h.resident hm e j (by ugrow [g, hl]) ((g.and hp).mono fun a => a.1.symm ▸ a.2)
  have w := W.localize (h.resident hm d i hl hp) hz' hy hz hx hxy
  refine Budget.Bound.trans_strict (.of_ev_eq ?_) w
  filter_upwards [hx, ht, h.K_pair hm W.symbol, h.tuning hm, h.parity hm e] with _ hx ht hk g he
  rw [hk d e i j x y z hx ht, test, target_def, pair_rsmul_right,
    covariance_pair (g.row_finite ..) (g.row_finite ..), he j x z hx]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law
