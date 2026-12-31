module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.RBill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.BillTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Exchange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickCrossWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickGaussNet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickWickAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Stencil

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra

/-!
# Masked and real bills

## Overview

Application of the tensor rules to packets and cylinder fields. For the error
estimates in statistical rendering (V.D4–D5). Includes wiring rules
(also for tariff pairs), reading out Wick-ordered Gaussian fields.

* Deterministic bills: convenience wrappers for `Tariff.RBill`, `MBill`.
  Changing the orientation of spatial indices (`.move`) costs the square
  root of the spatial volume in Fourier space, up to subpower losses. To
  do this even with soft spectral tails, truncate and use tariff stability.
* Contractions: `Splice` is an admissible wiring of two tensors. It gives
  paired tariffs, so one can use frequency-dependent vertex estimates
  (see also `Stat.D.Splice` for the particular junctions used in [V] D4).
* Gaussian readout: for packets with a white bound, high probability of good
  sup bounds after Gaussian evaluation (`gaussNet.bill`, `.cbill`, `.mbill`).
  Uniformity in parameters (even a net and a batch at the same time).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Ultra.Grow

open Micro Ultra
open scoped FastInstances FastInstances.Normed

/-! ## Deterministic bills -/

section

variable [Freq]
variable {I J P Q : Hy Type} {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable {p q r A B : Hy ℝ} {a b : Prop}
variable {m : Family (Mask I)} {x y : Bool}

/-! ### Changing orientation of a spatial slot -/

/-- Effective spectrum fits *literally* in the given radius. -/
structure Reel (r : Hy ℝ) (f : Hy (V n → ι → ℂ)) : Prop where
  reg : TReg f
  spect (k : Hy (Λ n)) : Spect f k → Ev (‖freq k‖ ≤ r)

namespace Reel

theorem pick [PacketAPI] [Testable I] {f : Family (I → V n → ι → ℂ)}
    (hp : Scale p) (h : ∀ i : Family I, Low p (f i)) :
    ∃ r : Hy ℝ, Ev (1 ≤ r) ∧ r ≲ₛ p ∧ ∀ i : Family I, Reel r (f i) := by
  obtain ⟨R, -, hR, hw⟩ := width_low hp h
  exact ⟨max 1 (p * R), .of_forall (le_max_left ..), hp.lower.max (by ugrow [hR]),
    fun i => ⟨(h i).reg, fun k hk => (hw i k hk).mono fun e => e.trans (le_max_right ..)⟩⟩

def box (n : ℕ) (ι : Type) [Fintype ι] (r : ℝ) : Finset (Λ n × ι) :=
  freqBall n r ×ˢ Finset.univ

omit [Freq] in
theorem mem_box {r : ℝ} {k : Λ n × ι} : k ∈ box n ι r ↔ ‖freq k.1‖ ≤ r := by
  simp [box]

theorem sqrt_ball (hp : Scale p) (hr : Ev (1 ≤ r)) (h : r ≲ₛ p) :
    Real.sqrt (freqBall 3 r).card ≲ₛ bern p := by
  have h₁ : Ev (0 ≤ ((freqBall 3 r).card : ℝ)) := .of_forall (Nat.cast_nonneg _)
  have h₂ : Ev (((freqBall 3 r).card : ℝ) ≤ (2 * r)^3) :=
    hr.mono fun h => card_freqBall_le' h
  unfold bern
  ugrow [h₁, h₂, hp.pos, h]

theorem sqrt_box (hp : Scale p) (hr : Ev (1 ≤ r)) (h : r ≲ₛ p) :
    Real.sqrt (box 3 ι r).card ≲ₛ bern p := by
  simp only [box, Finset.card_product, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  ugrow [sqrt_ball hp hr h]

omit [Fintype ι] in
private theorem vsoft_of {u v : Hy (FSeq n ι)} (hu : VSoft u)
    (h : Ev (∀ k, ‖v k‖ ≤ ‖u k‖)) : VSoft v := by
  refine fun i s k => Budget.Bound.trans (.of_le ?_ ?_) (hu i s k)
  · exact .of_forall (mul_nonneg ((sob s).pos k).le (norm_nonneg _))
  · exact h.mono fun h => mul_le_mul_of_nonneg_left (h (k,i)) ((sob s).pos k).le

variable [PacketAPI] {f : Hy (V n → ι → ℂ)}

theorem dust (h : Reel r f) :
    Dust (vanalyze f - projOp (box n ι r) (vanalyze f)) := by
  have hs : VSoft (vanalyze f - projOp (box n ι r) (vanalyze f)) := by
    refine vsoft_of h.reg.vsoft (.of_forall fun k => ?_)
    rw [Pi.sub_apply]
    by_cases hk : k ∈ box n ι r
    · rw [projOp_mem _ hk, sub_self, norm_zero]
      exact norm_nonneg _
    · rw [projOp_notMem _ hk, sub_zero]
  rw [hs.dust_iff]
  intro k i
  rcases ev_or.mp (.of_forall (em (‖freq k‖ ≤ r))) with hk | hk
  · refine Tiny.of_zero (hk.mono fun hk => ?_)
    rw [Pi.sub_apply, projOp_mem _ ((mem_box (k := (k,i))).mpr hk), sub_self, norm_zero]
  · have hsmall : Tiny ‖vanalyze f (k,i)‖ := by
      by_contra bad
      obtain ⟨_, hi, hn⟩ := ((h.spect k (spect_vector.mpr ⟨i, .inl bad⟩)).and hk).exists
      exact hn hi
    refine hsmall.of_eq (hk.mono fun hk => ?_)
    rw [Pi.sub_apply, projOp_notMem _ (mt (mem_box (k := (k,i))).mp hk), sub_zero]

theorem fuzz (h : Reel r f) : f ≋ vsynth (projOp (box n ι r) (vanalyze f)) := by
  have hs : VSoft (projOp (box n ι r) (vanalyze f)) := by
    refine vsoft_of h.reg.vsoft (.of_forall fun k => ?_)
    by_cases hk : k ∈ box n ι r
    · rw [projOp_mem _ hk]
    · rw [projOp_notMem _ hk, norm_zero]
      exact norm_nonneg _
  rw [h.reg.fuzz_dist hs.reg_vsynth]
  exact h.dust.congr (hs.vanalyze_vsynth.mono fun e => by rw [e])

end Reel

section

variable [PacketAPI] [MaskTheory] [Testable (P × I)] {f : Family (P × I → V 3 → ι → ℂ)}

theorem Tariff.FieldCost.masked_move (h : (masked subpow m x).FieldCost f A)
    (hA : Tame A) (hp : Scale p) (hl : ∀ k : Family (P × I), Low p (f k)) :
    (masked subpow m y).FieldCost f (A * bern p) := by
  obtain ⟨r, hr, hb, hf⟩ := Reel.pick hp hl
  exact h.cost.masked_move_tail le_rfl (Reel.box 3 ι r)
    (.mul (.refl _) (Reel.sqrt_box hp hr hb)) (hA.mul (hp.tame.rpow_posBase hp.pos _))
    fun k => (hf k).dust

theorem masked.fieldCost_crude [∀ [UIdx], Fintype I]
    (h : ∀ k : Family (P × I), OBall subpow 1 (vanalyze (f k)) A)
    (hp : Scale p) (hl : ∀ k : Family (P × I), Low p (f k))
    (hle : Fintype.card I * A * bern p ≲ₛ B) (hB : Tame B) :
    (masked subpow m x).FieldCost f B := by
  obtain ⟨r, hr, hb, hf⟩ := Reel.pick hp hl
  exact masked.cost_of_dusttail (Reel.box 3 ι r) h (fun k => (hf k).dust)
    (.trans (.mul (.refl _) (Reel.sqrt_box hp hr hb)) hle) hB

end

namespace Tariff.Bill

theorem masked_move [PacketAPI] [MaskTheory] [Testable (P × I)]
    {f : Family (P × I → V 4 → ι → ℂ)}
    (h : (masked subpow m x).Bill a p f A) :
    (masked subpow m y).Bill a p f (A * bern p) :=
  ⟨h.scale, h.tame.mul (h.scale.tame.rpow_posBase h.scale.pos _), h.bundle,
    fun t => (h.cost t).masked_move h.tame h.scale fun i => (h.low i).slice _⟩

variable [MaskTheory] {f : Family (P × I → V (n + 1) → ι → ℂ)}

theorem masked_restrict (h : (masked subpow m x).Bill a p f A)
    (u : Family (Q → P)) :
    (masked subpow m x).Bill a p (fun k => f (u k.1, k.2)) A :=
  ⟨h.scale, h.tame, fun _ => h.bundle _, fun t => (h.cost t).cost.masked_restrict u⟩

theorem masked_pull (h : (masked subpow m x).Bill a p f A)
    {n : Family (Mask J)} (u : Family (J → I))
    (hinj : Ev (Function.Injective u))
    (hmix : Ev (∀ j k, u (n.mix j k) = m.mix (u j) (u k))) :
    (masked subpow n x).Bill a p (fun k => f (k.1, u k.2)) A :=
  ⟨h.scale, h.tame, fun _ => h.bundle _, fun t => (h.cost t).cost.masked_pull u hinj hmix⟩

theorem masked_forget (h : (masked subpow (mask false) false).Bill a p f A) :
    (masked subpow m x).Bill a p f A :=
  ⟨h.scale, h.tame, h.bundle, fun t => (h.cost t).cost.masked_forget⟩

theorem param_smul (h : (masked subpow m x).Bill a p f A)
    (w : Family (P → ℂ)) (hw : ∀ i : Family P, ‖w i‖ ≲ₛ B) (hB : Tame B) :
    (masked subpow m x).Bill a p (fun k => w k.1 • f k) (B * A) := by
  refine ⟨h.scale, hB.mul h.tame, fun k => (h.bundle k).csmul (Pay.polyBound (hw _) hB),
    fun t => ?_⟩
  refine ((h.cost t).cost.param_smul le_rfl w hw hB.nz).congr (.of_forall ?_)
  intro; funext k
  exact (map_smul vanalyze _ _).symm

end Tariff.Bill

/-! ### Real bills -/

namespace Tariff.RBill

def inj : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  .pi fun i => Complex.ofRealCLM.comp (.proj i)

def re : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  .pi fun i => Complex.reCLM.comp (.proj i)

variable {t : Tariff subpow I} {f g : Family (I → V 4 → ι → ℝ)}

theorem cbill (h : t.RBill a p f A) :
    t.CBill a p (fun i x j => (f i x j : ℂ)) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).map inj, h.cost⟩

theorem of_cbill (h : t.CBill a p (fun i x j => (f i x j : ℂ)) A) :
    t.RBill a p f A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).map re, h.cost⟩

theorem low (h : t.RBill a p f A) (i : Family I) : CLow p (f i) :=
  (h.bundle i).low

theorem trans (h : t.RBill a p f A) (hAB : A ≲ₛ B) (hB : Tame B) :
    t.RBill a p f B :=
  ⟨h.scale, hB, h.bundle, h.cost.trans hAB⟩

theorem adjust (h : t.RBill a p f A) (hAB : A ≐ₛ B) : t.RBill a p f B :=
  h.trans hAB.1 (h.tame.of_same hAB)

theorem freq (h : t.RBill a p f A) (w : Widen a p b q) : t.RBill b q f A :=
  ⟨w.scale, h.tame, fun i => (h.bundle i).freq w, h.cost⟩

theorem loosen (h : t.RBill a p f A) (w : b → a) : t.RBill b p f A :=
  h.freq (.flag h.scale w)

theorem broaden (h : t.RBill a p f A) (hq : Scale q) (w : p ≲ₛ q) :
    t.RBill False q f A :=
  h.freq (.low hq w)

theorem atBottom (h : t.RBill a p f A) (hp : ¬ High p) : t.RBill b p f A :=
  h.freq (.atBottom h.scale hp)

theorem congr (h : t.RBill a p f A) (e : Ev (f = g)) : t.RBill a p g A :=
  of_cbill (h.cbill.congr (e.mono fun e => by rw [e]))

theorem zero (hp : Scale p) (hA : Tame A) :
    t.RBill a p (0 : Family (I → V 4 → ι → ℝ)) A :=
  ⟨hp, hA, fun _ => .zero, .zero hA.nz⟩

theorem add (h : t.RBill a p f A) (k : t.RBill a p g A) : t.RBill a p (f + g) A :=
  of_cbill ((h.cbill.add k.cbill).congr (.of_forall (by
    intro; funext i x j; exact (Complex.ofReal_add ..).symm)))

theorem neg (h : t.RBill a p f A) : t.RBill a p (-f) A :=
  of_cbill (h.cbill.neg.congr (.of_forall (by
    intro; funext i x j; exact (Complex.ofReal_neg ..).symm)))

theorem sub (h : t.RBill a p f A) (k : t.RBill a p g A) : t.RBill a p (f - g) A := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem rsmul (h : t.RBill a p f A) (hr : r ≲ₛ B) (hB : Tame B) :
    t.RBill a p (r • f) (B * A) :=
  of_cbill ((h.cbill.rsmul hr hB).congr (.of_forall (by
    intro; funext i x j; exact (map_smul Complex.ofRealCLM _ _).symm)))

theorem rsmul₁ (h : t.RBill a p f A) (hr : r ≲ₛ 1) : t.RBill a p (r • f) A := by
  simpa only [one_mul] using h.rsmul hr .one

theorem sum {K : Type*} {s : Finset K} {f : Family (K → I → V 4 → ι → ℝ)}
    (hp : Scale p) (hA : Tame A) (h : ∀ j ∈ s, t.RBill a p (f j) A) :
    t.RBill a p (∑ j ∈ s, f j) A :=
  of_cbill ((CBill.sum hp hA (fun j hj => (h j hj).cbill)).congr (.of_forall (by
    intro; funext i x k; simp only [Finset.sum_apply, Complex.ofReal_sum])))

protected theorem recenter (h : t.RBill a p f A) (k : Hy ℤ) :
    t.RBill a p (fun i => Cyl.recenter k (f i)) A :=
  of_cbill (h.cbill.recenter k)

section
variable [Testable J] {s : Family (Finset J)}
variable {f : Family (J → I → V 4 → ι → ℝ)} {w : Family (J → ℝ)}

theorem hsum_weighted (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲[poly] 1)
    (hw : (∑ j ∈ s, |w j|) ≲ₛ A)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.RBill a p (f j) (w j)) :
    t.RBill a p (∑ j ∈ s, f j) A :=
  of_cbill ((CBill.hsum_weighted (f := fun j i x d => f j i x d) hp hA hs hw
    (fun j hj => (h j hj).cbill)).congr
    (.of_forall (by intro; funext i x k; simp only [Finset.sum_apply, Complex.ofReal_sum])))

theorem hsum (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲ₛ 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.RBill a p (f j) A) :
    t.RBill a p (∑ j ∈ s, f j) A := by
  refine .hsum_weighted (w := fun _ => A) hp hA (hs.mono subpow_le_poly) ?_ h
  simp only [Finset.sum_const, nsmul_eq_mul]
  ugrow [hs]

end

variable [PacketAPI]

theorem map [Testable I] (L : (ι → ℝ) →L[ℝ] (κ → ℝ))
    (h : t.RBill a p f A) (ht : t.IsReal) :
    t.RBill a p (fun i y => L (f i y)) A :=
  of_cbill (h.cbill.rmap (inj.comp (L.comp re)) ht)

theorem fuzz (h : t.RBill a p f A) (hg : ∀ i : Family I, CReg (g i))
    (e : ∀ i : Family I, f i ≋ g i) : t.RBill a p g A := by
  let L := inj (ι := ι)
  exact of_cbill (h.cbill.fuzz (fun i => (hg i).map L)
    fun i y => ((e i y).mul_left (x := ‖L‖) (.const _)).of_bound
      (.of_le (.of_forall dist_nonneg) (.of_forall (L.lipschitzWith.dist_le_mul ..))))

theorem slip (h : (basic subpow I).RBill a p f A) (i : Family I) :
    CSlip a p (f i) A :=
  (h.cbill.slip i).map re

theorem of_slip (hp : Scale p) (hA : Tame A) (h : ∀ i : Family I, CSlip a p (f i) A) :
    (basic subpow I).RBill a p f A :=
  of_cbill (.of_slip hp hA fun i => (h i).map inj)

end Tariff.RBill

/-! ### Real masked batch bills -/

namespace MBill

variable {f g : Family (P → I → V 4 → ι → ℝ)}

theorem of_rbill (h : (masked subpow m x).RBill a p (Function.uncurry f) A) :
    MBill m x a p f A := h

theorem cbill (h : MBill m x a p f A) :
    (masked subpow m x).CBill a p (fun k y j => (f k.1 k.2 y j : ℂ)) A :=
  h.rbill.cbill

theorem of_cbill (h : (masked subpow m x).CBill a p (fun k y j => (f k.1 k.2 y j : ℂ)) A) :
    MBill m x a p f A :=
  of_rbill (.of_cbill h)

theorem low (h : MBill m x a p f A) (i : Family P) (j : Family I) : CLow p (f i j) :=
  (h.bundle i j).low

theorem trans (h : MBill m x a p f A) (hAB : A ≲ₛ B) (hB : Tame B) :
    MBill m x a p f B :=
  h.rbill.trans hAB hB

theorem adjust (h : MBill m x a p f A) (hAB : A ≐ₛ B) : MBill m x a p f B :=
  h.trans hAB.1 (h.tame.of_same hAB)

theorem freq (h : MBill m x a p f A) (w : Widen a p b q) : MBill m x b q f A :=
  h.rbill.freq w

theorem loosen (h : MBill m x a p f A) (w : b → a) : MBill m x b p f A :=
  h.freq (.flag h.scale w)

theorem broaden (h : MBill m x a p f A) (hq : Scale q) (w : p ≲ₛ q) :
    MBill m x False q f A :=
  h.freq (.low hq w)

theorem atBottom (h : MBill m x a p f A) (hp : ¬ High p) : MBill m x b p f A :=
  h.freq (.atBottom h.scale hp)

theorem congr (h : MBill m x a p f A) (e : Ev (f = g)) : MBill m x a p g A :=
  of_rbill (h.rbill.congr (e.mono fun e => by rw [e]))

theorem zero (hp : Scale p) (hA : Tame A) :
    MBill m x a p (0 : Family (P → I → V 4 → ι → ℝ)) A :=
  of_rbill (Tariff.RBill.zero hp hA)

theorem add (h : MBill m x a p f A) (k : MBill m x a p g A) : MBill m x a p (f + g) A :=
  h.rbill.add k.rbill

theorem neg (h : MBill m x a p f A) : MBill m x a p (-f) A :=
  h.rbill.neg

theorem sub (h : MBill m x a p f A) (k : MBill m x a p g A) : MBill m x a p (f - g) A := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem rsmul (h : MBill m x a p f A) (hr : r ≲ₛ B) (hB : Tame B) :
    MBill m x a p (r • f) (B * A) :=
  h.rbill.rsmul hr hB

theorem rsmul₁ (h : MBill m x a p f A) (hr : r ≲ₛ 1) : MBill m x a p (r • f) A := by
  simpa only [one_mul] using h.rsmul hr .one

theorem sum {K : Type*} {s : Finset K} {f : Family (K → P → I → V 4 → ι → ℝ)}
    (hp : Scale p) (hA : Tame A) (h : ∀ j ∈ s, MBill m x a p (f j) A) :
    MBill m x a p (∑ j ∈ s, f j) A :=
  of_rbill ((Tariff.RBill.sum hp hA (fun j hj => (h j hj).rbill)).congr (.of_forall (by
    intro; funext i; simp only [Function.uncurry, Finset.sum_apply])))

protected theorem recenter (h : MBill m x a p f A) (k : Hy ℤ) :
    MBill m x a p (fun i j => Cyl.recenter k (f i j)) A :=
  h.rbill.recenter k

section
variable [Testable J] {s : Family (Finset J)}
variable {f : Family (J → P → I → V 4 → ι → ℝ)} {w : Family (J → ℝ)}

theorem hsum_weighted (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲[poly] 1)
    (hw : (∑ j ∈ s, |w j|) ≲ₛ A)
    (h : ∀ j : Family J, Ev (j ∈ s) → MBill m x a p (f j) (w j)) :
    MBill m x a p (∑ j ∈ s, f j) A :=
  of_rbill ((Tariff.RBill.hsum_weighted (f := fun j => Function.uncurry (f j)) hp hA hs hw
    (fun j hj => (h j hj).rbill)).congr
      (.of_forall (by intro; funext i; simp only [Function.uncurry, Finset.sum_apply])))

theorem hsum (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲ₛ 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → MBill m x a p (f j) A) :
    MBill m x a p (∑ j ∈ s, f j) A := by
  refine .hsum_weighted (w := fun _ => A) hp hA (hs.mono subpow_le_poly) ?_ h
  simp only [Finset.sum_const, nsmul_eq_mul]
  ugrow [hs]

end

theorem fuzz [PacketAPI] (h : MBill m x a p f A)
    (hg : ∀ (i : Family P) (j : Family I), CReg (g i j))
    (e : ∀ (i : Family P) (j : Family I), f i j ≋ g i j) : MBill m x a p g A :=
  of_rbill (h.rbill.fuzz (fun _ => hg _ _) (fun _ => e _ _))

variable [MaskTheory]

theorem restrict (h : MBill m x a p f A) (u : Family (Q → P)) :
    MBill m x a p (fun i => f (u i)) A :=
  ⟨h.scale, h.tame, fun _ => h.bundle .., fun j => ((h.cbill.spot j).masked_restrict u).cost⟩

theorem pull (h : MBill m x a p f A)
    {n : Family (Mask J)} (u : Family (J → I))
    (hinj : Ev (Function.Injective u))
    (hmix : Ev (∀ j k, u (n.mix j k) = m.mix (u j) (u k))) :
    MBill n x a p (fun i j => f i (u j)) A :=
  ⟨h.scale, h.tame, fun _ => h.bundle ..,
    fun j => ((h.cbill.spot j).masked_pull u hinj hmix).cost⟩

theorem forget (h : MBill (mask false) false a p f A) :
    MBill m x a p f A :=
  ⟨h.scale, h.tame, h.rbill.bundle, fun j => (h.cbill.spot j).masked_forget.cost⟩

theorem move [PacketAPI] [Testable (P × I)] (h : MBill m x a p f A) :
    MBill m y a p f (A * bern p) :=
  ⟨h.scale, h.tame.mul (h.scale.tame.rpow_posBase h.scale.pos _),
    h.rbill.bundle, fun j => (h.cbill.spot j).masked_move.cost⟩

theorem param_rsmul (h : MBill m x a p f A)
    (w : Family (P → ℝ)) (hw : ∀ i : Family P, w i ≲ₛ B) (hB : Tame B) :
    MBill m x a p (fun i => w i • f i) (B * A) := by
  refine ⟨h.scale, hB.mul h.tame,
    fun k => (h.bundle k.1 k.2).const_smul (Pay.polyBound (hw k.1) hB),
    fun j => ?_⟩
  have hs := (h.cbill.spot j).param_smul (fun i => w i) (fun i => by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    ugrow [hw i]) hB
  refine hs.cost.congr (.of_forall ?_)
  intro; funext k
  rw [Complex.coe_smul, ← map_smul]
  congr 1
  funext y d
  exact (map_smul Complex.ofRealCLM _ _).symm

theorem param_rsmul₁ (h : MBill m x a p f A)
    (w : Family (P → ℝ)) (hw : ∀ i : Family P, w i ≲ₛ 1) :
    MBill m x a p (fun i => w i • f i) A := by
  simpa only [one_mul] using h.param_rsmul w hw .one

end MBill

/-! ### Comparing with unmasked bills -/

section

variable [MaskTheory]

namespace Tariff

theorem Cost.masked_basic {b : Budget} {X : Hy Type} {f : Family (P × I → Arr X)}
    (h : (masked b m x).Cost f A) :
    (basic b (P × I)).Cost f A :=
  cost_basic.mpr ⟨h.nz, h.masked_ball⟩

theorem Cost.masked_unit {b : Budget} {X : Hy Type} {f : Family (P × Unit → Arr X)}
    (h : (basic b (P × Unit)).Cost f A) :
    (masked b (mask true) true).Cost f A :=
  masked.cost_of_hs h.nz fun i =>
    ((cost_basic.mp h).2 (i, ())).reindex (.of_forall fun h => Prod.ext rfl h)

namespace Bill

theorem masked_basic {f : Family (P × I → V (n + 1) → ι → ℂ)}
    (h : (masked subpow m x).Bill a p f A) :
    (basic subpow (P × I)).Bill a p f A :=
  ⟨h.scale, h.tame, h.bundle, fun t => (h.cost t).cost.masked_basic⟩

theorem masked_unit {f : Family (P × Unit → V (n + 1) → ι → ℂ)}
    (h : (basic subpow (P × Unit)).Bill a p f A) :
    (masked subpow (mask true) true).Bill a p f A :=
  ⟨h.scale, h.tame, h.bundle, fun t => (h.cost t).cost.masked_unit⟩

theorem masked_crude [PacketAPI] [Testable (P × I)] [∀ [UIdx], Fintype I]
    {f : Family (P × I → V 4 → ι → ℂ)}
    (h : (basic subpow (P × I)).Bill a p f A)
    (hle : Fintype.card I * A * bern p ≲ₛ B) (hB : Tame B) :
    (masked subpow m x).Bill a p f B :=
  ⟨h.scale, hB, h.bundle,
    fun t => masked.fieldCost_crude (cost_basic.mp (h.cost t).cost).2 h.scale
      (fun i => (h.low i).slice _) hle hB⟩

end Bill

end Tariff

namespace MBill

variable {f : Family (P → I → V 4 → ι → ℝ)} [PacketAPI]

theorem map [Testable (P × I)] (L : (ι → ℝ) →L[ℝ] (κ → ℝ))
    (h : MBill m x a p f A) :
    MBill m x a p (fun i j y => L (f i j y)) A :=
  h.rbill.map L masked.isReal

theorem slip (h : MBill m x a p f A) (i : Family P) (j : Family I) :
    CSlip a p (f i j) A := by
  have hb : (Tariff.basic subpow (P × I)).RBill a p (Function.uncurry f) A :=
    ⟨h.scale, h.tame, h.rbill.bundle, fun k => (h.cbill.spot k).masked_basic.cost⟩
  exact hb.slip (i,j)

theorem unit {f : Family (P → Unit → V 4 → ι → ℝ)}
    (hp : Scale p) (hA : Tame A) (h : ∀ i : Family P, CSlip a p (f i ()) A) :
    MBill (mask true) true a p f A := by
  have hb : (Tariff.basic subpow (P × Unit)).RBill a p (Function.uncurry f) A :=
    .of_slip hp hA fun k => h k.1
  exact ⟨hp, hA, hb.bundle, fun k => (hb.cbill.spot k).masked_unit.cost⟩

theorem crude [Testable (P × I)] [∀ [UIdx], Fintype I]
    (hp : Scale p) (hA : Tame A)
    (h : ∀ (i : Family P) (j : Family I), CSlip a p (f i j) A)
    (hle : Fintype.card I * A * bern p ≲ₛ B) (hB : Tame B) :
    MBill m x a p f B := by
  have hb : (Tariff.basic subpow (P × I)).RBill a p (Function.uncurry f) A :=
    .of_slip hp hA fun k => h k.1 k.2
  exact ⟨hp, hB, hb.bundle, fun k => ((hb.cbill.spot k).masked_crude hle hB).cost⟩

end MBill

end

/-! ## Contractions -/

/-! ### Recovery of sums in cable labels -/

variable {K : Hy Type}

namespace Tariff

/-- Resolve a tensor into finer summands indexed also by a cable. The
tariff tests only the sum. -/
def hook (t : Tariff subpow I) (C : Hy Type) [∀ [UIdx], Fintype C] [Testable C]
    (hc : ↑(Fintype.card C) ≲[poly] 1) : Tariff subpow (I × C) :=
  t.pullSum Finset.univ Prod.mk hc

variable {t : Tariff subpow I}
variable {C : Hy Type} [∀ [UIdx], Fintype C] [Testable C] {hc : ↑(Fintype.card C) ≲[poly] 1}

theorem IsReal.hook (ht : t.IsReal) : (t.hook C hc).IsReal :=
  ht.pullSum

theorem cost_hook {X : Hy Type} {f : Family (I × C → Arr X)} :
    (t.hook C hc).Cost f A ↔ t.Cost (fun i => ∑ c, f (i,c)) A :=
  cost_pullSum

theorem Bill.hook {f : Family (I × C → V (n + 1) → ι → ℂ)}
    (h : (t.hook C hc).Bill a p f A) :
    t.Bill a p (fun i => ∑ c, f (i,c)) A :=
  h.unpullSum

theorem CBill.hook {f : Family (I × C → V 4 → ι → ℂ)}
    (h : (t.hook C hc).CBill a p f A) :
    t.CBill a p (fun i => ∑ c, f (i,c)) A :=
  h.unpullSum

theorem RBill.hook {f : Family (I × C → V 4 → ι → ℝ)}
    (h : (t.hook C hc).RBill a p f A) :
    t.RBill a p (fun i => ∑ c, f (i,c)) A := by
  refine .of_cbill (h.cbill.hook.congr (.of_forall ?_))
  intro; funext i x j
  simp only [Finset.sum_apply, Complex.ofReal_sum]

theorem Pairs.hook {u : Tariff subpow J} {v : Tariff subpow K}
    {left : Family (K → I)} {right : Family (K → J)}
    (h : Pairs p q r t u v left right A)
    (hc : ↑(Fintype.card C) ≲[poly] 1) :
    Pairs p q r (t.hook C hc) u (v.hook C hc)
      (fun k => (left k.1, k.2)) (fun k => right k.1) A := by
  refine ⟨h.tame, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ ha hb hd hx hy fee
  rw [cost_hook] at hx ⊢
  simpa only [map_sum, LinearMap.sum_apply] using h.cost ha hb hd hx hy fee

end Tariff

/-! ### A pairing of masked tariffs by tensor wiring -/

namespace Wire

variable {I J K C P : Type}

def first (w : Wire I J K C) (k : (P × K) × C) : P × I :=
  (k.1.1, w.leftLabel k.1.2 k.2)

def second (w : Wire I J K C) (k : (P × K) × C) : P × J :=
  (k.1.1, w.rightLabel k.1.2 k.2)

end Wire

section

variable {C : Hy Type} [∀ [UIdx], Fintype C]

/-- Oriented wiring hypothesis for a pair of masks and output mask.
`C` is the cable label space. -/
structure Splice (p q r : Hy ℝ) (w : Family (Wire I J K C))
    (m : Family (Mask I)) (x : Bool) (n : Family (Mask J)) (y : Bool)
    (o : Family (Mask K)) (z : Bool) (L : Hy ℝ) : Prop where
  card : ↑(Fintype.card C) ≲[poly] 1
  oriented : Ev (w.Oriented m n o x y)
  pay : CanPay subpow p q r (!x) (!y) z L
  tame : Tame L

variable [MaskTheory] {n : Family (Mask J)} {o : Family (Mask K)} {z : Bool} {L : Hy ℝ}

theorem Splice.pairs [Testable C] {w : Family (Wire I J K C)}
    (h : Splice p q r w m x n y o z L) :
    Tariff.Pairs p q r (masked subpow m x) (masked subpow n y)
      ((masked (P := P) subpow o z).hook C h.card) w.first w.second L := by
  refine ⟨h.tame, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ D _ _ hd hx hy fee
  have hc := hx.wire hy le_rfl (fee.mask.pay h.pay) (hd.mul h.tame).nz h.oriented h.card
  rw [Tariff.cost_hook]
  exact hc.trans (.of_ev_eq (.of_forall (by intro; rw [mul_comm L D])))

theorem Splice.pairs_unit {w : Family (Wire I J K Unit)}
    (h : Splice p q r w m x n y o z L) :
    Tariff.Pairs p q r (masked subpow m x) (masked subpow n y)
      (masked (P := P) subpow o z) (fun k => w.first (k, ())) (fun k => w.second (k, ())) L := by
  refine ⟨h.tame, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ ha hb hd hx hy fee
  have hc := Tariff.cost_hook.mp (h.pairs.cost ha hb hd hx hy fee)
  simpa only [Fintype.sum_unique] using hc

omit [MaskTheory] in
theorem Splice.unit {w : Family (Wire I J K Unit)}
    (hw : Ev (w.Oriented m n o x y)) (h : CanPay subpow p q r (!x) (!y) z L) (hL : Tame L) :
    Splice p q r w m x n y o z L :=
  ⟨.const _, hw, h, hL⟩

namespace masked

theorem pairs (h : CanPay subpow p q r (!x) (!y) z L) (hL : Tame L) :
    Tariff.Pairs p q r (masked subpow m x) (masked subpow n y)
      (masked (P := P) subpow (m.prod n) z)
      (fun k => (k.1, k.2.1)) (fun k => (k.1, k.2.2)) L :=
  (Splice.unit (.of_forall (Wire.zip_oriented m n x y)) h hL).pairs_unit

theorem pairs_unit_left {u : Family (Mask Unit)}
    (h : CanPay subpow p q r (!x) (!y) z L) (hL : Tame L) :
    Tariff.Pairs p q r (masked subpow u x) (masked subpow n y)
      (masked (P := P) subpow n z) (fun k => (k.1, ())) id L :=
  (Splice.unit (.of_forall (Wire.leftUnit_oriented u n x y)) h hL).pairs_unit

theorem pairs_unit_right {u : Family (Mask Unit)}
    (h : CanPay subpow p q r (!x) (!y) z L) (hL : Tame L) :
    Tariff.Pairs p q r (masked subpow m x) (masked subpow u y)
      (masked (P := P) subpow m z) id (fun k => (k.1, ())) L :=
  (Splice.unit (.of_forall (Wire.rightUnit_oriented m u x y)) h hL).pairs_unit

end masked

/-! ### Example: product by a fixed complex bilinear map -/

variable [ExchangeAPI] [Testable C] [Testable (P × I)] [Testable (P × J)] [Testable (P × K)]
variable {w : Family (Wire I J K C)} {c : Prop} {σ : Type} [Fintype σ]

theorem Tariff.Bill.wire {f : Family (P × I → V 4 → ι → ℂ)}
    {g : Family (P × J → V 4 → κ → ℂ)}
    (hf : (masked subpow m x).Bill a p f A)
    (hg : (masked subpow n y).Bill b q g B)
    (h : Splice p q r w m x n y o z L)
    (band : BandMix a p b q c r)
    (M : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) →ₗ[ℂ] (σ → ℂ)) :
    (masked subpow o z).Bill c r
      (fun k => w.run (fun i j x => M (f (k.1,i) x) (g (k.1,j) x)) k.2)
      (L * A * B) :=
  (h.pairs.bill band hf hg M).hook

theorem Tariff.CBill.wire [Later] {f : Family (P × I → V 4 → ι → ℂ)}
    {g : Family (P × J → V 4 → κ → ℂ)}
    (hf : (masked subpow m x).CBill a p f A)
    (hg : (masked subpow n y).CBill b q g B)
    (h : Splice p q r w m x n y o z L)
    (band : BandMix a p b q c r)
    (M : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) →ₗ[ℂ] (σ → ℂ)) :
    (masked subpow o z).CBill c r
      (fun k => w.run (fun i j x => M (f (k.1,i) x) (g (k.1,j) x)) k.2)
      (L * A * B) :=
  (h.pairs.cbill band hf hg M).hook

end
end

/-!
## Gaussian readout

Cost of a white tensor at Gaussian realization. Arbitrarily many adaptive
parameters. High probability for sup bounds in physical coordinates, via
spatial point tests and a spacetime grid.
-/

open Filter

variable {ι : Type} [Fintype ι]

private def evaluation (r : ℝ) (x : V 3) : Op (Λ 3 × ι) ι :=
  LinearMap.proj x ∘ₗ vsynth ∘ₗ projOp (Reel.box 3 ι r)

private theorem bd_evaluation (r : ℝ) (x : V 3) :
    Bd 1 1 (evaluation (ι := ι) r x) (Real.sqrt (freqBall 3 r).card) := by
  refine .of_unit_ball fun u hu => ?_
  let v := projOp (Reel.box 3 ι r) u
  have hv : Ball ((1 : Wt (Λ 3)).fiber) v 1 := hu.proj _
  have h := hv.pr_norms.rsmul (Real.sqrt (freqBall 3 r).card)
  rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_one] at h
  apply h.dom
  intro i
  simp only [Wt.one_apply, one_mul, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_of_nonneg (wnorm_nonneg ..)]
  apply (hv.pr i).fits.self.synth_finite
  intro k hk
  exact projOp_notMem (i := (k,i)) u (fun h => hk (Finset.mem_product.mp h).1)

private theorem ball_pi (u : ι → ℂ) :
    Ball 1 u (Real.sqrt (Fintype.card ι) * ‖u‖) := by
  refine Ball.of_energy (hasSum_fintype _) (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.card_univ, ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Wt.one_apply, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) _

variable [Freq] {p A D : Hy ℝ} {I T : Hy Type}

theorem Tariff.FieldCost.spatial_point [PacketAPI] [Testable I]
    {t : Tariff subpow I} {f : Family (I → V 3 → ι → ℂ)}
    (h : t.FieldCost f A) (hp : Scale p) (hA : Tame A)
    (hf : ∀ i : Family I, Low p (f i)) (x : Hy (V 3)) :
    t.Cost (fun i => f i x) (bern p * A) := by
  obtain ⟨r, hr, hb, hw⟩ := Reel.pick hp hf
  have he : OBd subpow 1 1 (evaluation (ι := ι) r x) (bern p) :=
    (RBd.of_ball (.of_forall (bd_evaluation r x))).trans (Reel.sqrt_ball hp hr hb)
  have ht : Tame (bern p) := hp.tame.rpow_posBase hp.pos _
  refine (h.cost.map he ht.nz).of_dust (ht.mul hA) fun i => ?_
  exact ⟨_, .of_forall (ball_pi _),
    (Tiny.mul_left ((hw i).fuzz.norm_sub x) (.const _)).little⟩

variable {K : Hy Type} [∀ [UIdx], Fintype K] [∀ [UIdx], Fintype I] {d : ℕ}

theorem card_labels_poly (e : Family (I ≃ (Fin d → K)))
    (hK : ↑(Fintype.card K) ≲[poly] 1) : ↑(Fintype.card I) ≲[poly] 1 := by
  have he : Ev (Fintype.card I = Fintype.card K ^ d) :=
    .of_forall ((Fintype.card_congr e).trans (by simp))
  have h : (Fintype.card K : ℝ)^d ≲[poly] 1 := by
    simpa only [one_pow] using hK.pow d
  exact (Budget.Bound.of_ev_eq (he.mono fun H => by rw [H, Nat.cast_pow])).trans h

private theorem sqrt_dom (hs : max 1 D ≲ₛ 1) (d : ℕ) : Real.sqrt (max 1 D)^d ≲ₛ 1 := by
  have h : Real.sqrt (max 1 D) ≲ₛ 1 := by ugrow [hs]
  simpa only [one_pow] using h.pow d

private theorem norm_pi_bound {v : Hy (ι → ℂ)} (h : OBall subpow 1 v A) : ‖v‖ ≲ₛ A := by
  obtain ⟨B, hv, hb⟩ := h
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (hv.mono fun h => ?_)) hb
  exact (pi_norm_le_iff_of_nonneg h.nonneg).mpr fun i => by
    simpa only [Wt.one_apply, one_mul] using h.coord i

theorem Tariff.FieldCost.gauss_point [MaskTheory] [WickTheory] [PacketAPI]
    [Testable (T × I)] {f : Family (T × I → V 3 → ι → ℂ)}
    (h : (masked subpow (mask false) true).FieldCost f A)
    (hs : max 1 D ≲ₛ 1) (hp : Scale p) (hA : Tame A)
    (hf : ∀ k : Family (T × I), Low p (f k)) (x : Hy (V 3))
    (hi : ↑(Fintype.card I) ≲[poly] 1)
    (e : Family (I ≃ (Fin d → K))) :
    ∀ᶠ (g : Family (K → ℝ)) in gauss K D, ∀ t : Family T,
      ‖wickEval e g (fun i => f (t,i) x)‖ ≲ₛ A * bern p := by
  have ho : Open subpow (mask false) (fun t (k : I × ι) => f (t,k.1) x k.2)
      (A * bern p) :=
    (((h.spatial_point hp hA hf x).open_out hi).move (y := false) Finset.univ
      (.of_forall fun _ _ j hj => absurd (Finset.mem_univ j) hj)).trans (by ugrow [])
  filter_upwards [ho.wickEval_vec e] with _ hg
  exact fun t => (norm_pi_bound (hg t)).trans (by ugrow [sqrt_dom hs d])

/-! ### A fixed stencil captures peaks uniformly in the scale -/

private theorem le_cap (h : p ≺ₛ capFreq) : Ev (p ≤ capFreq) := by
  rcases ev_or.mp (.of_forall (le_total p capFreq)) with h'|h'
  · exact h'
  · exact (h (.of_le (capFreq_pos.mono le_of_lt) h')).elim

variable {a : Prop}

theorem Stencil.stamp [PacketAPI] {n : ℕ} {f : Hy (V n → ι → ℂ)}
    (hp : Scale p) (hA : Tame A) (h : Bundle a p f)
    (hb : ∀ x : Hy (V n), Ev (x ∈ Stencil.points n capFreq) → ‖f x‖ ≲ₛ A) :
    Stamp a p f A := by
  have hr : Reel capFreq f := ⟨h.low.reg, fun k hk =>
    le_cap (fun g => hp.cap (g.trans (h.low.spect hk)))⟩
  let u : Hy (FSeq n ι) := projOp (Reel.box n ι capFreq) (vanalyze f)
  have band : Ev (Stencil.Band capFreq u) :=
    .of_forall fun i hi => projOp_notMem _ (mt Reel.mem_box.mp hi.not_ge)
  have diff (x : Hy (V n)) (i : Hy ι) : ‖f x i - vsynth u x i‖ ≲ₛ A :=
    .trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_le_pi_norm (f x - vsynth u x) i)))
      ((hr.fuzz.norm_sub x).small hA)

  have peak : Peak subpow u A := by
    refine Stencil.peak (le_cap Scale.one.cap) band fun x hx i => ?_
    have hfi : ‖f x i‖ ≲ₛ A :=
      .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm _ _))) (hb x hx)
    simpa only [neg_sub, sub_add_cancel] using Pay.add (Pay.neg (diff x i)) hfi
  refine .pi hp hA fun i => ⟨hp, hA, h.apply i, fun x => ?_⟩
  simpa only [sub_add_cancel] using Pay.add (diff x i) (peak.at_x x i)

theorem gauss_weight_poly [MaskTheory] [WickTheory] (hs : max 1 D ≲ₛ 1)
    (hi : ↑(Fintype.card I) ≲[poly] 1)
    (e : Family (I ≃ (Fin d → K))) :
    ∀ᶠ (g : Family (K → ℝ)) in gauss K D, ∀ i : Family I, wickWeight g (e i) ≲[poly] 1 := by
  filter_upwards [gauss_weight (b := poly) e] with g hg
  intro i
  have hb := hg.coord i
  simp only [Wt.one_apply, one_mul, Complex.norm_real, Real.norm_eq_abs] at hb
  ugrow [hb, hi, (sqrt_dom hs d).mono subpow_le_poly]

theorem Bundle.wick [Testable I] {g : Family (K → ℝ)}
    {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Family (I → V n → E)}
    (hi : ↑(Fintype.card I) ≲[poly] 1)
    (e : Family (I ≃ (Fin d → K)))
    (hg : ∀ i : Family I, wickWeight g (e i) ≲[poly] 1)
    (hf : ∀ i : Family I, Bundle a p (f i)) :
    Bundle a p (wickEval e g f) := by
  simp only [wickEval_apply]
  exact ⟨.hsum hi fun i _ => ((hf i).const_smul (hg i)).low,
    fun ha hp => Packed.hsum hi fun i _ => ((hf i).const_smul (hg i)).packet ha hp⟩

/-! ### Torus readout -/

variable [MaskTheory] [WickTheory] [PacketAPI] [Testable I] [Testable T]
variable {X : Hy Type*}

/-- For each net parameter where there is a white bill, evaluation all across the batch
is good. `D` is the log-cardinality scale for net parameters, `p` the frequency scale and
`bern p` the Bernstein cost. -/
theorem gaussNet.bill (hd : Real.log Freq.N ≲ max 1 D) (hs : max 1 D ≲ₛ 1)
    (hK : ↑(Fintype.card K) ≲[poly] 1)
    (e : Family (I ≃ (Fin d → K)))
    (f : Family (X → T × I → V 4 → ι → ℂ)) :
    ∀ᶠ pg in gaussNet K D X, ∀ ⦃a : Prop⦄ ⦃p A : Hy ℝ⦄,
      (masked subpow (mask false) true).Bill a p (f pg.1) A →
        ∀ t : Family T, Stamp a p (wickEval e pg.2 (fun i => f pg.1 (t,i))) (A * bern p) := by
  have hi := card_labels_poly e hK
  have hn := NetSize.of_poly hd (Stencil.points_poly 4 (le_cap Scale.one.cap) capFreq_tame.1)
  filter_upwards [more hn (of_bound_adaptive D (fun z g t =>
      ‖wickEval e g (fun i => f z.1 (t,i) z.2)‖)),
    of_gauss X (gauss_weight_poly hs hi e)] with pg hb hg
  intro a p A h t
  refine Stencil.stamp h.scale (h.tame.mul (h.scale.tame.rpow_posBase h.scale.pos _))
    (.wick hi e hg fun i => h.bundle (t,i)) ?_
  simp only [wickEval_pi]
  intro x hx
  have hw := (h.cost (x 0)).gauss_point hs h.scale h.tame
    (fun k => (h.low k).slice _) (sp x) hi e
  simp only [tx_sp] at hw
  exact hb x hx hw t

/-! ### Cylinder readout -/

namespace gaussNet

variable {P : Hy ℕ}

/-- White bill readout on the cylinder. To control all shells, assumes the batch is
closed under echo recentering, with polynomially bounded echo period `P`. -/
theorem cbill (hd : Real.log Freq.N ≲ max 1 D) (hs : max 1 D ≲ₛ 1)
    (hP : Ev (0 < P)) (hP' : ↑P ≲[poly] 1)
    (hK : ↑(Fintype.card K) ≲[poly] 1)
    (e : Family (I ≃ (Fin d → K)))
    (f : Family (X → T × I → V 4 → ι → ℂ)) :
    ∀ᶠ pg in gaussNet K D X,
      (∀ (k : Hy ℤ) (t : Family T), ∃ t' : Family T, ∀ i : Family I,
        Ev (f pg.1 (t',i) = Cyl.recenter (k * P) (f pg.1 (t,i)))) →
      ∀ ⦃a : Prop⦄ ⦃p A : Hy ℝ⦄,
        (masked subpow (mask false) true).CBill a p (f pg.1) A → ∀ t : Family T,
          CStamp a p (wickEval e pg.2 (fun i => f pg.1 (t,i))) (A * bern p) := by
  have hn : NetSize D (Finset.Ico 0 (P : ℤ)) := .of_poly hd (by
    simpa only [Int.card_Ico, sub_zero, Int.toNat_natCast])
  filter_upwards [more hn (bill hd hs hK e (fun x i => Cyl.spot x.2 (f x.1 i)))] with pg hb
  intro he a p A h t
  refine .of_spot ?_ fun j => ?_

  · have hz : Ev (∀ i, f pg.1 (t,i) 0 = 0) :=
      Testable.ev_all fun i => (h.bundle (t,i)).at_zero
    exact hz.mono fun hz => by
      rw [wickEval_pi, show (fun i => f pg.1 (t,i) 0) = 0 from funext hz, map_zero]
  · obtain ⟨t', ht⟩ := he (j / P) t
    have hj : Ev (j % P ∈ Finset.Ico 0 (P : ℤ)) := hP.mono fun hp => by
      have hp' : 0 < (P : ℤ) := Int.natCast_pos.mpr hp
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg j hp'.ne', Int.emod_lt_of_pos j hp'⟩
    have he' : Ev (∀ i, f pg.1 (t',i) = Cyl.recenter (j / P * P) (f pg.1 (t,i))) :=
      Testable.ev_all ht
    refine (hb _ hj (h.spot (j % P)) t').congr (he'.mono fun ht => ?_)
    simp only [map_wickEval, ht, Cyl.spot_recenter, Int.emod_add_ediv_mul]

theorem mbill (hd : Real.log Freq.N ≲ max 1 D) (hs : max 1 D ≲ₛ 1)
    (hP : Ev (0 < P)) (hP' : ↑P ≲[poly] 1)
    (hK : ↑(Fintype.card K) ≲[poly] 1)
    (e : Family (I ≃ (Fin d → K)))
    (f : Family (X → T → I → V 4 → ι → ℝ)) :
    ∀ᶠ pg in gaussNet K D X,
      (∀ (k : Hy ℤ) (t : Family T), ∃ t' : Family T, ∀ i : Family I,
        Ev (f pg.1 t' i = Cyl.recenter (k * P) (f pg.1 t i))) →
      ∀ ⦃a : Prop⦄ ⦃p A : Hy ℝ⦄,
        MBill (mask false) true a p (f pg.1) A → ∀ t : Family T,
          CStamp a p (wickEval e pg.2 (f pg.1 t)) (A * bern p) := by
  filter_upwards [cbill hd hs hP hP' hK e (fun x k y i => f x k.1 k.2 y i)] with pg hb
  intro he a p A h t
  have hc : CStamp a p (wickEval e pg.2 (fun i y j => (f pg.1 t i y j : ℂ))) (A * bern p) := by
    refine hb (fun k t => ?_) h.cbill t
    obtain ⟨t', ht⟩ := he k t
    exact ⟨t', fun i => (ht i).mono fun ht => by rw [ht]; rfl⟩
  refine (hc.map Tariff.RBill.re).congr (.of_forall ?_)
  intro; funext y
  rw [wickEval_pi, wickEval_pi]
  exact map_wickEval Tariff.RBill.re.toLinearMap _ _ _

end gaussNet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
