module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairNoiseAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.WtPower

/-!
# Estimates for pairs (Rf)

Provides `PairBoundsAPI`, `PairingAPI`. These are basic estimates used
in the sharp paired estimates in Rf7. Our costs include Sobolev weights
that express rapid decay off the nominal scale.

* We estimate diagonal evaluation (`pairDiag`) via summation, costing
  the square root of the nominal volume before accounting for volume
  normalization.
* We use Hilbert–Schmidt (HS) and operator composition bounds on
  weighted sequences to act on pair slots and to estimate pairings of
  families. And an operator estimate also gives us a HS estimate at
  cost square root volume.
* For families we also prove a characterization of rapid decay via
  dyads.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

noncomputable section

open scoped FilterAll Ultra.Grow

open Micro Ultra

local notation "N" => Freq.N

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget}

/-! ## Diagonal and synthesis on outer products -/

section

variable {I J : Type} [Fintype I] [Fintype J]

-- Group absolutely convergent sums by one index; we can identify the
-- grouped summand by algebra with the linear summation functional.

theorem hasSum_group {D K : Type} {f : D × K → ℂ} {a : ℂ}
    (hf : HasSum f a) {g : D → ℂ}
    (hg : ∀ d, hsum (fun k => f (d, k)) = g d) : HasSum g a :=
  hf.prod_fiberwise fun d => by
    have h := hf.summable.prod_factor d
    rw [← hg d, hsum_eq h]
    exact h.hasSum

theorem diag_outer (n : ℝ)
    {u : FSeq 3 I} {v : FSeq 3 J}
    (hu : Fits (vsob 2) u) (hv : Fits (vsob 2) v) :
    vsynth (pairDiag n (outer u v)) =
      fun x => (((n ^ 3)⁻¹ : ℝ) : ℂ) • outer (vsynth u x) (vsynth v x) := by
  funext x ⟨i, j⟩
  rw [vsynth_apply, synth_def, Pi.smul_apply, smul_eq_mul, outer_apply,
      vsynth_apply, vsynth_apply]
  have two : ((3 : ℕ) : ℝ) / 2 < 2 := by norm_num
  have fu := hasSum_synth (summable_pr (hu.summable_vsob two) i) x
  have fv := hasSum_synth (summable_pr (hv.summable_vsob two) j) x
  have hf := fu.mul fv (fu.summable.norm.mul_norm fv.summable.norm).of_norm
  -- Group pairs (k,l) by d = k+l.
  let e : (Λ 3 × Λ 3) ≃ (Λ 3 × Λ 3) :=
    ⟨fun p => (p.2, p.1 - p.2), fun p => (p.2 + p.1, p.1), by intro; simp, by intro; simp⟩
  apply freqSum_eq_of_hasSum
  refine hasSum_group ((e.hasSum_iff.mpr hf).mul_left _) ?_
  intro d
  rw [pr_apply, pairDiag_apply, ← mul_assoc (osc d x), ← smul_eq_mul, ← map_smul]
  refine congrArg hsum (funext ?_)
  intro k
  simp only [Function.comp_apply, pr_apply, e, Equiv.coe_fn_mk,
    Pi.smul_apply, outer_apply, smul_eq_mul]
  rw [mul_mul_mul_comm (osc k x), ← osc_add, add_sub_cancel]
  ac_rfl

end

@[expose] public section

/-! ## Frequency weights

`sw n s` is the Sobolev weight made dimensionless;
`bw n s` (with `s ≥ 0`) charges only frequencies above scale `n`.
At `s = 2` this is useful to gain summability at cost square root volume.
-/

def sw (n s : ℝ) : Wt (Λ 3) :=
  if h : 0 < n then
    ⟨fun k => sob s k / n ^ s, fun k => div_pos ((sob s).pos k) (Real.rpow_pos_of_pos h _)⟩
  else 1

def bw (n s : ℝ) : Wt (Λ 3) := sw n 0 ⊔ sw n s

section

variable {n s : ℝ}

theorem sw_apply (hn : 0 < n) (s k) : sw n s k = sob s k / n ^ s := by
  rw [sw, dite_eq_left hn]

theorem bw_apply (hn : 0 < n) (s k) :
    bw n s k = max 1 ((brk (freq k) / n) ^ s) := by
  rw [bw, Wt.sup_apply, sw_apply hn, sw_apply hn, sob_apply, sob_apply,
    Real.rpow_zero, Real.rpow_zero, div_one, Real.div_rpow (brk_nonneg _) hn.le]

theorem bw_apply' (hn : 0 < n) (hs : 0 ≤ s) (k) :
    bw n s k = max 1 (brk (freq k) / n) ^ s := by
  rw [bw_apply hn]
  rcases le_total (brk (freq k) / n) 1 with h | h
  · rw [max_eq_left h, Real.one_rpow, max_eq_left]
    exact Real.rpow_le_one (div_nonneg (brk_nonneg _) hn.le) h hs
  · rw [max_eq_right h, max_eq_right (Real.one_le_rpow h hs)]

-- Compare weights across the diagonal summation.

theorem bw_shift (hn : 0 < n) (hs : 0 ≤ s) (k d) :
    bw n 2 k * sob s d ≤
      (2 : ℝ) ^ s * n ^ s * (bw n (2 + s) k * bw n s (d - k)) := by
  let a (l : Λ 3) := max 1 (brk (freq l) / n)
  have ha (l) : 1 ≤ a l := le_max_left ..
  have pa (l) := zero_lt_one.trans_le (ha l)
  have hm (l) : brk (freq l) ≤ a l * n := (div_le_iff₀ hn).mp (le_max_right ..)
  have h : brk (freq d) ≤ 2 * (a k * a (d - k) * n) := calc
    _ ≤ brk (freq k) + brk (freq (d - k)) := by
      nth_rw 1 [← add_sub_cancel k d]
      rw [freq_add]
      exact brk_add_le ..
    _ ≤ a k * n + a (d - k) * n := add_le_add (hm _) (hm _)
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pa _).le (ha _)) hn.le)
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (pa _).le (ha _)) hn.le)
  have g := Real.rpow_le_rpow (brk_nonneg _) h hs
  have p := mul_pos (pa k) (pa (d - k))
  rw [Real.mul_rpow (by norm_num) (mul_pos p hn).le, Real.mul_rpow p.le hn.le,
      Real.mul_rpow (pa _).le (pa _).le] at g
  rw [sob_apply]
  refine (mul_le_mul_of_nonneg_left g ((bw n 2).nonneg k)).trans_eq ?_
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [bw_apply' hn h2, bw_apply' hn (add_nonneg h2 hs), bw_apply' hn hs,
      Real.rpow_add (pa k)]
  dsimp [a]
  ac_rfl

theorem sum_bw_inside (hn : 0 < n) (S : Finset (Λ 3)) (h : ∀ k ∈ S, brk (freq k) ≤ n) :
    ∑ k ∈ S, ((bw n 2 k)⁻¹) ^ 2 ≤ radialC 3 0 * n ^ (3 : ℝ) := by
  have g := sum_sob_inside (s := 0) (by norm_num) S hn.le h
  rw [zero_add, Nat.cast_ofNat] at g
  refine Eq.trans_le (Finset.sum_congr rfl ?_) g
  intro k hk
  have h' := (div_le_one hn).mpr (h k hk)
  rw [sob_apply, bw_apply' hn (by norm_num), max_eq_left h', Real.rpow_zero,
      Real.one_rpow, inv_one, one_pow]

theorem sum_bw_outside (hn : 0 < n) (S : Finset (Λ 3)) (h : ∀ k ∈ S, n ≤ brk (freq k)) :
    ∑ k ∈ S, ((bw n 2 k)⁻¹) ^ 2 ≤ radialC 3 (-4) * n ^ (3 : ℝ) := by
  calc
    _ = (∑ k ∈ S, sob (-4) k) * n ^ (4 : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have g := (one_le_div hn).mpr (h k hk)
      have p := zero_le_one.trans g
      rw [bw_apply' hn (by norm_num), max_eq_right g, ← Real.rpow_neg p,
          ← Real.rpow_mul_natCast p, show -(2 : ℝ) * (2 : ℕ) = -4 by norm_num,
          Real.div_rpow (brk_nonneg _) hn.le, Real.rpow_neg hn.le, div_inv_eq_mul, sob_apply]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (sum_sob_outside (by norm_num) S hn h)
        (Real.rpow_nonneg hn.le _)).trans_eq ?_
      rw [mul_assoc, ← Real.rpow_add hn, show -(4 : ℝ) + (3 : ℕ) + 4 = 3 by norm_num]

theorem ball_bw (hn : 0 < n) :
    Ball (bw n 2)⁻¹ 1 (√(radialC 3 0 + radialC 3 (-4)) * bern n) := by
  unfold bern
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hn.le _), ?_⟩
  intro S
  simp only [Wt.inv_apply, Pi.one_apply, norm_one, mul_one]
  rw [mul_pow, Real.sq_sqrt (add_nonneg (radialC_nonneg ..) (radialC_nonneg ..)),
      ← Real.rpow_mul_natCast hn.le, show (1.5 : ℝ) * (2 : ℕ) = 3 by norm_num, add_mul,
      ← Finset.sum_filter_add_sum_filter_not S (fun k => brk (freq k) ≤ n)]
  exact add_le_add
    (sum_bw_inside hn _ fun _ hk => (Finset.mem_filter.mp hk).2)
    (sum_bw_outside hn _ fun _ hk => le_of_not_ge (Finset.mem_filter.mp hk).2)

end

theorem oBall_bw {p : Hy ℝ} (hp : Ev (0 < p)) : OBall b (bw p 2)⁻¹ 1 (bern p) := by
  refine (RBall.of_ball (hp.mono fun h => ball_bw h)).trans ?_
  ugrow []

theorem oBall_bw_fiber {I : Type} [Finite I] {p : Hy ℝ} (hp : Ev (0 < p)) :
    OBall b ((bw p 2).fiber : Wt (Port I))⁻¹ 1 (bern p) :=
  RBall.of_pr (w := (bw p 2)⁻¹) (fun _ => oBall_bw hp)

/-! ## Diagonal estimate -/

variable [rel : GRel R b]

section

variable {I : Hy Type} {C : Hy ℝ}

include rel in
theorem rBall_sup {w v : Family (Wt I)} {x : Family (Arr I)}
    (h : RBall R w x C) (g : RBall R v x C) :
    RBall R (w ⊔ v) x C :=
  let ⟨_, h, hc⟩ := h
  let ⟨_, g, gc⟩ := g
  ⟨_, filter_all _i => (¡h).sup ¡g, GRel.add hc gc⟩

include rel in
theorem rBall_sup_left {w v z : Family (Wt I)} {x : Family (Arr I)}
    (h : RBall R (w * z) x C) (g : RBall R (v * z) x C) :
    RBall R ((w ⊔ v) * z) x C := by
  refine (rBall_sup h g).wmono_ev (.of_forall fun i => ?_)
  rw [Wt.mul_apply, Wt.sup_apply, max_mul_of_nonneg _ _ (z.nonneg i)]
  exact le_rfl

include rel in
theorem rBall_sup_right {w v z : Family (Wt I)} {x : Family (Arr I)}
    (h : RBall R (z * w) x C) (g : RBall R (z * v) x C) :
    RBall R (z * (w ⊔ v)) x C := by
  refine (rBall_sup h g).wmono_ev (.of_forall fun i => ?_)
  rw [Wt.mul_apply, Wt.sup_apply, mul_max_of_nonneg _ _ (z.nonneg i)]
  exact le_rfl

end

section

variable [Freq] {I J : Type} {C : Hy ℝ} {T : Hy (FPair I J)}

include rel

theorem pair_sw (h : PairBall R T C) (d e : ℝ) :
    RBall R ((sw N d).fiber.pull Prod.fst * (sw N e).fiber.pull Prod.snd) T (bern N * C) := by
  refine ((h d e).wmono_mul (c := (N ^ (d + e))⁻¹) ?_).trans ?_
  · intro p
    refine .of_ev_eq (Freq.huge.pos.mono ?_)
    intro _ hn
    simp only [pairSob, Wt.mul_apply, Wt.pull_apply, Wt.fiber_apply,
      sw_apply hn, div_mul_div_comm, Real.rpow_add hn]
    rw [div_eq_mul_inv, mul_comm]
  · ugrow [Freq.huge.pos]

omit rel [Freq] in
theorem pull_sup {I J : Type} (u v : Wt I) (f : J → I) :
    (u ⊔ v).pull f = u.pull f ⊔ v.pull f := rfl

omit rel [Freq] in
theorem fiber_sup {I J : Type} (u v : Wt I) :
    ((u ⊔ v).fiber : Wt (I × J)) = u.fiber ⊔ v.fiber := rfl

theorem pair_bw (h : PairBall R T C) (d e : ℝ) :
    RBall R ((bw N d).fiber.pull Prod.fst * (bw N e).fiber.pull Prod.snd) T (bern N * C) := by
  simp only [bw, fiber_sup, pull_sup]
  exact rBall_sup_left
    (rBall_sup_right (pair_sw h 0 0) (pair_sw h 0 e))
    (rBall_sup_right (pair_sw h d 0) (pair_sw h d e))

end

end

variable [rel : GRel R b]

-- Collapse one slot by summation, via Cauchy-Schwarz in that slot.

theorem ball_hsum {D K : Type} {w : Wt K} {v : Wt D} {x : Arr (K × D)} {c r : ℝ}
    (hx : Ball (w.fiber * v.pull Prod.snd) x r) (hw : Ball w⁻¹ 1 c) :
    Ball v (fun d => hsum (pr d x)) (c * r) := by
  -- Absorb the weight in d.
  let y := weightOp (v.pull Prod.snd) x
  have hy : Ball w.fiber y r := ball_weightOp_iff.mpr hx
  refine hy.pr_norms.dom_mul hw.nonneg ?_
  intro d
  have hd := (hy.pr d).fits.self
  rw [Wt.one_apply, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.nonneg]
  have e : pair 1 (pr d y) = (v d : ℂ) • hsum (pr d x) := by
    rw [pair_def, ← map_smul]
    congr 1
    funext k
    unfold y
    rw [Pi.one_apply, map_one, one_mul, pr_apply, weightOp_apply]
    rfl
  have h := hw.pair_le hd
  rwa [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (v.nonneg d)] at h

include rel in
theorem rBall_hsum {D K : Type} {w : Hy (Wt K)} {v : Hy (Wt D)}
    {x : Hy (Arr (K × D))} {c r : Hy ℝ}
    (hx : RBall R (w.fiber * v.pull Prod.snd) x r) (hw : OBall b w⁻¹ 1 c) :
    RBall R v (fun d => hsum (pr d x)) (c * r) :=
  let ⟨_, hx, hx'⟩ := hx
  let ⟨_, hw, hw'⟩ := hw
  ⟨_, filter_all _i => ball_hsum ¡hx ¡hw, GRel.mul_right hw' hx'⟩

include rel in
/-- Diagonal estimate from HS control with a weight on the frequency sum. -/
public theorem diag_weighted [Freq] {I J : Type} {C : Hy ℝ} {T : Hy (FPair I J)} {s : ℝ}
    (h : RBall R ((bw N 2).fiber.pull Prod.fst * (sob s).pull (fun x => x.1.1 + x.2.1))
      T (bern N * C)) :
    RBall R (vsob s) (pairDiag N T) C := by
  let f : Λ 3 × Port (I × J) → Port I × Port J :=
    fun x => ((x.1, x.2.2.1), (x.2.1 - x.1, x.2.2.2))
  have hf : Function.Injective f :=
    Function.LeftInverse.injective (g := fun x => (x.1.1, x.2.1 + x.1.1, x.1.2, x.2.2))
      (fun x => by simp only [f, sub_add_cancel])
  have hin : RBall R ((bw N 2).fiber * (vsob s).pull Prod.snd)
      (reindexOp f T) (bern N * C) := by
    refine (h.reindex (.of_forall fun [_] => hf)).wmono_ev (.of_forall ?_)
    intro _ x
    simp only [f, Wt.pull_apply, Wt.mul_apply, add_sub_cancel]
    exact le_rfl
  have hout := rBall_hsum hin (oBall_bw Freq.huge.pos)
  refine (((hout.rsmul (.refl (N ^ 3)⁻¹)).congr (.of_forall ?_)).trans ?_)
  · intro _
    funext ⟨d, i, j⟩
    rw [pairDiag_apply]
    rfl
  · unfold bern
    ugrow [Freq.huge.pos]

include rel in
theorem diag [Freq] {I J : Type} {C : Hy ℝ} {T : Hy (FPair I J)}
    (h : PairBall R T C) {s : ℝ} (hs : 0 ≤ s) :
    RBall R (vsob s) (pairDiag N T) (N ^ s * C) := by
  refine diag_weighted (((pair_bw h (2 + s) s).wmono_mul (c := (2 : ℝ)^s * N^s) ?_).trans ?_)
  · intro x
    refine .of_le (.of_forall (Wt.nonneg ..)) ?_
    filter_upwards [Freq.huge.pos] with _ hn
    simpa only [Wt.mul_apply, Wt.pull_apply, Wt.fiber_apply, add_sub_cancel_left]
      using bw_shift hn hs x.1.1 (x.1.1 + x.2.1)
  · ugrow []

/-! ## Slot estimates -/

section

theorem rBd_asOp_vecOp {I J : Hy Type} {w : Family (Wt I)} {z : Family (Wt J)}
    {A : Family (Op I J)} {C : Hy ℝ} (hA : RBd R w z A C) :
    RBd R w z (asOp (vecOp A)) C := by
  simp only [asOp_def]
  exact rBd_liftK_iff.mpr hA.test

variable [Freq] {I J K : Type} {T : Hy (FPair I J)} {C : Hy ℝ}

theorem swapHS (h : PairBall R T C) : PairBall R (swapPair T) C := by
  intro d e
  simpa only [add_comm e d] using! (h e d).swap

omit [Freq] in
theorem asOp_swapPair {ι κ : Type} (x : Arr (ι × κ)) :
    asOp (swapPair x) = transp (asOp x) := by
  rw [transp_eq, asOp_def]
  simp only [mat_asOp]
  rfl

theorem swapOp (h : PairBd R T C) : PairBd R (swapPair T) C := by
  intro d e
  simp only [asOp_swapPair]
  simpa only [inv_inv, add_comm e d] using (h e d).transp

variable {m : ℝ} {A : Hy (FOp 3 I K)} {D : Hy ℝ}

theorem leftHS (h : PairBall R T C)
    (ha : ∀ d : ℝ, OBd b (vsob (d + m)) (vsob d) A D) :
    PairBall R (onFst (Port J) A T) (N ^ m * D * C) := by
  intro d e
  refine (((ha d).onFst (vsob e)).ap_right (h (d + m) e)).trans ?_
  ugrow [Freq.huge.pos]

theorem leftOp (h : PairBd R T C)
    (ha : ∀ d : ℝ, OBd b (vsob (d + m)) (vsob d) A D) :
    PairBd R (onFst (Port J) A T) (N ^ m * D * C) := by
  intro d e
  have g := rBd_asOp_vecOp ((ha d).comp_right (h (d + m) e))
  simp only [vecOp_comp, vecOp_asOp] at g
  refine g.trans ?_
  ugrow [Freq.huge.pos]

end

public theorem makePairBounds : PairBoundsAPI where
  diag_outer := diag_outer
  diag := diag
  swapHS := swapHS
  swapOp := swapOp
  leftHS := fun h => leftHS h
  leftOp := fun h => leftOp h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.makePairBounds

/-! ## Pairing estimates -/

section

variable {I J K : Type}

theorem vec_transp_cols (b : K → Arr J) : vecOp (transp (cols b)) = Function.uncurry b :=
  funext fun _ => (mat_transp ..).trans (mat_cols ..)

-- On a finite column domain we have exact compatibility.

theorem map_cols [Finite K] (L : Op I J) (a : K → Arr I) :
    cols (fun k => L (a k)) = L ∘ₗ cols a := by
  refine LinearMap.ext fun x => FinSupp.apply_eq (Set.toFinite _) fun i k => ?_
  rw [mat_cols, mat, LinearMap.comp_apply, show cols a (unit k) = a k from
    funext fun _ => mat_cols ..]

-- Pairing factors as a tensor slot action (and so as vectorization of
-- a composition).

theorem pairing_eq [Fintype K] (n : ℝ) (a : K → Arr I) (b : K → Arr J) :
    pairing n a b =
      (n ^ 3 : ℝ) • onFst J (cols a) (Function.uncurry b) := by
  rw [pairing_def, cols_def]
  suffices ∑ k, outer (a k) (b k) =
      onFst J (liftK (fun i k => a k i)) (Function.uncurry b) by rw [this]; rfl
  funext p
  simp only [Finset.sum_apply, outer_apply, onFst_apply]
  symm; exact produces_liftK _ _ _ _ (hasSum_fintype _)

end

section

variable {I J : Type} {K : Hy Type} [∀ [UIdx], Fintype K]
  {A : Family (K → FSeq 3 I)} {B : Family (K → FSeq 3 J)} {C D : Hy ℝ} {d e : ℝ}

theorem pairingHS_single (n : Hy ℝ)
    (h : OBd b 1 (vsob d) (cols A) C)
    (g : RBall R ((vsob e).pull Prod.snd) (Function.uncurry B) D) :
    RBall R (pairSob d e) (pairing n A B) (n ^ 3 * (C * D)) := by
  simp only [pairing_eq]
  simp only [← Wt.one_prod] at g
  exact ((h.onFst (vsob e)).ap_right g).rsmul .rfl

variable [Freq]

theorem pairingHS (h : ColOpCost b A C) (g : ColBall R B D) :
    PairBall R (pairing N A B) (C * D) := by
  intro d e
  refine (pairingHS_single N (h d) (g e)).trans ?_
  unfold bern
  ugrow [Freq.huge.pos]

theorem pairingOp (h : ColOpCost b A C) (g : ColBd R B D) :
    PairBd R (pairing N A B) (C * D) := by
  intro d e
  have g' := (g e).transp
  simp only [inv_one] at g'
  have hg := rBd_asOp_vecOp ((h d).comp_right g')
  simp only [vecOp_comp, vec_transp_cols] at hg
  simp only [pairing_eq, LinearMap.map_smul_of_tower]
  refine (hg.rsmul .rfl).trans ?_
  unfold bern
  ugrow [Freq.huge.pos]

end

/-! ## From operator cost to Hilbert–Schmidt -/

section

variable {I : Type} {K : Hy Type} {w : Family (Wt K)} {C : Hy ℝ}
  {T : Family (Op K (Port I))}

include rel

-- The inverse weight supplies a Hilbert–Schmidt factor. Return
-- vectorization after transposition (so K comes first).

theorem hs_bw [Finite I] {p : Hy ℝ} (hp : Ev (0 < p)) {z : Hy (Wt (Port I))}
    (h : RBd R w (z * (bw p 2).fiber) T C) :
    RBall R (w⁻¹.prod z) (vecOp (transp T)) (C * bern p) := by
  have h' : OBall b (((z * (bw p 2).fiber)⁻¹).prod z)
      (vecOp LinearMap.id) (bern p) := by
    refine rBall_vec_id.mpr ?_
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact oBall_bw_fiber hp
  have g := (h.transp.onFst z).ap h'
  simpa only [← vecOp_comp, LinearMap.comp_id] using g

variable [Freq]

theorem hs_rapid [Finite I] (h : ∀ d : ℝ, RBd R w (vsob d) T (N ^ d * C)) (d : ℝ) :
    RBall R (w⁻¹.prod (vsob d)) (vecOp (transp T)) ((N ^ d * C) * bern N) := by
  refine hs_bw Freq.huge.pos (.of_ap_one fun x hx => ?_)
  have g (e : ℝ) : RBall R ((vsob d) * (sw N e).fiber) (T x) (N ^ d * C) := by
    refine (((h (d + e)).ap_one hx).wmono_mul (c := (N ^ e)⁻¹) ?_).trans ?_
    · intro i
      exact .of_ev_eq (Freq.huge.pos.mono fun hp => by
        simp only [vsob_add, Wt.mul_apply, Wt.fiber_apply, sw_apply hp]
        rw [div_eq_mul_inv, mul_comm (N ^ e)⁻¹, mul_assoc])
    · ugrow [Freq.huge.pos]
  simp only [bw, fiber_sup]
  exact rBall_sup_right (g 0) (g 2)

theorem toColBall [Finite I] {A : Family (K → FSeq 3 I)}
    (h : ColBd R A C) : ColBall R A C := by
  intro d
  have g := hs_rapid h d
  simp only [vec_transp_cols, inv_one, Wt.one_prod] at g
  refine g.trans ?_
  unfold bern
  ugrow [Freq.huge.pos]

theorem toPairBall [Finite I] {J : Type} {x : Hy (FPair I J)}
    (h : PairBd R x C) : PairBall R x C := by
  intro d e
  have g (s : ℝ) : RBd R (vsob e)⁻¹ (vsob s) (asOp x) (N ^ s * (N ^ e * C)) :=
    (h s e).trans (by ugrow [Freq.huge.pos])
  have h' := (hs_rapid g d).swap
  simp only [← asOp_swapPair, vecOp_asOp, inv_inv] at h'
  refine h'.trans ?_
  ugrow [Freq.huge.pos]

end

theorem outSupp_cols {I K : Type} {s : Set I} {a : K → Arr I}
    (h : ∀ k, Supported s (a k)) : OutSupp s (cols a) := by
  rw [cols_def]
  exact outSupp_by_lift fun _ g k => h k _ g

include rel in
theorem hs_fball {I : Type} [Finite I] {K : Hy Type}
    {A : Family (K → FSeq 3 I)} {C p : Hy ℝ}
    (h : RBd R 1 1 (cols A) C)
    (hp : Ev (1 ≤ p)) (hs : Ev (∀ k, Supported (fball p) (A k))) :
    RBall R 1 (Function.uncurry A) (bern p * C) := by
  have hp' := hp.mono fun h => zero_lt_one.trans_le h
  have g : RBd R 1 (1 * (bw p 2).fiber) (cols A) C := by
    simp only [one_mul]
    refine .of_ap_one fun x hx => (h.ap_one hx).mapBall ?_
    filter_upwards [hp', hs] with _ hp hs
    intro r hr
    rw [← outSupp_cols hs]
    refine hr.proj_wmono fun i hi => ?_
    rw [Wt.one_apply, Wt.fiber_apply, bw_apply' hp (by norm_num),
      max_eq_left ((div_le_one hp).mpr (mem_fball.mp hi)), Real.one_rpow]
  have g' := hs_bw hp' g
  simp only [inv_one, vec_transp_cols, Wt.one_prod] at g'
  exact g'.trans (.of_ev_eq (.of_forall (mul_comm ..)))

/-! ## Mapping families -/

variable {I J : Type} {K : Hy Type} {A : Family (K → FSeq 3 I)} {C D : Hy ℝ}

section

variable {w : Hy (Wt (Port I))} {v : Hy (Wt (Port J))} {L : Hy (FOp 3 I J)}

theorem mapHS_single (h : RBall R (w.pull Prod.snd) (Function.uncurry A) C)
    (hl : OBd b w v L D) :
    RBall R (v.pull Prod.snd) (Function.uncurry (fun k => L (A k))) (D * C) := by
  have g := hl.onSnd (fun [_] => (1 : Wt K))
  simp only [Wt.one_prod] at g
  exact g.ap_right h

theorem mapOp_single [∀ [UIdx], Fintype K]
    (h : RBd R 1 w (cols A) C)
    (hl : OBd b w v L D) :
    RBd R 1 v (cols (fun k => L (A k))) (D * C) := by
  simp only [map_cols]
  exact hl.comp_right h

variable [Freq] {m : ℝ}

theorem mapHS (h : ColBall R A C)
    (hl : ∀ d : ℝ, OBd b (vsob (d + m)) (vsob d) L D) :
    ColBall R (fun k => L (A k)) (N ^ m * D * C) := by
  intro d
  refine (mapHS_single (h _) (hl d)).trans ?_
  ugrow [Freq.huge.pos]

theorem mapOp [∀ [UIdx], Fintype K] (h : ColBd R A C)
    (hl : ∀ d : ℝ, OBd b (vsob (d + m)) (vsob d) L D) :
    ColBd R (fun k => L (A k)) (N ^ m * D * C) := by
  intro d
  refine (mapOp_single (h _) (hl d)).trans ?_
  ugrow [Freq.huge.pos]

end

/-! ## Dyadic characterization

To get a dyadic estimate with a gain off the nominal scale, we choose a
Sobolev exponent with the appropriate sign. Conversely, an estimate
with sufficiently large weight gain pays for a Sobolev weight and
leaves a summable cost.
-/

variable [Freq] {p : Hy ℝ}

theorem lp_down (hp : Dyad p) (d : ℝ) :
    OBd b (vsob d) 1 (lpBand (I := I) (n := 3) p) (p ^ (-d)) :=
  .of_ap_one fun _ hx => by simpa only [mul_one] using hx.lpBand_down hp.one_le

include rel in
theorem lpHS (h : ColBall R A C) (hp : Dyad p) (j : ℕ) :
    RBall R 1 (Function.uncurry (fun k => lpBand p (A k))) (C / wt N p ^ j) := by
  obtain ⟨d, hd⟩ := hp.choice_nat j
  refine (mapHS_single (h d) (lp_down hp d)).trans ?_
  ugrow [hd]

include rel in
theorem lpOp [∀ [UIdx], Fintype K] (h : ColBd R A C) (hp : Dyad p) (j : ℕ) :
    RBd R 1 1 (cols (fun k => lpBand p (A k))) (((bern N)⁻¹ * C) / wt N p ^ j) := by
  obtain ⟨d, hd⟩ := hp.choice_nat j
  refine (mapOp_single (h d) (lp_down hp d)).trans ?_
  ugrow [hd]

omit [Freq] in
theorem proj_up (p : Hy ℝ) (d : ℝ) :
    OBd b 1 (vsob d) (projOp (ann (I := I) 3 p)) (p ^ d) := by
  refine .of_ap_one fun _ hx => ?_
  simpa only [mul_one] using (hx.proj (ann 3 p)).ann_up (p := p) (M := 3)
    (by norm_num) (.of_forall (supported_projOp _ _)) d

theorem lp_cost (hp : Dyad p) {d : ℝ} {j : ℕ} (hj : |d| + 1 ≤ j) :
    p ^ d * (C / wt N p ^ j) ≲[b] wt N p ^ (-1 : ℝ) * (N ^ d * C) := by
  ugrow [hp.charge d, hp.wpow_nat hj, hp.wpos, hp.wpow_pos j]

include rel in
theorem of_lpHS
    (hcap : Ev (∀ k, Capped N (A k)))
    (h : ∀ p : Hy ℝ, Dyad p → ∀ j : ℕ,
      RBall R 1 (Function.uncurry (fun k => lpBand p (A k))) (C / wt N p ^ j)) :
    ColBall R A C := by
  intro d
  have he : Ev (∑ p ∈ dyads N, Function.uncurry (fun k => lpBand p (A k)) =
      Function.uncurry A) := by
    filter_upwards [Freq.huge.one_lt, hcap] with _ hn ha
    funext ⟨k, i⟩
    simp only [Finset.sum_apply, Function.uncurry]
    rw [← Finset.sum_apply, sum_dyads_lpBand hn.le (ha k)]
  refine RBall.congr ?_ he
  refine .sum_dyads_wt Freq.huge.pos (show (-1 : ℝ) < 0 by norm_num) ?_
  intro p hp
  obtain ⟨j, hj⟩ := exists_nat_ge (|d| + 1)
  have g := mapHS_single (w := 1) (h p hp j) (proj_up p d)
  refine (g.trans (lp_cost hp hj)).congr (hp.one_le.mono fun hp' =>
    congrArg Function.uncurry (funext fun _ => (supported_lpBand hp' _).proj))

include rel in
theorem of_lpOp [∀ [UIdx], Fintype K]
    (hcap : Ev (∀ k, Capped N (A k)))
    (h : ∀ p : Hy ℝ, Dyad p → ∀ j : ℕ,
      RBd R 1 1 (cols (fun k => lpBand p (A k))) (((bern N)⁻¹ * C) / wt N p ^ j)) :
    ColBd R A C := by
  intro d
  refine .of_ap_one fun x hx => ?_
  have hs : Ev (Capped N (cols A x)) := by
    filter_upwards [hcap] with _ ha
    rw [← outSupp_cols ha]
    exact supported_projOp _ _
  refine .of_dyads_wt hs Freq.huge.pos (show (-1 : ℝ) < 0 by norm_num) ?_
  intro p hp
  obtain ⟨j, hj⟩ := exists_nat_ge (|d| + 1)
  have g := (h p hp j).ap_one hx
  simp only [map_cols, LinearMap.comp_apply] at g
  exact (g.lpBand_up hp.one_le d).trans (lp_cost hp hj)

omit [Freq] in
public theorem makePairing : PairingAPI where
  toColBall := toColBall
  toPairBall := toPairBall
  hs_fball := hs_fball
  pairingHS_single := pairingHS_single
  pairingHS := pairingHS
  pairingOp := pairingOp
  mapHS := fun h => mapHS h
  lpHS := fun h => lpHS h
  of_lpHS := of_lpHS
  mapOp := fun h => mapOp h
  lpOp := fun h => lpOp h
  of_lpOp := of_lpOp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.makePairing

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
