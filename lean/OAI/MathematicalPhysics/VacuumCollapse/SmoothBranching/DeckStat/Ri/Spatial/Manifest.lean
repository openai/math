module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial.Windows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairSmoothAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor

/-!
# Spatial transport manifest

Continuation of Windows, for Ri4.2. This file gives the analytic
and algebraic estimates to transport the covariance from chart
slices to a disk. It also covers the annular crop, the spectral
tail of the waves, the sum over launches, and the first-order
Fourier weight for the metric perturbation.

Here is the pipeline, in logical order. Work first with one complex
launch wave on the disk, `f`, meaning one field for **each** noise
slot. Call the matrix of its cropped Fourier coefficients `freight`.

1. The underlying chart slice has a `Shadow`, by `from_time`. A
   shadow models the complex-amplitude covariance with a symbol,
   with frequency support, estimates and accuracy in a particular
   budget b. This is chosen individually per launch and can spend more
   than the eventual sharp constants.
2. Transport spatially. The symbol follows the principal-symbol
   rule and the wave columns are pulled along with high sup-norm
   accuracy (`Shadow.push`, by our cut-window Egorov).
3. The launch also gets an amplitude L, whose square pays for
   all b-constants with a sharp-budget bound that can also be made
   summable in launches (`Pays`). So the operator estimate on
   model covariance inside the window turns into errors bounded
   in the rapid pair norms after damping (`Debt`, `Frame.paid`,
   `Shadow.debt`). Here we switch from `qu` to the `target`
   quantization: due to padding, the two differ negligibly even
   in these rapid norms (`Neat.fast`).
4. With control of actual f by the transported columns, we conclude
   `Ships`: a statement on the freight (covariance accuracy and
   tail accuracy), independent of b. Indeed after cropping,
   covariance debt little changes if the waves have very high
   polynomial accuracy in sup; the outer window cost in rapid
   norms is at most sub-power, and the crop preserves the shadow
   columns because it also buffers the b-budget. Thus
   `crop_debt`, `Shadow.ships` and `Shadow.push_ships`.
5. Finally combine all launches and use disjoint circular labels;
   conclude `full_tail` and `full_match`. For matching we compare
   to the sum of symbols on one sign, plus its swap, recolored with
   |ξ|/N on metric slots (`page`). The recoloring step costs only
   rapid weights; on the symbol side the new target agrees at top
   order thanks to rapidity also in the frequency shift
   (`tint_fast`, `Debt.onPage`). For this we assume that on one sign
   the **sum** of symbols is sharply rapid (which we'll obtain
   geometrically); we do not need this for the individual symbols.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Stat Micro Stat.Rf Filter Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 3
local notation "N" => Freq.N
local notation "Γ" => Λ 3
open Temporal (Error)

variable [Freq] {b : Budget} {S T : Hy (Finset Γ)}

/-! ## Frequency windows and buffers -/

theorem toN : 1 ≲[b] N := .of_le (.of_forall zero_le_one) oneN

theorem Frame.mono {b' : Budget} (h : Frame b S) (hb : b ≤ b') :
    Frame b' S :=
  fun k hk => ⟨(h k hk).1.mono hb, (h k hk).2.mono hb⟩

theorem Frame.bracket (h : Frame b S) {k : Hy Γ} (hk : Ev (k ∈ S)) :
    brk (freq k) ≐[b] N :=
  ⟨(bracket_top _).trans (toN.add (h k hk).1), (h k hk).2.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk _)))⟩

theorem Frame.low (h : Frame subpow S) :
    Ev (∀ k ∈ S, brk (freq k) ≤ N^2/8) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hk => by
    ugrow [(h.bracket hk).1, Freq.large, Freq.high.pos]

def window (u n : ℝ) : Finset Γ :=
  (freqBall 3 (u*n)).filter fun k => (n/u ≤ brk (freq k) ∧ brk (freq k) ≤ u*n)

omit [Freq] in
theorem mem_window {u n : ℝ} {k : Γ} :
    k ∈ window u n ↔ brk (freq k) ∈ Icc (n/u) (u*n) :=
  Finset.mem_filter.trans ⟨And.right, fun h => ⟨mem_freqBall.mpr ((norm_le_brk _).trans h.2), h⟩⟩

omit [Freq] in
theorem window_ann (u n : ℝ) (I : Type) :
    window u n ×ˢ (univ : Set I) = ann u n := Set.ext fun _ =>
  ⟨fun h => mem_window.mp h.1, fun h => ⟨mem_window.mpr h, trivial⟩⟩

variable {U C : Hy ℝ}

theorem ann_bound (hu : Ev (0 < U)) (hw : U ≲[b] 1)
    {r : Hy ℝ} (hr : Ev (r ∈ Icc (N/U) (U*N))) : r ≐[b] N := by
  ugrow [hu, hw, hr.mono And.left, hr.mono And.right, Freq.high.pos]

theorem frame_window (hb : b ≤ subpow) (hu : Ev (0 < U)) (hw : U ≲[b] 1) :
    Frame b (window U N) := by
  intro k hk
  have hl := ann_bound hu hw (hk.mono fun hk => mem_window.mp hk)
  constructor
  · exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk _))) hl.1
  · have : Ev (2 ≤ brk (freq k)) := by
      ugrow [hl.2.mono hb, Freq.large, show Ev (0 < brk (freq k)) from .of_forall (brk_pos _)]
    refine hl.2.trans (.trans (.of_le (.of_forall (brk_pos _).le) ?_)
      (?_ : 6 * ‖freq k‖ ≲[b] ‖freq k‖))
    · filter_upwards [this] with _ hk
      have h := brk_le (freq k)
      rw [Fintype.card_fin, Nat.cast_ofNat] at h
      linarith only [hk, h]
    · ugrow []

structure Buffer (b : Budget) (C : Hy ℝ) : Prop where
  le : b ≤ subpow
  one : Ev (1 ≤ C)
  width : C ≲ₛ 1
  loose : 1 ≺[b] C

theorem Buffer.contains (h : Buffer b C) (hs : Frame b S) :
    Ev (S ⊆ window C N) :=
  ev_forall.mpr fun k => ev_imp.mpr fun hk => by
    simp only [mem_window, mem_Icc, ev_and]
    constructor <;> ugrow [hs.bracket hk, h.one, h.loose, Freq.high.pos,
      show Ev (0 < brk (freq k)) from .of_forall (brk_pos _)]

theorem outer_frame (h : C ≲ₛ 1) (hone : Ev (1 ≤ C)) :
    Frame subpow (window (4*C) N) :=
  frame_window le_rfl (by ugrow [hone]) (by ugrow [h])

/-! ## Operators in a window -/

variable {I J : Type}

theorem Frame.volume [Fintype I] (h : Frame b S) :
    Real.sqrt (S ×ˢ (univ : Set I)).ncard ≲[b] bern N := by
  simp only [ncard_prod, ncard_coe_finset, Nat.cast_mul, bern]
  ugrow [h.card, Freq.high.pos]

theorem Frame.hs [Fintype I] (h : Frame b S) {A : Hy (FOp 3 I I)} {r : Hy ℝ}
    (hp : Ev (Packed S S A)) (ha : OBd b 1 1 A r) :
    OBall b 1 (vecOp A) (r * bern N) :=
  (ha.vec_in_one (hp.mono Box.inp) (.of_forall (S.finite_toSet.prod finite_univ))).trans
    (.mul .rfl h.volume)

theorem inv_gain : N⁻¹ ≺ₛ 1 := by ugrow [Freq.large]

theorem Frame.error [Fintype I] (h : Frame b S) {A : Hy (FOp 3 I I)}
    (hp : Ev (Packed S S A)) (hb : b ≤ subpow) (ha : OBd b 1 1 A N⁻¹) :
    Error b A where
  op := (ha.mono hb).trans_rel inv_gain.little
  hs := (h.hs hp ha).trans (by unfold bern; ugrow [Freq.high.pos])

section
variable {ι σ : Hy Type} {A : Family (Op ι ι)}

theorem error_add {B D : Family (Op ι ι)}
    (ha : Error b A) (hb : Error b B) (he : Ev (A+B = D)) : Error b D where
  op := (ha.op.add hb.op).congr he
  hs := (ha.hs.add hb.hs).congr (he.mono fun h => by rw [← map_add, h])

theorem error_conj (hb : b ≤ subpow) (ha : Error b A)
    {P : Family (Op ι σ)} (hp : OBd b 1 1 P 1) :
    Error b (P ∘ₗ A ∘ₗ adj P) where
  op := by
    simpa only [one_mul] using (hp.mono hb).comp_right (ha.op.comp ((adj_ob hp).mono hb))
  hs := by
    simpa only [one_mul, mul_one] using hp.vec_comp_one (ha.hs.vec_comp_one (adj_ob hp) ha.op.maps)

omit [Freq] in
private theorem tt {Z : Op I J} (hz : Boxed Z) {r : ℝ}
    (h : Bd 1 1 (Z ∘ₗ adj Z) r) : Bd 1 1 Z (Real.sqrt r) := by
  have hm : Maps 1 1 (adj Z) := by simpa only [inv_one] using (hz.maps_all 1 1).adj
  have h' : Bd 1 1 (adj Z) (Real.sqrt r) := by
    apply Bd.of_wadj_comp hm (Real.sqrt_nonneg _)
    rw [wadj, mul_one, mul_one, inv_one, weightOp_one, weightOp_one, LinearMap.id_comp,
      LinearMap.comp_id, hz.adj_adj, Real.sq_sqrt h.nonneg]
    exact h.test
  simpa only [hz.adj_adj, inv_one] using h'.adj

omit [Freq] in
theorem square_root {Z : Family (Op ι σ)} (hz : Ev (Boxed Z))
    (h : OBd b 1 1 (Z ∘ₗ adj Z) 1) : OBd b 1 1 Z 1 :=
  let ⟨_, h, hr⟩ := h
  ⟨_, (hz.and h).mono fun h => tt h.1 h.2, by ugrow [hr]⟩

end

/-! ## Transport of shadows -/

abbrev Spool (I : Type) : Hy Type := Op NoiseSlot (Port I)

def covOp (Z : Op I J) := Z ∘ₗ adj Z

section
variable [Fintype I] [Fintype J]

/-- Covariance match on a window, in a launch-dependent budget. -/
structure Shadow (b : Budget) (q : Hy (Sym I)) (S : Hy (Finset Γ)) (Z : Family (Spool I)) :
    Prop where
  neat : Neat b q
  pads : Pads S (footprint q)
  frame : Frame b S
  box : Ev (Box univ (S ×ˢ univ) Z)
  err : Error b (covOp Z - qu S q)

variable {q : Hy (Sym I)} {Z : Family (Spool I)}

namespace Shadow

theorem boxed (h : Shadow b q S Z) : Ev (Boxed Z) :=
  h.box.mono fun h => h.boxed finite_univ (S.finite_toSet.prod finite_univ)

theorem bound (h : Shadow b q S Z) (hb : b ≤ subpow) : OBd subpow 1 1 Z 1 := by
  have hq := (h.neat.reads hb h.frame h.pads).bound (.of_forall (packed_qu ..))
  exact square_root h.boxed ((h.err.op.bound.add (hq.mono hb)).congr (.of_forall (sub_add_cancel ..)))

theorem push {φ : Hy (X → X)} {M : Hy (X → Block J I)}
    (h : Shadow b q S Z) (hb : b ≤ subpow) (hw : Warp b φ) (hm : Mark b φ M) :
    ∃ (T : Hy (Finset Γ)) (Y : Family (Spool J)), Shadow b (pushSym φ M q) T Y ∧
      ∀ (s : Family NoiseSlot) (x : Hy X), Ev (‖x‖ ≤ 1/2) →
        Dust (vsynth (Y (unit s)) x - M x *ᵥ vsynth (Z (unit s)) (φ x)) := by
  obtain ⟨T, P, ht, hp, move, err⟩ := hw.egorov hb hm h.neat h.frame h.pads
  refine ⟨T, P ∘ₗ Z, ⟨hw.push_neat hm h.neat, hp, ht,
    (move.pack.and h.box).mono fun p => p.1.comp p.2, ?_⟩, ?_⟩
  · have err' := ht.error (move.pack.mono fun p =>
      (p.comp ((packed_qu S q).comp p.adjoint)).sub (packed_qu ..)) hb err
    exact error_add (error_conj hb h.err move.op) err' (h.boxed.mono fun hb => by
      unfold covOp
      rw [LinearMap.sub_comp, LinearMap.comp_sub, ← add_sub_assoc, sub_add_cancel, hb.adj_comp]
      rfl)
  · intro s x hx
    exact move.synth (hx.mono fun h => h.trans (by norm_num)) (h.box.mono fun h => h.out.write _)
      (((h.bound hb).ap_one (oBall_unit 1 s)).mono subpow_le_poly)

end Shadow
end

/-! ## Rapid pair conversion -/

omit [Freq] in
theorem rev_unit (k : Port I) : reindexOp revFreq (unit k) = unit (revFreq k) := by
  classical
  funext l
  change unit k (revFreq l) = _
  simp only [unit_apply, (show Function.Involutive (revFreq (I := I)) from revFreq_twice).eq_iff]

omit [Freq] in
theorem powers0 : b.StdPowers 0 := by
  intro d hd x hx
  obtain ⟨d, he⟩ := std_zero_iff.mp hd
  simpa only [one_pow] using Budget.Bound.trans
    (.of_ev_eq (he.mono fun h => congrArg (fun k => x ^ k) h)) (hx.pow d)

variable {A : Hy (FOp 3 I I)}

theorem Frame.weights (h : Frame b S) (hp : Ev (Packed S S A)) (d e : ℝ)
    {k l : Hy (Port I)} (hne : Ev (toPair A (k, l) ≠ 0)) :
    vsob d k * vsob e l ≲[b] N ^ (d+e) := by
  have hw : Ev (k.1 ∈ S ∧ -l.1 ∈ S) := by
    filter_upwards [hp, hne] with _ hp hne
    rw [toPair_apply] at hne
    exact ⟨not_not.mp fun hk => hne (hp.out.mat_eq_zero (fun h => hk h.1) _),
      not_not.mp fun hl => hne (hp.inp.mat_eq_zero _ (fun h => hl h.1))⟩
  have hk := h.bracket (hw.mono And.left)
  have hl := h.bracket (hw.mono And.right)
  simp only [freq_neg, brk_neg] at hl
  exact ((hk.rpow powers0 (.const d) (.of_forall (brk_pos _)) Freq.high.pos).1.mul
    (hl.rpow powers0 (.const e) (.of_forall (brk_pos _)) Freq.high.pos).1).trans
    (.of_ev_eq (Freq.high.pos.mono fun h => (Real.rpow_add h ..).symm))

theorem Frame.op (h : Frame b S) (hp : Ev (Packed S S A)) {r : Hy ℝ}
    (ha : RBd b.Little 1 1 A r) :
    PairBd b.Little (toPair A) r := by
  have hf : OBd b 1 1 (reindexOp (revFreq (I := I))) 1 :=
    oBd_reindex 1 (.of_forall (fun h => Function.Involutive.injective revFreq_twice h))
  have ht : RTestBd b.Little 1 1 (asOp (toPair A)) r := by
    have ht' := ha.comp hf
    simp only [mul_one] at ht'
    exact ht'.test.congr (.of_forall fun k l => by
      rw [mat_asOp, toPair_apply, mat, LinearMap.comp_apply, rev_unit]; rfl)
  intro d e
  rw [show (fun [UIdx] => N ^ (d+e) * r) = fun [UIdx] => r * N ^ (d+e) from funext fun _ => mul_comm ..]
  refine (ht.change_mul ?_).bd (.of_forall (by intro; rw [asOp_def]; exact byRows_liftK _))
  intro k l hne
  simp only [mat_asOp] at hne
  simp only [Wt.inv_apply, Wt.one_apply, div_one]
  exact from_prod (h.weights hp d e hne) (.of_forall (Wt.pos ..).ne')

theorem Frame.ball (h : Frame b S) (hp : Ev (Packed S S A)) {r : Hy ℝ}
    (ha : OBall b 1 (vecOp A) (bern N * r)) :
    PairCost b (toPair A) r := by
  have ht : OBall b 1 (toPair A) (bern N * r) :=
    (ha.reindex (f := fun p : Port I × Port I => (p.1, revFreq p.2)) (.of_forall (fun he =>
      Prod.ext (Prod.mk.inj he).1 (Function.Involutive.injective revFreq_twice (Prod.mk.inj he).2)))).congr
      (.of_forall (funext fun x => (toPair_apply A x).symm))
  intro d e
  refine (ht.dom_mul (c := N^(d+e)) ?_).trans (.of_ev_eq (.of_forall (by
    intro; rw [← mul_assoc, mul_comm _ (bern N)])))
  intro p
  simp only [Wt.one_apply, one_mul]
  by_cases he : Ev (toPair A p ≠ 0)
  · exact (h.weights hp d e (k := p.1) (l := p.2) he).mul .rfl
  · exact .of_ev_eq ((ev_not.mpr he).mono fun h => by rw [not_not.mp h, norm_zero, mul_zero, mul_zero])

/-! ## Debt and payment by damping -/

structure Debt (T : Hy (FPair I I)) (ε : Hy ℝ) : Prop where
  op : PairBd subpow.Little T ε
  hs : PairCost sharp T (N⁻¹*ε)

variable {L ε : Hy ℝ}

namespace Debt
variable {G H : Hy (FPair I I)}

theorem zero : Debt (I := I) 0 ε := ⟨.zero, .zero⟩

theorem congr (h : Debt G ε) (he : Ev (G = H)) : Debt H ε :=
  ⟨h.op.congr he, h.hs.congr he⟩

theorem add (h : Debt G ε) (g : Debt H ε) : Debt (G+H) ε :=
  ⟨h.op.add g.op, h.hs.add g.hs⟩

theorem sum {ι : Type} {s : Hy (Finset ι)} {f : Hy (ι → FPair I I)}
    {w : Hy (ι → ℝ)} (hw : (∑ j ∈ s, |w j|) ≲ ε)
    (h : ∀ j : Hy ι, Ev (j ∈ s) → Debt (f j) (w j)) :
    Debt (∑ j ∈ s, f j) ε := by
  have tot {u : Budget} (r : Hy ℝ) : (∑ j ∈ s, |r * w j|) ≲[u] r * ε := by
    simp only [abs_mul, ← Finset.mul_sum]
    ugrow [u.of_bound hw]
  constructor
  · intro d e
    simp only [map_sum]
    exact (RBd.hsum (fun j hj => (h j hj).op d e)).trans (tot _)
  · intro d e
    refine (RBall.hsum (w := fun j => bern N * N^(d+e) * (N⁻¹ * w j))
      (fun j hj => (h j hj).hs d e)).trans ?_
    simp only [← mul_assoc]
    exact tot _

theorem swap [PairBoundsAPI] (h : Debt G ε) : Debt (swapPair G) ε :=
  ⟨h.op.swapOp, h.hs.swapHS⟩

theorem fast [Later] [SmoothFastAPI] [Fintype I]
    (h : SmoothFast G (N⁻¹*ε)) : Debt G ε :=
  ⟨(h.pairOpCost.mono sharp_le).trans_rel (by ugrow [inv_gain]), h.pairCost⟩

end Debt

structure Pays (b : Budget) (L ε : Hy ℝ) : Prop where
  bound : L ≲ₛ 1
  slack : 1 ≲ₛ ε
  damp {r : Hy ℝ} : r ≲[b] 1 → L^2 * r ≲[sharp] ε

theorem Frame.paid (h : Frame b S) (hb : b ≤ subpow) (hp : Ev (Packed S S A))
    (ha : Error b A) (pay : Pays b L ε) :
    Debt ((↑(L^2) : ℂ) • toPair A) ε := by
  constructor
  · have hl : ‖(↑(L^2) : ℂ)‖ ≲ₛ ε := by
      simp only [Complex.norm_real]
      ugrow [pay.bound, pay.slack]
    simpa only [mul_one] using ((h.mono hb).op hp ha.op).smul hl
  · intro d e
    obtain ⟨r, hr, hl⟩ := h.ball hp (r := N⁻¹) (ha.hs.trans
      (by unfold bern; ugrow [Freq.high.pos])) d e
    let w : Hy ℝ := bern N * N^(d+e) * N⁻¹
    have hw : Ev (0 < w) := Freq.high.pos.mono fun h => by dsimp [w, bern]; positivity
    have : r/w ≲[b] 1 := by change r ≲[b] w at hl; ugrow [hl, hw]
    refine ⟨_, hr.mono fun h => h.smul _, ?_⟩
    simp only [Complex.norm_real, ← mul_assoc]
    change ‖L^2‖ * r ≲[sharp] w*ε
    ugrow [pay.damp this, hw]

theorem Frame.micro [Fintype I] (h : Frame subpow S) (hp : Ev (Packed S S A))
    (ha : OBd subpow 1 1 A (N^3)⁻¹) (he : 1 ≲ₛ ε) :
    Debt (toPair A) ε := by
  have pay : Pays subpow N⁻¹ ε := ⟨inv_gain.bound, he, fun {r} hr => by
    have h : N⁻¹^2 * r ≺ₛ ε := by ugrow [inv_gain, hr, he]
    exact sharp.of_bound h.strict.bound⟩
  let z : Hy ℂ := ↑(N^2)
  have hp' : Ev (Packed S S (z • A)) := hp.mono fun h => h.smul _
  have hz : ‖z‖ ≲ₛ N^2 := by simp only [z, Complex.norm_real]; ugrow []
  refine (h.paid le_rfl hp' (h.error hp' le_rfl ((ha.smul hz).trans (by
    ugrow [Freq.high.pos]))) pay).congr ?_
  filter_upwards [Freq.high.pos] with _ hn
  dsimp only [z]
  rw [map_smul, smul_smul, ← Complex.ofReal_mul, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ hn.ne'), Complex.ofReal_one, one_smul]

/-! ## Qu and the slab target -/

section
variable [Fintype I]

omit [Freq] in
theorem target_entry (q : Sym I) (n : ℝ) (k l : Port I) :
    target n q (k, l) =
      ↑(lpLowSym (n^2) (freq k.1)) *
        (mat (qt 0 q) k (revFreq l) * ↑(lpLowSym (n^2) (freq (-l.1)))) := by
  rw [target_def, toPair_apply, lpLow, mat_diagOp_comp, mat_comp_diagOp]
  rfl

omit [Freq] in
private theorem exceptional (q : Sym I) {n : ℝ} (hn : 1 ≤ n) {s : Finset Γ}
    (low : ∀ k ∈ s, brk (freq k) ≤ n^2/8)
    (hit : ∀ k, freq k ∈ footprint q → k ∈ s)
    {k l : Port I} (ne : (toPair (qu s q) - target n q) (k, l) ≠ 0) :
    k ∈ cap n ∧ l ∈ cap n ∧ k.1 ∉ s ∧
    ‖(toPair (qu s q) - target n q) (k, l)‖ ≤ ‖mat (qt 0 q) k (revFreq l)‖ := by
  have one (k) (hk : k ∈ s) : lpLowSym (n^2) (freq k) = 1 :=
    lpLowSym_eq_one (by positivity) ((eucl_le_brk _).trans ((low k hk).trans
      (div_le_self (sq_nonneg _) (by norm_num))))
  rw [Pi.sub_apply, toPair_apply] at ne ⊢
  have hl : -l.1 ∈ s := by
    by_contra hl
    have h0 : mat (qt 0 q) k (revFreq l) = 0 := no_col q (mt (hit _) hl) _ _ _
    apply ne
    rw [(packed_qu ..).inp.mat_eq_zero _ (fun h => hl h.1),
      target_entry, h0, zero_mul, mul_zero, sub_self]
  have hk : k.1 ∉ s := by
    intro hk
    apply ne
    rw [target_entry, one _ hk, one _ hl, Complex.ofReal_one, one_mul, mul_one]
    exact sub_eq_zero.mpr (mat_qu q hk hl ..)
  rw [(packed_qu ..).out.mat_eq_zero (fun h => hk h.1), zero_sub] at ne ⊢
  have both : (k, l) ∈ cap n ×ˢ cap n := not_not.mp fun h =>
    (neg_ne_zero.mp ne) (target_capped hn q _ h)
  refine ⟨both.1, both.2, hk, ?_⟩
  rw [norm_neg, target_entry, one _ hl, Complex.ofReal_one, mul_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (lpLowSym_nonneg ..)]
  exact mul_le_of_le_one_left (norm_nonneg _) (lpLowSym_le_one ..)

omit [Freq] in
theorem pin (i : Hy I) : ∃ i₀ : I, Ev (i = i₀) :=
  std_zero_iff.mp (.of_mem_finite (.const univ) (.of_forall finite_univ) (.of_forall trivial))

variable {q : Hy (Sym I)}

theorem Neat.dust (h : Neat b q) (hb : b ≤ subpow) (hp : Pads S (footprint q))
    {k : Hy (Port I)} (hk : Ev (k.1 ∉ S)) (l : Hy (Port I)) :
    Dust (mat (qt 0 q) k l) := by
  obtain ⟨i, hi⟩ := pin k.2
  obtain ⟨j, hj⟩ := pin l.2
  exact ((h.tail hp hk l.1 i j).dust hb).cong ((hi.and hj).mono fun he => by rw [← he.1, ← he.2])

theorem tame_brk {k : Hy Γ} (h : brk (freq k) ≲[poly] 1) : Tame (brk (freq k)) :=
  ⟨h, .of_le (.of_forall zero_le_one) (.of_forall (one_le_brk _))⟩

omit [Fintype I] in
theorem cap_brk {k : Hy (Port I)} (h : Ev (k ∈ cap N)) : Tame (brk (freq k.1)) :=
  tame_brk (.trans (.of_le (.of_forall (brk_pos _).le) (h.mono fun h => mem_fball.mp h))
    (by fgrow [Freq.tame]))

theorem Neat.fast (h : Neat b q) (hb : b ≤ subpow) (hf : Frame b S)
    (hp : Pads S (footprint q)) {z : Hy ℂ} (hz : ‖z‖ ≲[poly] 1)
    {r : Hy ℝ} (hr : 1 ≲[poly] r) :
    SmoothFast (z • (toPair (qu S q) - target N q)) r := by
  intro d e s k l
  simp only [Pi.smul_apply]
  by_cases he : Ev ((toPair (qu S q) - target N q) (k, l) = 0)
  · exact Pay.free (he.mono fun h => by rw [h, smul_zero])
  have hw := (((oneN.and (hf.mono hb).low).and hp.hit).and (ev_not.mpr he)).mono
    fun h => exceptional q h.1.1.1 h.1.1.2 h.1.2 h.2
  simp only [ev_and] at hw
  obtain ⟨hk, hl, off, hw⟩ := hw
  have hd := h.dust hb hp off (revFreq l)
  have hd' : Dust ((toPair (qu S q) - target N q) (k, l)) :=
    hd.tiny.of_bound (.of_le (.of_forall (norm_nonneg _)) hw)
  have hk' := cap_brk hk
  have hl' := cap_brk hl
  have hs : Tame (brk (freq (k.1+l.1))) := tame_brk <|
    .trans (.of_le (.of_forall (brk_pos _).le)
      (.of_forall (by intro; rw [freq_add]; exact brk_add_le ..))) (hk'.1.add hl'.1)
  have hpos (k : Hy Γ) : Ev (0 < brk (freq k) / N) :=
    Freq.high.pos.mono fun h => div_pos (brk_pos _) h
  have hd := (hk'.div Freq.tame).rpow_posBase (hpos _) d
  have he := (hl'.div Freq.tame).rpow_posBase (hpos _) e
  have hs := hs.rpow_posBase (.of_forall (brk_pos _)) s
  exact (hd'.cscale hz).pay (by simpa only [one_mul] using ((hd.mul he).mul hs).2.mul hr)

omit [Freq] [Fintype I] in
theorem cov_scale (Z : Op I J) (r : ℝ) :
    covOp ((r : ℂ) • Z) = (↑(r^2) : ℂ) • covOp Z := by
  rw [covOp, adj_smul, Complex.conj_ofReal, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, pow_two, Complex.ofReal_mul]
  rfl

theorem Shadow.debt [Later] [SmoothFastAPI] {Z : Family (Spool I)}
    (h : Shadow b q S Z) (hb : b ≤ subpow) (pay : Pays b L ε) :
    Debt (toPair (covOp ((L : ℂ) • Z)) - target N ((L^2) • q)) ε := by
  have h₁ := h.frame.paid hb (h.box.mono fun hz =>
    (hz.comp hz.adjoint).sub (packed_qu ..)) h.err pay
  have h₂ := Debt.fast (h.neat.fast hb h.frame h.pads
    (z := ↑(L^2)) (r := N⁻¹*ε)
    (by simp only [Complex.norm_real]; ugrow [pay.bound.mono subpow_le_poly])
    (by fgrow [Freq.tame, pay.slack.mono subpow_le_poly]))
  exact (h₁.add h₂).congr (.of_forall (by
    intro
    rw [map_sub, ← smul_add, sub_add_sub_cancel, smul_sub, cov_scale, map_smul,
      ← IsScalarTower.algebraMap_smul ℂ (L^2) q, map_smul]
    rfl))

end

/-! ## Crop accuracy -/

open MeasureTheory

def Played (f : X → I → ℂ) := Continuous f ∧ TPer f

abbrev Parts (I K : Type) := K → X → I → ℂ

def freight (c n : ℝ) (f : Parts I J) : Op J (Port I) :=
  buf c n ∘ₗ cols (fun s => vanalyze (f s))

def cop (c n : ℝ) (f : Parts I J) :=
  toPair (covOp (freight c n f))

omit [Freq] in
theorem unit_freight (c n : ℝ) (f : Parts I J) (s : J) :
    freight c n f (unit s) = buf c n (vanalyze (f s)) :=
  congrArg (buf c n) (funext fun i => mat_cols (fun s => vanalyze (f s)) i s)

omit [Freq] in
theorem boxed_freight {c n : ℝ} (hc : 1 ≤ c) (hn : 1 ≤ n) (f : Parts I J) :
    Box univ (window (4*c) n ×ˢ univ) (freight c n f) := by
  rw [window_ann]
  exact ⟨inSupp_univ _, (outSupp_buf hc hn).comp _⟩

structure Ships [Fintype I] (C : Hy ℝ) (f : Family (Parts I NoiseSlot)) (q : Hy (Sym I))
    (ε : Hy ℝ) : Prop where
  tail (s : Family NoiseSlot) :
    OBall subpow 1 (vanalyze (f s) - freight C N f (unit s)) (N^200)⁻¹
  debt : Debt (cop C N f - target N q) ε

omit [Freq] in
theorem Played.sup [Fintype I] {f : X → I → ℂ} (hf : Played f) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ‖x‖ ≤ 1/2 → ‖f x‖ ≤ r) :
    Ball 1 (vanalyze f) (Real.sqrt (Fintype.card I) * r) := by
  refine (ball_vanalyze_iff (memLp_tvol hf.1 _)).mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (integral_mono (integrable_tvol (watts_cont.comp hf.1))
    (integrable_const (↑(Fintype.card I)*r^2)) ?_).trans (by simp)
  intro x
  have hx := h _ (ctr_small x)
  rw [ctrPoint, hf.2] at hx
  exact (Finset.sum_le_sum (fun i _ => sq_le_sq₀ (norm_nonneg _) hr |>.mpr
    ((norm_le_pi_norm (f x) i).trans hx))).trans (by simp)

omit [Freq] in
theorem played_ob [Fintype I] {f : Hy (X → I → ℂ)} (hf : Ev (Played f))
    {r : Hy ℝ} (h : ∀ x : Hy X, Ev (‖x‖ ≤ 1/2) → f x ≲x[b] r) :
    OBall b 1 (vanalyze f) r := by
  obtain ⟨c, hc, hp, hh⟩ := b.uniform (fun x => ‖x‖ ≤ 1/2) (fun x => ‖f x‖) (fun _ => r) h
  refine ⟨_, ((hf.and hp).and hh).mono (fun ⟨⟨hf, hp⟩, hh⟩ => Played.sup hf
    (mul_nonneg hp.le (abs_nonneg r)) (fun x hx => (le_abs_self _).trans (hh x hx))), ?_⟩
  ugrow [b.bound_one.mpr hc]

theorem ob_buf (C : Hy ℝ) : OBd b 1 1 (buf (I := I) C N) 1 :=
  rBd_diagOp fun i => by
    simp only [Wt.one_apply, one_mul]
    exact Pay.of_le (.of_forall (by
      intro
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_bufSym_le_one ..))

private theorem spool_small {A : Family (Spool I)}
    (h : ∀ s : Family NoiseSlot, OBall subpow 1 (A (unit s)) (N^200)⁻¹) :
    OBd subpow 1 1 A (N^3)⁻¹ := by
  apply RBd.of_unit_ball
  intro x hx
  have ht (s : Family NoiseSlot) : ‖x s‖ ≲ₛ 1 :=
    Pay.of_le (hx.mono fun h => by simpa only [Wt.one_apply, one_mul] using h.coord s)
  refine ((RBall.hsum_const (s := Finset.univ)
    (f := fun s => x s • A (unit s)) (fun s _ => (h s).smul (ht s))).congr ?_).trans ?_
  · exact .of_forall (by
      intro
      simp only [← map_smul, ← map_sum, sum_unit, Finset.coe_univ]
      exact congrArg A (funext fun i => projOp_mem x trivial))
  · simp only [Finset.card_univ]
    refine .trans (.mul (.of_le (.of_forall (Nat.cast_nonneg _)) noise_card) .rfl) ?_
    ugrow [Freq.high.pos, Freq.large]

private theorem perturb {Y Z : Family (Spool I)} (hz : OBd subpow 1 1 Z 1)
    (he : OBd subpow 1 1 (Y-Z) (N^3)⁻¹) :
    OBd subpow 1 1 (covOp Y - covOp Z) (N^3)⁻¹ := by
  have hy : OBd subpow 1 1 Y 1 :=
    ((he.trans (by ugrow [Freq.large])).add hz).congr (.of_forall (sub_add_cancel ..))
  have h₁ := he.comp (adj_ob hy)
  have h₂ := hz.comp (adj_ob he)
  simp only [one_mul, mul_one] at h₁ h₂
  exact (h₁.add h₂).congr (.of_forall (by
    intro
    rw [adj_sub, LinearMap.sub_comp, LinearMap.comp_sub, sub_add_sub_cancel]; rfl))

/-- Crop enforces a hard outer window *a priori*, hence very small changes
of the columns in sup norm do not affect the two rapid norms. -/
theorem crop_debt [Fintype I] {f : Family (Parts I NoiseSlot)}
    {q : Hy (Sym I)} {Y : Family (Spool I)}
    (hw : C ≲ₛ 1) (ho : Ev (1 ≤ C))
    (hy : Ev (Box univ (ann C N) Y)) (hz : OBd subpow 1 1 Y 1)
    (hd : Debt (toPair (covOp Y) - target N q) ε) (he : 1 ≲ₛ ε)
    (approx : ∀ s : Family NoiseSlot, OBall subpow 1 (vanalyze (f s) - Y (unit s)) (N^200)⁻¹) :
    Ships C f q ε := by
  have close (s : Family NoiseSlot) :
      OBall subpow 1 (freight C N f (unit s) - Y (unit s)) (N^200)⁻¹ := by
    have h := (ob_buf C).ap (approx s)
    simp only [one_mul] at h
    exact h.congr (((hy.and ho).and oneN).mono fun ⟨⟨hy, ho⟩, hn⟩ => by
      rw [map_sub, buf_eq ho hn (hy.out.write _), unit_freight])
  constructor
  · intro s
    exact ((approx s).sub (close s)).congr (.of_forall (sub_sub_sub_cancel_right ..))
  · have hp : Ev (Packed (window (4*C) N) (window (4*C) N)
        (covOp (freight C N f) - covOp Y)) := by
      filter_upwards [ho, hy, oneN] with _ ho hy hn
      have hf := boxed_freight ho hn f
      refine (hf.comp hf.adjoint).sub ?_
      rw [window_ann]
      have hy' := hy.mono Subset.rfl (ann_mono (M' := 4*C) (by positivity)
        (by linarith only [ho]) (by positivity))
      exact hy'.comp hy'.adjoint
    have h := (outer_frame hw ho).micro hp (perturb hz (spool_small close)) he
    exact (h.add hd).congr (.of_forall (by intro; rw [map_sub, sub_add_sub_cancel]; rfl))

section

variable [Fintype I] {q : Hy (Sym I)} {Z : Family (Spool I)}

theorem Shadow.ships [Later] [SmoothFastAPI] (h : Shadow b q S Z)
    (buffer : Buffer b C) (pay : Pays b L ε)
    {f : Family (Parts I NoiseSlot)} (hf : Ev (∀ s, Played (f s)))
    (approx : ∀ (s : Family NoiseSlot) (x : Hy X), Ev (‖x‖ ≤ 1/2) →
      f s x - L • vsynth (Z (unit s)) x ≲x[subpow] (N^200)⁻¹) :
    Ships C f ((L^2) • q) ε := by
  let Y : Family (Spool I) := (L : ℂ) • Z
  refine crop_debt buffer.width buffer.one ?_ ?_ (h.debt buffer.le pay) pay.slack ?_
  · filter_upwards [h.box, buffer.contains h.frame] with _ hz he
    rw [← window_ann]
    exact (hz.smul _).mono Subset.rfl (fun _ hv => ⟨he hv.1, trivial⟩)
  · have hL : ‖(L : ℂ)‖ ≲ₛ 1 := by simp only [Complex.norm_real]; ugrow [pay.bound]
    simpa only [one_mul] using (h.bound buffer.le).smul hL
  intro s
  have hs : Ev (Summable (Y (unit s))) :=
    h.box.mono fun hz => (((hz.smul (L : ℂ)).out.write _).finSupp
      (S.finite_toSet.prod finite_univ)).summable
  have hp : Ev (Played (f s - vsynth (Y (unit s)))) :=
    (hf.and hs).mono fun ⟨hf, hs⟩ =>
      ⟨(hf s).1.sub (continuous_vsynth hs), (hf s).2.sub (tper_vsynth _)⟩
  refine (played_ob hp ?_).congr (hs.mono fun h => by rw [map_sub, vanalyze_vsynth' h])
  intro x hx
  exact (approx s x hx).cong (.of_forall (by
    intro
    dsimp only [Y]
    rw [Pi.sub_apply, LinearMap.smul_apply, map_smul, Pi.smul_apply,
      ← IsScalarTower.algebraMap_smul ℂ L]
    rfl))

theorem Shadow.push_ships [Later] [SmoothFastAPI] [Fintype J]
    {φ : Hy (X → X)} {M : Hy (X → Block J I)}
    (h : Shadow b q S Z) (buffer : Buffer b C) (pay : Pays b L ε)
    (hw : Warp b φ) (hm : Mark b φ M)
    {f : Family (Parts J NoiseSlot)} (hf : Ev (∀ s, Played (f s)))
    (approx : ∀ (s : Family NoiseSlot) (x : Hy X), Ev (‖x‖ ≤ 1/2) →
      f s x - L • (M x *ᵥ vsynth (Z (unit s)) (φ x)) ≲x[subpow] (N^200)⁻¹) :
    Ships C f ((L^2) • pushSym φ M q) ε := by
  obtain ⟨_, _, hy, ha⟩ := h.push buffer.le hw hm
  apply hy.ships buffer pay hf
  intro s x hx
  have hd := ((ha s x hx).scale (pay.bound.mono subpow_le_poly)).pay (b := subpow)
    (Freq.tame.pow 200).inv.2
  exact ((approx s x hx).sub hd).cong
    (.of_forall (by intro; rw [smul_sub, sub_sub_sub_cancel_right]))

end

/-! ## From time slices -/

omit [Freq] in
private theorem rad_two (x : X) : rad x ≤ 2 * ‖x‖ :=
  (rad_le _).trans (mul_le_mul_of_nonneg_right
    (by rw [Real.sqrt_le_iff]; norm_num) (norm_nonneg _))

omit [Freq] in
private theorem collar_ann {u n : ℝ} (hu : 4 ≤ u) (hn : 1 ≤ n)
    {ξ η : X} (hξ : rad ξ ∈ Icc (2*(n/u)) (u*n/2)) (hη : ‖η-ξ‖ ≤ ‖ξ‖ / 16) :
    brk η ∈ Icc (n/u) (u*n) := by
  have eu : eucl η = rad η := by simp only [eucl, rad, dotProduct, pow_two]
  have hd : rad (η-ξ) ≤ rad ξ / 8 :=
    (rad_two _).trans (by linarith only [hη, norm_le_rad ξ])
  constructor
  · apply le_trans _ (eucl_le_brk _)
    have h := rad_sub_le η (η-ξ)
    rw [sub_sub_cancel] at h
    rw [eu]
    linarith only [h, hd, hξ.1, rad_nonneg ξ]
  · apply (brk_le_one_add_eucl η).trans
    have h := rad_add_le (η-ξ) ξ
    rw [sub_add_cancel] at h
    rw [eu]
    linarith only [h, hd, hξ.2, hu.trans (le_mul_of_one_le_right (by positivity) hn)]

def actual (n : ℝ) (q : Sym I) : Sym I := fun z => q (z.1, n⁻¹ • z.2)

section
open Temporal (RingSym bandOp)

variable [Fintype I] {q : Hy (Sym I)}

theorem feet (h : RingSym b U q) :
    Ev (∀ ξ ∈ footprint (actual N q), rad ξ ∈ Icc (2*(N/U)) (U*N/2)) := by
  filter_upwards [h.supp, Freq.high.pos] with _ hs hn ξ hx
  obtain ⟨x, hx⟩ := hx
  have hm := hs (x, N⁻¹ • ξ) (subset_tsupport q hx)
  dsimp only at hm
  rw [rad_smul, abs_of_pos (inv_pos.mpr hn), mem_Icc, inv_mul_le_iff₀ hn,
    le_inv_mul_iff₀ hn, ← mul_div_assoc, ← mul_div_assoc,
    mul_comm N, mul_comm N] at hm
  rwa [← mul_div_assoc]

theorem actual_neat (h : RingSym b U q) : Neat b (actual N q) where
  jets z := (h.jet z).congr (Freq.high.pos.mono fun hn => .of_forall (fun _ => by
    dsimp only [actual]; rw [inv_smul_smul₀ hn.ne']))
  per := h.per.mono fun hp ξ => hp (N⁻¹ • ξ)
  hot := by
    intro ξ hx
    apply ann_bound (h.large.mono fun h => lt_of_lt_of_le (by norm_num) h) h.width
    filter_upwards [feet h, hx] with _ h hx
    exact ⟨by linarith only [(h _ hx).1, rad_two ξ],
      by linarith only [(h _ hx).2, norm_le_rad ξ, rad_nonneg ξ]⟩

theorem from_time (h : RingSym b U q) (hb : b ≤ subpow)
    {Z : Family (Spool I)} (box : Ev (Box univ (ann U N) Z))
    (err : Error b (covOp Z - bandOp N U q)) :
    Shadow b (actual N q) (window U N) Z where
  neat := actual_neat h
  pads := by
    unfold Pads
    filter_upwards [feet h, h.large, oneN] with _ h hu hn
    exact fun ξ hx _ hk => mem_window.mpr (collar_ann hu hn (h ξ hx) hk)
  frame := frame_window hb (h.large.mono fun h => lt_of_lt_of_le (by norm_num) h) h.width
  box := box.mono fun h => by rwa [window_ann]
  err := by
    simp only [qu, cutBand, window_ann]
    exact err

end

/-! ## Paying for a first-order weight

On selected slots (later the metric slot) we request a Sobolev
factor ⟨ξ⟩/N; on the symbol side we request |ξ|/N in the
corresponding row or column, computed with Euclidean length. -/

section
variable (χ : I → Bool)

def lacquer (r : ℝ) (i : I) := if χ i then r else 1

def coat (n : ℝ) : FOp 3 I I :=
  diagOp (fun k => lacquer χ (brk (freq k.1) / n) k.2)

/-- Multiply both slots. -/
def both (n : ℝ) : FPair I I →ₗ[ℂ] FPair I I :=
  onFst _ (coat χ n) ∘ₗ onSnd _ (coat χ n)

def tint (n : ℝ) (q : Sym I) : Sym I := fun z i j =>
  ↑(lacquer χ (rad z.2 / n) i * lacquer χ (rad z.2 / n) j) * q z i j

omit [Freq] in
theorem both_apply (n : ℝ) (G : FPair I I) (k l) :
    both χ n G (k, l) =
      ↑(lacquer χ (brk (freq k.1) / n) k.2 * lacquer χ (brk (freq l.1) / n) l.2) * G (k, l) := by
  rw [Complex.ofReal_mul, mul_assoc]
  rfl

omit [Freq] in
theorem tint_target [Fintype I] (n : ℝ) (q : Sym I) (k l) :
    target n (tint χ n q) (k, l) =
      ↑(lacquer χ (rad (freq l.1) / n) k.2 * lacquer χ (rad (freq l.1) / n) l.2) *
        target n q (k, l) := by
  rw [target_entry, target_entry, ← Prod.eta k, revFreq, qt_wave, qt_wave]
  let z : ℂ := ↑(lacquer χ (rad (freq l.1) / n) k.2 * lacquer χ (rad (freq l.1) / n) l.2)
  have h : (fun x => osc (-l.1) x * tint χ n q (x, freq (-l.1)) k.2 l.2) =
      z • (fun x => osc (-l.1) x * q (x, freq (-l.1)) k.2 l.2) := by
    funext x
    simp only [tint, freq_neg, rad_neg]
    exact mul_left_comm ..
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc z, mul_left_comm _ z]

omit [Freq] in
private theorem rbrk (x : X) : rad x ≤ brk x ∧ brk x ≤ 1 + rad x := by
  rw [show rad x = eucl x by simp only [eucl, rad, dotProduct, pow_two]]
  exact ⟨eucl_le_brk _, brk_le_one_add_eucl _⟩

omit [Freq] in
private theorem difference (i : I) {n : ℝ} (hn : 0 < n) (x y : X) :
    |lacquer χ (brk x / n) i - lacquer χ (rad y / n) i| ≤ 2 * brk (x+y) / n := by
  unfold lacquer
  split
  · rw [← sub_div, abs_div, abs_of_pos hn]
    apply div_le_div_of_nonneg_right _ hn.le
    have h := brk_add_le (x+y) (-x)
    have g := brk_add_le (x+y) (-y)
    rw [← sub_eq_add_neg, add_sub_cancel_left, brk_neg] at h
    rw [← sub_eq_add_neg, add_sub_cancel_right, brk_neg] at g
    rw [abs_sub_le_iff]
    constructor <;> linarith only [h, g, (rbrk y).1, (rbrk y).2, one_le_brk (x+y)]
  · rw [sub_self, abs_zero]; exact by have := brk_pos (x+y); positivity

omit [Freq] in
private theorem difference₂ (i j : I) {n : ℝ} (hn : 0 < n) (x y : X)
    {w : ℝ} (hw : 1 ≤ w) (hw' : brk y / n ≤ w) :
    |lacquer χ (brk x/n) i * lacquer χ (brk y/n) j -
      lacquer χ (rad y/n) i * lacquer χ (rad y/n) j| ≤
        4 * brk (x+y)/n * w := by
  have cap (k : I) {t : ℝ} (ht : 0 ≤ t) (le : t ≤ brk y) : |lacquer χ (t/n) k| ≤ w := by
    unfold lacquer
    split
    · rw [abs_of_nonneg (div_nonneg ht hn.le)]
      exact (div_le_div_of_nonneg_right le hn.le).trans hw'
    · rwa [abs_one]
  have h := difference χ j hn (-y) y
  rw [brk_neg, neg_add_cancel, brk_zero] at h
  replace h := h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_le_brk (x+y)) zero_le_two) hn.le)
  refine (abs_sub_le _ (lacquer χ (rad y/n) i * lacquer χ (brk y/n) j) _).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg (difference χ i hn x y) (cap _ (brk_pos _).le le_rfl)
    (abs_nonneg _) (zero_le_one.trans hw))
    (mul_le_mul_of_nonneg (cap _ (rad_nonneg _) (rbrk _).1) h
      (abs_nonneg _) ((abs_nonneg _).trans h))).trans (le_of_eq (by ring))

omit [Freq] in
private theorem scale_weight (v : Hy ℝ) :
    ∃ t : ℝ, Ev (1 ≤ v^t ∧ v ≤ v^t) := by
  by_cases h : Ev (v ≤ 1)
  · exact ⟨0, h.mono fun h => by rw [Real.rpow_zero]; exact ⟨le_rfl, h⟩⟩
  · exact ⟨1, (ev_not.mpr h).mono fun h => by rw [Real.rpow_one]; exact ⟨le_of_not_ge h, le_rfl⟩⟩

omit [Freq] in
private theorem settle {x y z n : ℝ} (hy : 0 < y) (hz : 0 < z) (t d e s : ℝ) :
    4*z/n * y^t * (x^d * y^(e-t) * z^(s-1)) = 4 * (x^d * y^e * z^s * n⁻¹) := by
  have hy' : y^e = y^t * y^(e-t) := by rw [← Real.rpow_add hy, add_sub_cancel]
  have hz' : z^s = z * z^(s-1) := by
    nth_rw 2 [← Real.rpow_one z]
    rw [← Real.rpow_add hz, add_sub_cancel]
  rw [hy', hz', div_eq_mul_inv]
  ac_rfl

theorem tint_fast [Fintype I] {q : Hy (Sym I)} (h : SmoothFast (target N q) 1) :
    SmoothFast (both χ N (target N q) - target N (tint χ N q)) N⁻¹ := by
  intro d e s k l
  obtain ⟨t, ht⟩ := scale_weight (brk (freq l.1)/N)
  have h₁ := h d (e-t) (s-1) k l
  simp only [mul_one] at h₁
  simp only [Pi.sub_apply, both_apply, tint_target, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real]
  have h₂ := (Freq.high.pos.and ht).mono fun h =>
    difference₂ χ k.2 l.2 h.1 (freq k.1) (freq l.1) h.2.1 h.2.2
  refine ((Pay.of_le (b := sharp) h₂).bound.mul h₁).trans (.trans (.of_ev_eq ?_)
    (by simpa only [one_mul] using
      (Budget.Bound.const (b := sharp) 4).mul (.refl _)))
  filter_upwards [Freq.high.pos] with _ hn
  rw [freq_add, settle (div_pos (brk_pos _) hn) (brk_pos _)]

theorem Debt.left [Later] [PairBoundsAPI] {G : Hy (FPair I I)} (h : Debt G ε)
    {P : Hy (FOp 3 I I)} (m : ℝ)
    (hp : ∀ d : ℝ, OBd sharp (vsob (d+m)) (vsob d) P (N^m)⁻¹) :
    Debt (onFst _ P G) ε := by
  have step {b : Budget} (r : Hy ℝ) : N^m * (N^m)⁻¹ * r ≲[b] r :=
    .of_ev_eq (Freq.high.pos.mono fun hn => by rw [mul_inv_cancel₀ (by positivity), one_mul])
  exact ⟨(h.op.leftOp (fun d => (hp d).mono sharp_le)).trans (step _),
    (h.hs.leftHS hp).trans (step _)⟩

theorem Debt.coated [Later] [PairBoundsAPI] {G : Hy (FPair I I)} (h : Debt G ε) :
    Debt (onFst _ (coat χ N) G) ε := by
  let P : FOp 3 I I := projOp {k | χ k.2 ≠ true}
  let Q : Hy (FOp 3 I I) :=
    diagOp (fun k => if χ k.2 then ↑(brk (freq k.1)/N) else 0)
  have hp (d) : OBd sharp (vsob (d+0)) (vsob d) P (N^(0:ℝ))⁻¹ := by
    simp only [add_zero, Real.rpow_zero, inv_one]
    exact oBd_projOp ..
  have hq (d) : OBd sharp (vsob (d+1)) (vsob d) Q (N^(1:ℝ))⁻¹ := by
    refine rBd_diagOp (fun k => .of_le (.of_forall
      (mul_nonneg (Wt.nonneg ..) (norm_nonneg _))) ?_)
    filter_upwards [Freq.high.pos] with _ hn
    rw [Real.rpow_one]
    split
    · rw [Complex.norm_real, Real.norm_of_nonneg (div_pos (brk_pos _) hn).le,
        vsob_apply, vsob_apply, sob_apply, sob_apply, Real.rpow_add (brk_pos _), Real.rpow_one,
        div_eq_mul_inv, ← mul_assoc, mul_comm _ N⁻¹]
    · rw [norm_zero, mul_zero]
      exact mul_nonneg (inv_nonneg.mpr hn.le) (Wt.nonneg ..)
  refine ((h.left 0 hp).add (h.left 1 hq)).congr (.of_forall ?_)
  intro
  rw [← LinearMap.add_apply, ← map_add]
  congr 2
  apply LinearMap.ext
  intro x
  funext k
  simp only [LinearMap.add_apply, Pi.add_apply, P, Q, coat, diagOp_apply, lacquer]
  split
  · rw [projOp_notMem _ (not_not.mpr ‹_›), zero_add]
  · rw [projOp_mem _ ‹_›, zero_mul, add_zero, Complex.ofReal_one, one_mul]

theorem Debt.withBoth [Later] [PairBoundsAPI] {G : Hy (FPair I I)} (h : Debt G ε) :
    Debt (both χ N G) ε :=
  (h.swap.coated χ).swap.coated χ

def page (n : ℝ) (q : Sym I) := tint χ n (q + swapSym q)

theorem Debt.onPage [Later] [PairBoundsAPI] [SmoothFastAPI] [TargetAPI] [Fintype I]
    {q : Hy (Sym I)} {G : Hy (FPair I I)} (h : Debt (G - target N q) 1)
    (hq : RapidSym 0 q) :
    Debt (both χ N (G + swapPair G) - target N (page χ N q)) 1 := by
  have swap : Debt (swapPair (target N q) - target N (swapSym q)) 1 :=
    Debt.fast (by simpa only [zero_sub, Real.rpow_neg_one, mul_one] using hq.swap_fast)
  have err : Debt (G + swapPair G - target N (q + swapSym q)) 1 :=
    (h.add (h.swap.add swap)).congr (.of_forall (by
      intro; rw [map_sub, sub_add_sub_cancel, map_add, add_sub_add_comm]))
  have hh : SmoothFast (target N (q+swapSym q)) 1 := by
    simpa only [map_add, Real.rpow_zero] using hq.fast.add hq.swap.fast
  exact ((err.withBoth χ).add (Debt.fast (ε := 1)
    (by simpa only [mul_one] using tint_fast χ hh))).congr
    (.of_forall (by intro; rw [map_sub, sub_add_sub_cancel]; rfl))

end

/-! ## Summing waves -/

open Stat.D (noiseWeight)
open scoped ComplexConjugate

section
omit [Freq]
variable {ι : Type}

def sides : FSeq 3 I →ₗ[ℝ] FSeq 3 I := LinearMap.id + vflipConj

def realSum (s : Finset ι) (n : ℝ) (v : ι → FSeq 3 I) :=
  noiseWeight n • ∑ j ∈ s, sides (v j)

def full (χ : I → Bool) (s : Finset ι) (n : ℝ) (f : ι → Parts I J) (a : J) :=
  coat χ n (realSum s n (fun j => vanalyze (f j a)))

theorem sides_apply (x : FSeq 3 I) (k) :
    sides x k = x k + conj (x (revFreq k)) := rfl

theorem sides_buf (x : FSeq 3 I) (c n : ℝ) :
    sides (buf c n x) = buf c n (sides x) := by
  change buf c n x + vflipConj (buf c n x) = buf c n (x + vflipConj x)
  rw [map_add, buf_def]
  split
  · simp only [LinearMap.sub_apply, map_sub, vflipConj_lpLow]
  · rw [vflipConj_lpLow]

theorem realSum_buf (s : Finset ι) (c n : ℝ) (v : ι → FSeq 3 I) :
    buf c n (realSum s n v) = realSum s n (fun j => buf c n (v j)) := by
  simp only [realSum, LinearMap.map_smul_of_tower, map_sum, sides_buf]

theorem buf_coat (χ : I → Bool) (c n : ℝ) (x : FSeq 3 I) :
    buf c n (coat χ n x) = coat χ n (buf c n x) :=
  funext fun _ => mul_left_comm ..

variable [Fintype J]

theorem pair_covOp (Z : Op J (Port I)) (k l) :
    toPair (covOp Z) (k, l) = ∑ a, mat Z k a * conj (mat Z (revFreq l) a) := by
  let x := adj Z (unit (revFreq l))
  have hx : ∑ a, x a • unit a = x := by
    rw [sum_unit, Finset.coe_univ]
    exact funext fun i => projOp_mem x trivial
  rw [toPair_apply]
  change Z x k = _
  rw [← hx, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact congrArg _ (mat_adj Z a (revFreq l))

theorem circular {d : Dye J} {Z : Op J (Port I)} (hz : HueOp d Z) (k l) :
    (∑ a, sides (Z (unit a)) k * sides (Z (unit a)) l) =
      toPair (covOp Z) (k, l) + toPair (covOp Z) (l, k) := by
  simp only [pair_covOp, sides_apply, add_mul, mul_add, Finset.sum_add_distrib]
  rw [show (∑ a, Z (unit a) k * Z (unit a) l) = 0 from (hz.row k).sum_mul (hz.row l)]
  simp only [← map_mul, ← map_sum]
  rw [show (∑ a, Z (unit a) (revFreq k) * Z (unit a) (revFreq l)) = 0 from
    (hz.row _).sum_mul (hz.row _), map_zero, add_zero, zero_add]
  rw [add_comm]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ => mul_comm ..)

omit [Fintype J] in
theorem volume {n : ℝ} (hn : 0 < n) :
    n^3 * (noiseWeight n * noiseWeight n) = 1 := by
  rw [noiseWeight, ← Real.rpow_add hn, ← Real.rpow_natCast, ← Real.rpow_add hn]
  norm_num

theorem realSum_cov {n : ℝ} (hn : 0 < n)
    {s : Finset ι} {d : ι → Dye J} {Z : ι → Op J (Port I)}
    (hd : (s : Set ι).Pairwise (fun j j' => Disjoint (d j).labels (d j').labels))
    (hz : ∀ j ∈ s, HueOp (d j) (Z j)) :
    cov n (fun a => realSum s n (fun j => Z j (unit a))) =
      (∑ j ∈ s, toPair (covOp (Z j))) + swapPair (∑ j ∈ s, toPair (covOp (Z j))) := by
  funext ⟨k, l⟩
  rw [Pi.add_apply, swapPair_apply, cov, pairing_def]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, outer_apply, realSum,
    Complex.real_smul, Prod.swap_prod_mk]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  trans ∑ a, ∑ j ∈ s, sides (Z j (unit a)) k * sides (Z j (unit a)) l
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_mul_mul_comm (↑(noiseWeight n) : ℂ), ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, volume hn, Complex.ofReal_one, one_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
    intro j hj he
    rcases (hz i hi).cols.disjoint (hz j hj).cols (hd hi hj (Ne.symm he)) a with h|h
    · rw [h, map_zero, Pi.zero_apply, zero_mul]
    · rw [h, map_zero, Pi.zero_apply, mul_zero]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j hj => circular (hz j hj) k l

theorem full_cov {n : ℝ} (hn : 0 < n) (χ : I → Bool) (c : ℝ)
    {s : Finset ι} {d : ι → Dye J} {f : ι → Parts I J}
    (hd : (s : Set ι).Pairwise (fun j j' => Disjoint (d j).labels (d j').labels))
    (hf : ∀ j ∈ s, Hue (d j) (f j)) :
    let G := ∑ j ∈ s, cop c n (f j)
    cov n (fun a => buf c n (full χ s n f a)) = both χ n (G + swapPair G) := by
  have hz (j) (hj : j ∈ s) : HueOp (d j) (freight c n (f j)) := by
    simp only [HueOp, unit_freight]
    exact ((hf j hj).map vanalyze).map (buf c n)
  dsimp only [cop]
  rw [← realSum_cov hn hd hz, both, LinearMap.comp_apply, cov, cov,
    onSnd_pairing, onFst_pairing]
  simp only [full, buf_coat, realSum_buf, unit_freight]

end

section
variable (χ : I → Bool)

omit [Freq] in
private theorem low_price {n : ℝ} (hn : 2 ≤ n) :
    Bd 1 1 (lpLow (n^2/8) ∘ₗ coat χ n) n := by
  have eq : lpLow (n^2/8) ∘ₗ coat χ n = diagOp (fun k =>
      ↑(lpLowSym (n^2/8) (freq k.1)) * ↑(lacquer χ (brk (freq k.1)/n) k.2)) :=
    LinearMap.ext fun _ => funext fun _ => (mul_assoc ..).symm
  rw [eq]
  have pos : 0 < n := zero_lt_two.trans_le hn
  apply bd_diagOp pos.le
  intro k
  rw [Wt.one_apply, one_mul, mul_one, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (lpLowSym_nonneg ..)]
  by_cases h : lpLowSym (n^2/8) (freq k.1) = 0
  · rw [h, zero_mul]; exact pos.le
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (lpLowSym_le_one ..))
  unfold lacquer
  split
  · rw [Real.norm_of_nonneg (div_pos (brk_pos _) pos).le, div_le_iff₀ pos]
    apply (brk_le_one_add_eucl _).trans
    linarith only [lpLowSym_support (by positivity) h,
      show 2*2 ≤ n*n by gcongr]
  · simpa only [norm_one] using one_le_two.trans hn

theorem low_tail (hw : C ≲ₛ 1) (ho : Ev (1 ≤ C))
    {x : Hy (FSeq 3 I)} (hx : OBall subpow 1 (x - buf C N x) (N^200)⁻¹) :
    OBall subpow 1
      (buf C N (coat χ N x) - lpLow (N^2/8) (coat χ N x))
      (N^60)⁻¹ := by
  have hp : OBd subpow 1 1 (lpLow (N^2/8) ∘ₗ coat χ N) N :=
    ⟨_, (Freq.huge.const_lt 2).mono (fun hn => low_price χ hn.le), .rfl⟩
  refine (((hp.ap hx).neg).congr ?_).trans (by ugrow [Freq.large])
  filter_upwards [ho, oneN, (outer_frame hw ho).low] with _ ho hn low
  rw [LinearMap.comp_apply, map_sub, map_sub, neg_sub, ← buf_coat]
  rw [lpLow_eq (by positivity) ((supported_buf ho hn _).mono ?_)]
  rw [← window_ann]
  exact fun _ h => low _ h.1

variable {ι : Type}

theorem full_tail (hw : C ≲ₛ 1) (ho : Ev (1 ≤ C))
    {s : Hy (Finset ι)} (hs : Nat.cast s.card ≲ₛ 1)
    {f : Family (ι → Parts I NoiseSlot)} (a : Family NoiseSlot)
    (h : ∀ j : Hy ι, Ev (j ∈ s) →
      OBall subpow 1 (vanalyze (f j a) - freight C N (f j) (unit a)) (N^200)⁻¹) :
    OBall subpow 1
      (buf C N (full χ s N f a) - lpLow (N^2/8) (full χ s N f a))
      (N^60)⁻¹ := by
  have h₁ (j : Hy ι) (hj : Ev (j ∈ s)) : OBall subpow 1
      (sides (vanalyze (f j a) - buf C N (vanalyze (f j a)))) (N^200)⁻¹ := by
    have hx := h j hj
    simp only [unit_freight] at hx
    have hy := (hx.reindex (f := revFreq)
      (.of_forall (fun he => Function.Involutive.injective revFreq_twice he))).star
    exact hx.add hy
  have hn : ‖(↑(noiseWeight N) : ℂ)‖ ≲ₛ 1 := by
    simp only [Complex.norm_real, noiseWeight]
    ugrow [Freq.high.pos, Freq.large]
  apply low_tail χ hw ho
  simp only [realSum_buf]
  simp only [realSum, ← smul_sub, ← Finset.sum_sub_distrib, ← map_sub]
  refine (((RBall.hsum_const
    (f := fun j => sides (vanalyze (f j a) - buf C N (vanalyze (f j a)))) h₁).smul hn).congr
    (.of_forall (IsScalarTower.algebraMap_smul ℂ (noiseWeight N) _))).trans ?_
  simpa only [one_mul] using hs.mul (.refl ((N^200)⁻¹))

variable [Fintype I]

theorem full_match [Later] [PairBoundsAPI] [SmoothFastAPI] [TargetAPI]
    {s : Hy (Finset ι)} {d : Family (ι → Dye NoiseSlot)} {f : Family (ι → Parts I NoiseSlot)}
    (hd : Ev ((s : Set ι).Pairwise (fun j j' => Disjoint (d j).labels (d j').labels)))
    (hf : Ev (∀ j ∈ s, Hue (d j) (f j)))
    {q : Hy (Sym I)} {row : Hy (ι → Sym I)} (he : Ev ((∑ j ∈ s, row j) = q))
    (hq : RapidSym 0 q)
    {w : Hy (ι → ℝ)} (hw : (∑ j ∈ s, |w j|) ≲ 1)
    (h : ∀ j : Hy ι, Ev (j ∈ s) → Ships C (f j) (row j) (w j)) :
    Match (page χ N q) (fun a => buf C N (full χ s N f a)) := by
  have h₁ : Debt ((∑ j ∈ s, cop C N (f j)) - target N q) 1 :=
    (Debt.sum (f := fun j => cop C N (f j) - target N (row j)) hw
      (fun j hj => (h j hj).debt)).congr (he.mono fun he => by
        rw [Finset.sum_sub_distrib, ← map_sum, he])
  have h₂ : Debt (cov N (fun a => buf C N (full χ s N f a)) - target N (page χ N q)) 1 := by
    apply (h₁.onPage χ hq).congr
    filter_upwards [hd, hf, Freq.high.pos] with _ hd hf hn
    rw [full_cov hn χ C hd hf]
  exact ⟨h₂.op, by simpa only [mul_one] using h₂.hs⟩

end

section
variable [Fintype I]
variable {f g : Family (Parts I NoiseSlot)} {p q : Hy (Sym I)}

theorem Ships.congr (h : Ships C f p ε) (he : Ev (f = g ∧ p = q)) :
    Ships C g q ε where
  tail s := (h.tail s).congr (he.mono fun he => by rw [he.1])
  debt := h.debt.congr (he.mono fun he => by rw [he.1, he.2])

omit [Fintype I] [Freq] in
theorem freight_zero (c n : ℝ) : freight c n (0 : Parts I J) = 0 := by
  have e : (fun s => vanalyze ((0 : Parts I J) s)) = 0 := funext fun _ => map_zero _
  rw [freight, e, map_zero, LinearMap.comp_zero]

theorem Ships.zero : Ships (I := I) C 0 0 ε where
  tail _ := by
    simp only [freight_zero, LinearMap.zero_apply, Pi.zero_apply, map_zero, sub_self]
    exact .zero
  debt := by
    simp only [cop, covOp, freight_zero, LinearMap.zero_comp, map_zero, sub_self]
    exact .zero

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial
