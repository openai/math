module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass.PlanesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Venue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatOptics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass.Sail
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Short plane rule (V.D6.2)

Derivation of `PlanesAPI`. The steps:

* frozen row calculus;
* freeze actual waves and pairings;
* identify as plane waves;
* assemble across launches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Desk
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise ComplexConjugate
sb_fix_matrix

open EAlg Set

local notation "N" => Freq.N
local notation "α" => noiseWeight N
local notation "ε" => N ^ (-0.5 : ℝ)
local notation "σ" => N ^ (-0.005 : ℝ)

variable [Freq]

/-!
# Frozen row calculus

Towards V.D6.2. We use frequency-test rows to observe the wave in
one launch. Think: evaluating a packet (or its Fourier multiplier)
on a spatial slice. We'll need to read such a row *after* left
quantization, to a specified power accuracy. This keeps the argument
on the dual side even for very many noise coordinates.

Here are the rules:

* `hear`: the (conjugated) row itself.
* `hear_left`: pointwise readout of left quantization, up to
  arbitrary power error.
* `hear_scalar`: for a smooth-scale scalar symbol, leading
  composition when the readout itself has a multiplier. This works
  with a weak slowness hypothesis on the multiplier. We use it for
  propagation and covariance over short displacements.
* `travel`: reading across times using an approximate dual
  propagator.
* `Heard`: means of reading the noise through the state;
  `overlap`: computing correlations from the common-time covariance.

Also, slowness estimates for the oscillatory factor (`modulation`).

Then we apply it all (second part of the file, `Booth` etc.),
to freeze the actual wave and its pairing.
-/

section

/-! ## Summing against an ℓ² test -/

section
variable {I : Hy Type} [Testable I] {s : Family (Finset I)}
  {v : Family (Arr I)} {A B : Hy ℝ}

theorem test_sum {E : Type} [SeminormedAddCommGroup E] {f : Family (I → E)}
    (hv : OBall subpow 1 v 1)
    (h : ∀ i : Family I, Ev (i ∈ s) → ‖f i‖ ≲ₛ A * ‖v i‖) :
    ‖∑ i ∈ s, f i‖ ≲ₛ √s.card * A := by
  have r := GRel.norm_hsum (w := fun i => A * ‖v i‖) (f := f) (s := s) (R := subpow.Bound) h
  simp only [abs_mul, abs_norm, ← Finset.mul_sum] at r
  obtain ⟨m, hb, hm⟩ := hv
  have e : Ev (∑ i ∈ s, ‖v i‖ ≤ √s.card * m) := hb.mono fun hv => by
    simpa using ((Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => 1)
      (fun i => (1 : Wt I) i * ‖v i‖)).trans
        (mul_le_mul_of_nonneg_left (hv.sqrt_le s) (Real.sqrt_nonneg _)))
  have h0 : Ev (0 ≤ ∑ i ∈ s, ‖v i‖) := .of_forall (by intros; positivity)
  vgrow [r, e, hm, h0]

omit [Freq] in
theorem pair_sum {ι : Type} (s : Finset ι) (x y : Arr ι) (hy : Supported s y) :
    pair x y = ∑ i ∈ s, conj (x i) * y i := by
  rw [pair_def, hsum_eq_sum s (by intro i hi; rw [hy i hi, mul_zero])]

theorem box_ball (hs : Ev (Supported (s : Set I) v)) (hc : √s.card * A ≲ₛ B)
    (h : ∀ i : Family I, Ev (i ∈ s) → ‖v i‖ ≲ₛ A) :
    OBall subpow 1 v B := by
  refine RBall.of_dual fun x _ hx => ?_
  simp only [inv_one] at hx
  have e := test_sum (f := fun i => conj (x i) * v i) (s := s) (A := A) (.of_ball hx)
    (fun i hi => by vgrow [h i hi])
  vgrow [e, hc, hs.mono (pair_sum s x v)]

omit [Freq] in
theorem expand {ι : Type} (s : Finset ι) (x : Arr ι) (h : Supported s x) :
    x = ∑ i ∈ s, x i • unit i := by
  rw [← Finset.sum_attach]
  exact h.sum_unit.symm

theorem on_units (hs : Ev (Supported (s : Set I) v)) (hv : OBall subpow 1 v 1)
    (hc : √s.card * A ≲ₛ B)
    (f : Family (Arr I → ℂ))
    (hl : Ev (IsLinearMap ℂ f))
    (h : ∀ i : Family I, Ev (i ∈ s) → ‖f (unit i)‖ ≲ₛ A) :
    ‖f v‖ ≲ₛ B := by
  have r := test_sum (f := fun i => v i • f (unit i)) hv (s := s) (A := A)
    (fun i hi => by vgrow [h i hi])
  have e : Ev (f v = ∑ i ∈ s, v i • f (unit i)) := by
    filter_upwards [hs, hl] with _ hs hf
    let F : Arr I →ₗ[ℂ] ℂ := IsLinearMap.mk' f hf
    calc
      _ = F (∑ i ∈ s, v i • unit i) := congrArg f (expand s v hs)
      _ = _ := by simp only [map_sum, map_smul]; rfl
  vgrow [r, e, hc]

end

theorem via {E : Type} [SeminormedAddCommGroup E] {x y z : Hy E} {A : Hy ℝ}
    (h : ‖x - y‖ ≲ₛ A) (g : ‖y - z‖ ≲ₛ A) : ‖x - z‖ ≲ₛ A :=
  Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..)))
    (Budget.Bound.add h g)

theorem sum_soft {E : Type} [SeminormedAddCommGroup E] {ι : Type}
    {s : Finset ι} {f : Hy (ι → E)} {A : Hy ℝ} (h : ∀ i ∈ s, ‖f i‖ ≲ₛ A) :
    ‖∑ i ∈ s, f i‖ ≲ₛ A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; vgrow []
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    vgrow [h i (by simp), ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

/-! ## Reading -/

/-- State-vector index. -/
abbrev Cord := Λ 3 × SymIx

/-- Readout multiplier. -/
abbrev Head := V 3 → SymIx → ℂ

/-- Conjugated row reading a state on a spatial slice. Includes
the noise normalization. -/
def hear [UIdx] (x : V 3) (p : Head) : Arr Cord :=
  fun (k, i) => conj (α * osc k x * p (freq k) i)

def rack [UIdx] (c : Chart) : Finset Cord :=
  fence c ×ˢ Finset.univ

theorem rack_box [UIdx] (c : Chart) : (rack c : Set Cord) = Wave.box c N := by
  rw [rack, Finset.coe_product, Finset.coe_univ]
  exact hatch_fence _

section
variable {x : Hy (V 3)} {c : Hy Chart} {p : Hy Head}

theorem rack_card [Later] (hc : Chart.Valid c) : √(rack c).card ≲ₛ α⁻¹ := by
  simp only [← Set.ncard_coe_finset, rack_box, ← hatch_fence]
  exact (light_fence hc).rank _

theorem hear_unit [UIdx] (x : V 3) (p : Head) (k : Λ 3) (i : SymIx) :
    pair (hear x p) (unit (k, i)) = α * osc k x * p (freq k) i := by
  simp [hear]

/-- Pair by any finite mode sum carrying the input. -/
theorem hear_sum [UIdx] (s : Finset (Λ 3)) (x : V 3) (p : Head) (v : Arr Cord)
    (hv : Supported ((s : Set (Λ 3)) ×ˢ univ) v) :
    pair (hear x p) v =
      α * ∑ i : SymIx, ∑ k ∈ s, osc k x * p (freq k) i * v (k, i) := by
  rw [pair_sum (s ×ˢ Finset.univ) _ _ (by simpa), Finset.sum_product, Finset.sum_comm]
  simp only [hear, starRingEnd_self_apply, Finset.mul_sum, mul_assoc]

theorem racked [Later] (hc : Chart.Valid c) {z : Hy (Arr Cord)}
    (hs : Ev (Supported (Wave.box c N) z)) {B : Hy ℝ}
    (h : ∀ k : Hy Cord, Ev (k ∈ Wave.box c N) → ‖z k‖ ≲ₛ α * B) :
    OBall subpow 1 z B :=
  box_ball (s := rack c) (by simpa only [rack_box]) (by vgrow [rack_card hc])
    (fun i hi => h i (hi.mono fun hi => by rwa [← rack_box]))

theorem hear_freeze [UIdx] (s : Finset (Λ 3)) (x η : V 3) (p : Head) (v : Arr Cord)
    (hv : Supported ((s : Set (Λ 3)) ×ˢ univ) v) :
    pair (hear x p) v - α * (∑ i : SymIx, p η i * vsynth v x i) =
      α * ∑ i : SymIx, ∑ k ∈ s, osc k x * (p (freq k) i - p η i) * v (k, i) := by
  rw [hear_sum s x p v hv, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [vsynth_apply, synth_sum (a := pr i v) s (fun k hk => hv (k, i) fun he => hk he.1),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [pr_apply]; ring

theorem on_rack [Later] (hc : Chart.Valid c) {v : Hy (Arr Cord)}
    (hs : Ev (Supported (Wave.box c N) v)) (hv : OBall subpow 1 v 1)
    {B : Hy ℝ}
    (f : Hy (Arr Cord → ℂ))
    (hl : Ev (IsLinearMap ℂ f))
    (h : ∀ i : SymIx, ∀ k : Hy (Λ 3), Ev (k ∈ fence c) →
      ‖f (unit (k, i))‖ ≲ₛ α * B) :
    ‖f v‖ ≲ₛ B := by
  refine on_units (s := rack c) (by simpa only [rack_box]) hv
    (A := α * B) (by vgrow [rack_card hc]) f hl ?_
  intro k hk
  obtain ⟨i, hi⟩ := ev_eq_const_finite k.2
  have e : Ev (f (unit k) = f (unit (k.1, i))) := hi.mono fun hi => by rw [← hi]
  vgrow [e, h i k.1 (hk.mono fun hk => (Finset.mem_product.mp hk).1)]

end

/-! ## Reading after quantization -/

section
variable {J : Type} [Fintype J]
  {a : Hy (MSym 3 SymIx J)} {c : Hy Chart} {q : Hy ℝ}

variable [Later] [HardAPI]

theorem at_column (hc : Chart.Valid c) (ha : SymReg q a) (hq : Scale q)
    {k : Hy (Λ 3)} (hk : Ev (k ∈ fence c))
    (i : SymIx) (x : Hy (V 3)) (j : J)
    {B : Hy ℝ} (hB : Tame B) :
    ‖vsynth (op capFreq 0 a (unit (k, i))) x j -
      osc k x * a (x, freq k) j i‖ ≲ₛ B := by
  have hl := Wave.freq_of_ann hc Freq.high (by norm_num : (0 : ℝ) < 100)
    (hk.mono fun hk => mem_fence.mp hk)
  have ht := ha.act_left_mode hq (k := k) (v := Pi.single i 1)
    (by ugrow [hl, Freq.high.scale.cap]) (.const _)
  have mode (k : Λ 3) :
      vanalyze (fun x => osc k x • (Pi.single i 1 : SymIx → ℂ)) = unit (k, i) := by
    funext ⟨l, j⟩
    rw [vanalyze_apply, unit_apply]
    by_cases e : j = i
    · simp [e, analyze_osc, unit_apply]
    · simp [e]
      rw [show (fun _ : V 3 => (0 : ℂ)) = 0 from rfl, map_zero]; rfl
  simp only [act_apply, mode, Matrix.mulVec_single_one] at ht
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) ((ht.norm_sub x).small hB)
  exact .of_forall (norm_le_pi_norm
    (vsynth (op capFreq 0 a (unit (k, i))) x - osc k x • (a (x, freq k)).col i) j)

/-- Read after left quantization, optionally multiplying by
a factor (in application, the lamp). -/
theorem hear_left (hc : Chart.Valid c) (ha : SymReg q a) (hq : Scale q)
    {v : Hy (Arr Cord)} (hs : Ev (Supported (Wave.box c N) v))
    (hv : OBall subpow 1 v 1)
    (x : Hy (V 3)) (j : J) {m : Hy ℝ} (hm : m ≲ₛ 1)
    {B : Hy ℝ} (hB : Tame B) :
    ‖α * (m * vsynth (op capFreq 0 a v) x j) -
      pair (hear x (fun η i => m * a (x, η) j i)) v‖ ≲ₛ B := by
  refine on_rack hc hs hv (fun v =>
    α * (m * vsynth (op capFreq 0 a v) x j) -
    pair (hear x (fun η i => m * a (x, η) j i)) v) ?_ ?_
  · exact .of_forall (by
      intro _
      constructor <;> intros
      · simp only [map_add, pair_add_right, Pi.add_apply]; ring
      · simp only [map_smul, pair_smul_right, Pi.smul_apply, smul_eq_mul]; ring)
  intro i k hk
  simp only [hear_unit]
  have e (α' m y z a : ℂ) :
      α' * (m * y) - α' * z * (m * a) = α' * m * (y - z * a) := by ring
  simp only [e]
  vgrow [hm, at_column hc ha hq hk i x j hB]

end

/-- A sum of entries near one frequency. If each is affordable and
only a subpower-sized frequency neighborhood is visible, so is the sum.
We use it with the hard output cap as finite sum. -/
theorem visible_sum {s : Hy (Finset (Λ 3))} {f : Hy (Λ 3 → ℂ)}
    (k : Hy (Λ 3)) {A : Hy ℝ} (hA : Tame A)
    (hs : ∀ l : Hy (Λ 3), Ev (l ∈ s) → ‖freq l - freq k‖ ≲[poly] 1)
    (hf : ∀ l : Hy (Λ 3), Ev (l ∈ s) → ¬ Tiny ‖f l‖ →
      ‖freq l - freq k‖ ≲ₛ 1 ∧ ‖f l‖ ≲ₛ A) :
    ‖∑ l ∈ s, f l‖ ≲ₛ A := by
  let w : Hy (Λ 3 → ℝ) := fun l => sob (-4) (l - k)
  have hl (l : Hy (Λ 3)) (he : Ev (l ∈ s)) : ‖f l‖ ≲ₛ w l * A := by
    simp only [w, sob_apply, freq_sub]
    have hint : Ev
        (1 ≤ brk (freq l - freq k) ∧
         brk (freq l - freq k) ≤ 1 + (Fintype.card (Fin 3) : ℝ) * ‖freq l - freq k‖) :=
      .of_forall ⟨one_le_brk _, brk_le _⟩
    by_cases hn : Tiny ‖f l‖
    · have ht : Tame (brk (freq l - freq k)) := by constructor <;> vgrow [hs l he, hint]
      exact hn.small ((ht.rpow_posBase (.of_forall (brk_pos _)) _).mul hA)
    · vgrow [hf l he hn, hint]
  have hr := GRel.norm_hsum (w := fun l => w l * A) (f := f) hl
  simp only [w, abs_mul, abs_of_pos (Wt.pos _ _), ← Finset.sum_mul] at hr
  have ht : (∑ l ∈ s, w l) ≲ₛ 1 := by
    refine Budget.Bound.trans (.of_le (b := subpow) (y := radialC 3 (-4)) ?_ ?_) (.const _)
    · exact .of_forall (Finset.sum_nonneg fun l _ => (Wt.pos _ _).le)
    · exact .of_forall (by
        intro _
        have g := sum_sob_le (n := 3) (s := -4) (by norm_num)
          (s.map (Equiv.subRight k).toEmbedding)
        rw [Finset.sum_map] at g
        exact g)
  unfold w at ht
  vgrow [hr, ht]

/-- A weak slowness condition on a readout multiplier. -/
structure Tranquil (p : Hy Head) : Prop where
  size (η : Hy (V 3)) (i : SymIx) : ‖p η i‖ ≲ₛ 1
  slow (η η' : Hy (V 3)) (i : SymIx) : ‖η - η'‖ ≲ₛ 1 → ‖p η i - p η' i‖ ≲ₛ ε

section
variable [HardAPI] [SymbolAPI]
  {p : Hy Head} {A : Hy ℝ}

theorem frozen_test
    {a : Hy (MSym 3 SymIx SymIx)} (h : CompactBand N 1 A a) (hA : Tame A)
    (hp : Tranquil p) (x : Hy (V 3)) {k : Hy (Λ 3)}
    (hk : ‖freq k‖ ≲[poly] 1) (i : SymIx) :
    ‖pair (hear x p) (op capFreq 0 a (unit (k, i))) -
      α * (∑ j : SymIx, p (freq k) j * vsynth (op capFreq 0 a (unit (k, i))) x j)‖
      ≲ₛ α * (ε * A) := by
  have hb := h.band Freq.high.scale .one hA
  let v : Hy (Arr Cord) := op capFreq 0 a (unit (k, i))
  have hv : OBall subpow 1 v A :=
    (hb.op_bd Freq.high.gap hA h.concentrated 0).ap_one (.of_ball (.of_forall (ball_unit ..)))
  let s : Hy (Finset (Λ 3)) := freqBall 3 capFreq
  have hs [UIdx] : Supported ((s : Set (Λ 3)) ×ˢ univ) v :=
    ((box_op capFreq 0 a).out.write _).mono
      (fun _ hz => ⟨mem_freqBall.mpr hz, trivial⟩)
  change ‖pair (hear x p) v - α * (∑ j : SymIx, p (freq k) j * vsynth v x j)‖ ≲ₛ _
  conv_lhs => enter [i]; rw [hear_freeze _ _ _ _ _ hs, norm_mul]
  refine (show ‖(α : ℂ)‖ ≲ₛ α by vgrow []).mul ?_
  refine sum_soft fun j _ => visible_sum k
    ((Freq.tame.rpow_posBase Freq.huge.pos _).mul hA) ?_ ?_
  · intro l hl
    have he := hl.mono mem_freqBall.mp
    vgrow [he, hk, capFreq_tame.1]
  · intro l hl hn
    have hz : ¬ Tiny ‖Micro.mat (op capFreq 0 a) (l, j) (k, i)‖ := by
      intro ht
      change Tiny ‖v (l, j)‖ at ht
      apply hn
      simp only [norm_mul]
      exact ht.mul_left (by
        simp only [norm_osc, one_mul]
        exact Budget.Bound.mono (by vgrow [hp.size (freq l) j, hp.size (freq k) j]) subpow_le_poly)
    have e := (hb.reg.mat_visible .one 0 hz).1
    have hy := hv.coord (l, j)
    simp only [Wt.one_apply, one_mul] at hy
    refine ⟨e, ?_⟩
    simp only [norm_mul, norm_osc, one_mul]
    exact (hp.slow _ _ j e).mul hy

variable [Later]

/-- Reading after a scalar operator. The readout itself may include
a short oscillatory multiplier. -/
theorem hear_scalar {m : Hy (PS 3 → ℂ)}
    (ha : CompactBand N 1 A (fun z => (m z • 1 : Matrix SymIx SymIx ℂ))) (hA : Tame A)
    (hp : Tranquil p) (x : Hy (V 3))
    {c : Hy Chart} (hc : Chart.Valid c)
    {v : Hy (Arr Cord)} (hs : Ev (Supported (Wave.box c N) v))
    (hv : OBall subpow 1 v 1) :
    ‖pair (hear x p) (op capFreq 0 (fun z => m z • 1) v) -
      pair (hear x (fun η i => p η i * m (x, η))) v‖ ≲ₛ ε * A := by
  let a : Hy (MSym 3 SymIx SymIx) := fun z => m z • 1
  let r : Hy (Arr Cord) := hear x (fun η i => p η i * m (x, η))
  refine on_rack hc hs hv (fun v => pair (hear x p) (op capFreq 0 a v) - pair r v) ?_ ?_
  · exact .of_forall (by
      intro _
      constructor <;> intros
      · simp only [map_add, pair_add_right]; ring
      · simp only [map_smul, pair_smul_right, smul_eq_mul]; ring)
  intro i k hk
  have hl := Wave.freq_of_ann hc Freq.high (by norm_num : (0 : ℝ) < 100)
    (hk.mono fun hk => mem_fence.mp hk)
  have h₁ := frozen_test ha hA hp x (k := k) (by vgrow [hl.1.mono subpow_le_poly, Freq.tame.1]) i
  refine via h₁ ?_
  have e [UIdx] : pair r (unit (k, i)) =
      α * ∑ j, p (freq k) j * (osc k x * a (x, freq k) j i) := by
    unfold r
    rw [hear_unit]
    simp [a, Matrix.one_apply]
    ring
  simp only [e, ← mul_sub, norm_mul]
  refine (show ‖(α : ℂ)‖ ≲ₛ α by vgrow []).mul ?_
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine sum_soft fun j _ => ?_
  have hz := at_column hc (a := a) (ha.band Freq.high.scale .one hA).reg .one hk i x j
    ((Freq.tame.rpow_posBase Freq.huge.pos (-0.5)).mul hA)
  vgrow [hp.size (freq k) j, hz]

end

/-! ## Travel with a state -/

/-- Tranquil and box-supported. -/
structure Muted (c : Hy Chart) (p : Hy Head) : Prop extends Tranquil p where
  supp : Ev (∀ η, η ∉ Wave.ann c N 100 → ∀ i, p η i = 0)

variable {c : Hy Chart}

theorem Muted.heard {p : Hy Head} (hp : Muted c p) (x : Hy (V 3)) :
    Ev (Supported (Wave.box c N) (hear x p)) :=
  hp.supp.mono fun h ⟨k, i⟩ hk => by simp [hear, h _ hk]

theorem Muted.ball [Later] {p : Hy Head} (hp : Muted c p)
    (hc : Chart.Valid c) (x : Hy (V 3)) :
    OBall subpow 1 (hear x p) 1 := by
  refine racked hc (hp.heard x) ?_
  intro k _
  obtain ⟨i, hi⟩ := ev_eq_const_finite k.2
  have e : Ev (hear x p k = conj (α * osc k.1 x * p (freq k.1) i)) :=
    hi.mono fun hi => by rw [← hi]; rfl
  vgrow [e, hp.size (freq k.1) i, show Ev (‖osc k.1 x‖ = 1) from .of_forall (norm_osc ..)]

/-- Switching readings on a common state: pay the largest entry
difference on the fence, without the noise normalization. -/
theorem retune [Later] (hc : Chart.Valid c) {v : Hy (Arr Cord)}
    (hs : Ev (Supported (Wave.box c N) v)) (hv : OBall subpow 1 v 1)
    {p q : Hy Head} {x y : Hy (V 3)} {B : Hy ℝ}
    (h : ∀ k : Hy (Λ 3), Ev (k ∈ fence c) → ∀ i : SymIx,
      ‖osc k x * p (freq k) i - osc k y * q (freq k) i‖ ≲ₛ B) :
    ‖pair (hear x p) v - pair (hear y q) v‖ ≲ₛ B := by
  refine on_rack hc hs hv (fun v => pair (hear x p) v - pair (hear y q) v) ?_ ?_
  · exact .of_forall (by
      intro _
      constructor <;> intros
      · simp only [pair_add_right]; ring
      · simp only [pair_smul_right, smul_eq_mul]; ring)
  intro i k hk
  simp only [hear_unit, mul_assoc, ← mul_sub]
  vgrow [h k hk i]

theorem reading_deriv [UIdx] {c : Chart}
    {z z' : ℝ → Arr Cord} (hz : PathDerivOn univ z z')
    (hs : ∀ t, Supported (Wave.box c N) (z t) ∧ Supported (Wave.box c N) (z' t))
    {p q : ℝ → Head}
    (hp : ∀ t η i, HasDerivAt (fun s => p s η i) (-q t η i) t)
    (x : V 3) (t : ℝ) :
    HasDerivAt (fun s => pair (hear x (p s)) (z s))
      (pair (hear x (p t)) (z' t) - pair (hear x (q t)) (z t)) t := by
  simp only [← rack_box] at hs
  simp only [pair_sum (rack c) _ _ (hs _).1, pair_sum (rack c) _ _ (hs _).2,
    ← Finset.sum_sub_distrib]
  refine HasDerivAt.fun_sum fun ⟨k, i⟩ _ => ?_
  simp only [hear, starRingEnd_self_apply]
  have g := ((hp t (freq k) i).const_mul (α * osc k x)).mul
    ((hz (k, i) t trivial).hasDerivAt Filter.univ_mem)
  simp only [mul_neg, neg_mul] at g
  rw [sub_eq_add_neg, add_comm]
  exact g

variable {z : Family (Prompt NoiseSlot)} {F : Hy Wave.Gen}
  {v : Family (Arr NoiseSlot)}

/-- Approximating the generator at a time slice. -/
structure Speed (f : Hy (MSym 3 SymIx SymIx)) (m : Hy (PS 3 → ℂ)) : Prop where
  scalar : CompactBand N 1 N (fun z => (m z • 1 : Matrix SymIx SymIx ℂ))
  toll : OBd subpow 1 1 (op capFreq 0 f - op capFreq 0 (fun z => m z • 1)) 1

theorem Speed.along (hz : Resonant c F z) {t : Hy ℝ}
    (ht : Ev (t ∈ propCap)) {m : Hy (PS 3 → ℂ)} (hm : Speed (F t) m)
    (hv : OBall subpow 1 v 1) :
    OBall subpow 1 (stack' z t v -
      op capFreq 0 (fun z => m z • 1) (stack z t v)) 1 := by
  have e := ((hz.defect ht).ap_one hv).trans
    (show N ^ (-500 : ℝ) ≲ₛ 1 by fgrow [Freq.large, Freq.huge.pos])
  have g := hm.toll.ap_one ((hz.bound t).ap_one hv)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at e g
  simpa only [sub_add_sub_cancel] using e.add g

/-- Slice estimates for travel: `p` is the multiplier,
`q` stands for its **negative** time derivative.
The scalar generator in `Speed` is evaluated at the same
spatial point `x`. -/
structure Cruise (c : Hy Chart) (f : Hy (MSym 3 SymIx SymIx))
    (x : Hy (V 3)) (p q : Hy Head) : Prop where
  muted : Muted c p
  pace : ∃ m : Hy (PS 3 → ℂ), Speed f m ∧ ∀ η : Hy (V 3), ∀ i : SymIx,
    ‖p η i * m (x, η) - q η i‖ ≲ₛ ε * N

theorem rate [Later] [HardAPI] [SymbolAPI]
    (hc : Chart.Valid c) (hz : Resonant c F z) (hv : OBall subpow 1 v 1)
    {t : Hy ℝ} (ht : Ev (t ∈ propCap))
    {p q : Hy Head} {x : Hy (V 3)} (h : Cruise c (F t) x p q) :
    ‖pair (hear x p) (stack' z t v) - pair (hear x q) (stack z t v)‖ ≲ₛ ε * N := by
  obtain ⟨m, hm, he⟩ := h.pace
  have e := (h.muted.ball hc x).pair_one (hm.along hz ht hv)
  simp only [pair_sub_right] at e
  have hs := hz.support.mono fun g => (g t).1.write v
  have hb := (hz.bound t).ap_one hv
  refine via (e.trans (by fgrow [Freq.large, Freq.huge.pos])) (via
    (hear_scalar hm.scalar Freq.tame h.muted.toTranquil x hc hs hb) (retune hc hs hb ?_))
  intro k _ i
  simp only [← mul_sub, norm_mul, norm_osc, one_mul]
  exact he _ i

theorem chordRate {X E : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Hy X} {f : Hy (X → E)} {C : Hy ℝ}
    (hd : Ev (Differentiable ℝ f))
    (h : ∀ t : Hy X, Ev (t ∈ segment ℝ a b) → ‖fderiv ℝ f t‖ ≲ₛ C) :
    ‖f b - f a‖ ≲ₛ C * ‖b - a‖ := by
  obtain ⟨r, hr, -, g⟩ := GRel.uniform (R := subpow.Bound) (· ∈ segment ℝ a b)
    (fun t => ‖fderiv ℝ f t‖) (fun _ => C) h
  have e : Ev (‖f b - f a‖ ≤ (r * |C|) * ‖b - a‖) := by
    filter_upwards [g, hd] with _ g hd
    exact (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le (fun t _ => hd t)
      (fun t ht => (le_abs_self _).trans (g t ht))
      (left_mem_segment ..) (right_mem_segment ..)
  vgrow [hr, e]

theorem mean {a b : Hy ℝ} {f f' : Hy (ℝ → ℂ)}
    (hd : Ev (∀ t, HasDerivAt f (f' t) t))
    {C : Hy ℝ} (h : ∀ t : Hy ℝ, Ev (t ∈ uIcc a b) → ‖f' t‖ ≲ₛ C) :
    ‖f b - f a‖ ≲ₛ C * |b - a| := by
  refine chordRate (hd.mono fun hd t => (hd t).differentiableAt) ?_
  simp only [← norm_deriv_eq_norm_fderiv, segment_eq_uIcc]
  intro t ht
  vgrow [hd.mono fun hd => (hd t).deriv, h t ht]

/-- Read a wave against a dual wave. If its multiplier solves
the frozen transport ODE to an acceptable price, this reading
stays nearly constant over short times. -/
theorem travel [Later] [HardAPI] [SymbolAPI]
    (hc : Chart.Valid c) (hz : Resonant c F z) (hv : OBall subpow 1 v 1)
    {a b : Hy ℝ} {p q : Hy (ℝ → Head)}
    (hp : Ev (∀ t η i, HasDerivAt (fun s => p s η i) (-q t η i) t))
    {x : Hy (V 3)}
    (h : ∀ t : Hy ℝ, Ev (t ∈ uIcc a b) →
      Ev (t ∈ propCap) ∧ Cruise c (F t) x (p t) (q t)) :
    ‖pair (hear x (p b)) (stack z b v) -
      pair (hear x (p a)) (stack z a v)‖ ≲ₛ (ε * N) * |b - a| := by
  refine mean (f := fun t => pair (hear x (p t)) (stack z t v)) ?_
    (f' := fun t => pair (hear x (p t)) (stack' z t v) -
      pair (hear x (q t)) (stack z t v))
    (fun t ht => rate hc hz hv (h t ht).1 (h t ht).2)
  filter_upwards [hz.deriv, hz.support, hp] with _ hd hs hp
  exact reading_deriv (c := c) (hd v)
    (fun t => ⟨(hs t).1.write v, (hs t).2.write v⟩) hp x

/-! ## Reading the noise -/

/-- The conjugated noise row with its weight. -/
def traceRow [UIdx] (r : NoiseSlot → ℂ) : Arr NoiseSlot :=
  fun s => conj (α * r s)

theorem traceRow_pair [UIdx] (r v : Arr NoiseSlot) :
    pair (traceRow r) v = α * ∑ s, r s * v s := by
  rw [pair_sum Finset.univ _ _ (by intro s hs; simp at hs)]
  simp only [traceRow, starRingEnd_self_apply, Finset.mul_sum, mul_assoc]

/-- Readout rule for noise-row symbols. If each entry is obtained
from sending the state in a given noise slot, tests against that
noise row are slice readings of the state. -/
theorem from_send [Later] [HardAPI] (hc : Chart.Valid c)
    (hz : Resonant c F z) {J : Type} [Fintype J]
    {a : Hy (ℝ → MSym 3 SymIx J)} {q : Hy ℝ} {y : Hy (V 4)}
    (ha : SymReg q (a (y 0))) (hq : Scale q)
    {m : Hy ℝ} (hm : m ≲ₛ 1)
    {r : Family (Arr NoiseSlot)} (j : J)
    (h : ∀ s : Family NoiseSlot,
      ‖r s - m * Wave.send capFreq a (z s) y j‖ ≲ₛ N ^ (-500 : ℝ))
    (hv : OBall subpow 1 v 1) :
    ‖pair (traceRow r) v -
      pair (hear (sp y) (fun η i => m * a (y 0) (sp y, η) j i)) (stack z (y 0) v)‖
      ≲ₛ N⁻¹ := by
  refine via ?_ (hear_left hc ha hq
    (hz.support.mono fun g => (g _).1.write v)
    ((hz.bound _).ap_one hv) (sp y) j hm Freq.tame.inv)
  refine on_units (s := Finset.univ)
    (.of_forall (by intro _ i hi; simp at hi)) hv
    (A := α * N ^ (-500 : ℝ)) ?_
    (fun v => pair (traceRow r) v - α *
      (m * vsynth (op capFreq 0 (a (y 0)) (stack z (y 0) v)) (sp y) j)) ?_ ?_
  · simp only [Finset.card_univ, noiseWeight]
    fgrow [noise_card, Freq.huge.pos, Freq.large]
  · exact .of_forall (by
      intro _
      constructor <;> intros
      · simp only [map_add, pair_add_right, Pi.add_apply]; ring
      · simp only [map_smul, pair_smul_right, Pi.smul_apply, smul_eq_mul]; ring)
  intro s _
  simp only [pair_unit_right, traceRow, starRingEnd_self_apply, stack_unit, ← mul_sub, norm_mul]
  specialize h s
  simp only [Wave.send, act_apply] at h
  exact (show ‖(α : ℂ)‖ ≲ₛ α by vgrow []).mul h

/-- A reading rule at a fixed event: the noise normalization is
the same in the trace row and in the reader. -/
structure Heard (c : Hy Chart) (Z : Family (Op NoiseSlot Cord))
    (r : Family (Arr NoiseSlot)) (x : Hy (V 3)) (p : Hy Head) : Prop where
  muted : Muted c p
  test {v : Family (Arr NoiseSlot)} (hv : OBall subpow 1 v 1) :
    ‖pair (traceRow r) v - pair (hear x p) (Z v)‖ ≲ₛ σ

variable {Z : Family (Op NoiseSlot Cord)}
  {r s : Family (Arr NoiseSlot)} {x : Hy (V 3)} {p q : Hy Head}

theorem Heard.proximity (h : Heard c Z r x p) :
    OBall subpow 1 (traceRow r - adj Z (hear x p)) σ := by
  refine RBall.of_dual fun v hf hv => ?_
  simp only [inv_one] at hv
  have e [UIdx] (hf : FinSupp v) :
      pair v (traceRow r - adj Z (hear x p)) =
        conj (pair (traceRow r) v - pair (hear x p) (Z v)) := by
    rw [pair_sub_right, hf.pair_adj, map_sub, conj_pair, conj_pair]
  vgrow [h.test (.of_ball hv), hf.mono e]

theorem Heard.ball [Later] (h : Heard c Z r x p)
    (hc : Chart.Valid c) (hZ : OBd subpow 1 1 Z 1) :
    OBall subpow 1 (traceRow r) 1 := by
  have g := hZ.adj
  simp only [inv_one] at g
  simpa using (h.proximity.trans (by fgrow [Freq.large, Freq.huge.pos])).add
    (g.ap_one (h.muted.ball hc x))

/-- Overlap (covariance) of two noise rows, computed by reading
through the common state. `Z` acts as an approximate square root
(in the sense of `Z ∘ Z*`) of the quantized scalar symbol. -/
theorem overlap [Later] [HardAPI] [SymbolAPI]
    (hc : Chart.Valid c) (hZ : OBd subpow 1 1 Z 1)
    (hr : Heard c Z r x p) (hs : Heard c Z s x q)
    {m : Hy (PS 3 → ℂ)}
    (ha : CompactBand N 1 1 (fun z => (m z • 1 : Matrix SymIx SymIx ℂ)))
    (h : OBd subpow 1 1 (Z ∘ₗ adj Z - op capFreq 0 (fun z => m z • 1)) σ) :
    ‖pair (traceRow r) (traceRow s) -
      pair (hear x (fun η i => p η i * m (x, η))) (hear x q)‖ ≲ₛ σ := by
  refine via (hr.test (hs.ball hc hZ)) ?_
  have hp := hr.muted.ball hc x
  have hq := hs.muted.ball hc x
  have g := hp.pair_one (hZ.ap hs.proximity)
  simp only [map_sub, pair_sub_right, one_mul] at g
  refine via g ?_
  have g := hp.pair_one (h.ap_one hq)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, pair_sub_right, one_mul] at g
  exact via g ((hear_scalar ha .one hr.muted.toTranquil x hc (hs.muted.heard x) hq).trans
    (by fgrow [Freq.large, Freq.huge.pos]))

/-! ## Slow modulation -/

theorem rateNice {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (X → E)} {q A : Hy ℝ}
    (h : Nice subpow q A f) (hq : Ev (q ≠ 0)) (x y : Hy X) :
    ‖f x - f y‖ ≲ₛ A * q * ‖x - y‖ :=
  chordRate ((h.cd hq 1).mono fun h => h.differentiable (by simp))
    (fun t _ => (h.fderiv hq).val t)

theorem half : N⁻¹ ≲ₛ ε := by fgrow [Freq.large, Freq.huge.pos]

theorem half_ne : Ev (ε ≠ 0) := half.nz Freq.tame.inv.nz

/-- A short translation in space and time gives a slow multiplier.
Subtract off its constant phase when estimating frequency derivatives. -/
theorem modulation {h : Hy (V 3 → ℝ)}
    (hh : Nice subpow N⁻¹ N h)
    {d : Hy (V 3)} (hd : ‖d‖ ≲ₛ ε)
    {s : Hy ℝ} (hs : s ≲ₛ ε) :
    Nice subpow ε 1 (fun η => cis (η ⬝ᵥ d + s * h η)) := by
  intro η
  let a : Hy (V 3 → ℝ) := fun z => z ⬝ᵥ d + s * h z
  suffices ha : NiceAt subpow ε 1 (fun z => a z - a η) η by
    have e := ha.jet.comp_left (g := cis)
      (AllJetAt.of_compact (s := {0}) isCompact_singleton
        (fun _ _ => contDiff_cis.contDiffAt) (.of_forall (by simp)))
    have ec : ‖cis (a η)‖ ≲ₛ 1 := by simp only [norm_cis]; exact .rfl
    simpa only [← cis_add, sub_add_cancel, one_mul] using! e.mul (.const ec)
  simp only [a, add_sub_add_comm, ← sub_dotProduct]
  refine NiceAt.add ?_ ?_
  · simp only [dotProduct]
    have hx : NiceAt subpow ε ε⁻¹ (fun z => z - η) η := by
      simp only [NiceAt, add_sub_cancel_left]
      exact ((AllJetAt.id (.const _)).const_smul (.rfl)).mono (by vgrow [])
    refine NiceAt.sum fun i _ =>
      ((hx.apply i).mul ((NiceAt.const hd).apply i)).mono (by vgrow [])
  · refine ((hh η).const_smul hs).center.boost Freq.tame.inv.nz half ?_ ?_
    · simp only [sub_self, norm_zero]; exact .zero
    · vgrow []

theorem tranquil_of_nice {p : Hy Head}
    (h : Nice subpow ε 1 p) : Tranquil p where
  size η i := (h.apply i).val η
  slow η η' i he := (rateNice (h.apply i) half_ne η η').trans (by vgrow [he])

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Hy ℝ}

theorem frequency {q : Hy ℝ} {f : Hy (PS 3 → E)}
    (h : CompactBand N q A f) (x : Hy (V 3)) :
    Nice subpow N⁻¹ A (fun η => f (x, η)) := by
  intro η
  have g : AllJetAt subpow 1 (fun v : V 3 => ((0 : V 3), v)) 0 :=
    .prodMk .zero (.id (.const _))
  simpa only [NiceAt, inv_inv, smul_zero, add_zero] using g.comp_left (h.good x η).jet

theorem spacetime {a : Hy (Wave.Sym E)} (h : Wave.Narrow c N 1 A a)
    (η : Hy (V 3)) :
    Nice subpow 1 A (fun z : ℝ × V 3 => a z.1 (z.2, η)) := by
  intro z
  have i : AllJetAt subpow 1 (fun v : ℝ × V 3 => v) 0 := .id (.const _)
  have g : AllJetAt subpow 1 (fun v : ℝ × V 3 => (v.1, v.2, (0 : V 3))) 0 :=
    i.fst.prodMk (i.snd.prodMk .zero)
  simpa only [NiceAt, inv_one, one_mul, one_smul, smul_zero, add_zero] using!
    g.comp_left ((h.band z.1).good z.2 η).jet

end

end

/-!
# Wave freezing at an event

Towards V.D6.2. We work in a `Booth` (analysis of one launch)
and freeze the waves to read them across short lags.

* Actual rows: jets of emitted wave at shift, emitted mass at event.
* Model: read the event-time state with `pick` or `pay`.
* Key estimates `heard`, `paid`: actual agrees with model, through
  a power error in row tests. `covariance`: analogous estimate on a
  wave-wave pairing, with model computed from the spectrum.

To travel through time we use a multiplier `probe` propagating by
the principal phase, spatial point frozen. Over this short trip,
the phase may have large variation but its frequency gradients are
small. Thus the dual propagation estimates above apply.

Identifying these models as plane waves is a separate step.
-/

open scoped Matrix

section

/-! ## Fixed event and launch -/

/-- Data for short plane observations at a fixed event `x`. -/
structure Station [UIdx] where
  c : Chart
  d : Core
  p : Face
  bs : Backstage NoiseSlot
  u : Seed
  x : V 4

/-- Data including a fixed launch label. -/
structure Booth [UIdx] extends Station where
  j : ℤ

namespace Booth

section
variable [UIdx] (r : Booth)

def y := r.c.coords r.j r.x
def t := r.y 0
def Y (b : V 4) := r.c.coords r.j (shift N r.x b)
def Live := r.y ∈ r.c.zone 0.105

def row (b : V 4) (i : JetIx) : Arr NoiseSlot :=
  fun ω => r.bs.slot N r.c r.u r.j (shift N r.x b) ω i

def levy (i : SymIx) : Arr NoiseSlot :=
  fun ω => r.bs.phrase r.c .mass r.u r.j ω r.x i

def z := r.bs.state r.u r.j
def Z := stack r.z r.t

def bulb := lamp r.c r.y
def wage := budget r.c r.d r.p r.j
def fee := Wave.fee r.c N r.wage
def ham := Wave.phase r.c N r.d.g r.j
def lead := Wave.beam r.c N r.d r.j r.d.g
def S := song r.c N r.d.g r.d.launch r.j r.t

/-- Linearized coordinate displacement. -/
def step (b : V 4) :=
  r.c.rho r.y • r.c.step ((r.c.J r.y)ᵀ *ᵥ (N⁻¹ • b))

/-- Spatial phase plus time travel phase; propagates at frozen speed. -/
def phase (b : V 4) (s : ℝ) (η : V 3) : ℝ :=
  η ⬝ᵥ sp (r.step b) + (s - r.t - (r.step b) 0) * r.ham r.t (sp r.y, η)

def probe (b : V 4) (i : JetIx) (s : ℝ) : Head :=
  fun η a => cis (r.phase b s η) * (r.bulb * r.lead r.t (sp r.y, η) i a)

def pick (b : V 4) (i : JetIx) := r.probe b i r.t

def pay (i : SymIx) : Head :=
  fun η a => r.bulb * r.fee r.t (sp r.y, η) i a

def read := Wave.enter r.c r.j r.u.1

variable [Wave.Data]
def frame := Wave.make r.c N r.d r.j r.wage
def gen := r.frame.F r.read
def jets := r.frame.J r.read

end

structure Valid [Wave.Data] (r : Family Booth) (δ : ℝ) : Prop where
  day : Day r.c r.d
  hx : Ev (r.x ≠ 0)
  live : Ev r.Live
  smooth : Face.Smooth r.p
  singer : Singer r.c N r.d.g r.d.launch
  ready : Wave.Ready r.c N r.d r.wage
  audition : Audition r.c r.d r.j r.wage r.frame δ r.u r.bs
  boost : Boost δ r.u.1

end Booth

/-! ## Short geometry -/

variable {b : Hy (V 4)}

local notation "τ" => N ^ (-0.999 : ℝ)

theorem small : τ ≺ₛ 1 := by fgrow [Freq.large, Freq.huge.pos]

theorem offset (hb : Short b) : ‖N⁻¹ • b‖ ≲ₛ τ := by
  unfold Short at hb
  vgrow [hb, Freq.huge.pos]

theorem stays {x : Hy (V 4)} (hx : Ev (x ≠ 0)) (hb : Short b) :
    ‖shift N x b - x‖ ≺ₛ rad x := by
  simp only [shift, div_eq_mul_inv, mul_smul, add_sub_cancel_left]
  vgrow [small, offset hb, Pay.rad_same (b := subpow) x, hx]

theorem lamp_nice [Later] {c : Hy Chart} (hc : Chart.Valid c) :
    Nice subpow 1 1 (lamp c) := by
  have h : Nice sharp 1 1 (lamp c ∘ stretch c.D⁻¹) := by
    intro z
    apply NiceAt.one_iff.mpr
    refine ((hc.cut_jet lamp_width z).mul (hc.damp_jet z)).mono ?_
    simp only [one_mul]
    exact .of_le (.of_forall (Chart.damp_pos ..).le) (.of_forall (Chart.damp_le_one ..))
  refine ((h.mono_budget sharp_le).stretch hc.dSub.1).congr ?_
  exact hc.dPos.mono fun hd => funext fun x => by
    rw [Function.comp_apply, Function.comp_apply, inv_stretch_stretch hd.ne']

omit [Freq] in
theorem width : Chart.Width 0.105 0.108 := by constructor <;> norm_num

omit [Freq] in
theorem toCap {t : ℝ} (ht : |t| ≤ 1/9) : t ∈ propCap :=
  ⟨by rw [neg_div]; exact (abs_le.mp ht).1, (abs_le.mp ht).2⟩

theorem space {x : Hy (V 4)} {A : Hy ℝ} (hx : ‖x‖ ≲ₛ A) :
    ‖sp x‖ ≲ₛ A :=
  Pay.map (x := x) (spCLM 3) hx

namespace Booth.Valid

variable [Wave.Data] {r : Family Booth} {δ : ℝ} (h : Valid r δ)
include h

theorem valid : Chart.Valid r.c := h.day.valid

theorem resonant : Resonant r.c r.gen r.z := h.audition.resonant

theorem live_one : Ev (r.y ∈ r.c.zone 1) := by
  filter_upwards [h.live, h.valid.works] with _ hy hw
  exact hw.zone_mono (by norm_num : (0.105 : ℝ) ≤ 1) hy

theorem cap : Ev (r.t ∈ propCap) :=
  h.live.mono fun hy => toCap (hy.1.trans (by norm_num))

theorem interval : Ev (r.t ∈ Chart.interval) :=
  h.cap.mono fun ht => cap_sub ht

variable [Later]

theorem songBand [TransportAPI] : CompactBand N 1 1 r.S :=
  (h.singer.compact _ h.interval).slice

theorem cap' (hb : Short b) : Ev (r.Y b 0 ∈ propCap) := by
  have he := h.valid.stays_phys width sharp_le h.live (stays h.hx hb)
  exact he.mono fun hy => toCap (hy.1.trans (by norm_num))

theorem taylor (hb : Short b) :
    ‖r.Y b - r.y‖ ≲ₛ τ ∧ ‖r.Y b - r.y - r.step b‖ ≲ₛ τ ^ 2 := by
  simp only [Y, y, step, shift, div_eq_mul_inv, mul_smul]
  have g := offset hb
  obtain ⟨h₁, h₂⟩ := h.valid.taylor_coords width sharp_le h.live
    (v := N⁻¹ • b) (by vgrow [g, small])
  exact ⟨h₁.trans g, h₂.trans (g.pow _)⟩

theorem gap (hb : Short b) : r.Y b 0 - r.t ≲ₛ τ := by
  change (r.Y b - r.y) 0 ≲ₛ _
  vgrow [(h.taylor hb).1]

theorem step_size (hb : Short b) : ‖r.step b‖ ≲ₛ τ := by
  conv_lhs => enter [i]; rw [← sub_sub_self (r.Y b - r.y) (r.step b)]
  vgrow [h.taylor hb, small]

theorem timeSlip {s : Hy ℝ} (hb : Short b)
    (hs : Ev (s ∈ uIcc r.t (r.Y b 0))) : s - r.t ≲ₛ τ := by
  vgrow [h.gap hb, hs.mono abs_sub_left_of_mem_uIcc]

theorem light (z : Hy (V 4)) : lamp r.c z ≲ₛ 1 := by
  vgrow [(lamp_nice h.valid).val z]

theorem bulb_size : r.bulb ≲ₛ 1 := h.light _

theorem bulb_change (hb : Short b) : lamp r.c (r.Y b) - r.bulb ≲ₛ τ := by
  unfold bulb
  vgrow [rateNice (lamp_nice h.valid) ev_one_ne (r.Y b) r.y, (h.taylor hb).1]

/-! ## Generator and synthesis symbols -/

variable [Wave.API]

theorem law : Wave.Law r.c N r.d r.j r.wage r.frame := h.ready.law r.j

theorem left : Wave.Left r.c N subpow r.ham (r.frame.F 0) :=
  (h.law.base sharp_le le_rfl).1

theorem bright :
    Wave.Bright r.c N subpow (Wave.plane r.c N r.d r.j r.d.g) (r.frame.J 0) :=
  (h.law.base sharp_le le_rfl).2

theorem response :
    Wave.Response r.c N (knee N) (radius N δ) r.read r.frame :=
  h.law.response h.audition.fine

theorem pace : Wave.Narrow r.c N 1 N r.ham :=
  let g := h.left.ham
  ⟨g.per, g.supp, fun t => (g.band t).mono (by vgrow [h.valid.dSub])⟩

theorem leading : Wave.Narrow r.c N 1 1 r.lead :=
  let L : Matrix JetIx SymIx ℝ →ₗ[ℝ] Matrix JetIx SymIx ℂ := {
    toFun := Wave.oscillate
    map_add' := by intros; ext; simp [Wave.oscillate, mul_add]
    map_smul' := by intros; ext; simp [Wave.oscillate]; ring
  }
  h.bright.prin.toNarrow.mapSym L.toContinuousLinearMap

theorem feeBand : Wave.Narrow r.c N 1 1 r.fee :=
  (h.law.fee subpow sharp_le le_rfl).toNarrow

theorem lead_size (η : Hy (V 3)) (i : JetIx) (a : SymIx) :
    ‖r.lead r.t (sp r.y, η) i a‖ ≲ₛ 1 := by
  exact Pay.map (Matrix.entryLinearMap ℝ ℂ i a).toContinuousLinearMap
    ((h.leading.band r.t).good (sp r.y) η).val

theorem speed [SymbolAPI] (t : Hy ℝ) :
    Speed (r.gen t) (fun z => -(Complex.I * r.ham t z)) := by
  constructor
  · exact (h.pace.band t).slice.map ((-(Complex.I • Complex.ofRealCLM)).smulRight 1)
  have low := (h.left.lower.toNarrow.via_knee.band t).slice.mono h.valid.dSub.1
  have change := (h.response.ΔF.band t).slice.mono
    (show N * radius N δ ≲ₛ 1 by vgrow [h.audition.fine.small])
  simp only [← map_sub]
  have toll : CompactBand N (knee N) 1
      (r.gen t - (fun z => -(Complex.I * r.ham t z) • 1)) :=
    (change.add low).congr (.of_forall (by
      intro _
      funext z
      simp only [gen, Pi.add_apply, Pi.sub_apply, neg_smul]
      abel))
  exact (toll.band Freq.high.scale knee_high.scale .one).op_bd knee_gap .one toll.concentrated 0

theorem follow (hb : Short b) (η : Hy (V 3)) (i : JetIx) (a : SymIx) :
    ‖r.jets (r.Y b 0) (sp (r.Y b), η) i a - r.lead r.t (sp r.y, η) i a‖ ≲ₛ τ := by
  suffices ‖r.jets (r.Y b 0) (sp (r.Y b), η) - r.lead r.t (sp r.y, η)‖ ≲ₛ τ from
    Pay.map (Matrix.entryLinearMap ℝ ℂ i a).toContinuousLinearMap this
  have g : N⁻¹ ≲ₛ τ := by fgrow [Freq.large, Freq.huge.pos]
  refine via (((h.response.ΔJ.band (r.Y b 0)).good (sp (r.Y b)) η).val.trans
    (h.audition.fine.small.trans g)) ?_
  refine via (((h.bright.lower.band (r.Y b 0)).good (sp (r.Y b)) η).val.trans g) ?_
  refine (rateNice (spacetime h.leading η) ev_one_ne
    (r.Y b 0, sp (r.Y b)) (r.t, sp r.y)).trans ?_
  simp only [one_mul, Prod.mk_sub_mk, ← sp_sub]
  vgrow [h.gap hb, space (h.taylor hb).1]

/-! ## Short-time propagation -/

variable {s : Hy ℝ}

theorem probeNice (hb : Short b) (i : JetIx) (hs : Ev (s ∈ uIcc r.t (r.Y b 0))) :
    Nice subpow ε 1 (r.probe b i s) := by
  have hm : τ ≲ₛ ε := by fgrow [Freq.large, Freq.huge.pos]
  have m : Nice subpow ε 1 (fun η => cis (r.phase b s η)) :=
    modulation (frequency (h.pace.band r.t).slice (sp r.y))
      ((space (h.step_size hb)).trans hm)
      (by vgrow [hm, h.timeSlip hb hs, h.step_size hb])
  have hl := (frequency (h.leading.band r.t).slice (sp r.y)).mono_freq Freq.tame.inv.nz half
  have g : Nice subpow ε 1 (fun _ : V 3 => (r.bulb : ℂ)) :=
    .const (by vgrow [h.bulb_size])
  exact .pi fun a =>
    (m.mul (g.mul (hl.map (Matrix.entryLinearMap ℝ ℂ i a).toContinuousLinearMap))).mono
      (by vgrow [])

theorem pickNice (hb : Short b) (i : JetIx) : Nice subpow ε 1 (r.pick b i) :=
  h.probeNice hb i (.of_forall left_mem_uIcc)

theorem muted (hb : Short b) (i : JetIx) (hs : Ev (s ∈ uIcc r.t (r.Y b 0))) :
    Muted r.c (r.probe b i s) := by
  refine ⟨tranquil_of_nice (h.probeNice hb i hs), ?_⟩
  filter_upwards [h.leading.supp] with _ hl η hn a
  have e : r.lead r.t (sp r.y, η) = 0 := by
    by_contra hu
    exact hn (Wave.ann_mono (by norm_num) (by norm_num) (hl _ _ hu))
  simp [probe, e]

end Booth.Valid

section
variable [UIdx] (r : Booth) (b : V 4) (i : JetIx)

/-- Negative time derivative of the probe. -/
def Booth.fall (s : ℝ) : Head :=
  fun η a => r.probe b i s η a * -(Complex.I * r.ham r.t (sp r.y, η))

theorem probeDeriv (s : ℝ) (η : V 3) (a : SymIx) :
    HasDerivAt (fun t => r.probe b i t η a) (-r.fall b i s η a) s := by
  have g : HasDerivAt (fun t => r.phase b t η) (r.ham r.t (sp r.y, η)) s := by
    rw [← one_mul (r.ham _ _)]
    exact ((((hasDerivAt_id' s).sub_const _).sub_const _).mul_const _).const_add _
  have e := ((hasDerivAt_cis _).scomp s g).mul_const
    (r.bulb * r.lead r.t (sp r.y, η) i a)
  apply e.congr_deriv
  simp only [Booth.fall, Booth.probe, Complex.real_smul]
  ring

end

namespace Booth.Valid

variable [Wave.Data] {r : Family Booth} {δ : ℝ} (h : Valid r δ) [Later] [Wave.API]
include h

theorem cruise [SymbolAPI] (hb : Short b) (i : JetIx)
    {s : Hy ℝ} (hs : Ev (s ∈ uIcc r.t (r.Y b 0))) :
    Cruise r.c (r.gen s) (sp r.y) (r.probe b i s) (r.fall b i s) := by
  have hm := h.muted hb i hs
  refine ⟨hm, _, h.speed s, ?_⟩
  intro η a
  have e := rateNice (spacetime h.pace η) ev_one_ne
    (s, sp r.y) (r.t, sp r.y)
  simp only [Prod.mk_sub_mk, sub_self] at e
  simp only [fall, ← mul_sub, ← neg_sub', ← Complex.ofReal_sub]
  vgrow [hm.size η a, e, h.timeSlip hb hs, Freq.large, Freq.huge.pos]

variable {v : Family (Arr NoiseSlot)}

/-- Travel from the nearby slice back to the center slice. -/
theorem returnTrip [HardAPI] [SymbolAPI] (hb : Short b) (i : JetIx)
    (hv : OBall subpow 1 v 1) :
    ‖pair (hear (sp r.y) (r.probe b i (r.Y b 0))) (stack r.z (r.Y b 0) v) -
      pair (hear (sp r.y) (r.pick b i)) (r.Z v)‖ ≲ₛ σ := by
  refine (travel h.valid h.resonant hv (.of_forall (probeDeriv r b i))
    (fun s hs => ⟨?_, h.cruise hb i hs⟩)).trans ?_
  · filter_upwards [h.cap, h.cap' hb, hs] with _ ht hu hs
    exact ordConnected_Icc.uIcc_subset ht hu hs
  · vgrow [h.gap hb, Freq.large, Freq.huge.pos]

/-! ## Freezing the displaced readout -/

/-- The phase at arrival pays for spatial displacement. -/
theorem phase_match (hb : Short b) {k : Hy (Λ 3)} (hk : Ev (k ∈ fence r.c)) :
    ‖osc k (sp (r.Y b)) - osc k (sp r.y) * cis (r.phase b (r.Y b 0) (freq k))‖ ≲ₛ σ := by
  simp only [osc, ← cis_add]
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_cis_sub_le ..))) ?_
  simp only [phase, ← sub_sub, ← dotProduct_sub, ← sp_sub]
  have g := ((h.pace.band r.t).good (sp r.y) (freq k)).val
  have hl := Wave.freq_of_ann h.valid Freq.high (by norm_num : (0 : ℝ) < 100)
    (hk.mono fun hk => mem_fence.mp hk)
  have e := (h.taylor hb).2
  simp only [t, ← Pi.sub_apply] at g ⊢
  have hd : freq k ⬝ᵥ sp (r.Y b - r.y - r.step b) ≲ₛ N * τ ^ 2 :=
    sum_bound fun i _ => by vgrow [hl, space e]
  vgrow [g, hd, e, Freq.large, Freq.huge.pos]

variable [HardAPI]

/-- Freeze the wave observation at short lag, via the state at the event. -/
theorem heard [SymbolAPI] (hb : Short b) (i : JetIx) :
    Heard r.c r.Z (r.row b i) (sp r.y) (r.pick b i) := by
  refine ⟨h.muted hb i (.of_forall left_mem_uIcc), ?_⟩
  intro v hv
  have hm := h.light (r.Y b)
  refine via ((from_send h.valid h.resonant (a := r.jets) (y := r.Y b)
    ((h.response.J.band _).slice.band Freq.high.scale knee_high.scale .one).reg
    knee_high.scale hm i ?_ hv).trans (by fgrow [Freq.large, Freq.huge.pos]))
    (via ?_ (h.returnTrip hb i hv))
  · intro ω
    have e := h.audition.slot (shift N r.x b) ω
    simp only [Wave.see] at e
    refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) e
    exact .of_forall (by
      intro _
      rw [row, ← Complex.real_smul, ← Pi.smul_apply, ← Pi.sub_apply]
      exact norm_le_pi_norm _ i)
  · refine retune h.valid (h.resonant.support.mono fun g => (g _).1.write v)
      ((h.resonant.bound _).ap_one hv) ?_
    intro k hk a
    have e (o o' p j j' : ℂ) (m m' : ℝ) :
        o * (m * j) - o' * (p * (m' * j')) =
          o * (m * (j - j') + ((m - m' : ℝ) : ℂ) * j') + (o - o' * p) * (m' * j') := by
      rw [Complex.ofReal_sub]
      ring
    simp only [probe, e]
    have ho : Ev (‖osc k (sp (r.Y b))‖ = 1) := .of_forall (norm_osc ..)
    vgrow [ho, hm, h.follow hb (freq k) i a, h.phase_match hb hk, h.bulb_size,
      h.bulb_change hb, h.lead_size (freq k) i a, Freq.large, Freq.huge.pos]

/-- Read the emitted mass from the same state. -/
theorem paid (hv : OBall subpow 1 v 1) (i : SymIx) :
    ‖pair (traceRow (r.levy i)) v -
      pair (hear (sp r.y) (r.pay i)) (r.Z v)‖ ≲ₛ σ := by
  refine (from_send h.valid h.resonant (a := r.fee) (y := r.y)
    ((h.feeBand.band _).slice.band Freq.high.scale .one .one).reg
    .one h.bulb_size i ?_ hv).trans (by fgrow [Freq.large, Freq.huge.pos])
  intro ω
  refine Budget.Bound.trans (.of_ev_eq ?_) (.zero)
  filter_upwards [h.audition.mass] with _ hm
  rw [levy, Backstage.phrase, hm, solo_apply, ← Complex.real_smul]
  simp only [fee, z, bulb, y, Pi.smul_apply, sub_self, norm_zero]

/-- Compute a wave-wave pairing by reading with a multiplier
weighted by the scalar spectrum. -/
theorem covariance [TransportAPI] [SymbolAPI] (hb : Short b) (i k : JetIx) :
    ‖pair (traceRow (r.row b i)) (traceRow (r.row 0 k)) -
      pair (hear (sp r.y) (fun η a => r.pick b i η a * r.S (sp r.y, η)))
        (hear (sp r.y) (r.pick 0 k))‖ ≲ₛ σ := by
  refine overlap h.valid (h.resonant.bound _) (h.heard hb i) (h.heard short_zero k)
    (m := fun z => (r.S z : ℂ)) (h.songBand.map (Complex.ofRealCLM.smulRight 1)) ?_
  exact h.audition.shadow.boost h.boost h.cap

end Booth.Valid

end

/-!
# Identification of the plane model

We turn the frozen models into the physical
plane descriptions, including identification of

* frequency from linearizing the chart coordinates,
* mass term on each model wave,
* unpaired model (`train`, with ℓ¹ control),
* pairing with the plane benchmark (sampling a smooth
  symbol on frequency lattice versus integrating).
-/

variable {b : Hy (V 4)}

/-! ## Identification as tones -/

theorem byEntry {ι : Type} [Fintype ι] {x : Hy (ι → ℂ)} {A : Hy ℝ}
    (h : ∀ i, ‖x i‖ ≲ₛ A) : ‖x‖ ≲ₛ A :=
  (AllJetAt.pi (p := fun _ : ℝ => x) (x := 0) (fun i => .const (h i))).val

def Station.tax [UIdx] (r : Station) := force r.d (sun r.c r.d) r.p r.x

namespace Booth

section
variable [UIdx] (r : Booth)

def stamp := Wave.stamp r.c N r.y
def tone := chartTone r.c (r.d.g r.x) (r.d.block r.x) r.y

def voice (η : V 3) (a : SymIx) : Tone :=
  (r.tone (N⁻¹ • η) (true, a)).scale (r.bulb * r.stamp η)

theorem voice_k (η : V 3) (a : SymIx) :
    (r.voice η a).k = chartFreq r.c (r.d.g r.x) r.y (N⁻¹ • η) := rfl

/-- Finite-index conditions for the exact tone identifications. -/
structure Tuned : Prop where
  live : r.Live
  works : r.c.Works
  pos : 0 < N

variable {r} (h : r.Tuned)
include h

theorem Tuned.phys : r.c.phys r.j r.y = r.x := h.works.phys_coords ..

theorem Tuned.root (η : V 3) :
    r.c.J r.y *ᵥ tx (-r.c.root r.d.g r.j r.y η) η =
      Bichar.wav (EAlg.mat (r.d.g r.x)) (r.c.B⁻¹ • η) := by
  rw [Chart.J_mulVec, Chart.root, h.phys, Bichar.wav]
  congr 1
  ring

/-- The phase of a stamped mode is precisely at the physical tone frequency. -/
theorem Tuned.phasing (b : V 4) (η : V 3) (hs : r.stamp η ≠ 0) :
    r.phase b r.t η = chartFreq r.c (r.d.g r.x) r.y (N⁻¹ • η) ⬝ᵥ b := by
  have he : r.ham r.t (sp r.y, η) = r.c.D * r.c.root r.d.g r.j r.y η := by
    have hm := (Wave.stamp_mem h.works hs).2
    have g := (Wave.phase_germ r.d.g r.j r.t (z := (sp r.y, η)) hm).eq_of_nhds
    exact g.trans (h.works.ham_eq _ _ (h.works.zone_mono (by norm_num) h.live) η)
  rw [chartFreq, smul_comm r.c.B⁻¹, Bichar.wav_smul _ _ (inv_nonneg.mpr h.pos.le),
    ← h.root, phase, he]
  have g (v : V 4) (a : ℝ) : tx a η ⬝ᵥ v = a * v 0 + η ⬝ᵥ sp v := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [tx_zero, tx_succ]
    rfl
  rw [sub_self, smul_dotProduct, smul_dotProduct, ← dotProduct_smul, dotProduct_comm (_ *ᵥ _),
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm (_ *ᵥ _), g,
    step, Chart.step, sp_smul, sp_tx, dotProduct_smul, Pi.smul_apply, tx_zero]
  simp only [smul_eq_mul]
  have hd := h.works.dLarge
  field_simp
  ring

theorem Tuned.zone : tx r.t (sp r.y) ∈ r.c.zone 1 := by
  rw [t, tx_sp]
  exact h.works.zone_mono (by norm_num) h.live

theorem Tuned.synthesis (η : V 3) (i : JetIx) (a : SymIx) :
    r.lead r.t (sp r.y, η) i a =
      r.stamp η * (r.tone (N⁻¹ • η) (true, a)).jet i := by
  have e := Wave.beam_zone (p := N) (d := r.d) (j := r.j) (g := r.d.g)
    (z := (sp r.y, η)) h.works h.zone a
  simp only [t, tx_sp, h.phys, Wave.oscJet, map_smul _ (Wave.stamp _ _ _ _), Jets.plane_smul] at e
  rw [← Complex.real_smul]
  exact congrFun e i

theorem Tuned.pick_voice (b : V 4) (i : JetIx) (η : V 3) (a : SymIx) :
    r.pick b i η a = (r.voice η a).atShift b i := by
  rw [pick, probe, h.synthesis, Tone.atShift, voice_k, voice, Tone.jet_scale,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hs : r.stamp η = 0
  · simp [hs]
  · rw [h.phasing b η hs]
    ring

theorem Tuned.pay_voice (i : SymIx) (η : V 3) (a : SymIx) :
    r.pay i η a = (r.voice η a).bill r.tax i := by
  rw [pay, fee, Wave.fee_zone (z := (sp r.y, η)) h.works h.zone, Tone.bill, voice_k]
  simp only [t, tx_sp, wage, budget, launch, h.phys,
    Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_sum]
  simp only [voice, Tone.scale, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc]
  rfl

end

namespace Valid

variable [Wave.Data] {r : Family Booth} {δ : ℝ} (h : Valid r δ)
include h

theorem tuned : Ev r.Tuned := by
  filter_upwards [h.live, h.valid.works, Freq.huge.pos] with _ hl hw hn
  exact ⟨hl, hw, hn⟩

variable [Later]

/-- Hard frequency even for muted tones. -/
theorem voice_hard {k : Hy (Λ 3)} (hk : Ev (k ∈ fence r.c)) (a : Hy SymIx) :
    ‖(r.voice (freq k) a).k‖ ≐ₛ 1 := by
  have hl := Wave.freq_of_ann h.valid Freq.high (by norm_num : (0 : ℝ) < 100)
    (hk.mono fun hk => mem_fence.mp hk)
  simp only [voice_k, chartFreq_wav]
  refine freq_size h.day.background sharp_le h.hx ?_
  have g := h.valid.bSize
  have e := h.valid.rho_bound h.live_one
  vgrow [hl, Freq.huge.pos, g.1.mono sharp_le, g.2.mono sharp_le, e.1.mono sharp_le, e.2.mono sharp_le]

theorem voice_size [Wave.API] (η : Hy (V 3)) (a : Hy SymIx) :
    ‖(r.voice η a).amp‖ ≲ₛ 1 := by
  refine byEntry fun i => ?_
  have hl := (h.pickNice short_zero (.val, i)).val η
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) hl
  filter_upwards [h.tuned] with _ g
  have e := norm_le_pi_norm (r.pick 0 (.val, i) η) a
  rw [g.pick_voice, Tone.atShift_zero] at e
  change ‖1 * (r.voice η a).amp i‖ ≤ _ at e
  rwa [one_mul] at e

end Valid
end Booth

/-! ## Single-wave model in a noise direction -/

/-- Add the conjugate branch. -/
def both : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ _ + (starL' ℝ).toContinuousLinearMap

omit [Freq] in
theorem both_apply (z : ℂ) : both z = z + conj z := rfl

omit [Freq] in
theorem both_real (z : ℂ) : both z = ((2 * z.re : ℝ) : ℂ) := by
  simp [both_apply, Complex.add_conj]

namespace Booth

section
variable [UIdx] (r : Booth) (v : Arr NoiseSlot)

/-- One branch (including amplitude). -/
def mode (w : Cord) : Tone :=
  (r.voice (freq w.1) w.2).scale (α * osc w.1 (sp r.y) * r.Z v w)

/-- Short plane model at the launch in noise direction `v`. -/
def train : Train where
  ι := Cord × Bool
  inhabitedIndex := inferInstance
  s := rack r.c ×ˢ Finset.univ
  tone w := if w.2 then r.mode v w.1 else (r.mode v w.1).adj

theorem cars {E : Type} [AddCommMonoid E] (f : Tone → E) :
    (r.train v).sum f = ∑ w ∈ rack r.c, (f (r.mode v w) + f (r.mode v w).adj) := by
  simp [Train.sum, train, Finset.sum_product]

theorem car_read {I : Type} (f : Tone → I → ℂ) (i : I)
    (hs : Supported (Wave.box r.c N) (r.Z v))
    (hf : ∀ (t : Tone) z, f (t.scale z) = z • f t)
    (hadj : ∀ t : Tone, f t.adj = star (f t))
    {p : Head} (hp : ∀ η a, p η a = f (r.voice η a) i) :
    (r.train v).sum f i = both (pair (hear (sp r.y) p) (r.Z v)) := by
  rw [cars, Finset.sum_apply, pair_sum (rack r.c) _ _ (by rwa [rack_box]), map_sum]
  refine Finset.sum_congr rfl fun ⟨k, a⟩ _ => ?_
  simp only [Pi.add_apply, hadj, Pi.star_apply, Complex.star_def, mode, hf,
    Pi.smul_apply, smul_eq_mul, ← both_apply, hear, hp, starRingEnd_self_apply]
  rw [mul_right_comm _ (r.Z v _)]

theorem bill_scale (t : Tone) (z : ℂ) :
    (t.scale z).bill r.tax = z • t.bill r.tax := by
  simp only [Tone.bill, Tone.scale, Matrix.mulVec_smul]

theorem bill_adj (he : ∀ k, r.tax (-k) = r.tax k) (t : Tone) :
    t.adj.bill r.tax = star (t.bill r.tax) := by
  ext i
  simp [Tone.bill, Tone.adj, he, Matrix.mulVec, dotProduct]

end

namespace Valid

variable [Wave.Data] {r : Family Booth} {δ : ℝ} (h : Valid r δ) [Later] [Wave.API]
  {v : Family (Arr NoiseSlot)} (hv : OBall subpow 1 v 1)

include h hv

theorem hard : Train.Hard (r.train v) where
  size := by
    have e : ‖∑ w ∈ rack r.c, ‖(r.mode v w).amp‖‖ ≲ₛ √(rack r.c).card * α := by
      have g : OBall subpow 1 (r.Z v) 1 := (h.resonant.bound _).ap_one hv
      refine test_sum g fun w _ => ?_
      simp only [mode, Tone.scale, norm_smul, norm_mul, norm_osc]
      vgrow [h.voice_size (freq w.1) w.2]
    simp only [cars, Tone.adj, norm_star, Finset.sum_add_distrib]
    vgrow [e, rack_card h.valid]
  freq := by
    intro w hw
    change Hy (Cord × Bool) at w
    have g := h.voice_hard
      (k := w.1.1) (hw.mono fun hw => (Finset.mem_product.mp (Finset.mem_product.mp hw).1).1)
      w.1.2
    have e [UIdx] : ‖((r.train v).tone w).k‖ = ‖(r.voice (freq w.1.1) w.1.2).k‖ := by
      simp only [train]
      split <;> simp [Tone.adj, mode, Tone.scale]
    simpa only [e]

variable [HardAPI]

theorem model_shift [SymbolAPI] (hb : Short b) (i : JetIx) :
    ‖both (pair (traceRow (r.row b i)) v) -
      (r.train v).sum (Tone.atShift b) i‖ ≲ₛ σ := by
  refine Budget.Bound.trans (.of_ev_eq ?_) (Pay.map both ((h.heard hb i).test hv))
  filter_upwards [h.tuned, h.resonant.support] with _ g hs
  rw [map_sub, car_read _ _ _ _ ((hs r.t).1.write v)
    (fun t => Tone.atShift_scale t b) (fun t => t.atShift_adj b) (g.pick_voice b i)]

theorem model_levy (i : SymIx) :
    ‖both (pair (traceRow (r.levy i)) v) -
      (r.train v).sum (Tone.bill r.tax) i‖ ≲ₛ σ := by
  refine Budget.Bound.trans (.of_ev_eq ?_) (Pay.map both (h.paid hv i))
  filter_upwards [h.tuned, h.smooth.even, h.resonant.support] with _ g he hs
  have hf : ∀ k, r.tax (-k) = r.tax k := force_even _ _ _ _ (he _)
  rw [map_sub, car_read _ _ _ _ ((hs r.t).1.write v)
    (bill_scale r) (bill_adj r hf) (g.pay_voice i)]

end Valid
end Booth

/-! ## Paired model -/

open MeasureTheory

namespace Booth

section
variable [UIdx] (r : Booth) (b : V 4) (k : JetIx)

/-- Integrand from the chart benchmark. Here the variable
is unit-scale spatial frequency. -/
def integrand (ζ : V 3) : Jets ℂ :=
  spectrum r.c r.d.g r.d.launch r.j r.t (sp r.y, ζ) •
    ∑ a : Mark, star ((r.tone ζ a).jet k) • (r.tone ζ a).atShift b

/-- This launch's contribution to the chart benchmark. -/
def bench := lampWeight r.c r.y • ∫ ζ, r.integrand b k ζ

/-- Lattice summand; variable at actual frequency. -/
def piece (η : V 3) : Jets ℂ :=
  fun i => r.S (sp r.y, η) • ∑ a : SymIx,
    both (conj (r.pick 0 k η a) * r.pick b i η a)

theorem lattice (i : JetIx)
    (hq : Supported (Wave.box r.c N) (hear (sp r.y) (r.pick 0 k))) :
    both (pair (hear (sp r.y) (fun η a => r.pick b i η a * r.S (sp r.y, η)))
          (hear (sp r.y) (r.pick 0 k))) =
      ((α ^ 2) • ∑ l ∈ fence r.c, r.piece b k (freq l)) i := by
  rw [pair_sum (rack r.c) _ _ (by rwa [rack_box]), rack, Finset.sum_product]
  simp only [map_sum, Pi.smul_apply, Finset.sum_apply, piece, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, ← map_smul]
  congr 1
  have e : osc l (sp r.y) * conj (osc l (sp r.y)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_osc]; norm_num
  conv_rhs => rw [← one_mul (_ • _), ← e]
  simp only [hear, starRingEnd_self_apply]
  simp only [map_mul, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_pow]
  ring

/-- Sum both root signs. -/
theorem signs (i : JetIx) (ζ : V 3) :
    ∑ a : SymIx, both (conj ((r.tone ζ (true, a)).jet k) *
      (r.tone ζ (true, a)).atShift b i) =
      (∑ m : Mark, star ((r.tone ζ m).jet k) • (r.tone ζ m).atShift b) i := by
  have e (a : SymIx) : r.tone ζ (false, a) = (r.tone ζ (true, a)).adj :=
    flip_asTone_adj _ _ (true, a)
  rw [Fintype.sum_prod_type_right, Finset.sum_apply]
  simp [both_apply, e, Tone.jet_adj, Tone.atShift_adj]

def clear := ∀ η, r.S (sp r.y, η) ≠ 0 →
  r.stamp η = 1 ∧ η ∈ Wave.ann r.c N 100

theorem in_ann (hc : r.clear) {η : V 3} (h : r.piece b k η ≠ 0) :
    η ∈ Wave.ann r.c N 100 :=
  (hc η fun e => h (funext fun _ => by simp [piece, e])).2

variable {r}

theorem match_piece (h : r.Tuned) (hc : r.clear) (η : V 3) :
    r.piece b k η = (r.bulb ^ 2) • r.integrand b k (N⁻¹ • η) := by
  funext i
  simp only [piece, integrand, Pi.smul_apply, ← signs]
  change _ = _ • r.S (sp r.y, η) • _
  rw [smul_comm]
  by_cases e : r.S (sp r.y, η) = 0
  · rw [e, zero_smul, zero_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, h.pick_voice, h.pick_voice, Tone.atShift_zero]
  congr 1
  simp only [voice, (hc η e).1, Complex.ofReal_one, mul_one, Tone.atShift_scale, Tone.jet_scale,
    Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_pow]
  ring

theorem area (h : r.Tuned) (hc : r.clear) :
    (α ^ 2) • ((2 * Real.pi) ^ 3)⁻¹ • (∫ η, r.piece b k η) = r.bench b k := by
  simp only [match_piece b k h hc, bench, integral_smul]
  rw [Measure.integral_comp_smul_of_nonneg volume (r.integrand b k) N⁻¹
      (hR := inv_nonneg.mpr h.pos.le),
    show Module.finrank ℝ (V 3) = 3 by simp [V]]
  simp only [inv_pow, inv_inv, smul_smul]
  congr 1
  have e : α ^ 2 = (N ^ 3)⁻¹ := by
    rw [noiseWeight, ← Real.rpow_mul_natCast h.pos.le,
      show (-1.5 : ℝ) * ((2:ℕ) : ℝ) = -((3:ℕ) : ℝ) by norm_num,
      Real.rpow_neg h.pos.le, Real.rpow_natCast]
  rw [lampWeight, bulb, e]
  have hp := h.pos
  field_simp

end

namespace Valid

variable [Wave.Data] {r : Family Booth} {δ : ℝ} (h : Valid r δ) [Later] [TransportAPI]
include h

theorem cleared : Ev r.clear := by
  refine ev_forall.mpr fun η => ev_imp.mpr fun hn => ?_
  have g := (h.singer.supp (j := r.j) (z := (sp r.y, η)) h.interval
    (hn.mono fun hn => subset_tsupport _ hn)).2
  have m := h.valid.age_le_mid (in_interval_small h.interval)
  have e := Wave.ann_of_mid h.valid Freq.high (ξ := η) (by norm_num : (0 : ℝ) < 1/2)
    ⟨g.1.mono m, g.2.mono m⟩
  filter_upwards [e, h.live, h.valid.works] with _ he hl hw
  exact ⟨Wave.stamp_one hw (hw.zone_mono (by norm_num) hl) he,
    Wave.ann_mono (by norm_num) (by norm_num) he⟩

variable [Wave.API]

theorem smooth_piece (hb : Short b) (k : JetIx) :
    Nice subpow ε 1 (r.piece b k) := by
  have hs := (frequency h.songBand (sp r.y)).mono_freq Freq.tame.inv.nz half
  refine .pi fun i => (hs.smul (Nice.sum (A := 1) fun a _ => ?_)).mono (by vgrow [])
  have hi := (h.pickNice hb i).apply a
  have hk := ((h.pickNice short_zero k).apply a).map (starL' ℝ).toContinuousLinearMap
  exact ((hk.mul hi).map both).mono (by vgrow [])

theorem sampling (hb : Short b) (k : JetIx) :
    ‖(α ^ 2) • ∑ l ∈ fence r.c, r.piece b k (freq l) - r.bench b k‖ ≲ₛ σ := by
  have tiny := freqSample (by fgrow [Freq.large, Freq.huge.pos]) .rfl
    (fun x => (h.smooth_piece hb k x).jet) (fun η hn => by
      have g := Wave.freq_of_ann h.valid Freq.high (by norm_num : (0 : ℝ) < 100)
        ((h.cleared.and hn).mono fun h => in_ann _ b k h.1 h.2)
      exact (g.1.mono subpow_le_poly).trans Freq.tame.1)
  have size : ‖α ^ 2‖ ≲ₛ σ := by
    simp only [noiseWeight]; fgrow [Freq.large, Freq.huge.pos]
  refine Budget.Bound.trans (.of_ev_eq ?_)
    ((size.mul (tiny.small .one)).trans (by vgrow []))
  filter_upwards [h.tuned, h.cleared] with _ g hc
  rw [tsum_eq_sum (s := fence r.c), ← area b k g hc, ← smul_sub, norm_smul]
  exact fun l hl => by_contra fun hn => hl (mem_fence.mpr (in_ann _ b k hc hn))

/-- Shifted pairing agrees with the plane wave benchmark, per launch. -/
theorem comparison [SymbolAPI] [HardAPI] (hb : Short b) (k i : JetIx) :
    ‖both (pair (traceRow (r.row b i)) (traceRow (r.row 0 k))) -
      r.bench b k i‖ ≲ₛ σ := by
  have hc := Pay.map both (h.covariance hb i k)
  simp only [map_sub] at hc
  refine via hc (.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (h.sampling hb k))
  filter_upwards [(h.heard short_zero k).muted.heard (sp r.y)] with _ hs
  rw [lattice _ b k i hs, ← Pi.sub_apply]
  exact norm_le_pi_norm _ _

end Valid
end Booth

/-! ## Assemble the launches -/

namespace Station

section

variable [UIdx] (r : Station)

abbrev booth (j : ℤ) : Booth := ⟨r, j⟩
def wave := (r.bs.toTroupe N r.c).wave r.u
def mass := (r.bs.toTroupe N r.c).mass r.u

/-- The live window, taken at the event. It also suffices for reading
the waves at the displaced event. -/
def window := by
  classical
  exact (r.c.rowsAt r.x).filter (fun j => (r.booth j).Live)

variable {r}

theorem mem {j : ℤ} : j ∈ r.window ↔ j ∈ r.c.rowsAt r.x ∧ (r.booth j).Live :=
  by classical exact Finset.mem_filter

theorem subset : r.window ⊆ r.c.rowsAt r.x := fun _ hj => (mem.mp hj).1

theorem inside (hc : r.c.Works) {j : ℤ} (hj : (r.booth j).Live) : j ∈ r.window :=
  mem.mpr ⟨hc.mem_rowsAt.mpr (hc.zone_mono (by norm_num) hj), hj⟩

theorem off (hc : r.c.Works) {j : ℤ} (hj : j ∉ r.window) :
    lamp r.c (r.booth j).y = 0 := by
  have g : (r.booth j).y ∉ r.c.zone (1/10) :=
    fun he => hj (inside hc (hc.zone_mono (by norm_num) he))
  rw [lamp, hc.cut_zero lamp_width g, zero_mul]

theorem bench_eq (hc : r.c.Works) (k : JetIx) (b : V 4) :
    chartBenchmark r.c r.d (spectrum r.c r.d.g r.d.launch) r.x k b =
      ∑ j ∈ r.window, (r.booth j).bench b k := by
  rw [Finset.sum_subset subset]
  · rfl
  intro j _ hj
  rw [Booth.bench, lampWeight, off hc hj]
  simp

/-- Window condition for exact reading from the complex rows. -/
structure Open (r : Station) (b : V 4) : Prop where
  works : r.c.Works
  pos : 0 < N
  covers (j : ℤ) : (r.booth j).Y b ∈ r.c.zone (1/10) → j ∈ r.window

variable {b : V 4}

theorem Open.signal (h : r.Open b) (i : JetIx) (ω : NoiseSlot) :
    scaledJ N (r.wave ω) (shift N r.x b) i =
      α * (2 * (∑ j ∈ r.window, (r.booth j).row b i ω).re) := by
  rw [wave, Backstage.scaledJ_wave _ h.pos.ne' h.works _ ω
    (Finset.subset_union_right (s₁ := r.window)),
    ← Finset.sum_subset Finset.subset_union_left,
    Pi.smul_apply, twiceRe_apply, Finset.sum_apply]
  · rfl
  intro j _ hj
  rw [r.bs.slot_off N h.works _ (mt (h.covers j) hj)]
  rfl

theorem Open.bill (h : r.Open 0) (i : SymIx) (ω : NoiseSlot) :
    N * (r.mass ω r.x) i = α * (2 * (∑ j ∈ r.window, (r.booth j).levy i ω).re) := by
  rw [mass, Troupe.mass, Backstage.field_eq _ _ h.works _ _ _ le_rfl,
    ← Finset.sum_subset subset,
    Pi.smul_apply, twiceRe_apply, Finset.sum_apply, smul_eq_mul, ← mul_assoc,
    mul_div_cancel₀ _ h.pos.ne']
  · rfl
  intro j _ hj
  rw [Backstage.phrase, solo_apply, show lamp r.c (r.c.coords j r.x) = 0 from off h.works hj, zero_smul]

def test (v : NoiseSlot → ℝ) : Arr NoiseSlot := fun ω => v ω

theorem mix (r : Station) (v : NoiseSlot → ℝ) (p : ℤ → Arr NoiseSlot) :
    ((∑ ω, v ω * (α * (2 * (∑ j ∈ r.window, p j ω).re)) : ℝ) : ℂ) =
      ∑ j ∈ r.window, both (pair (traceRow (p j)) (test v)) := by
  simp only [Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [traceRow_pair, both_real, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [test, Complex.re_mul_ofReal, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sj (r : Station) (v : NoiseSlot → ℝ) (y : V 4) :
    scaledJ N (combo r.wave v) y = ∑ ω, v ω • scaledJ N (r.wave ω) y := by
  let L : Tensor →ₗ[ℝ] Jets ℝ := N •
    (LinearMap.comp
      { toFun := Jets.scale N⁻¹
        map_add' := Jets.scale_add _
        map_smul' := Jets.scale_smul _ }
      ((LinearMap.proj y).comp (jPhysL ℝ)))
  change L _ = _
  rw [combo, map_sum]
  simp only [map_smul]
  rfl

theorem Open.wave_eq (h : r.Open b) (v : NoiseSlot → ℝ) (i : JetIx) :
    injectVec ℂ (N • jetS N (combo r.wave v) (shift N r.x b)) i =
      ∑ j ∈ r.window, both (pair (traceRow ((r.booth j).row b i)) (test v)) := by
  change ((scaledJ N (combo r.wave v) _ i : ℝ) : ℂ) = _
  rw [sj, Finset.sum_apply]
  simp only [Pi.smul_apply, h.signal]
  exact mix ..

theorem Open.mass_eq (h : r.Open 0) (v : NoiseSlot → ℝ) (i : SymIx) :
    injectVec ℂ (N • combo r.mass v r.x) i =
      ∑ j ∈ r.window, both (pair (traceRow ((r.booth j).levy i)) (test v)) := by
  change ((N * combo r.mass v r.x i : ℝ) : ℂ) = _
  rw [combo, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm N, h.bill]
  exact mix ..

theorem rr (p q : Arr NoiseSlot) :
    pair (traceRow p) (traceRow q) = (α ^ 2 : ℝ) * ∑ ω, p ω * conj (q ω) := by
  rw [traceRow_pair]
  simp only [traceRow, Finset.mul_sum, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun _ _ => by ring

def duet (r : Station) (k : JetIx) (b : V 4) :=
  injectVec ℂ (∑ ω, sample N r.wave r.x k ω •
    (N • jetS N (r.wave ω) (shift N r.x b)))

theorem Open.duet_eq (h : r.Open b) (h0 : r.Open 0)
    {P n : ℕ} (he : r.bs.Exact P n) (ha : Backstage.Apart P r.window)
    (k i : JetIx) :
    r.duet k b i =
      ∑ j ∈ r.window, both (pair (traceRow ((r.booth j).row b i))
        (traceRow ((r.booth j).row 0 k))) := by
  have E (ω) : sample N r.wave r.x k ω = scaledJ N (r.wave ω) (shift N r.x 0) k := by
    rw [shift, smul_zero, add_zero]
    rfl
  have H (b : V 4) (i : JetIx) (j : ℤ) :
      Hue (r.bs.dye j) ((r.booth j).row b i) := (he.hue_slot ..).eval i
  change (↑((∑ ω, sample N r.wave r.x k ω • scaledJ N (r.wave ω) _) i) : ℂ) = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (sample ..)]
  simp only [E, h0.signal, h.signal]
  rw [Backstage.circular _ (he.separates ha) (H b i) (H 0 k), Complex.ofReal_sum]
  simp only [rr, both_real, Complex.re_ofReal_mul, mul_assoc]

/-- Concatenate the local wave models, only across the event window. -/
def model (r : Station) (v : NoiseSlot → ℝ) : Train where
  ι := Σ j : ℤ, ((r.booth j).train (test v)).ι
  inhabitedIndex := (((r.booth 0).train (test v)).inhabitedIndex).map (Sigma.mk 0)
  s := r.window.sigma (fun j => ((r.booth j).train (test v)).s)
  tone w := ((r.booth w.1).train (test v)).tone w.2

theorem models (r : Station) (v : NoiseSlot → ℝ) {E : Type*} [AddCommMonoid E]
    (f : Tone → E) :
    (r.model v).sum f = ∑ j ∈ r.window, ((r.booth j).train (test v)).sum f := by
  simp only [Train.sum, model, Finset.sum_sigma]

end

variable [Wave.Data]

structure Valid (r : Family Station) (P : Hy ℕ) (δ : ℝ) : Prop where
  hx : Ev (r.x ≠ 0)
  span : Ev (4 * r.c.span < (P : ℤ))
  day : Day r.c r.d
  smooth : Face.Smooth r.p
  scene : Scene r.c r.d (budget r.c r.d r.p) P δ r.bs
  small : Troupe.Small δ r.u
  boost : Boost δ r.u.1

namespace Valid

variable {r : Family Station} {P : Hy ℕ} {δ : ℝ} (h : Valid r P δ)
include h

theorem valid : Chart.Valid r.c := h.day.valid

theorem boothValid (j : Hy ℤ) (hj : Ev (j ∈ r.window)) :
    Booth.Valid (r.booth j) δ :=
  ⟨h.day, h.hx, hj.mono (fun h => (mem.mp h).2), h.smooth,
    h.scene.singer, h.scene.ready j, h.scene.audition h.small j, h.boost⟩

variable [Later]

theorem opens (hb : Short b) : Ev (r.Open b) := by
  have stay : ‖r.x - shift N r.x b‖ ≺ₛ rad (shift N r.x b) := by
    conv_lhs => enter [i]; rw [norm_sub_rev]
    vgrow [stays h.hx hb, Pay.rad_same_of_near (stays h.hx hb)]
  have w : Chart.Width (1/10) 0.105 := by constructor <;> norm_num
  have g : Ev (∀ j, (r.booth j).Y b ∈ r.c.zone (1/10) → (r.booth j).Live) :=
    ev_forall.mpr fun j => ev_imp.mpr fun hj => h.valid.stays_phys w sharp_le hj stay
  filter_upwards [g, h.valid.works, Freq.huge.pos] with _ g hc hn
  exact ⟨hc, hn, fun j hj => inside hc (g j hj)⟩

theorem apart : Ev (Backstage.Apart P r.window) := by
  filter_upwards [apart_rows h.valid h.span] with _ g i hi j hj
  exact g r.x (subset hi) (subset hj)

theorem few : Nat.cast r.window.card ≲ₛ 1 :=
  .trans (.of_le (.of_forall (Nat.cast_nonneg _)) (.of_forall
    (Nat.cast_le.mpr (Finset.card_le_card subset)))) (h.valid.rows_sub r.x)

local notation "ν" => N ^ (-0.004 : ℝ)

theorem cost {z : Hy ℂ} {f : Hy (ℤ → ℂ)}
    (hf : ∀ j : Hy ℤ, Ev (j ∈ r.window) → ‖f j‖ ≲ₛ σ)
    (he : Ev (z = ∑ j ∈ r.window, f j)) : ‖z‖ ≲ₛ ν := by
  vgrow [he, GRel.norm_hsum_const hf, h.few, Freq.large, Freq.huge.pos]

variable [Wave.API]

section
variable {v : Family (NoiseSlot → ℝ)} (hv : Test v)
include hv

theorem hard : Train.Hard (r.model v) := by
  have hv' : OBall subpow 1 (test v) 1 := hv
  constructor
  · simp only [models]
    refine (.trans (GRel.hsum_const (r := 1) (fun j hj =>
      ((h.boothValid j hj).hard hv').size)) (by vgrow [h.few]))
  · intro w hw
    exact ((h.boothValid w.1 (hw.mono fun hw => (Finset.mem_sigma.mp hw).1)).hard hv').freq
      w.2 (hw.mono fun hw => (Finset.mem_sigma.mp hw).2)

variable [HardAPI]

theorem shifts [SymbolAPI] : Train.Models (r.model v) r.x (combo r.wave v) ν := by
  intro b hb
  refine byEntry fun i => h.cost (f := fun j =>
    both (pair (traceRow ((r.booth j).row b i)) (test v)) -
      ((r.booth j).train (test v)).sum (Tone.atShift b) i)
    (fun j hj => (h.boothValid j hj).model_shift (v := test v) hv hb i) ?_
  filter_upwards [h.opens hb] with _ g
  rw [Pi.sub_apply, g.wave_eq, models, Finset.sum_apply, Finset.sum_sub_distrib]

theorem levy :
    ‖injectVec ℂ (N • combo r.mass v r.x) - (r.model v).sum (Tone.bill r.tax)‖ ≲ₛ ν := by
  refine byEntry fun i => h.cost (f := fun j =>
    both (pair (traceRow ((r.booth j).levy i)) (test v)) -
      ((r.booth j).train (test v)).sum (Tone.bill r.tax) i)
    (fun j hj => (h.boothValid j hj).model_levy (v := test v) hv i) ?_
  filter_upwards [h.opens short_zero] with _ g
  rw [Pi.sub_apply, g.mass_eq, models, Finset.sum_apply, Finset.sum_sub_distrib]

end

variable [HardAPI] [SymbolAPI] [TransportAPI] [BrightTheory]

theorem pairRule (k : JetIx) (hb : Short b) :
    ‖r.duet k b - benchmark r.d (sun r.c r.d) r.x k b‖ ≲ₛ ν := by
  obtain ⟨n, hn⟩ := h.scene.exact
  refine byEntry fun i => h.cost (f := fun j =>
    both (pair (traceRow ((r.booth j).row b i)) (traceRow ((r.booth j).row 0 k))) -
      (r.booth j).bench b k i)
    (fun j hj => (h.boothValid j hj).comparison hb k i) ?_
  filter_upwards [h.opens hb, h.opens short_zero, hn, h.apart, BrightTheory.bench h.day] with
    _ g g0 he ha hbench
  rw [Pi.sub_apply, g.duet_eq g0 he ha, hbench, bench_eq g.works, Finset.sum_apply,
    Finset.sum_sub_distrib]

end Valid
end Station

end Desk
end

section

open Ultra Micro Render Desk

public theorem planes [Wave.Data] [Wave.API] [TransportAPI] [SymbolAPI] [HardAPI] [BrightTheory] :
    PlanesAPI where
  rule := by
    intro _ _ c d op P δ bs u hp hd hop hscene hu hb
    let here : Family (V 4 → Station) := fun x => ⟨c, d, op.face d, bs, u, x⟩
    have valid (x : Hy (V 4)) (hx : Ev (x ≠ 0)) : Station.Valid (here x) P δ :=
      ⟨hx, hp, hd, hop.smooth hd.background, hscene, hu, hb⟩
    constructor
    · intro x hx v hv
      have h := valid x hx
      exact ⟨_, h.hard hv, h.shifts hv, h.levy hv⟩
    · intro x hx k b hshort
      exact (valid x hx).pairRule k hshort

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Mass.planes

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass
