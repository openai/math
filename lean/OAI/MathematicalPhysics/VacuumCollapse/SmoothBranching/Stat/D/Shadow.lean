module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Sound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Tilt

/-!
# Horizontal covariance

We work with the raw (unscaled) slice covariance. We distinguish

* actual covariance `cloud` of the Picard iterates
* exact prediction `forecast` obtained by a linear evolution from launch,
  not involving Picard depth.

Both are algorithms at the gate. They will be very close in operator
norm on the time cap.

* At the base, or on a smooth input, we have a two-term Weyl estimate
  for the prediction by Egorov, giving `Glaze`. At base we also have
  finer bounds on the first correction.
* On a rough input, we use Duhamel for the actual covariance. No
  new Egorov argument is needed. Important cancellation with the
  base covariance uses the shell calculus including its pulse
  estimates, i.e. keeping track of the cost of spatial derivatives
  of the rough perturbation.

Here we prove the ShadowKit part of the launch estimates.

## Calculus in a shell

We use a gate adapted to the chart, inside the (much larger) universal
hard cutoff. Throughout the covariance calculation we can thus move
between operator norms and normalized Hilbert-Schmidt/diagonal norms
without power losses. We give the Taylor rules we need at this gate,
transferring from hard cutoff versions.

Particular care is given to a first-order rule for rough symbols where
the cost of the spatial gradients is particularly good (possibly
measured only in L²). This is needed to see the cancellation in the
evolution of the horizontal covariance before applying Duhamel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

section

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Set
open scoped Matrix

variable [Freq] {I J K : Type}

local notation "N" => Freq.N
local notation "a₀" => noiseWeight N
local notation "κ" => knee N

/-- Bulk at our main gate. -/
abbrev Price (c : Hy Chart) := @Bulk I J _ subpow (fence c)

/-- Gated quantization. -/
abbrev playOp [UIdx] [Fintype I] (c : Chart) :=
  gop (I := I) (J := J) capFreq (fence c)

/-- Inner-frequency symbol, in a shell safely inside the gate. -/
structure Shell {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Hy Chart) (q A : Hy ℝ) (a : Hy (PS 3 → E)) : Prop where
  valid : Chart.Valid c
  gap : Gap N q
  tame : Tame A
  compact : CompactBand N q A a
  inner ⦃z : Hy (PS 3)⦄ : Ev (a z ≠ 0) → Ev (z.2 ∈ Wave.ann c N 8)

variable {c : Hy Chart} {q A B : Hy ℝ}

/-! ## The hard cutoff

A deliberately extravagant gate, used to turn entrywise Tiny bounds
into operator or kernel bounds.
-/

def rafters [UIdx] := freqBall 3 capFreq

theorem hatch_rafters [UIdx] (I : Type) : hatch rafters I = portBox capFreq :=
  Set.ext fun _ => ⟨fun h => mem_freqBall.mp h.1, fun h => ⟨mem_freqBall.mpr h, trivial⟩⟩

theorem crate_op [UIdx] [Fintype I] (r : ℝ) (a : MSym 3 I J) :
    Crate rafters (op capFreq r a) := by
  simpa only [Crate, hatch_rafters] using box_op capFreq r a

theorem light_rafters : LightGate poly rafters :=
  .of_freq fun _ hk => .trans (.of_le (.of_forall (norm_nonneg _)) (hk.mono mem_freqBall.mp))
    (capFreq_tame.1.trans Freq.tame.2)

theorem card_rafters : ↑rafters.card ≲[poly] 1 := by
  ugrow [light_rafters.size, Venue.tame_noise.2]

private theorem dust_supported {s : Hy (Finset I)} {x : Hy (Arr I)}
    (hs : ↑s.card ≲[poly] 1)
    (hx : Ev (Supported (s : Set I) x)) (ht : ∀ i : Hy I, Tiny ‖x i‖) :
    Dust x := by
  have g : Dust (∑ i ∈ s, x i • unit i) := by
    refine Dust.hsum_poly hs fun i _ => Dust.of_ball ?_ (ht i)
    exact .of_forall fun [_] => by simpa using (ball_unit 1 i).smul (x i)
  refine g.congr (hx.mono fun hx => ?_)
  rw [← Finset.sum_attach]
  exact hx.sum_unit

section
variable [Fintype I] [Fintype J] {T : Hy (FOp 3 I J)}

theorem dust_vec (h : Ev (Crate rafters T))
    (ht : ∀ (j : Hy (Λ 3 × J)) (i : Hy (Λ 3 × I)), Tiny ‖mat T j i‖) :
    Dust (vecOp T) := by
  refine dust_supported (s := (rafters ×ˢ Finset.univ) ×ˢ (rafters ×ˢ Finset.univ)) ?_ ?_ ?_
  · simp only [Finset.card_product, Nat.cast_mul]
    ugrow [card_rafters]
  · exact h.mono fun h => by
      simp only [Finset.coe_product, Finset.coe_univ]
      exact h.vecOp
  · simp only [vecOp_apply]
    exact fun z => ht _ _

theorem dust_rafters (h : Ev (Crate rafters T))
    (ht : ∀ (j : Hy (Λ 3 × J)) (i : Hy (Λ 3 × I)), Tiny ‖mat T j i‖) :
    DustOp T :=
  (dust_vec h ht).bd_one (h.mono fun g =>
    (g.boxed (finite_hatch ..) (finite_hatch ..)).byRows_all 1)

theorem dust_kernel (h : Ev (Crate rafters T)) (ht : DustOp T) (x y : Hy (V 3)) :
    Tiny ‖glimpse N x y T‖ := by
  obtain ⟨r, hbd, hr⟩ := ht
  have g : Bulk poly rafters .op T r := ⟨h, r, hbd, .rfl⟩
  apply tiny_iff_little.mpr
  ugrow [g.kernel light_rafters x y, hr]

end

theorem fence_rafters [Later] (hc : Chart.Valid c) : Ev (fence c ⊆ rafters) := by
  refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ?_
  have ha := (Wave.freq_of_ann hc Freq.high (a := 100) (by norm_num)
    (hk.mono fun h => mem_fence.mp h)).1
  have hb : ‖freq k‖ ≺ₛ capFreq := by ugrow [ha, Freq.high.scale.cap]
  filter_upwards [hb.strict.lt, capFreq_pos] with _ h hp
  rw [abs_norm, abs_of_pos hp] at h
  exact mem_freqBall.mpr h.le

theorem Bulk.widen {S S' : Hy (Finset (Λ 3))} {b : Budget} {e : Load}
    {T : Hy (FOp 3 I J)} (h : Bulk b S e T A) (hS : Ev (S ⊆ S')) :
    Bulk b S' e T A :=
  ⟨(h.crate.and hS).mono (fun g => g.1.mono
    (Set.prod_mono g.2 Subset.rfl) (Set.prod_mono g.2 Subset.rfl)), h.cost⟩

theorem Price.wide [Later] {T : Hy (FOp 3 I J)} {e : Load}
    (h : Price c e T A) (hc : Chart.Valid c) :
    Bulk subpow rafters e T A :=
  h.widen (fence_rafters hc)

/-! ## Symbol algebra inside the gate -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Wave.Narrow.shell {a : Hy (Sym E)} (h : Narrow c N q A a)
    (hc : Chart.Valid c) (hq : Gap N q) (hA : Tame A) (t : Hy ℝ) :
    Shell c q A (a t) :=
  ⟨hc, hq, hA, (h.band t).slice, fun _ hz => (h.supp.and hz).mono fun g => g.1 _ _ g.2⟩

namespace Shell

variable {a g : Hy (PS 3 → E)} (h : Shell c q A a)
include h

theorem band : Band N q A a :=
  h.compact.band h.gap.freq h.gap.slow h.tame

theorem supp : Ev (∀ z, a z ≠ 0 → z.2 ∈ Wave.ann c N 8) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hz => h.inner hz

theorem congr (he : Ev (a = g)) : Shell c q A g :=
  ⟨h.valid, h.gap, h.tame, h.compact.congr he, fun _ hz =>
    h.inner ((hz.and he).mono fun h => by rw [h.2]; exact h.1)⟩

theorem trans (hAB : A ≲ₛ B) (hB : Tame B) : Shell c q B a :=
  ⟨h.valid, h.gap, hB, h.compact.mono hAB, h.inner⟩

theorem elbow (hq : q ≲ₛ κ) : Shell c κ A a :=
  ⟨h.valid, knee_gap, h.tame, h.compact.rescale Freq.tame.nz h.gap.slow.tame.nz ⟨.rfl,.rfl⟩ hq, h.inner⟩

theorem add (hg : Shell c q A g) : Shell c q A (a + g) := by
  refine ⟨h.valid, h.gap, h.tame, h.compact.add hg.compact, fun z hz => ?_⟩
  by_cases hne : Ev (a z ≠ 0)
  · exact h.inner hne
  · exact hg.inner ((hz.and (ev_not.mpr hne)).mono fun h => by
      simpa only [Pi.add_apply, not_ne_iff.mp h.2, zero_add] using h.1)

theorem map (L : E →L[ℝ] F) : Shell c q A (fun z => L (a z)) :=
  ⟨h.valid, h.gap, h.tame, h.compact.map L, fun _ hz =>
    h.inner (hz.mono fun h h₀ => h (by rw [h₀, map_zero]))⟩

omit h in
theorem zero (hc : Chart.Valid c) (hq : Gap N q) (hA : Tame A) :
    Shell c q A (fun _ => (0 : E)) :=
  ⟨hc, hq, hA, .zero, fun _ hz => hz.mono fun h => (h rfl).elim⟩

end Shell
end

open scoped Topology
variable [Fintype I] [Fintype J] [Fintype K]

omit [Freq] in
private theorem mix_support {s : Set (V 3)} (hs : IsClosed s)
    {a : MSym 3 J K} (ha : ∀ z, a z ≠ 0 → z.2 ∈ s) (g : MSym 3 I J) (σ : Mix) (j : ℕ)
    (z) (hz : mixTerm σ j a g z ≠ 0) : z.2 ∈ s := by
  by_contra hn
  refine hz (mixTerm_germ_zero (z := (0,z)) (a := fun _ => a) (g := fun _ => g)
    (.inl ?_) σ j).self_of_nhds
  exact ((continuous_snd.snd.continuousAt (x := ((0:ℝ),z))).eventually (hs.isOpen_compl.mem_nhds hn)).mono
    fun _ h => by_contra fun h' => h (ha _ h')

namespace Shell

variable {a : Hy (MSym 3 J K)} {g : Hy (MSym 3 I J)}

theorem star (h : Shell c q A a) : Shell c q A (fun z => (a z)ᴴ) :=
  h.map adjCLM

theorem mul (h : Shell c q A a) (hg : Shell c q B g) :
    Shell c q (A*B) (fun z => a z * g z) :=
  ⟨h.valid, h.gap, h.tame.mul hg.tame, h.compact.mat_mul hg.compact, fun _ hz =>
    h.inner (hz.mono fun hn he => hn (by rw [he, Matrix.zero_mul]))⟩

theorem mix (h : Shell c q A a) (hg : Shell c q B g) (σ : Mix) (j : ℕ) :
    Shell c q (A*B*(q/N)^j) (mixTerm σ j a g) :=
  ⟨h.valid, h.gap, (h.tame.mul hg.tame).mul ((h.gap.slow.tame.div Freq.tame).pow j),
    h.compact.mixTerm hg.compact h.gap.freq h.gap.slow σ j, fun _ hz =>
    (h.supp.and hz).mono fun h => mix_support (Wave.ann_closed ..) h.1 _ _ _ _ h.2⟩

theorem full [SymbolAPI] (h : Shell c q A a) (r : ℝ) :
    OBd subpow 1 1 (op capFreq r a) A :=
  h.band.op_bd h.gap h.tame h.compact.concentrated r

theorem wide [SymbolAPI] (h : Shell c q A a) (r : ℝ) :
    Bulk subpow rafters .op (op capFreq r a) A :=
  ⟨.of_forall (crate_op ..), h.full r⟩

omit [Fintype K] in
theorem play_eq [UIdx] (c : Chart) (r : ℝ) (a : MSym 3 J K) :
    playOp c r a = crateOp (fence c) (op capFreq r a) := gop_eq ..

theorem price [SymbolAPI] (h : Shell c q A a) (r : ℝ) :
    Price c .op (playOp c r a) A := by
  simp_rw [play_eq]
  exact bulk_crateOp (h.full r)

variable [Later] [HardAPI]

private theorem visible (h : Shell c q A a) (r : ℝ)
    (k : Hy (Λ 3 × K)) (l : Hy (Λ 3 × J))
    (ht : ¬ Tiny ‖mat (op capFreq r a) k l‖) :
    Ev (k ∈ hatch (fence c) K ∧ l ∈ hatch (fence c) J) := by
  obtain ⟨i, hi⟩ := ev_eq_const_finite k.2
  obtain ⟨j, hj⟩ := ev_eq_const_finite l.2
  obtain ⟨hf, x, hx⟩ := h.band.reg.mat_visible (k := k.1) (l := l.1) (j := i) (i := j)
    h.gap.slow r (fun hh => ht (hh.of_eq ((hi.and hj).mono fun e => by rw [← e.1, ← e.2])))
  have hm := h.inner (z := (x, qtCenter r k.1 l.1))
    (by_contra fun hn => hx (.of_zero ((ev_not.mpr hn).mono fun e =>
      by rw [not_ne_iff.mp e, norm_zero])))
  have go (u : Hy (Λ 3)) (hu : ‖qtCenter r k.1 l.1 - freq u‖ ≲ₛ q) : Ev (u ∈ fence c) :=
    (Wave.ann_near h.valid Freq.high (a := 8) (b := 100) (by norm_num) (by norm_num)
      hm (η := freq u) (by
        conv_lhs => enter [i]; rw [norm_sub_rev]
        ugrow [hu, h.gap.gap])).mono
      fun h => mem_fence.mpr h
  obtain ⟨hl, hk⟩ := qtCenter_close r hf
  exact ((go _ hk).and (go _ hl)).mono fun h => ⟨⟨h.1, trivial⟩, h.2, trivial⟩

variable [SymbolAPI]

theorem dust (h : Shell c q A a) (r : ℝ) :
    DustOp (playOp c r a - op capFreq r a) := by
  refine dust_rafters (((h.price r).wide h.valid).sub (h.wide r)).crate fun k l => ?_
  by_cases hb : Ev (k ∈ hatch (fence c) K ∧ l ∈ hatch (fence c) J)
  · refine Tiny.of_zero (hb.mono fun h => ?_)
    have he : mat (playOp c r a) k l = mat (op capFreq r a) k l := by
      rw [play_eq, crateOp]
      exact mat_sandwich _ h.1 h.2
    rw [mat_sub, he, sub_self, norm_zero]
  · refine (not_not.mp (mt (h.visible r k l) hb)).of_eq ?_
    filter_upwards [ev_not.mpr hb, (h.price r).crate] with _ hn g
    have e : mat (playOp c r a) k l = 0 := by
      by_cases hk : k ∈ hatch (fence c) K
      · exact g.inp.mat_eq_zero k fun hl => hn ⟨hk, hl⟩
      · exact g.out.mat_eq_zero hk _
    rw [mat_sub, e, zero_sub, norm_neg]

omit [Freq] [Fintype I] [Fintype J] [Fintype K] [Later] [HardAPI] [SymbolAPI] in
private theorem crate_after {S : Finset (Λ 3)} {T : FOp 3 J K} (h : Crate S T)
    (U : FOp 3 I J) :
    crateOp S (T ∘ₗ U) = T ∘ₗ crateOp S U := by
  simp only [crateOp_eq, ← LinearMap.comp_assoc]
  rw [h.out, h.inp]

theorem comp (h : Shell c q A a) (hg : Shell c q B g) (r t s : ℝ) (d : ℕ) :
    Price c .op
      ((playOp c r a ∘ₗ playOp c t g) -
        playOp c s (mixTaylor (.comp r t s) d a g))
      (A*B*(q/N)^d) := by
  have hq := (h.gap.slow.tame.div Freq.tame).pow d
  have he := ((h.dust r).pay (h.tame.mul hq)).comp (hg.full t)
  conv_rhs at he => enter [i]; rw [mul_right_comm]
  have hf := he.add (h.band.op_comp hg.band h.gap h.tame hg.tame
    (.inl h.compact.concentrated) r t s d)
  refine (bulk_crateOp (S := fence c) hf).congr ?_
  filter_upwards [(h.price r).crate] with _ hv
  rw [LinearMap.sub_comp, sub_add_sub_cancel, map_sub, crate_after hv, ← play_eq, ← play_eq]

theorem comp_first (h : Shell c q A a) (hg : Shell c q B g) (r t s : ℝ) :
    Price c .op
      ((playOp c r a ∘ₗ playOp c t g) - playOp c s (fun z => a z * g z))
      (A*B*(q/N)) := by
  simpa only [mixTaylor_one, pow_one] using h.comp hg r t s 1

theorem comp_second (h : Shell c q A a) (hg : Shell c q B g) (r t s : ℝ) :
    Price c .op
      ((playOp c r a ∘ₗ playOp c t g) - playOp c s (fun z => a z * g z)
        - playOp c s (mixTerm (.comp r t s) 1 a g))
      (A*B*(q/N)^2) := by
  refine (h.comp hg r t s 2).congr (.of_forall ?_)
  intro
  rw [mixTaylor_succ, mixTaylor_one, map_add, ← sub_sub]

omit [Later] [HardAPI] in
theorem reorder [DecidableEq J] (h : Shell c q A a) (r s : ℝ) (d : ℕ) :
    Price c .op
      (playOp c r a - playOp c s (mixTaylor (.comp r s s) d a 1))
      (A*(q/N)^d) := by
  have hb : Band N q 1 (1 : Hy (MSym 3 J J)) := .const (.const _) .one
  have he := h.band.op_comp hb h.gap h.tame .one (.inl h.compact.concentrated) r s s d
  simp only [mul_one] at he
  refine (bulk_crateOp (S := fence c) he).congr (.of_forall ?_)
  intro
  rw [op_one, hard_eq, (box_op ..).inp, map_sub, ← play_eq, ← play_eq]

omit [Later] [HardAPI] in
theorem rearrange [DecidableEq J] (h : Shell c q A a) (r s : ℝ) :
    Price c .op (playOp c r a - playOp c s a) (A*(q/N)) := by
  simpa only [mixTaylor_one, Pi.one_apply, Matrix.mul_one, pow_one] using h.reorder r s 1

end Shell

/-! ## Sharper cost via localization of columns -/

variable {b : Budget} {e : Load}

omit [Fintype I] [Fintype J] in
theorem Bulk.sharpen {S : Hy (Finset (Λ 3))} {b' : Budget} {T : Hy (FOp 3 I J)}
    (h : Bulk b S e T A) (hAB : A ≺[b] B) :
    Bulk b' S e T B := by
  refine ⟨h.crate, ?_⟩
  cases e
  · obtain ⟨r, hbd, hr⟩ := h.ob
    have hr' : r ≺[b] B := by ugrow [hr, hAB]
    exact ⟨_, hbd, b'.of_bound hr'.strict.bound⟩
  · obtain ⟨r, hbd, hr⟩ := h.hb
    have hr' : r ≺[b] B * a₀⁻¹ := by ugrow [hr, hAB, Venue.tame_noise.nz]
    exact ⟨_, hbd, b'.of_bound hr'.strict.bound⟩

omit [Freq] [Fintype J] in
private theorem left_in (S S' : Finset (Λ 3)) (w : ℝ) {a : MSym 3 I J}
    (h : ∀ l ∉ S', ∀ x, a (x, freq l) = 0) :
    InSupp (hatch S' I) (gop w S 0 a) := by
  have hb := box_op w 0 a
  have hi : InSupp (hatch S' I) (op w 0 a) := by
    let := (portBox_finite (n := 3) (I := I) w).fintype
    refine InSupp.of_read fun _ _ he => funext fun ⟨k, j⟩ => ?_
    rw [hb.inp.apply_eq_sum, hb.inp.apply_eq_sum]
    refine Finset.sum_congr rfl fun ⟨⟨l, i⟩, hl⟩ _ => ?_
    dsimp only
    by_cases hm : l ∈ S'
    · rw [he (show (l, i) ∈ hatch S' I from ⟨hm, trivial⟩)]
    have hz : mat (op w 0 a) (k,j) (l,i) = 0 := by
      by_cases hk : (k,j) ∈ portBox w
      · rw [mat_op _ _ hk hl, xhat_entry, qtCenter, zero_smul, add_zero]
        simp [h _ hm]
        rw [show (fun _ : V 3 => (0:ℂ)) = 0 from rfl, map_zero]; rfl
      · exact hb.out.mat_eq_zero hk _
    rw [hz, zero_mul, zero_mul]
  rw [gop_eq, crateOp_eq]
  refine InSupp.of_read fun _ _ he => ?_
  simp only [LinearMap.comp_apply]
  classical
  exact congrArg _ (hi.read fun i h => by simp only [projOp_apply, he h])

theorem sharp_left [SymbolAPI] {a : Hy (MSym 3 I J)}
    (h : BallSym b N q A a) (hb : b ≤ subpow) (hq : Scale q) (hA : Tame A) :
    Bulk b (fence c) e (playOp c 0 a) A := by
  have ho : Bulk b (fence c) .op (playOp c 0 a) A := by
    simp_rw [Shell.play_eq]
    exact bulk_crateOp (h.left_op Freq.high.scale hq hA hb)
  cases e
  · exact ho
  obtain ⟨R, hR, -, hr⟩ := h.radius Freq.huge.pos
  have hl : LightGate b (freqBall 3 R) :=
    .of_freq fun _ hk =>
      .trans (.of_le (.of_forall (norm_nonneg _)) (hk.mono mem_freqBall.mp)) hR.1
  have hi : Ev (InSupp (hatch (freqBall 3 R) I) (playOp c 0 a)) :=
    hr.mono fun h => left_in _ _ _ fun _ hn _ =>
      by_contra fun he => hn (mem_freqBall.mpr (h _ _ he))
  exact ⟨ho.crate, (ho.ob.vec_in_one hi (.of_forall (finite_hatch ..))).trans
    ((Budget.Bound.refl _).mul (hl.rank I))⟩

private theorem ball_first [DecidableEq I] {a : Hy (MSym 3 I J)}
    (h : BallSym b N q A a) (hq : Scale q) (σ : Mix) :
    BallSym b N q (A*(q/N)) (mixTerm σ 1 a (1 : MSym 3 I I)) where
  per := h.per.mono fun he => tper_xy_mixTerm he (fun _ => .const _) _ _
  good x ξ := by
    simpa only [mul_one, pow_one] using
      (h.good x ξ).mixTerm (B := 1) (g := (1 : Hy (MSym 3 I I))) (.const (.const _))
        Freq.tame.nz hq.tame.nz σ 1
  supp := by
    obtain ⟨R, hR, -, hr⟩ := h.radius Freq.huge.pos
    intro x ξ hz
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hR.1
    filter_upwards [hr, hz] with _ hr hz
    exact mix_support (s := {z | ‖z‖ ≤ R}) (isClosed_le continuous_norm continuous_const)
      (fun z => hr z.1 z.2) _ _ _ (x,ξ) hz

theorem Shell.sharp_change [DecidableEq I] [Later] [SymbolAPI] {a : Hy (MSym 3 I J)}
    (h : Shell c q A a) (ha : BallSym b N q A a) (hb : b ≤ subpow) (r : ℝ) :
    Bulk b (fence c) e (playOp c r a - playOp c 0 a) (A*(q/N)) := by
  have hd := (h.reorder r 0 2).ease (e := e) (light_fence h.valid)
  have he : A * (q/N)^2 ≺ₛ A * (q/N) := by
    ugrow [h.gap.ratio, h.gap.slow.tame.nz, Freq.tame.nz, h.tame.nz]
  refine ((hd.sharpen he).add (sharp_left (ball_first ha h.gap.slow (.comp r 0 0))
    hb h.gap.slow (h.tame.mul (h.gap.slow.tame.div Freq.tame)))).congr (.of_forall ?_)
  intro
  rw [mixTaylor_succ, mixTaylor_one, map_add, ← sub_sub, sub_add_cancel]
  simp only [Pi.one_apply, Matrix.mul_one]

/-! ## Diagonal reading -/

open scoped ComplexConjugate

omit [Freq] in
theorem matrix_bound {E : Type} [SeminormedAddCommGroup E]
    {v : Hy (Matrix I J E)} (h : ∀ i j, ‖v i j‖ ≲[b] A) :
    ‖v‖ ≲[b] A := by
  cases isEmpty_or_nonempty (I × J)
  · have hz : Ev (v = 0) := .of_forall (fun [_] => Matrix.ext (fun i j => isEmptyElim (i,j)))
    exact .trans (.of_ev_eq (hz.mono fun h => by rw [h, norm_zero])) .zero
  have h₁ : Ev (∃ p : I × J, ‖v‖ ≤ ‖v p.1 p.2‖) := by
    refine .of_forall fun [_] => ?_
    obtain ⟨p,-,hp⟩ := Finset.univ.exists_max_image
      (fun p : I × J => ‖v p.1 p.2‖) Finset.univ_nonempty
    exact ⟨p, (Matrix.norm_le_iff (norm_nonneg _)).mpr (fun i j => hp (i,j) (Finset.mem_univ _))⟩
  obtain ⟨p, hp⟩ := ev_exists.mp h₁
  obtain ⟨q, he⟩ := ev_eq_const_finite p
  exact .trans (.of_le (.of_forall (norm_nonneg _)) ((hp.and he).mono fun g =>
    show ‖v‖ ≤ ‖v q.1 q.2‖ by rw [← g.2]; exact g.1)) (h _ _)

/-- Normalized sum of symbol values. -/
def readout [UIdx] (c : Chart) (x : V 3) (a : MSym 3 I J) : Matrix J I ℂ :=
  a₀^2 • ∑ k ∈ fence c, a (x, freq k)

omit [Freq] [Fintype I] in
private theorem mode [DecidableEq I] (k : Λ 3) (i : I) :
    vanalyze (fun x => osc k x • (Pi.single i 1 : I → ℂ)) = unit (k,i) := by
  funext ⟨l,j⟩
  rw [vanalyze_apply, unit_apply]
  by_cases h : j = i
  · simp [h, analyze_osc, unit_apply]
  · simp [h]
    rw [show (fun _ : V 3 => (0 : ℂ)) = 0 from rfl, map_zero]; rfl

namespace Shell

variable [Later] [PacketAPI] [HardAPI] [SymbolAPI] {a : Hy (MSym 3 I J)}

theorem column (h : Shell c q A a) {k : Hy (Λ 3)} (hk : Ev (k ∈ fence c)) (i : I) :
    vsynth (playOp c 0 a (unit (k,i))) ≋
      fun x => osc k x • (a (x, freq k)).col i := by
  classical
  have hv := (Wave.freq_of_ann h.valid Freq.high (a := 100) (by norm_num)
    (hk.mono fun h => mem_fence.mp h)).1
  have g := h.band.reg.act_left_mode (k := k) (v := Pi.single i 1) h.gap.slow
    (by ugrow [hv, Freq.high.scale.cap]) (.const _)
  simp only [Matrix.mulVec_single_one, act_apply, mode] at g
  refine Fuzz.trans (Fuzz.sub_zero_iff.mp ?_) g
  simp only [← map_sub, ← LinearMap.sub_apply]
  refine Dust.vsynth_cap ((h.dust 0).ap_one (.of_ball (.of_forall (ball_unit 1 _)))) ?_
  have hb := (((h.price 0).wide h.valid).sub (h.wide 0)).crate
  simp only [Crate, hatch_rafters] at hb
  exact hb.mono fun h => h.out.write _

theorem diagonal (h : Shell c q A a) (x : Hy (V 3)) (hB : Tame B) :
    ‖glimpse N x x (playOp c 0 a) - readout c x a‖ ≲ₛ B := by
  refine matrix_bound fun j i => Tiny.small ?_ hB
  simp only [glimpse, LinearMap.smul_apply, physKernelL_apply, readout,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, ← smul_sub, norm_smul]
  refine Tiny.mul_left ?_ (by simp only [Real.norm_eq_abs]; ugrow [Venue.tame_noise.1])
  let d : Hy (Λ 3 → ℂ) := fun k =>
    conj (osc k x) * vsynth (playOp c 0 a (unit (k,i))) x j - a (x, freq k) j i
  suffices hd : Tiny ‖∑ k ∈ fence c, d k‖ by
    refine hd.of_eq ((h.price 0).crate.mono fun g => ?_)
    rw [g.inp.physKernel_col, ← Finset.sum_sub_distrib]
  have hs := (light_fence h.valid).size.mono subpow_le_poly
  refine tiny_norm_hsum (by ugrow [hs, Venue.tame_noise.2]) fun k hk => ?_
  refine ((h.column hk i).norm_sub x).of_bound (.of_le (.of_forall (norm_nonneg _))
    (.of_forall fun [_] => LE.le.trans ?_ (norm_le_pi_norm _ j)))
  simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
  rw [← one_mul ‖_‖, ← norm_osc k x, ← norm_mul, mul_sub, ← mul_assoc, Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq, norm_osc]

end Shell

/-! ## A first-order product rule with improved costs -/

/-- Local price of one positional derivative. We use two regimes: pay
with a supremum bound for operator norm; pay with an L² bound for
Hilbert-Schmidt norm. -/
structure Tempo (e : Load) (m : Hy (V 3 → ℝ)) (M : Hy ℝ) : Prop where
  one (x : Hy (V 3)) : 1 ≲ₛ m x
  lower : 1 ≲ₛ M
  tame : Tame M
  bound : e.wants (∀ x : Hy (V 3), m x ≲ₛ M) (OTor subpow m M)

/-- Positional derivatives with local improvement. -/
structure Pulse (c : Hy Chart) (m : Hy (V 3 → ℝ)) (A : Hy ℝ)
    (a : Hy (MSym 3 I J)) : Prop extends Shell c (knee Freq.N) A a where
  grad (x ξ : Hy (V 3)) (i : Fin 3) :
    GoodAt subpow N κ (A * m x) (px i a) x ξ

variable {m : Hy (V 3 → ℝ)} {M : Hy ℝ}

theorem Shell.cd {a : Hy (MSym 3 I J)} (h : Shell c q A a) (d : ℕ) :
    Ev (ContDiff ℝ d a) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun _ => (h.compact.good _ _).cd Freq.tame.nz h.gap.slow.tame.nz _

theorem Shell.breathe [Later] [SymbolAPI] {a : Hy (MSym 3 I J)}
    (h : Shell c q A a) (ht : Tempo e m M) (hB : Tame B)
    (hg : ∀ x ξ : Hy (V 3), GoodAt subpow N q (B * m x) a x ξ) :
    Price c e (playOp c 0 a) (B * M) := by
  cases e
  · have hm := (ht.bound : ∀ x : Hy (V 3), m x ≲ₛ M)
    have hv : Shell c q (B * M) a :=
      ⟨h.valid, h.gap, hB.mul ht.tame, ⟨h.compact.per, fun x ξ =>
        (hg x ξ).mono (by ugrow [hm x]), h.compact.supp⟩, h.inner⟩
    exact hv.price 0
  · refine Bulk.left_hs (light_fence h.valid) _ fun k _ => ?_
    refine OTor.dom_mul ht.bound (h.compact.per.all _) ((h.cd 0).mono fun h =>
      h.continuous.comp (continuous_id.prodMk continuous_const)) (fun x => ?_)
    exact (hg x _).val.trans (by ugrow [])

omit [Freq] in
private theorem px_swap (i : Fin 3) {a : MSym 3 I J} (h : ContDiff ℝ 2 a) :
    px i (pξ i a) = pξ i (px i a) := by
  funext z
  have hd := (h.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero z
  have e (u v : PS 3) : fderiv ℝ (fun y => fderiv ℝ a y v) z u =
      fderiv ℝ (fderiv ℝ a) z u v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  unfold px pξ
  rw [e, e]
  exact h.contDiffAt.isSymmSndFDerivAt (by simp) _ _

namespace Pulse

variable {a : Hy (MSym 3 I J)}

theorem star (h : Pulse c m A a) : Pulse c m A (fun z => (a z)ᴴ) := by
  refine ⟨h.toShell.star, fun x ξ i =>
    ((h.grad x ξ i).map adjCLM).congr ((h.cd 1).mono fun g => .of_forall fun z => ?_)⟩
  rw [show (fun z => (a z)ᴴ) = adjCLM ∘ a from rfl, px,
    fderiv_comp _ adjCLM.differentiableAt (g.differentiable one_ne_zero z),
    ContinuousLinearMap.fderiv]
  rfl

omit [Freq] in
private theorem mix_step (t : ℝ) (d : ℕ) (f : MSym 3 J K) (g : MSym 3 I J) :
    mixTerm (.comp 0 t 0) (d+1) f g =
    fun z => ((↑(d+1).factorial : ℂ)⁻¹ * d.factorial) •
      ∑ i, ((1 / Complex.I) • mixTerm (.comp 0 t 0) d (pξ i f) (px i g) z +
        (t / Complex.I) • mixTerm (.comp 0 t 0) d f (px i (pξ i g)) z) := by
  have hn : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  funext z
  rw [mixTerm, mixIter_succ', mixD, mul_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Mix.comp, sub_zero, neg_zero, Complex.ofReal_zero, zero_div, zero_smul,
    zero_add, add_zero, Complex.ofReal_one,
    mixTerm, smul_add]
  rw [smul_comm (d.factorial : ℂ), smul_comm (d.factorial : ℂ) (↑t / Complex.I),
    smul_inv_smul₀ hn, smul_inv_smul₀ hn]

variable {f : Hy (MSym 3 J K)}

private theorem mixed (h : Pulse c m A a) (hf : Shell c κ B f)
    (t : ℝ) (d : ℕ) (x ξ : Hy (V 3)) :
    GoodAt subpow N κ (B*A*N⁻¹ * m x)
      (mixTerm (.comp 0 t 0) (d+1) f a) x ξ := by
  have hr : (κ/N)^d ≲ₛ 1 := by simpa using knee_gap.ratio.bound.pow d
  simp_rw [mix_step]
  apply GoodAt.const_smul_std
  refine GoodAt.sum fun i _ => ?_
  apply GoodAt.add
  · refine GoodAt.const_smul_std _ ((((hf.compact.good x ξ).pξ Freq.tame.nz
      knee_high.tame.nz i).mixTerm (h.grad x ξ i) Freq.tame.nz knee_high.tame.nz _ _).mono ?_)
    ugrow [hr]
  · refine GoodAt.const_smul_std _ (((hf.compact.good x ξ).mixTerm (((h.grad x ξ i).pξ
      Freq.tame.nz knee_high.tame.nz i).congr ((h.cd 2).mono fun he => by rw [px_swap i he]))
      Freq.tame.nz knee_high.tame.nz _ _).mono ?_)
    ugrow [hr]

theorem product [Later] [SymbolAPI] [HardAPI]
    (h : Pulse c m A a) (hf : Shell c κ B f) (ht : Tempo e m M) (t : ℝ) :
    Price c e (playOp c 0 f ∘ₗ playOp c t a - playOp c 0 (fun z => f z * a z))
      (B*A*N⁻¹ * M) := by
  have hx (d : ℕ) : Price c e
      (playOp c 0 (mixTaylor (.comp 0 t 0) (d+1) f a) - playOp c 0 (fun z => f z * a z))
      (B*A*N⁻¹ * M) := by
    induction d with
    | zero =>
      simp only [zero_add, mixTaylor_one, sub_self]
      exact .zero
    | succ d ih =>
      refine (ih.add ((hf.mix h.toShell (.comp 0 t 0) _).breathe ht
        ((hf.tame.mul h.tame).mul Freq.tame.inv) (h.mixed hf t d))).congr (.of_forall ?_)
      intro
      rw [mixTaylor_succ (m := d+1), map_add, sub_add_eq_add_sub]
  have hd : ∃ d : ℕ, (κ/N)^(d+1) ≲ₛ N⁻¹ :=
    ⟨10000000000, by
      change (κ/N)^(10000000001:ℕ) ≲ₛ N⁻¹
      dgrow [freq_hints]⟩
  obtain ⟨d,hd⟩ := hd
  exact (((hf.comp h.toShell 0 t 0 (d+1)).ease (light_fence h.valid)).trans
      (by ugrow [hd, ht.lower])).sub_trans (hx d)

end Pulse

theorem Shell.pulse {a : Hy (MSym 3 I J)}
    (h : Shell c 1 A a) (ht : Tempo e m M) :
    Pulse c m A a := by
  refine ⟨h.elbow knee_high.lower, fun x ξ i => ?_⟩
  exact (((h.compact.px h.gap.freq h.gap.slow i).rescale Freq.tame.nz Tame.one.nz
      ⟨.rfl,.rfl⟩ knee_high.lower).good x ξ).mono (by ugrow [ht.one x])

/-! ## Smooth parity calculus -/

section
omit [Freq] [Fintype I] [Fintype J] [Fintype K]

def InPhase (v : Matrix I J ℂ) : Prop := ∀ i j, (v i j).im = 0
def Quadrature (v : Matrix I J ℂ) : Prop := ∀ i j, (v i j).re = 0

variable {v : Matrix I J ℂ} {w : Matrix J K ℂ}

theorem InPhase.star (h : InPhase v) : InPhase vᴴ :=
  fun i j => by simp [h j i]

theorem Quadrature.star (h : Quadrature v) : Quadrature vᴴ :=
  fun i j => by simp [h j i]

theorem Quadrature.add {w : Matrix I J ℂ} (h : Quadrature v) (g : Quadrature w) :
    Quadrature (v + w) :=
  fun i j => by simp [h i j, g i j]

theorem Quadrature.smul (h : Quadrature v) (c : ℝ) : Quadrature (c • v) :=
  fun i j => by simp [h i j]

theorem Quadrature.sum {α : Type} {s : Finset α} {v : α → Matrix I J ℂ}
    (h : ∀ k, Quadrature (v k)) :
    Quadrature (∑ k ∈ s, v k) :=
  fun i j => by simp [Matrix.sum_apply, fun k => h k i j]

private theorem InPhase.turn (h : InPhase v) (c : ℝ) :
    Quadrature ((c / Complex.I) • v) :=
  fun i j => by simp [h i j, div_eq_mul_inv]

end

section
omit [Freq]
variable {v : Matrix I J ℂ} {w : Matrix J K ℂ}

omit [Fintype I] [Fintype K] in
theorem InPhase.mul (h : InPhase v) (g : InPhase w) : InPhase (v*w) :=
  fun i k => by simp [Matrix.mul_apply, h i, fun j => g j k]

omit [Fintype I] [Fintype K] in
theorem Quadrature.mul (h : Quadrature v) (g : InPhase w) : Quadrature (v*w) :=
  fun i k => by simp [Matrix.mul_apply, h i, fun j => g j k]

omit [Fintype I] [Fintype K] in
theorem InPhase.cross (h : InPhase v) (g : Quadrature w) : Quadrature (v*w) :=
  fun i k => by simp [Matrix.mul_apply, h i, fun j => g j k]

variable {f : MSym 3 J K} {g : MSym 3 I J}

private theorem inPhase_der (h : ∀ z, InPhase (f z)) (z v : PS 3) :
    InPhase (fderiv ℝ f z v) := by
  by_cases hd : DifferentiableAt ℝ f z
  · intro i j
    let L : Matrix K J ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
      toFun w := (w i j).im
      map_add' := by simp
      map_smul' := by simp
    }
    have he : L ∘ f = 0 := funext fun z => h z i j
    have hv : fderiv ℝ (L ∘ f) z v = 0 := by rw [he]; simp
    rw [fderiv_comp _ L.differentiableAt hd, L.fderiv] at hv
    exact hv
  · rw [fderiv_zero_of_not_differentiableAt hd]
    exact fun _ _ => rfl

private theorem mix_parity (hf : ∀ z, InPhase (f z)) (hg : ∀ z, InPhase (g z))
    (σ : Mix) (z : PS 3) :
    Quadrature (mixTerm σ 1 f g z) := by
  rw [mixTerm_one, mixD]
  refine Quadrature.sum fun i =>
    Quadrature.add (.add (.add (InPhase.turn (.mul ?_ (hg z)) _)
      (InPhase.turn (.mul (inPhase_der hf _ _) (inPhase_der hg _ _)) _))
      (InPhase.turn (.mul (inPhase_der hf _ _) (inPhase_der hg _ _)) _))
      (InPhase.turn (.mul (hf z) ?_) _)
  · exact inPhase_der (f := pξ i f) (fun _ => inPhase_der hf _ _) _ _
  · exact inPhase_der (f := pξ i g) (fun _ => inPhase_der hg _ _) _ _

end

local notation "ε" => N⁻¹

/-- Two-term information. The principal symbol is real; there is a
pure-imaginary correction through second-order errors. -/
structure Glaze (c : Hy Chart) (r : ℝ) (T : Hy (FOp 3 I J))
    (a : Hy (MSym 3 I J)) : Prop where
  shell : Shell c 1 1 a
  real : Ev (∀ z, InPhase (a z))
  tint : ∃ d : Hy (MSym 3 I J), Shell c 1 N⁻¹ d ∧ Ev (∀ z, Quadrature (d z)) ∧
    Price c .op (T - playOp c r a - playOp c r d) (N⁻¹ ^ 2)

theorem playOp_adj [UIdx] (c : Chart) (r : ℝ) (a : MSym 3 I J) :
    adj (playOp c r a) = playOp c (1-r) (fun z => (a z)ᴴ) :=
  gop_adj ..

namespace Glaze

variable {r t : ℝ} {T : Hy (FOp 3 I J)} {a : Hy (MSym 3 I J)}
    {U : Hy (FOp 3 J K)} {f : Hy (MSym 3 J K)}

theorem star (h : Glaze c r T a) :
    Glaze c (1-r) (adj T) (fun z => (a z)ᴴ) := by
  obtain ⟨d, hd, hd', he⟩ := h.tint
  refine ⟨h.shell.star, h.real.mono (fun h z => (h z).star), _, hd.star,
    hd'.mono (fun h z => (h z).star), ?_⟩
  simpa only [adj_sub, playOp_adj] using he.star

theorem change_op (h : Glaze c r T a) {T' : Hy (FOp 3 I J)}
    (he : Price c .op (T' - T) (ε^2)) : Glaze c r T' a := by
  obtain ⟨d, hd, hd', hf⟩ := h.tint
  exact ⟨h.shell, h.real, d, hd, hd', (he.add hf).congr (.of_forall (fun [_] => by abel))⟩

variable [SymbolAPI]

theorem thin (h : Glaze c r T a) :
    Price c .op (T - playOp c r a) ε := by
  obtain ⟨d, hd, -, he⟩ := h.tint
  simpa only [sub_add_cancel] using ((he.trans (by ugrow [Freq.large])).add (hd.price r))

variable [Later] [HardAPI]

theorem comp (g : Glaze c r U f) (h : Glaze c t T a) (s : ℝ) :
    Glaze c s (U ∘ₗ T) (fun z => f z * a z) := by
  constructor
  · simpa only [mul_one] using g.shell.mul h.shell
  · exact (g.real.and h.real).mono fun p z => (p.1 z).mul (p.2 z)
  obtain ⟨d, hd, hd', h₁⟩ := h.tint
  obtain ⟨p, hp, hp', h₂⟩ := g.tint
  refine ⟨mixTerm (.comp r t s) 1 f a + (fun z => p z * a z) + (fun z => f z * d z),
    .add (.add ?_ ?_) ?_, ?_, ?_⟩
  · simpa using g.shell.mix h.shell (.comp r t s) 1
  · simpa only [mul_one] using hp.mul h.shell
  · simpa only [one_mul] using g.shell.mul hd
  · filter_upwards [g.real, h.real, hp', hd'] with _ hr ha hp hd z
    exact .add ((mix_parity hr ha _ z).add ((hp z).mul (ha z))) ((hr z).cross (hd z))
  · have h₃ := g.shell.comp_second h.shell r t s
    have h₄ := hp.comp_first h.shell r t s
    have h₅ := g.shell.comp_first hd r t s
    have h₆ := h₂.comp (h.shell.price t)
    have h₇ := (g.shell.price r).comp h₁
    simp only [pow_two, mul_one, one_mul, one_div] at h₃ h₄ h₅ h₆ h₇ ⊢
    refine (((h₃.add (h₄.add h₆)).add (h₅.add h₇)).add (g.thin.comp h.thin)).congr
      (.of_forall ?_)
    intro
    simp only [LinearMap.sub_comp, LinearMap.comp_sub, map_add]
    abel

end Glaze

omit [Freq] in
theorem est_add {E : Type} [SeminormedAddCommGroup E] {u v : Hy E}
    (h : ‖u‖ ≲[b] A) (g : ‖v‖ ≲[b] A) : ‖u + v‖ ≲[b] A :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (h.add g)

theorem Glaze.diagonal [Later] [PacketAPI] [HardAPI] [SymbolAPI]
    {T : Hy (FOp 3 I J)} {a : Hy (MSym 3 I J)} (h : Glaze c 0 T a) (x : Hy (V 3)) :
    ∃ v : Hy (Matrix J I ℂ), Ev (Quadrature v) ∧ ‖v‖ ≲ₛ ε ∧
      ‖glimpse N x x T - readout c x a - v‖ ≲ₛ ε^2 := by
  obtain ⟨d, hd, hv, he⟩ := h.tint
  have hl := light_fence h.shell.valid
  refine ⟨readout c x d, hv.mono (fun g => (Quadrature.sum (fun _ => g _)).smul _), ?_, ?_⟩
  · have g := hd.diagonal x Freq.tame.inv
    conv_lhs at g => enter [i]; rw [norm_sub_rev]
    simpa only [sub_add_cancel] using est_add g ((hd.price 0).kernel hl x x)
  · have hb := Freq.tame.inv.pow 2
    refine .trans (.of_ev_eq ?_) (est_add (est_add (he.kernel hl x x) (h.shell.diagonal x hb))
      (hd.diagonal x hb))
    exact .of_forall fun [_] => by simp only [map_sub]; congr 1; abel

/-! ## Scalar covariance principal part -/

/-- Covariance with smooth principal symbol, though we allow
multiplication with rough symbols. -/
structure Tone (c : Hy Chart) (C : Hy (FOp 3 I I)) (a : Hy (MSym 3 I I)) : Prop where
  shell : Shell c 1 1 a
  error : Price c .op (C - playOp c 0 a) (Freq.N)⁻¹

namespace Tone

variable [Later] [HardAPI] [SymbolAPI]
    {C : Hy (FOp 3 I I)} {a : Hy (MSym 3 I I)}

private theorem left (h : Tone c C a) (ht : Tempo e m M)
    {f : Hy (MSym 3 I J)} (hf : Shell c κ B f) :
    Price c e (playOp c 0 f ∘ₗ C - playOp c 0 (fun z => f z * a z)) (B*ε*M) := by
  have he := ((hf.price 0).comp h.error).ease (e := e) (light_fence hf.valid)
  simp only [LinearMap.comp_sub] at he
  exact (he.trans (by ugrow [ht.lower])).sub_trans
    (((h.shell.pulse ht).product hf ht 0).trans (by ugrow []))

private theorem right (h : Tone c C a) (ht : Tempo e m M)
    {f : Hy (MSym 3 I J)} (hf : Pulse c m B f) :
    Price c e (C ∘ₗ adj (playOp c 0 f) - playOp c 0 (fun z => a z * (f z)ᴴ)) (B*ε*M) := by
  have he := (h.error.comp (hf.price 0).star).ease (e := e) (light_fence hf.valid)
  simp only [LinearMap.sub_comp] at he
  refine (he.trans (by ugrow [ht.lower])).sub_trans ?_
  simp only [playOp_adj]
  exact (hf.star.product (h.shell.elbow knee_high.lower) ht _).trans (by ugrow [])

/-- An approximate skew perturbation acts on a covariance cheaply.
Symbolic skew cancellation is the reason for using such precise estimates
on the perturbation of the generator. -/
theorem act (h : Tone c C a) (ht : Tempo e m M)
    {f : Hy (MSym 3 I I)} (hf : Pulse c m B f)
    (hc : Ev (∀ z, f z * a z = a z * f z))
    (hs : ∀ x ξ : Hy (V 3), GoodAt subpow N κ (B*ε*m x)
      (fun z => f z + (f z)ᴴ) x ξ) :
    Price c e (action (playOp c 0 f) C) (B*ε*M) := by
  have ha := h.shell.elbow knee_high.lower
  have hk := (ha.mul (hf.toShell.add hf.star.toShell)).breathe ht (hf.tame.mul Freq.tame.inv)
    (fun x ξ => ((ha.compact.good x ξ).mat_mul (hs x ξ)).mono (by ugrow []))
  refine (((h.left ht hf.toShell).add (h.right ht hf)).add hk).congr (hc.mono fun he => ?_)
  rw [sub_add_sub_comm, ← map_add, show (fun z => f z * a z) + (fun z => a z * (f z)ᴴ) =
    (fun z => a z * (f + (fun z => (f z)ᴴ)) z)
     from funext fun z => by simp only [Pi.add_apply, he, Matrix.mul_add], sub_add_cancel]
  rfl

theorem pair (h : Tone c C a) (ht : Tempo e m M)
    {f : Hy (MSym 3 I J)} {g : Hy (MSym 3 I K)}
    (hf : Shell c κ B f) (hg : Pulse c m A g) :
    Price c e ((playOp c 0 f ∘ₗ C) ∘ₗ adj (playOp c 0 g) -
      playOp c 0 (fun z => f z * a z * (g z)ᴴ)) (B*A*ε*M) := by
  have he := (h.left ht hf).comp (hg.price 0).star
  simp only [LinearMap.sub_comp] at he
  refine (he.trans (by ugrow [])).sub_trans ?_
  simp only [playOp_adj]
  exact (hg.star.product (hf.mul (h.shell.elbow knee_high.lower)) ht _).trans (by ugrow [])

end Tone

theorem Shell.middle [Later] [PacketAPI] [HardAPI] [SymbolAPI]
    {T : Hy (FOp 3 I J)} {a : Hy (MSym 3 I J)} (h : Shell c q A a)
    (he : Price c .hs (T - playOp c 0 a) B) (hB : Tame B) :
    OTor subpow (fun x => glimpse N x x T - readout c x a) B := by
  have hl := light_fence h.valid
  have ha := ((h.price 0).ease hl).kernel_diag hl
  have hm : OTor subpow (fun x => glimpse N x x (playOp c 0 a) - readout c x a) B := by
    refine OTor.of_bound ?_ ?_ (fun x => h.diagonal x hB)
    · filter_upwards [ha.per, h.compact.per] with _ hp hp' x k
      simp only [hp x k, readout, show ∀ ξ, a (x + grid k, ξ) = a (x, ξ) from fun ξ => hp' ξ x k]
    · filter_upwards [ha.continuous, h.cd 0] with _ hc hc'
      refine hc.sub ?_
      unfold readout
      refine Continuous.const_smul (g := fun x => ∑ k ∈ fence c, a (x, freq k)) ?_ (a₀^2)
      exact continuous_finsetSum _ fun _ _ =>
        hc'.continuous.comp (continuous_id.prodMk continuous_const)
  refine ((he.kernel_diag hl).add hm).congr (.of_forall fun [_] => funext fun x => ?_)
  rw [Pi.add_apply, map_sub, sub_add_sub_cancel]

end

/-! ## Covariance algorithms -/

section

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Set Troupe EAlg
open scoped Matrix

variable [Freq]
local notation "N" => Freq.N
local notation "κ" => knee N
local notation "ε" => N⁻¹

abbrev Voice := MSym 3 SymIx SymIx
abbrev ChordOp := FOp 3 SymIx SymIx

section
variable [UIdx] (c : Chart)

/-- Scalar transported spectrum as symbol on the state indices. -/
def tune (g : Tensor) (F : Launch) (j : ℤ) (t : ℝ) : Voice :=
  rowId (song c N g F j t)

end

namespace Venue

section
variable [UIdx] (v : Venue)

abbrev bass := tune v.c v.d.g v.d.launch

variable [Wave.Data]

def startNote (j : ℤ) (u : Seed) : ChordOp :=
  playOp v.c (1/2) (rowId ((v.s j).page u))

def chord (j : ℤ) (u : Seed) : ChordOp := v.startNote j u ∘ₗ v.startNote j u

def forecast (j : ℤ) (u : Seed) :=
  predict ((v.s j).G u) 0 (v.chord j u)

variable [Duhamel]

abbrev z (δ : ℝ) (j : ℤ) (u : Seed) := (v.stage δ).state u j

def cloud (δ : ℝ) (j : ℤ) (u : Seed) (t : ℝ) :=
  gramOp (stack (v.z δ j u) t)

def cloud' (δ : ℝ) (j : ℤ) (u : Seed) (t : ℝ) :=
  gramPrime (stack (v.z δ j u) t) (stack' (v.z δ j u) t)

end
end Venue

/-! ## Shell access for transported symbols -/

section

open Chart
variable [Later] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {c : Hy Chart} {t A : Hy ℝ}

private theorem temporal_shell {a : Hy (ℝ → PS 3 → E)} (L : E →L[ℝ] F)
    (hc : Valid c) (ht : Ev (t ∈ propInterval)) (hA : Tame A)
    (ha : TCompactBand N 1 A a t)
    (hs : ∀ ⦃z : Hy (PS 3)⦄, Ev ((t,z) ∈ tsupport (Function.uncurry a)) →
      ‖z.2‖ ≐[age c t] N) :
    Shell c 1 A (fun z => L (a t z)) ∧
    ((∀ x ξ : Hy (V 3), TGoodAt (age c t) c.D N 1 A a t x ξ) →
      BallSym (age c t) N 1 A (fun z => L (a t z))) := by
  have hf {z : Hy (PS 3)} (hz : Ev (L (a t z) ≠ 0)) : ‖z.2‖ ≐[age c t] N :=
    hs (hz.mono fun hn => subset_tsupport _ (show a t z ≠ 0 from fun he =>
      hn (by rw [he, map_zero])))
  exact ⟨⟨hc, Freq.high.gap, hA, ha.slice.map L, fun _ hz => Wave.ann_of_mid hc Freq.high
    (by norm_num) (by ugrow [hf hz, hc.age_le_mid (in_interval_small ht)])⟩,
    fun hg => ⟨(ha.slice.map L).per, fun x ξ => (hg x ξ).slice.map L, fun _ _ hz => (hf hz).1⟩⟩

end

section
open Chart
variable [Later] {c : Hy Chart} {g : Hy Tensor} {F : Hy Launch} {t A : Hy ℝ}

private def scalarId : ℝ →L[ℝ] Matrix SymIx SymIx ℂ :=
  ContinuousLinearMap.toSpanSingleton ℝ 1

theorem Singer.shell [TransportAPI] (h : Singer c N g F)
    (j : Hy ℤ) (ht : Ev (t ∈ propInterval)) :
    Shell c 1 1 (tune c g F j t) ∧ BallSym (age c t) N 1 1 (tune c g F j t) := by
  obtain ⟨ha,hb⟩ := temporal_shell scalarId h.pilot.valid ht .one (h.compact j ht)
    fun _ hz => (h.supp ht hz).2
  exact ⟨ha,hb (h.good j ht)⟩

theorem LightCost.shell (h : LightCost subpow F A) (hc : Valid c)
    (hA : Tame A) (j : Hy ℤ) :
    Shell c 1 A (strike c N j F) := by
  refine ⟨hc, Freq.high.gap, hA, h.compact_strike hc Freq.huge.pos j, fun z hz => ?_⟩
  have hu := (h.supp_strike hc Freq.huge.pos (j := j)
    (hz.mono fun hn => subset_tsupport _ hn)).2
  exact Wave.ann_of_mid hc Freq.high (by norm_num) (by ugrow [hu, sharp_le_mid c])

omit [Later] in
theorem Shell.voice {a : Hy (PS 3 → ℝ)} (h : Shell c 1 A a) :
    Shell c 1 A (rowId (ι := SymIx) a) := h.map scalarId

end

namespace Venue
variable [Wave.Data]

section
omit [Wave.Data] [Freq] in
private theorem bracket {a : PS 3 → ℝ} (ha : ContDiff ℝ 1 a) :
    pbracket (rowId (ι := SymIx) a) (rowId a) = 0 := by
  funext z
  have he (v : PS 3) : fderiv ℝ (rowId (ι := SymIx) a) z v =
      fderiv ℝ a z v • 1 := by
    change fderiv ℝ (scalarId ∘ a) z v = _
    rw [fderiv_comp _ scalarId.differentiableAt (ha.differentiable one_ne_zero _),
      ContinuousLinearMap.fderiv]
    rfl
  simp only [pbracket, px, pξ, he]
  simp [smul_smul, mul_comm]

variable [UIdx] (v : Venue) (j : ℤ) (u : Seed)

theorem start_crate : Crate (fence v.c) (v.startNote j u) := gop_crate ..

theorem chord_crate : Crate (fence v.c) (v.chord j u) :=
  (start_crate ..).comp (start_crate ..)

private theorem start_adj : adj (v.startNote j u) = v.startNote j u := by
  rw [startNote, playOp_adj, show (1:ℝ) - 1/2 = 1/2 by norm_num]
  exact congrArg _ (funext fun _ => by simp [rowId_apply])

theorem first_gram (h : Tag (v.s j).dye (Wave.box v.c N) (v.s j).tag) :
    gramOp ((v.s j).first u) = v.chord j u := by
  have hs := start_crate v j u
  rw [first_eq, opening_crateOp, ← Shell.play_eq, ← startNote,
    gram_comp _ (hs.boxed (finite_hatch ..) (finite_hatch ..)),
    gramOp, h.white, ← hatch_fence, start_adj]
  exact congrArg _ hs.out

end

open Chart

variable {v : Family Venue} {δ : ℝ} {u : Hy Seed} {j : Hy ℤ} {t : Hy ℝ}

section
variable [Later] [HardAPI] [SymbolAPI]
    {g : Hy Tensor} {F : Hy Launch}

/-- The Weyl bracket of the launch square vanishes. -/
theorem Tuned.chord_price (h : Tuned v j u g F) :
    Price v.c .op
      (v.chord j u - playOp v.c (1/2) (tune v.c g F j 0)) (ε ^ 2) := by
  have hs := ((h.singer.cost.mono sharp_le).shell h.singer.pilot.valid .one j).congr
    (h.strike.mono fun e => e.symm)
  have hc : Ev (ContDiff ℝ 1 ((v.s j).page u)) := by
    simp only [contDiff_iff_contDiffAt]
    exact ev_forall.mpr fun _ => (hs.compact.good _ _).cd Freq.tame.nz Tame.one.nz 1
  have he := hs.voice.comp_second hs.voice (1/2) (1/2) (1/2)
  conv_rhs at he => simp only [one_mul, one_div]
  refine he.congr ?_
  filter_upwards [hc, h.strike] with _ hc hq
  rw [mixTerm_one_weyl, bracket hc, smul_zero, map_zero, sub_zero]
  refine congrArg (_ - playOp v.c (1/2) ·) (funext fun z => ?_)
  simp [tune, rowId_apply, song_zero, hq, smul_smul, pow_two]

namespace Console

variable [TransportAPI] [EgorovAPI] {W : Hy Wave.Gen}

local notation "Q" => tune v.c g F j
local notation "R" => echoTerm (v.c.ham g j) W 0 (song v.c N g F j)
local notation "G" => Score.G (Venue.s v j) u
local notation "F₀" => forecast v j u

omit [Wave.Data] [Freq] [Later] [HardAPI] [SymbolAPI] [TransportAPI] [EgorovAPI] in
private def purple : Matrix SymIx SymIx ℝ →L[ℝ] Matrix SymIx SymIx ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun v := Complex.I • v.map Complex.ofReal
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp; ring
  }

variable (h : Console v j u g F W)
include h

private theorem accuracy (ht : Ev (t ∈ propInterval)) :
    Price v.c .op
      (F₀ t - playOp v.c (1/2) (Q t) - playOp v.c (1/2) (fun z => purple (R t z))) (ε^2) := by
  have h0 : Ev (0 ∈ propInterval) := .of_forall (cap_sub zero_mem_propCap)
  have hg := h.ring.fGenOn
  have eng : PropEngine subpow propInterval G :=
    ⟨hg.mono (fun g => ⟨_,g⟩), fun _ _ ht hs => h.ring.prop_bound _ hs ht⟩
  have hq := (h.singer.shell j h0).1
  have hx := h.chord_price.ob.add ((hq.dust (1/2)).pay (Freq.tame.inv.pow 2))
  simp only [sub_add_sub_cancel] at hx
  have hy := eng.transmit_bound eng ht h0 hx
  have hz : OBd subpow 1 1
      (op capFreq (1/2) ((Q t) + (fun z => purple (R t z))) -
        transmit G G t 0 (op capFreq (1/2) (Q 0))) (ε^2) :=
    (h.echo_valid ht).cov
  have hc : Ev (Crate (fence v.c) (F₀ t)) := by
    simp only [← hatch_fence] at hg
    exact (hg.and ht).mono fun g => g.1.transmit_box g.1 (cap_sub zero_mem_propCap) g.2
      (v.chord_crate j u)
  refine (bulk_crateOp (S := fence v.c) (hy.sub hz)).congr (hc.mono fun h => ?_)
  have he (a b : ChordOp) :
      transmit G G t 0 (a-b) = transmit G G t 0 a - transmit G G t 0 b := by
    rw [transmit, LinearMap.sub_comp, LinearMap.comp_sub]; rfl
  unfold forecast predict at h ⊢
  rw [he, sub_sub_sub_cancel_right, map_sub, crateOp_self _ h,
    ← Shell.play_eq, map_add, ← sub_sub]

theorem image (ht : Ev (t ∈ propInterval)) :
    Glaze v.c (1/2) (F₀ t) (Q t) ∧
    (Wave.Left v.c N (age v.c t) (Wave.phase v.c N g j) ((v.s j).gen u) →
      ∀ e : Load, Bulk (age v.c t) (fence v.c) e (F₀ t - playOp v.c 0 (Q t)) ε) := by
  have hb := h.valid.age_subpow (in_interval_small ht)
  obtain ⟨hq,hqb⟩ := h.singer.shell j ht
  obtain ⟨hr,hrb⟩ := temporal_shell purple h.valid ht Freq.tame.inv
    (h.echo_valid ht).compact (fun _ hz => h.echo_supp ht hz)
  have hd := h.accuracy ht
  refine ⟨⟨hq, .of_forall ?_, _, hr, .of_forall ?_, hd⟩, fun hl e => ?_⟩
  · intro _ z i j
    by_cases he : i = j <;> simp [tune, rowId_apply, he]
  · intro _ z i j
    simp [purple]
  · have hy := (hd.ease (e := e) (light_fence h.valid)).sharpen
      (b' := age v.c t) (B := ε) (by ugrow [Freq.large])
    have hrb := hrb (h.echo_good ht hl)
    have hc := (hr.sharp_change (e := e) hrb hb (1/2)).trans
      (B := ε) (by ugrow [hb, Freq.large])
    have hrr := hc.add (sharp_left hrb hb .one Freq.tame.inv)
    simp only [sub_add_cancel] at hrr
    have hz := hy.add hrr
    simp only [sub_add_cancel] at hz
    exact hz.sub_trans ((hq.sharp_change hqb hb (1/2)).trans (by ugrow []))

end Console
end

theorem Tuned.glaze [Later] [TransportAPI] [HardAPI] [SymbolAPI]
    [Wave.CenterAPI] [EgorovAPI]
    {g : Hy Tensor} {F : Hy Launch} (h : Tuned v j u g F)
    (ht : Ev (t ∈ propInterval)) :
    Glaze v.c (1/2) (v.forecast j u t) (tune v.c g F j t) :=
  let ⟨_, hc⟩ := h.console
  (hc.image ht).1

/-! ## Actual evolution -/

theorem G_play [UIdx] (v : Venue) (j : ℤ) (u : Seed) (t : ℝ) :
    (v.s j).G u t = playOp v.c 0 ((v.s j).gen u t) := by
  rw [Shell.play_eq, G_crateOp]

theorem G_diff [UIdx] (v : Venue) (j : ℤ) (u : Seed) (t : ℝ) :
    (v.s j).G u t - (v.s j).G 0 t = playOp v.c 0 ((v.s j).extra u t) := by
  rw [G_play, G_play, ← map_sub]; rfl

namespace Active

variable [Later] [SymbolAPI]
variable (h : Active v δ u) (j)
include h

local notation "R" => radius N δ
local notation "G" => Score.G (Venue.s v j)
local notation "C" => cloud v δ j
local notation "C'" => cloud' v δ j

theorem start_price : Price v.c .op (v.startNote j u) 1 :=
  ((h.launch.mono sharp_le).shell h.valid .one j).voice.price _

theorem chord_jump : Price v.c .op (v.chord j u - v.chord j 0) R := by
  have g : Price v.c .op (v.startNote j u - v.startNote j 0) R := by
    simp only [startNote, ← map_sub]
    change Price _ _ (playOp _ _ (rowId (strike _ _ _ (v.d.launch + u.2)
      - strike _ _ _ (v.d.launch + 0)))) _
    simp only [add_zero, ← map_sub, add_sub_cancel_left]
    exact (h.small.launch.shell h.valid (radius_tame δ) j).voice.price _
  have g₁ := g.comp (h.start_price j)
  have g₂ := (h.base.start_price j).comp g
  simp only [LinearMap.sub_comp, mul_one] at g₁
  simp only [LinearMap.comp_sub, one_mul] at g₂
  exact g₁.sub_trans g₂

variable [Wave.API]

omit [SymbolAPI] in
theorem gen_shell (t : Hy ℝ) : Shell v.c κ N ((v.s j).gen u t) :=
  (h.gen j).shell h.valid knee_gap Freq.tame _

omit [SymbolAPI] in
theorem extra_shell (t : Hy ℝ) : Shell v.c κ (gain δ) ((v.s j).extra u t) :=
  (h.extra j).shell h.valid knee_gap (gain_tame _) _

theorem gen_jump (t : Hy ℝ) : Price v.c .op (G u t - G 0 t) (gain δ) := by
  simp_rw [G_diff]
  exact (h.extra_shell j t).price _

variable [Wave.CenterAPI]

private theorem symmetric : Ev (∀ t ∈ propInterval, Bd 1 1 (G u t + adj (G u t)) 2) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  obtain ⟨_,he⟩ := h.evolution j
  have hp := h.gen_jump j t
  obtain ⟨r,hb,hr⟩ := (hp.add hp.star).ob
  have hl : Ev (r ≤ 1) := by ugrow [hr, gain_small h.pos]
  filter_upwards [ht, he.energy, hb, hl] with _ ht he hb hl
  have ha := (he t ht).add (hb.mono hl)
  rw [adj_sub, add_add_add_comm, add_sub_cancel, add_sub_cancel] at ha
  rwa [one_add_one_eq_two] at ha

theorem stays : Stays subpow (fence v.c) propCap (G u) := by
  have hg : Ev (FGenOn propInterval (hatch (fence v.c) SymIx) (G u)) := by
    apply fGenOn_proj_op (θ := 0) (F := (v.s j).gen u) (q := κ)
    · exact fun t _ =>
        (((h.gen j).band t).band Freq.high.scale knee_high.scale Freq.tame).reg
    · exact knee_high.scale
    · exact .of_forall (finite_hatch ..)
    · exact .of_forall fun [_] t _ => by rw [G_crateOp, crateOp_eq]
  refine Stays.restrict (P := propInterval)
    ⟨hg, ⟨hg.mono (fun h => ⟨_,h⟩),
      fun _ _ ht hs => prop_bound_adj hg (by norm_num) (h.symmetric j) _ hs ht⟩,
      ?_⟩ (.of_forall isPreconnected_Icc) (.of_forall (fun [_] _ ht => cap_sub ht))
  intro t s ht hs
  ugrow [in_interval_small ht, in_interval_small hs]

variable [HardAPI] [PacketAPI] [Duhamel] [DuhamelAPI] [TravelAPI]

local notation "Z" => z v δ j u

theorem initial : Ev (C u 0 = v.chord j u) := by
  have he : Ev (stack Z 0 = (v.s j).first u) := h.stack_zero j
  filter_upwards [he, h.tag j] with _ he ht
  rw [cloud, he, first_gram _ _ _ ht]

theorem stack_box : Ev (∀ t, OutSupp (hatch (fence v.c) SymIx) (stack Z t) ∧
    OutSupp (hatch (fence v.c) SymIx) (stack' Z t)) := by
  simp only [hatch_fence]
  exact (h.resonant j).support

theorem stack_loud (t : Hy ℝ) : Loud subpow (fence v.c) (stack Z t) 1 :=
  ⟨((h.stack_box j).all t).left, (h.resonant j).bound t⟩

theorem price (t : Hy ℝ) : Price v.c .op (C u t) 1 :=
  (h.stack_loud j t).gram

theorem cloud_deriv : Ev (OpDerivOn univ (C u) (C' u)) := by
  have hd : Ev (OpDerivOn univ (stack Z) (stack' Z)) := h.deriv j
  filter_upwards [hd, h.stack_box j] with _ hd hb
  exact gram_deriv hd (finite_hatch ..) (fun t _ => (hb t).1) (fun t _ => (hb t).2)

local notation "err" => N ^ (-500 : ℝ)

theorem drift :
    Drift subpow (fence v.c) propCap .op (G u) (C u) (C' u) err := by
  have hg (t : Hy ℝ) : Ev (Crate (fence v.c) (G u t)) := by
    simp_rw [G_play]
    exact .of_forall (gop_crate ..)
  have hd : Ev (OpDerivOn propCap (stack Z) (stack' Z)) :=
    (h.deriv j).mono fun g => g.mono (subset_univ _)
  refine Drift.of_state (fun t _ => hg t) hd (fun t _ => h.stack_loud j t) (fun t ht => ?_)
  have hb := (h.stack_box j).all t
  refine ⟨(hb.and (hg t)).mono (fun g => g.1.2.sub (g.2.out.comp _)), ?_⟩
  have h₀ : OBd subpow 1 1
      (stack' Z t - op capFreq 0 ((v.s j).gen u t) ∘ₗ stack Z t) err :=
    (h.resonant j).defect ht
  have hf := (oBd_projOp _ (hatch (fence v.c) SymIx)).comp h₀
  simp only [one_mul] at hf
  refine hf.congr (hb.mono fun hb => ?_)
  rw [LinearMap.comp_sub, hb.2, G_crateOp, crateOp_eq,
    LinearMap.comp_assoc, LinearMap.comp_assoc, hb.1]

theorem close (ht : Ev (t ∈ propCap)) :
    Price v.c .op (C u t - v.forecast j u t) err :=
  ((h.drift j).accuracy (h.stays j) (.of_forall zero_mem_propCap) ht).congr
    ((h.initial j).mono fun he => by rw [he]; rfl)

variable [TransportAPI] [EgorovAPI]

theorem base_price (ht : Ev (t ∈ propCap)) (e : Load) :
    Bulk (age v.c t) (fence v.c) e (C 0 t - playOp v.c 0 (v.bass j t)) ε := by
  obtain ⟨_,hc⟩ := (h.baseTuned j).console
  have ht' := ht.mono fun h => cap_sub h
  have hb := h.valid.age_subpow (in_interval_small ht')
  exact (((h.base.close j ht).ease (light_fence h.valid)).sharpen
    (by dgrow [freq_hints])).sub_trans
    ((hc.image ht').2 (h.baseLeft j (sharp_le_age ..) hb) e)

theorem tone (ht : Ev (t ∈ propCap)) :
    Tone v.c (C 0 t) (v.bass j t) :=
  let ht' := ht.mono fun h => cap_sub h
  ⟨(h.singer.shell j ht').1,
    (h.base_price j ht _).mono (h.valid.age_subpow (in_interval_small ht'))⟩

end Active

end Venue

/-! ## Local prices for spatial gradients

We prepare the function m in the pulse estimates. In the Hilbert-Schmidt
calculation we can use a function bounded only in slice L². We take
a majorant of the scaled standard jets of all orders of the pulled
perturbation gradient, which is possible by saturation since each
has the requisite slice estimate.
-/

private theorem field_majorant {ι : Type} [Countable ι] [Nonempty ι]
    (f : Hy (ι → V 3 → ℝ)) (h : ∀ i : ι, OTor subpow (f i) 1) :
    ∃ m : Hy (V 3 → ℝ), OTor subpow m 1 ∧ Ev (∀ x, 1 ≤ m x) ∧
      ∀ i : ι, Ev (∀ x, ‖f i x‖ ≤ m x) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let p : Hy (ℕ → (V 3 → ℝ) × ℝ → Prop) := fun k v =>
    (torGauge 1).ball v.1 v.2 ∧ |v.2| ≤ N ^ ((k:ℝ) + 1)⁻¹ * |(1:ℝ)| ∧
      (∀ x, 1 ≤ v.1 x) ∧ (∀ x, ‖f (e k) x‖ ≤ v.1 x)
  have hs (n : ℕ) : Ev (∃ v, ∀ k ≤ n, p k v) := by
    let g : Hy (V 3 → ℝ) := 1 + ∑ i ∈ Finset.range (n+1), (fun x => ‖f (e i) x‖)
    have hg : OTor subpow g 1 := by
      exact OTor.add (.of_bound (.of_forall (.const _)) (.of_forall continuous_const)
        (fun _ => .const ‖(1:ℝ)‖)) (OTor.sum fun _ _ => (h _).norm)
    obtain ⟨r, hr, hb⟩ := hg
    have hh : Ev (∀ k ≤ n, p k (g,r)) := by
      refine (finite_Iic n).eventually_all.mpr fun k hk => ?_
      filter_upwards [hr, bound_subpow_iff.mp hb k] with _ hr hb
      refine ⟨hr,hb,?_,?_⟩
      · intro x; simp [g, Finset.sum_nonneg]
      · intro x
        simp only [g, Pi.add_apply, Finset.sum_apply, Pi.one_apply]
        exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
          (f := fun i => ‖f (e i) x‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    exact hh.mono fun h => ⟨_,h⟩
  obtain ⟨v, hv⟩ := sat p hs
  refine ⟨v.1, ⟨v.2, (hv 0).left, bound_subpow_iff.mpr fun k => (hv k).right.left⟩,
    (hv 0).right.right.left, fun i => ?_⟩
  obtain ⟨k,rfl⟩ := he i
  exact (hv k).right.right.right

theorem local_price [PacketAPI] [SliceFeeAPI] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Nonempty ι] [Countable ι] {q A : Hy ℝ} {f : Hy (ι → V 4 → E)}
    (h : ∀ i : ι, Slip False q (f i) A) (t : Hy ℝ) :
    ∃ m : Hy (V 3 → ℝ), Tempo .hs m 1 ∧ ∀ i : ι, ∀ x : Hy (V 3),
      NiceAt subpow q (A * m x) (f i) (tx t x) := by
  let g : Hy (ι × List (Fin 4) → V 3 → ℝ) := fun j x =>
    (q ^ j.2.length * A)⁻¹ * ‖pds j.2 (f j.1) (tx t x)‖
  have hg : ∀ j : ι × List (Fin 4), OTor subpow (g j) 1 := by
    rintro ⟨i,l⟩
    have hp := (h i).pds l
    have hr := hp.low.reg
    exact ((hp.slice.otor hr.per (hr.cd 0 |>.mono fun h => h.continuous) t).norm.rsmul
      (.refl (q ^ l.length * A)⁻¹)).trans (by ugrow [hp.tame.nz])
  obtain ⟨m, hm, ho, hb⟩ := field_majorant g hg
  refine ⟨m, ⟨fun x => .of_le (.of_forall zero_le_one) (ho.all x), .rfl, .one, hm⟩, fun i x => ?_⟩
  have ht : TiltAt subpow (A * m x) (fun _ => q) (f i) (tx t x) := by
    refine ⟨(h i).scale.tame.nz.mono (fun h _ => h),
      fun k => ((h i).low.reg.cd k).mono fun h => h.contDiffAt, fun l => ?_⟩
    have hd : g (i,l) x ≲ₛ m x := by
      refine .of_abs_le (((hb (i,l)).all x).mono fun h => ?_)
      exact h.trans (le_abs_self _)
    simp only [g] at hd
    simp only [List.map_const', List.prod_replicate]
    ugrow [hd, ((h i).pds l).tame.nz]
  exact ht.zoom

section

open Cyl

variable [Later] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Hy Film} {A B q : Hy ℝ} {w : Hy (V 4 → E)}

/-- To bound a single derivative of a pull it suffices to bound
the input and the pulls of its radial derivatives. -/
theorem pull_gradient (hd : Film.Good d)
    (hn : CNice subpow q A w) (hq : Scale q)
    (hA : A ≲ₛ B) (x : Hy (V 4)) (i : Fin 4)
    (hw : ∀ j : Fin 4, ‖d.pull (rpd j w) x‖ ≲ₛ B) :
    ‖pd i (d.pull w) x‖ ≲ₛ B := by
  let y : Hy (V 4) := wrap x
  have he : Ev (pd i (d.pull w) x =
      pd i (fun z => d.cut z • w (d.phys z)) y) :=
    hd.screen.short.mono fun hs => by
      rw [Film.pull_def]
      exact congrFun ((hs.smul_left (w ∘ d.phys)).pd_wrap i) x
  refine .trans (.of_ev_eq (he.mono fun e => congrArg norm e)) ?_
  by_cases hy : Ev (y ∈ tsupport d.cut); swap
  · refine .trans (.of_ev_eq ?_) .zero
    filter_upwards [ev_not.mpr hy] with _ hy
    have hv : (fun z => d.cut z • w (d.phys z)) =ᶠ[nhds y] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hy).mono fun z e => by
        change d.cut z = 0 at e
        simp [e]
    rw [pd, hv.fderiv_eq]; simp
  have hp := hd.phys_soft hy
  have hc := NiceAt.one_iff.mp (hd.cut_nice le_rfl .rfl y)
  let z : Hy (V 4) := d.phys y
  have he : Ev (pd i (fun z => d.cut z • w (d.phys z)) y =
      pd i d.cut y • w z + ∑ j, d.cut y • pd i d.phys y j • pd j w z) := by
    filter_upwards [(hp 1).cd, (hc 1).cd, hn.cd hq.tame.nz 1,
      hd.phys_ne hy] with _ hp hc hw hz
    have hf := (hw.contDiffAt hz).differentiableAt (by simp)
    have hp' := hp.differentiableAt (by simp)
    rw [pd_fun_smul (f := fun z => w (d.phys z)) (hc.differentiableAt (by simp)) (hf.comp y hp'),
      pd_fun_comp hf hp', fderiv_apply_eq_sum_pd, Finset.smul_sum]
  refine .trans (.of_ev_eq (he.mono fun e => congrArg norm e)) (est_add ?_ ?_)
  · simp_rw [norm_smul]
    ugrow [(hc.pd i).val, hn.val z, hA]
  · refine .trans (GRel.norm_hsum_const (r := B) (fun j _ => ?_)) (by ugrow [])
    obtain ⟨k,hk⟩ := ev_eq_const_finite j
    have hv : ‖d.cut y • rad z • pd j w z‖ ≲ₛ B := by
      refine .trans (.of_ev_eq ?_) (hw k)
      filter_upwards [hk] with _ h
      rw [Film.pull_def,h]; rfl
    simp only [norm_smul] at hv ⊢
    have hu : ‖pd i d.phys y j‖ ≲ₛ rad z :=
      .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm _ _))) (hp.pd i).val
    ugrow [hv, hu]

variable [PacketAPI]

private theorem pull_low₀ (hd : Film.Good d) (hn : CNice subpow q A w) (hq : Scale q)
    (hA : Tame A) : Low q (d.pull w) :=
  (hd.pull_nice le_rfl hq.lower hn).low hq hA.1
    (.of_forall fun [_] => by rw [Film.pull_def]; exact tPer_wrapFun _)

variable [FiniteDimensional ℝ E]

theorem pull_grad_nice (hd : Film.Good d) (hn : CNice subpow q A w) (hq : Scale q)
    (hA : Tame A) (hB : Tame B) (h : A ≲ₛ B)
    (hs : ∀ k : Fin 4, CNice subpow q B (rpd k w)) (i : Fin 4) :
    Nice subpow q B (pd i (d.pull w)) :=
  ((pull_low₀ hd hn hq hA).pd i).nice hq hB fun x =>
    pull_gradient hd hn hq h x i fun j => (hd.pull_nice le_rfl hq.lower (hs j)).val x

theorem pull_grad_slip [BridgeAPI] (hd : Film.Good d) (hl : Ev d.Level)
    (hn : CNice subpow q A w) (hq : Scale q) (hA : Tame A)
    (hs : ∀ k : Fin 4, CSlice subpow (rpd k w) A) (i : Fin 4) :
    Slip False q (pd i (d.pull w)) A := by
  have hu := (pull_low₀ hd hn hq hA).pd i
  refine ⟨hq, hA, ⟨hu, False.elim⟩, Slice.of_otor fun t => ?_⟩
  let v : Hy (V 3 → ℝ) := (fun _ => |A|) + ∑ j, (fun x => ‖d.pull (rpd j w) (tx t x)‖)
  have hv : OTor subpow v A := by
    refine OTor.add (.of_bound (.of_forall (.const _)) (.of_forall continuous_const)
      (fun _ => by simp; ugrow [])) (OTor.sum fun j _ => ?_)
    have hg := hn.rpd hq.lower j
    have hr := (pull_low₀ hd hg hq (hA.mul hq.tame)).reg
    exact ((hd.pull_slice hl le_rfl hA.nz (hs j) (hg.cd hq.tame.nz 0)).otor hr.per
      ((hr.cd 0).mono fun h => h.continuous) t).norm
  have hr := hu.reg.slice t
  refine OTor.dom hv hr.per ((hr.cd 0).mono fun h => h.continuous)
    (fun x => pull_gradient hd hn hq ?_ _ i (fun j => ?_))
  · exact .of_abs_le (.of_forall fun [_] => by
      simp only [Real.norm_eq_abs, abs_abs]
      exact le_trans (by simp [v, Finset.sum_nonneg]) (le_abs_self _))
  · exact .of_le (.of_forall (norm_nonneg _)) (.of_forall fun [_] => by
      rw [Real.norm_eq_abs]; apply le_trans _ (le_abs_self _)
      simp only [v, Pi.add_apply, Finset.sum_apply]
      exact le_add_of_nonneg_of_le (abs_nonneg _) (Finset.single_le_sum
        (f := fun j => ‖d.pull (rpd j w) (tx t x)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)))

end

namespace Venue

structure Beat [Wave.Data] (v : Family Venue) (δ : ℝ) (j : Hy ℤ)
    (u : Hy Seed) (t : Hy ℝ) (e : Load) (M : Hy ℝ) (m : Hy (V 3 → ℝ)) :
    Prop extends Tempo e m M where
  grad (x : Hy (V 3)) (i : Fin 4) :
    NiceAt subpow κ (radius N δ * m x) (pd i (v.read j u)) (tx t x)

def Pace [Wave.Data] (v : Family Venue) (δ : ℝ) (j : Hy ℤ)
    (u : Hy Seed) (e : Load) (M : Hy ℝ) : Prop :=
  ∀ t : Hy ℝ, ∃ m : Hy (V 3 → ℝ), Beat v δ j u t e M m

variable [Wave.Data] {v : Family Venue} {δ : ℝ} {u : Hy Seed} {t : Hy ℝ}
    {e : Load} {M : Hy ℝ}

local notation "R" => radius N δ

theorem Pace.constant {j : Hy ℤ} (hM : Tame M) (h : 1 ≲ₛ M)
    (hw : ∀ i : Fin 4, Nice subpow κ (R*M) (pd i (v.read j u))) :
    Pace v δ j u .op M :=
  fun _ => ⟨fun _ => M, ⟨fun _ => h, h, hM, show (∀ _ : Hy (V 3), M ≲ₛ M) from fun _ => .rfl⟩,
    fun _ i => hw i _⟩

namespace Active
variable [Later] (h : Active v δ u) (j : Hy ℤ)
include h

theorem pace : Pace v δ j u .op κ :=
  .constant knee_high.tame knee_high.lower (fun i => (h.fine j).nice.pd knee_high.tame.nz i)

theorem boost_pace [PacketAPI] (hb : Boost δ u.1) :
    Pace v δ j u .op (κ ^ (0.995 : ℝ)) := by
  have hm : Tame (κ ^ (0.995 : ℝ)) := knee_high.tame.rpow_posBase knee_high.pos _
  have hl : 1 ≲ₛ κ ^ (0.995 : ℝ) := by dgrow [freq_hints]
  refine Pace.constant hm hl fun i => ?_
  simpa only [Chart.film_pull] using
    pull_grad_nice (h.valid.film_good j Wave.enter_width) h.small.metric
      knee_high.scale (radius_tame _) ((radius_tame δ).mul hm) (by ugrow [hl]) hb i

theorem fast [PacketAPI] [SliceFeeAPI] [BridgeAPI] (hs : Strong δ u) :
    Pace v δ j u .hs 1 := by
  have g (i : Fin 4) : Slip False κ (pd i (v.read j u)) R := by
    simpa only [Chart.film_pull] using
      pull_grad_slip (h.valid.film_good j Wave.enter_width) (.of_forall (Chart.film_level ..))
        h.small.metric knee_high.scale (radius_tame δ) hs.gradient i
  intro t
  obtain ⟨m,h₁,h₂⟩ := local_price g t
  exact ⟨m, h₁, fun x i => h₂ i x⟩

omit h [Later] [Wave.Data] in
private theorem flip_der {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Hy (Wave.Sym E)} {A : Hy ℝ} {c : Hy Chart} (ha : Wave.Narrow c N κ A a)
    (i : Fin 3) :
    Ev (px i (a t) = Wave.yd i.succ a t) := by
  have hc : Ev (ContDiff ℝ 1 (Function.uncurry a)) := by
    simp only [contDiff_iff_contDiffAt]
    exact ev_forall.mpr fun z => ((ha.band z.1).good _ _).cd knee_high.tame.nz
      Freq.tame.nz knee_high.tame.nz 1
  refine hc.mono fun g => funext fun ⟨x,ξ⟩ => ?_
  have hd := g.differentiable one_ne_zero
  have he : DifferentiableAt ℝ (a t) (x,ξ) :=
    (hd _).comp _ ((differentiableAt_const t).prodMk differentiableAt_id)
  have hf : DifferentiableAt ℝ (fun y : V 4 => a (y 0) (sp y, ξ)) (tx t x) :=
    (hd _).comp _ ((differentiableAt_apply 0 _).prodMk
      ((spCLM 3).differentiableAt.prodMk (differentiableAt_const ξ)))
  rw [Wave.yd, ← pd_tx_right hf]
  simp only [tx_zero, sp_tx]
  rw [pd_fun_comp (f := fun y : V 3 => (y,ξ)) he
    (differentiableAt_id.prodMk (differentiableAt_const ξ))]
  have hl := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const ξ x)
  change HasFDerivAt (fun y => (y,ξ)) _ x at hl
  rw [pd, hl.fderiv]
  rfl

variable [Wave.API] {m : Hy (V 3 → ℝ)}

theorem beat_est (hb : Beat v δ j u t e M m) (x ξ : Hy (V 3)) :
    (∀ i, TGoodAt subpow κ N κ (N*(R*m x))
      (Wave.yd i ((v.s j).extra u)) t x ξ) ∧
    (∀ i, TGoodAt subpow κ N κ (R*m x)
      (Wave.yd i (v.jets j u - v.jets j 0)) t x ξ) ∧
    TGoodAt subpow κ N κ (R*m x)
      (fun s z => let w := (v.s j).extra u s z; w + wᴴ) t x ξ := by
  unfold Score.extra
  simp only [s, Venue.jets, read_zero]
  exact (h.response j).pulse t x (m x) (hb.one x) (hb.grad x) ξ

theorem pulse_extra (hb : Beat v δ j u t e M m) :
    Pulse v.c m (N * R) ((v.s j).extra u t) := by
  refine ⟨h.extra_shell j _, fun x ξ i =>
    ((((h.beat_est j hb x ξ).1 i.succ).slice).mono (by ugrow [])).congr ?_⟩
  exact (flip_der (h.extra j) i).mono fun g => by rw [g]

theorem pulse_jets (hb : Beat v δ j u t e M m) :
    Pulse v.c m R ((v.jets j u - v.jets j 0) t) :=
  ⟨(h.deltaJets j).shell h.valid knee_gap (radius_tame _) _,
    fun x ξ i => ((h.beat_est j hb x ξ).2.1 i.succ).slice.congr
      ((flip_der (h.deltaJets j) i).mono fun g => by rw [g])⟩

end Active

variable [Duhamel] [Later] [TransportAPI] [HardAPI] [PacketAPI] [SymbolAPI]
    [DuhamelAPI] [TravelAPI] [Wave.API] [Wave.CenterAPI] [EgorovAPI]

namespace Active
variable (h : Active v δ u) (j : Hy ℤ)
include h

local notation "G" => Score.G (Venue.s v j)
local notation "C" => cloud v δ j
local notation "C'" => cloud' v δ j

theorem jump_drift (hp : Pace v δ j u e M) :
    Drift subpow (fence v.c) propCap e (G u) (C u - C 0) (C' u - C' 0) (R*M) := by
  have hs := light_fence h.valid
  have hl := (hp 0).choose_spec.lower
  have hb : N ^ (-500 : ℝ) ≲ₛ R*M := by
    have hr : N ^ (-2 : ℝ) ≲ₛ R := by
      dgrow [freq_hints, freq_le h.upper.le]
    ugrow [hr,hl,Freq.large,Freq.huge.pos]
  refine (((h.drift j).trans hb).ease hs).sub
    ((((h.base.drift j).trans hb).ease hs).change_ref fun t ht => ?_)
  obtain ⟨m, hm⟩ := hp t
  simp only [G_diff]
  refine ((h.tone j ht).act hm.toTempo (h.pulse_extra j hm)
    (.of_forall ?_) (fun x ξ => (h.beat_est j hm x ξ).2.2.slice.mono ?_)).trans ?_
  · intro _ z
    simp [bass,tune,rowId_apply]
  · ugrow [Freq.tame.nz]
  · ugrow [Freq.tame.nz]

theorem jump (hp : Pace v δ j u e M) (ht : Ev (t ∈ propCap)) :
    Price v.c e (C u t - C 0 t) (R*M) := by
  refine (h.jump_drift j hp).run (h.stays j) (.of_forall zero_mem_propCap) ht ?_
  refine ((((h.chord_jump j).ease (light_fence h.valid)).trans
    (by ugrow [(hp 0).choose_spec.lower]))).congr ?_
  filter_upwards [h.initial j, h.base.initial j] with _ h g
  rw [Pi.sub_apply,h,g]

open Chart
private theorem at_base (ht : Ev (t ∈ propCap)) :
    Bulk (age v.c t) rafters e (C 0 t - op capFreq 0 (v.bass j t)) ε := by
  refine ((h.base_price j ht e).widen (fence_rafters h.valid)).sub_trans ?_
  have ha : Shell v.c 1 1 (v.bass j t) := (h.tone j ht).shell
  have hc := (((ha.price 0).wide h.valid).sub (ha.wide 0)).crate
  refine ⟨hc, ?_⟩
  cases e
  · exact (ha.dust 0).pay Freq.tame.inv
  · exact Dust.pay (dust_vec hc (ha.dust 0).point) (Freq.tame.inv.mul tame_noise.inv)

private theorem close_op (hp : Pace v δ j u .op M)
    (ht : Ev (t ∈ propCap)) {A : Hy ℝ} (hA : R*M ≲ₛ A) (hB : ε ≲ₛ A) :
    OBd subpow 1 1 (shadowError v.c v.d capFreq N j (v.z δ j u) t) A := by
  have hb := h.valid.age_subpow (in_interval_small (ht.mono fun h => cap_sub h))
  exact (((h.jump j hp ht).wide h.valid).trans hA |>.sub_trans
    (((h.at_base j ht).mono hb).trans hB)).ob

theorem shadow [BridgeAPI] [SliceFeeAPI] :
    Shadow v.c v.d j δ u ((v.stage δ).state u j) where
  soft ht := h.close_op j (h.pace j) ht (by dgrow [freq_hints])
    (by dgrow [freq_hints, freq_le h.upper.le])
  boost hb _ ht := h.close_op j (h.boost_pace j hb) ht
    (by dgrow [freq_hints, freq_large h.pos]) (by dgrow [freq_hints])
  hs hs _ ht :=
    ((((h.jump j (h.fast j hs) ht).wide h.valid).sharpen (by ugrow [fee_radius h.pos])).sub_trans
      (h.at_base j ht)).hb

end Active

end Venue

end

section
namespace Venue

open Ultra Micro

theorem makeShadowKit [Duhamel] [Wave.Data] [TransportAPI] [HardAPI] [PacketAPI] [SymbolAPI]
    [DuhamelAPI] [TravelAPI] [Wave.API] [Wave.CenterAPI] [EgorovAPI] [BridgeAPI] [SliceFeeAPI] :
    ShadowKit where
  bounds h j := h.shadow j

end Venue
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Venue.makeShadowKit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
