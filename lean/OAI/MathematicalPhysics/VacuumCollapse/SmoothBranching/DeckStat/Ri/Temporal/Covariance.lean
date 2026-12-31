module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal.Annulus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Bulk

/-!
# Covariance for the time tilt

With the effective evolution in the deformation parameter also known
for the actual fields, it remains to verify the preservation of
accurate covariance. Our effective generator and density satisfy an
identity at symbol level. We deduce

* the energy bound needed for stability,
* the operator equation, including the Hilbert-Schmidt rate.

Then the comparison is by Duhamel as for the horizontal evolution.
We also check the covariance formula for the final synthesis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Micro Stat Stat.D Set
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 3
local notation "N" => Freq.N
local notation "K" => capFreq
local notation "wide" => freqBall 3 K

variable {I J M : Type}

theorem crate_op (R t : ℝ) [Fintype I] (f : MSym 3 I J) :
    Crate (freqBall 3 R) (op R t f) := by
  rw [op_eq_crateOp]
  exact crateOp_crate ..

variable [Freq] {β : Budget} {r σ A B u s : Hy ℝ} {L : ℕ}
  {T T' T'' : Hy (FOp 3 I J)} {U U' : Hy (FOp 3 J M)}

/-- Two-rate error (`σ` with soft losses in operator norm,
1/N with budget in normalized Hilbert–Schmidt). -/
structure Price (β : Budget) (σ : Hy ℝ) (T : Hy (FOp 3 I J)) : Prop where
  operator : Bulk subpow wide .op T σ
  hs : Bulk β wide .hs T N⁻¹

abbrev BoundOp (β : Budget) (T : Hy (FOp 3 I J)) : Prop :=
  Bulk β wide .op T 1

namespace Price

theorem congr (h : Price β σ T) (e : Ev (T = T')) : Price β σ T' :=
  ⟨h.operator.congr e, h.hs.congr e⟩

theorem add (h : Price β σ T) (g : Price β σ T') : Price β σ (T + T') :=
  ⟨h.operator.add g.operator, h.hs.add g.hs⟩

theorem sub_trans (h : Price β σ (T - T')) (g : Price β σ (T' - T'')) :
    Price β σ (T - T'') :=
  ⟨h.operator.sub_trans g.operator, h.hs.sub_trans g.hs⟩

theorem star (h : Price β σ T) : Price β σ (adj T) :=
  ⟨h.operator.star, h.hs.star⟩

theorem after [Finite J] [Finite M] (h : Price β σ U) (hb : β ≤ subpow)
    (g : BoundOp β T) : Price β σ (U ∘ₗ T) :=
  ⟨(h.operator.comp (g.mono hb)).trans (by ugrow []), (h.hs.comp g).trans (by ugrow [])⟩

theorem before (h : Price β σ T) (hb : β ≤ subpow) (g : BoundOp β U) :
    Price β σ (U ∘ₗ T) :=
  ⟨((g.mono hb).comp_right h.operator).trans (by ugrow []),
   (g.comp_right h.hs).trans (by ugrow [])⟩

theorem replace [Finite J] [Finite M] (h : Price β σ (U - U')) (g : Price β σ (T - T'))
    (hb : β ≤ subpow) (ht : BoundOp β T) (hu : BoundOp β U') :
    Price β σ (U ∘ₗ T - U' ∘ₗ T') := by
  refine ((h.after hb ht).add (g.before hb hu)).congr (.of_forall ?_)
  intro _
  rw [LinearMap.sub_comp, LinearMap.comp_sub, sub_add_sub_cancel]

theorem error (h : Price β σ T) (hσ : σ ≺ₛ 1) : Error β T := by
  obtain ⟨a, ha, g⟩ := h.operator.ob
  exact ⟨⟨a, ha, (g.trans_strict hσ).little⟩, h.hs.hb.trans (by
    unfold noiseWeight
    ugrow [Freq.scale.pos])⟩

theorem coarse (h : Price β σ T) (hσ : σ ≺ₛ 1) : BoundOp β T := by
  obtain ⟨a, ha, g⟩ := h.operator.ob
  exact ⟨h.operator.crate, ⟨a, ha, β.of_bound (g.trans_strict hσ).strict.bound⟩⟩

end Price

/-- Costs, scales and expansion order sufficient for the two-rate estimate. -/
structure Bid (β : Budget) (r σ : Hy ℝ) (L : ℕ) : Prop extends Depth r L where
  slow : 1 ≲[β] r
  budget : β ≤ subpow
  small : σ ≺ₛ 1
  rate : r / N ≲ₛ σ

theorem Bid.inv_rate (c : Bid β r σ L) : N⁻¹ ≲ₛ σ :=
  .trans (by ugrow [c.slow.mono c.budget]) c.rate

theorem wide_card : (fun [_] => ((freqBall 3 K).card : ℝ)) ≲ₛ N ^ (300 : ℝ) := by
  have h : Ev (1 ≤ K) := Freq.huge.one_lt.mono fun hn => one_le_pow₀ hn.le
  apply Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _))
    (h.mono fun hk => card_freqBall_le' hk))
  unfold capFreq
  ugrow [Freq.scale.pos]

theorem wide_rank (I : Type) : Real.sqrt (hatch wide I).ncard ≲ₛ N ^ (150 : ℝ) := by
  simp only [hatch, ncard_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    ncard_coe_finset]
  have h : Ev (0 ≤ ((freqBall 3 K).card : ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [h, wide_card, Freq.scale.pos]

theorem cheap_hs [Finite I] (h : Bulk subpow wide .op T (N ^ (-200 : ℝ))) :
    Bulk β wide .hs T N⁻¹ := by
  obtain ⟨a, ha, g⟩ := h.ob.vec_in_one (h.crate.mono Box.inp) (.of_forall (finite_hatch ..))
  have h' : a ≺ₛ N⁻¹ * (noiseWeight N)⁻¹ := by
    unfold noiseWeight
    fgrow [g, wide_rank I, Freq.scale.pos, Freq.large]
  exact ⟨h.crate, ⟨a, ha, β.of_bound h'.strict.bound⟩⟩

theorem Bid.cheap [Finite I] (c : Bid β r σ L) (h : Bulk subpow wide .op T (N ^ (-200 : ℝ))) :
    Price β σ T :=
  ⟨h.trans (by fgrow [c.inv_rate, Freq.scale.pos, Freq.large]), cheap_hs h⟩

/-! ## Pricing symbolic errors -/

variable {W : Hy ℝ} {m : Hy (X → ℝ)}

omit [Freq] in
theorem hatch_wide (R : ℝ) (J : Type) : hatch (freqBall 3 R) J = portBox R := by
  ext
  simp [hatch, portBox]

def rim (n w : ℝ) : Finset (Λ 3) :=
  (freqBall 3 (w * n)).filter fun k => brk (freq k) ∈ Icc (n/w) (w*n)

omit [Freq] in
theorem hatch_rim (n w : ℝ) (J : Type) : hatch (rim n w) J = Rf.ann w n := by
  ext
  simp only [hatch, rim, mem_prod, Finset.mem_coe, Finset.mem_filter, mem_freqBall,
    mem_univ, and_true, Rf.mem_ann]
  exact and_iff_right_of_imp fun h => (norm_le_brk _).trans h.2

theorem Width.light (hw : Width β W) : LightGate β (rim N W) := by
  apply LightGate.of_freq
  intro k hk
  have h : Ev (‖freq k‖ ≤ W * N) := hk.mono fun h =>
    mem_freqBall.mp (Finset.mem_filter.mp h).1
  exact .norm_of_le h (by ugrow [hw.cost])

variable [Fintype I] [Fintype J] [Fintype M]

/-- Slice quantization as a linear map. -/
def stamp [UIdx] (u s : ℝ) : MS I J →ₗ[ℂ] FOp 3 I J where
  toFun f := op K 0 (slice f u s)
  map_add' _ _ := map_add (op K 0) _ _
  map_smul' c _ := map_smul (op K 0) c _

namespace OnRing

variable {f : Hy (MS I J)}

theorem bulk [SymbolAPI] (hf : OnRing β u s r A f)
    (hb : β ≤ subpow) (hr : Scale r) (hA : Tame A) :
    Bulk β wide .op (stamp u s f) A :=
  ⟨.of_forall (crate_op ..), hf.ball.left_op Freq.scale hr hA hb⟩

theorem hs [HardAPI] (hf : OnRing β u s r A f)
    (hb : β ≤ subpow) (hr : Gap N r) (hA : Tame A)
    (hm : OTor β m 1)
    (g : ∀ x ξ : Hy X, ‖slice f u s (x, ξ)‖ ≲[β] m x / N) :
    Bulk β wide .hs (stamp u s f) N⁻¹ := by
  obtain ⟨W, hw, hc⟩ := hf.width
  let P : Hy (FOp 3 I J) := gop K (rim N W) 0 (slice f u s)
  have clip : DustOp (stamp u s f - P) := by
    simp only [P, gop_eq, crateOp_eq, hatch_rim]
    exact hw.clip hb hr (hf.band hb hr.slow hA).reg hc (.of_forall id) (hw.sub hb I)
  have slim : Bulk β (rim N W) .hs P N⁻¹ := by
    apply Bulk.left_hs hw.light K
    intro k _
    refine (hm.dom_mul (s := N⁻¹) (hf.ball.per.mono fun h => h _) ?_
      (fun x => (g x _).trans (by ugrow []))).trans (by ugrow [])
    filter_upwards [hf.cd (hr.slow.pos.mono fun h => h.ne') 1] with i hd
    exact continuous_iff_continuousAt.mpr fun x => (hd x _).continuousAt.comp
      (f := fun x => (u, s, x, freq k))
      (continuousAt_const.prodMk (continuousAt_const.prodMk
        (continuousAt_id.prodMk continuousAt_const)))
  have wide_ok : Ev (Crate wide P) := by
    filter_upwards [slim.crate, hw.sub hb I, hw.sub hb J] with i hp hi hj
    apply hp.mono <;> rwa [hatch_rim, hatch_wide]
  have loss : Bulk subpow wide .op (stamp u s f - P) (N ^ (-200 : ℝ)) :=
    ⟨wide_ok.mono fun h => (crate_op ..).sub h, clip.pay (tameN _)⟩
  simpa only [sub_add_cancel] using (cheap_hs (β := β) loss).add ⟨wide_ok, slim.hb⟩

theorem priced [HardAPI] [SymbolAPI] (hf : OnRing β u s r N⁻¹ f)
    (c : Bid β r σ L) : Price β σ (stamp u s f) := by
  have hm : OTor β (fun _ : X => (1:ℝ)) 1 :=
    OTor.of_bound (.of_forall (fun _ _ => rfl)) (.of_forall continuous_const)
      (fun _ => by ugrow [])
  exact ⟨((hf.bulk c.budget c.sep.slow Freq.tame.inv).mono c.budget).trans c.inv_rate,
    hf.hs c.budget c.sep Freq.tame.inv hm
      (fun x ξ => (hf.full x ξ).sliced.val.trans (by ugrow []))⟩

theorem faster {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (Z → E)}
    (hf : OnRing β u s 1 A f) (c : Bid β r σ L) : OnRing β u s r A f :=
  ⟨hf.per, fun x _ _ hl => (hf.jet x hl).rate oneNZ c.slow⟩

theorem eye [DecidableEq J] {f : Hy (Z → ℝ)} (hf : OnRing β u s r A f) :
    OnRing β u s r A (eye J f) :=
  ⟨hf.per.mono Per.eye, fun x _ _ hl => (hf.jet x hl).eye_cost⟩

theorem star (hf : OnRing β u s r A f) : OnRing β u s r A (fun y => (f y)ᴴ) :=
  ⟨hf.per.mono fun h => h.map _, fun x _ _ hl => (hf.jet x hl).conjTranspose⟩

theorem mat {g : Hy (MS M I)} (hf : OnRing β u s r 1 f) (hg : OnRing β u s r 1 g) :
    OnRing β u s r 1 (fun y => f y * g y) :=
  ⟨(hf.per.and hg.per).mono (fun h => h.1.mul h.2),
    fun x ξ _ hl => ((hf.jet x hl).mat (hg.full x ξ)).mono (by ugrow [])⟩

theorem bounded [SymbolAPI] (hf : OnRing β u s r 1 f) (c : Bid β r σ L) :
    BoundOp β (stamp u s f) :=
  hf.bulk c.budget c.sep.slow Tame.one

end OnRing

/-! ## Products -/

namespace Bid

variable [SymbolAPI] (c : Bid β r σ L)
include c

theorem taylor {f : Hy (MS J M)} {g : Hy (MS I J)}
    (hf : Band N r N (slice f u s)) (hg : Band N r N (slice g u s))
    (hc : Concentrated N (slice f u s) ∨ Concentrated N (slice g u s)) (t : ℝ) :
    Price β σ (stamp u s f ∘ₗ op K t (slice g u s) -
      stamp u s (tail t L 0 f g)) := by
  apply c.cheap
  change Bulk _ _ _ (_ ∘ₗ _ - op K 0 (slice (tail t L 0 f g) u s)) _
  simp only [tail_slice]
  exact ⟨.of_forall (((crate_op ..).comp (crate_op ..)).sub (crate_op ..)),
    (hf.op_comp hg c.sep Freq.tame Freq.tame hc 0 t 0 (L+1)).trans
      (by fgrow [c.deep, Freq.scale.pos, Freq.large])⟩

theorem basic_product [HardAPI] {f : Hy (MS J M)} {g : Hy (MS I J)}
    (hf : OnRing β u s 1 1 f) (hg : OnRing β u s 1 1 g) (t : ℝ) :
    Price β σ (stamp u s f ∘ₗ op K t (slice g u s) -
      stamp u s (fun y => f y * g y)) := by
  have hn : 1 ≲[β] N := β.of_bound Freq.large.strict.bound
  refine (c.taylor
    (((hf.mono hn).faster c).band c.budget c.sep.slow Freq.tame)
    (((hg.mono hn).faster c).band c.budget c.sep.slow Freq.tame)
    (.inl (hf.compact c.budget).concentrated) t).sub_trans ?_
  have ht : OnRing β u s 1 N⁻¹ (tail t L 1 f g) :=
    ⟨(hf.per.and hg.per).mono (fun h => h.1.tail h.2 _ _ _),
     fun x ξ _ hl => ((hf.jet x hl).tail_le (hg.full x ξ) oneNZ (.refl _) hn t L 1).mono
      (by ugrow [])⟩
  refine ((ht.faster c).priced c).congr (.of_forall ?_)
  intro _
  rw [← map_sub, tail_eq _ _ _ (Nat.zero_le L), term_zero]
  simp only [Pi.sub_def, add_sub_cancel_left]

end Bid

theorem adj_stamp [UIdx] (u s : ℝ) (f : MS I J) :
    adj (stamp u s f) = op K 1 (slice (fun y => (f y)ᴴ) u s) := by
  simpa only [sub_zero] using! adj_op K 0 (slice f u s)

/-- The target covariance for the synthesis. -/
def output [DecidableEq J] (q : Z → ℝ) (H : MS J I) : MS I I :=
  fun y => H y * eye J q y * (H y)ᴴ

namespace Readout

variable [DecidableEq J] {q : Hy (Z → ℝ)} {f H : Hy (MS J I)}

theorem target (hf : Readout β u s r q H f) :
    OnRing β u s 1 1 (output q H) :=
  (hf.principal.mat hf.density.eye).mat hf.principal.star

theorem send [HardAPI] [SymbolAPI] (hf : Readout β u s r q H f)
    (c : Bid β r σ L)
    {Ω : Hy Type} {Y : Family (Op Ω (Λ 3 × J))}
    (hy : Price β σ (gramOp Y - stamp u s (eye J q))) :
    Price β σ (gramOp (stamp u s f ∘ₗ Y) - stamp u s (output q H)) := by
  have p := hf.principal
  have den := hf.density.eye (J := J)
  have cf := hf.actual.bounded c
  have err : Price β σ (stamp u s f - stamp u s H) := by
    simp only [← map_sub]
    exact hf.error.priced c
  have err' := err.star
  simp only [adj_sub] at err'
  have cy : BoundOp β (gramOp Y) := by
    simpa only [sub_add_cancel] using (hy.coarse c.small).add ((den.faster c).bounded c)
  have one := (err.replace hy c.budget cy ((p.faster c).bounded c)).sub_trans
    (c.basic_product p den 0)
  have two := one.replace err' c.budget cf.star (((p.mat den).faster c).bounded c)
  refine ((two.sub_trans (T'' := stamp u s (output q H)) ?_).congr ?_)
  · simp only [adj_stamp]
    exact c.basic_product (p.mat den) p.star 1
  · filter_upwards [cf.boxed] with i h
    rw [gram_comp Y h]
    rfl

end Readout

/-! ## The generator -/

def duo (L : ℕ) (f v : MS J J) : MS J J :=
  tail 0 L 0 f v + tail 1 L 0 v (fun y => (f y)ᴴ)

theorem Bid.dual [SymbolAPI] (c : Bid β r σ L) {f v : Hy (MS J J)}
    (hf : OnRing β u s r N f) (hv : Band N r N (slice v u s)) :
    Price β σ (action (stamp u s f) (stamp u s v) - stamp u s (duo L f v)) := by
  have i := c.taylor (hf.band c.budget c.sep.slow Freq.tame) hv
    (.inl (hf.compact c.budget).concentrated) 0
  have j := c.taylor hv (hf.star.band c.budget c.sep.slow Freq.tame)
    (.inr (hf.star.compact c.budget).concentrated) 1
  refine (i.add j).congr (.of_forall ?_)
  intro _
  rw [sub_add_sub_comm, ← adj_stamp, ← map_add]
  rfl

omit [Freq] [Fintype J] in
theorem action_add_left (g h v : FOp 3 J J) :
    action (g + h) v = action g v + action h v := by
  change (g + h) ∘ₗ v + v ∘ₗ adj (g + h) = _
  rw [LinearMap.add_comp, adj_add, LinearMap.comp_add, add_add_add_comm]
  rfl

/-- Also envelope costs for a perturbed generator. -/
structure Velocity (r σ : Hy ℝ) (m : Hy (X → ℝ)) (L : ℕ) : Prop
    extends Bid sharp r σ L where
  scales : Scales sharp r m L
  tor : OTor sharp m 1

variable [DecidableEq J] {p g q : Hy (Z → ℝ)} {b G : Hy (MS J J)}

namespace Tempo

variable (t : Tempo sharp r m p b g) (c : Velocity r σ m L)
include t c

theorem high (hu : Ev (|u| < 2)) :
    OnRing sharp u s r N (imaginary J p) := by
  have h := (t.phase.ring (s := s) hu).faster c.toBid
  exact ⟨h.per.mono Per.skew, fun x _ _ hl => (h.jet x hl).skew⟩

theorem on_gen (hu : Ev (|u| < 2)) :
    OnRing sharp u s r N (gen p b) := by
  have h := high (s := s) t c hu
  have v := (t.bulk.ring (s := s) hu).mono c.scales.unit
  exact ⟨(h.per.and v.per).mono (fun h => h.1.add h.2),
    fun x _ _ hl => (h.jet x hl).add (v.jet x hl)⟩

variable [SymbolAPI]

theorem action_cost (hu : Ev (|u| < 2)) (hn : Band N r N (slice (eye J q) u s)) :
    Price sharp σ (action (stamp u s (gen p b)) (stamp u s (eye J q)) -
      stamp u s (covTerms L p b q)) := by
  refine ((c.dual (t.high c hu) hn).add
    (c.dual ((t.bulk.ring hu).mono c.scales.unit) hn)).congr (.of_forall ?_)
  intro _
  rw [sub_add_sub_comm, ← action_add_left, ← map_add, ← map_add]
  rfl

variable [HardAPI]

theorem approx (hu : Ev (|u| < 2)) (hp : Ev (Per q))
    (hq : ∀ x ξ : Hy X, At sharp (u, s, x, ξ) 1 1 q)
    (hn : Band N r N (slice (eye J q) u s)) :
    Price sharp σ (action (stamp u s (gen p b)) (stamp u s (eye J q)) -
      stamp u s (eye J (source p g q))) := by
  refine (t.action_cost c hu hn).sub_trans ?_
  simp only [← map_sub]
  let f : Hy (MS J J) := covTerms L p b q - eye J (source p g q)
  have hf : OnRing sharp u s r (r / N) f := by
    constructor
    · filter_upwards [t.phase.per, t.bulk.per, t.drift.per, hp] with i h h' h'' hp
      exact (h.covTerms_per h' hp L).sub (h.source_per h'' hp).eye
    intro x ξ l hl
    exact (t.cov_cost (z := (u, s, x, ξ)) c.scales hu hl (hq x ξ)).mono (by ugrow [c.scales.high x])
  have ht := c.sep.slow.tame.div Freq.tame
  refine ⟨((hf.bulk c.budget c.sep.slow ht).mono c.budget).trans c.rate,
    hf.hs c.budget c.sep ht c.tor (fun x ξ => ?_)⟩
  exact (t.cov_cost (z := (u, s, x, ξ)) c.scales hu .one (hq x ξ)).sliced.val.trans (by ugrow [])

omit t c [HardAPI] [SymbolAPI] in
theorem identity [UIdx] (u s : ℝ) (f : MS J J) :
    action (stamp u s f) (stamp u s (eye J (fun _ => 1))) =
      stamp u s f + adj (stamp u s f) := by
  have e : slice (eye J (fun _ => 1)) u s = 1 := funext fun _ => one_smul ℝ _
  let v := stamp u s f
  change v ∘ₗ op K 0 (slice _ _ _) + op K 0 (slice _ _ _) ∘ₗ adj v = v + adj v
  rw [e, op_one, hard_eq]
  have h : Box (portBox K) (portBox K) v := box_op ..
  exact congrArg₂ _ h.inp h.adjoint.out

/-- Energy bound by taking the very same operator equation on
the constant density 1. -/
theorem energy (hu : Ev (|u| < 2)) :
    BoundOp sharp (stamp u s (gen p b) + adj (stamp u s (gen p b))) := by
  have h := t.approx c (s := s) (q := fun _ => 1) hu
    (.of_forall (fun _ _ => rfl)) (fun _ _ => .const (by ugrow []))
    (.const (by fgrow [Freq.large]) Freq.tame)
  have e [UIdx] : source p g (fun _ => 1) = g := funext (source_one p g)
  simp only [identity, e] at h
  simpa only [sub_add_cancel] using
    (h.coarse c.small).add ((((t.drift.ring (s := s) hu).faster c.toBid).eye).bounded c.toBid)

end Tempo

/-! ## Comparison -/

local notation "intv" => Icc (0:ℝ) 1

omit [Freq] in
theorem axis {u : ℝ} (hu : u ∈ intv) : cone u 0 :=
  ⟨hu, by rw [abs_zero]; exact sub_nonneg.mpr hu.2⟩

structure Stable (R : Hy (ℝ → FOp 3 J J)) : Prop where
  gen : Ev (FGenOn intv (hatch wide J) R)
  energy ⦃u : Hy ℝ⦄ : Ev (u ∈ intv) → BoundOp sharp (R u + adj (R u))

/-- Covariance transport through two-rate error, in the deformation parameter. -/
def Turning (σ : Hy ℝ) (R C : Hy (ℝ → FOp 3 J J)) : Prop :=
  ∃ C' : Hy (ℝ → FOp 3 J J), Ev (OpDerivOn intv C C') ∧
    ∀ u : Hy ℝ, Ev (u ∈ intv) →
      Ev (Crate wide (C u)) ∧ Price sharp σ (C' u - action (R u) (C u))

variable {R C D : Hy (ℝ → FOp 3 J J)}

omit [Fintype J] [DecidableEq J] in
theorem Turning.drift (h : Turning σ R C) :
    ∃ C' : Hy (ℝ → FOp 3 J J),
      Drift subpow wide intv .op R C C' σ ∧ Drift sharp wide intv .hs R C C' N⁻¹ :=
  let ⟨C', der, g⟩ := h
  ⟨C', ⟨der, fun _ hu => (g _ hu).1, fun _ hu => (g _ hu).2.operator⟩,
    ⟨der, fun _ hu => (g _ hu).1, fun _ hu => (g _ hu).2.hs⟩⟩

omit [DecidableEq J] in
theorem Turning.run [Later] (h : Turning σ R C) (g : Turning σ R D)
    (k : Stays sharp wide intv R)
    (hz : Price sharp σ (C 0 - D 0)) : Price sharp σ (C 1 - D 1) := by
  obtain ⟨_, ho, hh⟩ := h.drift
  obtain ⟨_, go, gh⟩ := g.drift
  have h0 : Ev (0 ∈ intv) := .of_forall ⟨le_rfl, zero_le_one⟩
  have h1 : Ev (1 ∈ intv) := .of_forall ⟨zero_le_one, le_rfl⟩
  exact ⟨(ho.sub go).run (k.mono sharp_le) h0 h1 hz.operator, (hh.sub gh).run k h0 h1 hz.hs⟩

/-- Quantized operator for each deformation parameter. -/
def thread [UIdx] (f : MS J J) (u : ℝ) : FOp 3 J J := stamp u 0 f

omit [DecidableEq J] in
theorem thread_der (hf : ∀ u : Hy ℝ, Ev (u ∈ intv) →
    Ev (∀ x ξ : X, ContDiffAt ℝ 1 G (u, 0, x, ξ))) :
    Ev (OpDerivOn intv (thread G) (thread (du G))) := by
  have h : Ev (∀ u ∈ intv, ∀ x ξ : X, ContDiffAt ℝ 1 G (u, 0, x, ξ)) :=
    ev_forall.mpr fun u => ev_imp.mpr (hf u)
  filter_upwards [h] with i h
  refine .of_entry (fun k l u hu => HasDerivAt.hasDerivWithinAt ?_)
    (portBox_finite K) (fun _ _ => (box_op ..).inp) (fun _ _ => (box_op ..).inp)
  have a := mat_along (f := G) K 0 0 u
  simp only [mul_zero, sub_zero, zero_smul] at a
  exact a (h u hu) k l

variable [HardAPI] [SymbolAPI]

theorem Orchestrated.stable (o : Orchestrated r m G q) (c : Velocity r σ m L) :
    Stable (thread G) := by
  obtain ⟨p, b, g, t, e, -⟩ := o
  have hd := thread_der (fun u hu =>
    (t.on_gen c (hu.mono fun h => (axis h).time)).cd c.scales.ne 1)
  constructor
  · filter_upwards [e, hd] with i e hd
    rw [e]
    exact ⟨isPreconnected_Icc, finite_hatch .., fun _ => crate_op ..,
      fun k l u hu => (hd.entry k l u hu).continuousWithinAt⟩
  intro u hu
  refine (t.energy (s := 0) c (hu.mono fun h => (axis h).time)).congr ?_
  filter_upwards [e] with i e using by rw [e]; rfl

theorem Orchestrated.turning (o : Orchestrated r m G q) (c : Velocity r σ m L)
    (hq : ∀ u : Hy ℝ, Ev (u ∈ intv) → OnRing sharp u 0 1 1 q) :
    Turning σ (thread G) (thread (eye J q)) := by
  obtain ⟨p, b, g, t, e, eq⟩ := o
  refine ⟨_, thread_der (fun u hu => (hq u hu).eye.cd oneNZ 1),
    fun u hu => ⟨.of_forall (crate_op ..), ?_⟩⟩
  have v := hq u hu
  have err := t.approx c (hu.mono fun h => (axis h).time) v.per v.full
    (((v.eye.faster c.toBid).mono c.scales.unit).band c.budget c.sep.slow Freq.tame)
  refine Price.congr ⟨err.operator.sub_symm, err.hs.sub_symm⟩ ?_
  filter_upwards [e, eq, hu, v.cd oneNZ 1] with i e eq hu hd
  have h : slice (du (eye J q)) u 0 = slice (eye J (source p g q)) u 0 := by
    funext ⟨x, ξ⟩
    change du (eye J q) (u, 0, x, ξ) = source p g q (u, 0, x, ξ) • 1
    rw [← eq _ (axis hu)]
    exact joint_out ((hd x ξ).differentiableAt one_ne_zero) _ _
  rw [e]
  exact congrArg (· - _) (congrArg (op K 0) h.symm)

/-! ## Turning for the actual state -/

section
omit [HardAPI] [SymbolAPI] [DecidableEq J]

omit [Fintype J] in
theorem noise_columns {Y : Family (Op NoiseSlot (Λ 3 × J))}
    (out : Ev (OutSupp (hatch wide J) Y))
    (hc : ∀ i : Family NoiseSlot, OBall subpow 1 (Y (unit i)) A) :
    Loud subpow wide Y (N ^ 12 * A) := by
  refine ⟨out, .of_ap_one fun x hx => ?_⟩
  have h (i : Family NoiseSlot) : ‖x i‖ ≲ₛ 1 := by simpa using hx.coord i
  refine ((RBall.hsum_const (s := Finset.univ) (f := fun i => x i • Y (unit i))
    (fun i _ => (hc i).smul (h i))).congr (.of_forall ?_)).trans ?_
  · intro _
    simp only [← map_smul, ← map_sum, sum_unit, Finset.coe_univ]
    exact congrArg Y (funext fun i => projOp_mem _ (mem_univ i))
  · simp only [Finset.card_univ, one_mul]
    exact (.mul (.trans (.of_le (.of_forall (Nat.cast_nonneg _)) noise_card) (by ugrow []))
      (.refl _))

/-- Stack the Fourier transforms of all fields (within the cutoff). -/
def bank [UIdx] (z : NoiseSlot → Field J) : Op NoiseSlot (Λ 3 × J) :=
  projOp (portBox K) ∘ₗ liftK fun k i => vanalyze (z i) k

omit [Fintype J] in
theorem bank_out [UIdx] (z : NoiseSlot → Field J) :
    OutSupp (hatch wide J) (bank z) := by
  rw [hatch_wide]
  exact outSupp_projOp.comp _

omit [Fintype J] in
theorem bank_unit [UIdx] (z : NoiseSlot → Field J) (i : NoiseSlot) :
    bank z (unit i) = projOp (portBox K) (vanalyze (z i)) :=
  congrArg (projOp _) (funext fun k => mat_liftK (fun k i => vanalyze (z i) k) k i)

omit [Fintype I] in
theorem bank_input [UIdx] (z : NoiseSlot → Field J) (f : MS J I) (u s : ℝ) (i : NoiseSlot) :
    stamp u s f (bank z (unit i)) = stamp u s f (vanalyze (z i)) := by
  rw [bank_unit]
  exact DFunLike.congr_fun (box_op ..).inp _

attribute [irreducible] bank

theorem small_column {w : Hy (Field J)} (hp : Ev (TPer w)) (hc : Ev (Continuous w))
    (ha : ∀ x : Hy X, ‖w x‖ ≲ₛ A) :
    OBall subpow 1 (projOp (portBox K) (vanalyze w)) A :=
  ((RBd.of_ball (.of_forall (bd_projOp ..))).ap (OTor.of_bound hp hc ha).vanalyze_cost).trans
    (by ugrow [])

def aboard [UIdx] (h : X → ℝ) (z : NoiseSlot → Track J) (u : ℝ)
    (i : NoiseSlot) : Field J := atGraph h (z i) u 0

variable {h : Hy (X → ℝ)} {z v : Family (NoiseSlot → Track J)}

theorem bank_field [Later] {w : Family (NoiseSlot → Field J)}
    (g : ∀ i : Family NoiseSlot, Working (w i)) :
    Loud subpow wide (bank w) (N ^ 12 * N ^ (30 : ℝ)) := by
  refine noise_columns (.of_forall (bank_out _)) (fun i => ?_)
  have t := (g i).safe.reg
  simp only [bank_unit]
  exact small_column t.per ((t.cd 1).mono ContDiff.continuous) (fun x => ((g i).size x).mono sharp_le)

theorem bank_rate [UIdx] {h : X → ℝ} {z v : NoiseSlot → Track J}
    (g : ∀ i, Path (z i) (v i)) (hh : ContDiff ℝ 1 h) :
    OpDerivOn intv (fun u => bank (aboard h z u))
      (fun u => bank (fun i => times h (aboard h v u i))) := by
  refine .of_entry (fun k i u _ => HasDerivAt.hasDerivWithinAt ?_) finite_univ
    (fun _ _ => inSupp_univ _) (fun _ _ => inSupp_univ _)
  simp only [mat, bank_unit]
  by_cases hk : k ∈ portBox K
  · simp only [projOp_mem _ hk]
    simpa only [mul_zero, sub_zero, zero_smul] using! (g i).graph_der hh 0 0 u k
  · simp only [projOp_notMem _ hk]
    exact hasDerivAt_const _ _

theorem bank_error {w d : Family (NoiseSlot → Field J)}
    (p : ∀ i : Family NoiseSlot, Ev (TPer (d i))) (dc : ∀ i : Family NoiseSlot, Ev (Continuous (d i)))
    (e : ∀ (i : Family NoiseSlot) (x : Hy X), ‖(d i - act K 0 (slice G u 0) (w i)) x‖ ≲ₛ A) :
    Loud subpow wide (bank d - thread G u ∘ₗ bank w) (N ^ 12 * A) := by
  refine noise_columns (.of_forall ((bank_out _).sub ((crate_op ..).out.comp _))) (fun i => ?_)
  refine (small_column ?_ ?_ (e i)).congr (.of_forall ?_)
  · exact (p i).mono fun hp => hp.sub (by rw [act_apply]; exact tper_vsynth _)
  · exact (dc i).mono fun hc => hc.sub (by
      rw [act_apply]
      exact continuous_vsynth (((box_op ..).out.write _).finSupp (portBox_finite _)).summable)
  intro _
  rw [map_sub, vanalyze_act, map_sub, LinearMap.sub_apply, LinearMap.comp_apply, thread,
    bank_input, bank_unit]
  exact congrArg (_ - ·) (DFunLike.congr_fun (box_op ..).out _)

end

variable [Later] [PacketAPI] {h : Hy (X → ℝ)} {z v : Family (NoiseSlot → Track J)}
  {F : Hy (MS J J)}

theorem Motion.turning (mo : Motion r L h) (c : Bid sharp r σ L)
    (hf : Driven r L h F F) (mv : ∀ i : Family NoiseSlot, Moving h (z i) (v i))
    (hi : ∀ i : Family NoiseSlot, Starts F (z i) (v i)) :
    Turning σ (thread (tip h F)) (fun u => gramOp (bank (aboard h z u))) := by
  let Y : Family (ℝ → Op NoiseSlot (Λ 3 × J)) := fun u => bank (aboard h z u)
  let Y' : Family (ℝ → Op NoiseSlot (Λ 3 × J)) :=
    fun u => bank (fun i => times h (aboard h v u i))
  refine ⟨fun u => gramPrime (Y u) (Y' u), ?_, fun u hu => ?_⟩
  · have hp : Ev (∀ i, Path (z i) (v i)) := ev_forall'.mpr fun i => (mv i).path
    filter_upwards [hp, mo.cd] with n hp hh
    exact gram_deriv (bank_rate hp hh) (finite_hatch ..) (fun _ _ => bank_out _) (fun _ _ => bank_out _)
  have hc := hu.mono axis
  have g := bank_field (w := aboard h z u) (fun i => (mv i).w hc)
  have vd := fun i => ((mv i).d hc).safe.reg
  have d : Loud subpow wide (Y' u - thread (tip h F) u ∘ₗ Y u) (N ^ 12 * N ^ (-440 : ℝ)) := by
    refine bank_error ?_ ?_ (fun i x => (mo.advance hf (mv i) (hi i) hc x).mono sharp_le)
    · exact fun i => (mo.tper.and (vd i).per).mono fun h => h.1.map₂ h.2 (· • ·)
    · exact fun i => (mo.cd.and ((vd i).cd 1)).mono fun h => h.1.continuous.smul h.2.continuous
  refine ⟨(g.cross g).crate, c.cheap ?_⟩
  have hb [UIdx] : Boxed (thread (tip h F) u) :=
    (crate_op ..).boxed (finite_hatch ..) (finite_hatch ..)
  refine Bulk.congr (T := gramPrime (Y u) (Y' u - thread (tip h F) u ∘ₗ Y u)) ?_
    (.of_forall (fun [_] => (gram_defect _ _ hb).symm))
  exact ((d.cross g).trans (by fgrow [Freq.large, Freq.scale.pos])).add
    ((g.cross d).trans (by fgrow [Freq.large, Freq.scale.pos]))

/-! ## Synthesis on a new surface -/

/-- Reading the wave observations in a chart via a proxy `y`,
on a surface of height `h`. -/
structure Monitor (c : Hy Chart) (bs : Family (Backstage NoiseSlot))
    (e : Hy Render.Seed) (j : Hy ℤ) (h : Hy (X → ℝ))
    (y : Family (NoiseSlot → Field JetIx)) : Prop where
  cost (x : Hy X) : lamp c (point c h x) ≲ₛ 1
  obs (x : Hy X) (i : Family NoiseSlot) : Ev (point c h x ∈ c.zone (1/10)) →
    ‖bs.slot N c e j (c.phys j (point c h x)) i -
      lamp c (point c h x) • y i x‖ ≲ₛ N ^ (-350 : ℝ)

/-- Identifying the output symbol. -/
def Correct (c : Hy Chart) (d : Hy Core) (j : Hy ℤ) (h : Hy (X → ℝ)) (u s : Hy ℝ)
    (q : Hy (Z → ℝ)) (H : Hy (MS J JetIx)) : Prop :=
  Ev (Identifies c d j h (normalized N (slice (output q H) u s)))

/-- The covariance condition, for the state. -/
def TunedBank (β : Budget) (σ u s : Hy ℝ) (w : Family (NoiseSlot → Field J))
    (q : Hy (Z → ℝ)) : Prop :=
  Price β σ (gramOp (bank w) - stamp u s (eye J q))

variable {c : Hy Chart} {d : Hy Core} {bs : Family (Backstage NoiseSlot)}
  {e : Hy Render.Seed} {j : Hy ℤ} {H f : Hy (MS J JetIx)}

omit [Later] in
/-- Horizontal criterion. -/
theorem Monitor.reads {w : Family (NoiseSlot → Field J)} {y : Family (NoiseSlot → Field JetIx)}
    (mon : Monitor c bs e j h y) (cost : Bid β r σ L)
    (hf : Readout β u s r q H f) (hid : Correct c d j h u s q H)
    (hy : TunedBank β σ u s w q)
    (reg : ∀ i : Family NoiseSlot, TReg (w i))
    (approx : ∀ (i : Family NoiseSlot) (x : Hy X),
      ‖y i x - act K 0 (slice f u s) (w i) x‖ ≲ₛ N ^ (-350 : ℝ)) :
    Reads β c d bs e j h := by
  refine reads_of_wide (Y := stamp u s f ∘ₗ bank w) cost.budget cost.sep mon.cost hf.actual
    hf.target hid reg (.of_forall (fun i => bank_input w f u s i))
    ((hf.send cost hy).error cost.small) (fun x i hx => (mon.obs x i hx).norm_gap_trans ?_)
  simp only [← smul_sub, norm_smul]
  exact ((mon.cost x).abs.mul (approx i x)).trans (by ugrow [])

omit [Later] [HardAPI] [SymbolAPI] [PacketAPI] [DecidableEq J] in
theorem Starts.swap {f g : Hy (MS J I)} {w : Hy (Track J)} {y : Hy (Track I)}
    (h : Starts g w y) (he : Ev (∀ s, slice f 0 s = slice g 0 s)) :
    Starts f w y := by
  intro s hs x
  refine .trans (.of_ev_eq ?_) (h s hs x)
  filter_upwards [he] with i he using by rw [he]

/-- Tilt criterion, starting from horizontal profiles and state. -/
theorem Monitor.tilt {p₀ : Hy (Z → ℝ)} {y : Family (NoiseSlot → Track JetIx)}
    (mon : Monitor c bs e j h (aboard h y 1))
    (cost : Velocity r σ m L)
    (mo : Motion r L h)
    (sh : Shear sharp h p₀ p)
    (init : Initial sharp r m p₀ b)
    (before : Before sharp r 1 f)
    (rd : ∀ u s : Hy ℝ, Ev (|s| ≤ 1) → Readout sharp u s r q H f)
    (tr : Ev (∀ w : Z, w.u = 0 → |w.s| ≤ 1 → along (ray p₀) q w = 0))
    (hid : Correct c d j h 1 0 (carry h p₀ p q) (fun w => H (back h p w)))
    (tune : TunedBank sharp σ 0 0 (fun i => z i 0) q)
    (mv : ∀ i : Family NoiseSlot, Moving h (z i) (v i))
    (start : ∀ i : Family NoiseSlot, Starts (gen p₀ b) (z i) (v i))
    (syn : ∀ i : Family NoiseSlot, Starts f (z i) (y i))
    (energy : ∀ {R : Hy (ℝ → FOp 3 J J)}, Stable R → Stays sharp wide intv R) :
    Reads sharp c d bs e j h := by
  obtain ⟨F, f', dF, df, iF, iF', o, readout⟩ := sh.launch mo cost.scales init before rd tr
  have h0 := fun i => (start i).swap iF
  have state := mo.turning cost.toBid dF mv h0
  have law := o.turning cost (fun u hu => (readout u 0 (hu.mono axis)).density)
  have hc : Ev (cone 1 0) := .of_forall (axis ⟨zero_le_one, le_rfl⟩)
  refine mon.reads cost.toBid (readout 1 0 hc) hid
    (state.run law (energy (o.stable cost)) ?_) (fun i => ((mv i).w hc).safe.reg) ?_
  · refine Price.congr tune (.of_forall ?_)
    intro _
    have ew : aboard h z 0 = fun i => z i 0 := funext fun _ => graph_zero ..
    have eq : slice (eye J (carry h p₀ p q)) 0 0 = slice (eye J q) 0 0 := by
      funext x
      simp only [slice, eye, carry_start (z := (0, 0, x)) h p₀ p q rfl]
    rw [ew]
    exact congrArg (_ - ·) (congrArg (op K 0) eq.symm)
  intro i x
  exact ((mo.transfer dF (mv i) (h0 i) df ((syn i).swap iF') hc x).mono sharp_le).trans
    (by fgrow [Freq.large, Freq.scale.pos])

/-! ## Selecting compact initial symbols

For use with `Starts`, or directly in horizontal synthesis, the
symbol need only match the original at frequencies in a controlled
annulus. We pick the annulus capturing the actual Fourier support
down to some threshold.
-/

omit [Later] [PacketAPI] [HardAPI] [SymbolAPI] [DecidableEq J]
variable {w : Hy (Field J)} {W' : Hy ℝ}

/-- Capture of actual waves, through precise-power tails. -/
def Holds (W : Hy ℝ) (w : Hy (Field J)) : Prop :=
  Ev (∀ k, N ^ (-1500 : ℝ) ≤ ‖vanalyze w k‖ → Encircled N W (freq k.1))

omit [Fintype J] in
theorem Holds.mono (h : Holds W w) (le : Ev (W ≤ W')) : Holds W' w := by
  unfold Holds
  filter_upwards [h, le, Freq.scale.pos] with i h le hn k hk
  exact (h k hk).mono hn le

theorem packed_width {ι : Hy Type} [∀ [UIdx], Nonempty ι] [Nonempty J]
    (p : Family (ι → Prop)) (v : Family (ι → Field J))
    (h : ∀ i : Family ι, Ev (p i) → Packed β N (v i)) :
    ∃ W : Hy ℝ, Width β W ∧ (∀ i : Family ι, Ev (p i) → Holds W (v i)) := by
  have loc (k : Family (ι × Λ 3 × J))
      (hk : Ev (p k.1 ∧ N ^ (-1500 : ℝ) ≤ ‖vanalyze (v k.1) k.2‖)) :
      ‖freq k.2.1‖ ≐[β] N := by
    obtain ⟨j, hj⟩ := ev_eq_const_finite k.2.2
    refine (h _ (hk.mono And.left)).spect ⟨ContinuousLinearMap.proj j, fun ht => ?_⟩
    change Tiny ‖vanalyze (v k.1) (k.2.1, j)‖ at ht
    refine (ht.rel (tameN (-1500))) (.of_le ((posN _).mono le_of_lt) ?_)
    filter_upwards [hk, hj] with n hk hj using by rw [← hj]; exact hk.2
  obtain ⟨W, hW, hw⟩ := exists_width
    (fun k : ι × Λ 3 × J => p k.1 ∧ N ^ (-1500 : ℝ) ≤ ‖vanalyze (v k.1) k.2‖)
    (fun k => freq k.2.1) loc
  refine ⟨W, hW, fun i hi => ?_⟩
  unfold Holds
  filter_upwards [hi, hw] with n hi hw k hk using hw (i, k) ⟨hi, hk⟩

omit [Freq] [Fintype I] in
theorem left_eq_zero {f : MSym 3 J I} {l : Λ 3 × J}
    (h : ∀ x, f (x, freq l.1) = 0) (R : ℝ) :
    op R 0 f (unit l) = 0 := by
  funext k
  change mat (op R 0 f) k l = 0
  by_cases hk : k ∈ portBox R; swap
  · exact (box_op ..).out.mat_eq_zero hk l
  by_cases hl : l ∈ portBox R; swap
  · exact (box_op ..).inp.mat_eq_zero k hl
  obtain ⟨k, i⟩ := k
  obtain ⟨l, j⟩ := l
  rw [mat_op_eq _ _ hk hl, mat_qt, qtCenter_zero, xhat_entry]
  simp [show ∀ x, f (x, freq l) = 0 from h]
  exact congrFun (map_zero analyze) _

omit [Fintype I] in
theorem Holds.low {f : Hy (MSym 3 J I)} (hw : Holds W w)
    (h : OBd subpow 1 1 (op K 0 f) N)
    (he : Ev (∀ x ξ, Encircled N W ξ → f (x, ξ) = 0)) :
    OBall subpow 1 (op K 0 f (vanalyze w)) (N ^ (-1100 : ℝ)) := by
  let S : Hy (Finset (Λ 3 × J)) := (freqBall 3 K) ×ˢ Finset.univ
  have col (k : Hy (Λ 3 × J)) :
      OBall subpow 1 (vanalyze w k • op K 0 f (unit k))
        (N ^ (-1500 : ℝ) * N) := by
    by_cases hk : Ev (‖vanalyze w k‖ ≤ N ^ (-1500 : ℝ))
    · exact (h.ap_one (.of_ball (.of_forall (ball_unit _ _)))).smul
        (.of_le (.of_forall (norm_nonneg _)) hk)
    refine RBall.zero.congr ?_
    filter_upwards [ev_not.mpr hk, hw, he] with n hk hw he
    rw [left_eq_zero (fun x => he x _ (hw k (not_le.mp hk).le)), smul_zero]
  refine ((RBall.hsum_const (s := S) (f := fun k => vanalyze w k • op K 0 f (unit k))
    (fun k _ => col k)).congr (.of_forall ?_)).trans ?_
  · intro _
    have hS : (S : Set (Λ 3 × J)) = portBox K := by ext; simp [S, portBox]
    simp only [← map_smul, ← map_sum, sum_unit, hS]
    exact DFunLike.congr_fun (box_op ..).inp _
  · simp only [S, Finset.card_product, Nat.cast_mul]
    fgrow [wide_card, Freq.large, Freq.scale.pos]

theorem Holds.use {f g : Hy (MSym 3 J I)} (hw : Holds W w)
    (hf : OBd subpow 1 1 (op K 0 f) N) (hg : OBd subpow 1 1 (op K 0 g) N)
    (he : Ev (∀ x ξ, Encircled N W ξ → f (x, ξ) = g (x, ξ))) (x : Hy X) :
    ‖act K 0 f w x - act K 0 g w x‖ ≲ₛ N ^ (-550 : ℝ) := by
  let v : Hy (FSeq 3 I) := op K 0 (f - g) (vanalyze w)
  have hv : OBall subpow 1 v (N ^ (-1100 : ℝ)) :=
    hw.low (by simp only [map_sub]; exact hf.sub hg)
      (he.mono fun h _ _ hx => sub_eq_zero.mpr (h _ _ hx))
  have eq [UIdx] : act K 0 f w x - act K 0 g w x = vsynth v x := by
    rw [← Pi.sub_apply, ← LinearMap.sub_apply, ← map_sub, act_apply]
  simp only [eq]
  refine .norm_of_le ?_ (.refl (N ^ (-550 : ℝ)))
  have hn := posN (-550)
  have hm : Ev (∀ i, ‖vsynth v x i‖ ≤ N ^ (-550 : ℝ)) := by
    refine ev_forall.mpr fun i => strict_le (b := subpow) ?_ hn
    have hs [UIdx] : Supported (portBox K) v := (box_op ..).out.write _
    simp only [fun [UIdx] => vsynth_box_eq hs x i]
    refine Budget.Bound.trans_strict (GRel.norm_hsum_const (r := N ^ (-1100 : ℝ))
      (fun k _ => ?_)) (by fgrow [wide_card, Freq.large, Freq.scale.pos])
    simpa [norm_osc] using hv.coord (k, i)
  filter_upwards [hm, hn] with n hm hn using (pi_norm_le_iff_of_nonneg hn.le).mpr hm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal
