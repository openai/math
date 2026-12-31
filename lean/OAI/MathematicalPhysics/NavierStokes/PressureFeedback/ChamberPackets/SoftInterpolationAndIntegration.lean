module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.AlgebraOfSoftBall
import OAI.Analysis.VectorCalculus.RayIntegrals

/-!
# Soft interpolation and integration

`Ball.interp` trades smallness measured in plain sup for a gain in
the packet norm, at cost of an order, a strict tier change and a
small increase in `loss`.

Proof idea:

* Ordinary interpolation handles sup vs Sharp, the physical
  scaled Hölder norm of order `k`.
* Cut the atom decomposition at the degree `J` where discount
  equals the (now Sharp) tolerance `τ`. Higher-degree tail
  (and bad part) has small cost in a weaker slot by the difference
  in pricing. There is room for the QC cost by raising the degree
  **by one** (do not try simply relabeling).
* Thus the low-degree head too is Sharp-small, on a shrunk core.
  Mask it off, then use sampling (no aliases) and the tier change to
  win a power of `τ` even with probe weights. In the weaker slot
  even degree `J+1` is now affordable. Re-enter the ball.

This file also treats integration along a smooth parameter
(`Ball.interval`, `PlusBall.interval`), which likewise uses bad
atoms to absorb small tails. This gives an FTC rule in
`PlusBall.segment_sub`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PressureFeedback.ChamberPackets
open scoped FastNormed FastVector FastPacket

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {p : CostBounds} [p.Ready] {c : Camera p} {s s' : Slot}
variable {k : ℕ} {A B J τ : ℝ}

section Interpolation

variable {f : ℝ → R3 → E}

private theorem exists_degree (hl : (p.x 0.001)⁻¹ ≤ τ) (hu : τ ≤ 1) (s : Slot) :
    ∃ a ∈ Icc 0 (p.S ^ 3), s.discount a = τ :=
  intermediate_value_Icc' (by spend []) (by unfold Slot.discount; fun_prop)
    ⟨by spend [hl, s.discount_high (p := p) le_rfl], by simpa⟩

private theorem tier_discount (ht : s.tier < s'.tier) {a} (ha : 0 ≤ a) :
    s.discount a ^ (0.00001 : ℝ) ≤ s'.discount a := by
  rw [Slot.discount, Slot.discount, ← Real.exp_mul, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (Slot.price_drop ht) ha]

/-- Split into one weaker-tier small tail and one head packet
(only matching on the stronger-slot core).
`g` takes raw-error atoms and the degree tail;
`u` takes the low-degree core atoms with QC paid at degree `J`.
Exterior atoms don't matter for the representation. -/
private theorem split_head (hf : Ball c k s f A) (hc : c.Ok) (hs : s.Ok)
    (ht : s.tier < s'.tier) (hl : (p.S ^ (1.129 : ℝ))⁻¹ ≤ s'.loss - s.loss)
    (hlow : (p.x 0.001)⁻¹ ≤ τ) (hu : τ ≤ 1) (hd : s.discount J = τ) :
    ∃ g : ℝ → R3 → E, ∃ u : ℝ → World → E,
      Ball c k s' g (4 * τ ^ (0.5 : ℝ) * A) ∧
      Packet c k (c.w s.tier) p.M u A (p.infl J * A) ∧
      (∀ t, Zoned (u t) (s'.wide c)) ∧
      ∀ x ∈ s.core c, ∀ t, f t (c.e x) - g t (c.e x) = u t (x, 0) := by
  have hss : s ≤ s' := ⟨ht.le, sub_nonneg.mp (by spend [hl])⟩
  have hzero (B : ℝ) (hb : 0 ≤ B) :
      Packet c k (c.w s.tier) p.M (0 : ℝ → World → E) B (p.infl J * B) :=
    Packet.zero.weaken (hc.weights.law _) hb (by spend [hb])
  induction hf with
  | @bad f A hf =>
    have ha := hf.cash
    exact ⟨f, 0, .bad (hf.weaken (by spend [ha, Slot.eps_jump hl, hlow, hu])), hzero _ ha,
      fun _ _ _ _ _ => rfl, fun _ _ _ => sub_self _⟩
  | ext hf hv =>
    refine ⟨0, 0, .zero' (by spend [hf.nonneg, hlow]), hzero _ hf.nonneg, fun _ _ _ _ _ => rfl,
      fun x hx t => ?_⟩
    simp [(hv x hx).self_of_nhds t]
  | @core u A a ha hg hlive hz =>
    have hz' : ∀ t, Zoned (u t) (s'.wide c) :=
      fun t => (hz t).mono (Slot.wide_mono hc.toFlatOk hss)
    rcases le_total a J with h | h
    · refine ⟨0, u, .zero' (by spend [hg.cash, hlow]),
        hg.weaken (hc.weights.law _) (by spend [hg.cash, s.discount_le_one ha])
          (by spend [hg.cash, p.infl_mono h]), hz', fun x hx t => ?_⟩
      dsimp only
      rw [hc.push_e _ (hc.C.mono hs.core_level.2 hx)]
      exact sub_zero _
    · refine ⟨_, 0, .core (a + 1) (by positivity) ?_ hlive hz', hzero _ hg.cash,
        fun _ _ _ _ _ => rfl, fun _ _ _ => sub_self _⟩
      have hp := hg.lower_rate (hc.weights.law _) (hc.weights.weaken ht.le)
      have he : s.discount a ≤ τ := (s.discount_anti h).trans hd.le
      exact hp.weaken (hc.weights.law _)
        (by spend [tier_discount ht ha, s'.discount_step a, he, hg.cash, hlow, hu])
        (by spend [p.infl_step a, hg.cash, hlow])
  | add _ _ ih ih' =>
    obtain ⟨g, u, hg, hu, zu, he⟩ := ih
    obtain ⟨g', u', hg', hu', zu', he'⟩ := ih'
    rw [mul_add, mul_add]
    refine ⟨_, _, hg.add hg', hu.add hu', fun t => (zu t).add (zu' t), fun x hx t => ?_⟩
    rw [add_sub_add_comm, he x hx, he' x hx]
    rfl

/-- Tier weakening interpolates probe price with the physical Sharp
of a single section. QC must fit within the sampling gap. -/
theorem Packet.interp_price {u : ℝ → World → E} {i j : Fin 6} {N} {Q : ℝ}
    (hu : Packet c k (c.w i) N u A Q)
    (hc : c.Ok) (hk : k ≤ 1000) (ht : i < j)
    (hq : Q ≤ p.x 300 * B)
    (b : Ang) (hb : ∀ t, Sharp p k (slice (u t) b) B) :
    Packet c k (c.w j) N u (A ^ (0.9999 : ℝ) * (8 * B) ^ (0.0001 : ℝ)) Q := by
  have hb' := (hb 0).nonneg univ_nonempty
  refine { hu with nonneg := by spend [hu.nonneg, hb'], priced := ?_ }
  intro t z m b'
  have hw := (hc.weights.law i).pos t z m
  have hw' := (hc.weights.law j).pos t z m
  have hd := hc.weights.discount ht t z m
  rcases le_total (A / c.w i t z m) (8 * B) with h | h
  · exact (hu.priced t z m b').weaken (by spend [hw, hw', hd, h, hu.nonneg, hb'])
  · have hs := (hu.ultra t).sample hc.toFlatOk hk (hu.cyclic t) hq b (hb t)
    exact ((eOn_mode (hu.smooth t) hs m b').subset (subset_univ _)).weaken
      (by spend [hw, hw', hd, h, hu.nonneg, hb'])

/-- Soft interpolation with the physical Sharp norm. -/
theorem Ball.interp_sharp (hf : Ball c k s f A)
    (hc : c.Ok) (hs : s.Ok) (hs' : s'.Ok) (hk : k ≤ 400)
    (ht : s.tier < s'.tier) (hl : (p.S ^ (1.129 : ℝ))⁻¹ ≤ s'.loss - s.loss)
    (hlow : (p.x 0.001)⁻¹ ≤ τ) (hτ : τ ≤ 1)
    (hsmall : ∀ t, Sharp p k (f t) (A * τ)) :
    Ball c k s' f (p.a 880.4 * A * τ ^ (0.00004 : ℝ)) := by
  obtain ⟨J, hJ, hd⟩ := exists_degree hlow hτ s
  obtain ⟨g, u, hg, hu, hz, he⟩ := split_head hf hc hs ht hl hlow hτ hd
  have hA := hf.nonneg

  -- Head field small in Sharp by subtraction.
  have hf₀ : Strong p k f (A * τ) := ⟨hf.good hc, hsmall⟩
  have hfield := hf₀.sub (hg.strong hc hs' hk)

  -- Mask the head packet u to the core where it represents f-g.
  let i := 100 - s'.loss
  have hi : i ∈ levels := hs'.core_level
  have hpad : i + p.tick ≤ 100 - s.loss := by
    unfold i
    linarith only [show p.tick ≤ s'.loss - s.loss by spend [hl]]
  have hM : p.M ≤ 1000 * p.M := by omega
  let v := fun t x => c.C.cut i x.1 • u t x
  have hv := hu.mask hc.C hi (hc.weights.law _) hk hM
  have hslice t x : slice (v t) 0 x = c.C.cut i x • (f t (c.e x) - g t (c.e x)) := by
    change c.C.cut i x • _ = _
    by_cases h : c.C.cut i x = 0
    · rw [h, zero_smul, zero_smul]
    · rw [he x (hc.C.support hi hpad h)]
  have hs : Strong p k (fun t => slice (v t) 0) (p.a 880.2 * τ ^ (0.5 : ℝ) * A) := by
    have hm := (hc.C.packet (N := 0) hi (hc.weights.law s.tier) hk).strong
      p.V_pos (hc.weights.law _) 0
    refine ((hm.smul (hfield.comp_e hc.toChartOk hk)).congr hslice).weaken ?_
    push_cast
    spend [hA, hlow, hτ]

  -- Now v is cheaper in the weaker tier. Increasing degree handles QC.
  have hp := hv.interp_price hc (by omega) ht (by spend [p.infl_upper hJ.2, hA, hlow]) 0 hs.sharp
  let C := p.a 880.3 * τ ^ (0.00004 : ℝ) * A
  have hp' : Packet c k (c.w s'.tier) p.M v (s'.discount (J + 1) * C) (p.infl (J + 1) * C) :=
    hp.weaken (hc.weights.law _)
      (by spend [hA, hd, tier_discount ht hJ.1, s'.discount_step J, hlow])
      (by spend [p.infl_step J, hA, hlow])
  have he' (x) (hx : x ∈ s'.core c) : ∀ᶠ y in 𝓝 x, ∀ t, (f - g) t (c.e y) = v t (y, 0) := by
    filter_upwards [hc.C.one hi hx] with y hy t
    exact ((hslice t y).trans (by simp [hy])).symm
  have h := hp'.enter hfield hc hs' hk hM (by linarith only [hJ.1]) (fun t => (hz t).mask _) he'
  exact ((h.add hg).congr (by simp)).weaken (by spend [hA, hlow, hτ])

/-- Soft interpolation with plain sup. This is `Ball.interp_sharp` after
ordinary interpolation (hence also a loss of one order). -/
theorem Ball.interp (hf : Ball c (k + 1) s f A)
    (hc : c.Ok) (hs : s.Ok) (hs' : s'.Ok) (hk : k + 1 ≤ 400)
    (ht : s.tier < s'.tier) (hl : (p.S ^ (1.129 : ℝ))⁻¹ ≤ s'.loss - s.loss)
    (hlow : (p.x 0.001)⁻¹ ≤ τ) (hτ : τ ≤ 1)
    (hsmall : ∀ t x, ‖f t x‖ ≤ A * τ) :
    Ball c k s' f (p.a 880.5 * A * τ ^ (0.00000002 : ℝ)) := by
  have h := (hf.strong hc hs hk).interp (by omega) hsmall
  have hw : Ball c k s f (p.a 880.2 * A) :=
    (hf.order (Nat.le_succ _)).weaken (by spend [hf.nonneg])
  exact (hw.interp_sharp hc hs hs' (by omega) ht hl (τ := τ ^ (0.0005 : ℝ))
    (by spend [hlow]) (by spend [hlow, hτ])
    (fun t => (h.sharp t).weaken (by spend [hf.nonneg, hlow]))).weaken
    (by spend [hf.nonneg, hlow])

end Interpolation

section Integration

/-! ## Soft limits: integration along a smooth parameter

Since the ball is presented by finite sums, we leave slack and use
bad atoms for the Riemann subdivision errors. Compact support plus
joint qualitative smoothness gives the crude bounds needed for this.
-/

open _root_.MeasureTheory

variable {u : ℝ → R3 × ℝ → E} {K : Set R3} {a b : ℝ}

section

omit [CompleteSpace E]

private theorem paramCx (hu : Good u) (t a b : ℝ) :
    SpatialContDiffOn ∞ (fun r y => u t (y, r)) (uIcc a b ×ˢ univ) :=
  cxOn_of_contDiff ((hu.smooth t).comp (contDiff_snd.prodMk contDiff_fst))

private theorem paramInt (hu : Good u) (t : ℝ) (x : R3) (a b : ℝ) :
    IntervalIntegrable (fun r => u t (x, r)) volume a b :=
  ((hu.smooth t).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..

/-- Lipschitz estimate in parameter for family of compact support. -/
private theorem jet_gap (hu : Good u) (hK : IsCompact K)
    (hs : ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, Function.support (slice (u t) r) ⊆ K) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      JetBoundOn k 1 p.V⁻¹ (fun y => u t (y, b) - u t (y, a)) univ (C * dist b a) := by
  obtain ⟨M, hM⟩ := hu.jet (k + 1) 1 p.V⁻¹ (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  have := p.V_pos
  refine ⟨((k : ℝ) + 2) * max 1 M * p.V, by positivity, fun t a ha b hb => ?_⟩
  refine JetBoundOn.global (S := K) ?_ (closure_minimal ((Function.support_sub ..).trans
    (union_subset (hs t _ hb) (hs t _ ha))) hK.isClosed) (by positivity)
  intro x hx
  have hj : JetBoundOn (k + 1) 1 p.V⁻¹ (u t) ({x} ×ˢ Icc (0 : ℝ) 1) (max 1 M) :=
    ((hM t).subset (prod_mono (singleton_subset_iff.mpr hx) Subset.rfl)).weaken
      (le_max_right ..)
  have h := (hj.holder ((convex_singleton _).prod (convex_Icc _ _))
    (right_mem_Icc.mpr zero_le_one) (by spend [])).sub_le (by spend [])
    (x, b) ⟨rfl, hb⟩ (x, a) ⟨rfl, ha⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.rpow_one, div_inv_eq_mul,
    mul_comm (dist _ _) p.V, ← mul_assoc] at h
  have hslice := JetBoundAt.slice_left (x := (0 : R3)) (y := (0 : ℝ)) h
  rw [← neg_add_cancel x] at hslice
  simpa using hslice.shift

end

/-- The Riemann integral error on `[a,b]` (pricing in `Strong` only).
Integrate `jet_gap`, then trade one derivative for Hölder. -/
private theorem chunks (hu : Good u) (hK : IsCompact K)
    (hs : ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, Function.support (slice (u t) r) ⊆ K) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      Strong p k (fun t x => ∫ r in a..b, u t (x, r) - u t (x, a))
        ((b - a) * (C * (b - a))) := by
  obtain ⟨C, hC, hj⟩ := jet_gap (p := p) hu hK hs (k + 1)
  refine ⟨((k : ℝ) + 2) * C, by positivity, fun a b ha hab hb => ?_⟩
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hv : Good (fun t (z : R3 × ℝ) => u t z - u t (z.1, a)) :=
    hu.sub (hu.comp (Good.of_contDiff (contDiff_fst.prodMk contDiff_const)))
  refine ⟨hv.integral a b, fun t => ?_⟩
  have hd : JetBoundOn (k + 1) 1 p.V⁻¹ (fun x => ∫ r in a..b, u t (x, r) - u t (x, a))
      univ ((b - a) * (C * (b - a))) := by
    intro x hx
    conv_rhs => lhs; rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    refine SpatialContDiffOn.jetAt_interval_const
      ((paramCx hv t a b).of_le (nat_le_infty _)) univ_mem ?_
    rw [uIcc_of_le hab]
    intro r hr
    refine (hj t a ha' r (Icc_subset_Icc ha hb hr) x hx).weaken
      (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    exact sub_le_sub hr.2 le_rfl
  exact (hd.holder convex_univ (by constructor <;> norm_num) (by spend [])).weaken
    (le_of_eq (by ring))

/-- Soft integration on a subinterval of [0,1]. Joint `Good`
and fixed compact spatial support through [0,1]. -/
theorem Ball.interval (hu : Good u) (hK : IsCompact K)
    (hs : ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, Function.support (slice (u t) r) ⊆ K)
    (hf : ∀ r ∈ Icc (0 : ℝ) 1, Ball c k s (fun t x => u t (x, r)) A)
    (hB : A < B) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Ball c k s (fun t x => ∫ r in a..b, u t (x, r)) ((b - a) * B) := by
  obtain ⟨C, hC, h⟩ := chunks (p := p) hu hK hs k
  let δ := s.eps p * (B - A) / C
  have hδ : 0 < δ := by spend [hC, sub_pos.mpr hB]
  have hi := paramInt hu
  -- On short intervals just use left endpoint plus raw error.
  have short (a b) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hs' : b - a ≤ δ) :
      Ball c k s (fun t x => ∫ r in a..b, u t (x, r)) ((b - a) * B) := by
    have h₁ := (hf a ⟨ha, hab.trans hb⟩).const_smul (b - a)
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h₁
    rw [show (b - a) * B = (b - a) * A + (b - a) * (B - A) by ring]
    refine (h₁.add (Ball.bad ((h a b ha hab hb).weaken
      (by spend [hs', hC, sub_nonneg.mpr hab, sub_pos.mpr hB])))).congr fun t x => ?_
    rw [intervalIntegral.integral_sub (hi ..) intervalIntegrable_const,
      intervalIntegral.integral_const]
    exact (add_sub_cancel _ _).symm
  -- Subdivide as needed.
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  replace hn := (div_lt_iff₀ hδ).mp hn
  induction n generalizing a with
  | zero => simp at hn; linarith
  | succ n ih =>
    rcases le_total (b - a) δ with h' | h'
    · exact short a b ha hab hb h'
    have h₁ : a ≤ a + δ := by linarith
    have h₂ : a + δ ≤ b := by linarith
    push_cast at hn
    rw [show (b - a) * B = (a + δ - a) * B + (b - (a + δ)) * B by ring]
    refine ((short a (a + δ) ha h₁ (h₂.trans hb) (by linarith)).add
      (ih (ha.trans h₁) h₂ (by linarith))).congr fun t x => ?_
    exact (intervalIntegral.integral_add_adjacent_intervals (hi ..) (hi ..)).symm

/-- Soft integration including derivative control. Just commute derivative through. -/
theorem PlusBall.interval (hu : Good u) (hK : IsCompact K)
    (hs : ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, Function.support (slice (u t) r) ⊆ K)
    (hf : ∀ r ∈ Icc (0 : ℝ) 1, PlusBall c k s (fun t x => u t (x, r)) A)
    (hB : A < B) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    PlusBall c k s (fun t x => ∫ r in a..b, u t (x, r)) ((b - a) * B) := by
  refine ⟨Ball.interval hu hK hs (fun _ h => (hf _ h).scaled) hB ha hab hb, ?_⟩
  refine (Ball.interval hu.jac hK ?_ (fun _ h => (hf _ h).grad) hB ha hab hb).congr ?_
  · intro t r hr
    exact (subset_tsupport (fderiv ℝ (slice (u t) r))).trans
      ((tsupport_fderiv_subset ℝ).trans (closure_minimal (hs t r hr) hK.isClosed))
  · intro t x
    exact (SpatialContDiffOn.hasFDerivAt_interval (paramCx hu t a b) (by simp) univ_mem).fderiv

end Integration

/-!
## Sampling along segments

FTC with the soft plus-ball price. The price records spatial derivatives
as well as values; we integrate using `PlusBall.interval`.
-/

open Function FieldOps

/-- Affine interpolation between positions, from Y to X. -/
def chordAt (X Y : Film R3) (r : ℝ) := r • (X - Y) + Y

namespace PlusBall

variable {a : Slot}

private theorem interval_unit (hc : c.Ok) (ha : a.Ok)
    {u : ℝ → R3 × ℝ → E} (hu : Good u)
    {K : Set R3} (hK : IsCompact K)
    (hs : ∀ t r, support (slice (u t) r) ⊆ K)
    (hf : ∀ r ∈ Icc (0 : ℝ) 1, PlusBall c k a (fun t x => u t (x, r)) A) :
    PlusBall c k a (fun t x => ∫ r in (0 : ℝ)..1, u t (x, r)) (2 * A) := by
  rcases (hf 0 (left_mem_Icc.mpr zero_le_one)).nonneg.eq_or_lt with h | h
  · subst A
    rw [mul_zero]
    refine PlusBall.zero.congr (fun t x => ?_)
    refine (intervalIntegral.integral_congr ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one]
    intro r hr
    simpa using (((hf r hr).ball.order (Nat.zero_le _)).strong hc ha (by decide)).norm_le t x
  simpa using PlusBall.interval hu hK (fun t r _ => hs t r)
    hf (B := 2 * A) (by linarith) le_rfl zero_le_one le_rfl

/-- Compare samples (with a label cutoff `w`), after subtracting an
approximate differential `g`. Pay along the segment only for the
applied derivative discrepancy. Compact support is imposed just
on the displacement in labels. -/
theorem segment_sub (hc : c.Ok) (ha : a.Ok)
    {f : Film E} {X Y : Film R3}
    (hf : Good f) (hy : Good Y) (hz : Good (X - Y))
    {K : Set R3} (hK : IsCompact K) (hs : ∀ t, support ((X - Y) t) ⊆ K)
    {w : Film ℝ} (hw : Good w)
    {g : Film (R3 →L[ℝ] E)} (hg : Good g)
    (hd : ∀ r ∈ Icc (0 : ℝ) 1, PlusBall c k a
      (applyTo (w • atPositions (dx f) (chordAt X Y r) - g) (X - Y)) A) :
    PlusBall c k a (w • atPositions f X - w • atPositions f Y - applyTo g (X - Y)) (2 * A) := by
  let v r := w • atPositions (dx f) (chordAt X Y r) - g
  let u t (z : R3 × ℝ) := v z.2 t z.1 ((X - Y) t z.1)
  have hu : Good u := by
    have j : Good (fun _ (z : R3 × ℝ) => z.1) := .of_contDiff contDiff_fst
    have l : Good (fun _ (z : R3 × ℝ) => z.2) := .of_contDiff contDiff_snd
    have hp := hz.comp j
    have hq := (l.smul hp).add (hy.comp j)
    exact (((hw.comp j).smul (hf.fderiv.comp hq)).sub (hg.comp j)).clm hp
  have cost := interval_unit hc ha hu hK (fun t r x hx => hs t (fun h => hx (by
    change v r t x ((X - Y) t x) = 0
    rw [h, map_zero]))) hd
  refine cost.congr (fun t x => ?_)
  let z := (X - Y) t x
  let ψ (r : ℝ) := w t x • f t (r • z + Y t x) - r • g t x z
  have dψ r : HasDerivAt ψ (u t (x, r)) r := by
    have dz := (hasDerivAt_smul r z).add_const (Y t x)
    exact (((hf.diff t _).hasFDerivAt.comp_hasDerivAt r dz).const_smul (w t x)).sub
      (hasDerivAt_smul _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => dψ r)]
  · dsimp only [ψ]
    rw [one_smul, one_smul, zero_smul, zero_smul, zero_add, sub_zero,
      show z + Y t x = X t x from sub_add_cancel .., sub_right_comm]
    rfl
  · exact paramInt hu ..

end PlusBall

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
