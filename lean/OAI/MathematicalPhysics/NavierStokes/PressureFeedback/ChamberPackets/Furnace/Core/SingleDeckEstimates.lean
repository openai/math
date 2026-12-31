module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Furnace.Edge
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.PacketAlgebra

/-!
# Single deck estimates

Core solves take place on narrow vertical slabs (decks). Through each
deck we freeze the QC generators and probe weight. This file sets up
the frozen rack, conversion between moving and fixed estimates, and
deck cutoffs (`brace`, `spine`, `rib`).

Then import the weighted Packet estimates for one mode (`input`),
and export to the soft Ball (`output`). Thus `fire`, the per-box core
solve in Ball currency, given the geometry of a box on this deck.
Finally assemble these boxes on a grid given the roof geometry (`ready`).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Furnace

open Filter Set _root_.MeasureTheory
open scoped ContDiff Topology FastNormed FastVector FastPacket

namespace Core
open Grid

variable {p : CostBounds} {c : Camera p} {f : Staff} {k : ℕ} {s s' : Slot} {a : ℝ}

section

def deck (p : CostBounds) (z M : ℝ) : Set R3 := {x | |x 2 - z| ≤ M / p.a 892}

def rack (c : Camera p) (s : Slot) (z : ℝ) : Rack p where
  gen := c.gen (c.lane z)
  flat := Disjoint (deck p z 10) (s.wide c)

variable {z : ℝ}

lemma deck_closed (p : CostBounds) (z M : ℝ) : IsClosed (deck p z M) :=
  isClosed_le (by fun_prop) continuous_const

def high (x : R3) (t : ℝ) : R3 := x + (t - x 2) • unitVec 2

lemma high_z (x t) : high x t 2 = t := by simp [high, unitVec_apply]

lemma high_dist (x t) : ‖high x t - x‖ = |t - x 2| := by simp [high, norm_smul]

variable [p.Ready] (h : Task f c k s s' a)

lemma deck_mono {M N : ℝ} (hm : M ≤ N) : deck p z M ⊆ deck p z N :=
  fun _ hx => le_trans hx (div_le_div_of_nonneg_right hm (by spend []))

omit [p.Ready] in
lemma near {x y : R3} (hx : x ∈ deck p z 10) (hy : y ∈ deck p z 10) :
    |x 2 - y 2| ≤ 20 / p.a 892 := by
  simp only [deck, mem_ofPred] at hx hy
  simp only [div_eq_mul_inv] at *
  linarith [abs_le.mp hx, abs_le.mp hy, abs_sub_le (x 2) z (y 2), abs_sub_comm z (y 2)]

include h

lemma spread (hf : ¬(rack c s z).flat) :
    deck p z 10 ⊆ s'.wide c := by
  obtain ⟨x, hx, hw⟩ := Set.not_disjoint_iff.mp hf
  intro y hy
  have hz := h.ok.W.margin h.lo.wide_level hw (show high x (y 2) ∈ _ by
    rw [Metric.mem_closedBall, dist_eq_norm_sub, high_dist]; spend [near hy hx])
  exact h.ok.W.mono (by linarith [show p.tick ≤ s'.loss - s.loss by spend [h.diff]])
    (h.ok.cylinder _ hz (high_z x (y 2)).symm)

omit h in
lemma price_near {x : R3} {r} (hx : x ∈ deck p z 10) (hy : x ∈ strip p r) :
    |z - r| ≤ (p.a 814)⁻¹ := by
  simp only [deck, strip, mem_ofPred] at hx hy
  apply (abs_sub_le z (x 2) r).trans
  rw [abs_sub_comm z]
  spend [hx, hy]

lemma lane {x : R3} (hx : x ∈ deck p z 10) (hw : x ∈ s'.wide c) :
    c.lane z = c.lane (x 2) := by
  apply h.ok.lane (h.ok.W.mono h.hi.wide_level.2 hw)
  exact price_near hx (mem_strip_center p.V_pos x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : ℕ} {F : World → E} {D : ℝ}

lemma shift (w : Lives F (deck p z 10)) (hz : Zoned F (s'.wide c)) (r) :
    QC p l p.T (c.gen (c.lane r)) F (strip p r) univ D ↔
    QC p l p.T (rack c s z).gen F (strip p r) univ D :=
  qc_lane_iff h.ok.toFlatOk (w.zoned.inter hz)
    ((deck_closed ..).inter (h.ok.W.closed _))
    (inter_subset_right.trans (h.ok.W.mono h.hi.wide_level.2))
    fun _ _ hx => lane h hx.1 hx.2

lemma fixed (u : Ultra c l F D) (w : Lives F (deck p z 10)) (hz : Zoned F (s.wide c)) :
    QC p l p.T (rack c s z).gen F univ univ (2 * D) :=
  QC.of_strips p.V_pos fun r =>
    (shift h w (hz.mono (Slot.wide_mono h.ok.toFlatOk h.le)) r).mp (u r)

omit h [p.Ready] [NormedSpace ℝ E] in
lemma plain (w : Lives F (deck p z 10)) (hz : Zoned F (s.wide c)) (hf : (rack c s z).flat) (x b d) :
    F (x, b) = F (x, d) := by
  by_cases hx : x ∈ deck p z 10
  · exact hz x (Set.disjoint_left.mp hf hx) b d
  · simp [w x hx]

variable {m : ℕ} {v : ℝ → World → E} {B Q : ℝ → ℝ}

lemma moving (u : Gauge (rack c s z) m l v B Q) (w : Within (deck p z 10) v) (t) :
    Zoned (v t) (s'.wide c) ∧ Ultra c l (v t) (Q t) := by
  have hz : Zoned (v t) (s'.wide c) := by
    by_cases hf : (rack c s z).flat
    · exact fun _ _ => u.blank hf t _
    · exact (w t).zoned.mono (spread h hf)
  exact ⟨hz, fun r => (shift h (w t) hz r).mpr ((u.qc t).subset (subset_univ _) subset_rfl)⟩

omit h

def cut (c : Camera p) (l : ℝ) : Screen := blank (c.C.cut l)

def band (p : CostBounds) (z : ℝ) (g : ℝ → ℝ) (d : ℝ) : Screen :=
  blank fun x => g (p.a 892 / d * (x 2 - z))

def spine (p : CostBounds) (z : ℝ) : Screen := band p z cell 1
def rib (p : CostBounds) (z : ℝ) : Screen := band p z bezel 1
/-- Wider cutoff for input and coefficients. -/
def brace (p : CostBounds) (z : ℝ) : Screen := band p z bezel 4

lemma mask_band {g d} (hg : Profile g) (hd : 1 ≤ d) (y) :
    Mask (rack c s y) 360 (fun _ => band p z g d) (p.a 892.3) := by
  apply space_mask hg
  · rw [abs_of_nonneg (by spend [hd])]
    exact div_le_self (by spend []) hd
  · intro i
    simp [rack, Camera.gen_vertical]
    spend []

lemma spine_mem {u} (hne : spine p z u ≠ 0) : u.1 ∈ deck p z 1 := by
  have hb := cell_small hne
  rw [abs_mul, div_one, abs_of_pos (by spend [])] at hb
  exact (le_div_iff₀' (by spend [])).mpr hb

omit [p.Ready] in
lemma rib_over {u} (hne : spine p z u ≠ 0) : rib p z u = 1 :=
  bezel_one (cell_small hne)

lemma rib_mem {u} (hne : rib p z u ≠ 0) : u.1 ∈ deck p z 2 := by
  have hb := bezel_small hne
  rw [abs_mul, div_one, abs_of_pos (by spend [])] at hb
  exact (le_div_iff₀' (by spend [])).mpr hb

lemma brace_one {x} (hx : x ∈ deck p z 4) (b) : brace p z (x, b) = 1 := by
  apply bezel_one
  rw [abs_mul, abs_of_pos (by spend [])]
  simp only [deck, mem_ofPred] at hx
  linarith [(le_div_iff₀' (by spend [])).mp hx]

lemma brace_around {x} (hx : x ∈ deck p z 1) :
    ∀ᶠ y in 𝓝 x, ∀ b, brace p z (y, b) = 1 := by
  have hr : |x 2 - z| < 4 / p.a 892 :=
    lt_of_le_of_lt hx ((div_lt_div_iff_of_pos_right (by spend [])).mpr (by norm_num))
  have he : Continuous (fun x : R3 => |x 2 - z|) := by fun_prop
  filter_upwards [(isOpen_lt he continuous_const).mem_nhds hr]
    with y hy using brace_one (le_of_lt hy)

lemma brace_lives : Lives (brace p z) (deck p z 10) := by
  intro x hx b
  by_contra hn
  have hb := bezel_small hn
  rw [abs_mul, abs_of_pos (by spend [])] at hb
  apply hx
  simp only [deck, mem_ofPred]
  exact (le_div_iff₀' (by spend [])).mpr (by linarith)

lemma mask_brace (y) :
    Mask (rack c s y) 360 (fun _ => brace p z) (p.a 892.3) :=
  mask_band bezel_ok (by norm_num) y

include h in
lemma mask_cut {j} (hj : j ∈ levels) (z) :
    Mask (rack c s z) 360 (fun _ => cut c j) (p.a 815.1) := by
  let U := cut c j
  have hu := h.ok.C.ultra hj
  have q : QC p 400 p.T (rack c s z).gen U univ univ (2 * p.a 815) :=
    QC.of_strips p.V_pos fun y =>
      (hu y).quiet (by rintro (_ | _) <;> rfl) fun _ _ => .of_forall (fun _ _ _ => rfl)
  have q' := (q.order (by decide : 361 ≤ 400)).weaken (by spend [] : _ ≤ p.a 815.1)
  refine ⟨⟨.of_contDiff q.smooth, fun _ => cyclic_blank _, fun _ _ _ _ _ => rfl,
    fun _ => (wave_zero_iff _).mpr fun _ _ => rfl, fun _ _ => q'.eOn trivial, fun _ => q'⟩, ?_⟩
  intro i t b
  let L := ContinuousLinearMap.apply ℝ ℝ (unitVec i : R3)
  have hn : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    simpa [L] using x.le_opNorm (unitVec i)
  exact ((((h.ok.C.grad hj).sharp p.V_pos b).order (by decide)).map L).weaken (by spend [hn])

include h in
lemma braced [CompleteSpace E] (hl : l ≤ 361)
    (good : Good v) (cyclic : ∀ t, Cyclic (v t)) (wave : ∀ t, Waveform m (v t))
    (ultra : ∀ t, Ultra c l (v t) D) (zone : ∀ t, Zoned (v t) (s.wide c)) (z) :
    Gauge (rack c s z) m l (fun t x => brace p z x • v t x)
      (fun _ => p.a 893 * D) (fun _ => p.a 893 * D) := by
  have bs y := (mask_brace (c := c) (s := s) (z := z) y).bare.order hl
  let b := bs z
  have w t : Lives (brace p z • v t) (deck p z 10) := brace_lives.smul _
  have hz t : Zoned (brace p z • v t) (s.wide c) := (zone t).mask (fun x => brace p z (x, 0))
  have q t : QC p l p.T (rack c s z).gen (brace p z • v t) univ univ (p.a 893 * D) := by
    exact (fixed h (fun y => (((bs y).qc t).subset (subset_univ _) subset_rfl).smul (ultra t y))
      (w t) (hz t)).weaken (by spend [(ultra t).nonneg])
  refine ⟨b.good.smul good, fun t x β γ e =>
      congrArg₂ _ (b.cyclic t x β γ e) (cyclic t x β γ e),
    fun hf t => plain (w t) (hz t) hf, ?_, fun t _ => (q t).eOn trivial, q⟩
  exact fun t => (wave t).mask (fun x => brace p z (x, 0))

/-! ## Weighted input and output prices -/

lemma on_strip {r} (w : Lives F (deck p z 10)) (hD : 0 ≤ D) (b)
    (good : |z - r| ≤ (p.a 814)⁻¹ → EOn p l (slice F b) (strip p r) D) :
    EOn p l (slice F b) (strip p r) D := by
  by_cases near : |z - r| ≤ (p.a 814)⁻¹
  · exact good near
  refine (HolderJetOn.zero.weaken hD).congr (fun x hx => ?_)
  filter_upwards [w.evt (deck_closed ..) (x := x) (fun hy => near (price_near hy hx))]
    with y hy using hy b

def source (p : CostBounds) (z : ℝ) (m : ℕ) (v : Gas) (t : ℝ) (x : World) :=
  brace p z x • mode m (v t) x

variable {r b : ℝ} {v : Gas}

include h in
omit [p.Ready] in
lemma input_compact (g : Bin c k s v r b) (z m) :
    CompactX (source p z m v) :=
  ⟨_, h.ok.compact, fun t =>
    ((g.within.mono (h.ok.C.mono (by norm_num)) t).mode m).smul' _⟩

include h

lemma input (g : Bin c k s v r b) (hm : m ≤ p.M) (z) :
    Gauge (rack c s z) m k (source p z m v)
      (fun t => p.a 894 * s.discount r * b / c.w s.tier t z m)
      (fun _ => p.a 894 * p.infl r * b) := by
  let q := g.packet
  have hb := g.packet.cash
  have hk : k ≤ 361 := h.low.trans (by decide)
  have u := braced h hk (q.good.mode m) (fun t => (q.cyclic t).mode m)
    (fun t => waveform_mode m (q.cont t) (q.cyclic t)) (fun t => (q.ultra t).mode m)
    (fun t => (g.zoned t).mode m) z
  refine { u with
    qc := fun t => (u.qc t).weaken (by spend [hb])
    sharp := fun t β => ?_ }
  let w := h.ok.weights
  have pos := (w.law s.tier).pos t z m
  have bg := (mask_brace (c := c) (s := s) (z := z) z).bare.order hk
  rw [← mul_div_cancel₀ (_ / c.w _ t z m) (show (2 : ℝ) ≠ 0 by norm_num)]
  apply sharp_of_strips p.V_pos
  intro y
  refine on_strip (brace_lives.smul _) (by spend [pos, hb]) β (fun near => ?_)
  exact (((bg.sharp t β).subset (subset_univ _)).smul (q.priced t y m β)).weaken
    (by spend [pos, hb, w.near near s.tier t (m := m) (by omega), (w.law s.tier).pos t y m])

lemma output (hl : l ≤ 400) (hm : m ≤ p.M) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (g : Gauge (rack c s z) m l v B Q)
    (w : Within (deck p z 10) v)
    (bill : ∀ t, 8 * B t * c.w s.tier t z m ≤ s.discount r * b)
    (pay : ∀ t, Q t ≤ p.infl (r + 1) * b) :
    Ball c l s' (port c v) (p.a 880.14 * b) := by
  let P := h.ok.weights
  have u := moving h g w
  refine Packet.enter_push ?_ h.ok h.hi hl (N := p.M) (by omega)
    (a := r + 1) (by positivity) (fun t => (u t).1)
  refine .of_waveform (P.law _) (by spend [hb]) hm g.good g.cyclic g.wave ?_
    (fun t => (u t).2.weaken (pay t))
  intro t y β
  have pos := (P.law s'.tier).pos t y m
  refine on_strip (w t) (by spend [hb, pos]) β (fun near =>
    ((g.sharp t β).subset (subset_univ _)).weaken ?_)
  rw [abs_sub_comm] at near
  have hs := (Slot.discount_mono h.le hr).trans (s'.discount_step r)
  have hy := (P.weaken h.le.1 t y m).trans (P.near near _ _ (by omega))
  spend [hs, hy, pos, g.bp t, bill t, hb]

variable [Moments p]

lemma fire (g : Bin c k s v r b) (hm : m ≤ p.M)
    {J : Set (Fin 3)} {d : Bath p} {W : Sheet} {μ χ : Screen} {K}
    (box : Box d (rack c s z) J k W μ χ)
    (liner : Liner f c W K) (live : Lives μ K) (small : K ⊆ deck p z 1) :
    Melt h (port c (fun t => μ • mode m (v t))) (b / p.a 896) := by
  have hb := g.packet.cash
  let w := h.ok.weights.law s.tier
  have pos t := w.pos t z m
  obtain ⟨u, e, hu, he, wu, we, ht⟩ := box.solve h.span liner.closed live
    (input h g hm z) (input_compact h g z m)
    (fun _ _ le => div_le_div_of_nonneg_left (by spend [hb]) (pos _) (w.time le _ _))
    monotone_const (fun t => by
      spend [s.discount_low g.high, p.infl_upper g.high, hb, pos t,
        h.ok.weights.upper s.tier t z (m := m) (by omega)])
  have sub := small.trans (deck_mono (by norm_num : (1 : ℝ) ≤ 10))
  refine h.ship liner wu we (fun _ => live.smul _) ?_ ?_ (fun x => (ht x).cong ?_)
  · refine (output h (by have := h.low; omega) hm g.low
        (b := p.a 895 * b) (by spend [hb]) hu (wu.mono sub) ?_ ?_).weaken (by spend [hb])
    · exact fun t => by spend [hb, pos t]
    · intro t; rw [p.infl_step]; spend [hb]
  · refine (output h h.ord hm g.low
        (b := p.a 895 * b / p.V) (by spend [hb]) he (we.mono sub) ?_ ?_).weaken (by spend [hb])
    · exact fun t => by spend [hb, pos t]
    · intro t; rw [p.infl_step]; spend [hb]
  · intro t
    congr 2
    rcases x with ⟨x, β⟩
    change _ = μ (x, β) • mode m (v t) (x, β)
    by_cases hx : x ∈ K
    · rw [source, (brace_around (small hx)).self_of_nhds, one_smul]
    · rw [live x hx, zero_smul, zero_smul]

end

/-!
## Compensated grids on a deck

Core tiles: horizontal bounds and angular bounds corrected for
horizontal phase. `align` checks this spec (`together`): two
points in a deck tile can, up to small vertical movement and
irrelevant offsets, be connected by a static-test `Step`.
On decks with trivial angles we don't have a canonical lane,
but then we don't constrain angles at all.

We finish assembling the core solver (`ready`), assuming the
`Roof` geometry: a framed extension on each deck with lag paid
in horizontal directions and vertical Gram entry suitable for
freezing on each tile.
-/

def level : Mat 3 3 :=
  1 - (EuclideanSpace.proj 2).smulRight (unitVec 2)

lemma level_eq (x : R3) : level x = x - x 2 • unitVec 2 := rfl

lemma level_high (x y : R3) : level y - level x = high y (x 2) - x := by
  rw [level_eq, level_eq, high, sub_smul]; abel

lemma level_le (x : R3) : ‖level x‖ ≤ 2 * ‖x‖ := by
  rw [level_eq]
  apply (norm_sub_le ..).trans
  rw [norm_smul, norm_unitVec, mul_one]
  linarith [PiLp.norm_apply_le x 2]

def phase (c : Camera p) (z : ℝ) (i : AngIdx) : Rule :=
  (ContinuousLinearMap.proj i : Ang →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ..) +
  c.K i • ((c.axis (c.lane z)).comp (level.comp (ContinuousLinearMap.fst ..)))

lemma phase_eq (z i x) :
    phase c z i x = x.2 i + c.K i * c.axis (c.lane z) (level x.1) := rfl

def neighbor (c : Camera p) (s : Slot) (z : ℝ) : Gen → Close
| .inl j => fun x y => |y.1 j.castSucc - x.1 j.castSucc| ≤ p.a 700.0006 * p.rx
| .inr i => fun x y => ¬(rack c s z).flat → i ≠ probe →
    ∃ k : ℤ, |phase c z i y - phase c z i x + k| ≤ p.a 700.001 * p.ra i

def together (c : Camera p) (s : Slot) (z : ℝ) : Close :=
  fun x y => ∀ i, neighbor c s z i x y

variable [p.Ready] (h : Task f c k s s' a) {z : ℝ}

lemma phase_gen (i j) : |phase c z i ((rack c s z).gen j)| ≤ p.ra i := by
  rw [phase_eq, level_eq]
  rw [show ((rack c s z).gen j).1 2 = 0 from Camera.gen_vertical .., zero_smul, sub_zero]
  cases j with
  | inl j =>
    simp [rack, Camera.gen, Camera.phase]
    exact (p.ra_pos i).le
  | inr j =>
    simp only [rack, Camera.gen, map_zero, mul_zero, add_zero]
    by_cases e : i = j
    · simp [e, abs_of_pos (p.ra_pos j)]
    · simp [e, (p.ra_pos i).le]

include h

lemma round (S : Set World) (i) :
    Cover (rack c s z) S (neighbor c s z (.inr i)) (p.a 892.5) := by
  by_cases hi : i = probe
  · exact Cover.one.mono (by spend []) fun _ _ _ _ ne => absurd hi ne
  by_cases hf : (rack c s z).flat
  · exact Cover.one.mono (by spend []) fun _ _ _ ne => absurd hf ne
  let n := ⌈(p.a 700.0005 * p.ra i)⁻¹⌉₊
  have lo : (p.a 700.0005 * p.ra i)⁻¹ ≤ n := Nat.le_ceil _
  have up : (n : ℝ) ≤ (p.a 700.0005 * p.ra i)⁻¹ + 1 := (Nat.ceil_lt_add_one (by spend [])).le
  have fit : Fits (rack c s z) ((n : ℝ) • phase c z i) := by
    refine ⟨fun x => ?_, fun j => ?_, fun t x => ?_, fun e => absurd e hf⟩
    · simp only [smul_apply, smul_eq_mul, phase_eq, Pi.zero_apply, zero_add,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      have b : |c.axis (c.lane z) (level x)| ≤ _ := (c.axis _).le_opNorm _
      spend [lo, up, h.ok.axis (c.lane z), h.ok.K_le i, b, level_le x]
    · rw [smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      spend [lo, up, phase_gen (c := c) (s := s) (z := z) i j]
    · simp [phase_eq, probeShift, hi]
  refine (Cover.periodic fit (n := n) (by spend [lo]) (by spend [lo, up]) ?_).mono (by spend []) ?_
  · intro x b d eq
    obtain ⟨k, hk⟩ := eq i
    refine ⟨k, ?_⟩
    simp only [smul_apply, smul_eq_mul, phase_eq, hk]; ring
  · rintro x y ⟨k, hk⟩ _ _
    simp only [smul_apply, smul_eq_mul] at hk
    rw [mul_comm (k : ℝ), ← mul_sub, ← mul_add, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hk
    exact ⟨k, by spend [lo, hk]⟩

lemma diam {x} (hx : x ∈ c.C 1000) (i) :
    |x i - c.h 0 i| ≤ p.a 885 := by
  apply (PiLp.norm_apply_le (x - c.h 0) i).trans
  have d := Edge.back h (c.e x) 0
  rw [sub_zero, h.ok.left hx] at d
  spend [d, h.ok.inside hx, h.ok.radius.1, h.ok.radius.2]

lemma risers :
    ∃ (n : ℕ) (y : Fin n → ℝ), (n : ℝ) ≤ p.a 892.3 ∧
      ∀ x : World, x.1 ∈ c.C 1000 → ∑ i, spine p (y i) x = 1 := by
  obtain ⟨n, y, hn, sum⟩ := centers (p := p) ⟨by spend [], le_rfl⟩ (c.h 0 2)
  exact ⟨n, y, hn, fun x hx => by
    simp only [spine, band, blank, div_one]
    exact sum _ (diam h hx 2)⟩

lemma grid (z) :
    Cover (rack c s z) {x | x.1 ∈ c.C 1000} (together c s z) (p.a 893) := by
  refine Cover.all (by simp [Gen, AngIdx]) ?_
  rintro (j | i)
  · let i := j.castSucc
    refine (Cover.space (M := (p.a 700.0005 * p.rx)⁻¹) ⟨by spend [], by spend []⟩ ?_
      (c.h 0 i) (fun _ hx => diam h hx i)).mono (by spend []) ?_
    · rintro (k | k)
      · simp [rack, Camera.gen, unitVec_apply]
        split_ifs <;> spend []
      · simp [rack, Camera.gen]; spend []
    · exact fun _ _ hx => hx.trans (by spend [])
  · exact round h _ _

variable {x y : World}

omit h in
lemma horizontal (ht : together c s z x y) :
    ‖high y.1 (x.1 2) - x.1‖ ≤ p.a 700.001 * p.rx := by
  have b (i : Fin 3) : ‖(high y.1 (x.1 2) - x.1) i‖ ≤ p.a 700.0006 * p.rx := by
    rw [PiLp.sub_apply]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show Fin.last 2 = 2 from rfl, high_z, sub_self, norm_zero]; spend []
    · have ne : j.castSucc ≠ 2 := Fin.castSucc_ne_last _
      simp only [high, PiLp.add_apply, PiLp.smul_apply,
        unitVec_apply, ite_eq_right ne, smul_zero, add_zero]
      exact ht (.inl j)
  exact (norm_le_sum_coord _).trans ((Finset.sum_le_sum fun i _ => b i).trans (by simp; spend []))

lemma align {W : Sheet} {l D} (g : Bare (rack c s z) l W D)
    (hx : x.1 ∈ deck p z 10) (ht : together c s z x y) :
    ∃ b, (∀ t, W t (y.1, b) = W t y) ∧ c.Step x (high y.1 (x.1 2), b) := by
  let F := (rack c s z).flat
  let P := c.phase (c.lane (x.1 2)) (high y.1 (x.1 2) - x.1)
  have aux i : ∃ r : ℝ, (¬F → i ≠ probe → ∃ k : ℤ, r = y.2 i + k) ∧
      |r - x.2 i + P i| ≤ p.a 700.001 * p.ra i := by
    by_cases req : ¬F ∧ i ≠ probe
    · obtain ⟨k, b⟩ := ht (.inr i) req.1 req.2
      rw [phase_eq, phase_eq, lane h hx (spread h req.1 hx)] at b
      refine ⟨_, fun _ _ => ⟨k, rfl⟩, ?_⟩
      unfold P Camera.phase
      rw [← level_high, map_sub]
      convert b using 2; ring
    · refine ⟨x.2 i - P i, fun a b => absurd (And.intro a b) req, ?_⟩
      ring_nf
      spend []
  choose b hb ha using aux
  refine ⟨b, fun t => ?_, high_z .., horizontal ht, ha⟩
  by_cases hf : F
  · exact g.blank hf t _ _ _
  rw [← g.quiet t (b probe - y.2 probe) y]
  unfold probeShift
  apply g.cyclic
  intro i
  by_cases e : i = probe
  · subst i; exact ⟨0, by simp⟩
  · simpa [e] using hb i hf e

/-! ## Roof geometry yields core answer -/

def slow : Set (Fin 3) := {2}ᶜ

def lip (c : Camera p) (z : ℝ) := c.C 350 ∩ deck p z 1
def hall (c : Camera p) (z : ℝ) := c.C 500 ∩ deck p z 2

structure Roof (_h : Task f c k s s' a) (z : ℝ) (W : Sheet) : Prop where
  lag : Lag (rack c s z) slow
  liner : Liner f c W (lip c z)
  frame : Bare (rack c s z) (k + 1) W (p.a 894)
  row (i) : Mild p k (cells W 2 i) (p.a 894)
  freeze {x : World} (hx : x.1 ∈ hall c z) :
    ∃ d : Bath p, ∀ y, y.1 ∈ hall c z → together c s z x y → ∀ t,
      |gram W 2 2 t y - d.glass 2 2 t y| ≤ d.c t / p.a 700.6

def window (c : Camera p) (z : ℝ) (u : Screen) := (cut c 300 * spine p z) * u
def outer (c : Camera p) (z : ℝ) (u : Screen) := (cut c 400 * rib p z) * u

abbrev Panel (c : Camera p) (s : Slot) (z : ℝ) :=
  Tile (rack c s z) (together c s z) (p.a 893)

variable {u v : Screen} {W : Sheet}

local macro "lev" : tactic => `(tactic| (constructor <;> norm_num))

lemma window_mem (hne : window c z u x ≠ 0) : x.1 ∈ lip c z := by
  simp only [window, Pi.mul_apply, mul_ne_zero_iff] at hne
  exact ⟨h.ok.C.mono (p.tick_room (by norm_num))
    (h.ok.C.supp (by lev) hne.1.1), spine_mem hne.1.2⟩

lemma over (tile : Panel c s z u v) (hne : window c z u x ≠ 0) : outer c z v x = 1 := by
  have hx : x.1 ∈ c.C 400 := h.ok.C.mono (by norm_num) (window_mem h hne).1
  simp only [window, Pi.mul_apply, mul_ne_zero_iff] at hne
  have hc : cut c 400 x = 1 := (h.ok.C.one (by lev) hx).self_of_nhds
  simp [outer, hc, tile.over hne.2, rib_over hne.1.2]

lemma outer_mem (hne : outer c z v x ≠ 0) : x.1 ∈ hall c z ∧ v x ≠ 0 := by
  simp only [outer, Pi.mul_apply, mul_ne_zero_iff] at hne
  exact ⟨⟨h.ok.C.mono (p.tick_room (by norm_num))
    (h.ok.C.supp (by lev) hne.1.1), rib_mem hne.1.2⟩, hne.2⟩

lemma box (r : Roof h z W) (tile : Panel c s z u v) (hne : outer c z v x ≠ 0) :
    ∃ d, Box d (rack c s z) slow k W (window c z u) (outer c z v) := by
  obtain ⟨hx, hv⟩ := outer_mem h hne
  obtain ⟨d, hd⟩ := r.freeze hx
  have hk := h.low
  refine ⟨d, r.lag, hk, r.frame, ?_, ?_, ?_, ?_, fun _ => over h tile, ?_⟩
  · simp [slow]; rintro _ j rfl; exact r.row j
  · exact ((((mask_cut h (by lev) z).mul (mask_band cell_ok le_rfl z)).mul tile.mask).order
      (by omega)).weaken (by spend [])
  · exact ((((mask_cut h (by lev) z).mul (mask_band bezel_ok le_rfl z)).mul tile.outer).order
      (by omega)).weaken (by spend [])
  · refine ⟨_, h.ok.compact, fun y hy β => ?_⟩
    by_contra hn
    exact hy (h.ok.C.mono (by norm_num) (outer_mem h hn).1.1)
  · simp only [slow, mem_compl_iff, mem_singleton_iff, not_not]
    rintro _ _ rfl rfl t y
    by_cases he : outer c z v y = 0
    · rw [he, zero_mul, abs_zero]; spend [d.pos t]
    rw [abs_mul]
    obtain ⟨hy, vy⟩ := outer_mem h he
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) (hd y hy (tile.close hv vy) t)
    have b : |cut c 400 y| ≤ 1 := by
      obtain ⟨l, u⟩ := h.ok.C.mem (i := 400) (by lev) y.1
      exact (abs_of_nonneg l).trans_le u
    simp only [outer, Pi.mul_apply, abs_mul]
    exact ProductBound.le_one (ProductBound.le_one b (abs_nonneg _) (bezel_ok.le _))
      (abs_nonneg _) (tile.le _)

variable {d b : ℝ} {m : ℕ} {g : Gas}

omit [p.Ready] in
lemma aggregate {ι : Type} {I : Finset ι} {f : ι → Gas}
    (sol : ∀ i ∈ I, Melt h (port c (f i)) b)
    (eq : ∀ t x, g t x = ∑ i ∈ I, f i t x) : Melt h (port c g) (I.card * b) :=
  (Melt.sum sol).congr fun t x => by
    simp only [port, Camera.push, slice, eq, Finset.smul_sum]

variable [Moments p]

lemma one (hg : Bin c k s g d b) (hm : m ≤ p.M) (r : Roof h z W) (tile : Panel c s z u v) :
    Melt h (port c (fun t x => window c z u x • mode m (g t) x)) (b / p.a 896) := by
  by_cases van : ∀ x, window c z u x = 0
  · refine (Melt.zero.congr ?_).weaken (by spend [hg.packet.cash])
    simp [port, Camera.push, slice, van]
  push Not at van
  obtain ⟨x, hne⟩ := van
  obtain ⟨bath, ready⟩ := box h r tile (x := x) (by rw [over h tile hne]; exact one_ne_zero)
  exact fire h hg hm ready r.liner
    (fun y hy β => by_contra fun hn => hy (window_mem h hn)) inter_subset_right

lemma one_deck (hg : Bin c k s g d b) (hm : m ≤ p.M) (r : Roof h z W) :
    Melt h (port c (fun t x => spine p z x • mode m (g t) x)) (b / p.a 895.9) := by
  obtain ⟨ι, inst, u, v, card, tile, sum⟩ := grid h z
  refine (aggregate h (I := Finset.univ) (fun i _ => one h hg hm r (tile i)) ?_).weaken ?_
  · intro t x
    simp only [window, Pi.mul_apply, ← Finset.sum_smul, ← Finset.mul_sum]
    by_cases hx : x.1 ∈ c.C 200
    · have hy : cut c 300 x = 1 :=
        (h.ok.C.one (by lev) (h.ok.C.mono (by norm_num) hx)).self_of_nhds
      rw [sum x (h.ok.C.mono (by norm_num) hx), hy, mul_one, one_mul]
    · rw [show mode m (g t) x = 0 from (hg.within t).mode m x.1 hx x.2, smul_zero, smul_zero]
  · rw [Finset.card_univ]; spend [hg.packet.cash, card, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

lemma one_mode (hg : Bin c k s g d b) (hm : m ≤ p.M) (r : ∀ z, ∃ W, Roof h z W) :
    Melt h (port c (fun t => mode m (g t))) (b / p.a 895.8) := by
  obtain ⟨n, y, hn, sum⟩ := risers h
  refine (aggregate h (I := Finset.univ)
    (fun i _ => one_deck h hg hm (r (y i)).choose_spec) ?_).weaken ?_
  · intro t x
    rw [← Finset.sum_smul]
    by_cases hx : x.1 ∈ c.C 200
    · rw [sum x (h.ok.C.mono (by norm_num) hx), one_smul]
    · rw [show mode m (g t) x = 0 from (hg.within t).mode m x.1 hx x.2, smul_zero]
  · rw [Finset.card_univ, Fintype.card_fin]
    spend [hg.packet.cash, hn, Nat.cast_nonneg (α := ℝ) n]

lemma ready (r : ∀ z, ∃ W, Roof h z W) : CoreCase h := by
  intro g d b hg
  refine (aggregate h (I := Finset.range (p.M + 1))
    (fun m hm => one_mode h hg (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) r)
    (fun t x => congrFun (hg.packet.through t).symm x)).weaken ?_
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
  spend [hg.packet.cash]

end Core
end PressureFeedback.ChamberPackets.Furnace

end

end OAI.MathematicalPhysics.NavierStokes
