module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Chain
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Counting.Diagonal
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PlateProof


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.Purify.Counting

open VortexLayer.Spec Filter Metric Set
open scoped FastVector

variable {p : TierBudgets} {w : Weight}

/-! ## Locality

We need to close the invariant at a single point (the center), assuming
hypotheses on an `audit` ball around it. Use boxes shrinking in small steps,
optionally restricted to a y lane (width small compared to one switch
profile stripe). This is crucial for the affine fork, and for keeping
seat-specific price at talk (also requires a price paid throughout an
unrestricted box).
-/

/-- We will audit at this center. -/
structure Venue (p : TierBudgets) where
  X : R3
  S : Set R3
  room : audit p X ⊆ S

/-- After n steps. With anchors a, constrain y to their lane.
Thus use ∅ for broadband work, a singleton through a fork. -/
structure Box (v : Venue p) (a : Set ℝ) (n : ℕ) (Y : R3) : Prop where
  dist : ‖Y - v.X‖ + n * p.V ^ (0.645 : ℝ) ≤ p.V ^ (0.65 : ℝ)
  lane (y) : y ∈ a → |Y 1 - y| + n * p.V ^ (0.095 : ℝ) ≤ p.V ^ (0.099 : ℝ)

variable {v : Venue p} {a : Set ℝ} {n : ℕ} {Y Z : R3}
variable {d e : Log} {o : Op} {μ : Mark}

theorem room_steps (h : n ≤ 20) :
    n * p.V ^ (0.645 : ℝ) ≤ p.V ^ (0.65 : ℝ) ∧
    n * p.V ^ (0.095 : ℝ) ≤ p.V ^ (0.099 : ℝ) := by
  have hn : (n : ℝ) ≤ 20 := by exact_mod_cast h
  constructor <;> payfund [hn]

namespace Box

theorem wide (h : Box v a n Y) : Box v ∅ n Y :=
  ⟨h.dist, by simp⟩

theorem center (v : Venue p) (hn : n ≤ 20) : Box v ∅ n v.X :=
  ⟨by simpa using (room_steps (p := p) hn).1, by simp⟩

theorem pin (h : Box v ∅ n Y) (hn : n ≤ 20) : Box v {Y 1} n Y :=
  ⟨h.dist, by simpa using (room_steps (p := p) hn).2⟩

theorem slot {y} (h : Box v {y} n Y) : |Y 1 - y| ≤ p.V ^ (0.099 : ℝ) :=
  (le_add_of_nonneg_right (by payfund [])).trans (h.lane y rfl)

theorem inside (h : Box v a n Y) {z : R3} (hz : ‖z‖ ≤ 100) : Y + z ∈ audit p v.X := by
  rw [audit, mem_closedBall, dist_eq_norm_sub, add_sub_right_comm]
  have hl : ‖Y - v.X‖ ≤ p.V ^ (0.65 : ℝ) :=
    (le_add_of_nonneg_right (by payfund [])).trans h.dist
  payfund [hl, hz]

theorem audit_mem (h : Box v a n Y) : Y ∈ audit p v.X := by
  simpa using h.inside (z := 0) (by norm_num)

theorem in_plot (h : Box v a n Y) (μ : Mark) {z} (hz : z ∈ cube2 2) :
    Y + μ.embed z ∈ v.S :=
  v.room (h.inside ((μ.embed_bound hz).trans (by norm_num)))

theorem shift {A B D r s : ℝ} (h : A + (n + 1 : ℕ) * r ≤ s)
    (ht : B ≤ D + A) (hd : D ≤ r) :
    B + n * r ≤ s := by
  push_cast at h
  linarith

theorem step (h : Box v a (n + 1) Y)
    (hd : ‖Z - Y‖ ≤ p.V ^ (0.645 : ℝ))
    (hl : a ≠ ∅ → |Z 1 - Y 1| ≤ p.V ^ (0.095 : ℝ)) :
    Box v a n Z :=
  ⟨shift h.dist (norm_sub_le_norm_sub_add_norm_sub ..) hd,
    fun y hy => shift (h.lane y hy) (abs_sub_le ..) (hl (Set.nonempty_of_mem hy).ne_empty)⟩

theorem near (h : Box v a (n + 1) Y) (hd : Dist.dist Z Y ≤ 100) : Box v a n Z := by
  rw [dist_eq_norm_sub] at hd
  exact h.step (hd.trans (by payfund [])) (fun _ =>
    (PiLp.norm_apply_le (Z - Y) 1).trans (hd.trans (by payfund [])))

theorem around (h : Box v a (n + 1) Y) (μ : Mark) {z} (hz : z ∈ disk 6) :
    Box v a n (Y + μ.embed z) := by
  apply h.near
  rw [dist_eq_norm_sub, add_sub_cancel_left]
  exact (μ.norm_embed_apply z).trans (by payfund [mem_disk.mp hz])

theorem back (h : Box v a (n + 1) Y)
    {s : Setting p} (hp : Plates s p.hard) {g : Shear}
    (hg : g ≠ .slide) (ha : a ≠ ∅ → g.coord = 1) : Box v a n (g.back s Y) := by
  apply h.step
  · rw [Shear.back, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact (hp.short hg Y).trans (by payfund [])
  · intro hh
    rw [← ha hh, Shear.back_coord, sub_self]
    payfund []

theorem reach (h : Box v a (n + 1) Y) (ha : o = .talk → a = ∅)
    (hz : Z ∈ o.reach p Y) : Box v a n Z :=
  h.step hz.1 (fun hn => hz.2 (mt ha hn))

theorem room (h : Box v a (n + 1) Y) (hd : d.Good p o v.S) :
    o.reach p Y ⊆ d.tape.dom :=
  fun _ hz => hd.subset (v.room (h.wide.reach (fun _ => rfl) hz).audit_mem)

end Box

/-! ## Payment from box to box -/

/-- A pair paid throughout a box. -/
def Paid (v : Venue p) (a : Set ℝ) (n : ℕ) (z : Pair)
    (w : Weight) (μ : Mark) (H : ℝ) :=
  ∀ Y, Box v a n Y → z.Cost w μ Y H

variable {z : Pair} {u : Weight} {H K : ℝ}

namespace Paid

theorem mono (h : Paid v a n z w μ H) (hk : H ≤ K) : Paid v a n z w μ K :=
  fun _ hy i => (h _ hy i).mono hk

theorem pass (h : Paid v a n d.stop w μ H) (ht : d.Then e v.S) :
    Paid v a n e.start w μ H :=
  fun _ hy i => (h _ hy i).congr (fun x => ht i (hy.in_plot μ x.property))

theorem frees (h : Paid v a n z w μ H) (hc : Cheaper u w 1) :
    Paid v a n z u μ H :=
  fun _ hy i => (hc.sheet (h _ hy i)).mono (one_mul H).le

theorem source (h : Paid v a n z w μ H) (hl : Lamp p μ w)
    (hy : Box v a (n + 1) Y) (i) : Source p μ Y (z.get i) w H :=
  ⟨hl, fun _ hd => h _ (hy.near hd) i⟩

theorem covers (h : Paid v a n z w μ H) (hy : Box v a (n + 1) Y)
    (ha : o = .talk → a = ∅) :
    ∀ Z ∈ o.reach p Y, z.Cost w μ Z H :=
  fun _ hz => h _ (hy.reach ha hz)

end Paid

/-! ## X transport across relabeling

For a shear relabeling, a pure x-plot is unchanged up to a constant matrix.
-/

theorem Paid.swap_x (h : Paid v a n d.stop w .x H)
    {s : Setting p} (hp : Plates s p.hard) {g : Shear}
    (hg : g ≠ .slide) (ha : a ≠ ∅ → g.coord = 1)
    (ht : d.Swap e s g v.S) :
    Paid v a (n + 1) e.start w .x (p.hard * g.surge s * H) := by
  intro Y hy i
  have f := h _ (hy.back hp hg ha) i
  refine ((f.map (g.mat s i Y)).mono (mul_le_mul_of_nonneg_right
    (hp.mat g i 0 Y).norm_le f.nonneg)).congr fun z => ?_
  exact (ht.line (t := z.val 0) (hy.in_plot .x z.property) i).symm

/-! ## An amplification stage -/

variable {m : Mint p} {i j : ℕ}
variable {C : ℝ}

/-- Amplifier stroke: propagate and read leakage. -/
theorem Paid.amp (h : Paid v ∅ n d.start (m.amp j i) .x H)
    (hd : d.Good p o v.S) (hi : i ≤ p.modules) (hp : Tape.priceOK p H)
    (hn : n + 1 ≤ 20 := by decide) :
    Paid v ∅ (n + 1) d.stop (m.amp j i) .x (2 * H) ∧ d.SmallLeak m.s i v.X := by
  have ride {Y} (hy : Box v ∅ (n + 1) Y) {t} (ht : t ∈ d.tape.I) :=
    hd.report.propagate rfl (fun _ => rfl) (hy.room hd)
      (m.amp_valid j hi).toNice hp (h.covers hy (fun _ => rfl)) ht
  exact ⟨fun _ hy => (ride hy hd.report.right).1, fun _ ht =>
    m.amp_leak j hi ((ride (Box.center v hn) ht).2.2 false)⟩

theorem Ready.amplify (h : Ready m C) (v : Venue p)
    (hj : j < p.rounds) (hi : i < p.modules)
    {d : AmpLog} (hd : d.Good m.s i v.S)
    (hin : ∀ Y ∈ audit p v.X, m.book.AmpAt j i Y d.start) :
    m.book.AmpAt j (i + 1) v.X d.stop ∧ d.Sieved m.s i v.X := by
  have seed : Paid v ∅ 0 d.scrub.start (m.amp j i) .x (funds p i) := by
    simp only [SpectralBudget.AmpAt, ite_eq_right hi.ne] at hin
    exact fun _ hy => hin _ hy.audit_mem
  have lo := funds_lo p i
  have up := funds_hi hi.le

  have r₁ := seed.amp hd.scrub hi.le (by constructor <;> payfund [lo, up])
  have r₂ := (r₁.1.pass hd.to_amp).amp hd.amp hi.le (by constructor <;> payfund [lo, up])
  have sw := r₂.1.swap_x h.plates (by simp) (by simp) hd.swap_amp
  rw [Shear.surge] at sw
  have r₃ := sw.amp hd.amp' hi.le (by constructor <;> payfund [lo, up])
  have r₄ := (r₃.1.pass hd.to_scrub').amp hd.scrub' hi.le (by constructor <;> payfund [lo, up])
  refine ⟨?_, r₁.2, r₂.2, r₃.2, r₄.2⟩

  -- Sharp trade: drop along with budget
  have hs : Paid v ∅ 5 d.stop (m.amp j i) .x (p.tierBudget 159000 * m.s.A * funds p i) :=
    r₄.1.mono (by payfund [lo])
  have small {n Y} (hy : Box v ∅ (n + 1) Y) k :
      ∀ z ∈ disk 6, ‖d.stop.get k (Y + Mark.x.embed z)‖ ≤ p.D ^ (-0.08 : ℝ) :=
    fun _ hz => hd.scrub'.report.bound hd.scrub'.report.right k
      (hd.scrub'.subset (v.room (hy.around _ hz).audit_mem))
  have fresh : Paid v ∅ 6 d.stop (m.amp j (i + 1)) .x (funds p (i + 1)) :=
    fun _ hy k => m.to_amp h.beam j hi (fun _ hz => hs _ (hy.around _ hz) k) (small hy k)

  rw [SpectralBudget.AmpAt]
  split
  · rename_i he; rw [he] at fresh
    have mid := Box.center v (n := 7) (by decide)
    exact fun k => m.to_head h.beam hj (fun _ hz => fresh _ (mid.around _ hz) k) (small mid k)
  · exact fresh _ (Box.center v (by decide))

/-! ## Paced sorter currency and transitions -/

/-- Sorter allowance after n steps. -/
def pace (p : TierBudgets) (n : ℕ) :=
  p.tierBudget 229100 ^ n * p.b ^ (-101 : ℝ)

theorem pace_step (p : TierBudgets) (n) : pace p (n + 1) = p.tierBudget 229100 * pace p n := by
  rw [pace, pow_succ', mul_assoc, pace]

theorem pace_high (hn : n ≤ 20) : pace p n ≤ p.b ^ (-102 : ℝ) := by
  have h : p.tierBudget 229100 ^ n ≤ p.tierBudget 229100 ^ 20 :=
    pow_le_pow_right₀ (by payfund []) hn
  unfold pace
  payfund [h]

theorem pace_low (p : TierBudgets) (n) : p.D ^ (-0.1 : ℝ) ≤ pace p n := by
  have h : 1 ≤ p.tierBudget 229100 ^ n := one_le_pow₀ (by payfund [])
  unfold pace
  payfund [h]

theorem pace_ok (hn : n ≤ 20) : Tape.priceOK p (pace p n) :=
  ⟨pace_low .., (pace_high hn).trans (by payfund [])⟩

theorem pace_double : 2 * pace p n ≤ pace p (n + 1) := by
  rw [pace_step]
  payfund [pace_low p n]

abbrev StagePay (v : Venue p) (a : Set ℝ) (n : ℕ) (z : Pair)
    (w : Weight) (μ : Mark) :=
  Paid v a n z w μ (pace p n)

theorem Paid.flow (h : StagePay v a n d.start w μ)
    (hd : d.Good p o v.S) (hw : Nice p w) (hn : n ≤ 20 := by decide)
    (ha : o = .talk → a = ∅ := by simp) (hm : o.mark μ := by simp [Op.mark, Op.amp]) :
    StagePay v a (n + 1) d.stop w μ :=
  fun _ hy i => ((hd.report.propagate rfl hm (hy.room hd) hw (pace_ok hn)
    (h.covers hy ha) hd.report.right).1 i).mono pace_double

theorem earn_red (hd : d.Good p .scrub v.S) (hy : Box v a (n + 2) Y) (i) :
    Source p .x Y (d.stop.get i) (redW p) (pace p (n + 1)) :=
  ⟨(red_valid p).lamp (redSolo p) _,
    fun _ hz => (hd.report.create_x rfl rfl ((hy.near hz).room hd)
      (red_valid p).toNice (red_width p) i).mono (pace_low ..)⟩

theorem earn_blue (hd : d.Good p o v.S) (ho : o = .scrub ∨ o.isY = true)
    (hy : Box v a (n + 2) Y) (i) :
    Source p .y Y (d.stop.get i) (blueW p) (pace p (n + 1)) :=
  ⟨(blue_valid p).lamp (blueSolo p) _,
    fun _ hz => (hd.report.create_y rfl ho ((hy.near hz).room hd)
      (blue_valid p).toNice (blue_width p) i).mono (pace_low ..)⟩

theorem Color.heat (c : Color p) (hb : Beam p 1)
    (hd : d.Good p .heat v.S) (h : StagePay v a n d.start c.base c.mark)
    (hn : n ≤ 20 := by decide) :
    StagePay v a (n + 2) d.stop c.glazed .xy :=
  fun _ hy i => (c.dye hb
    ((h.flow hd c.lamp.toNice hn).source c.lamp hy i)
    (earn_blue hd (.inr rfl) hy i)).mono (pace_step ..).ge

/-! ## Warps for xy transport -/

variable {y : ℝ} {g : Shear}

/-- Paying across a mask or tilt switch when the fee change covers
composition on small windows: also multiply by the matrix, and glue. -/
theorem Paid.warp (t : StagePay v {y} n d.stop w .xy)
    (h : Ready m C) (hg : g = .mask ∨ ∃ a, g = .tilt a) (hu : Nice p u)
    (hr : Warp m C y g w u) (hs : d.Swap e m.s g v.S) :
    StagePay v {y} (n + 2) e.start u .xy := by
  intro X hx i
  obtain ⟨short, coord, pitch, surge⟩ :
      g ≠ .slide ∧ g.coord = 1 ∧ g.pitch p = p.stripe ∧ g.surge m.s = 1 := by
    rcases hg with rfl | ⟨_, rfl⟩ <;> exact ⟨by simp, rfl, rfl, rfl⟩
  have low := pace_low p n
  refine (h.spot.glue hu (A := p.tierBudget 228000 * pace p n) ?_).mono ?_
  · intro z hz
    have hy := hx.around .xy hz
    let Y := X + Mark.xy.embed z
    have hb := hr Y hy.slot (t _ (hy.back h.plates short (fun _ => coord)) i)
    have matrix : Bound u .xy Y (g.mat m.s i) (p.tierBudget 227000 * p.hard) := by
      have hj k : JetBoundOn k 2 1⁻¹ (plot .xy Y (g.mat m.s i)) (cube2 3) p.hard := by
        intro z' _
        have hm := h.plates.mat g i k (Y + Mark.xy.embed z')
        rw [pitch, surge, mul_one] at hm
        exact hm.pull _ (by payfund [Mark.xy.embed_norm])
      exact h.fees.gev hu le_rfl (by payfund []) (hu.allows.mono (by payfund []))
        (fun k => (hj k).weaken (by payfund [])) (fun _ hz => (hj 0 _ hz).norm_le)
    have hm := restrict matrix h.disk_cube
    refine ((hm.clm_apply hb).congr ?_).mono (by rw [sheet_loss]; payfund [low])
    intro a
    simp only [Y, plot, map_add, ← add_assoc,
      hs _ (hy.in_plot .xy (h.disk_cube a.property))]
  · rw [pace_step p (n + 1), pace_step]; payfund [low]

/-- Depending on lane, choose a color (horizontal price) after the mask switch.
After re-glazing it will pay for the strong diagonal fee across tilt. -/
theorem Paid.mask (t : StagePay v {y} n d.stop (m.stripe j).glazed .xy)
    (h : Ready m C) (hs : d.Swap e m.s .mask v.S) (a : Bool) :
    ∃ (c : Color p) (b : Bool), StagePay v {y} (n + 2) e.start c.base c.mark ∧
      Warp m C y (.tilt a) c.glazed (m.strong j b) := by
  rcases h.fork a y with ⟨b, hf⟩ | hf
  · refine ⟨m.stripe j, b, ?_, h.affine j hf m.for_tilt⟩
    have hx : StagePay v {y} n d.stop (m.stripe j).base .x :=
      fun _ hy i => (stripe_x (t _ hy i) (m.stripe j).plain).mono (by simp)
    have sw := hx.swap_x h.plates (by simp) (fun _ => rfl) hs
    rw [show Shear.mask.surge m.s = 1 from rfl] at sw
    exact fun Y hy k => (sw Y (hy.near (by simp)) k).mono
      (by rw [pace_step p (n + 1), pace_step]; payfund [pace_low p n])
  · exact ⟨m.dark j, true, t.warp h (.inl rfl) (m.dark j).lamp.toNice
      (h.affine j hf (Mint.for_mask p)) hs, h.dark a j true⟩

/-! ## Sorter propagation and readouts -/

theorem Paid.sieved {f} (h : StagePay v a n d.start (full p f) .xy)
    (hd : d.Good p o v.S) (hf : Fair p f)
    (hx : Box v a (n + 1) v.X)
    (m : Mint p) {keep : R2 → Prop} (hk : ∀ k, f k < 150 * β p → keep k)
    (hn : n ≤ 20 := by decide) (ha : o = .talk → a = ∅ := by simp)
    (hm : o.mark .xy := by simp [Op.mark, Op.amp]) :
    d.SourceSieve m.s v.X keep := by
  intro t ht
  have room := hx.room hd
  obtain ⟨hz, hu, _⟩ := hd.report.propagate rfl hm room hf.full.toNice
    (pace_ok hn) (h.covers hx ha) ht
  have hi := pace_high (p := p) hn
  have thresh : 150 * β p ≤ topFee p := by payfund []
  refine ⟨hf.full.sieve (hz true) thresh hk (by payfund [hi]) (by payfund [hi]),
    hf.full.sieve hu thresh hk (by payfund [hi]) (by payfund [hi]), ?_⟩

  -- For a better sup bound than the spectral budget, propagate in the trivial fee.
  have seed : Paid v a n d.start Weight.trivial .xy (p.D ^ (-0.1 : ℝ)) := by
    intro Y hy i
    refine sheet_tiny (by payfund []) fun z =>
      (hd.report.bound hd.report.left i
        (hd.subset (hy.in_plot _ z.property))).trans ?_
    change p.D ^ (-0.08 : ℝ) ≤ _ * Real.exp (-0)
    rw [neg_zero, Real.exp_zero]; payfund []
  have cheap := (hd.report.propagate rfl hm room (Nice.trivial p)
    ⟨le_rfl, by payfund []⟩ (seed.covers hx ha) ht).2.1
  exact fun z hmem => (cheap.norm_le ⟨z, hmem⟩).trans (by payfund [])

namespace Ready
variable (h : Ready m C) {s : SortLog}
include h

/-- From the invariant up to talk entry, treating one lane at a time. -/
theorem entry (hj : j < p.rounds) (g : s.Good m.s j v.S)
    (hin : ∀ Y ∈ audit p v.X, m.book.HeadAt j Y s.start) (y : ℝ) :
    ∃ b, StagePay v {y} 12 s.talk.start (m.strong j b) .xy := by
  -- Initial scrub upgrades to full xy price.
  have seed : StagePay v {y} 0 s.scrub.start (m.head j) .x :=
    fun Y hy i => (hin Y hy.audit_mem i).mono (by simp [pace])
  have fee := m.head_valid hj.le
  have base := seed.flow g.scrub fee.toNice
  have glazed : StagePay v {y} 2 s.scrub.stop (m.stripe j).glazed .xy :=
    fun _ hy i => (m.scrub h.beam hj.le
      (base.source (fee.lamp (m.orderSolo j) _) hy i)
      (earn_red g.scrub hy i) (earn_blue g.scrub (.inl rfl) hy i)).mono (pace_step ..).ge
  have pre := (glazed.pass g.to_mask).flow g.mask (m.stripe j).mixed.full.toNice

  -- Use one fork for the lane.
  obtain ⟨c, b, swap, warp⟩ := pre.mask h g.swap_mask (oddFlag j)
  have post := swap.flow g.mask' c.lamp.toNice
  have refilled := c.heat h.beam g.heat (post.pass g.to_heat)
  have tilt := (refilled.pass g.to_tilt).flow g.tilt c.mixed.full.toNice
  have nice := (m.strong_fair j b).full.toNice
  have strong := tilt.warp h (.inr ⟨_, rfl⟩) nice warp g.swap_tilt
  exact ⟨b, (strong.flow g.tilt' nice).pass g.to_talk⟩

theorem sort (v : Venue p)
    (hj : j < p.rounds) (g : s.Good m.s j v.S)
    (hin : ∀ Y ∈ audit p v.X, m.book.HeadAt j Y s.start) :
    m.book.AmpAt j 0 v.X s.stop ∧ s.Sieved m.s m.Λ j v.X := by
  -- Common price on wide box
  have entry := h.entry hj g hin
  have fees := m.common_fair j
  have shared : StagePay v ∅ 12 s.talk.start (m.sharedW j) .xy := by
    intro Y hy
    obtain ⟨b, paid⟩ := entry (Y 1)
    exact paid.frees (m.to_shared j b) Y (hy.pin (by decide))

  -- The center lane
  obtain ⟨b, strong⟩ := entry (v.X 1)
  have localFee := strong.frees (m.retain j b)
  let c := m.seat j b
  have seat : StagePay v {v.X 1} 13 s.talk.stop c.base .xy :=
    fun _ hy i => (g.talk.report.seat rfl rfl (hy.room g.talk)
      fees.full.toNice c.fair.full.toNice (m.surcharge j b)
      (pace_ok (by decide)) (pace_high (by decide))
      (shared.covers hy.wide (fun _ => rfl)) (localFee.covers hy (by simp))
      g.talk.report.right i).mono pace_double
  have heat := seat.pass g.to_heat'
  have finish := c.heat h.beam g.heat' heat

  -- Reading at center
  have hx {n} (hn : n ≤ 20) : Box v {v.X 1} n v.X := (Box.center v hn).pin hn
  have start := strong.mono (pace_high (by decide)) v.X (hx (by decide))
  have stop := finish.mono (pace_high (by decide)) v.X (hx (by decide))
  constructor
  · rw [SpectralBudget.AmpAt, ite_eq_right Tuned.modules_pos.ne]
    intro i
    exact (stripe_x (stop i) (m.enter_amp j b)).mono
      (le_trans (by payfund []) (funds_lo p 0))
  · exact {
      before := m.tight (m.strong_fair j b) (start false) (fun _ => m.off_double b)
      talk := shared.sieved g.talk fees (Box.center v (by decide)) m (fun _ => m.on_either hj.le)
      heat := ⟨b, heat.sieved g.heat' c.fair (hx (by decide)) m (fun _ => m.on_seat hj.le b)⟩
      after := m.narrow_glaze j b (stop false) }

theorem rule : m.book.Rule m.s m.Λ where
  toAccount := m.account h.beam
  sort hj _ _ g _ hs := h.sort ⟨_, _, hs⟩ hj g
  amp hj hi _ _ g _ hs := h.amplify ⟨_, _, hs⟩ hj hi g

end Ready

/-- All lists admit spectral accounts. -/
public theorem accounts : ∀ᶠ p in funded, ∀ s : Setting p, LegalPath s →
    ∀ Λ, ListOK p Λ → ∃ B : SpectralBudget p, B.Rule s Λ := by
  obtain ⟨C, hC⟩ := GlassAPI.stencil
  have lo : 0 < aperture C := by payfund [hC.big]
  have hi : aperture C ≤ 1 := by payfund [hC.big]
  filter_upwards [fee_rule, GlassAPI.plates, pennies C,
    beam one_pos le_rfl, beam lo hi] with p hf hp hc hb ha
  intro s h Λ hl
  let m : Mint p := ⟨s, h, Λ, hl⟩
  have ready : Ready m C := ⟨hC, hc, hp s h, hb, ha, hf⟩
  exact ⟨m.book, ready.rule⟩

end VorticityPreparation.LayerGeneration.Purify.Counting

end

end OAI.MathematicalPhysics.NavierStokes
