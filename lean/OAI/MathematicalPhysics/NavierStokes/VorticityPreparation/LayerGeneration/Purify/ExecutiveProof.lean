module

public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Statement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Raw.Done
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Raw.Leaks
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Amp.PacketAmplitudeInduction
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Executive.Play
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Counting.Sort
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PM.PMProof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Edges.Load
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Edges.Exit
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PlotFilterEstimates
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Write
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PlateProof

/-!
# Inter-stage invariant and rounds of purification

`Live` has stamp and track readings, through a slightly shrinking
plot territory. The physical endowment resets impulse size for the
next stage by reconstruction from these readings; vortex size already
covered via the last stage.

We do local arguments for the amplitude raw record around each desired
output point, using bigger balls about it for the spectral accounts.
-/

open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Executive

open Set Metric Filter LocalizedVorticity Lens
open scoped Topology ContDiff FastVector

variable {p : TierBudgets}

namespace Run
variable (r : Run p) {j k n : ℕ} {x y : R3}

/-! ## Territory and spending -/

def In (n : ℕ) (x : R3) :=
  r.d.h * (‖x‖ + n * p.V ^ (0.66 : ℝ)) ≤ p.tierBudget 37000

def Right (n : ℕ) (x : R3) :=
  2 * r.d.e + r.d.h * (n * p.V ^ (0.66 : ℝ)) ≤ r.d.h * x 0

lemma In.lit {r : Run p} (hx : r.In n x) : r.d.h * ‖x‖ ≤ p.tierBudget 37000 :=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by payfund [])) r.pos.le).trans hx

lemma Right.lit {r : Run p} (hx : r.Right n x) : 2 * r.d.e ≤ r.d.h * x 0 :=
  (le_add_of_nonneg_right (by payfund [])).trans hx

lemma In.hall {r : Run p} (hx : r.In n x) : x ∈ r.hallSet :=
  hx.lit.trans (by payfund [])

lemma enter (hn : n ≤ count p) (hx : r.d.h * ‖x‖ ≤ p.tierBudget 36000) : r.In n x := by
  rw [In, mul_add]
  payfund [Nat.cast_le (α := ℝ) |>.mpr hn, Tuned.tiny_count (p := p), hx]

lemma enter_sites (hn : n ≤ count p) {v} (hx : x ∈ r.sites v (20 * n)) : r.In n x :=
  r.enter hn ((r.norm_site (Nat.mul_le_mul_left _ hn) hx).trans (by payfund []))

lemma right (hn : n ≤ count p) (hx : 2.1 * r.d.e ≤ r.d.h * x 0) : r.Right n x := by
  rw [Right]
  refine le_trans ?_ hx
  rw [show (2.1 : ℝ) = 2 + 0.1 by norm_num, add_mul, add_le_add_iff_left]
  payfund [Nat.cast_le (α := ℝ) |>.mpr hn, Tuned.tiny_count (p := p)]

variable {r}

lemma In.prev (hx : r.In (n + 1) x) (hy : dist y x ≤ p.V ^ (0.66 : ℝ)) : r.In n y := by
  refine (mul_le_mul_of_nonneg_left ?_ r.pos.le).trans hx
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  linear_combination norm_le_norm_add_const_of_dist_le hy

lemma Right.prev (hx : r.Right (n + 1) x) (hy : dist y x ≤ p.V ^ (0.66 : ℝ)) : r.Right n y := by
  have hh := (le_abs_self _).trans (coord_dist x y 0)
  rw [dist_comm] at hh
  rw [Right, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hx
  rw [Right]
  have := r.pos
  linear_combination hx + r.d.h * (hh.trans hy)

abbrev Small (p : TierBudgets) (x : R3) := closedBall x (p.V ^ (0.40 : ℝ))
def Near (p : TierBudgets) (x y : R3) := dist y x ≤ p.V ^ (0.50 : ℝ)

lemma In.small (hx : r.In (n + 1) x) (hy : y ∈ Small p x) : r.In n y :=
  hx.prev ((mem_closedBall.mp hy).trans (by payfund []))

lemma In.region (hx : r.In (n + 1) x) (y) (hy : y ∈ Small p x) :
    closedBall y 500 ⊆ r.hallSet :=
  fun z hz => (hx.prev ((dist_triangle z y x).trans
    (by payfund [mem_closedBall.mp hy, mem_closedBall.mp hz]))).hall

lemma near (hy : y ∈ Small p x) : Near p x y :=
  (mem_closedBall.mp hy).trans (by payfund [])

lemma near_two (hy : y ∈ Small p x) {z} (hz : z ∈ closedBall y 2) : Near p x z :=
  (dist_triangle z y x).trans (by payfund [mem_closedBall.mp hy, mem_closedBall.mp hz])

lemma here : Near p x x := by
  rw [Near, dist_self]
  payfund []

lemma Near.dist (hy : Near p x y) {z} (hz : z ∈ audit p y) : dist z x ≤ p.V ^ (0.66 : ℝ) := by
  rw [Near] at hy
  exact (dist_triangle z y x).trans (by payfund [hy, mem_closedBall.mp hz])

lemma In.audit (hx : r.In (n + 1) x) (hy : Near p x y) : audit p y ⊆ r.hallSet :=
  fun _ hz => (hx.prev (hy.dist hz)).hall

/-! ## Invariant -/

def Stamp (B : SpectralBudget p) : ℕ → ℕ → R3 → Pair → Prop
  | 0, _ => B.HeadAt 0
  | j + 1, k => B.AmpAt j k

lemma Stamp.head {B : SpectralBudget p} {z} (h : Stamp B j p.modules x z) : B.HeadAt j x z := by
  cases j with
  | zero => exact h
  | succ j =>
    rw [Stamp, SpectralBudget.AmpAt, ite_eq_left rfl] at h
    exact h

variable (r)

/-- One reading of a chain's nominal amplitude and spectral invariants. -/
structure Reading (j k n : ℕ) (i : r.ι) (x : R3) (z : Pair) : Prop where
  main : Stamp r.main j k x z
  quiet : r.Right n x → Stamp r.quiet j k x z
  tracks (l) : l ∈ r.Λ →
    Amp.TracksAt p (carrier p j l) (Amp.signal r.s (carrier p j l) k)
      n z (r.M i j k l) x

/-- At a beat after `j` doublings and `k` amplifiers. -/
structure Live (j k n : ℕ) : Prop extends r.End n (phase j) where
  dbl : j ≤ p.rounds
  gain : k ≤ p.modules
  index : n ≤ count p
  cont (i) : Continuous (r.state n i).m
  read (i) {x} : r.In n x → r.Reading j k n i x (r.state n i)

/-! ## Resetting size -/

lemma signal (w) (hk : k ≤ p.modules) : Amp.signal r.s w k ∈ Ioc (0 : ℝ) 1 := by
  have hm := Tuned.positive r.legal
  have ha : 1 ≤ r.s.A := le_trans (by payfund []) (Tuned.gain r.legal).1
  rw [Amp.signal]
  split
  · exact ⟨one_pos, le_rfl⟩
  · refine ⟨mul_pos hm (pow_pos (one_pos.trans_le ha) _), ?_⟩
    rw [← Tuned.level_last r.legal]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hk) hm.le

lemma signal_full (w) : Amp.signal r.s w p.modules = 1 := by
  rw [Amp.signal]
  split
  · rfl
  · exact Tuned.level_last r.legal

variable {r}

lemma Reading.approx {z i} (h : r.Reading j k n i x z)
    (hk : k ≤ p.modules) {l} (hl : l ∈ r.Λ) :
    ‖p.px (carrier p j l) (ofRealVec ℂ ∘ z.m) x -
      Amp.signal r.s (carrier p j l) k • r.M i j k l x‖ ≤
      Amp.accrual p n * Amp.budget p x := by
  have hs := r.signal (carrier p j l) hk
  have ha := h.tracks l hl
  rw [Amp.TracksAt, Amp.proj, Pi.smul_apply] at ha
  generalize Amp.signal r.s (carrier p j l) k = s at *
  rw [← smul_inv_smul₀ hs.1.ne' (p.px _ _ _), ← smul_sub, norm_smul,
    Real.norm_of_nonneg hs.1.le]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hs.2) ?_
  exact le_trans (le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _))
    ((le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _))).mp ha)

lemma Live.reconstruct [LPGood p] (h : r.Live j k n) (i) (hx : r.In n x) :
    ‖ofRealVec ℂ ((r.state n i).m x) -
      ∑ l ∈ r.Λ, Amp.signal r.s (carrier p j l) k • r.M i j k l x‖ ≤
      p.b ^ 3 + r.Λ.card * (Amp.accrual p n * Amp.budget p x) := by
  have hs := h.read i hx
  have hg := norm_sum_le_of_le r.Λ fun _ hl => hs.approx h.gain hl
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hg
  have hr := Raw.recover r.list (j := j) (h.cont i) (X := x) (by
    cases j with
    | zero => exact r.rule.head_sieve h.dbl hs.main
    | succ j => exact r.rule.amp_sieve h.dbl h.gain hs.main)
  have := norm_add_le_of_le hr hg
  rwa [sub_add_sub_cancel] at this

lemma Live.start [LPGood p] (h : r.Live j k n) : r.Start n (phase j) where
  toEnd := h.toEnd
  m i x hx := by
    by_cases hy : x ∈ r.sites (phase j) (20 * n)
    · have hc (l) (hl : l ∈ r.Λ) :
          ‖Amp.signal r.s (carrier p j l) k • r.M i j k l x‖ ≤ p.D ^ (-0.001 : ℝ) := by
        have hs := r.signal (carrier p j l) h.gain
        rw [norm_smul, Real.norm_of_nonneg hs.1.le]
        exact le_trans (mul_le_of_le_one_left (norm_nonneg _) hs.2)
          (((r.pattern i).regular h.dbl h.gain l hl).bound x)
      have hb := norm_add_le_of_le (h.reconstruct i (r.enter_sites h.index hy))
        (norm_sum_le_of_le _ hc)
      rw [sub_add_cancel, norm_ofRealVec, Finset.sum_const, nsmul_eq_mul] at hb
      obtain ⟨a, a'⟩ := Amp.accrual_mem p h.index
      obtain ⟨b, b'⟩ := Amp.budget_mem p x
      exact hb.trans (by payfund [a, a', b, b', Tuned.few r.list])
    · exact (h.home.2 i false x ⟨hx, hy⟩).trans (by payfund [])

lemma Live.hit [LPGood p] (h : r.Live p.rounds p.modules n) (i) (hx : r.In n x) (off : Off p x) :
    ‖(r.state n i).m x - r.v i x‖ ≤ p.D ^ (1.87 : ℝ) := by
  have hr := h.reconstruct i hx
  simp only [signal_full, one_smul] at hr
  rw [(r.last i).sum x off, ← map_sub, norm_ofRealVec, Amp.off p off] at hr
  obtain ⟨a, a'⟩ := Amp.accrual_mem p h.index
  exact hr.trans (by payfund [a, a', Tuned.few r.list])

/-! ## Single-stage advancement -/

lemma Live.read_sort [LPGood p] (hj : j < p.rounds) (h : r.Live j p.modules n)
    {i : r.ι} (hx : r.In (n + 1) x) {d : SortLog}
    (hd : d.Good r.s j r.hallSet) (ha : d.start = r.state n i)
    {c F} (ht : TalkReady r.s (Small p x) d.talk.tape c F) :
    r.Reading (j + 1) 0 (n + 1) i x d.stop := by
  have step {y} (hy : Near p x y) :=
    r.rule.sort hj hd (hx.audit hy) fun _ hz => by
      rw [ha]
      exact (h.read i (hx.prev (hy.dist hz))).main.head
  refine ⟨(step here).1, fun hr => ?_, fun l hl => ?_⟩
  · refine (r.silence.sort hj hd (hx.audit here) fun _ hz => ?_).1
    rw [ha]
    have hm := here.dist hz
    exact ((h.read i (hx.prev hm)).quiet (hr.prev hm)).head
  · have : Amp.OK r.s := ⟨r.legal, r.plates⟩
    have recd := Raw.sort r.legal r.list hx.region hd
      (fun _ hy _ hz => (step (near_two hy hz)).2) ht hl
    rw [carrier_step]
    refine Amp.sorting ((Tuned.schedule r.list hl).snapped hj.le)
      ((r.pattern i).sort hj l hl) recd
      h.index (fun _ hy => ?_) x .rfl
    rw [ha]
    have := (h.read i (hx.small hy)).tracks l hl
    rwa [signal_full] at this

lemma Live.read_amp [LPGood p] (hk : k < p.modules) (h : r.Live (j + 1) k n)
    {i : r.ι} (hx : r.In (n + 1) x) {d : AmpLog}
    (hd : d.Good r.s k r.hallSet) (ha : d.start = r.state n i) :
    r.Reading (j + 1) (k + 1) (n + 1) i x d.stop := by
  have step {y} (hy : Near p x y) :=
    r.rule.amp h.dbl hk hd (hx.audit hy) fun _ hz => by
      rw [ha]
      exact (h.read i (hx.prev (hy.dist hz))).main
  refine ⟨(step here).1, fun hr => ?_, fun l hl => ?_⟩
  · refine (r.silence.amp h.dbl hk hd (hx.audit here) fun _ hz => ?_).1
    rw [ha]
    have hm := here.dist hz
    exact (h.read i (hx.prev hm)).quiet (hr.prev hm)
  · have : Amp.OK r.s := ⟨r.legal, r.plates⟩
    have recd := Raw.amp r.legal r.list hx.region hd (fun _ hy => (step (near hy)).2) hl (j + 1)
    refine Amp.amplifier ((Tuned.schedule r.list hl).snapped h.dbl)
      ((r.pattern i).amp h.dbl hk l hl)
      recd h.index (fun _ hy => ?_) x .rfl
    rw [ha]
    exact (h.read i (hx.small hy)).tracks l hl

lemma lit (r : Run p) : r.Live 0 p.modules 1 := by
  obtain ⟨hh, h⟩ := r.load_card
  have hn : 1 ≤ count p := count_pos p
  refine ⟨⟨hh, ?_⟩, Nat.zero_le _, le_rfl, hn, fun i => (h i).1, ?_⟩
  · intro i j x hx
    by_cases hy : x ∈ r.sites .flat (20 * 1)
    · exact ((h i).2.size j x (r.enter_sites hn hy).lit).trans (by payfund [])
    · exact (hh.2 i j x ⟨hx, hy⟩).trans (by payfund [])
  · intro i x hx
    obtain ⟨hs, hq⟩ := (h i).2.stamp x hx.lit
    refine ⟨hs, fun hr => hq hr.lit, fun l hl => ?_⟩
    rw [signal_full]
    exact (h i).2.tracks x hx.lit l hl

variable [LPGood p] [KernelTheory]

lemma Live.sort (hj : j < p.rounds) (h : r.Live j p.modules (beat p j p.modules)) :
    r.Live (j + 1) 0 (beat p (j + 1) 0) := by
  rw [beat_full] at h
  obtain ⟨he, play⟩ := h.start.sort hj
  have hv : (Stage.sort j).Valid p := hj
  refine ⟨he, hj, Nat.zero_le _, hv.index_lt, fun i => ?_, ?_⟩
  · obtain ⟨d, hd, -, hz, -⟩ := play i
    exact hz ▸ continuous_stop hd.heat'.report (by simp)
  · intro i x hx
    obtain ⟨d, hd, ha, hz, talk⟩ := play i
    obtain ⟨c, F, ht⟩ := talk (A := Small p x) fun _ hy => r.hall_dom (hx.small hy).hall
    exact hz ▸ h.read_sort hj hx hd ha ht

lemma Live.amp (hk : k < p.modules) (h : r.Live (j + 1) k (beat p (j + 1) k)) :
    r.Live (j + 1) (k + 1) (beat p (j + 1) (k + 1)) := by
  obtain ⟨he, play⟩ := h.start.amp h.dbl hk
  have hv : (Stage.amp j k).Valid p := ⟨h.dbl, hk⟩
  refine ⟨he, h.dbl, hk, hv.index_lt, fun i => ?_, ?_⟩
  · obtain ⟨d, hd, -, hz⟩ := play i
    exact hz ▸ continuous_stop hd.scrub'.report (by simp)
  · intro i x hx
    obtain ⟨d, hd, ha, hz⟩ := play i
    exact hz ▸ h.read_amp hk hx hd ha

variable (r)

lemma rounds (hj : j ≤ p.rounds) : r.Live j p.modules (beat p j p.modules) := by
  induction j with
  | zero => exact r.lit
  | succ j ih =>
    suffices ∀ k ≤ p.modules, r.Live (j + 1) k (beat p (j + 1) k) from this _ le_rfl
    intro k hk
    induction k with
    | zero => exact (ih (Nat.le_of_succ_le hj)).sort hj
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).amp hk

theorem execute : r.P.Released ∧ ∀ i, RawPortrait p r.d r.Λ (r.f i) (r.P.out r.s r.d i) := by
  have h := r.rounds le_rfl
  rw [beat_finish] at h
  have hs := h.start
  have ev : phase p.rounds = .flat := by
    simp [phase, odd_even Tuned.rounds_even]
  rw [ev] at hs
  refine hs.exit (fun i x hx => ?_) (fun i _ hx => h.hit i (r.enter h.index hx))
  have g := h.read i (r.enter h.index hx)
  exact ⟨g.main.head, fun hr => (g.quiet (r.right h.index hr)).head⟩

end Run
end VorticityPreparation.LayerGeneration.Purify.Executive

/-! Completion of the purifier. -/

namespace VorticityPreparation.LayerGeneration.Purify

open Executive Filter

private lemma zero_list (p : TierBudgets) : ListOK p {0} where
  zero := by simp
  neg := by simp
  gap := by simp
  size := by simpa using (show 0 ≤ p.tierBudget 170000 from by payfund [])

public theorem execAPI [ImpulseTheory] : ExecAPI := by
  constructor
  filter_upwards [pennies newtonC, LPTheory.good, GlassAPI.plates, PM.records,
    Counting.accounts, Edges.load, Edges.exit] with p paid lp plates pm book light emit
  rintro d K Λ ⟨h, μ⟩ (e : h = d.h)
  subst h
  intro legal ok canvas list
  obtain ⟨pre, w, nominal⟩ := write (plates _ legal) legal ok canvas list
  refine ⟨pre, w, ?_⟩
  intro ι P b G f ap drawing ready request loaded
  choose M pattern using fun i => nominal _ (request i)
  choose v last using fun i => (pattern i).last
  obtain ⟨main, rule⟩ := book _ legal _ list
  obtain ⟨quiet, silence⟩ := book _ legal _ (zero_list p)
  let r : Run p := {
    d, μ, K, Λ, legal, ok, canvas, list
    plates := plates _ legal
    ι, P, b, G, ap, drawing, ready
    f, M, v
    u := pre ∘ f
    pattern, last, main, quiet, rule, silence
    pm
    paid := paid.trans (by payfund [])
    load i g dom rep ha := light d K Λ _ _ main quiet ok lp list (pattern i).start
      rule.opening silence.opening g dom rep (ha.symm ▸ loaded i)
    exit i := emit d K Λ _ _ _ main quiet ok (request i) (last i)
      rule.toAccount silence.toAccount
  }
  exact r.execute

end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes
