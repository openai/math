module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Clip
public import OAI.Analysis.AsymptoticField.StepCount
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.PrescribedStep.Count.FoldingHyperfiniteSequence
import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.NI

/-!
# Assembly of a run of clips

We can carry large prefix twists while traveling by low pieces, provided
the change accumulated in twist-removed coordinates is tiny. A run comes
with a certificate which lets us fold on the light side:

* Inputs: given clips indexed by i = 0,..,n−1, with p(0) = mark(i),
  p(1) = mark(i+1) ∘ push(i). Push small, mark(0) = mark(n) = id;
  see `ClipTrajectory.OK`.
* Combine by folding the pushes. For regularity of folded prefixes
  see `ghost`. For splicing, postcompose folded prefixes by the clips.
* Output: a single clip (`play_clip`). Ends at the total fold.
* Also tracks `Variation` (disc preservation in a parameter family).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.PrescribedStep

open Function Set Analysis.AsymptoticField Metric
open scoped FastCol

variable [Scale]

/-!
## Grids: a version of Timeline with Col integer indices

`Timeline` (used for splicing) is indexed by Hyper ℕ; for discrete
Picard and summation we use Col integers, and for the idle-beat grid
we need nested uniform subdivision. Here we bridge the representations
and obtain the necessary grids.
-/

namespace Count
section

open Hyper

variable {i : Hyper ℕ} {x : 𝓡}

/-- Inverse to `colNat` on nonnegative integers. -/
def hyper (x : 𝓡) : Hyper ℕ := Classical.epsilon fun i => i.Poly ∧ i.colNat = x

theorem hyper_spec (e : ∃ i : Hyper ℕ, i.Poly ∧ i.colNat = x) :
    (hyper x).Poly ∧ (hyper x).colNat = x :=
  Classical.epsilon_spec e

theorem hyper_eq (hi : i.Poly) (h : i.colNat = x) : hyper x = i :=
  let g := hyper_spec ⟨i, hi, h⟩
  (g.1.colNat_inj hi).mp (g.2.trans h.symm)

theorem back (h : x ∈ cInt) (p : 0 ≤ x) : (hyper x).Poly ∧ (hyper x).colNat = x :=
  hyper_spec (exists_colNat h p)

theorem ni_hyper_node (n : Count) : NearlyInternalOn hyper n.times := by
  refine ⟨fun _ a => ⌊a + 1 / 2⌋.toNat, fun _ _ hx h => ?_⟩
  have g := via_int (repInt_round h hx.1) hx.2.1
  exact (hyper_eq g.1 g.2).symm

theorem hyper_zero : hyper 0 = 0 := hyper_eq poly_zero colNat_zero

variable (n : Count)

def depth := hyper n

theorem poly : n.depth.Poly := (back n.int n.pos.le).1

theorem col_depth : n.depth.colNat = n := (back n.int n.pos.le).2

theorem depth_pos : 0 < n.depth :=
  lt_of_not_ge fun h => n.pos.not_ge (by
    simpa only [colNat_zero, n.col_depth] using poly_zero.colNat_mono h)

theorem ni_col : NearlyInternalOn colNat (Iic n.depth) :=
  NearlyInternalOn.colNat NearlyInternalOn.id fun _ hi => n.poly.mono hi

theorem col_node (hi : i ≤ n.depth) : i.colNat ∈ n.times :=
  ⟨(n.poly.mono hi).colNat_mem, (n.poly.mono hi).colNat_nonneg,
    (n.poly.colNat_mono hi).trans_eq n.col_depth⟩

theorem col_cell (hi : i < n.depth) : i.colNat ∈ n.idx :=
  (mem_irange_sub_one n.int).mpr ⟨(n.col_node hi.le).1, (n.col_node hi.le).2.1,
    (n.poly.colNat_strictMono hi).trans_eq n.col_depth⟩

theorem col_add (hi : i ≤ n.depth) : (i + 1).colNat = i.colNat + 1 :=
  (n.poly.mono hi).colNat_succ

theorem col_hyper (hx : x ∈ n.times) : (hyper x).colNat = x := (back hx.1 hx.2.1).2

theorem hyper_node (hx : x ∈ n.times) : hyper x ≤ n.depth := by
  by_contra! gt
  exact ((back hx.1 hx.2.1).1.colNat_strictMono gt).not_ge
    (by rw [n.col_depth, n.col_hyper hx]; exact hx.2.2)

theorem hyper_cell (hx : x ∈ n.idx) : hyper x < n.depth :=
  (n.hyper_node (n.sub hx)).lt_of_ne fun e =>
    (n.lt hx).ne ((n.col_hyper (n.sub hx)).symm.trans ((congrArg _ e).trans n.col_depth))

theorem hyper_add (hx : x ∈ n.idx) : hyper (x + 1) = hyper x + 1 := by
  have hi := n.hyper_cell hx
  refine hyper_eq (n.poly.mono (hsucc_le hi)) ?_
  rw [n.col_add hi.le, n.col_hyper (n.sub hx)]

/-- Uniform timeline recipe of specified size n. -/
def grid : Timeline.Grid := ⟨n.depth, n.poly, n.depth_pos, 0, 1, zero_lt_one⟩

def tick (i u : 𝓡) := (i + u) / n

theorem grid_dur : n.grid.dur = (n : 𝓡)⁻¹ := by simp [Timeline.Grid.dur, grid, n.col_depth]

theorem stamp_tick (hi : i < n.depth) (u) : n.grid.line.stamp i u = n.tick i.colNat u := by
  rw [Timeline.stamp, n.grid.duration hi]
  change 0 + n.grid.dur * _ + _ = _
  rw [zero_add, ← mul_add, n.grid_dur, tick, div_eq_inv_mul]

end

variable (n m : Count) {i j : 𝓡}

theorem tick_mem (hi : i ∈ n.idx) {u : 𝓡} (hu : u ∈ Icc (0 : 𝓡) 1) :
    n.tick i u ∈ Icc (0 : 𝓡) 1 :=
  ⟨div_nonneg (add_nonneg hi.2.1 hu.1) n.pos.le, (div_le_one n.pos).mpr
    ((add_le_add le_rfl hu.2).trans (n.succ hi).2.2)⟩

abbrev mul : Count := n.prod m

theorem block {k} (hk : k ∈ (n.mul m).idx) :
    ∃ i ∈ n.idx, ∃ j ∈ m.idx, k = i * m + j :=
  let h := mem_irange_iquot_irem n.int m.int m.pos hk
  ⟨_, h.1, _, h.2, (iquot_mul_add_irem ..).symm⟩

theorem tick_block (u) :
    (n.mul m).tick (i * m + j) u = n.tick i (m.tick j u) := by
  unfold tick mul StepCount.prod
  dsimp only
  rw [add_assoc, mul_comm (n : 𝓡), ← div_div, add_div (i * m) _ (m : 𝓡),
    mul_div_cancel_right₀ _ m.pos.ne']

theorem idx_or_top (hi : i ∈ n.times) : i ∈ n.idx ∨ i = n.n :=
  hi.2.2.lt_or_eq.imp_left fun lt => (mem_irange_sub_one n.int).mpr ⟨hi.1, hi.2.1, lt⟩

theorem ni_times {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {f : 𝓡 → E}
    (h : NearlyInternalOn f n.idx) : NearlyInternalOn f n.times := by
  refine (NearlyInternalOn.ite_int_eq .id (.const n.n) (fun _ hi => hi.1) (fun _ _ => n.int)
    (.const (f n.n)) (h.mono fun _ h => (n.idx_or_top h.1).resolve_right h.2)).congr ?_
  intro i _
  dsimp only
  split_ifs with he
  · rw [he]
  · rfl

end Count

namespace Grid

variable (g : Grid) {i : 𝓡}

def dur (i) := g.t (i + 1) - g.t i
def stamp (i u) := g.t i + g.dur i * u

theorem dur_pos (hi : i ∈ g.n.idx) : 0 < g.dur i := sub_pos.mpr (g.step i hi)

theorem stamp_zero (i) : g.stamp i 0 = g.t i := by rw [stamp, mul_zero, add_zero]

theorem stamp_one (i) : g.stamp i 1 = g.t (i + 1) := by
  rw [stamp, dur, mul_one, add_sub_cancel]

theorem stamp_range (hi : i ∈ g.n.idx) {u : 𝓡} (hu : u ∈ Icc (0 : 𝓡) 1) :
    g.stamp i u ∈ Icc (0 : 𝓡) 1 := by
  have h : Monotone (g.stamp i) :=
    fun _ _ le => add_le_add le_rfl (mul_le_mul_of_nonneg_left le (g.dur_pos hi).le)
  exact ⟨(g.range (g.n.sub hi)).1.trans ((g.stamp_zero _).symm.trans_le (h hu.1)),
    (h hu.2).trans ((g.stamp_one _).trans_le (g.range (g.n.succ hi)).2)⟩

theorem reaches (hi : i ∈ g.n.idx) {t} (ht : t ∈ Icc (g.t i) (g.t (i + 1))) :
    ∃ u ∈ Icc (0 : 𝓡) 1, g.stamp i u = t :=
  ⟨(t - g.t i) / g.dur i,
   ⟨div_nonneg (sub_nonneg.mpr ht.1) (g.dur_pos hi).le,
    (div_le_one (g.dur_pos hi)).mpr (sub_le_sub_right ht.2 _)⟩,
   by rw [stamp, mul_div_cancel₀ _ (g.dur_pos hi).ne', add_sub_cancel]⟩

open HarmonicTransfer.Tip.PrescribedStep.Count Hyper in
/-- Realize a timeline of controlled polynomial size as an integer grid. -/
theorem ofLine (T : Timeline) (a : T.start = 0) (b : T.stop = 1) (p : T.n.Poly)
    (c : ∀ j, j < T.n → ‖T.dur j‖ ≤ ‖T.n.colNat⁻¹‖) :
    ∃ g : Grid, ∀ i ∈ g.n.idx, ∃ j, j < T.n ∧ g.stamp i = T.stamp j := by
  let n : Count := ⟨T.n.colNat, p.colNat_mem,
    colNat_one ▸ p.colNat_mono (pos_one_le T.pos)⟩
  have len : n.depth = T.n := hyper_eq p rfl
  have maps : MapsTo hyper n.times (Iic T.n) := fun _ h => (n.hyper_node h).trans_eq len
  have lt i (hi : i ∈ n.idx) : hyper i < T.n := (n.hyper_cell hi).trans_eq len
  let g : Grid := {
    n := n
    t i := T.t (hyper i)
    start := (congrArg _ hyper_zero).trans a
    stop := (congrArg _ len).trans b
    step i hi := by rw [n.hyper_add hi]; exact T.step _ (lt i hi)
    cost i hi := by rw [n.hyper_add hi]; exact c _ (lt i hi)
    ni := T.ni.comp n.ni_hyper_node maps
    range hi := by
      rw [← a, ← b]
      exact ⟨T.mono (zero_le_nat _) (maps hi), T.mono (maps hi) le_rfl⟩
  }
  refine ⟨g, fun i hi => ⟨_, lt i hi, funext fun u => ?_⟩⟩
  change _ + (T.t (hyper (i + 1)) - _) * _ = _
  rw [n.hyper_add hi]
  rfl

variable (m : Count) {j : 𝓡}

/-- Time grid after subdividing each segment into m pieces. -/
def split (k : 𝓡) := g.stamp (iquot k m) (irem k m / m)

theorem ni_split : NearlyInternalOn (g.split m) (g.n.mul m).times := by
  apply (g.n.mul m).ni_times
  refine NearlyInternalOn.blocks g.n.int m.int m.pos
    (f := fun p => g.stamp p.1 (p.2 / m)) ?_
  have l : NearlyInternalOn (fun p => g.t p.1) (g.n.idx ×ˢ m.idx) :=
    g.ni.comp NearlyInternalOn.id.fst fun _ h => g.n.sub h.1
  exact l.add (((g.ni.comp (NearlyInternalOn.id.fst.add (.const 1))
    (fun _ h => g.n.succ h.1)).sub l).mul
    (NearlyInternalOn.id.snd.div (.const _) (fun _ _ => m.pos.ne')))

private theorem block (hi : i ∈ cInt) (hj : j ∈ m.idx) :
    g.split m (i * m + j) = g.stamp i (j / m) := by
  obtain ⟨q, r⟩ := iquot_irem_mul_add m hi hj
  rw [split, q, r]

theorem split_at (hi : i ∈ cInt) : g.split m (i * m) = g.t i := by
  simpa [stamp_zero] using block g m hi m.zero_idx

theorem delta (hi : i ∈ g.n.idx) (hj : j ∈ m.idx) :
    g.split m (i * m + j + 1) - g.split m (i * m + j) = g.dur i / m := by
  have h : g.split m (i * m + (j + 1)) = g.stamp i ((j + 1) / m) := by
    rcases m.idx_or_top (m.succ hj) with h | h
    · exact block g m hi.1 h
    · rw [h, ← add_one_mul, g.split_at m (g.n.succ hi).1, div_self m.pos.ne', stamp_one]
  rw [add_assoc, h, block g m hi.1 hj, stamp, stamp, add_sub_add_left_eq_sub, ← mul_sub,
    ← sub_div, add_sub_cancel_left, mul_one_div]

def refineGrid : Grid where
  n := g.n.mul m
  t := g.split m
  ni := g.ni_split m
  start := by simpa only [zero_mul, g.start] using g.split_at m (zero_mem _)
  stop := (g.split_at m g.n.int).trans g.stop
  step k hk := by
    obtain ⟨i, hi, j, hj, rfl⟩ := g.n.block m hk
    rw [← sub_pos, g.delta m hi hj]
    exact div_pos (g.dur_pos hi) m.pos
  cost k hk := by
    obtain ⟨i, hi, j, hj, rfl⟩ := g.n.block m hk
    change _ ≤ ‖((g.n : 𝓡) * m)⁻¹‖
    rw [g.delta m hi hj, div_eq_mul_inv, mul_inv, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (g.cost _ hi) (norm_nonneg _)
  range {k} hk := by
    rcases (g.n.mul m).idx_or_top hk with h | rfl
    · obtain ⟨i, hi, j, hj, rfl⟩ := g.n.block m h
      rw [block g m hi.1 hj]
      exact g.stamp_range hi ⟨div_nonneg hj.2.1 m.pos.le, (div_le_one m.pos).mpr (m.lt hj).le⟩
    · change g.split m ((g.n : 𝓡) * m) ∈ _
      rw [g.split_at m g.n.int]
      exact g.range g.n.top

theorem stamp_refine (hi : i ∈ g.n.idx) (hj : j ∈ m.idx) (u) :
    (g.refineGrid m).stamp (i * m + j) u = g.stamp i (m.tick j u) := by
  change g.split m _ + (g.split m _ - g.split m _) * _ = _
  rw [g.delta m hi hj, block g m hi.1 hj, stamp, stamp, Count.tick, add_div, mul_add, add_assoc,
    div_mul_eq_mul_div, mul_div_assoc]

end Grid

/-! ## Fold certificates -/

namespace Count

variable {r A : ℝ} {n : Count} {p : Steps} {i : 𝓡}

namespace Small

variable (h : n.Small r A p)
include h

theorem diff (hi : i ∈ n.times) : Differentiable 𝓡 (fold p i) :=
  differentiableOn_univ.mp (h.reg hi).diff

theorem bij (hi : i ∈ n.times) : Bijective (fold p i) := by
  have l := ((h.span_fold hi).sub Span.id).lip h.pos (fun x => h.displacement x hi)
  simpa only [add_sub_cancel] using (um_perturb h.rate l).2

open scoped Matrix.Norms.Elementwise

theorem jac (x) : NearlyInternalOn (fun i => jacobianWithin univ (fold p i) x) n.times := by
  let D i := fold p i - id
  have nh : {v : AsymptoticVector3 | ‖v‖ ≤ r⁻¹} ∈ nhds 0 :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (by simp [h.pos]))
  have m := ((h.ni_fold.sub NearlyInternalOn.id.snd).jacobianWithin_cjet (f := D)
    (fun _ hi => (h.reg hi).sub RegularOn.id) nh .univ
    (fun _ hi x _ => h.jet hi x)).holdRight (mem_univ x)
  refine (m.add (NearlyInternalOn.const 1)).congr fun i hi => ?_
  dsimp only [D]
  rw [jacobianWithin_sub (h.diff hi _) differentiableAt_id, jacobianWithin_id, sub_add_cancel]

theorem clean (hp : ∀ j ∈ n.idx, Clean (p j)) (hi : i ∈ n.times) :
    Clean (fold p i) := by
  refine ⟨h.reg hi, h.bij hi, fun x => ?_⟩
  rw [n.telescope (h.jac x).det _ hi, show fold p 0 = id from funext h.start,
    jacobianWithin_id, Matrix.det_one]
  intro j hj
  have e : fold p (j + 1) = p j ∘ fold p j := funext fun y => h.step y hj
  rw [e, det_jacobianWithin_comp_left ((hp j hj).det _) (h.diff (n.sub hj) _)]

theorem rotate (g : O2) : n.Small r A (fun j => conjugate g (p j)) where
  nonneg := h.nonneg
  tiny := h.tiny
  ni := NearlyInternalOn.actO2 (NearlyInternalOn.const g) (h.ni.comp
    (NearlyInternalOn.id.fst.prod
      (NearlyInternalOn.actO2 (NearlyInternalOn.const g⁻¹) NearlyInternalOn.id.snd))
    (fun _ h => ⟨h.1, trivial⟩))
  span _ hj _ := rig_rotate _ (h.span _ hj _)
  bound _ hj _ := (rotate_drift ..).trans_le (h.bound _ hj _)

theorem fold_rotate (g : O2) (x) (hi : i ∈ n.times) :
    fold (fun j => conjugate g (p j)) i x = conjugate g (fold p i) x := by
  refine (h.rotate g).unique x (y := fun j => conjugate g (fold p j) x)
    (NearlyInternalOn.actO2 (NearlyInternalOn.const g) (h.path (g⁻¹.act x)))
    (by rw [conjugate, h.start, O2.act_inv_cancel]) (fun j hj => ?_) hi
  rw [conjugate, h.step _ hj, conjugate, conjugate, O2.inv_act_cancel]

theorem fixed {x} (hx : ∀ j ∈ n.idx, p j x = x) (hi : i ∈ n.times) :
    fold p i x = x :=
  h.unique x (.const _) rfl (fun j hj => (hx j hj).symm) hi

theorem ghost {b} (hp : ∀ j ∈ n.idx, Ghost r b (p j)) (hi : i ∈ n.times) :
    Ghost r A (fold p i) where
  toClean := h.clean (fun j hj => (hp j hj).toClean) hi
  span := h.span_fold hi
  outside hx := h.fixed (fun j hj => (hp j hj).outside hx) hi
  bound x := h.displacement x hi
  turn {g} wg x := by
    have d := disc x (p := fun z j => conjugate (g z) (p j))
      (fun z _ => h.rotate (g z))
      (fun j hj => (hp j hj).turn wg) hi (.const x)
      (fun _ _ => mem_ball_self (inv_pos.mpr h.pos))
    exact d.congr fun z _ => h.fold_rotate (g z) x hi

end Small
end Count

/-! ## Assemble -/

structure ClipTrajectory where
  mark : 𝓡 → Map3
  part : 𝓡 → PrescribedStep
  push : Count.Steps

namespace ClipTrajectory

open HarmonicTransfer.Tip.PrescribedStep.Count

def piece (a : ClipTrajectory) (i) := (a.part i).after (fold a.push i)

def play (a : ClipTrajectory) (n : Count) :=
  cat n.grid.line fun k => a.piece k.colNat

variable [Params]

/-- We ask the purely pointwise certificates (non-family) everywhere, even for
fictitious indices. In particular, the clip at index n (not played) must be
ready with initial pose identity. -/
structure OK (a : ClipTrajectory) (n : Count) (r A Q : ℝ) : Prop where
  tiny : A < r⁻¹
  light : A ≤ te (-4)
  nonneg : 0 ≤ A
  tracks : NITracks n.idx a.part
  ni : NearlyInternalOn (uncurry a.push) (n.idx ×ˢ univ)
  clip i : Clip r Q (a.part i)
  ghost i : Ghost r (A * ‖(n : 𝓡)⁻¹‖) (a.push i)
  ends : a.mark 0 = id ∧ a.mark n = id
  before i : (a.part i).p 0 = a.mark i
  after i : (a.part i).p 1 = a.mark (i + 1) ∘ a.push i

namespace OK

variable {a : ClipTrajectory} {n : Count} {r A Q : ℝ} (h : a.OK n r A Q)

include h

theorem small : n.Small r A a.push :=
  ⟨h.nonneg, h.tiny, h.ni,
    fun i _ => (h.ghost i).span, fun i _ => (h.ghost i).bound⟩

theorem carry {i} (hi : i ∈ n.times) : Ghost r A (fold a.push i) :=
  h.small.ghost (fun i _ => h.ghost i) hi

theorem seam {i} (hi : i ∈ n.idx) :
    (a.piece i).p 1 = (a.piece (i + 1)).p 0 := by
  rw [piece, piece, after_p, after_p, h.after, h.before]
  funext x
  rw [comp_apply, comp_apply, comp_apply, h.small.step x hi]

variable [FarApart]

theorem splice : Splice r Q ‖(n : 𝓡)‖ n.grid.line (fun k => a.piece k.colNat) where
  ticks := ⟨n.grid.start, n.grid.stop, n.cost,
    fun hk => by rw [n.grid.duration hk, n.grid_dur, norm_inv]⟩
  clips hk := (h.clip _).ghost (h.carry (n.col_node hk.le)) h.light
  seam {k} hk := by
    have h' := (Hyper.lt_hsucc k).trans hk
    rw [n.col_add h'.le]
    exact h.seam (n.col_cell h')

theorem start : (a.play n).p 0 = id := by
  rw [play, h.splice.start, Hyper.colNat_zero, piece, after_p, h.before, h.ends.1, id_comp]
  exact funext h.small.start

theorem stop : (a.play n).p 1 = fold a.push n := by
  let k := n.grid.line.last
  have hk : k + 1 = n.grid.line.n := n.grid.line.last_add
  have d : k < n.grid.line.n := n.grid.line.last_lt
  have e : k.colNat + 1 = n := by rw [← n.col_add d.le, hk]; exact n.col_depth
  rw [play, h.splice.stop, h.seam (n.col_cell d), e, piece, after_p, h.before, h.ends.2, id_comp]

theorem final : Ghost r A ((a.play n).p 1) := by rw [h.stop]; exact h.carry n.top

theorem stamp {i} (hi : i ∈ n.idx) {t} (ht : t ∈ Icc (0 : 𝓡) 1) :
    (a.play n).p (n.tick i t) = (a.piece i).p t := by
  have hk := n.hyper_cell hi
  have e := h.splice.stamp hk ht
  rw [n.stamp_tick hk, n.col_hyper (n.sub hi)] at e
  exact e

theorem idle (hz : ∀ i, a.push i = id) :
    (a.play n).p 1 = id ∧ ∀ i ∈ n.idx, ∀ t ∈ Icc (0 : 𝓡) 1,
      (a.play n).p (n.tick i t) = (a.part i).p t := by
  have e i (hi : i ∈ n.times) : fold a.push i = id :=
    funext fun _ => h.small.fixed (fun j _ => congrFun (hz j) _) hi
  exact ⟨h.stop.trans (e n n.top), fun _ hi _ ht => by
    rw [h.stamp hi ht, piece, e _ (n.sub hi), after_id]⟩

theorem play_clip [HarmCol] : Clip r (‖(n : 𝓡)‖ * Q) (a.play n) :=
  h.splice.clip ((h.tracks.after (h.small.ni_fold.mono
    (prod_mono n.sub Subset.rfl))).comp (n.ni_col.mono Iio_subset_Iic_self)
      (fun _ => n.col_cell))

omit h in
theorem variation {a : 𝓡 → ClipTrajectory} (h : ∀ z, ‖z‖ < 1 → (a z).OK n r A Q)
    (v : ∀ i, Variation (fun z => (a z).part i))
    (d : ∀ i x, Disc (fun z => (a z).push i x)) :
    Variation (fun z => (a z).play n) := by
  refine Variation.cat (F := fun k z => (a z).piece k.colNat) fun k hk => ?_
  have hi := n.col_cell hk
  have hn := n.sub hi
  have h₀ := h 0 (by simp)
  exact (v _).ghost (fun z hz => (h z hz).clip _)
    (fun z hz => (h z hz).carry hn) h₀.light
    (fun x => Small.disc x (p := fun z => (a z).push)
      (fun z hz => (h z hz).small) (fun i _ => d i) hn (.const x)
      (fun _ _ => mem_ball_self (inv_pos.mpr h₀.small.pos)))

end OK
end ClipTrajectory
end HarmonicTransfer.Tip.PrescribedStep

end

end OAI.MathematicalPhysics.NavierStokes
