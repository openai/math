module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Survey
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StateSync
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpoolMomentGuarantees
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MoreOnQuietSolution
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.State
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlayBand
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet Micro
open StackParts
open scoped FastPack
open ContinuousLinearMap renaming map_add → c_add, map_sub → c_sub, map_zero → c_zero

namespace Micro

/-! ## Vertical integration of a strip field -/

-- As for `c_add` etc., specialize to speed up elaboration.
private theorem c_sum {R E F ι : Type*} [Semiring R]
    [TopologicalSpace E] [AddCommMonoid E] [Module R E]
    [TopologicalSpace F] [AddCommMonoid F] [Module R F]
    (L : E →L[R] F) (f : ι → E) (s : Finset ι) :
    L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) :=
  map_sum L f s

section
variable [Scale]

/-- A speed integral over all strips of one block, recovered as a
packet; recovers exactly for `Trim` data. -/
def moment (a : physS.FVol) (b : Block) : Ypk :=
  ∑ i, PhysQ.sumQ (a b i)

/-- Moment with cell correction. -/
def eff (a : physS.FVol) (b : Block) : Ypk :=
  emY (moment a b)

private theorem playY_emY (f : Ypk) :
    playY (emY f) = yBand.em eta (playY f) :=
  deckS.play_em yBand eta_short f

private theorem playS_intY (b : Block) (f : Ypk) :
    playS (intY b f) = yBand.integ 0 b.len (playY f) :=
  deckS.play_integ yBand 0 b.len f

private theorem playY_priY (f : Ypk) :
    playY (priY f) = yBand.prim (playY f) :=
  deckS.play_prim yBand f

section Pale

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] {b : Tile X} [Frame X] {w : Width} {f g : Packet b} {k : ℝ}

theorem pale_add (hf : Pale w f k) (hg : Pale w g k) : Pale w (f + g) k :=
  (hf.add hg).mono (max_le le_rfl le_rfl)

theorem pale_sub (hf : Pale w f k) (hg : Pale w g k) : Pale w (f - g) k :=
  (hf.sub hg).mono (max_le le_rfl le_rfl)

theorem pale_sum {ι : Type*} {s : Finset ι} {u : ι → Packet b}
    (hk : 0 ≤ k) (h : ∀ i ∈ s, Pale w (u i) k) : Pale w (∑ i ∈ s, u i) k :=
  Finset.sum_induction _ (Pale w · k) (fun _ _ => pale_add) (Pale.zero.mono hk) h

end Pale

variable {w : Width}
  {a a' : physS.FVol} {k l : ℝ}

namespace Trim

private theorem match_eff (h : Trim w a k) (b : Block) :
    corrected a b = playY (eff a b) := by
  simp only [corrected, StackParts.line, eff, playY_emY, moment, c_sum, (h b _).playY_sumQ]

theorem totalF_eq_play (h : Trim w a k) :
    totalF a = playS (totalY (eff a)) := by
  simp only [StackParts.total_eq, full, totalY_apply, c_sum, playS_intY, h.match_eff]

private theorem match_startY (h : Trim w a k) (b : Block) :
    plate a b = playY (startY b (eff a)) := by
  simp only [plate, full, startY_apply, c_add, playY_liftY, c_sum, playS_intY,
    h.match_eff, half, lowY_apply]
  split
  · simp only [c_zero]
  · simp only [playY_priY]

theorem mountF_apply (h : Trim w a k) (b i) :
    mountF a b i = playQ (liftQ (startY b (eff a))) + eta • tip a b i := by
  rw [mount_eq, h.match_startY, playQ_liftQ]

theorem nonneg (h : Trim w a k) : 0 ≤ k := (h .core .rc).nonneg

theorem mono (h : Trim w a k) (hk : k ≤ l) : Trim w a l :=
  fun b i => (h b i).mono hk

theorem add_same (h : Trim w a k) (h' : Trim w a' k) : Trim w (a + a') k :=
  fun b i => (h b i).add_same (h' b i)

theorem pale_moment (h : Trim w a k) (b : Block) : Pale w (moment a b) k :=
  pale_sum h.nonneg fun i _ => (h b i).sumQ

theorem pale_eff (h : Trim w a k) (b : Block) : Pale w (eff a b) k :=
  vert_emY.pale (h.pale_moment b)

private theorem pale_total_eff (h : Trim w a k) : Pale w (totalY (eff a)) k :=
  vert_totalY.pale h.pale_eff

theorem total_eq (h : Trim w a k) : total a = totalY (eff a) := by
  rw [total, h.totalF_eq_play]
  exact deckS.recover_play h.pale_total_eff.macro.t

theorem pale (h : Trim w a k) : Pale w (total a) k := by
  rw [h.total_eq]; exact h.pale_total_eff

theorem play (h : Trim w a k) : playS (total a) = totalF a := by
  simp only [h.total_eq, h.totalF_eq_play]

theorem fit_tip (h : Trim w a k) (b i) :
    TrackFit w (track b i) (tip a b i) k := by
  simp only [tip, c_sum]
  refine TrackFit.add_same (TrackFit.sum h.nonneg fun j _ => ?_) ?_
  · rw [← (h b j).playY_sumQ]
    exact (h b j).sumQ.liftFit
  · split
    · exact (h b i).upper
    · exact (h b i).prim

end Trim

theorem total_disc {f : 𝓡 → physS.FVol} (hd : Disc f)
    {k} (hf : ∀ z, ‖z‖ < 1 → Trim w (f z) k) : Disc (fun z => total (f z)) := by
  rw [← deckS.disc_play (fun z hz => (hf z hz).pale.macro.t)]
  exact (hd.cmap totalF).congr (fun z hz => (hf z hz).play.symm)

end

theorem le_cost_mul {k : ℝ} (hk : 0 ≤ k) : k ≤ cost * k :=
  le_mul_of_one_le_left hk (by tfast)

section

/-! ## Comparison with the macroscopic prescription -/

abbrev big := Real.exp 5e30
abbrev small := Real.exp (-1.8e33)

theorem range_small : Range small := ⟨le_rfl, by tfast⟩

theorem Range.nonneg {k} (hk : Range k) : 0 ≤ k :=
  (Real.exp_pos _).le.trans hk.lower

theorem Range.le_big {k} (hk : Range k) : k ≤ big :=
  hk.upper.trans (by tfast)

variable [Scale]

/-- Emission time-slab specialization. -/
abbrev playVol : Vol →L[𝓒] physS.FVol := timeTile.playV

theorem playVol_apply (v : Vol) (b i) : playVol v b i = playQ (v b i) := rfl

/-- Change of moment (`f`: released; `v`: Bed), omitting inactive strips. -/
def row (f : physS.FVol) (v : Vol) (b : Block) : Ypk :=
  ∑ i, if awake b i then PhysQ.sumQ (f b i) - PhysQ.sumQ (playVol v b i) else 0

/-- Total by macroscopic prescription. -/
def total0 [Challenge] (f : physS.FVol) (v : Vol) : Skt :=
  AxisymmetricTransport.total v + totalY (row f v)

/-- Prefix by macroscopic prescription. -/
def mount0 [Challenge] (f : physS.FVol) (v : Vol) : Vol :=
  fun b i => AxisymmetricTransport.column v b i + liftQ (startY b (row f v))

def Thin (w : Width) (f : physS.FVol) : Prop :=
  ∀ b i, awake b i = false → TrackFit w (track b i) (f b i) small

/-- Quantitative hypotheses for a released integrand and its baseline. -/
structure Pair (w : Width) (f : physS.FVol) (v : Vol) : Prop where
  trim : Trim w f big
  bed : Trim w (playVol v) big
  thin : Thin w f
  bed_thin : Thin w (playVol v)
  slow (b i) : TSlow w (v b i)

variable {w : Width} {k : ℝ} {v : Vol}

theorem playVol_mount (v : Vol) : playVol (mount v) = mountF (playVol v) :=
  timeTile.play_mount v

theorem total_playVol (hv : ∀ b i, TSlow w (v b i)) :
    total (playVol v) = totalV v := by
  rw [total, ← timeTile.play_totalV]
  exact deckS.recover_play (vert_totalV.tSlow (fun j => hv j.1 j.2))

theorem moment_playVol (hv : ∀ b i, TSlow w (v b i)) :
    moment (playVol v) = AxisymmetricTransport.cells v := by
  funext b
  simp only [moment, AxisymmetricTransport.cells_apply,
    totalQ_apply, playVol_apply, (hv b _).sumQ_playQ]

private theorem pale_emY_sub {z : Ypk} (h : Pale w z k) :
    Pale w (emY z - z) (‖eta‖ / yBand.radius * k) := by
  have g := (vert_emY.pale h).sub h
  refine ⟨?_, g.macro, g.real⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩ _ i
  rw [Cost.eval_const, mul_left_comm]
  refine point_emY_sub z i hx hy fun t ht => ?_
  have := h.bound (x, t) ⟨hx, ht⟩ trivial i
  rw [Cost.eval_const] at this
  exact this

variable {a f : physS.FVol}

private theorem Trim.eff_sub (h : Trim w a big) (b : Block) :
    Pale w (eff a b - moment a b) small :=
  (pale_emY_sub (h.pale_moment b)).mono (by tfast)

private theorem Trim.extra (h : Trim w a big) (b i) :
    TrackFit w (track b i) (eta • tip a b i) small :=
  ((h.fit_tip b i).smul _).mono (by tfast)

namespace Pair

theorem actual (h : Pair w f v) (hk : Range k) (ha : Trim w (a - f) k) :
    Trim w a big :=
  sub_add_cancel a f ▸ (ha.mono hk.le_big).add_same h.trim

/-- The only losses for the uncorrected moments are
the stipulated error of the actual input, and leaving out inactive strips. -/
private theorem moment_sub (h : Pair w f v) (hk : Range k) (ha : Trim w (a - f) k) (b) :
    Pale w (moment a b - moment (playVol v) b - row f v b) k := by
  simp only [moment, row, ← Finset.sum_sub_distrib]
  refine pale_sum hk.nonneg fun i _ => ?_
  cases e : awake b i
  · rw [ite_eq_right Bool.false_ne_true, sub_zero]
    have ta := (ha b i).add_same ((h.thin b i e).mono hk.lower)
    simp only [Pi.sub_apply, sub_add_cancel] at ta
    exact pale_sub ta.sumQ ((h.bed_thin b i e).sumQ.mono hk.lower)
  · rw [ite_eq_left rfl, sub_sub_sub_cancel_right,
      ← (h.actual hk ha b i).sumQ_sub (h.trim b i)]
    exact (ha b i).sumQ

variable [Challenge]

/-- Bed uses either discrete or continuum integration. In either case
it has some effective moments, close to the ordinary moments,
giving the total exactly and the prefixes up to a tiny correction. -/
private theorem bed_compare (h : Pair w f v) :
    ∃ z : Block → Ypk, (∀ b, Pale w (z b - moment (playVol v) b) small) ∧
      totalY z = AxisymmetricTransport.total v ∧
      ∀ b i, TrackFit w (track b i)
        (playQ (AxisymmetricTransport.column v b i) - playQ (liftQ (startY b z))) small := by
  cases e : Challenge.goal
  · refine ⟨eff (playVol v), h.bed.eff_sub, ?_, fun b i => ?_⟩
    · simp only [AxisymmetricTransport.total_narrow e, ← total_playVol h.slow, h.bed.total_eq]
    · simp only [AxisymmetricTransport.column_narrow e, ← playVol_apply (mount v), playVol_mount,
        h.bed.mountF_apply, add_sub_cancel_left]
      exact h.bed.extra b i
  · simp only [AxisymmetricTransport.total_wide e,
      AxisymmetricTransport.column_wide e, moment_playVol h.slow]
    refine ⟨AxisymmetricTransport.cells v, fun b => ?_, rfl, fun b i => ?_⟩
    · rw [sub_self]; exact Pale.zero.mono range_small.nonneg
    · simp only [AxisymmetricTransport.continuum_apply, sub_self]
      exact TrackFit.zero.mono range_small.nonneg

omit [Scale] [Challenge] in
private theorem cancel {G : Type} [AddCommGroup G] (p q r s t : G) :
    p - (q + r) = (s - (t + r)) + ((p - s) - (q - t)) := by
  abel

/-- Main vertical comparison for an integrand (A16.4).

If the actual integrand `a` differs from released `f` by at most `k`
(with full weights!), then its total and partial vertical integrals
differ by at most `k` from those given by the macroscopic prescription. -/
theorem compare (h : Pair w f v) (hk : Range k) (ha : Trim w (a - f) k) :
    Pale w (total a - total0 f v) k ∧ Trim w (mountF a - playVol (mount0 f v)) k := by
  have act := h.actual hk ha
  obtain ⟨z, hz, ht, hm⟩ := h.bed_compare
  have diff (b) : Pale w ((eff a - (z + row f v)) b) k := by
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [cancel _ _ _ (moment a b) (moment (playVol v) b), ← sub_sub]
    exact pale_add (h.moment_sub hk ha b) ((pale_sub (act.eff_sub b) (hz b)).mono hk.lower)
  constructor
  · simp only [act.total_eq, total0, ← ht, ← c_add, ← c_sub]
    exact vert_totalY.pale diff
  · intro b i
    simp only [Pi.sub_apply, playVol_apply, mount0, c_add]
    rw [cancel _ _ _ (playQ (liftQ (startY b (eff a)))) (playQ (liftQ (startY b z)))]
    apply TrackFit.add_same
    · simp only [← c_add, ← c_sub]
      exact ((vert_startY b).pale diff).fit_liftQ
    · simp only [act.mountF_apply, add_sub_cancel_left]
      exact ((act.extra b i).sub_same (hm b i)).mono hk.lower

end Pair

end

/-! ## Current and mounting operators -/

variable [Scale]

private theorem current_single {m j : Skt} (hm : Sole m) (hj : Sole j) :
    ContinuationToEmission.current m j = j - (U : 𝓒) • m := by
  rw [ContinuationToEmission.current_single hm (hj.sub (hm.smul U))]
  exact congrArg _ (algebraMap_smul 𝓒 U m).symm

private theorem pale_drift {m : Skt} {w k} (hm : Pale w m k) : Pale w (U • m) k :=
  (hm.smul U).mono (mul_le_of_le_one_left hm.nonneg (by tfast))

theorem pale_current {m j : Skt} {w k} (hm : Pale w m k) (hj : Pale w j k) :
    Pale w (ContinuationToEmission.current m j) (cost * k) :=
  (pale_sub (pale_sub hj (pale_drift hm)).mean.gz
    (pale_add hm.dt (pale_drift hm.dz)).pane).mono
      (mul_le_mul_of_nonneg_right (by tfast) hm.nonneg)

theorem playVol_liftV (f : Skt) : playVol (liftV f) = liftF (playS f) :=
  timeTile.play_liftV f

theorem trim_lift {f : Skt} {w k} (h : Pale w f k) :
    Trim w (liftF (playS f)) k := by
  rw [← playVol_liftV]
  intro b i
  simp only [playVol_apply, liftV_apply]
  exact (vert_liftY.pale h).fit_liftQ

/-! ## Passing from relative to absolute geometry -/

private theorem tail_eq (f : Block → Ypk) (b : Block) :
    tailY b f = liftY (totalY f) - startY b f :=
  eq_sub_iff_add_eq'.mpr (start_tail b f)

variable [Challenge] [AxisymmetricTransport] [Vacuum]

/-- Released reduced inner pressure. -/
def boreP (s : Scene) := AxisymmetricTransport.ip + s.bore

abbrev bedJ : Vol := AxisymmetricTransport.m * AxisymmetricTransport.u
abbrev bedG : Vol := AxisymmetricTransport.emission.g

/-- Release geometry in absolute convention. -/
structure Chart (s : Scene) (m j g : physS.FVol) : Prop where
  inner_Y : s.oY - total0 m AxisymmetricTransport.m = AxisymmetricTransport.iY + s.diY
  inner_F : s.oF + ContinuationToEmission.current (total0 m AxisymmetricTransport.m)
    (total0 j bedJ) = AxisymmetricTransport.iF + s.iF
  outer_p : AxisymmetricTransport.ip + s.bore + red (total0 g bedG) = AxisymmetricTransport.op + s.dop
  Ybase : s.Ybase = liftV (AxisymmetricTransport.iY + s.diY) + mount0 m AxisymmetricTransport.m
  pbase (b i) : s.pbase b i = liftV (boreP s) b i + red (mount0 g bedG b i)

variable {s : Scene} {m j g : physS.FVol}

theorem chart_of_released [BedLaw] {r : Block → Mom} (h : s.Released r)
    (hn : (fun c => (r c).n) = row m AxisymmetricTransport.m)
    (hj : (fun c => (r c).j) = row j bedJ)
    (hg : (fun c => (r c).g) = fun c => red (row g bedG c)) :
    Chart s m j g where
  inner_Y := by
    have hy : AxisymmetricTransport.oY = AxisymmetricTransport.iY +
      AxisymmetricTransport.total AxisymmetricTransport.m := BedLaw.law.oY_eq
    simp only [Scene.oY, total0, hy, h.diY, hn]
    rw [add_assoc, add_sub_assoc, add_sub_add_left_eq_sub]
  inner_F := by
    have hb : AxisymmetricTransport.oF + ContinuationToEmission.current (AxisymmetricTransport.total
      AxisymmetricTransport.m) (AxisymmetricTransport.total bedJ) = AxisymmetricTransport.iF := by
      have e := current_single BedLaw.law.single_N.sole BedLaw.law.single_J.sole
      have p := (congrArg (AxisymmetricTransport.oF + ·) e).trans
        (eq_sub_iff_add_eq.mp BedLaw.law.oF_eq)
      unfold AxisymmetricTransport.Sheet.N AxisymmetricTransport.Sheet.J at p
      with_reducible exact p
    simp only [Scene.oF, total0, ContinuationToEmission.current_add, h.iF, hn, hj]
    rw [add_add_add_comm, hb]
  outer_p := by
    have hb : AxisymmetricTransport.ip + red (AxisymmetricTransport.total bedG) =
      AxisymmetricTransport.op := BedLaw.law.compat
    have through : totalY (fun c => red (row g bedG c)) = red (totalY (row g bedG)) :=
      vert_totalY.red _
    simp only [h.dop, hg, through, total0, c_add]
    rw [add_add_add_comm, hb]
  Ybase := by
    have hb : AxisymmetricTransport.Y = liftV AxisymmetricTransport.iY +
      AxisymmetricTransport.column AxisymmetricTransport.m := BedLaw.law.Y_eq
    funext b i
    have hd : s.dY b = liftY s.diY + startY b (row m AxisymmetricTransport.m) := by
      simp only [h.dY, tail_eq, h.diY, hn, c_sub, sub_sub_eq_add_sub,
        add_sub_right_comm]
    simp only [Scene.Ybase, hb, hd, mount0, c_add, Pi.add_apply, liftV_apply]
    exact add_add_add_comm ..
  pbase b i := by
    have hb : AxisymmetricTransport.p b i = liftV AxisymmetricTransport.ip b i +
      red (AxisymmetricTransport.column bedG b i) :=
      BedLaw.law.p_eq b i
    have through : startY b (fun c => red (row g bedG c)) =
        red (startY b (row g bedG)) :=
      (vert_startY b).red _
    simp only [Scene.pbase, hb, h.dp, hg, through, mount0, boreP, c_add,
      (vert_liftQ (a := slab)).red, liftV_apply]
    exact add_add_add_comm ..

namespace Chart

variable (h : Chart s m j g)

include h

theorem dy (a : physS.FVol) :
    s.dy a = -(total a - total0 m AxisymmetricTransport.m) := by
  simp only [Scene.dy, ← h.inner_Y, sub_sub_sub_cancel_left, neg_sub]

theorem df (a b : physS.FVol) :
    s.df a b = ContinuationToEmission.current
      (total a - total0 m AxisymmetricTransport.m) (total b - total0 j bedJ) := by
  simp only [Scene.df, ← h.inner_F, add_sub_add_left_eq_sub, ContinuationToEmission.current_sub]

theorem jump (a : physS.FVol) :
    s.jump a = red (total a - total0 g bedG) := by
  simp only [Scene.jump, ← h.outer_p, add_sub_add_left_eq_sub, c_sub]

theorem delta_Y {a : physS.FVol} (ha : playS (total a) = totalF a) :
    ContinuationToEmission.area s.oY a - playVol s.Ybase =
      liftF (playS (s.dy a)) + (mountF a - playVol (mount0 m AxisymmetricTransport.m)) := by
  change liftF (playS s.oY - totalF a) + mountF a - _ = _
  simp only [h.Ybase, c_add, playVol_liftV, Scene.dy, add_sub_add_comm, c_sub, ha]

theorem pz (b i) :
    playQ (gz (s.pbase b i)) = liftF (playS (gz (boreP s))) b i +
      TrigonometricField.dz (playVol (mount0 g bedG) b i) := by
  have through (u : Skt) : gz (liftV u b i) = liftV (gz u) b i :=
    ((vert_liftV b i).gz _).symm
  simp only [h.pbase, c_add, through, gz_red, playQ_dz, ← playVol_liftV, playVol_apply]

theorem pa (b i) :
    playQ (da (s.pbase b i)) = liftF (playS (da (boreP s))) b i +
      Motion.da (playVol (mount0 g bedG) b i) := by
  have through (u : Skt) : da (liftV u b i) = liftV (da u) b i :=
    ((vert_liftV b i).da _).symm
  simp only [h.pbase, c_add, through, da_red, playQ_da, ← playVol_liftV, playVol_apply]
  rfl

end Chart
end Micro

namespace Source

section

variable [Scale] [Capacity] [Challenge] [AxisymmetricTransport] [Vacuum] [Spool] [Release]

/-! ## Identifying released rows -/

private theorem rows_eq [BedLaw] (x : Source) (w : World) (b : Block) :
    x.rows x.scene w b = (row (x.m w) AxisymmetricTransport.m b, row (x.j w) bedJ b,
      red (row (x.g w) bedG b)) := by
  have play_bedG i : playVol bedG b i = (AxisymmetricTransport.motion b i).g
    (playQ (AxisymmetricTransport.Y b i)) :=
    AxisymmetricTransport.play_g _ _ (BedLaw.law.unit_Y b i)
  have play_bedJ i : playVol bedJ b i =
    (AxisymmetricTransport.motion b i).j := AxisymmetricTransport.play_j b i
  simp only [rows, row, play_bedJ, play_bedG, c_sum, prod_mk_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · simp only [c_sub]
    rfl
  · simp only [c_zero]
    rfl

variable [SceneRule] [ElasticDrive.Playbook] [Release.Law]

theorem Good.chart [BedLaw] {x : Source} (hx : x.Good) (w : World) :
    Chart (x.s w) (x.m w) (x.j w) (x.g w) := by
  apply chart_of_released (hx.result.released w)
  all_goals simp only [rows_eq]

theorem Good.okay {x : Source} (hx : x.Good) (b i) :
    (x.sent b i).Okay (track b i) :=
  hx.sent b i

/-! ## Verifying pair hypotheses -/

variable [Birth] [Spool.Law]
open BedEst
variable [BedEst] [BedDustLaw] {x : Source}

theorem Good.pair_m (hx : x.Good) (w : World) : Pair w.width (x.m w) AxisymmetricTransport.m where
  trim b i := (hx.weld w b i).m.mono (by tfast)
  bed b i := (base_m b i).fit_of_le ((norm_m b i).trans (by tfast))
  thin b i h := ((hx.weld w b i).thin h).mono (by tfast)
  bed_thin b i h := (base_m b i).fit_of_le ((BedDustLaw.thin b i h).trans (by tfast))
  slow b i := ((base_m b i).macro _).t

theorem Good.pair_j (hx : x.Good) (w : World) : Pair w.width (x.j w) bedJ where
  trim b i := (hx.weld w b i).fit_j.mono (by tfast)
  bed b i := ((base_m b i).mul (base_u b i)).fit_of_le
    ((norm_mul_le_of_le (norm_m b i) (AxisymmetricTransport.norm_u b i)).trans (by tfast))
  thin b i h := (hx.weld w b i).thin_j h
  bed_thin b i h := ((base_m b i).mul (base_u b i)).fit_of_le
    ((norm_mul_le_of_le (BedDustLaw.thin b i h) (AxisymmetricTransport.norm_u b i)).trans (by tfast))
  slow b i := (((base_m b i).mul (base_u b i)).macro _).t

variable [SceneLaw]

theorem Good.pair_g (hx : x.Good) (w : World) : Pair w.width (x.g w) bedG where
  trim b i := (hx.weld w b i).fit_g (hx.okay b i)
  bed b i := (AxisymmetricTransport.base_g b i).fit_of_le
    ((AxisymmetricTransport.norm_g b i).trans (by tfast))
  thin b i h := (hx.weld w b i).thin_g (hx.okay b i) h
  bed_thin b i h := by
    apply (AxisymmetricTransport.base_g b i).fit_of_le
    rw [AxisymmetricTransport.Sheet.g, norm_neg]
    exact (norm_mul_le_of_le (BedDustLaw.thin b i h)
      (AxisymmetricTransport.norm_rr b i)).trans (by tfast)
  slow b i := ((AxisymmetricTransport.base_g b i).macro _).t

end

/-! ## Comparison -/

section

variable [Scale] [Capacity] [Challenge] [AxisymmetricTransport] [Vacuum] [Spool] [Release]
  {x : Source} {w : World}

private theorem comparison_of
    (c : Chart (x.s w) (x.m w) (x.j w) (x.g w))
    (pm : Pair w.width (x.m w) AxisymmetricTransport.m)
    (pj : Pair w.width (x.j w) bedJ)
    (pg : Pair w.width (x.g w) bedG)
    {k : ℝ} (hk : Range k) :
    x.Comparison w k where
  dy ha := by
    rw [c.dy]
    exact (pm.compare hk ha).1.neg.mono (le_cost_mul hk.nonneg)
  df ha hb := by
    rw [c.df]
    exact pale_current (pm.compare hk ha).1 (pj.compare hk hb).1
  jump ha := by
    rw [c.jump]
    exact (pg.compare hk ha).1.red.mono (le_cost_mul hk.nonneg)
  Y ha := by
    change Trim _ (_ - playVol (x.s w).Ybase) _
    simp only [c.delta_Y (pm.actual hk ha).play, c.dy]
    have diff := pm.compare hk ha
    exact ((trim_lift diff.1.neg).add_same diff.2).mono (le_cost_mul hk.nonneg)
  pz ha b i := by
    simp only [pz0, c.pz, boreP, add_sub_add_left_eq_sub, ← c_sub]
    exact ((pg.compare hk ha).2 b i).dz.mono
      (mul_le_mul_of_nonneg_right (by tfast) hk.nonneg)
  pa ha b i := by
    simp only [pa0, c.pa, boreP, add_sub_add_left_eq_sub, ← c_sub]
    exact ((pg.compare hk ha).2 b i).da.mono
      (mul_le_mul_of_nonneg_right (by tfast) hk.nonneg)

variable [SceneRule] [ElasticDrive.Playbook] [Release.Law] [Birth] [Spool.Law]
  [BedLaw] [BedEst] [BedDustLaw] [SceneLaw]

theorem Good.compare (hx : x.Good) (w : World) {k} (hk : Range k) : x.Comparison w k :=
  comparison_of (hx.chart w) (hx.pair_m w) (hx.pair_j w) (hx.pair_g w) hk

end

end Source
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
