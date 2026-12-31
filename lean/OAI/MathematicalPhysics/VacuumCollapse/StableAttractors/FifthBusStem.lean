module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBusMetadata
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusCode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusRoutes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Beat.BusBeatOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetInterface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitActiveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFitOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusCode
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPolarSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Nominal channel transmission

Forward unit tip, scaled tight transport, scalar Reset reading, and
cable rules, including facts about stationarity and provenance.
The main `calibration` theorem is a nominal channel estimate:
with transfers evaluated at zero LF, inputs with known decoding give
the programmed replies, up to an explicit large power. The multiplier
`Route.coeff` prescribes the corresponding amplitude of one token on
the collecting beat. The proof works with readings on output of the tail
reset: combine head rank with tight transport to approximate a scaled
tip via each route (including both resets); calibrate via division by
the unit overlap. Then add readings over the legs, invoke tail rank to
identify the aggregate with a scaled template and transfer it out.
Actual machine execution is later.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped Price
set_option autoImplicit false

open scoped Accelerate FastAdditive

local notation "top" => (0.051 - StableAttractors.Ep.a)

section
namespace Fifth.Bus

open Ep (K)

variable [Epoch]

/-- Context after tuning for channel proofs. -/
class Seed : Prop where
  ops : Beat.Operations
  records : Ep.DetectorRecords
  resets : Ep.ResetOK
  det : Ep.DetectorOK
  split : Ep.SplitGood
  cable {k : ℋ Cable} : Ev (k ∈ cables) → Relay.ActiveLine k.line

attribute [instance] Seed.ops Seed.records Seed.resets Seed.det Seed.split

/-! ## Tight transport -/

variable {s t u : ℋ Socket} {v w : ℋ Profile} {c d e : ℝ}

theorem Tight.toTop [Ladder] (h : Tight s 0 c v) : K.Rapid top (c-1) v :=
  h.rapid.mono (by price) le_rfl

theorem Tip.congr_socket (h : Tip s v) (he : Ev (s = t)) : Tip t v :=
  ⟨h.tight.congr_socket he, h.unit.congr (he.mono <| by intro _ e; rw [e])⟩

theorem Tip.congr (h : Tip s v) (he : Ev (v = w)) : Tip s w :=
  ⟨h.tight.congr he, h.unit.congr (he.mono <| by intro _ e; rw [e])⟩

theorem Tip.mag (h : Tip s v) : K.Mag 0 (s.pos v 0) :=
  ⟨(h.tight.pos 0).mono (neg_zero.le), h.unit⟩

/-- Tight passage with scalar action. Includes preservation of decaying
errors against scaled copies; a consequence of semilinearity in powers. -/
structure Passage (s t : ℋ Socket) (σ : ℋ (ℂ → ℂ))
    (F : ℋ (Profile → Profile)) : Prop where
  scalar {z : ℋ ℂ} : K.Modt z → K.Modt (σ z)
  tight {v : ℋ Profile} {c : ℝ} :
    Tight s 0 c v → Tight t 0 c (F v)
  tip {v : ℋ Profile} :
    Tip s v → Tip t (F v)
  track {v w : ℋ Profile} {z : ℋ ℂ} {c d e : ℝ} :
    Tight s 0 c v → Tight s 0 d w → K.Modt z →
    Tight s 0 e (v - z • w) → Tight t 0 e (F v - σ z • F w)

namespace Passage

variable {σ τ : ℋ (ℂ → ℂ)} {F G : ℋ (Profile → Profile)}

theorem comp (h : Passage s t σ F) (g : Passage t u τ G) :
    Passage s u (fun z => τ (σ z)) (fun v => G (F v)) where
  scalar hz := g.scalar (h.scalar hz)
  tight hv := g.tight (h.tight hv)
  tip hv := g.tip (h.tip hv)
  track hv hw hz he :=
    g.track (h.tight hv) (h.tight hw) (h.scalar hz) (h.track hv hw hz he)

theorem congr (h : Passage s t σ F) {s' t' : ℋ Socket}
    (hs : Ev (s = s')) (ht : Ev (t = t')) (he : Ev (σ = τ)) (hf : Ev (F = G)) :
    Passage s' t' τ G where
  scalar hz := (h.scalar hz).congr (he.mono fun e => congrFun e _)
  tight hv :=
    ((h.tight (hv.congr_socket (hs.mono Eq.symm))).congr_socket ht).congr
      (hf.mono fun e => congrFun e _)
  tip hv :=
    ((h.tip (hv.congr_socket (hs.mono Eq.symm))).congr_socket ht).congr
      (hf.mono fun e => congrFun e _)
  track hv hw hz hw' := by
    have hs := hs.mono Eq.symm
    apply ((h.track (hv.congr_socket hs) (hw.congr_socket hs) hz
      (hw'.congr_socket hs)).congr_socket ht).congr
    evt [he, hf] with hσ hF
    rw [hσ, hF]

theorem make [Ladder] [Ep.SplitGood]
    (scalar : ∀ {z : ℋ ℂ}, K.Modt z → K.Modt (σ z))
    (tight : ∀ {v : ℋ Profile} {c : ℝ}, Tight s 0 c v → Tight t 0 c (F v))
    (tip : ∀ {v : ℋ Profile}, Tip s v → Tip t (F v))
    (add : ∀ {v w : ℋ Profile} {c d : ℝ}, K.Rapid top c v → K.Rapid top d w →
      K.Similar (F (v+w)) (F v + F w))
    (smul : ∀ {v : ℋ Profile} {c : ℝ} {z : ℋ ℂ}, K.Rapid top c v → K.Modt z →
      K.Similar (F (z • v)) (σ z • F v)) :
    Passage s t σ F where
  scalar := scalar
  tight := tight
  tip := tip
  track {v w z c d e} hv hw hz he := by
    obtain ⟨a, ha⟩ := scalar hz
    have hi := ((tight hv).mono le_rfl (min_le_left c (d-a))).sub
      (((tight hw).smul ha).mono le_rfl (min_le_right ..))
    apply hi.renew (by norm_num)
    apply (tight he).toSplit.of_similar
    have hs := smul hw.toTop hz
    obtain ⟨_, hz⟩ := hz
    have h := (add he.toTop (hw.toTop.smul hz)).sub hs.symm
    exact h.symm.congr (.all (add_sub_cancel_right ..))
      (.all (by intro; rw [sub_add_cancel]))

end Passage

/-! ## Cable -/

namespace Cable

/-- Nominal transfer through the branch or final line. -/
def nominal [Cur] (k : Cable) : Profile → Profile :=
  k.line.transfer 0 0

private lemma extra [Cur] (k : Cable) : k.line.extra = 0 := rfl

variable {k : ℋ Cable} [Seed] [Ladder]

local notation "err" => (10^(-7 : ℤ) * Ep.a)

omit [Ladder] in
private lemma sharp (hk : Ev (k ∈ cables)) (hv : Tight k.input 0 c v) :
    Tight k.output 0 c (k.nominal v) ∧
    Tight k.output 0 (c + err)
      (k.nominal v - k.output.mount (k.line.pointwise (k.input.read v))) := by
  have hχ : 0 ≤ Ep.χ / 5 := div_nonneg (Epoch.tiny_pos _).le (by norm_num)
  have h := ((Seed.cable hk).propagate 0).sharp (by norm_num) ⟨le_rfl, hχ⟩ .zero hv
  simp only [extra, neg_zero, Real.rpow_zero, one_smul] at h
  exact h

omit [Ladder] in
private lemma tip (hk : Ev (k ∈ cables)) (hv : Tip k.input v) : Tip k.output (k.nominal v) := by
  obtain ⟨hv', he⟩ := sharp hk hv.tight
  refine ⟨hv', ?_⟩
  have h := (Seed.cable hk).mask
  have hn := (h.rapid .pos .neg).pays 0
  have hp := h.center (.all fun _ _ => one_ne_zero)
  have he := he.pos 0
  have hh : Finset.univ = ({Hel.pos, Hel.neg} : Finset Hel) := by decide
  have h0 (A : Mat 3) : A.mv 0 = 0 := by ext; simp [Mat.mv]
  simp only [map_sub, Socket.pos_mount, Pi.sub_apply, Relay.Line.pointwise, h0, hh,
    Finset.sum_pair (by decide : Hel.pos ≠ Hel.neg)] at he
  -- The central positive input times the ++ entry dominates both
  -- the leakage from the negative channel and the approximation error.
  have hu := hp.mul hv.unit
  rw [zero_add] at hu
  have hu' := hu.add (Scale.not_lo_iff.mpr ⟨_, by norm_num, hn.mul (hv.tight.neg 0)⟩)
  exact (hu'.add (Scale.not_lo_iff.mpr ⟨_, by have := Ep.a_pos; price, he⟩)).congr
    (.all (add_sub_cancel ..))

theorem passage (hk : Ev (k ∈ cables)) : Passage k.input k.output id k.nominal :=
  .make (fun h => h) (fun hv => (sharp hk hv).1) (tip hk)
    (fun hv hw => ((Seed.cable hk).propagate 0).add .zero hv hw)
    (fun hv hz => ((Seed.cable hk).propagate 0).smul .zero hv hz)

omit [Ladder] in
/-- May vary the epoch at zero LF. -/
theorem vary (hk : Ev (k ∈ cables)) (hv : K.Rapid top c v) (i : ℋ ℤ) :
    K.Similar (k.line.transfer 0 i v) (k.nominal v) := by
  let τ : Ep.RefTime := ⟨false, -i⟩
  have hi [Cur] : i + τ.epochs = 0 := add_neg_cancel i
  have ht : τ.Agrees Ep.lfView (0 : ℋ LF) 0 := by
    intro x _ _
    simp only [Pi.zero_apply, sub_self]
    exact .zero
  have h := ((Seed.cable hk).propagate i).sync .zero .zero ht (by intro e; cases e) hv hv .refl
  simp only [hi] at h
  exact h

theorem nominal_provenance (hk : Ev (k ∈ cables)) (hv : Tight k.input 0 c v) (i : ℋ ℤ) :
    Provenance k.output 0 i c (k.nominal v) := by
  intro g hg a ha he
  have h := ((Seed.cable hk).propagate (i - k.line.ticks)).provenance (by norm_num)
    ⟨le_rfl, by price⟩ .zero hv (p := c) (.all (by intro; rw [extra, sub_zero])) hg ha he
  simp only [sub_add_cancel] at h
  obtain ⟨h₁, u, hu, he'⟩ := h
  exact ⟨h₁, u, hu, he'.trans (vary hk hv.toTop _)⟩

end Cable

/-! ## Resets -/

theorem stream_law [Seed] [Ladder] {S : ℋ Stream} (h : Ev (S ∈ streams)) :
    Ep.ResetLaw S.reset :=
  Ep.ResetOK.reset (Metadata.reset h)

theorem head_law [Seed] [Ladder] (i : ℋ In) : Ep.ResetLaw (Stream.head i).reset :=
  stream_law (.all (stream_head i))

theorem tail_law [Seed] [Ladder] {o : ℋ Out} (ho : Ev (o ∈ targets)) :
    Ep.ResetLaw (Stream.tail o).reset :=
  stream_law (ho.mono stream_tail.mpr)

end Fifth.Bus
end

section
namespace Ep.ResetLaw

open Fifth Fifth.Bus

variable [Epoch] {r : ℋ Reset} {v w : ℋ Profile} {c d : ℝ}

theorem passage [Ladder] [SplitGood] (h : ResetLaw r) :
    Passage (r.slot 4) (r.slot last) id r.send :=
  .make (fun h => h) h.tight h.tip h.add (fun hv hz => h.smul hz hv)

theorem read_cost (h : ResetLaw r) (hv : K.Rapid top c v) : K.Bd (500 - c) (r.read v) :=
  ((h.sends hv).pos 0).mono (neg_sub c 500).le

theorem read_mag (h : ResetLaw r) (hv : Tip (r.slot 4) v) : K.Mag 0 (r.read v) :=
  (h.tip hv).mag

variable [SplitGood]

theorem read_add (h : ResetLaw r) (hv : K.Rapid top c v) (hw : K.Rapid top d w) :
    K.Negl (r.read (v+w) - (r.read v + r.read w)) := by
  have he := (h.add hv hw).pos (r.slot last)
  simp only [map_add] at he
  exact he 0

theorem read_smul (h : ResetLaw r) (hv : K.Rapid top c v) {z : ℋ ℂ} (hz : K.Modt z) :
    K.Negl (r.read (z • v) - z * r.read v) := by
  have he := (h.smul hz hv).pos (r.slot last)
  simp only [map_smul] at he
  exact he 0

theorem read_lip (h : ResetLaw r) (hv : K.Rapid top c v) (hw : K.Rapid top d w)
    {e : ℝ} (he : K.Pays e (v-w)) :
    K.Bd (500-e) (r.read v - r.read w) := by
  have hu := ((hv.mono le_rfl (min_le_left c d)).sub (hw.mono le_rfl (min_le_right c d))).renew he
  apply ((h.read_add hu hw _).add (h.read_cost hu)).congr
  evt []
  rw [sub_add_cancel]
  abel

/-- The error remains negligible even on families of subpower length. -/
theorem read_hsum {ι : Type} (h : ResetLaw r)
    {S : ℋ (Finset ι)} (hs : K.Bd 0 (S.card : ℋ ℝ))
    {v : ℋ (ι → Profile)}
    (hv : ∀ i : ℋ ι, Ev (i ∈ S) → K.Rapid top c (v i)) :
    K.Negl (r.read (∑ i ∈ S, v i) - ∑ i ∈ S, r.read (v i)) := by
  refine Scale.map_hsum_of_add (D := K.Rapid top c) (fun _ _ => h.read_add) hs.modt fun T hT => ?_
  have ht : K.Bd 0 (T.card : ℋ ℝ) := hs.mono_left (hT.mono fun hT => by
    simpa using Finset.card_le_card hT)
  exact .hsum_zero ht fun j hj => hv j (by evt [hT, hj]; exact hT hj)

end Ep.ResetLaw
end

namespace Fifth.Bus

open Ep (K FIndex busTpl busRead)

variable [Epoch]

/-! ## Encoding and decoding formulas -/

theorem tpl_eq [Cur] {o : Out} (ho : o ∈ targets) :
    busTpl o = (Cable.restore o).nominal (Stream.tail o).reset.tpl :=
  ite_eq_left ho

def memDen [Cur] (i : FIndex) : ℂ :=
  (Stream.head (.inl i)).reset.read (busTpl (.inl i))

theorem read_eq [Cur] (i : FIndex) (v : HTrace) :
    busRead i v = (Stream.head (.inl i)).reset.read (v 1) / memDen i := by
  unfold busRead memDen; exact Eq.refl _

section
variable [Seed] [Ladder]

theorem tpl_tip {o : ℋ Out} (ho : Ev (o ∈ targets)) : Tip (sink o) (busTpl o) :=
  ((Cable.passage (ho.mono mem_restore.mpr)).tip (tail_law ho).tpl).congr
    (ho.mono fun ho => (tpl_eq ho).symm)

theorem tpl_rapid (o : ℋ Out) : K.Rapid 0 (-1) (busTpl o) := by
  by_cases ho : Ev (o ∈ targets)
  · simpa only [zero_sub] using (tpl_tip ho).tight.rapid
  · exact Scale.Rapid.zero.congr ((Ev.not_iff.mpr ho).mono fun ho => (ite_eq_right ho).symm)

theorem tpl_provenance {o : ℋ Out} (ho : Ev (o ∈ targets)) (i : ℋ ℤ) :
    Provenance (sink o) 0 i 0 (busTpl o) := by
  intro g hg a ha he
  obtain ⟨h, v, hv, hv'⟩ :=
    Cable.nominal_provenance (ho.mono mem_restore.mpr) (tail_law ho).tpl.tight i hg ha he
  exact ⟨h, v, hv, hv'.congr (.all rfl) (ho.mono fun ho => (tpl_eq ho).symm)⟩

theorem mem_tip (i : ℋ FIndex) : Tip (Ep.memSock i) (busTpl (.inl i)) :=
  tpl_tip (.all (target_mem i))

theorem mem_mag (i : ℋ FIndex) : K.Mag 0 (memDen i) :=
  (head_law (.inl i)).read_mag (mem_tip i)

end

/-! ## Nominal bridge -/

namespace Route

variable [Cur]

def fan (r : Route) : Profile → Profile :=
  r.fanBeat.run 0 0 r.fanBeat.unitPay 0

def collect (r : Route) : Profile → Profile :=
  r.sumBeat.run 0 0 r.sumBeat.unitPay r.signal

/-- Nominal path from end of head-stream to start of tail-stream.
Collect with unit payload; programmed scalar multiplier not included. -/
def bridge (r : Route) (v : Profile) : Profile :=
  r.collect ((Cable.branch r).nominal (r.fan v))

/-- Overlap, including final reset reading. -/
def overlap (r : Route) : ℂ :=
  (Stream.tail r.dst).reset.read (r.bridge (Stream.head r.src).reset.tpl)

end Route

theorem beat_passage [Ladder] [Seed] {b : ℋ Beat} {j : Fin 3}
    (hg : Beat.Good b (some j) true) :
    Passage (b.input j) b.output (Beat.scalar j) (b.run 0 0 b.unitPay j) := by
  have h := Beat.Operations.run hg (Beat.Operations.unit hg)
  refine .make ?_ (Ep.ResetOK.tight _ hg) (Ep.ResetOK.tip _ hg)
    (h.add .zero 0) (fun hv hz => h.smul .zero 0 hz hv)
  intro z hz
  obtain ⟨a, ha⟩ := hz
  exact ⟨a, ha.mono_left (.all (by intro; unfold Beat.scalar; split <;> simp))⟩

namespace Calc

/-- An installed row with signal slot (`sig`) known. -/
structure Row (c : ℋ Calc) (k : ℋ Addr) (sig : Option (Fin 3)) : Prop where
  live : Ev (c ∈ calcs)
  key : Ev (k ∈ c.shape.keys)
  slot : Ev (c.sig k = sig)

variable {c : ℋ Calc} {k : ℋ Addr} {sig : Option (Fin 3)}

theorem rowOf (hc : Ev (c ∈ calcs)) (hk : Ev (k ∈ c.shape.keys)) :
    ∃ sig, Row c k sig := by
  obtain ⟨sig, e⟩ := Ev.exists_const (c.sig k)
  exact ⟨sig, hc, hk, e⟩

variable [Ladder]

theorem Row.beat (h : Row c k sig) {b : Bool} (hb : Ev (c.screen = b)) :
    Beat.Good (c.beat k) sig b :=
  Metadata.beat h.live h.key h.slot hb

theorem Row.good (h : Row c k sig) : ∃ b, Beat.Good (c.beat k) sig b := by
  obtain ⟨b, hb⟩ := Ev.exists_const c.screen
  exact ⟨_, h.beat hb⟩

end Calc

namespace Route

/-- A valid route. -/
def Live (r : ℋ Route) : Prop := Ev (r ∈ routes)

namespace Live

variable {r : ℋ Route}

theorem dst (h : Live r) : Ev (r.dst ∈ targets) :=
  h.mono fun hr => ((mem_routes _).mp hr).1

theorem mem_fromIn (h : Live r) : Ev (r ∈ fromIn r.src) :=
  h.mono fun hr => mem_from.mpr ⟨hr, rfl⟩

theorem fanRow (h : Live r) : Calc.Row (.fan r.src) r.key (some 0) :=
  ⟨.all (mem_fan r.src), h.mem_fromIn.mono (fun hr => Finset.mem_image_of_mem _ hr), .all rfl⟩

theorem collectRow (h : Live r) {j : Fin 3} (hj : Ev (r.signal = j)) :
    Calc.Row (.collect r.dst) r.key (some j) :=
  ⟨h.dst.mono mem_collect.mpr,
    h.mono fun hr => Finset.mem_image_of_mem _ (mem_to.mpr ⟨hr, rfl⟩),
    hj.mono fun e => by rw [Calc.sig, decode, e]⟩

variable [Ladder] [Seed]

theorem fan_passage (h : Live r) :
    Passage ((Stream.head r.src).slot last) r.send id r.fan :=
  (beat_passage (h.fanRow.beat (.all rfl))).congr (.all (Calc.fan_input ..))
    (h.mem_fromIn.mono fun hr => (Calc.fan_output hr).output) (.all rfl) (.all rfl)

theorem collect_passage (h : Live r) :
    Passage r.drain ((Stream.tail r.dst).slot 4) r.act r.collect := by
  obtain ⟨j, hj⟩ := Ev.exists_const r.signal
  refine (beat_passage ((h.collectRow hj).beat (.all rfl))).congr ?_ ?_ ?_ ?_
  · evt [hj]
    rw [← hj]
    exact Calc.collect_input ..
  · exact .all (Calc.collect_send _)
  · evt [hj]
    rw [← hj]
    funext z
    unfold signal act
    split <;> rfl
  · evt [hj]
    rw [← hj]; rfl

theorem passage (h : Live r) :
    Passage ((Stream.head r.src).slot last) ((Stream.tail r.dst).slot 4) r.act r.bridge :=
  (h.fan_passage.comp (Cable.passage (h.mono mem_branch.mpr))).comp h.collect_passage

theorem mag (h : Live r) : K.Mag 0 r.overlap :=
  (tail_law h.dst).read_mag (h.passage.tip (head_law r.src).tpl)

end Live

end Route

/-! ## Calibration -/

/-- Conversion factor to reset reading, per scalar (both at the derated price). -/
def denominator [Cur] : In → ℂ
  | .inl i => memDen i
  | .inr (P, b) => Ep.detRatio P b

theorem denominator_lo [Seed] [Ladder] (i : ℋ In) : K.Lo 0 (denominator i) := by
  obtain ⟨i', hi⟩ := Ev.exists_const i
  have ht : K.Lo 0 (denominator i') := by
    rcases i' with w | ⟨P, b⟩
    · exact (mem_mag w).lo
    · exact (Ep.DetectorOK.law P b).ratio.lo.mono (by price)
  exact ht.congr (hi.mono fun e => congrArg _ e.symm)

namespace Route

/-- Compensation factor paid at collector. Time argument is the
ultimate receipt epoch after the tail reset and restoration. -/
def coeff [Cur] (r : Route) (R : Reply) (j : ℤ) : ℂ :=
  r.entry R j / (r.overlap * r.act (denominator r.src))

theorem coeff_period [Cur] {R : Reply} (h : Proper R) (r : Route) :
    Function.Periodic (r.coeff R) Ep.B := by
  intro i
  rw [coeff, coeff, h.entry_period]

theorem norm_act (r : Route) (z : ℂ) : ‖r.act z‖ = ‖z‖ := by
  unfold act
  split <;> simp

theorem act_mul (r : Route) (z w : ℂ) : r.act (z*w) = r.act z * r.act w := by
  unfold act
  split <;> simp

variable {r : ℋ Route} [Seed] [Ladder]

private theorem Live.bottom (h : Live r) :
    K.Lo 0 (r.overlap * r.act (denominator r.src)) :=
  (h.mag.lo.mul ((denominator_lo r.src).mono_left
    (.all (norm_act ..).symm.le))).mono (by norm_num)

theorem Live.coeff_bd (h : Live r) {R : ℋ Reply} (hR : Valid R) (j : ℋ ℤ) :
    K.Bd (10^6) (r.coeff R j) :=
  ((hR.entry_bound r j).div h.bottom).mono (sub_zero _).le

end Route

/-! ## Nominal assembly -/

/-- Input to the head reset streams, indexed by external input
time (thus by detection time on the detector slots). -/
abbrev StreamInput := ℤ → In → Profile

/-- Move a single input to the collector and apply its compensation. -/
def Route.leg [Cur] (r : Route) (R : Reply) (j : ℤ) (v : Profile) : Profile :=
  r.coeff R j • r.bridge ((Stream.head r.src).reset.send v)

/-- Sum at collector, indexed by final output time. -/
def pool [Cur] (R : Reply) (v : StreamInput) (j : ℤ) (o : Out) : Profile :=
  ∑ r ∈ toOut o, r.leg R j (v (j-r.lag) r.src)

/-- Final profile. -/
def product [Cur] (R : Reply) (v : StreamInput) (j : ℤ) (o : Out) : Profile :=
  (Cable.restore o).nominal ((Stream.tail o).reset.send (pool R v j o))

local notation "gain" => (1000000000 : ℝ)

variable [Seed] [Ladder]
variable {c : ℝ} {R : ℋ Reply}

omit [Seed] [Ladder] in
/-- Tight rank using an approximate reading. -/
private theorem scaled_rank {S : ℋ Stream} (h : Ep.ResetLaw S.reset)
    {v : ℋ Profile} (hv : K.Rapid top c v)
    {z : ℋ ℂ} {e : ℝ} (he : e ≤ c + gain) (hz : K.Bd (-e) (S.reset.read v - z)) :
    K.Modt z ∧ Tight (S.slot last) 0 e (S.reset.send v - z • S.reset.tpl) := by
  constructor
  · exact ((h.read_cost hv).modt.sub hz.modt).congr (.all (sub_sub_cancel ..))
  · have ht := (h.tpl.tight.smul hz).mono le_rfl (by price : e ≤ _)
    apply (((h.rank hv).mono le_rfl he).add ht).congr
    evt []
    rw [sub_smul]
    abel

theorem leg_tight {r : ℋ Route} (hr : Route.Live r)
    (hR : Valid R) (j : ℋ ℤ) {v : ℋ Profile} (hv : K.Rapid top c v) :
    Tight ((Stream.tail r.dst).slot 4) 0 (c - 500 - 10^6) (r.leg R j v) :=
  (hr.passage.tight ((head_law r.src).sends hv)).smul (hr.coeff_bd hR j)

private theorem leg_gain {r : ℋ Route} (hr : Route.Live r)
    (hR : Valid R) (j : ℋ ℤ) {v : ℋ Profile} (hv : K.Rapid top c v)
    {z : ℋ ℂ} (hz : K.Bd (-(c+gain)) ((Stream.head r.src).reset.read v -
      denominator r.src * z)) :
    K.Bd (-(c+gain-10^6)) ((Stream.tail r.dst).reset.read (r.leg R j v) -
      r.entry R j * r.act z) := by
  have hl := head_law r.src
  -- Head reset gives tpl times denominator·z. Along the bridge the
  -- copy gets the scalar action, with tight control on the error.
  have p := hr.passage
  obtain ⟨hm, he⟩ := scaled_rank hl hv le_rfl hz
  have he' := p.track (hl.sends hv) hl.tpl.tight hm he
  have hc := hr.coeff_bd hR j
  -- Apply route coefficient, then tail reset. Tracking against the
  -- standard path (unscaled), the scalar now has both factors.
  have ht := (tail_law hr.dst).passage.track (leg_tight hr hR j hv)
    (p.tight hl.tpl.tight) (hc.modt.mul (p.scalar hm))
    ((he'.smul hc).congr (.all (by intro; rw [smul_sub, mul_smul]; rfl)))
  -- Read out: standard path gives overlap, so the compensation cancels.
  have hb := ht.pos 0
  simp only [id, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hb
  apply hb.congr
  evt [hr.bottom.ne_zero] with hn
  change _ - _ * r.overlap = _
  rw [Route.act_mul, Route.coeff]
  congr 1
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hn]
  ring

omit [Seed] [Ladder] in
theorem pool_small (o : ℋ Out) : K.Bd 0 ((toOut o).card : ℋ ℝ) :=
  Scale.Bd.mono_left routes_small (.all (by
    intro
    simpa using Finset.card_le_card (show toOut o ⊆ routes from Finset.filter_subset ..)))

variable {v : ℋ StreamInput}

theorem pool_tight (hR : Valid R) (hv : ∀ (j : ℋ ℤ) (i : ℋ In), K.Rapid top c (v j i))
    (j : ℋ ℤ) (o : ℋ Out) :
    Tight ((Stream.tail o).slot 4) 0 (c - 500 - 10^6) (pool R v j o) :=
  Fit.hsum_zero (pool_small o) fun r hr =>
    (leg_tight (r := r) (hr.mono fun hr => (mem_to.mp hr).1) hR j (hv _ _)).congr_socket
      (hr.mono fun hr => by rw [(mem_to.mp hr).2])

/-- Calibration theorem: decoded inputs yield the programmed output.
Propagation losses still allow most of the reset's rank-one gain. -/
theorem calibration (hR : Valid R) (hv : ∀ (j : ℋ ℤ) (i : ℋ In), K.Rapid top c (v j i))
    {f : ℋ (ℤ → In → ℂ)} (hf : ∀ (j : ℋ ℤ) (i : ℋ In),
      K.Bd (-(c+gain)) ((Stream.head i).reset.read (v j i) - denominator i * f j i))
    (j : ℋ ℤ) {o : ℋ Out} (ho : Ev (o ∈ targets)) :
    Tight (sink o) 0 (c + 9*10^8) (product R v j o - R f j o • busTpl o) := by
  have ht := tail_law ho
  have hp := pool_tight hR hv j o
  suffices hz : K.Bd (-(c+9*10^8)) ((Stream.tail o).reset.read (pool R v j o) - R f j o) by
    obtain ⟨hm, he⟩ := scaled_rank ht hp.toTop (by price) hz
    have h := (Cable.passage (ho.mono mem_restore.mpr)).track
      (ht.tight hp) ht.tpl.tight hm he
    apply h.congr
    evt [ho]
    rw [tpl_eq ho]
    rfl
  have hs := pool_small o
  have he := ht.read_hsum hs (v := fun r => r.leg R j (v (j-r.lag) r.src)) fun r hr =>
    (leg_tight (hr.mono fun hr => (mem_to.mp hr).1) hR j (hv _ _)).toTop
  have hs' : K.Bd (-(c+9*10^8)) (∑ r ∈ toOut o,
      ((Stream.tail o).reset.read (r.leg R j (v (j-r.lag) r.src)) -
        r.entry R j * r.act (f (j-r.lag) r.src))) := by
    refine .hsum_zero hs fun r hr => ?_
    have h := leg_gain (hr.mono fun hr => (mem_to.mp hr).1) hR j
      (hv (j-r.lag) r.src) (hf _ _)
    exact (h.mono (by price)).congr (hr.mono fun hr => by rw [(mem_to.mp hr).2])
  apply ((he _).add hs').congr
  evt [hR.proper, ho] with hp' ho
  rw [Finset.sum_sub_distrib, sub_add_sub_cancel, hp'.expand f j o ho]
  rfl

end Fifth.Bus

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
