module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Dispatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Chips
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMarginSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

/-!
# Assembly theorem for the clear solver

Localize the input at subpower scale. As we need only error in values
on the target wedge, we can restrict the partition to centers in the
target. Make family-wide choices (including routing, clocks and
step solvers), then use internal answers at all localized inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path

set_option autoImplicit false

noncomputable section
open scoped EvRW Price Tactic.Generic
open I
open Ep (K)

section
open scoped Dominance
variable [Epoch] {q : Ticket}

/-- Ticket parameter guarantees; if tight, the incidence hypothesis. -/
theorem Request.spec {j : Job} {γ : ℋ ℝ} {mark : Bool} {t : ℝ} {f : ℋ j.Pair}
    (h : Request j γ mark t f) :
    0 ≤ t ∧
    (mark = true → t = 1.04 ∧ Ev (γ = 0)) ∧
    (mark = false ∧ j = .nominal ∧ t < 2.06 →
      Ev (γ = 0) ∧ ∀ i, Ep.NoEntry t (fun x => f x i)) := by
  rcases h with ⟨rough, rfl, rfl⟩ | ⟨rfl, h⟩
  · refine ⟨le_rfl, nofun, ?_⟩
    rintro ⟨_, rfl, _⟩
    contradiction
  rcases h with ⟨rfl, rfl⟩ | ⟨he, rfl, rfl⟩ | ⟨he, rfl, ht, quiet⟩
  · exact ⟨by norm_num, nofun, fun h => (lt_irrefl _ h.2.2).elim⟩
  · exact ⟨by norm_num, fun _ => ⟨rfl, he⟩, fun h => Bool.noConfusion h.1⟩
  · exact ⟨(le_trans (by norm_num) ht.1), nofun, fun _ => ⟨he, quiet⟩⟩

/-- One clearance margin for the family of sources. -/
theorem clearance {f : ℋ (ℤ → q.Field)}
    (h : ∀ (i : ℋ ℤ) (p : ℋ (X 4)), Ev (p ∈ tsupport (f i)) → Ep.Clear p) :
    ∃ δ : ℋ ℝ, Margin δ ∧ Cv δ 0 ∧
      Ev (∀ i p, p ∈ tsupport (f i) → Ep.avoids Ep.haze δ p) := by
  refine Margin.saturate_ev
    (P := fun δ => ∀ i p, p ∈ tsupport (f i) → Ep.avoids Ep.haze δ p)
    fun x _ lo => Ev.forall_iff.mpr fun i =>
    Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => ?_
  obtain ⟨δ, hδ, hLo, ha⟩ := h i p hp
  have hle : Ev (x ≤ δ) := by dominance only [lo, hδ, hLo]
  evt [ha, hle]
  exact fun _ hy => hle.trans (ha _ hy)

private def part [Cur] (q : Ticket) (f : q.Field) (a : X 4 → ℝ) (y : X 4) :
    q.k.Field := fun x i => Complex.ofReal ((q.W (y 0))⁻¹ * (a x * f x i))

private def centers [Cur] (q : Ticket) (f : q.Field) :=
  tsupport f ∩ Ep.wedge 25

private def chips [Cur] (s : Stage q) (f : q.Field) :=
  Chips.make (centers q f) (s.h.c.d ^ 3) length

/-- Internal solve for one source. Uses only centers in wedge 25. -/
private def solve [Cur] (s : Stage q) (f : q.Field) : q.Out :=
  let g := chips s f
  ∑ i ∈ g.keys, s.dispatch (g.ctr i) (part q f (g.cut i) (g.ctr i))

/-- Admissibility conditions on a source with the fixed clearance. -/
structure Batch (s : Stage q) (w : Slot) (f : ℋ q.Field) : Prop extends
    Ready q.j q.γ q.x q.c q.mark q.t w.o w.a f where
  avoids : Ev (∀ p ∈ tsupport f, Ep.avoids Ep.haze s.δ p)
  delay : Ev (w.τ = s.h.c.d)

variable {s : Stage q} {w : Slot} {f : ℋ q.Field}

section Chip
open scoped ContDiff

/-- A chip of this source (patch center and cutoff). -/
structure Bit (s : Stage q) (w : Slot) (f : ℋ q.Field) (y : ℋ (X 4))
    (a : ℋ (X 4 → ℝ)) : Prop extends Batch s w f where
  center : Ev (y ∈ centers q f)
  cut : Ev (ContDiff ℝ ∞ a)
  supp : Ev (tsupport a ⊆ Metric.closedBall y (s.h.c.d^3))
  cheap : (View.all K (X 4)).Band 0 0 0 a

theorem cash_part [Cur] (q : Ticket) (f : q.Field) (a : X 4 → ℝ) (y : X 4) :
    cash (q.rateAt y) (part q f a y) = fun x => a x • f x := by
  ext x i
  simp [cash, part, Ticket.rateAt, (q.Wpos (y 0)).ne']

theorem tsupport_part [Cur] (q : Ticket) (f : q.Field) (a : X 4 → ℝ) (y : X 4) :
    tsupport (part q f a y) ⊆ tsupport f ∩ tsupport a :=
  Set.subset_inter
    (closure_mono fun _ hx he => hx (by ext; simp [part, he]))
    (closure_mono fun _ hx he => hx (by ext; simp [part, he]))

namespace Bit
variable {y : ℋ (X 4)} {a : ℋ (X 4 → ℝ)}

def embed (q : Ticket) : (Twin.Idx q.k.Idx → ℝ) →L[ℝ] Twin.Idx q.k.Idx → ℂ :=
  .pi fun i => Complex.ofRealCLM.comp (.proj i)

open Gauge

theorem cost (h : Bit s w f y a) :
    (View.all K (X 4)).Band q.n q.x q.c (part q f a y) := by
  have hg := h.band.smul_left h.cheap.of_slow
  refine ((hg.scale_supported (q.W (y 0))⁻¹ (c := 0) ?_).map (embed q)).grow (by simp)
  intro x _ hs
  refine ⟨trivial, ?_⟩
  have shift := q.shift (x := x 0) (y := y 0) (by
    evt [hs, h.supp] with hs ha
    have hd : dist x y ≤ _ := ha (tsupport_smul_subset_left _ _ hs)
    price! only [hd, d_range s.h.c, dist_le_pi_dist x y 0])
  change K.g.Dom (_ * q.W (x 0)) (1 * K.val ^ (0:ℝ))
  dominance only [shift]

theorem entry (h : Bit s w f y a) (tight : q.Tight)
    (i : Twin.Idx q.k.Idx) (p : ℋ (X 4)) (hp : Ep.ClearIn p)
    (φ : ℋ (X 4 → ℝ)) (he : Ep.EntryWave q.t p φ) :
    WTest.Quiet p φ (fun x => part q f a y x i) := by
  obtain ⟨hγ, quiet⟩ := h.request.spec.2.2 tight
  have hs : (WTest.spot p).Sub (View.all ..) := fun _ _ => ⟨trivial, Dom.refl⟩
  have ha : WTest.Amp p a := ⟨0, (h.cheap.restrict hs).of_slow⟩
  apply ((quiet i p hp φ he).ofReal_mul ha).congr
  apply View.Null.zero.congr
  evt [hγ]
  ext x
  simp [part, Ticket.W, hγ, mul_comm]

def mail (h : Bit s w f y a) : Mail s w where
  y := y
  f := part q f a y
  center := by
    unfold Center
    evt [h.center, h.avoids] with hc hv
    exact ⟨hc.2, hv _ hc.1⟩
  window := by
    evt [h.center, h.timed.window] with hc hw
    exact hw hc.1
  past := by
    refine Ev.imp_iff.mpr fun hj => ?_
    evt [h.center, h.timed.past (Ev.const_iff.mp hj)] with hc hp
    exact ⟨hp hc.1, fun _ hx => image_eq_zero_of_notMem_tsupport fun he =>
      hx.not_ge (hp (tsupport_part _ _ _ _ he).1)⟩
  delay := h.delay
  support := by
    evt [h.supp] with ha
    exact fun _ hp => ha (tsupport_part q f a y (subset_closure hp)).2
  real := by
    evt []
    ext
    simp [part]
  smooth := by
    evt [h.cut, h.smooth] with ha hf
    have hu : ContDiff ℝ ∞ (part q f a y) :=
      (embed q).contDiff.comp ((contDiff_const (c := (q.W (y 0))⁻¹)).smul (ha.smul hf))
    exact fun _ _ => hu.contDiffAt
  band := h.cost
  clear p hp := h.clear p (hp.mono fun hp => (tsupport_part _ _ _ _ hp).1)
  test := h.entry

theorem paid [Ladder] (h : Bit s w f y a) (label : CanLabel) (quiet : Incidence) :
    Paid q w (8*q.inc) (fun x => a x • f x) (s.dispatch y (part q f a y)) :=
  (h.mail.dispatch label quiet).congr (Ev.all (cash_part ..))

end Bit
end Chip

namespace Batch
variable (h : Batch s w f)
include h

theorem diam (g : Ep.Wedges) :
    Ev (∀ x ∈ centers q f, ∀ y ∈ centers q f, dist x y ≤ length) := by
  obtain ⟨_, geo⟩ := g.geom
  evt [geo, h.timed.window, window_size 0] with geo hw hl
  have ha := Ep.levN 25
  have tail (x : X 4) (hx : x ∈ Ep.wedge 25) : ‖X.tail x‖ ≤ 0.3 :=
    (norm_le_len _).trans ((geo.work _ ha).small ((geo.level _ ha).subset hx))
  intro x hx y hy
  rw [dist_eq_norm, ← X.cons_tail (x-y), X.norm_cons, X.tail_sub, Pi.sub_apply]
  have hx' : |x 0 - w.o| ≤ 0.3*length := hw hx.1
  have hy' : |y 0 - w.o| ≤ 0.3*length := hw hy.1
  refine max_le (by price! only [hx', hy', hl]) ((norm_sub_le ..).trans ?_)
  price only [tail x hx.2, tail y hy.2, hl]

theorem chip (g : Ep.Wedges) :
    Ev ((chips s f).Valid (centers q f) (s.h.c.d^3)) ∧
      K.Bd 0 ((chips s f).keys.card : ℋ ℝ) ∧
      ∀ i : ℋ ℕ, Ev (i ∈ (chips s f).keys) →
        Bit s w f ((chips s f).ctr i) ((chips s f).cut i) := by
  have h0 : Ev (0 ≤ length) := (window_size 0).mono fun h => by price
  have hw : K.Bd 0 length := by simpa [length] using (K.log_mag.pow 100).bd
  have hd := s.delay.1.mono fun h => pow_pos h.1 3
  have lo : K.Lo (-0) (s.h.c.d^3) := by dominance only [s.delay.2]
  obtain ⟨hv, hc, cheap⟩ := Chips.make_scale hd lo hw h0 (h.diam g)
  refine ⟨hv, hc.mono (by simp), fun i hi => ?_⟩
  have v := hv.and hi
  exact ⟨h, v.mono (fun v => v.1.mem _ v.2), v.mono (fun v => v.1.smooth _ v.2),
    v.mono (fun v => v.1.supp _ v.2), cheap i⟩

theorem answer [Ladder] (g : Ep.Wedges) (label : CanLabel) (quiet : Incidence) :
    Answer q.j q.γ q.C q.cap (q.c+q.fee) q.mark q.t q.N w.o w.a f
      (solve s f).1 (solve s f).2.1 (solve s f).2.2 := by
  have ht : Margin w.τ := by evrw [h.delay]; exact s.delay
  obtain ⟨hv, hc, bit⟩ := h.chip g
  have hp : Paid q w q.fee (∑ i ∈ (chips s f).keys, fun x => (chips s f).cut i x • f x)
      (solve s f) :=
    (Paid.sum hc (fun _ hi => (bit _ hi).paid label quiet)).grow (by price only [q.incPos])
  refine (hp.diff ?_).answer ht
  intro x hx
  apply Gauge.Dom.zero.congr
  change Ev (x ∈ Ep.wedge 25) at hx
  evt [hx, hv]
  rw [Pi.sub_apply, Finset.sum_apply, ← Finset.sum_smul]
  by_cases hs : f x = 0
  · simp [hs]
  · rw [hv.sum x ⟨subset_closure hs, hx⟩, one_smul, sub_self]

end Batch

end

/-- Collect input-independent choices *after* fixing clearance δ. -/
private theorem setup : Usually (Routing →
    ∀ (q : Ticket), Drop.Sound q.C → ∀ δ : ℋ ℝ, Margin δ →
    ∃ s : Stage q, Ev (s.δ = δ)) := by
  generic e =>
    have : Ladder := demand% ladder
    intro r q snd δ hδ
    obtain ⟨a, ha, hdrop⟩ := snd.drop
    obtain ⟨n, hn⟩ := exists_nat_gt ((q.long - q.tiny)/spillGain)
    obtain ⟨hx, hxt, hp, hpx⟩ := q.level
    have top : R.base ≤ q.top := by price -lex only [hx, hxt, hp, hpx]
    obtain ⟨h, hg, hm, hra, hspill⟩ := r δ a hδ ha q.top n
    obtain ⟨d, hd⟩ := hdrop h.r hm hra
    obtain ⟨B, hb, k, hk⟩ := (demand% Run.run) R q.k h.c q.C q.top hg.good snd.good top
    obtain ⟨l, hl⟩ := (demand% Launch.launch) R q.k h.c hg.good q.C B q.n q.x q.c Ep.p q.top
      hx hxt hp hpx hb
    have spills : q.long ≤ q.tiny + spillGain * h.spills := by
      have hlt := (div_lt_iff₀' Run.spill_pos).mp
        (hn.trans_le (show (n : ℝ) ≤ h.spills from Nat.cast_le.mpr hspill))
      price -lex only [hlt]
    exact ⟨⟨δ, h, B, l, k, d, snd.good, hg, hm, spills, hb, hl, hk, hd⟩, Ev.all rfl⟩

public theorem service : Usually (Routing → CanLabel → Incidence →
    ∀ (j : Job) (γ : ℋ ℝ) (C : ℋ (Coupler j.shape)),
      j.Rate γ 1 → Drop.Sound C → ClearService j γ C) := by
  generic e =>
    have : Ladder := demand% ladder
    have g := demand% Ep.wedges
    intro route label quiet j γ C rate snd x fee c bottom toll mark t N o a f read
    obtain ⟨sign, marked, _⟩ := (read 0).request.spec
    let q : Ticket := ⟨j, γ, C, x, c, fee, mark, t, N, bottom, toll, rate, sign, marked⟩
    obtain ⟨δ, hδ, _, hclear⟩ := clearance (q := q) (f := f) (fun i => (read i).clear)
    obtain ⟨s, hs⟩ := (demand% setup) route q snd δ hδ
    evrw [← hs] at hclear
    refine ⟨fun i => (solve s (f i)).1, fun i => (solve s (f i)).2.1,
      fun i => (solve s (f i)).2.2, fun i => ?_⟩
    let w : Slot := ⟨o i, a i, s.h.c.d⟩
    have hbatch : Batch s w (f i) := ⟨read i, hclear.mono (fun h => h i), Ev.all rfl⟩
    exact hbatch.answer g label quiet

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path
