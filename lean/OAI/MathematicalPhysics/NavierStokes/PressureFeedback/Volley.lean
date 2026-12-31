module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Isle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Canteen
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.AnalyticInfrastructure
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds

/-!
# Layer service over dial balls

Between the motion engine and wave implementation.
A tray groups slots moved and billed at one radius;
the readiness and pricing guaranteed through that tray
need not extend to later slots.

* Take any slider setting in the `Fine` domain through this tray,
  supplying also a sufficiently near root motion.
* Get readiness through this cut (and hence through all shorter
  prefixes); the launches are those given by `choir`.
* Get the tray bill with leader `share` and prices to use in the
  canteen.
* Guarantees throughout families. A broker guarantee will come separately.

The EP and P specifications instantiate this template. They provide
the service without needing to unwrap individual single-angle
apertures.

Finally, present to the motion engine for sale:
Pricing wrapper for EP and P (Paper III). A service for the tray
plus a matching motion account suffice to get a bid. Chain bids on
nested accounts to get the quote for the whole stack. Thus each tray
only pays its own disturbance and at its own radius.
-/

open OAI.Analysis.AsymptoticField.AnalyticBall OAI.Analysis.AsymptoticField.AnalyticDisc
open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback

open Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Motor.Account

open StressInverse MovingDomain

variable [Params] [HarmonicTransfer.Return.Baseline] {d : StressInverse.ProbeBudget}
  {A : Type} [AddCommGroup A] [Module 𝓡 A] {c : Account d A}
  {S L T M : Candidate A → Stress}

private lemma Quote.add (hc : c.OK) (s : c.Quote S L) (t : c.Quote T M) :
    c.Quote (fun x => S x + T x) (fun x => L x + M x) := by
  obtain ⟨_, l⟩ := s.listed.bound
  obtain ⟨_, m⟩ := t.listed.bound
  refine ⟨⟨⟨_, fun _ hx => (l _ hx).add (m _ hx)⟩, ?_⟩,
    fun _ hx => (s.actual _ hx).add (t.actual _ hx),
    (s.coupon.add hc t.coupon).congr fun x hx => ?_⟩
  · intro X hp p h
    exact (s.listed.pulse _ hp p h).add (t.listed.pulse _ hp p h)
  · have ok := hc.climate.layout.ok.sheet
    rw [hc.office.stress_add (s.actual _ hx) (t.actual _ hx),
      hc.office.stress_add ((l _ hx).reg ok) ((m _ hx).reg ok),
      sub_add_sub_comm]

end Motor.Account

namespace NonlinearStack

open DifferentialLayer

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A layer program, with its dial domains and billing. -/
structure Volley (w : World I) (J : ℕ) (Tray : Type) where
  pack : Rack I J → DifferentialLayer.Defo w.Sym → Batch w.Sym J
  choir : Rack I J → Banner.Choir I J
  Fine : Tray → Rack I J → Prop
  share : Tray → Rack I J → DifferentialLayer.Mat3 w.Sym

namespace Volley

variable {w : World I} {J : ℕ} {Tray : Type}

def take (v : Volley w J Tray) (t : Tray) (x : Rack I J) : StressInverse.Stress :=
  w.draw (v.share t x)

/-- Candidate broker bill, through a stage of trays. -/
def leader [Fintype Tray] [LinearOrder Tray] (v : Volley w J Tray) (s : Tray)
    (x : Rack I J) : StressInverse.Stress :=
  ∑ t with t ≤ s, v.take t x

variable (v : Volley w J Tray)
    (b : Banner I J) (l : Pantry w) (terms : Terms J)

/-- Root sufficiently close to anchor. -/
structure Feed (anchor F : DifferentialLayer.Defo w.Sym) : Prop where
  pref : DifferentialLayer.DPred ((b.staff w).stack.pref 0) F
  near : l.stock.F.B (F - anchor) (-(terms.a 0))

/-- Slot launch identification. The basic solver latch holds a knob
pair fixed modulo permitted corrections; here the launch component
has **no** permitted corrections. -/
structure Launch (u : Batch w.Sym J) (a : Banner.Choir I J) (i : Slot J) : Prop where
  seed : (u.seed i).1 = w.vertical (a i)
  fixed : ∀ y, (u.back i y).1 = 0

/-- Guarantees for one tray. -/
structure Service (wallet : AnalyticGauge (Rack I J))
    (anchor : DifferentialLayer.Defo w.Sym) (t : Tray) (lo hi : Node J)
    (volume price discount : ℝ) : Prop where
  root (x F) : (v.pack x F).root = F
  loud {x} : v.Fine t x → b.Loud (v.choir x) hi volume
  ready {x F} :
    v.Fine t x → Feed b l terms anchor F →
    Ready (b.staff w).stack l.stock terms (v.pack x F) hi
  launch {x} :
    v.Fine t x → ∀ F (i : Slot J), i.succ ≤ hi →
    Launch (v.pack x F) (v.choir x) i
  item {x F} :
    v.Fine t x → Feed b l terms anchor F →
    Motor.Item (b.staff w) l
      (stress (b.staff w).stack (v.pack x F) hi - stress (b.staff w).stack (v.pack x F) lo)
      (v.share t x) price discount
  family {X F} :
    (∀ z : 𝓡, ‖z‖ < 1 → v.Fine t (X z)) →
    wallet.Plot X → (Mark.analytic w.Sym).defo.ok F →
    Family (Mark.analytic w.Sym) (b.staff w).stack l.stock (fun z => v.pack (X z) (F z)) hi
  mark {X} :
    (∀ z : 𝓡, ‖z‖ < 1 → v.Fine t (X z)) →
    wallet.Plot X → (Mark.analytic w.Sym).mat.ok (v.share t ∘ X)
  voices {X} :
    (∀ z : 𝓡, ‖z‖ < 1 → v.Fine t (X z)) →
    wallet.Plot X → ∀ i : Slot J, i.succ ≤ hi → b.DiscKnurl (fun z => v.choir (X z) i)

end Volley
end NonlinearStack

/-! ## Presenting for sale -/

namespace NonlinearStack

variable [Params]

open Motor

variable {I : Type} [Fintype I] [DecidableEq I]
variable {w : World I} {J : ℕ}

section Auxiliary
variable [HarmonicTransfer.Return.Baseline] {s : Score w J}
  {d : StressInverse.ProbeBudget} {l : Pantry w}
  {te : Terms J}

lemma Ready.reg [SolverTheory]
    {p : Batch w.Sym J} {n}
    (h : Ready s.stack l.stock te p n)
    (setup : Setup s.stack l.stock te) (c : Motor.Service d s l) (hc : d.Climate)
    {v k} (hv : Mild d v k) :
    RegularOn (w.draw (stress s.stack p n)) d.D ∧
    RegularOn (slide d v (w.draw (stress s.stack p n))) d.D := by
  let z := solve s.stack p n
  have r := setup.facts.yield h
  have loc : DifferentialLayer.MPred s.Seal (z.S 0) := fun i j => (r.region.S 0 i j).2
  rw [stress, DifferentialLayer.Stack.stress,
    setup.ell_eq, ← map_pow, algebraMap_smul, map_smul, slide_smul]
  exact ⟨.smul (.const _) ((c.loan loc (r.S_bound _)).reg hc.layout.ok.sheet),
    .smul (.const _) ((c.slid loc (r.S_bound _) hv).reg hc.layout.ok.sheet)⟩

end Auxiliary

omit [Params] in
lemma Mark.stress {A : Type} [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra 𝓡 A]
    (s : DifferentialLayer.Stack A J) (n : Node J) {z}
    (h : ((Mark.analytic A).runs J).ok z) :
    (Mark.analytic _).mat.ok (fun ζ => s.stress (z ζ) n) := by
  intro i j
  change Disc (fun ζ => (s.ell n) ^ 2 * (z ζ).S n i j)
  apply Disc.mul (Disc.const _)
  exact h.2.1 n i j

namespace Volley

variable {Tray : Type} (v : Volley w J Tray) (b : Banner I J)
variable (d : StressInverse.ProbeBudget)

/-- Solver input. -/
def bindery (x : Candidate (Rack I J)) := v.pack x.2 (motor d w x.1.v)

/-- Root stress, at the new root labels. -/
def actual (n : Node J) (x : Candidate (Rack I J)) : StressInverse.Stress :=
  w.draw (stress (b.staff w).stack (v.bindery d x) n)

/-- Root stress at the reference labels, for the invoice. -/
def posted (n : Node J) (x : Candidate (Rack I J)) : StressInverse.Stress :=
  slide d x.1.v (v.actual b d n x)

variable {d} [HarmonicTransfer.Return.Baseline]
variable (c : Account d (Rack I J))

/-- Bid on one tray. -/
structure Bid (t : Tray) (lo hi : Node J) : Prop where
  le : lo ≤ hi
  ok : c.OK
  zero : ∀ x, c.Here x → v.posted b d 0 x = 0
  reg : ∀ ⦃x n⦄, c.Here x → n ≤ hi →
    RegularOn (v.actual b d n x) d.D ∧ RegularOn (v.posted b d n x) d.D
  offer : c.Offer (fun x => v.posted b d hi x - v.posted b d lo x)
    (fun x => v.take t x.2) c.radius

variable {c v b}
section
variable {lo hi : Node J} {t : Tray}

lemma Bid.covered (h : v.Bid b c t lo hi) {x} (hx : c.Here x) :
    Covered d (d.stress (v.posted b d hi x) - d.stress (v.posted b d lo x)
      - d.stress (v.take t x.2)) c.radius := by
  rw [← h.ok.office.stress_sub (h.reg hx le_rfl).2 (h.reg hx h.le).2]
  exact h.offer.covered _ hx

namespace Service

variable {l : Pantry w} {te : Terms J} {anchor : DifferentialLayer.Defo w.Sym}
variable {vol price dis k : ℝ}

variable (h : v.Service b l te c.dial anchor t lo hi vol price dis)
variable (srv : Motor.Service d (b.staff w) l) (road : c.Road k)
variable (fine : ∀ x, c.Here x → v.Fine t x.2)
include h srv road fine

/-- Families for the solver, marked for analyticity. -/
lemma roll {X} (hp : c.Plot X) :
    Family (Mark.analytic _) (b.staff w).stack l.stock (v.bindery d ∘ X) hi := by
  have motorMark := srv.pulse (fun ζ hζ => road.calm (hp.here ζ hζ)) hp.pose.v
  exact h.family (fun ζ hζ => fine _ (hp.here ζ hζ)) hp.dial motorMark

lemma bid [SolverTheory]
    (setup : Setup (b.staff w).stack l.stock te) (lh : lo ≤ hi)
    (feed : ∀ x, c.Here x → Feed b l te anchor (motor d w x.1.v))
    (tar : tariff d * Real.exp dis ≤ c.radius / 2)
    (slip : k * d.tier.speed ^ 2 * Real.exp price ≤ c.radius / 2) :
    v.Bid b c t lo hi := by
  let stk := (b.staff w).stack
  have ready {x n} (hx : c.Here x) (le : n ≤ hi) :
      Ready stk l.stock te (v.bindery d x) n :=
    (h.ready (fine x hx) (feed x hx)).mono le
  refine ⟨lh, road.toOK, ?_, fun _ _ hx le =>
    (ready hx le).reg setup srv road.climate (road.calm hx), ?_⟩
  · intro x hx
    rw [posted, actual, setup.stress_zero (ready hx (Fin.zero_le _)), map_zero, slide_zero]
  let A := fun x => stress stk (v.bindery d x) hi - stress stk (v.bindery d x) lo
  have e : (fun x => v.posted b d hi x - v.posted b d lo x) =
      (fun x => slide d x.1.v (w.draw (A x))) := by
    funext x; dsimp [A]
    rw [map_sub, slide_sub]; rfl
  rw [e]
  refine srv.offer (A := A) (L := fun x => v.share t x.2) road
    (fun x hx => h.item (fine x hx) (feed x hx)) ?_ ?_ tar slip le_rfl
  · intro X hp
    have mark {n} (le : n ≤ hi) :
        (Mark.analytic _).mat.ok (fun ζ => stress stk (v.bindery d (X ζ)) n) :=
      Mark.stress stk 0 (setup.facts.marked (fun ζ hζ => ready (hp.here ζ hζ) le)
        ((h.roll srv road fine hp).mono le))
    exact Mark.laws_analytic.mat.sub (mark le_rfl) (mark lh)
  · intro X hp
    exact h.mark (fun ζ hζ => fine _ (hp.here ζ hζ)) hp.dial

end Service
end

/-! ## Quotes by chaining trays -/

variable [Fintype Tray] [LinearOrder Tray]

/-- Trays in a chain: cuts start from zero, each end becoming
the next start. -/
abbrev Rails (lo hi : Tray → Node J) : Prop :=
  ∀ t, (lo t = 0 ∧ ∀ r, t ≤ r) ∨ ∃ u < t, lo t = hi u ∧ ∀ r < t, r ≤ u

omit [Params] [HarmonicTransfer.Return.Baseline] in
lemma leader_first {t} (least : ∀ r, t ≤ r) (x) :
    v.leader t x = v.take t x := by
  have e : Finset.univ.filter (· ≤ t) = {t} := by
    ext r; simp [le_antisymm_iff, least]
  rw [leader, e, Finset.sum_singleton]

omit [Params] [HarmonicTransfer.Return.Baseline] in
lemma leader_next {u t} (lt : u < t) (adj : ∀ r < t, r ≤ u) (x) :
    v.leader t x = v.take t x + v.leader u x := by
  have e : Finset.univ.filter (· ≤ t) = insert t (Finset.univ.filter (· ≤ u)) := by
    ext r; simp
    exact ⟨fun e => e.eq_or_lt.imp_right (adj r),
      fun e => e.elim (·.le) (·.trans lt.le)⟩
  unfold leader
  rw [e, Finset.sum_insert (by simpa using lt)]

/-- Quote on an account within those served, up to any tray. -/
lemma Rails.quote {lo hi : Tray → Node J} (h : Rails lo hi) (hc : c.OK)
    {g : Tray → Account d (Rack I J)} (s : Tray)
    (bid : ∀ t ≤ s, v.Bid b (g t) t (lo t) (hi t))
    (within : ∀ t ≤ s, c.Within (g t)) :
    c.Quote (v.posted b d (hi s)) (fun x => v.leader s x.2) := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    have b := bid s le_rfl
    have w := within s le_rfl
    have q := b.offer.toQuote.within hc w
    rcases h s with ⟨e, m⟩ | ⟨u, lt, e, adj⟩
    · refine q.congr hc (fun x hx _ _ => ?_) (fun x _ _ _ => ?_)
      · rw [e, b.zero _ (w.here hc hx), sub_zero]
      · rw [v.leader_first m]
    · have p := ih u lt (fun t le => bid t (le.trans lt.le)) (fun t le => within t (le.trans lt.le))
      refine (q.add hc p).congr hc (fun x _ _ _ => ?_) (fun x _ _ _ => ?_)
      · rw [e, sub_add_cancel]
      · rw [v.leader_next lt adj]

lemma Rails.coupon {D : Type} [AddCommGroup D] [Module 𝓡 D]
    {lo hi : Tray → Node J} (h : Rails lo hi)
    {a : Account d D} {analytic : Prop} (ha : a.OK)
    (F : Node J → Candidate D → StressInverse.Receipt) (s : Tray)
    (base : a.Coupon analytic (F 0))
    (step : ∀ t ≤ s, a.Coupon analytic (fun x => F (hi t) x - F (lo t) x)) :
    a.Coupon analytic (F (hi s)) := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    have pre : a.Coupon analytic (F (lo s)) := by
      rcases h s with ⟨e, _⟩ | ⟨u, lt, e, _⟩
      · rwa [e]
      · rw [e]; exact ih u lt (fun t le => step t (le.trans lt.le))
    exact ((step s le_rfl).add ha pre).congr fun _ _ => sub_add_cancel _ _

end Volley
end NonlinearStack
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
