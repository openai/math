module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Airfield
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Annual
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Rectify
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Passport

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! Recovery at levels implies annual recoverability. -/
open Filter
open WireSys ArithmeticIntersections FundamentalCurve
open scoped Ac

variable [Serre.Available.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {Ω : Store.{0}} {D : ChartBook Ω} {k : PackOn D B.R.N.op}
  {J : Type} [Finite J] {I : Type} {U : UFrame I}
  (world : Suit k (T.prod J).op)
  (spot : Suit k T.unary.op)
  (fold : Hall.Fold T J)
  {L : T.Lock} (level : Suit k (L.prod J).op)
  {E : RaceFrames} (z : E.Field → J → T.Z)
  {Λ : Type} [Finite Λ] (r : Race Λ E spot.w)

omit [Serre.Available.{0}] [Finite J] [B.R.NeutralTensor] in
theorem field_escapes
    (esc : ∀ p, T.Escapes (fun i => z ⟨p,i⟩) E.cupF.f) :
    T.Escapes z E.fieldF.f := by
  intro j j' hj
  refine tendsto_def.mpr fun s hs => ?_
  exact E.pF.eventually_bind.mpr (Eventually.of_forall fun p => (esc p j j' hj) hs)

omit [Serre.Available.{0}] in
private theorem tight [T.ProductLaws]
    {ε : ℝ} (he : 0 < ε) (f : Shelf world.w) :
    ∀ᶠ l : LieQuotient T.K in atTop, ∀ (L : T.Lock), L.H ≤ l.kernel →
      ∀ (level : Suit k (L.prod J).op) (a : level.Stair world (L.prodSub J).incl.op),
        ∃ f', (len world.w.C).rk (f - a.gate.send f') ≤ ε := by
  obtain ⟨t,x,hx⟩ := world.amp_full (world.slot.graph (world.slot.atUnit f))
  obtain ⟨l₀,h⟩ := tighten x he
  filter_upwards [eventually_ge_atTop l₀] with l hl L hL level a
  obtain ⟨u,hu⟩ := h L (hL.trans (LieQuotient.le_iff.mp hl))
  obtain ⟨f',hf⟩ := a.relay.approx f t (q := world.m.cut x) hx (level.m.cut u)
  refine ⟨f',hf.trans ?_⟩
  change dist (world.m.cut ((L.prodSub J).incl.op (level.m.read (level.m.cut u))))
    (world.m.cut x) ≤ ε
  rw [level.m.read_cut, world.m.cut.dist_app]
  exact hu.le

variable [B.Valid] [T.Valid] [T.ProductLaws]
  [Retrolaw.LawAPI] [HasWireExtensions.{0}] [Reamp.{0}] [Stock.StepLaw]

private theorem accessible (esc : ∀ p, T.Escapes (fun i => z ⟨p,i⟩) E.cupF.f) (w : Suit k (T.prod J).op) :
    Accessible (flight spot fold level z) := by
  intro p
  have e : (fun i => flight spot fold level z ⟨p,i⟩) =
      flight spot fold level (fun i => z ⟨p,i⟩) := by unfold flight; rfl
  rw [e]
  exact (flight_moves w spot fold level (esc p)).2

theorem closely (esc : ∀ p, T.Escapes (fun i => z ⟨p,i⟩) E.cupF.f)
    (recov : ∀ l : LieQuotient T.K,
      ∃ (L : T.Lock) (level : Suit k (L.prod J).op),
        L.H ≤ l.kernel ∧ r.Recovery (flight spot fold level z))
    {j : WireSquare world.m.wire (spot.m.diagonal E.fieldF)}
    (w : Retrolaw.PlacesV world.m spot.m z j)
    {q : Session E.fieldF spot.w spot.scale}
    (p : Plaza world spot q j) :
    Race.Recoverable (y := spot.slot) (q := q) r p.gate := by
  intro f ε he
  obtain ⟨l,h⟩ := (eventually_all.mpr fun i => tight world he (f i)).exists
  obtain ⟨L,lvl,hL,recover⟩ := recov l
  obtain ⟨a⟩ := lvl.stair world (L.prodSub J).incl.op
  choose g hg using fun i => h i L hL lvl a
  obtain ⟨b⟩ := land fold w p a
  exact Race.nearby_level (y := spot.slot) (q := q) r p.gate a.gate _ b
    (accessible spot fold lvl z esc world) recover f ε g hg

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
