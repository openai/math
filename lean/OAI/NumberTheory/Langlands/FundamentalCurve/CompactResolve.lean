module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ArcBeam.Beam
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Scope.ScopeRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactPage
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactArc
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.BeamArc
import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.PageArc
import OAI.NumberTheory.Langlands.FundamentalCurve.PageSlope
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ScopeBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.Obs.Exchange
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Compact arcs: conclusion from a local comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

theorem WinRead.Calendar.scope {C : Ac} [Tensor C] {S : WireSys C} {Ω : Type}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {p : Ω → ℝ → WinRead S} {H r}
    (c : WinRead.Calendar p H r) {μ : MeasureTheory.Measure Ω} :
    WinRead.Scope μ p :=
  .of_fixed c.lines
    (fun z _ t => (c.continuous_val t).comp (f := fun d => (z,d,(fun _ => id),id)) (by fun_prop))
    (fun d _ t => ((c.continuous_val t).comp (f := fun z => (z,d,(fun _ => id),id))
      (by fun_prop)).measurable)

namespace Tower.Level.IsTape

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open _root_.MeasureTheory
open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable {v : Option Nat.Primes} {d : L.CompactPt → ℝ}
variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable [HaveCompactRead]

/-- Specialization in a window of pointwise duration d. -/
@[instance_reducible]
def receive (L : T.Level) (v) (d : L.CompactPt → ℝ) (e : (B.compact v).Eval) :=
  L.evalRead v e (d (L.compactPt v e))

structure Display (v) (w) (d) where
  beam : ArcBeam L.unary (hl.wire w) (L.compactLaw v) (B.compact v).law
    (L.compactPt v) t.mult w d (receive L v d)
  lands {c} (hc : Arc.Earlier c d) {a} (ha : hl.Candidate v c a) {X} (x : L.unary.pred X) :
    beam.Lands (a.jet w x) c x
  prime {p} (hp : p ∈ t.uses) (hv : some p = v) {u : NNReal} (hu : u ≤ w)
      (hd : d = fun _ => (w : ℝ) - u) (X) :
    beam.Realizes (L.unary.map (X ◁ₐ hl.rad p u w) ⊤) d ⊥

def Displayable (v : Option Nat.Primes) : Prop :=
  ∀ ⦃w d⦄, Arc.EndDate (L.compactLaw v) w d → Nonempty (hl.Display v w d)

omit [B.R.NeutralTensor] [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveCompactRead] in
include hl in
private theorem fresh (v v' : Option Nat.Primes) :
    ∃ q ∈ t.uses, some q ≠ v ∧ some q ≠ v' := by
  obtain ⟨q,hq,h⟩ := (infinite_of_isSparse_compl hl.tape.sparse).exists_notMem_finset
    (v.toFinset ∪ v'.toFinset)
  simp only [Finset.mem_union, Option.mem_toFinset, Option.mem_def, not_or] at h
  exact ⟨q,hq,Ne.symm h.1,Ne.symm h.2⟩

variable [HaveCanSpec] {hl}

private theorem Display.realizes (s : hl.Display v w d) {a}
    (ha : hl.Candidate v d a) (x : L.unary.pred X) :
    s.beam.Realizes (a.jet w x) d x := by
  have hw := s.beam.date.fits
  refine ⟨s.beam.date.self, s.lands s.beam.date.self ha x, ?_⟩
  rw [ha.holds.rank hw, Ledger.Page.den, L.unary.rk_lcyl, ha.holds.rk_K hw]
  exact congrArg (_ + ·) (mul_comm _ _)

private theorem Display.realizesDen (s : hl.Display v w d) {a}
    (ha : hl.Candidate v d a) (X) :
    s.beam.Realizes (a.den w X) d ⊥ := by
  rw [← ha.holds.bot s.beam.date.fits]
  exact s.realizes ha _

omit [WindowCore] [HaveCompactRead] [HaveCanSpec] in
private theorem K_unique {C : Ac} [Tensor C] {S : WireSys C} {Y : C}
    {x y : S.pred Y}
    (h : ∀ X, S.ten.lcyl X x = S.ten.lcyl X y) :
    x = y := by
  have e := S.dist_lcyl (tUnit C) x y
  rw [h, dist_self, S.mass_unit] at e
  exact dist_eq_zero.mp (by simpa using e.symm)

structure Resolves {hl : L.IsTape l} (v : Option Nat.Primes)
    (j : (L.CompactPt → ℝ) → hl.ledger.Page) : Prop where
  display : hl.Displayable v
  candidate {w : NNReal} {d : L.CompactPt → ℝ} : Arc.EndDate (L.compactLaw v) w d → hl.Candidate v d (j d)

namespace Resolves

variable {j : (L.CompactPt → ℝ) → hl.ledger.Page} (h : Resolves v j)
include h

private theorem shows (hd : Arc.EndDate (L.compactLaw v) w d) :
    (Ledger.arc j).Shows (L.compactLaw v) w d (fun x => x.read) := by
  refine Arc.shows_of_beam (ν := (B.compact v).law) (addr := L.compactPt v)
    L.compactCalendar.scope hd ?_
  intro b hb
  obtain ⟨s⟩ := h.display (hd.earlier hb)
  refine ⟨_, s.beam, ⟨?_, ?_⟩, Eventually.of_forall fun e => ?_⟩
  · exact fun hc => Ledger.packet j (hd.earlier (hc.trans hb))
      (h.candidate (hd.earlier (hc.trans hb))).holds
  · exact fun hc _ x => s.lands hc (h.candidate (hd.earlier (hc.trans hb))) x
  · intro _ _ _ t x a
    exact (L.evalRead_same v e _ t x a).symm

private theorem kernel {f : Profile L.K} (hf : f.mass ≤ w)
    {x : L.CompactPt} (hx : x.label = v) :
    x.residue (hl.kernel w f) = (Ledger.arc j).kernel w (f.fiber x) := by
  subst v
  obtain ⟨s⟩ := h.display (x.endDate hf)
  apply K_unique
  exact fun X => (s.realizesDen (hl.candidate_fromPt x f) X).unique
    (s.realizesDen (h.candidate (x.endDate hf)) X)

private theorem jet {f : Profile L.K} (hf : f.mass ≤ w)
    {x : L.CompactPt} (hx : x.label = v) (b : L.unary.pred X) :
    x.residue (hl.jet w f b) = (Ledger.arc j).wCut w (f.fiber x) b := by
  subst v
  obtain ⟨s⟩ := h.display (x.endDate hf)
  exact (s.realizes (hl.candidate_fromPt x f) b).unique
    (s.realizes (h.candidate (x.endDate hf)) b)

private theorem grade {g f : Profile L.K} (hg : g ≤ f) (hf : f.mass ≤ w)
    {x : L.CompactPt} (hx : x.label = v) (b : L.unary.pred X) :
    x.residue (hl.jet w f b ⊓ L.unary.ten.lcyl X (hl.kernel w g)) =
      (Ledger.arc j).gCut w (g.fiber x) (f.fiber x) b := by
  subst v
  have hw := (Profile.mass_le_mass hg).trans hf
  have hd := x.endDate hf
  have hg' : Arc.Earlier (g.fiber x) (f.fiber x) :=
    ⟨(x.endDate hw).nonneg, (x.endDate hw).measurable, Profile.fiber_mono x hg⟩
  have t := L.compactCalendar.tangent x
  rw [Arc.gCut, Arc.den, ← h.jet hf rfl, ← h.kernel hw rfl, ← t.lcyl]
  have e := t.obs.exchange (aid _) (hl.jet w f b) (L.unary.ten.lcyl X (hl.kernel w g))
  simp at e
  apply e.mpr
  change x.residue ((hl.page f).jet _ _ ⊔ (hl.page g).den _ _) =
    x.residue (hl.jet w f b) ⊔ x.residue (L.unary.ten.lcyl X (hl.kernel w g))
  rw [t.lcyl, h.kernel hw rfl, h.jet hf rfl, hl.page_restrict hg hf]
  exact (h.jet hw rfl b).trans ((h.shows hd).restrict hg' hd.self _).symm

private theorem prime_range {p} (hp : p ∈ t.uses) (hv : some p = v)
    (hu : w ≤ u) (X) :
    L.unary.map (X ◁ₐ hl.rad p w u) ⊤ = (Ledger.arc j).den u (fun _ => (u:ℝ) - w) X := by
  have hd : Arc.EndDate (L.compactLaw v) u (fun _ => (u:ℝ) - w) :=
    ⟨fun _ => sub_nonneg.mpr hu, measurable_const, integrable_const _, by simp⟩
  obtain ⟨s⟩ := h.display hd
  exact (s.prime hp hv hu rfl X).unique (s.realizesDen (h.candidate hd) X)

private theorem transport (hd : Arc.EndDate (L.compactLaw v) w d)
    (hu : w ≤ u) {q} (hq : q ∈ t.uses) (hv : some q ≠ v) :
    (Ledger.arc j).Transport (hl.rad q w u) d :=
  Ledger.transport j (h.candidate hd).holds ((h.candidate hd).travels hq hv) hd.fits hu

private theorem shifts {p} (hp : p ∈ t.uses) (hv : some p = v)
    {q} (hq : q ∈ t.uses) (hne : some q ≠ v) :
    (Ledger.arc j).Shifts (L.compactLaw v) (hl.rad p) (hl.rad q) where
  shows hd := ⟨_, h.shows hd⟩
  carry hd hu _ b := (h.candidate hd).holds.carry hd.fits hu hp b
  range hu X := h.prime_range hp hv hu X
  comp a b := hl.tape.radT_trans hp (by positivity) a b
  transport hd hu := h.transport hd hu hq hne
  comm a b e := hl.tape.radT_comm hp hq (by positivity) a b e.symm

private theorem laws [OptimizationAPI] : hl.ArcLaws v (Ledger.arc j) where
  mult := rfl
  shows := h.shows
  kernel := h.kernel
  jet hf _ hx := h.jet hf hx
  grade hg hf _ hx := h.grade hg hf hx
  constant_kernel hd := ((h.candidate hd).clear hd.fits).1
  constant_wCut hd _ := ((h.candidate hd).clear hd.fits).2
  clear hd _ _ hb := (h.candidate hd).holds.jet_clear hd.fits hb
  transport := h.transport
  prime_kernel hp hv w u hu := by
    apply K_unique
    intro X
    rw [TensorPP.lcyl_map, TensorPP.lcyl_top]
    exact (h.prime_range hp hv hu X).symm
  prime_carry hp _ _ _ _ hd hu _ b := (h.candidate hd).holds.carry hd.fits hu hp b
  shift hp hv _ hE _ _ hs ha _ _ hw hu := by
    obtain ⟨q,hq,hne,_⟩ := fresh hl v v
    exact (h.shifts hp hv hq hne).shift hE hs ha hw hu
  sections_le hd _ b := (h.candidate hd).holds.sections_le hd.fits b
  generated hd _ _ _ _ hk hw := (h.candidate hd).holds.generated_eq hd.fits hk hw
  exhaust hd _ _ hb := (h.candidate hd).holds.exhaust (hl.below hb)
  packet_inside v' e s _ _ hd _ hf he _ b := by
    obtain ⟨q,hq,hv,hv'⟩ := fresh hl v v'
    have t : WinRead.Tangent (L.evalRead v' e) L.constants (L.compactPt v' e).residue :=
      L.evalRead_tangent v' e
    have c := h.candidate hd
    exact Ledger.Page.cross (t.good s) c.holds (hl.holds_page _)
      (c.clear.renders c.holds (t.lights s)) (hl.renders_eval e s _)
      (c.clear.travels (c.travels hq hv) (t.lights s))
      (hl.travels_eval e s _ hq hv') he hd.fits hf b

end Resolves

theorem resolve [OptimizationAPI] [TowerCompletionAPI] [LevelCoverAPI]
    (h : hl.Displayable v) : hl.ArcLaws v (hl.arc v) := by
  have : Nonempty hl.ledger.Page := ⟨hl.page 0⟩
  let j := fun d => Classical.epsilon (hl.Candidate v d)
  have r : Resolves v j := ⟨h, fun hd =>
    Classical.epsilon_spec (hl.exists_candidate hd)⟩
  exact hl.arc_spec v ⟨_, r.laws⟩

end Tower.Level.IsTape
end OAI.NumberTheory.Langlands.FundamentalCurve
