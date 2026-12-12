module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.BoundedDetector
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Estimates
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Maxima
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.PeriodLowerBound

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# A common cost bound for a family of detectors
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport HodgeMetric GrowthBounds Period
open OAI.NumberTheory.Transcendence.Groups (FI)

variable {i : FI} (X : AffineSystem i)
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι] {B : BoundaryPair E ι}

variable {n : ℕ → FI} {W : ∀ m, PeriodVariation B (n m)}

private lemma bothShift (h : ShiftPrices (n := n) W) (x y : B.U.Mark) e :
    BoundExists fun t => ∀ m, WithinBound ⟨m,.two⟩ ((W m).shift x y e) t := by
  start_ticket; intro m
  apply WithinBound.unit ((h x y e).pay m)
  change WithinBound _ ((W m).shift x y e)⁻¹.val _
  rw [← ArithmeticSystem.shift_symm]
  exact (h _ _ _).pay m

private lemma loopPrices (h : ShiftPrices (n := n) W) (G : VariationBase B) :
    BoundExists fun t => ∀ m, ∀ l ∈ G.loops, WithinBound ⟨m,.two⟩ ((W m).betti G.cp G.cp l) t := by
  have j (l : G.loops) : BoundExists fun t => ∀ m, WithinBound ⟨m,.two⟩ ((W m).betti G.cp G.cp l) t :=
    bothShift h _ _ _
  exact ⟨.gather _, fun m l hl =>
    WithinBound.gather (fun l => (j l).bill) ⟨l,hl⟩ ((j _).pay m)⟩

private def BoundedBy (t : GrowthTerm) : List GrowthTerm → Prop
  | [] => True
  | u::s => u.eval ≤ t.eval ∧ BoundedBy t s

private lemma cap (s : List GrowthTerm) : ∃ t, BoundedBy t s := by
  classical
  obtain ⟨t,h⟩ := GrowthTerm.cap (fun u : {u // u ∈ s} => u.val)
  use t
  induction s with
  | nil => trivial
  | cons u s ih =>
    exact ⟨h ⟨u,by simp⟩,ih fun v => h ⟨_,List.mem_cons_of_mem _ v.prop⟩⟩

variable [Tangent.Current]

lemma archive [DecidableEq ι] [HodgeMetric.Rules]
    [Nonempty X.n] (hx : X.Good) (j : Pass X.H B.D) (G : VariationBase B) (u t : ι) {b : NearbyMark B}
    {c : ∀ m, BoundaryVariation b (W m)} (p : ∀ m, ((c m).panel.pull j).Map X.V)
    (cp : G.center none = 1)
    (one : ∀ x, B.face.coord (j.pt x) u = 1)
    (hf : ∀ m, HodgeTest m G u t (p m)) (econ : UniformCost (n := n) W) {pb : GrowthTerm}
    (ph : ∀ m, WithinBound ⟨m,.two⟩ ((p m).β,(p m).dR) pb) :
    BoundExists fun a => ∀ m, BoundedDetector X j G u t m (a.eval m) (p m) := by
  have hon : UniformPeriod G c :=
    ⟨fun m => (hf m).good, fun m => (hf m).gen, econ.shift, econ.prices, econ.upper,
      audit p (fun m => (hf m).epi) econ.prices ph⟩
  have win : Window (region X j) := window hx j
  obtain ⟨loop,hl⟩ := loopPrices econ.shift G
  obtain ⟨co,hc⟩ := finite_program_depth X hx (fun i => j.ψ (B.face.X i))
  obtain ⟨bb,hb⟩ := bulk_bound hx j
  obtain ⟨pr,hpr⟩ := econ.prices
  obtain ⟨q,hq⟩ := econ.gauges
  obtain ⟨k,hk⟩ := hon.cuspEstimate win q
  obtain ⟨l,hl0⟩ := hon.precise win 0
  obtain ⟨r,hr⟩ := (root_reach X hx).convert pb
  obtain ⟨s,hs⟩ := programBounds_of X hx j pr
  obtain ⟨g,hg⟩ := programBounds_of X hx j q
  obtain ⟨d,LP,LL,LC,LB,LPr,LQ,LK,LL0,LR,LS,LG,_⟩ :=
    cap [pb,loop,.const co,.const bb,pr,q,k,.const l,r,s,g]
  use d
  intro m
  have p' := (hpr m).widen (s:=d) (LPr m)
  refine
    { cp := cp
      one := one
      finds := hf m
      rank := p'.fst
      weight := p'.snd.fst
      ell := p'.snd.snd.fst
      betti := (ph m).fst.widen (s:=d) (LP m)
      loops := fun z hz => (hl m z hz).widen (s:=d) (LL m)
      deRham := fun i j => mono_stage (LR m) (hr ((ph m).snd.entry i j))
      form := fun i a b =>
        ProgramBounds.up _ (hs (((hpr m).snd.snd.snd.snd.ap i).entry a b)) (LS m)
      pol := fun a b => ProgramBounds.up _ (hs ((hpr m).snd.snd.snd.fst.entry a b)) (LS m)
      coords := fun i => mono_stage (by simpa [GrowthTerm.eval] using LC m) (hc i)
      bulk := ⟨bb,by simpa [GrowthTerm.eval] using LB m,hb⟩
      cuspEstimate := ⟨_,LK m,_,LQ m,hk m,?_⟩
      precise := by rintro rfl; exact ⟨l,by simpa [GrowthTerm.eval] using LL0 0,hl0⟩ }
  intro y
  obtain ⟨A,e,ha,hu,hp⟩ := hq m (B.base.pt (B.D.loc y))
  exact ⟨A,e,ha,hu,hp.fst,
    fun a b => ProgramBounds.up _ (hg (hp.fst.entry a b)) (LG m),
    fun i => (hp.snd.ap i).natAbs.le.trans (LQ m)⟩
