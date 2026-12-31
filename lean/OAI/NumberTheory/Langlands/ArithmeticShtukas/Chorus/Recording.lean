module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Playback
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockDuo
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.WarmEcho

/-!
# Residual recording theorem

A change of method in pulse:direct. We directly realize raw generic cuts
for the two-axis disk system, residually and exactly (a countable set
of operations on cuts at a time).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands
open FundamentalCurve WireSys Cyc Recording
open Filter Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
variable {L : T.Lock} {d : Donor T.K}

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {V : TFun B.R.N (FB C)}
variable [RankQuotients.{0}] [T.SecantLaws]

theorem Chorus.recording [(V.seq (genT C)).wireSys.Attained]
    {s : Still T.D.sub.sys V} {f : Cantata d V}
    (hf : Chorus d s f) (h : d.good ≤ L.H) :
    ∃ r : Recording L (V.seq (genT C)).wireSys d.p, r.Plays s f := by
  let S := s.comp L.unarySub.incl
  let W z := (f.view z).comp (window h)
  have hpos : 0 < d.F.1.toAdd := d.time.symm ▸ d.P_pos
  have hz : Tendsto (fun k : ℤ => (d.F ^ k).1.toAdd) atTop atTop := by
    simpa using tendsto_intCast_atTop_atTop.atTop_mul_const hpos
  have hs k {X} (x : L.unary.pred X) :
      W (base d.p k) x = S (L.shift (d.F ^ k) x) :=
    hf.sample _ (window h x)
  have hr {X} (x y : L.unary.pred X) :
      Tendsto (fun z : Pt d.p => rk (W z x ⊓ S y)) (residual _)
        (𝓝 (rk (L.axis true x ⊓ L.axis false y))) := by
    have ht : Tendsto (fun k => rk (W (base d.p k) x ⊓ S y)) atTop
        (𝓝 (rk (L.axis true x ⊓ L.axis false y))) := by
      simp only [hs, ← S.app_inf, S.rk_app]
      exact L.tendsto_rank_pair hz x y
    have hj : f.Jump (window h x) := hf.jump _ (T.atLevel_anti h x.property)
    refine tendsto_const_nhds.congr' ?_
    symm
    exact hf.warm.rank_residual (window h x) (S y) hj ht
  obtain ⟨e,he⟩ := L.echo_pair
    (fun b (z : Pt d.p) => if b then W z else S) (fun x y => hr x y)
  exact ⟨{
    F := d.F
    pos := hpos
    still := S
    swing := fun z => W z
    duo := e
    sample := fun k _ x => hs k x
    quiet := fun x => he false x
    loud := fun x => he true x
  },h,rfl,rfl,fun _ => rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
