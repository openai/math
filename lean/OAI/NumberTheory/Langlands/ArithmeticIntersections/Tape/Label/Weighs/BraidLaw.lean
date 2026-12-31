module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BraidSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ForgeLaw
public import OAI.NumberTheory.Langlands.ContactAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealDepth

/-!
# Braid law
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Weighs

open Profile PrimeMotion Arith _root_.MeasureTheory Filter Set
open scoped ENNReal

variable {B : Base} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {L : ℝ} {t : Tape B.P L}
  {l : t.Label G} {m : PrimeMotion B.P G} (g : l.Weighs m)
  {w : ℝ} {H A C b : Profile G} {v : B.R.Place}

open Place.Eval
include g

variable [SlopeTensor B.R]

theorem done (e : v.Eval) (ok : l.BraidOK w H A C)
    (hb : b.ContactTest) (cov : b.Covers (upper A C))
    {s} (k : m.contactDepth e b ≤ ENNReal.ofReal s) :
    e.Done (l.BraidCost w H A C) s :=
  Ideal.done _ e _ ((g.law.tracks _ g.speaks).cap ok hb cov) k

theorem continuous_cost (fd : m.FiniteDepth v) (ok : l.BraidOK w H A C)
    (sep : Disjoint (tsupport A) (tsupport C)) :
    Continuous (fun e : v.Eval => e.loss (l.BraidCost w H A C)) := by
  obtain ⟨b,hb,cov,_⟩ := cover sep
  obtain ⟨e₀,_,h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    ((m.contactIdeal b).continuous_loss v).continuousOn
  let s := (m.contactDepth e₀ b).toReal
  refine (ENNReal.continuous_ofReal.comp (continuous_trace v (l.BraidCost w H A C) s)).congr fun e => ?_
  exact (g.done e ok hb cov
    ((h (mem_univ e)).trans_eq (ENNReal.ofReal_toReal (fd e₀ _ hb).ne).symm)).loss.symm

variable [LengthComplete B.R.G] [TotalOnKit B.R]

theorem cost_loss (e : v.Eval) (fd : m.FiniteDepth v) (ok : l.BraidOK w H A C)
    (sep : Disjoint (tsupport A) (tsupport C)) :
    e.loss (l.BraidCost w H A C) =
      ENNReal.ofReal t.mult * m.contactDepth e (A.interaction C) := by
  have := g.torsion ok
  refine congrFun (Measure.eq_of_ae_eq (TotalOnKit.loss_eq_of_totalOn_eq v
    g.tape.mult_pos.le fun s => g.size (TotalOnKit.isBoundedSize_totalOn v s) ok)
    (g.continuous_cost fd ok sep) ?_) e
  exact continuous_const.ennreal_mul (Ideal.continuous_loss ..)
    (fun _ => .inl (ENNReal.ofReal_pos.mpr g.tape.mult_pos).ne')
    (fun _ => .inr ENNReal.ofReal_ne_top)

theorem braid (f : m.Foundry) : m.BraidLaw l where
  monic := g.monic
  torsion := g.torsion
  size := g.size
  interaction ok := (g.cone ok).integrable
  braid_mark := g.markMatch
  lower e _ _ _ _ _ ha hc hw hb cov k :=
    Ideal.lower _ e _ ((g.law.tracks _ g.speaks).erode ha hc hw hb cov) k
  upper e _ _ _ _ _ _ ok hb cov k := g.done e ok hb cov k
  loss e _ _ _ _ fd ok sep := g.cost_loss e fd ok sep
  detects hr _ := f.detects g.speaks g.law hr
  marker := f.marker g.speaks

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Weighs
