module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Triangle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.RollGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lock

/-! Local loss estimate on replicas. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
open ArithmeticIntersections Arith Strand MeasureTheory Filter
open scoped Ac ENNReal
variable {R : Arith}

def tail (f : Gauge R) (v : R.Place) (e : v.Eval) :=
  (e.loss f.U.quot).toReal / f.B.rank

lemma tail_ideal (I : R.Ideal) (v : R.Place) :
    (ofIdeal I).tail v = fun e => (e.loss I.quot).toReal := by
  ext
  change _ / R.unit.rank = _
  rw [show R.unit.rank = 1 from R.rank_unit,div_one]
  rfl

lemma loss_iso [TraceKit R] {v : R.Place} (e : v.Eval) {X Y : R.C} (i : IsoA X Y) :
    e.loss X = e.loss Y :=
  iSup_congr fun _ => congrArg _ (e.trace_iso i _)

variable [TotalOnKit R] (v : R.Place)

lemma loss_integrable (X : R.C) [IsTorsion X] :
    Integrable (fun e => (e.loss X).toReal) v.rawLaw :=
  (v.integrable_loss X).smul_measure ENNReal.ofReal_ne_top

lemma tail_cone (f : Gauge R) : InCone v.rawLaw (f.tail v) :=
  ⟨fun _ => div_nonneg ENNReal.toReal_nonneg f.pos.le,(loss_integrable v _).div_const _⟩

lemma integral_loss_le (X : R.C) [IsTorsion X] :
    (∫ e, (e.loss X).toReal ∂v.rawLaw) ≤ R.deg X := by
  rw [Place.rawLaw,integral_smul_measure,ENNReal.toReal_ofReal v.weight_pos.le,smul_eq_mul]
  rw [← setIntegral_univ]
  exact (v.isBoundedSize_totalOn Set.univ).le_deg _

lemma tail_probe (f g : Gauge R) :
    ∀ᵐ e ∂v.rawLaw,
      f.B.rank * g.B.rank * g.tail v e =
        (e.loss (f.probe g.U.quot)).toReal + (e.loss (g.U.quot ⊗ₒ f.U.quot)).toReal := by
  rw [v.ae_rawLaw]
  filter_upwards [v.loss_lt_top_ae (f.probe g.U.quot),
    v.loss_lt_top_ae (g.U.quot ⊗ₒ f.U.quot)] with e h k
  rw [← ENNReal.toReal_add h.ne k.ne,tail,mul_assoc,mul_div_cancel₀ _ g.pos.ne']
  rw [probe,← e.loss_short (f.short g.U.quot),loss_iso e (tBraid ..),
    e.loss_tensor_bundle,ENNReal.toReal_mul,ENNReal.toReal_ofReal f.pos.le]

lemma tail_gap (f g : Gauge R) :
    rollGap v.rawLaw (f.tail v) (g.tail v) ≤ f.delta g := by
  apply le_of_mul_le_mul_left _ (mul_pos f.pos g.pos)
  rw [delta_gap,mul_add, ← probe_gap, mul_comm f.B.rank g.B.rank, ← probe_gap]
  refine le_trans ?_ (add_le_add (integral_loss_le v _) (integral_loss_le v _))
  have i := ((tail_cone v f).integrable.sub (tail_cone v g).integrable).abs
  rw [rollGap, ← integral_const_mul, ← integral_add (loss_integrable v _) (loss_integrable v _)]
  refine integral_mono_ae (i.const_mul _) ((loss_integrable v _).add (loss_integrable v _)) ?_
  filter_upwards [tail_probe v f g,tail_probe v g f] with e a b
  rw [loss_iso e (tBraid ..)] at a
  rw [← abs_of_pos (mul_pos g.pos f.pos),← abs_mul,abs_le]
  constructor <;> linarith [show 0 ≤ (e.loss (f.probe g.U.quot)).toReal from ENNReal.toReal_nonneg,
    show 0 ≤ (e.loss (g.probe f.U.quot)).toReal from ENNReal.toReal_nonneg]

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
