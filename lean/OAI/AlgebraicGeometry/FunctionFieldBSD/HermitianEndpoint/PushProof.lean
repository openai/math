module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PushSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PathLayers
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PushFit
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Fit

/-! Proof of the push goodness interface. -/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)
variable [Fact (ringChar k).Prime] [PerfectField k]
local notation "p" => ringChar k

private lemma laws : PushLaws P where
  flat h := h.powFlat (P.F.reg_x.thick _) P.surface.x_regular
  layers R := R.layers
  layers_frobD R q := R.layers_frobD q
  good_frobD {r} hr E hE := by
    filter_upwards [P.eventually_fit_frob hE hr] with q hq
    intro m hm M hM e
    have hm' := mul_pow_pos' (k := k) hm q
    have flat := hM.powFlat (P.F.reg_x.thick _) P.surface.x_regular
    have emb : Topology.IsClosedEmbedding (P.frobD q m) :=
      P.X.thickFrob_isClosedEmbedding ..
    constructor
    · apply ModSh.PowFlat.fwd _ emb
      rw [Scheme.thickFrob_rawMap]
      exact flat.pow
    · rw [sq, ← mul_assoc]
      let F := (P.D 1).iterateFrobenius p ((P.ι 1 ≫ P.π).charP p) q
      have w : F ≫ P.X.thickIncl P.F.x hm =
          P.X.thickIncl P.F.x hm' ≫ P.frobD q m := by
        rw [← cancel_mono (P.ι m), Category.assoc, Scheme.thickIncl_ι,
          Category.assoc, Scheme.thickFrob_ι, ← Category.assoc, Scheme.thickIncl_ι]
        exact (Scheme.iterateFrobenius_naturality ..).symm
      apply flat.fwd_layer_induction hM.fp.qc (P.F.reg_x.pull _) emb
        (P.F.reg_x.thickIncl_one hm') (P.F.reg_x.thickIncl_one hm) w
        (P.X.thickFrob_rawMap ..) (pow_pos (Fact.out : Nat.Prime p).pos q)
        (Nat.le_mul_of_pos_left _ hm) (fun n => P.Fit 3 (r * p ^ q * n))
      · exact fun t h => h.equiv t
      · intro a b A B C u v s ha hb
        rw [mul_add]
        exact Panel.Fit.extension s ha hb
      · intro i hi
        rw [Scheme.thickIncl_lineMap, P.surface.hx_eq, mul_one]
        exact (hq i hi).equiv ((e.symm.twist _).fwd _)

public instance : PushGood where
  laws P := laws P

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint
