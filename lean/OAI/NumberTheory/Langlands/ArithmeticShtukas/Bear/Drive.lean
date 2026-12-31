module

public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.ULPlan.Fun
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-! Relay for convergent rates; compare RankedRelay. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications

open scoped Ac

open Filter Topology

variable {I : Type} {U : UFrame I} {H : I → Heart} {r : ℝ}

structure Drive (U : UFrame I) (H : I → Heart) (r : ℝ) where
  arrow (i) : AF (H i).C (H i).C
  rate : I → ℝ
  scales (i) : (arrow i).Scales (rate i)
  tends : Tendsto rate U.f (𝓝 r)

namespace Drive

variable [Serre.Available.{0}] (d : Drive U H r)

local notation "P" => Heart.plan U H

private theorem price (x : (P).Seq) :
    Tendsto (fun i => len _ (d.arrow i ((P).eval i x))) U.f (𝓝 (r * len _ ((P).q x))) :=
  (d.tends.mul (U.ranked_transfers _ ((P).q x))).congr fun i => ((d.scales i).len_mul _).symm

abbrev raw (i) := ((P).eval i).seq (d.arrow i)

theorem ok (x) : (P).ok (fun i => d.raw i x) :=
  ⟨_, (d.price x).eventually (ge_mem_nhds (lt_add_one _))⟩

abbrev into := (P).into d.raw d.ok

theorem good : d.into.Exact :=
  (P).into_exact _ _ (.of_forall fun i => ((P).eval_exact i).seq (d.scales i).exact)

theorem len_into (x : (P).Seq) : len _ (d.into x) = r * len _ ((P).q x) :=
  tendsto_nhds_unique (U.ranked_transfers _ _) (d.price _)

theorem inverts : d.into.Inverts (P).negligible.Weak :=
  Serre.inverts d.good fun x h => len_faithful _ _ (by
    rw [d.len_into]
    change _ * ENNReal.toReal ((P).seqLength x) = _
    rw [h, ENNReal.toReal_zero, mul_zero])

@[instance_reducible]
def send : AF (P).cat (P).cat := (P).desc d.into d.inverts

theorem send_scales : d.send.Scales r where
  exact := (P).desc_exact _ d.inverts d.good
  len_mul X := d.len_into ((P).repr X)
  nonneg := ge_of_tendsto' d.tends fun i => (d.scales i).nonneg

theorem map (X Y : (P).cat) (f) :
    d.send.map ((P).map X Y f) =
      (P).map (d.send X) (d.send Y) (fun i => (d.arrow i).map (f i)) :=
  (P).desc_map _ d.inverts X Y f

theorem sub (X : (P).cat) (s) :
    d.send.sub ((P).sub X s) = (P).sub (d.send X) (fun i => (d.arrow i).sub (s i)) := by
  refine ((P).desc_sub _ d.inverts X s).trans (((P).into_sub _ d.ok _).trans
    ((P).sub_congr _ (fun i => ?_)))
  unfold raw
  rw [((P).eval_exact _).seq_sub, ULPlan.eval_rawSub]

end Drive
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
