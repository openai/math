module
public import OAI.NumberTheory.HeckeWeil.T.Backing.Defs
public import OAI.NumberTheory.HeckeWeil.T.Cool.Far

/-!
# Backing in the cases of interest
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}
variable {X : Type} [Finite X]

namespace Cool

lemma far_mass (hc : ¬ C.arch) (P : Price E C) (L : Layout E X) (T) :
    P.val L T ≤ ((far hc).cold P).val L T + C.mass T := by
  by_cases hz : T = 0
  · rw [P.val_eq_bot.mpr hz]; exact bot_le
  change _ ≤ (far hc).val P L T + C.mass T
  rw [val_diff P L T hc, (far hc).val_of_lift P L T (f := T) rfl, add_comm]
  change _ ≤ (Tariff.cold K).mass T + ↑(Side.far.bound (diff P L T)) + _
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hz
  refine add_le_add (le_trans (WithBot.coe_le_coe.mpr
    (le_csSup (diff_above ..) ⟨1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩))
    (le_add_of_nonneg_left ?_)) le_rfl
  exact (Tariff.cold_scalar hx).ge.trans ((Tariff.cold K).le_mass T x)

end Cool

/-- At nonarch can always use the far-cooled price. -/
def Price.backing_nonarch (P : Price E C) (hc : ¬ C.arch) : Backing P where
  F := K
  Q := (Cool.far hc).cold P
  e := .id K
  bound := by
    intro X Y _ _ L M A T
    let := Fintype.ofFinite X
    let := Fintype.ofFinite Y
    rw [show A.map (RingHom.id K) = A from rfl, add_assoc]
    refine (P.dense_choi hc L M A T).trans (add_le_add le_rfl ?_)
    rw [Price.choi_layout, Price.choi_layout]
    refine (Cool.far_mass hc P _ _).trans (add_le_add le_rfl ?_)
    rw [C.mass_eq, C.c_nonarch hc, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    exact Finset.sup_le fun _ _ => C.le_feeOp A _ _

/-- With thermal compatibility can use original exact price. -/
def Compatible.backing [NumberField K] {H : ExactPrice E K}
    {v : Place K} {k : Coeff v} {t : ℝ} {ht : 0 < t} {P : Price E (k.tariff ht)}
    (p : Compatible H k ht P) : Backing P where
  F := K
  Q := H.toPrice
  e := k.emb
  bound L M A T := by
    rw [Tariff.feeOp, add_assoc]
    exact Price.Cost.bound (p.inherit_cost (H.cost_choi not_false L M A)) T

end OAI.NumberTheory.HeckeWeil.T
