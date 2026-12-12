module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MarkingPaths
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TurnLog
public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Conjugacy

/-!
# Cyclotomic intertwining of the turn logarithm

By Conjugacy the inertia in Tangent transport is conjugated
to a power along a sequence tending dyadically to the cyclotomic
character. The nilpotent log thus scales by that character.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open Groups Filter _root_.Topology

namespace BoundaryVariation

private lemma conj (g h : GL n ℚ_[2]) :
    nilLog (g * h * g⁻¹) = g.val * nilLog h * (g⁻¹).val :=
  -- adaptation: Groups.Lie.Nil nilLog_conj
  let f : Matrix n n ℚ_[2] ≃ₐ[ℚ_[2]] Matrix n n ℚ_[2] :=
    MulSemiringAction.toAlgEquiv _ _ (ConjAct.toConjAct g)
  (map_nilLog f.toAlgHom.toRingHom h).symm

private lemma contLog : Continuous (nilLog (n := n) (K := ℚ_[2])) := by
  unfold nilLog
  fun_prop

private lemma tr_pow {H : Hall} (V : ArithmeticSystem 2 H n) (x r) (k : ℕ) :
    V.tr x x (r^k) = (V.tr x x r)^k :=
  let f : H.Route (H.loc x) (H.loc x) →* GL n ℚ_[2] :=
    ⟨⟨V.tr x x,V.tr_refl _⟩,fun a b => V.tr_trans _ _ _ b a⟩
  map_pow f _ _

variable [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n}

theorem cyclo_eq (c : BoundaryVariation b V) (x y p) :
    (c.panel.tr x y p).val * c.N.map (algebraMap ℚ ℚ_[2]) =
      ((B.D.chi 2 p).val : ℚ_[2]) •
        (c.N.map (algebraMap ℚ ℚ_[2]) * (c.panel.tr x y p).val) := by
  obtain ⟨k,hk,ht⟩ := Tangent.Edge.conjugate_inertia 2 (H := B.D) (J := B.U)
    (b.funnel.runs x) (b.funnel.runs y) p
  let N := -(c.N.map (algebraMap ℚ ℚ_[2]))
  have hn : IsNilpotent N := (c.nil.map (algebraMap ℚ ℚ_[2]).mapMatrix).neg
  let X := b.funnel.lift x
  let Y := b.funnel.lift y
  let g := c.panel.tr x y p
  let ix : B.U.Route (B.U.loc X) (B.U.loc X) :=
    B.edge.inertia (b.funnel.runs x)
  let iy : B.U.Route (B.U.loc Y) (B.U.loc Y) :=
    B.edge.inertia (b.funnel.runs y)
  let P := b.funnel.up _ _ p
  let r : B.U.Route (B.U.loc Y) (B.U.loc Y) := P.symm.trans (ix.trans P)
  have m (z) : V.tr (b.funnel.lift z) (b.funnel.lift z) (B.edge.inertia (b.funnel.runs z)) = nilExp N := by
    rw [b.inertia_map, map_inv, ← c.nilExp_N, ← nilExp_map, ← nilExp_neg]
  have d : V.tr Y Y r = g * nilExp N * g⁻¹ := by
    unfold r
    rw [V.tr_trans Y X Y, V.tr_trans X X Y, V.tr_symm,
      show V.tr X X ix = _ from m x]
    rfl
  let l i := nilLog (V.tr Y Y (iy^(k i)))
  have t : Tendsto l atTop (𝓝 (g.val * N * (g⁻¹).val)) := by
    have tr : Tendsto (fun i => iy^(k i)) atTop (𝓝 r) := ht
    rw [← nilLog_nilExp hn, ← conj, ← d]
    exact (contLog.comp (V.continuous_tr Y Y)).continuousAt.tendsto.comp tr
  let a : ℚ_[2] := (B.D.chi 2 p).val
  have t' : Tendsto l atTop (𝓝 (a • N)) := by
    have v : Tendsto (fun i => (k i : ℚ_[2])) atTop (𝓝 a) := by
      exact (continuous_subtype_val.tendsto _).comp hk
    exact (v.smul_const N).congr (fun i => by
      unfold l
      rw [tr_pow, show V.tr Y Y iy = _ from m y, ← nilExp_natCast_smul hn,
        nilLog_nilExp (hn.smul _)])
  have e := tendsto_nhds_unique t t'
  have eq : g.val * N = a • (N * g.val) := by
    rw [← Matrix.smul_mul, ← e, Matrix.mul_assoc (g.val * N), g.inv_mul, Matrix.mul_one]
  unfold N at eq
  rwa [Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_inj] at eq

end BoundaryVariation

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
