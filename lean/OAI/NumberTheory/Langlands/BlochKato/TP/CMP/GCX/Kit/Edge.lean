module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Compare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
public import OAI.GroupTheory.Langlands.GC.Detector.Detector

/-! # Edge injectivity at Tate residual coefficients -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

namespace Kit

open GroupTheory.Langlands
open GC (GMod Cx)

variable {E : Point} {W : Nominal E.R}
    {S : Finset VPlace} (K : Kit W) (r : Reel W S)

lemma length_obj (scale : W.Scale) (X : Type) [AddCommGroup X] [Finite X] :
    E.length (K.F.obj X) = ENNReal.ofReal (logCard X) :=
  (E.length_equiv (K.see (.of X))).trans (scale.length (.of X))

lemma stone_obj (scale : W.Scale) (X : Type) [AddCommGroup X] [Finite X] :
    E.Stone (K.F.obj X) :=
  (scale.stone (.of X)).of_bijective
    (E.equivar_linearMap (K.see (.of X)).toLinearMap) (K.see (.of X)).bijective
lemma inj_obj (scale : W.Scale) {X : Type} [AddCommGroup X] [Finite X]
    {Y : Type} [AddCommGroup Y] [Module E.R Y]
    (f : K.F.obj X →ₗ[E.R] Y)
    (h : ENNReal.ofReal (logCard X) ≤ E.length f.range) :
    Injective f := by
  have z : E.length f.ker = 0 := by
    apply nonpos_iff_eq_zero.mp
    rw [← ENNReal.add_le_add_iff_left (a := ENNReal.ofReal (logCard X)) ENNReal.ofReal_ne_top,
      add_zero]
    exact (add_le_add_left h _).trans (by
      rw [E.length_range_add_length_ker, K.length_obj scale])
  rw [E.length_submodule] at z
  rw [injective_iff_map_eq_zero]
  exact fun _ hx ↦ (K.stone_obj scale X).reflect E.compact_zero z hx

lemma edge_inj (scale : W.Scale)
    {p : ℕ} [Fact p.Prime] {N : Level} {b : Album W} (h : r.Exhibits b N p)
    (A : GMod (GS S)) [Finite A] [DiscreteTopology A]
    (card : Nat.card ((GS.locs S).bd A 2).range = p)
    (ht : (coat A).dye.Tate p 1) :
    Injective (K.edge r A) := by
  have pos : 0 < Nat.card ((GS.locs S).bd A 2).range := card.symm ▸ (Fact.out : p.Prime).pos
  have := (Nat.card_pos_iff.mp pos).2
  apply K.inj_obj scale
  rw [logCard, card]
  exact h.lower (coat A) ht _ (K.edge_hits r A)

open GC.Detector (mu)
open GC (Mu)

lemma mu_tate {p : ℕ} (d : GS.Descends S (GC.roots ℚ p)) [Finite (mu d)]
    (card : Nat.card (mu d) = p) : (coat (mu d)).dye.Tate p 1 := by
  refine ⟨card.trans (pow_one p).symm, fun x ↦ Mu.val x.val, fun _ _ h ↦ Subtype.ext (Mu.ext h),
    Mu.val_zero, fun x y ↦ Mu.val_add x.val y.val, fun g x ↦ ?_⟩
  change Mu.val (d.down.ρ (GS.pi S g) x.val) = _
  rw [d.down_act]
  exact Mu.val_map g.toRingEquiv.toRingHom _

end Kit
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
