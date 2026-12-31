module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Promote
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Scalar

/-!
# The ring of row scalars on windows

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {K : Set T}

namespace Dust

variable {I : ℕ → Type}

structure Select (g : a.Good K) (φ : Zrows I →+* F.Op F K 0) : Prop where
  uniform (t) (d : HZ) : ((φ (fun n _ => d.rep n)).diag t).f = (g.toOK.ball K t).hz d
  small (t) {r s : HR} (hr : 1 ≤ r) (hs : 1 ≤ s) {z : Zrows I}
    (hz : ∀ p : Selector I, QP ((p.eval z).intReal * r/s))
    {v} (hv : v ∈ (g.toOK.ball K t).b r) : ((φ z).diag t).f v ∈ (g.toOK.ball K t).b s

namespace Select

variable {g : a.Good K} {φ : Zrows I →+* F.Op F K 0}
  {z : Zrows I} {x : Aqp I} {d : HZ} (h : Select g φ)

def row (h : Select g φ) (t) : RowAction I (g.toOK.ball K t) where
  op := (End.fRing _).comp ((Fabric.Op.diagRing t).comp φ)
  uniform := h.uniform t
  small := h.small t

include h

lemma maps (k : Round d z x) : Maps g.toOK g.toOK d (φ z) :=
  Maps.of_diag fun t => (h.row t).map k

lemma diag_promote (k : Round d z x) (t) :
    ((g.promote g (h.maps k)).diag t).f = (h.row t).act (g.win t) x := by
  calc
    _ = (h.row t).ofRound (g.win t) k :=
      g.promote_scaled g (h.maps k) (add_zero t).le
    _ = _ := (h.row t).unique (g.win t) k (Round.floor_round x) rfl

omit h in
private lemma ext {p q : a.X.Op a.X K 0}
    (e : ∀ t, (p.diag t).f = (q.diag t).f) : p = q :=
  Fabric.Op.ext_diag fun t => End.fRing_injective _ (e t)

/-- Row scalar action. -/
@[no_expose] def act : Aqp I →+* a.X.Op a.X K 0 where
  toFun x := g.promote g (h.maps (Round.floor_round x))
  map_zero' := ext fun t => by
    rw [Fabric.Op.zero_diag, h.diag_promote (Round.floor_round 0), map_zero]; rfl
  map_add' x y := ext fun t => by
    rw [Fabric.Op.add_diag, Hom.add_f,
      h.diag_promote (Round.floor_round (x+y)), map_add,
      h.diag_promote (Round.floor_round x), h.diag_promote (Round.floor_round y)]
  map_one' := ext fun t => by
    rw [Fabric.Op.one_diag, h.diag_promote (Round.floor_round 1), map_one]; rfl
  map_mul' x y := ext fun t => by
    rw [Fabric.Op.mul_diag, Hom.mul_f,
      h.diag_promote (Round.floor_round (x*y)), map_mul,
      h.diag_promote (Round.floor_round x), h.diag_promote (Round.floor_round y)]; rfl

lemma act_diag (x t) : ((h.act x).diag t).f = (h.row t).act (g.win t) x :=
  h.diag_promote (Round.floor_round _) _

lemma promotes (k : Round d z x) : Promotes g g d (φ z) (h.act x) := by
  have : h.act x = g.promote g (h.maps k) :=
    ext fun t => (h.act_diag x t).trans (h.diag_promote k t).symm
  rw [this]
  exact g.promotes ..

end Select

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
