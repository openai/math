module

public import OAI.NumberTheory.Langlands.RawPP.Height.Lsc
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace

/-!
# Stabilized array and gauge
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped ENNReal

/-- A stabilized space: the predicates have real ranks and are complete. -/
structure Space extends RawSpace ℝ where
  complete : toRankPP.Complete

attribute [instance] Space.complete

instance : CoeOut Space (RawSpace ℝ) := ⟨Space.toRawSpace⟩

/-- Gauge on stabilized space. -/
structure Space.Gauge (S : Space) extends S.Height where
  lsc : toHeight.Lsc
  val_smul (g : Sym) {a} (p : S.pred a) : val (g • p) = val p
  rect_le {a b} (p : S.pred a) (q : S.pred b) : Apart p q →
    val (S.rect p q) ≤
      ENNReal.ofReal (S.len p) * val q + ENNReal.ofReal (S.len q) * val p
  corect_le {a b} (p : S.pred a) (q : S.pred b) : Apart p q →
    val (S.corect p q) ≤
      ENNReal.ofReal (S.len (⊤ : S.pred a) - S.len p) * val q +
        ENNReal.ofReal (S.len (⊤ : S.pred b) - S.len q) * val p

variable {S : Space}

instance : CoeOut S.Gauge S.Height := ⟨Space.Gauge.toHeight⟩

instance : CoeFun S.Gauge (fun _ => {a : Mat} → S.pred a → ℝ≥0∞) :=
  ⟨fun h => @h.val⟩

attribute [simp] Space.Gauge.val_smul

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
