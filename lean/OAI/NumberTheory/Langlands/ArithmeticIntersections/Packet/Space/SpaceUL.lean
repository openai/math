module

public import OAI.NumberTheory.Langlands.RankUL.IsHeightUL.HeightUL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space

/-!
Interface for the stabilized ultraproduct of spaces, indexed by a type
of cardinality ≤ continuum.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space

open Filter

variable {I : Type}

structure UL (U : UFrame I) (S : I → Space) (T : Space)
    extends RankUL U (fun i => (S i).len) T where
  small : Cardinal.mk I ≤ Cardinal.continuum
  cls_smul (g : Sym) {a} (p : ∀ i, (S i).pred a) :
    cls (fun i => g • p i) = g • cls p
  gauge (h : ∀ i, (S i).Gauge) : T.Gauge
  gauge_ul (h : ∀ i, (S i).Gauge) : toRankUL.IsHeightUL (fun i => h i) (gauge h)

namespace UL

variable {U : UFrame I} {S : I → Space} {T : Space} (Q : UL U S T)

theorem supports_cls {a} {p : ∀ i, (S i).pred a} {s}
    (h : ∀ᶠ i in U.f, Supports s (p i)) :
    Supports s (Q.cls p) := by
  intro g hg
  rw [← Q.cls_smul]
  exact Q.cls_congr (h.mono fun i hi => hi g hg)

end UL

/-- Existence theorem (discharged separately). -/
class ULExists : Prop where
  exists_ul {I : Type} (U : UFrame I) [U.CI] (S : I → Space)
    (h : Cardinal.mk I ≤ Cardinal.continuum) :
    ∃ T, Nonempty (UL U S T)

export ULExists (exists_ul)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
