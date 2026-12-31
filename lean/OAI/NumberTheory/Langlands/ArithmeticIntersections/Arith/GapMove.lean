module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointRestrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Plate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.AFExact

/-!
# Transport gaps and probes along ranked arithmetic tensor maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open FundamentalCurve
open scoped Ac

variable {R S : Arith}

namespace TMap

/-- Preservation of generic rank. -/
def Ranked (m : TMap R S) : Prop := ∀ X, S.rank (m.g X) = R.rank X

namespace Ranked

variable {m : TMap R S} (h : m.Ranked)
include h

theorem rk_eq (X) : S.rk (m.c X) = R.rk X :=
  (S.rank_iso (m.fiber.app X)).trans (h _)

theorem admissible : IsPointMap m.cT :=
  ⟨m.exactC.rightExact, fun _ _ => m.isBundle, fun X _ => h.rk_eq X⟩

abbrev spec : Point S → Point R := Point.precomp h.admissible

theorem probe {a : S.C → ℝ} {c : ℝ} (ha : IsProbe a c) :
    IsProbe (fun X => a (m.c X)) c where
  read := ha.read.precomp m.exactC.rightExact
  bundle X _ := by
    have : IsBundle (m.c X) := m.isBundle
    rw [ha.bundle, h.rk_eq]

end Ranked

namespace Plate

variable {m : TMap R S} {A : R.Bundle} {B : S.Bundle} (p : m.Plate A B)
  (h : m.Ranked) {u v : A.Cut}

theorem rational (hu : A.Rational u) : B.Rational (p.cut u) :=
  m.rational_cutVia B p.i hu


include h in
theorem visible (hu : A.Visible u) : B.Visible (p.cut u) :=
  (show Set.MapsTo p.cut {u | A.Rational u} {v | B.Rational v} from fun _ => p.rational).closure (p.isometry h).continuous hu

theorem sat (hu : A.Rational u) : B.sat (p.cut u) = p.i.hom.push (m.c.sub (A.sat u)) :=
  (m.sub_satVia B p.i hu).symm

theorem gap_sat {a : S.C → ℝ} (ha : IsReading a) (hu : A.Rational u) (hv : A.Rational v) :
    readGap (fun X => a (m.c X)) (A.sat u) (A.sat v) =
      readGap a (B.sat (p.cut u)) (B.sat (p.cut v)) := by
  rw [p.sat hu, p.sat hv, ha.gap_iso, ha.gap_precomp m.exactC.rightExact]

theorem spGap (x : Point S) (hu : A.Visible u) (hv : A.Visible v) :
    (h.spec x).spGap A u v = x.spGap B (p.cut u) (p.cut v) := by
  have c := (p.isometry h).continuous
  refine visible_pair (f := fun u v => (h.spec x).spGap A u v) (g := fun u v => x.spGap B (p.cut u) (p.cut v)) hu hv
    ((h.spec x).continuous_spGap _ continuous_fst continuous_snd)
    (x.continuous_spGap _ (c.comp continuous_fst) (c.comp continuous_snd)) ?_
  intro u v hu hv
  rw [(h.spec x).spGap_eq hu hv, x.spGap_eq (p.rational hu) (p.rational hv)]
  exact p.gap_sat x.read hu hv

end Plate
end TMap


theorem Map.ranked (m : Map R S) : m.Ranked := m.rank_eq

namespace BasedTMap

variable {C : Ac} [Tensor C] {F : TFun C R.B} {G : TFun C S.B}
  (m : BasedTMap F G) (h : m.Ranked) {X : C} {u v : (F.bundle X).Cut}

include h in
theorem visible_cut (hu : (F.bundle X).Visible u) : (G.bundle X).Visible (m.cut u) := by
  rw [← m.frame_cut]
  exact (m.frame X).visible h hu

theorem gap_cut {a : S.C → ℝ} (ha : IsReading a)
    (hu : (F.bundle X).Rational u) (hv : (F.bundle X).Rational v) :
    readGap (fun X => a (m.c X)) ((F.bundle X).sat u) ((F.bundle X).sat v) =
      readGap a ((G.bundle X).sat (m.cut u)) ((G.bundle X).sat (m.cut v)) := by
  rw [← m.frame_cut, ← m.frame_cut]
  exact (m.frame X).gap_sat ha hu hv

theorem spGap_cut (x : Point S) (hu : (F.bundle X).Visible u) (hv : (F.bundle X).Visible v) :
    (h.spec x).spGap (F.bundle X) u v = x.spGap (G.bundle X) (m.cut u) (m.cut v) := by
  rw [← m.frame_cut, ← m.frame_cut]
  exact (m.frame X).spGap h x hu hv

end BasedTMap

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
