module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Node
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot.ShotPair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Latch
public import OAI.NumberTheory.Langlands.ATQuot

/-!
# Pair of chart restrictions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Loom

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} (L : k.Loom d) {X : H}

abbrev F := L.A.c.F.bipTwo L.B.c.F

def diff : AT L.F L.C.c.F where
  app Y := bip.desc (L.a.f.app Y) (-(L.b.f.app Y))
  natural f := by
    change bip.map _ _ ≫ₐ _ = _
    apply bip.ext_out <;> simp [AT.natural]

theorem exact : L.F.Exact :=
  fun _ _ _ _ _ h =>
    let l := L.A.c.exact h
    let r := L.B.c.exact h
    ⟨bip.monic_map l.monic r.monic,bip.exact_map l.exact r.exact,bip.epic_map l.epic r.epic⟩

abbrev shot (X : H) : Shot (L.F (i X)) :=
  (L.A.c.shot X).pair (L.B.c.shot X)

abbrev run (X : H) (n) := bip.desc (L.a.run X n) (-(L.b.run X n))
abbrev val (S : Sb (i X)) (n) := (L.A.val S n).prod (L.B.val S n)

theorem pose (X : H) :
    (L.shot X).Pose (L.C.c.shot X) (L.diff.app (i X)) (L.run X) :=
  (L.a.pose X).desc (L.b.pose X).neg

theorem veil (S : Sb (i X)) :
    (L.shot X).Veil (L.F.sub S) (L.val S) := by
  change (L.shot X).Veil (bip.map _ _).range _
  rw [bip.range_map]
  exact (L.A.c.veil S).prod (L.B.c.veil S)


theorem sends (S : Sb (i X)) (n) : (L.run X n).Sends (L.val S n) (L.C.val S n) := by
  intro x hx
  change (bip.desc _ (-_)).act x ∈ L.C.val S n
  rw [bip.desc_apply,Mor.neg_apply]
  exact (L.C.val S n).add_mem (L.a.sends S n hx.1)
    ((L.C.val S n).neg_mem (L.b.sends S n hx.2))

abbrev start (n) := L.A.span n + L.B.span n - L.C.span n

variable (S T : Sb (i X))

abbrev catchment (n) := latch (L.run X n) (L.val S n) (L.C.val T n)
abbrev fill (n) := plug (L.run X n) (L.val S n) (L.C.val T n)

theorem latch_veil :
    (L.shot X).Veil
      (latch (L.diff.app (i X)) (L.F.sub S) (L.C.c.F.sub T)) (L.catchment S T) :=
  (L.veil S).inf ((L.C.c.veil T).pull (L.pose X))

theorem plug_veil :
    (L.C.c.shot X).Veil
      (plug (L.diff.app (i X)) (L.F.sub S) (L.C.c.F.sub T)) (L.fill S T) :=
  (L.C.c.veil T).sup ((L.veil S).push (L.pose X))

variable {S T}


theorem latch_leading (h : T ≤ S) (n) :
    L.val T n ≤ L.catchment S T n :=
  le_inf (fun _ hx => ⟨L.A.mono h n hx.1,L.B.mono h n hx.2⟩)
    (L.sends T n)

theorem fill_le (h : T ≤ S) (n) :
    L.fill S T n ≤ L.C.val S n :=
  sup_le (L.C.mono h n) (Mor.push_le_iff.mpr (L.sends S n))
end Loom
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
