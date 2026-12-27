module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Pivot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.SoloImpl

/-! # Comparison for a single pivot on the plane

In both comparisons the square on germs is bicartesian.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.P3 Vol Germ Precision

namespace BSD.Depth.Lv

variable {S : Probe} [S.Saturated] (i : Index) (D : Disk)
  {X : EntCat (Ban ℂ S)} {p : X ⟶ X} {f : stage X ⟶ stage X}

theorem rootSquare {s : Speed} (hf : Acts p s s f) (hp : SpeedSlack (p - 𝟙 _) s s) :
    BicartesianSq ((O i D).map f) (growthι (O i D) X s) (growthι (O i D) X s)
      ((growth (O i D)).map p) := by
  exact SoloImpl.rootSquare i D hf hp

theorem linearSquare (hne : X.seq.toShape.Nonneg)
    {l : Label} (hb : EBound l (p - 𝟙 _).mat) (ha : 0 < l.a)
    {s : ℝ} (hs : 0 < s) (hk : s * l.K < 1)
    (hf : Emits p.mat (fun x => s * X.d x) (fun x => s * X.d x) f.series) :
    ∃ a, BicartesianSq ((growth (O i D)).map p) a a ((O i D).map f) := by
  exact SoloImpl.linearSquare i D hne hb ha hs hk hf

end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
