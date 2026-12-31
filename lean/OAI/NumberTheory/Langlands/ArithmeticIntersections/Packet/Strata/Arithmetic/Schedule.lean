module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.LocalLayer.Local
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Layer.Assemble
public import OAI.NumberTheory.Langlands.Shutters
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Layering the finite-word windows scheduled over arithmetic places
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata.Arithmetic

open Arith
open scoped Ac NNReal

variable {R : Arith} {ι : Type} {D : Stations R ι} (f : D.Schedule) (A : R.Bundle)

theorem volume_gap (d : ℝ) {a} (p q : (f.panes d A).pred a) :
    (f.volume d A).gap p q =
      f.accumulate (fun i x => (f.lens d A i x).gap p q) / A.rank := by
  change f.accumulate _ / _ - f.accumulate _ / _ = _
  rw [← sub_div, ← f.accumulate_sub (f.cont_lens d _) (f.cont_lens d _)]
  rfl

def speed (i : ι) : ℝ≥0 := ⟨f.time i, f.nonneg i⟩

@[instance_reducible]
def localAt (ha : 0 < A.rank) (i : ι) : Layer (A.unitPP ha) :=
  LocalLayer.layer A (D.spec i) ha (speed f i)

def lift (ha : 0 < A.rank) {d e : ℝ≥0} (t) (h : t + d ≤ e) {a}
    (p : (f.panes d A).pred a) : (f.panes e A).pred a :=
  fun i => (localAt f A ha i).lift t h (p i)

theorem lift_volume (ha : 0 < A.rank) {d e : ℝ≥0} (t) (h : t + d ≤ e) {a}
    (p q : (f.panes d A).pred a) :
    (f.volume e A).gap (lift f A ha t h p) (lift f A ha t h q) =
      (f.volume d A).gap p q := by
  rw [volume_gap, volume_gap]
  congr 2
  funext i x
  exact LocalLayer.lift_gap_eval (A.array a) x _
    (LocalLayer.time_le (d := d) (speed f i) t h) (p i) (q i)

variable [RankQuotients.{0}] [EvalRank]

def schedule (ha : 0 < A.rank) :
    Layer.Assemble (localAt f A ha) (fun d => f.paneWindow d A ha) where
  cls d := (f.project d A).app
  surj d := (f.project d A).surj
  cls_top d := (f.project d A).toHom.app_top
  cls_bot d := (f.project d A).toHom.app_bot
  cls_sup d := (f.project d A).toHom.app_sup
  cls_inf d := (f.project d A).toHom.app_inf
  cls_map d := (f.project d A).toHom.app_map
  sp_repr p := ⟨fun _ => p, fun _ => rfl⟩
  gap {d e} t h _ p q :=
    ((f.project e A).gap_app _ _).trans
      ((lift_volume f A ha t h p q).trans ((f.project d A).gap_app p q).symm)

end Strata.Arithmetic
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
