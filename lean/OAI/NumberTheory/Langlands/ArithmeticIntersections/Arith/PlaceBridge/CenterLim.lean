module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Zoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CenterBasis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.PlaceBasics

/-! # Passing central structures to arithmetic limits -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place} (br : PlaceBridge p v w)
  {m : GoodModel p}
  {A B : ∀ i, (R i).C} {X Y : S.C}
  (x : GoodBridge m A X) (y : GoodBridge m B Y)

@[instance_reducible] def shiftGood (t : ℝ) :
    GoodBridge m (fun i => (v i).shift t (A i)) (w.shift t X) :=
  x.tensor ((br.line t).good m)

theorem shiftGood_mor (t : ℝ) (f : ∀ i, Mor (A i) (B i)) :
    (br.shiftGood x t).mor (br.shiftGood y t) (fun i => ((v i).shift t).map (f i)) =
      (w.shift t).map (x.mor y f) :=
  (x.mor_tMap ((br.line t).good m) y ((br.line t).good m) f (fun _ => aid _)).trans
    (by rw [GoodBridge.mor_aid]; rfl)

theorem shiftGood_unit :
    (br.shiftGood x 0).mor x (fun i => ((v i).shiftUnit (A i)).hom) =
      (w.shiftUnit X).hom := by
  have e : ((br.line 0).good m).mor m.unit (fun i => (v i).lineUnit.hom) =
      w.lineUnit.hom := by rw [← Bridge.good_unit, Bridge.good_mor, br.mor_lineUnit]
  refine ((x.tensor ((br.line 0).good m)).mor_seq (x.tensor m.unit) x
    (fun i => A i ◁ₐ (v i).lineUnit.hom) (fun _ => (tRUnit _).hom)).trans ?_
  rw [GoodBridge.mor_tMap,e,x.mor_aid,x.mor_tRUnit]
  rfl

theorem shiftGood_mul {a b c : ℝ} (h : a+b=c) :
    (br.shiftGood (br.shiftGood x a) b).mor (br.shiftGood x c)
      (fun i => ((v i).shiftMul h (A i)).hom) =
      (w.shiftMul h X).hom := by
  let L (t : ℝ) := (br.line t).good m
  have e : ((L a).tensor (L b)).mor (L c) (fun i => ((v i).lineMul h).hom) =
      (w.lineMul h).hom := by
    dsimp [L]
    rw [← Bridge.good_tensor, Bridge.good_mor, br.mor_lineMul]
  refine (((x.tensor (L a)).tensor (L b)).mor_seq (x.tensor ((L a).tensor (L b)))
    (x.tensor (L c)) (fun _ => (tAssoc ..).hom)
    (fun i => A i ◁ₐ ((v i).lineMul h).hom)).trans ?_
  rw [GoodBridge.mor_tAssoc,GoodBridge.mor_tMap,x.mor_aid,e]
  rfl

def lineFix (f : ∀ i, (v i).LineFix (A i)) : w.LineFix X where
  act t := (br.shiftGood x t).morIso x (fun i => (f i).act t)
  zero := IsoA.ext (by
    change (br.shiftGood x 0).mor x _ = _
    simp only [Place.LineFix.zero]
    exact br.shiftGood_unit x)
  mul {a b c} h := by
    change _ ≫ₐ (br.shiftGood x c).mor x _ =
      (w.shift b).map ((br.shiftGood x a).mor x _) ≫ₐ (br.shiftGood x b).mor x _
    rw [← br.shiftGood_mul x h, ← br.shiftGood_mor,
      ← GoodBridge.mor_seq, ← GoodBridge.mor_seq]
    congr 1
    exact funext fun i => (f i).mul h

theorem lineFix_intertwines
    {f : ∀ i, (v i).LineFix (A i)} {g : ∀ i, (v i).LineFix (B i)} {j : ∀ i, Mor (A i) (B i)}
    (h : ∀ i, (f i).Intertwines (g i) (j i)) :
    (br.lineFix x f).Intertwines (br.lineFix y g) (x.mor y j) := by
  intro t
  change (br.shiftGood x t).mor x _ ≫ₐ _ = _ ≫ₐ (br.shiftGood y t).mor y _
  rw [← br.shiftGood_mor, ← GoodBridge.mor_seq, ← GoodBridge.mor_seq]
  congr 1
  exact funext fun i => h i t

variable [GoodModelAPI]

def centerBasis (s : ∀ i, (v i).CenterBasis) : w.CenterBasis where
  fix d := br.lineFix (br.reduceFrame p.model p.unit (-d) 0) (fun i => (s i).fix d)
  drop {d e} h := by
    have eq := br.tailDrop_mor p.unit h
    erw [←eq]
    exact br.lineFix_intertwines _ _ (fun i => (s i).drop h)

@[instance_reducible] def central [∀ i, (v i).Central] : w.Central :=
  (br.centerBasis fun i => (v i).centerBasis).central

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
