module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GM.Value
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Quotation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Euler

/-!
# From sensor lengths to ranks of integral arithmetic sections

At any regular box, for the Γ object (no concentration needed),
the length on the sensor side is the prime power entropy of Γ
on the integral side. If the section cell is represented by a
projective at this argument of the family ( e.g. after concentration ),
this reads off its arithmetic rank at any positive p-precision.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

namespace Sonde

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable (s : Sonde R b B)

lemma read_change :
    s.change ⋙ R.read _ s.sense.support = VP.eval s.i ⋙ R.eye s.p s.n := rfl

private lemma apply_square {P : Probe.{0}} {A B D : Type*}
    [Category.{0} A] [Category.{0} B] [Category.{0} D]
    [Preadditive A] [Preadditive B] [Preadditive D]
    (F : A ⥤ B) (G : A ⥤ D) (H : B ⥤ P.RAb) (I : D ⥤ P.RAb)
    [F.Additive] [G.Additive] [H.Additive] [I.Additive]
    (h : F ⋙ H = G ⋙ I) :
    Obj.change F ⋙ P.apply H = Obj.change G ⋙ P.apply I := by
  change P.apply (F ⋙ H) = P.apply (G ⋙ I)
  congr!

lemma apply_change :
    Obj.change s.change ⋙ R.apply _ s.sense.support =
      Obj.change (VP.eval s.i) ⋙ R.sat.apply (R.eye s.p s.n) :=
  apply_square _ _ _ _ s.read_change

variable (X : Obj (House R b B)) (v : Raw R.A)
variable (r : RepBy ((Obj.change (VP.eval s.i)).obj X) v)
variable (Y : Obj s.sense.P) (e : (Obj.change s.change).obj X ≅ Y)
include r e

lemma apply_iso :
    Nonempty ((R.apply _ s.sense.support).obj Y ≅ (R.eye s.p s.n).obj v) := by
  refine ⟨(R.apply _ _).mapIso e.symm ≪≫ ?_⟩
  rw [← Functor.comp_obj, s.apply_change]
  exact (R.sat.apply _).mapIso r.iso ≪≫ (R.sat.applyReps _).app v

theorem rank_len_en (hn : s.n ≠ 0) :
    ENNReal.ofReal (R.rankA.raw (𝟙 v)) = s.sense.len Y := by
  rw [Sense.len_eq]
  change _ = elen ((R.apply _ _).obj Y) / ENNReal.ofReal (Realization.eyeUnit s.p s.n)
  rw [elen_iso (s.apply_iso X v r Y e).some, R.elen_eye]
  have : (s.n : ℝ) * Real.log s.p.val = Realization.eyeUnit s.p s.n := by
    rw [Realization.eyeUnit, max_eq_left (show 1 ≤ s.n from Nat.pos_of_ne_zero hn)]
  rw [this, ENNReal.ofReal_mul (R.rankA.raw_nonneg _),
    ENNReal.mul_div_cancel_right
      (ENNReal.ofReal_pos.mpr (Realization.eyeUnit_pos ..)).ne' ENNReal.ofReal_ne_top]

theorem rank_len (hn : s.n ≠ 0) :
    R.rankA.raw (𝟙 v) = (s.sense.len Y).toReal := by
  rw [← s.rank_len_en X v r Y e hn, ENNReal.toReal_ofReal (R.rankA.raw_nonneg _)]

end Sonde

namespace WX.Box

variable {C : Context} {W : WX C} (x : W.Box)

abbrev reads (s : W.Probe) : Obj s.sense.P :=
  (Γ (s.sense.slot (x.w s.i) (s.cuts W.dial x.ps))).obj
    (STw.ofTT _ (x.d.eval s.i))

variable {x} (hs : x.Solid) (s : W.Probe)
include hs

theorem concentrated_sensor
    (h : Concentrated x.slot x.d) :
    Concentrated (s.sense.slot (x.w s.i) (s.cuts W.dial x.ps))
      (STw.ofTT _ (x.d.eval s.i)) :=
  (hs.test s).conc h

theorem rank_sensor (hn : s.n ≠ 0) {v : Raw C.R.A}
    (r : RepBy ((Obj.change (VP.eval s.i)).obj x.sec) v) :
    C.R.rankA.raw (𝟙 v) = (s.sense.len (x.reads s)).toReal :=
  s.rank_len x.sec v r (x.reads s) ((hs.test s).app x.d) hn

end WX.Box

namespace GM

variable {I : Type} [LinearOrder I] (p : Nat.Primes)

theorem meanMatrix (x : Wrd I) (D : TT I) :
    Sense.meanMatrix x (STw.ofTT p D) = mat (Letter.mean p) x D := by
  ext i j
  obtain rfl | h := eq_or_ne i j
  · simp [Sense.meanMatrix, diag, Twist.width, WW.bias, add_assoc]
  · simp [Sense.meanMatrix, Twist.rrMatrix_off _ h, off _ _ _ h, h]

end GM

namespace WX
variable {C : Context} {W : WX C}

theorem Box.rank_full {x : W.Box} (hs : x.Solid) (s : W.Probe) (hn : s.n ≠ 0)
    {c : ℝ} (hp : Sense.Pruning (s.cuts W.dial x.ps) ∅ c)
    {v : Raw C.R.A} (r : RepBy ((Obj.change (VP.eval s.i)).obj x.sec) v) :
    C.R.rankA.raw (𝟙 v) = Fintype.card (x.w s.i).ι * c / C.R.b ^ Fintype.card W.I :=
  (rank_sensor hs s hn r).trans (s.sense.len_slot_full _ hn hp _)

theorem rank_formulaCore
    {x : W.α → Wrd W.I} {d : W.T} (hx : W.Valid x)
    (hc : Concentrated (W.XG (.clear _) x) d)
    (i : W.α) (hd : (d.eval i).twist.graph.IsAcyclic)
    {v : Raw C.R.A} (r : RepBy
      ((Obj.change (VP.eval i)).obj ((Γ (W.XG (.clear _) x)).obj d)) v)
    (p : Nat.Primes) :
    C.R.rankA.raw (𝟙 v) =
      GM.val C.R.b (Letter.mean p) (x i) (d.eval i) := by
  let y : W.Box := ⟨⟨x, []⟩, d⟩
  have hs : y.Solid := W.station.slotNil hx
  let s : W.Probe := Sonde.mk i p 1
  let D := STw.ofTT p (d.eval i)
  have hcs : Concentrated (s.sense.X (x i)) D :=
    Box.concentrated_sensor hs s hc
  have hd' : D.twist.graph.IsAcyclic := hd
  have hn : s.n ≠ 0 := one_ne_zero

  refine (Box.rank_sensor hs s hn r).trans
    ((s.sense.len_sections_rr (x i) hn hcs hd').trans ?_)
  change Fintype.card (x i).ι * (Sense.meanMatrix (x i) (STw.ofTT p (d.eval i))).det /
    C.R.b ^ Fintype.card W.I = _
  rw [GM.meanMatrix, GM.val_eq]

end WX

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
