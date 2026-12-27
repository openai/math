module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mirror
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mirror
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsAvail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# Weave effects on tests and slots

A weave also gives an iso at the sensor, so sensor regularity is
preserved.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]

namespace Sense

variable {p : Nat.Primes} (S : Sense R p I) {x y : Wrd I} (w : WW.Weave x y)

private abbrev fee : STw.ofTT p (WOp.weave w).cost = 0 := by simp

private abbrev weave00 : Sat (S.X x) (S.X y) 0 :=
  ((WOp.weave w).evalX S).relax (fee w).le

private lemma mirror00 (v : Pt (S.X x)) :
    S.Mirror v (v.ap (S.weave00 w).nat) w.e := by
  rw [Sat.ap_nat]
  have e : ((WOp.weave w).evalX S).pt v = (S.weave00 w).pt v :=
    Pt.eq_of_le (Sat.pt_relax ..) (by simp)
  rw [← e]
  exact WOp.mirror_coeff _ ((WOp.weave_avail w).ready S) _ (w.mat_apply) v

private lemma weave00_cancel :
    (S.weave00 w).nat ≫ (S.weave00 w.symm).nat = 𝟙 _ := by
  have a := S.isPMat x
  suffices Sat.ofNat ((S.weave00 w).nat ≫ (S.weave00 w.symm).nat) =
      Sat.ofNat (𝟙 _) by
    simpa only [Sat.nat_ofNat] using congrArg Sat.nat this
  refine Sat.ext_pt a.toIsSheaf a.toIsSheaf a.spannedHigh a.spannedHigh (fun v => ?_)
  rw [Sat.pt_ofNat, Sat.pt_ofNat, Pt.ap_id, Pt.ap_comp]
  exact (S.mirror00 w.symm _).unique (S.mirror00 w v).symm

/-- Coordinate permutation at the sensor. -/
def weaveIso : S.X x ≅ S.X y where
  hom := (S.weave00 w).nat
  inv := (S.weave00 w.symm).nat
  hom_inv_id := S.weave00_cancel w
  inv_hom_id := S.weave00_cancel w.symm

lemma weaveIso_mirror (v : Pt (S.X x)) :
    S.Mirror v (v.ap (S.weaveIso w).hom) w.e :=
  S.mirror00 w v

end Sense

namespace Station
variable {α : Type} {b : Log.Budget α} {A : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial b I T} {S : Station R A D} [S.Standard] {ps : List (Cut T)}
variable {x y : α → Wrd I}

lemma Slot.via_weave (hx : S.Slot ps x) (hy : S.Valid y) (w : ∀ i, WW.Weave (x i) (y i)) :
    S.Slot ps y :=
  ⟨hy,hx.reg.of_iso (S.weaveIso hx.valid hy w),
    fun s => (hx.regSense s).of_iso (s.sense.weaveIso (w s.i))⟩

variable (S) (hx : S.Valid x) (hy : S.Valid y) (w : ∀ i, WW.Weave (x i) (y i))
variable (s : Sonde R b A)

lemma weave_natRel :
    ((S.scan hx).test s).NatRel ((S.scan hy).test s)
      (S.weaveMap w) (s.sense.weaveIso (w s.i)).hom :=
  (((S.weave hx hy w).has.relX s).relax le_rfl
    (Sense.fee _).le (.zero _)).nat

lemma weave_mirror (v : Pt (S.X x)) :
    s.sense.Mirror (((S.scan hx).test s).pt v)
      (((S.scan hy).test s).pt (v.ap (S.weaveMap w))) (w s.i).e := by
  rw [← (S.weave_natRel hx hy w s).pt]
  exact s.sense.weaveIso_mirror ..

end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
