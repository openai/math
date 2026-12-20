module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.Base
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Base

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF
open Sheet

variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} (F : PhaseRF W P G)

structure Valid : Prop extends F.Base where
  rf : F.fam.WeakRF P
  specializable {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) (B w)
      {m} (hm : MeasurableSet m) :
    (W.place p).Specializable d (F.fam.S B w) (F.fam.S B w) (F.proj B w m)

/-- Specialized projector (at a reduction of duration `d`). -/
def loc (p : Nat.Primes) (d : ℝ) (B : Box) (w : ℝ) (m : Set (Z G)) : W.C.Arr :=
  (W.place p).shadow d (F.fam.S B w) (F.fam.S B w) (F.proj B w m)

theorem loc_on (p d B w m) :
    F.loc p d B w m :ₒ (W.place p).red d (F.fam.S B w) ⟶ (W.place p).red d (F.fam.S B w) :=
  (W.place p).shadow_on ..

@[simp]
theorem src_loc (p d B w m) :
    (F.loc p d B w m).src = (W.place p).red d (F.fam.S B w) := (F.loc_on ..).1

@[simp]
theorem tgt_loc (p d B w m) :
    (F.loc p d B w m).tgt = (W.place p).red d (F.fam.S B w) := (F.loc_on ..).2

theorem Valid.specializes {F} (hF : Valid (W := W) (P := P) (G := G) F)
    {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) (B w)
    {m} (hm : MeasurableSet m) :
    (W.place p).Specializes d (F.fam.S B w) (F.fam.S B w)
      (F.proj B w m) (F.loc p d B w m) :=
  (hF.specializable hp hd B w hm).specializes

variable [EvalTheory]

/-- Crossing compatibility up to an arrow of zero evaluated length. -/
structure Transport (R : Rotation (W.evalBase P) G) : Prop where
  loc_cross {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) (ω : (W.place p).Ev)
      {B A : Box} (hc : Box.Cross p d B A) {n : ℤ}
      (hn : A.translate (n * logPrime p) ≤ B)
      (w : ℝ) {m} (hm : MeasurableSet m) :
    ω.len.arr (F.loc p d A w m ⊚ F.fam.cross p d B A w -
      F.fam.cross p d B A w ⊚
        F.loc p d B w ((· * (R.α ⟨⟨p,hp⟩, ω⟩ ^ n)⁻¹) ⁻¹' m)) = 0

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
