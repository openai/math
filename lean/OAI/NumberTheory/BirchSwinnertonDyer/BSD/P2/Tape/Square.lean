module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Intersection
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic

/-!
# Squares of regular increments and their length spectra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open H Rx _root_.CategoryTheory CategoryTheory
open Filter

namespace Tape

universe u
variable {A : Arith.{u}}
variable {F : Level} {W : ℝ} {D P Q R S : Rx}

structure Square (F : Level) (W : ℝ) (D P Q : Rx) : Prop where
  prior : D.Reg F
  left : P.Reg F
  right : Q.Reg F
  apart : P ⊓ Q = 0
  wide : (D + P + Q).mu < W

/-- Sum of the two kernels in the square, presenting the torsion contact quotient. -/
def sumKernel [Shifts A] (T : Tape A) (W : ℝ) (D P Q : Rx) : Subobject (T.obj W) :=
  T.lat W (D + P) ⊔ T.lat W (D + Q)

/-- Length spectrum of a square (local lengths at the places). -/
def placeLen [Shifts A] (T : Tape A) (W : ℝ) (D P Q : Rx) (v : Place F) : ℝ :=
  (A.shiftAt F v).localGap (T.lat W D) (T.sumKernel W D P Q)

lemma sumKernel_comm [Shifts A] (T : Tape A) (W : ℝ) (D P Q : Rx) :
    T.sumKernel W D P Q = T.sumKernel W D Q P := sup_comm ..

lemma placeLen_comm [Shifts A] (T : Tape A) (W : ℝ) (D P Q : Rx) (v : Place F) :
    T.placeLen W D P Q v = T.placeLen W D Q P v := by
  rw [placeLen, sumKernel_comm]; rfl

lemma placeLen_nonneg [Shifts A] (T : Tape A) (W : ℝ) (D P Q : Rx) (v : Place F) :
    0 ≤ T.placeLen W D P Q v :=
  Shift.localGap_nonneg ..

namespace Square

lemma symm (h : Square F W D P Q) : Square F W D Q P :=
  ⟨h.prior, h.right, h.left, (inf_comm ..).trans h.apart,
    by rw [add_right_comm]; exact h.wide⟩

lemma smaller (h : Square F W D P Q) (hr : R.Reg F) (hs : S.Reg F)
    (u : R ≤ P) (v : S ≤ Q) : Square F W D R S :=
  ⟨h.prior, hr, hs, apart_smaller hr.nonneg hs.nonneg u v h.apart,
    (mu_mono (add_le_add (add_le_add le_rfl u) v)).trans_lt h.wide⟩

lemma wide_left (h : Square F W D P Q) : (D + P).mu < W :=
  (mu_mono (le_add_of_nonneg_right h.right.nonneg)).trans_lt h.wide

lemma wide_prior (h : Square F W D P Q) : D.mu < W :=
  (mu_mono (le_add_of_nonneg_right h.left.nonneg)).trans_lt h.wide_left

lemma first (h : Square F W D (P + R) Q) (hp : P.Reg F) (hr : R.Reg F) :
    Square F W D P Q :=
  h.smaller hp h.right (le_add_of_nonneg_right hr.nonneg) le_rfl

lemma second (h : Square F W D (P + R) Q) (hp : P.Reg F) (hr : R.Reg F) :
    Square F W (D + P) R Q :=
  ⟨h.prior.add hp, hr, h.right,
    (h.smaller hr h.right (le_add_of_nonneg_left hp.nonneg) le_rfl).apart,
    by rw [add_assoc D]; exact h.wide⟩

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]

lemma le_left (h : Square F W D P Q) : T.lat W (D + P) ≤ T.lat W D :=
  T.lat_antitone W h.prior.mixed (h.prior.add h.left).mixed (le_add_of_nonneg_right h.left.nonneg)

lemma sum_le (h : Square F W D P Q) : T.sumKernel W D P Q ≤ T.lat W D :=
  sup_le (h.le_left T) (h.symm.le_left T)

lemma meet (h : Square F W D P Q) :
    T.lat W (D + P) ⊓ T.lat W (D + Q) = T.lat W (D + P + Q) := by
  rw [← T.lat_sup W (h.prior.add h.left).mixed (h.prior.add h.right).mixed, ← add_sup,
      add_assoc, ← inf_add_sup P Q, h.apart, zero_add]

lemma sum_anti (h : Square F W D P Q) (k : Square F W D R S)
    (r : R ≤ P) (s : S ≤ Q) :
    T.sumKernel W D P Q ≤ T.sumKernel W D R S :=
  sup_le_sup
    (T.lat_antitone W (k.prior.add k.left).mixed (h.prior.add h.left).mixed (add_le_add le_rfl r))
    (T.lat_antitone W (k.prior.add k.right).mixed (h.prior.add h.right).mixed (add_le_add le_rfl s))

lemma sum_first (h : Square F W D (P + R) Q) (hp : P.Reg F) (hr : R.Reg F) :
    T.lat W (D + P) ⊔ T.sumKernel W D (P + R) Q = T.sumKernel W D P Q := by
  rw [sumKernel, ← add_assoc, ← sup_assoc, sup_eq_left.mpr ((h.second hp hr).le_left T)]
  rfl

lemma sum_second (h : Square F W D (P + R) Q) (hp : P.Reg F) (hr : R.Reg F) :
    T.lat W (D + P) ⊓ T.sumKernel W D (P + R) Q = T.sumKernel W (D + P) R Q := by
  rw [sumKernel, ← add_assoc, inf_comm, sup_inf_assoc_of_le _ ((h.second hp hr).le_left T),
      inf_comm, (h.first hp hr).meet T]
  rfl

variable [T.Detection]

lemma full (h : Square F W D P Q) :
    liftCut (T.lat W D) ≤ liftCut (T.sumKernel W D P Q) :=
  (T.liftCut_lat W h.prior.mixed).le.trans
    (T.lat_contact h.prior.mixed h.left.mixed h.right.mixed h.apart h.wide).1.ge

lemma total (h : Square F W D P Q) :
    dgap (T.lat W D) (T.sumKernel W D P Q) = P.contact Q := by
  rw [dgap_of_le (h.sum_le T)]
  exact (T.lat_contact h.prior.mixed h.left.mixed h.right.mixed h.apart h.wide).2

lemma len_add (h : Square F W D (P + R) Q) (hp : P.Reg F) (hr : R.Reg F) (v : Place F) :
    T.placeLen W D (P + R) Q v = T.placeLen W D P Q v + T.placeLen W (D + P) R Q v := by
  simp only [placeLen]
  rw [← h.sum_first T hp hr, ← h.sum_second T hp hr, Shift.localGap_inf]
  exact Shift.localGap_filtration _ ((h.first hp hr).le_left T) (h.full T)

lemma len_le (h : Square F W D P Q) (v : Place F) :
    T.placeLen W D P Q v ≤ P.contact Q :=
  (Shift.localGap_le _ (h.full T)).trans_eq (h.total T)

lemma len_mono (h : Square F W D P Q) (k : Square F W D R S)
    (r : R ≤ P) (s : S ≤ Q) (v : Place F) :
    T.placeLen W D R S v ≤ T.placeLen W D P Q v :=
  Shift.localGap_right _ (h.full T) (h.sum_anti T k r s)

lemma len_summable (h : Square F W D P Q) :
    Summable (T.placeLen W D P Q : Place F → ℝ) :=
  Arith.summable_localGap F (h.full T)

lemma len_tsum_le (h : Square F W D P Q) :
    ∑' v : Place F, T.placeLen W D P Q v ≤ P.contact Q :=
  (Arith.tsum_localGap_le F (h.full T)).trans_eq (h.total T)

end Square

end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
