module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Splitting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Square.Places
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Good.GoodWalk


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape

open H Splitting _root_.CategoryTheory CategoryTheory

variable {A : Arith} [Shifts A] (T : Tape A) {F : Level} {ι : Type*}

/-- Joint kernel inside prior lattice. -/
def jointKernel (s : Finset ι) (w : ι → Place F) (W : ℝ) (D P : Rx)
    (Q : ι → Rx) : Subobject (T.obj W) :=
  joint s w (T.lat W D) (fun i ↦ T.sumKernel W D P (Q i))

/-- Selection of place restrictions (on one tape). -/
structure Selection (s : Finset ι) (w : ι → Place F) (W : ℝ) (D P : Rx)
    (Q : ι → Rx) : Prop where
  inj : Set.InjOn w s
  prior : D.Reg F
  left : P.Reg F
  square : ∀ i ∈ s, Square F W D P (Q i)

variable {s : Finset ι} {w : ι → Place F} {W : ℝ} {D P R : Rx} {Q : ι → Rx}

namespace Selection

lemma first (h : Selection s w W D (P + R) Q) (hp : P.Reg F) (hr : R.Reg F) :
    Selection s w W D P Q :=
  ⟨h.inj, h.prior, hp, fun i hi ↦ (h.square i hi).first hp hr⟩

lemma second (h : Selection s w W D (P + R) Q) (hp : P.Reg F) (hr : R.Reg F) :
    Selection s w W (D + P) R Q :=
  ⟨h.inj, h.prior.add hp, hr, fun i hi ↦ (h.square i hi).second hp hr⟩

variable [H.Good A] [T.Good] [T.Detection]

section
variable (h : Selection s w W D P Q)
include h

lemma admits : Admits s w (T.lat W D) (fun i ↦ T.sumKernel W D P (Q i)) :=
  ⟨h.inj, fun i hi ↦ (h.square i hi).full T⟩

omit [T.Detection] in
lemma le_prior : T.lat W (D+P) ≤ T.lat W D :=
  T.lat_antitone W h.prior.mixed (h.prior.add h.left).mixed
    (le_add_of_nonneg_right h.left.nonneg)

lemma gap :
    dgap (T.lat W D) (T.jointKernel s w W D P Q) =
      ∑ i ∈ s, P.localContact (Q i) (w i) := by
  have := H.Good.walk A
  exact ((h.admits T).gap le_rfl).trans (Finset.sum_congr rfl
    fun i hi ↦ (h.square i hi).placeLen_eq T (w i))

/-- Local annihilation by a shift for each place gives annihilation
of the joint quotient by the combined shift. -/
lemma pay (d : ι → Depth A) (paid : ∀ i ∈ s,
    (A.shiftAt F (w i)).localGap ((d i).onSub (T.lat W D)) (T.sumKernel W D P (Q i)) = 0) :
    (∑ i ∈ s, d i).onSub (T.lat W D) ≤ T.jointKernel s w W D P Q := by
  have := H.Good.walk A
  apply (h.admits T).inside (Depth.onSub_le ..)
  intro i hi
  refine le_antisymm (le_trans ?_ (paid i hi).le) (Shift.localGap_nonneg ..)
  have le : d i ≤ ∑ j ∈ s, d j := Finset.single_le_sum (fun _ _ ↦ Depth.nonneg _) hi
  refine Shift.localGap_left _ ?_ (Depth.onSub_anti le _)
  rw [Depth.liftCut_onSub]
  exact (h.square i hi).full T

end

lemma above (h : Selection s w W D (P + R) Q) (hp : P.Reg F) (hr : R.Reg F) :
    T.lat W (D+P) ⊔ T.jointKernel s w W D (P+R) Q = T.jointKernel s w W D P Q := by
  have := H.Good.walk A
  rw [jointKernel, (h.admits T).joint_sup ((h.first hp hr).le_prior T)]
  exact joint_congr (fun i hi ↦ (h.square i hi).sum_first T hp hr)

lemma below (h : Selection s w W D (P + R) Q) (hp : P.Reg F) (hr : R.Reg F) :
    T.lat W (D+P) ⊓ T.jointKernel s w W D (P+R) Q = T.jointKernel s w W (D+P) R Q := by
  have := H.Good.walk A
  rw [jointKernel, (h.admits T).joint_inf ((h.first hp hr).le_prior T)]
  exact joint_congr (fun i hi ↦ (h.square i hi).sum_second T hp hr)

end Selection

/-- Recover the contact as the direct sum (kernel statement). -/
lemma Square.joint_all [H.Good A] [T.Good] [T.Detection] {q : Rx}
    (h : Square F W D P q) (V : Finset (Place F))
    (off : ∀ v ∉ V, P.localContact q v = 0) :
    T.jointKernel V id W D P (fun _ ↦ q) = T.sumKernel W D P q := by
  have := H.Good.walk A
  apply joint_exhausted (Function.injective_id.injOn) (h.full T) (h.sum_le T)
  refine HasSum.unique ?_ (h.exhausted T)
  refine hasSum_sum_of_ne_finset_zero (fun v hv ↦ ?_)
  exact (h.placeLen_eq T v).trans (off v hv)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
