module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullBox

/-! # Full tapes cannot be discounted -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

open MeasureTheory.Langlands

open Filter Topology Arith _root_.MeasureTheory

variable {R S : Arith} [Ambient R] [Ambient S]
  {P : PrimePlaces R} {Q : PrimePlaces S}
  {L : ℝ} {t : Tape P L} {u : Tape Q L}

omit [Ambient R] in
private lemma law (P : PrimePlaces R) (s) :
    (PrimeMotion.trivial P Unit s).law = fun _ => Measure.dirac 1 := by
  funext p
  change mapOrZero (fun _ => (1 : Unit)) (P.law p) = _
  rw [mapOrZero_eq_map measurable_const.aemeasurable]
  simp

variable [PNT.PrimeTheorem] [HaveTapeTransfer] [ModesTheory.{0}]

variable (ht : t.Valid) (hu : u.Valid) (eq : t.uses = u.uses)
include ht hu eq

lemma height_box_cross (A : Box L) {w} (h : A.mass < w) :
    ((t.T w).d (t.evG A w).ker).toReal / t.mult =
      ((u.T w).d (u.evG A w).ker).toReal / u.mult := by
  have a := ht.trivial_phase Unit
  have b := hu.trivial_phase Unit
  have hw := A.mass_pos.le.trans h.le
  let f : Profile Unit := A.profile
  have hf : f.mass < w := by rwa [Box.mass_profile]
  have i := a.spectral_energy.eq_spectralEnergy f.signal.isSignal f.signal.nonneg
  have j := b.spectral_energy.eq_spectralEnergy f.signal.isSignal f.signal.nonneg
  rw [law] at i j
  unfold PrimeMotion.trivial at i j
  rw [eq] at i
  have he : (t.trivialLabel Unit).source.height w f = (u.trivialLabel Unit).source.height w f := by
    rw [a.affine _ _ hf,b.affine _ _ hf,energyHeight,energyHeight,i,j]
  apply neg_injective
  rw [← a.label.kernel_profile ht hw, ← b.label.kernel_profile hu hw,
    ← neg_div, ← neg_div, ← Label.height_toReal ht hw, ← Label.height_toReal hu hw,he]

/-- An increasing, nonnegative discount against the box degrees
of a full tape must be zero; and the tape in question is also full. -/
theorem no_discount (mult : t.mult = u.mult) (full : t.Full)
    (disc : ∀ A w, (u.S A w).deg ≤ (t.S A w).deg)
    (fair : ∀ A {x y}, x ≤ y →
      (u.S A y).deg - (u.S A x).deg ≤ (t.S A y).deg - (t.S A x).deg) :
    (∀ A w, (u.S A w).deg = (t.S A w).deg) ∧ u.Full := by
  have he (A : Box L) {w} (hw : A.mass < w) :
      ((t.T w).d (t.evG A w).ker).toReal = ((u.T w).d (u.evG A w).ker).toReal := by
    have i := ht.height_box_cross hu eq A hw
    rwa [mult, div_left_inj' hu.mult_pos.ne'] at i
  have test (A) (w) := (disc A w).antisymm (show (t.S A w).deg ≤ _ from by
    apply sub_nonpos.mp
    refine ge_of_tendsto (full A) ?_
    filter_upwards [hu.evG_eventually_epic A, eventually_gt_atTop A.mass, eventually_ge_atTop w]
      with v epi high le
    have c := (u.T v).cokerDeg_nonneg (u.S A v) epi
    rw [hu.cokerDeg_ev _ (A.mass_pos.le.trans high.le),← he A high] at c
    linarith only [c,fair A le])
  refine ⟨test,fun A => (full A).congr' ?_⟩
  filter_upwards [eventually_gt_atTop A.mass] with w hw
  rw [test,he A hw]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
