module

public import OAI.NumberTheory.Langlands.Base.LegMatch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BraidOps
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Pitch markers from pair apex tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Profile Filter _root_.MeasureTheory

variable {B : Base} {F : GField} [IsCompactLie F.G]
    {L : ℝ} {t : Tape B.P L} {p : Nat.Primes}

/-- Apex holds with an emitting intersection test; the extreme values
0 and full length give lower or upper duration on receiving side. -/
def RelayWidth (l : t.Label F.G) (p : Nat.Primes) (e : (B.prime p).Eval) : Prop :=
  ∀ w, 0 ≤ w → ∃ r m,
    Price.PairApex r (logPrime p) (Price.coeff (B.sector p e F)) (Price.Fits w) m ∧
    ∀ A C, l.BraidOK w 0 A C →
    ∀ X Y, l.kernel w A = l.kernel w X → l.kernel w C = l.kernel w Y → X.mass ≤ w →
    ∀ s, 0 ≤ s →
    (s * (r * X.mass) ≤ m s X Y → e.Lower (l.mark w A C) s) ∧
    (m s X Y ≤ 0 → e.trace (l.mark w A C).quot s = 0)

variable {l : t.Label F.G} {e : (B.prime p).Eval}
  (g : l.Mechanic) (h : RelayWidth l p e)
variable [LengthComplete B.R.G]
include g h

private theorem test {w} {A C X Y}
    (ok : l.BraidOK w 0 A C)
    (ax : A.toFun =ᵐ[TimeGroup.kappa F.G] (X : Profile F.G))
    (cy : C.toFun =ᵐ[TimeGroup.kappa F.G] (Y : Profile F.G))
    {s} (hs : 0 ≤ s) :
    ((∀ r m, Price.PairApex r (logPrime p) (Price.coeff (B.sector p e F)) (Price.Fits w) m →
      Price.MatchTest r (Price.Fits w) m X Y s) → e.Lower (l.mark w A C) s) ∧
    ((∀ r m, Price.PairApex r (logPrime p) (Price.coeff (B.sector p e F)) (Price.Fits w) m →
      Price.BoundTest r (Price.Fits w) m X Y 0) → e.trace (l.mark w A C).quot s = 0) := by
  have hw := ok.start.w0
  have k := g.label.kernel_laws g.tape hw
  obtain ⟨r,m,a,b⟩ := h w hw
  have x : X.mass = A.mass := integral_congr_ae ax.symm
  have y : Y.mass = C.mass := integral_congr_ae cy.symm
  have xw := x.trans_le ok.single.broad.le
  have yw := y.trans_le ok.sw.single.broad.le
  have t := b A C ok X Y (k.of_ae_eq ax) (k.of_ae_eq cy) xw s hs
  constructor
  · intro z
    have i := z r m a 0 Step.zero
    rw [zero_add,zero_add] at i
    exact t.1 (i xw yw _ hs le_rfl)
  intro z
  have i := z r m a 0 Step.zero
  rw [zero_add,zero_add] at i
  apply t.2
  have fit : Price.Fits w (X+Y) := by
    rw [Price.Fits, mass_add,x,y,add_comm, ← mass_add, ← zero_add C]
    exact ok.broad.le
  simpa using i fit s hs

theorem RelayWidth.legMatch (pos : 0 < L) : LegMatch l p e where
  bandwidth := pos
  mult := g.tape.mult_pos
  slots := g.slots
  firm h := g.firm h.regular
  regular := g.step
  matched := by
    intro u j d a c w sep ha ac hd dl _ _ _ _ ok
    apply (test g h ok openLeg_ae_colored openLeg_ae_colored
      (mul_nonneg (sub_nonneg.mpr ac) (FinPlace.pitchWeight_nonneg _ j u))).1
    intro r m q
    simpa only [Price.leg, zero_add, Real.exp_zero, one_mul] using! q.depth 0 d 1 u j a c hd
      (le_of_lt (lt_min_iff.mp dl).1) (sep.imp_right Ne.symm) ha.le ac
  separated := by
    intro u d d' x a c w ha hc hd dl hd' dl' s _ _ _ _ ok t ht
    apply (test g h ok openLeg_ae_colored openLeg_ae_colored ht).2
    intro r m q
    simpa only [Price.leg, zero_add] using q.separated 0 d x d' 1 u a c hd
      (le_of_lt (lt_min_iff.mp dl).1) hd' (le_of_lt (lt_min_iff.mp dl').1) s ha.le hc.le

end OAI.NumberTheory.Langlands.Base
