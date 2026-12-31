module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.QuoteCaps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc.Extend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Edge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Damping.Wire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Endpoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.RackFlat

/-!
Price of an independent oscillator from the finite-wire calculation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

private theorem diagonal {M : Osc p L} (l : L) (h : M.delta = 0) (x y : Ix) :
    M.extract l y x 1 = if y = x then 1 else 0 := by
  have e (z : Ix) : M.powers l z = (MvPolynomial.monomial z) 1 := by
    simp only [Osc.powers, MvPolynomial.monomial_eq, map_one, one_mul]
    simp [Osc.power,h]
  have eq : M.powerIx y x = M.rowIx y x ↔ y = x := by
    rw [Finsupp.ext_iff,Finsupp.ext_iff]
    apply forall_congr'
    intro o
    simp only [Osc.powerIx_apply,Osc.rowIx_apply]
    split
    · rfl
    · exact eq_comm
  rw [Osc.extract_apply,Osc.ex_apply,e,one_mul,MvPolynomial.coeff_monomial]
  simp [eq]

open Classical in
private def delta (X : Space s) : ∀ i, X.basis i → X.basis i → QpBar p :=
  fun _ y x ↦ if y = x then 1 else 0

variable [Finite L] (c : LocalScene p N) (o : Var) {r : Port}

private abbrev level (n : ℕ) : Caps := (fun _ ↦ n, fun _ ↦ n)

private theorem one_wire [Process] [Helpers] (hr : r.Good) (n : ℕ) :
    c.frame.cap c.reader (Osc.single o r (0 : Signal p L)) noPenalty (level n) .one =
      Probe.scalar (c.reader.wire (c.frame.space n) r.lo r.hi
        (c.frame.scores n _ (r.inScore_continuous none))
        (c.frame.scores n _ (r.outScore_continuous none))) := by
  let X := c.frame.space n
  let A := Bundle.leaf X r.lo (c.frame.scores n _ (r.inScore_continuous none))
  let B := Bundle.leaf X r.hi (c.frame.scores n _ (r.outScore_continuous none))
  have v (L : Type) : Valid c.budget A B (N := N) .one (fun (_ : L) _ ↦ delta X) := by
    refine ⟨rfl,fun _ _ ↦ .forward ⟨rfl, ?_⟩ (fun _ _ ↦ (hr.active.1.trans hr.active.2).le)⟩
    refine c.budget.adm_mono c.budget.adm_bool (Eventually.of_forall ?_)
    rintro i _ ⟨y,x,rfl⟩
    unfold delta
    split <;> simp
  let Z : Signal p L := 0
  let M := Osc.single o r Z
  let e : Iso (c.frame.lhs M noPenalty (level n)) A :=
    c.frame.singleIso noPenalty (fun _ ↦ n) true o r Z
  let f : Iso (c.frame.rhs M noPenalty (level n)) B :=
    c.frame.singleIso noPenalty (fun _ ↦ n) false o r Z
  refine (Frame.cap_flat _ _ c.readerLaw (Osc.valid_single_zero hr) Stamp.legal_one rfl).2.symm.trans ?_
  refine Eq.trans (Helpers.iso c.readerLaw (v L) e f (.refl _) (fun _ _ _ ↦ Iff.rfl)
    (fun _ ↦ rfl) ?_).2 (plain c (v Unit))
  intro l t
  refine Eventually.of_forall fun i y x ↦ ?_
  change M.extract l (c.frame.foot M.dom (fun _ ↦ n) i y)
    (c.frame.foot M.dom (fun _ ↦ n) i x) 1 = delta X i (f.row i y) (e.row i x)
  rw [diagonal _ (by ext a; simp [M,Osc.single,Osc.make,Z]),
    c.frame.foot_single noPenalty _ false o r Z i y,
    c.frame.foot_single noPenalty _ true o r Z i x]
  unfold delta
  refine @if_congr _ _ _ _ (Classical.propDecidable _) _ _ _ _ ?_ rfl rfl
  exact (Finsupp.single_injective o).eq_iff.trans Fin.val_inj

public theorem solo [Process] [Helpers] (hr : r.Good) (hlt : r.bPower < r.bRow) :
    c.frame.quote c.reader (Osc.single o r (0 : Signal p L)) .one =
      Probe.scalar (cutPrice c.frame r) := by
  let M := Osc.single o r (0 : Signal p L)
  have eq : c.frame.quote c.reader M .one =
      ⨆ n, c.frame.cap c.reader M noPenalty (level n) .one := by
    refine le_antisymm (iSup_le fun q ↦ le_iSup_of_le (max (q.1 o) (q.2 o)) ?_)
      (iSup_le fun _ ↦ le_iSup_of_le _ le_rfl)
    exact Frame.cap_mono_of c.readerLaw (Osc.valid_single_zero hr) Stamp.legal_one
      (by simp [M]) (by simp [M]) .refl
  let a := (r.bRow - r.bPower) / (r.hi - r.lo)
  have htu := hr.active.1.trans hr.active.2
  have ha : 0 < a := div_pos (sub_pos.mpr hlt) (sub_pos.mpr htu)
  have total : (⨆ n, Damping.price c.frame (r.hi - r.lo) a n) = ↑(cutPrice c.frame r) := by
    rw [Damping.sup_price _ (sub_pos.mpr htu) ha]
    unfold cutPrice
    simp only [a, ← mul_div_assoc, one_div, inv_div]
  rw [eq, ← total, Probe.scalar_iSup]
  refine iSup_congr fun n ↦ (one_wire c o hr n).trans
    (congrArg _ (Damping.wire c htu ha _ _ ?_))
  intro i j
  simp only [Frame.scores,Port.inScore,Port.outScore,a]
  split <;> simp only [Port.rowScore,Port.powerScore] <;> ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
