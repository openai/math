module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.BootPlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeVoltage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.ShowStd

/-!
# The boot plan, assembled

We obtain the optical request from the kinematic/stress-symbol
bank (Cc4) and the circuit layout. Gate order is arbitrary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
noncomputable section

section

/-- Additional symbol specifications for the boot plan. -/
public class BootStrong [BootPlan] : Prop where
  strong (j) : Cc.Strong (BootPlan.bank j) j

namespace MakeBootPlan
open scoped Ultra.ShowStd Ultra.UPar

open Code Hb CPU Ultra
open scoped ContDiff

/-! ## A spare transverse slot -/

/-- A logic gate has full rank even when any one of its inputs
is replaced with its output. -/
lemma indepReserve {P : Cc.Pattern} (hp : P.Good false) (i)
    {r : ℝ} (hr : r ≠ 0) :
    LinearIndependent ℝ (Function.update (fun j => P.phase (some j)) i
      (r • P.phase none)) := by
  apply (hp.indep rfl).update
  refine ⟨r⁻¹, mem_nonZeroDivisors_iff_ne_zero.mpr (inv_ne_zero hr),
    Finsupp.equivFunOnFinite.symm sign, mem_nonZeroDivisors_iff_ne_zero.mpr ?_, ?_⟩
  · change sign i ≠ 0
    unfold sign
    split
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  · rw [inv_smul_smul₀ hr, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    · exact (hp.balance rfl).symm
    · exact fun _ => zero_smul _ _

/-! ## Lens -/

/-- The initial (untrimmed) prescription is nonnegative and vanishes at zero. -/
lemma linkTarget {D : ℕ} (hD : D ≠ 0) (eD : Even D) (m : ℕ) :
    LinkTarget (Focus.poly { D, m }) := by
  let f : V 3 → ℝ := Focus.poly { D, m }
  have hz : f 0 = 0 := by
    simp only [f, Focus.poly, focusBase, rad2, Pi.zero_apply, add_zero, sub_self,
      zero_div, zero_pow hD, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hp (x) : 0 ≤ f x := by
    simp only [f, Focus.poly, focusBase, rad2, add_zero, zero_mul]
    have em : Even (2*m) := even_two_mul m
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (eD.pow_nonneg _) (eD.pow_nonneg _))
      (eD.pow_nonneg _)) (eD.pow_nonneg _))
      (mul_nonneg (em.pow_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hm : IsLocalMin f 0 := Filter.Eventually.of_forall fun x => hz.le.trans (hp x)
  refine ⟨?_, hz, hm.fderiv_eq_zero⟩
  unfold Focus.poly focusBase rad2
  simp only [zero_mul, add_zero]
  fun_prop

/-! ## Request with a bank parameter -/

variable [Built] [WriterMap]

public def request (b : Cc.Bank) : Hy Plan where
  circuit := CPU.circuit
  design := {
    J := Param.J
    rate := bridgeRate
    gap := Param.ι ^ 2
    phase := fun g i => phaseRatio g i • (b (gateKey g)).phase i
    order := CPU.circuit.gates.toList.idxOf
    target := fun e => Focus.poly { D := Param.D, m := Param.apM (layout.lens e) }
  }

lemma std_request [BuiltOK] [WriterOK] (b) : Std Param.YY (request b) := by
  unfold request CPU.circuit
  show_std [std_bridgeRate, BuiltOK.std_layout, std_phaseRatio, std_gateKey]

section

variable [UIdx] {b : Cc.Bank}

lemma phaseIn (b) (g) (i : Fin 4) :
    (request b).design.phase g (some i) = (b (gateKey g)).phase (some i) :=
  one_smul ℝ _

lemma reserve (hb : b.Good) (g) (hg : g ∈ (request b).circuit.emitters) (i) :
    LinearIndependent ℝ
      (Function.update (fun j => (request b).design.phase g (some j)) i
        ((request b).design.phase g none)) := by
  have eg : g.Emits := ((request b).circuit.mem_emitters.mp hg).2
  have hp : (b (gateKey g)).Good false := by
    rw [gateKey_of_emits g eg]
    exact hb none
  simp only [phaseIn]
  exact indepReserve hp i (phaseRatio_pos g none).ne'

lemma write (hb : b.Good) (g) (hg : g ∈ (request b).circuit.writes) :
    WriteData (fun i => (request b).design.phase g (some i)) := by
  simp only [phaseIn]
  rw [gateKey_of_write g ((request b).circuit.mem_writes.mp hg).2]
  exact ((hb (some (gateAxis g))).wr rfl).2.2

lemma null (hb : b.Good) (g) (i) :
    PastNull ((request b).design.phase g i) := by
  have h := (hb (gateKey g)).null i
  change PastNull (phaseRatio g i • (b (gateKey g)).phase i)
  refine ⟨mul_pos (phaseRatio_pos g i) h.1, ?_⟩
  rw [bil_smul_smul, h.2, mul_zero]

lemma sep (hb : b.Good) (g) (i j) (hij : i ≠ j) :
    bil (eta 4) ((request b).design.phase g i) ((request b).design.phase g j) < 0 := by
  have h := (hb (gateKey g)).sep i j hij
  change bil (eta 4) (phaseRatio g i • (b (gateKey g)).phase i)
    (phaseRatio g j • (b (gateKey g)).phase j) < 0
  rw [bil_smul_left, bil_smul_right]
  exact mul_neg_of_pos_of_neg (phaseRatio_pos g i)
    (mul_neg_of_pos_of_neg (phaseRatio_pos g j) h)

end

omit [Built] [WriterMap] in
lemma gateOrder (s : Finset Gate) :
    Set.InjOn (fun g => s.toList.idxOf g) ↑s := by
  intro x hx y hy he
  exact (List.idxOf_inj (Finset.mem_toList.mpr hx)).mp he

lemma good_request [BuiltOK] {b : Cc.Bank} (hb : b.Good) :
    Ev ((request b).design.Good (request b).circuit Param.Λ) := by
  have h : Ev (2 ≤ Param.J ∧ 0 < Param.D ∧
      0 < Param.ι ^ 2 ∧ Param.ι ^ 2 < Param.Λ / 100) := by upar
  filter_upwards [BuiltOK.valid, bridgeRate_bounds, h]
    with i hv hr h
  exact {
    valid := hv.toValid
    J := h.1
    rate n _ := ⟨(hr n).1, (hr n).2.1⟩
    gap := h.2.2
    order := gateOrder _
    null g _ i _ := null hb g i
    sep g _ i j _ _ := sep hb g i j
    write := write hb
    target _ _ := linkTarget h.2.1.ne' (even_two_mul _) _
  }

end MakeBootPlan

/-! ## Pick the bank once and for all -/

open CPU MakeBootPlan

variable [Cc.SymbolAPI] [Built] [WriterMap]

@[instance_reducible, expose]
public def makeBootPlan : BootPlan where
  plan := request Cc.SymbolAPI.bank.choose
  bank := Cc.SymbolAPI.bank.choose

attribute [local instance] makeBootPlan

public theorem makeBootPlanOK [BuiltOK] [WriterOK] : @BootPlanOK makeBootPlan :=
  let hb := Cc.SymbolAPI.bank.choose_spec.1
  { std := std_request _
    good := good_request hb
    J := .of_forall fun {_} => rfl
    patterns := hb
    reserve := .of_forall fun {_} => reserve hb }

public theorem makeBootSpecs : @BootSpecs makeBootPlan _ _ :=
  { circuit := .of_forall fun {_} => rfl
    phase := .of_forall fun {_} _ _ => rfl
    gap := .of_forall fun {_} => rfl
    rate := .of_forall fun {_} => rfl
    target := .of_forall fun {_} => rfl }

public theorem makeBootStrong : @BootStrong makeBootPlan :=
  ⟨Cc.SymbolAPI.bank.choose_spec.2⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.makeBootPlan
  SmoothBranching.Cal.makeBootPlanOK SmoothBranching.Cal.makeBootSpecs SmoothBranching.Cal.makeBootStrong

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
