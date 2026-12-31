module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Plan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Low
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Reduced
import OAI.NumberTheory.Langlands.BlochKato.TP.Rays
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Trial variables

The denominator is the sum of the tiny root variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA

variable {ι T : Type} [Fintype ι] {b : T → Plain ι} {eqs : Set (Word T)}

structure Experiment (O : Pre b eqs) (D : Test ι T True)
    (J : Finset (Request T D.s.index)) extends Plan b D J where
  closed : O.M.B.Closed

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Experiment

variable {ι T : Type} [Fintype ι] {b : T → Plain ι} {eqs : Set (Word T)}
    {O : Pre b eqs} {D : Test ι T True} {J : Finset (Request T D.s.index)}
    (p : Experiment O D J)

abbrev Var (_ : Experiment O D J) := D.s.index → O.X × O.X

def high (i) := O.M.B.wire (p.root i).I (p.root i).p

def lowAux (i) := auxiliary O.M.B p.toWindow (D.k i)

def domain : Set p.Var := {y | ∀ i, (y i).1 ∈ p.high i ∧ (y i).2 ∈ p.lowAux i}

def h (y : p.Var) (i) := (y i).1 ^ (p.root i).n

def d (y : p.Var) := ∑ i, (y i).1

def x (y : p.Var) (i) := p.h y i + (y i).2

def z (y : p.Var) (t) (k) := num O.M (p.d y) (p.x y) t k

def resid (i) (y : p.Var) := residual O.M.B (p.d y) (p.x y i) (D.k i)

theorem d_smul (m : O.E.M) (y) : p.d (m • y) = m • p.d y := by
  rw [d,d,Finset.smul_sum]
  rfl

theorem x_smul (m : O.E.M) (y) : p.x (m • y) = m • p.x y := by
  funext i
  rw [Pi.smul_apply,x,x,smul_add,h,h,← pow_smul]
  rfl

theorem z_smul (m : O.E.M) (y) (t k) : p.z (m • y) t k = m • p.z y t k := by
  rw [z,d_smul,x_smul,num_smul]
  rfl

theorem resid_smul (i) (m : O.E.M) (y) : p.resid i (m • y) = m • p.resid i y := by
  rw [resid,d_smul,x_smul,Pi.smul_apply,residual_smul]
  rfl

variable {y : p.Var}

theorem d_mem (hy : y ∈ p.domain) :
    p.d y ∈ O.M.B.wire p.den p.slack :=
  sum_mem (fun i _ => O.M.B.wire_mono (p.band i) (p.cheap i) (hy i).1)

theorem d_pos (hy : y ∈ p.domain) : Positive O.M.B.toSpectrum (p.d y) :=
  ⟨p.den,p.apos,(p.d_mem hy).1⟩

private theorem d_slice (hy : y ∈ p.domain) (i) :
    O.M.B.slice (p.root i).I (p.d y) = (y i).1 := by
  rw [d,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact (hy i).1.1
  intro j _ hn
  rcases p.separated hn with le | le
  · exact O.M.B.slice_zero_of_below ((O.M.B.below_of_mem_part (hy j).1.1).mono le)
  · exact O.M.B.slice_zero_of_above ((O.M.B.above_of_mem_part (hy j).1.1).mono le)

theorem active (hy : y ∈ p.domain) (ne : y ≠ 0) (ok : ∀ i, p.resid i y = 0) :
    ¬ ∀ i, p.d y * p.h y i = 0 := by
  intro bad
  have de : p.d y = 0 := by
    apply O.valid.reduced
    conv_lhs => lhs; rw [d]
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => reduced_cancel O.valid.reduced ((mul_comm _ _).trans (bad i))
  apply ne
  funext i
  have fst : (y i).1 = 0 := by rw [← p.d_slice hy,de,map_zero]
  refine Prod.ext fst (show (y i).2 = 0 from O.valid.reduced _ ?_)
  apply auxiliary_silent (hy i).2
  have g := ok i
  rwa [resid,de,x,h,fst,zero_pow (p.root i).hn.ne',zero_add] at g

private theorem power {X U : Type} [CommRing X] [AddCommGroup U] [Lattice U]
    {B : Budget X U} {I : Band} {c x} (hx : x ∈ B.wire I c)
    (n : ℕ) (hn : 0 < n) : x^n ∈ B.wire (I.stretch n hn) (n • c) := by
  induction n, hn using Nat.le_induction with
  | base => rwa [I.stretch_one,Nat.succ_eq_add_one,zero_add,one_smul,pow_one]
  | succ n hn ih =>
    rw [I.stretch_add n 1 hn Nat.zero_lt_one,I.stretch_one,pow_succ,succ_nsmul]
    exact B.mul_mem_wire ih hx

theorem h_mem (hy : y ∈ p.domain) (i) :
    p.h y i ∈ O.M.B.wire (D.k i).P.band (D.k i).P.box := by
  rw [← (p.root i).band,← (p.root i).box]
  exact power (hy i).1 _ (p.root i).hn

theorem prop (hy : y ∈ p.domain) (i) :
    Good O.M.B p.toWindow (p.d y) (p.h y i) (y i).2 (D.k i) :=
  good p.closed (p.d_mem hy) (p.h_mem hy i) (hy i).2

theorem slice (hy : y ∈ p.domain) (i) :
    O.M.B.slice (D.k i).P.band (p.x y i) = p.h y i :=
  (p.prop hy i).slice

theorem estimate (hy : y ∈ p.domain) (t k) :
    Estimate O.M.B (charge b (fun i => bound (D.k i)) (pad (1/2)) t k) (p.z y t k) :=
  estimate_num O ⟨(p.d_pos hy).bounded,O.M.B.box_mono p.slack_le (p.d_mem hy).2⟩
    (fun i => ⟨(p.prop hy i).pos.bounded,(p.prop hy i).cheap⟩) t k

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Experiment
