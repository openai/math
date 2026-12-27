module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Contract.ContractAccess

/-!
## Integral support and reductions

We use the specialization of the digit criterion: to show support
of a tame integral operator, it suffices to test reductions along
an unbounded sequence, for instance at the powers of one fixed prime.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

variable (R : Realization) {S : Set ℝ}

/-- On integral operators, support implies support of all reductions. -/
theorem red_realSupport (m : ℕ) [NeZero m]
    {f : End R.W.arch} {g : End (R.Wmod 0)}
    (hi : g.coeHom ≫ R.W.incl = R.W.incl ≫ f.coeHom.hom)
    (hf : f ∈ R.realSupport S) :
    R.red (dvd_zero m) g ∈ R.finiteSupport m S := by
    rw [finiteSupport, Contract.eq_relations]
    rw [Contract.eq_realSupport] at hf
    exact R.program.real_red m hi hf

theorem reduce_Asupport (m : ℕ) [NeZero m] {f : R.A} (hf : f ∈ R.Asupport S) :
    R.reduce m f ∈ R.finiteSupport m S := by
  rw [← R.red_reduce (dvd_zero m)]
  refine R.red_realSupport m ?_ (R.mem_Asupport.mp hf)
  rw [reduce_zero]
  exact P3.Vol.Lat.discAct_incl R.W.actA R.W.integral_actA f

open Filter

theorem Asupport_of_sequence (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    (td : Tendsto d atTop atTop) {f : R.A}
    (hf : ∀ i, R.reduce (d i) f ∈ R.finiteSupport _ S) :
    f ∈ R.Asupport S := by
    rw [← toΛ_mem_Λsupport, Contract.eq_Λsupport]
    simp only [finiteSupport, Contract.eq_relations] at hf
    exact R.program.sequence_A d td hf

theorem Asupport_of_all {f : R.A}
    (hf : ∀ m [NeZero m], R.reduce m f ∈ R.finiteSupport m S) :
    f ∈ R.Asupport S :=
  R.Asupport_of_sequence (fun n => n+1) (tendsto_add_atTop_nat 1) (fun _ => hf _)

theorem Asupport_of_reduce (p : Nat.Primes) {f : R.A}
    (hf : ∀ k : ℕ, R.reduce (p.val ^ k) f ∈ R.finiteSupport _ S) :
    f ∈ R.Asupport S :=
  R.Asupport_of_sequence (fun n => p.val ^ n)
    (tendsto_pow_atTop_atTop_of_one_lt p.prop.one_lt) hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
