module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Menu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Roots

/-!
# Atlas, marks, and backed symbols: shared coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec

open P4 Common BSDSpec.Ports BSDSpec.Samples

export P4.Spec (profile)

abbrev atlas : Atlas where
  j := qbarComplex
  c := qbarConj
  j_c := qbarComplex_qbarConj
  root := bettiRoot
  j_root := bettiRoot_complex
  prolong p := FPlace.prolong (ratPlace p)
  loc p := FPlace.loc (ratPlace p)
  prolong_loc p := (Place.finite (ratPlace p)).loc_apply

lemma aligned (V : Coeff) : (profile V).Aligned atlas := V.act_conj

lemma actQ_eq (V : Coeff) (p : Nat.Primes) (g : GalAbs ℚ) :
    (profile V).actQ p g = V.actQ p g := rfl

lemma cyclo_eq (p : Nat.Primes) (g : GalAbs ℚ) :
    cyclo p g = (cyc ℚ p g).val := rfl

/-- External marks are exactly symbols in our coefficients. -/
def markEquiv (V : Coeff) : Symbol V ≃ Mark (profile V) where
  toFun s := ⟨s.arch, s.z⟩
  invFun s := ⟨s.arch, s.z⟩


variable {V : Coeff}

lemma mark_arch (s : Symbol V) : (markEquiv V s).arch = s.arch := rfl

lemma mark_z (s : Symbol V) : (markEquiv V s).z = s.z := rfl

lemma mark_add (s t : Symbol V) :
    markEquiv V (s + t) = markEquiv V s + markEquiv V t := rfl

lemma mark_smul (q : ℚ) (s : Symbol V) :
    markEquiv V (q • s) = q • markEquiv V s := rfl

lemma mark_loop (x : V.ι → ℚ) :
    markEquiv V (Symbol.loop V x) = loop (profile V) x := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec
