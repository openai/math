module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.PolynomialFamilies
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Disk
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.EquationSize
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SectorCondition

/-!
# Base vector fields

Clear Jacobian denominators.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open MvPolynomial

namespace Root
variable {ι : Type} (r : Root ι)

def jac (i : ι) (j : Option r.σ) : MvPolynomial ι ℂ :=
  map (algebraMap ℤ ℂ) (r.partialP i j)

lemma eval_jac (i : ι) (j : Option r.σ) (x : ι → ℂ) :
    eval x (r.jac i j) = aeval x (r.partialP i j) :=
  eval_map ..

variable [Fintype ι]

def pivot : MvPolynomial ι ℂ :=
  ∏ i, r.jac i none

open scoped Classical in
def wind (j : r.σ) (i : ι) : MvPolynomial ι ℂ :=
  -(r.jac i (some j) * ∏ k ∈ Finset.univ.erase i, r.jac k none)

lemma pivot_ne {x : ι → ℂ} (hx : x ∈ r.base) :
    eval x r.pivot ≠ 0 := by
  rw [pivot,map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [eval_jac]; exact r.partialP_ne hx i

lemma wind_ode {x : ι → ℂ} {g} (h : r.Stem x g) (j : r.σ) (i : ι) :
    eval x r.pivot * fderiv ℂ g (r.param x) (unitAt j) i =
      eval x (r.wind j i) := by
  classical
  rw [pivot,← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc,
    eval_jac, h.fderiv_formula, wind, map_neg, map_mul, eval_jac, mul_neg]
  simp [unitAt, Pi.single_apply,mul_comm]

omit [Fintype ι] in
private lemma copy_der (k : r.σ) (j : Option r.σ) :
    ∃ c, pderiv j (r.e.P (r.idx k)) = C c := by
  classical
  refine ⟨(if j = none then 1 else 0) - (if j = some k then 1 else 0),?_⟩
  rw [r.e.selected,map_sub,pderiv_X,pderiv_X,map_sub,Pi.single_apply,Pi.single_apply]
  congr 1 <;> split <;> simp_all [eq_comm]

open OAI.NumberTheory.Transcendence.Arith in
omit [Fintype ι] in
lemma partial_size {d h} (hs : r.Size d h) (i : ι) (j : Option r.σ) :
    IntMvSize d (h+d) (r.partialP i j) := by
  classical
  have pay := diff_size j (hs i)
  by_cases hi : i ∈ Set.range r.idx
  · obtain ⟨k,rfl⟩ := hi
    obtain ⟨c,e⟩ := r.copy_der k j
    rw [partialP,e,rename_C]
    rw [e] at pay
    refine ⟨by simpa only [totalDegree_C] using pay.deg,fun m => ?_⟩
    rw [MvPolynomial.coeff, coeff_C]
    split
    · simpa only [MvPolynomial.coeff, coeff_C, ite_true] using pay.coeff 0
    · rw [norm_zero]; positivity
  · exact intSize_rename pay (snoc_inj hi)

end Root

open Nonstandard

section
variable [M : World] {i : Ix}

abbrev Chart.pivot (r : Chart i) : MP i := ☆(r.pivot)

abbrev Chart.wind (r : Chart i) (j : Ix.E ☆(r.σ)) (a : i.E) : MP i :=
  ☆(r.wind j a)

end

theorem RootPay.winds :
    ∀ᵂ M, ∀ {l}, Strong l → ∀ {i : Ix}, StdArity i →
      ∀ {r : Chart i}, RootPay l r →
        MPay l r.pivot ∧ ∀ j a, MPay l (r.wind j a) := by
  eventually M =>
  intro l gl i hi r pay
  obtain ⟨d,h,hd,hh,h1,dh,size⟩ := (‡RootPay.request pay).get gl
  have jac (a : i.E) (j : ★(Option r.σ)) :
      MPay l (☆(r.jac a j) : MP i) := by
    refine ⟨_,_,hd,gl.high.add hh (gl.lift hd (by positivity)),?_⟩
    transfer [size,h1,dh]
    exact Mass.of_int h1 (by linarith) (r.partial_size size a j)
  let f : Cargo.Family i i := ☆(fun a => r.jac a none)
  have each a : MPay l (Cargo.get f a) := by
    convert jac a ☆none using 1
    transfer +zeta; rfl
  have prod := fun s => (‡Cargo.both gl hi hi f each s).2
  constructor
  · convert prod ☆Finset.univ using 1
    transfer +zeta; rfl
  · intro j a
    obtain ⟨k,s,e⟩ : ∃ (k : ★(Option r.σ)), ∃ s,
        r.wind j a = MP.neg (MP.mul ☆(r.jac a k) (Cargo.prod f s)) := by
      transfer +zeta
      unfold Root.wind
      exact ⟨_,_,rfl⟩
    rw [e]
    exact ‡MPay.neg (‡MPay.mul gl hi (jac _ _) (prod _))

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
