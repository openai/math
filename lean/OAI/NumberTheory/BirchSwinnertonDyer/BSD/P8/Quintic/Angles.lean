module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Gauss

/-!
# Independence and angles of the four Fourier periods
For field calculations we can extend cyclotomic automorphisms to all of ℂ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
open scoped ComplexConjugate
open Real (pi)


structure Shift (g : Gal(ℂ/ℚ)) (r : Five) : Prop where
  turns (i : Five) : g (z i) = z (r*i)
  doubles (i : Eleven) : g (x i) = x (2*i)

private lemma liftShift (a : ℕ) (ha : a.Coprime 55) (he : (a:Eleven) = 2) : ∃ g, Shift g a := by
  obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 55
  obtain ⟨g,hg⟩ := Bearings.primitive_auto hu (hu.pow_of_coprime a ha)
  have h (v : ℂ) (e : v^55 = 1) : g v = v^a := by
    obtain ⟨n,_,rfl⟩ := hu.eq_pow_of_pow_eq_one e
    rw [map_pow,hg,pow_right_comm]
  refine ⟨{g with commutes' := fun _ => by change g _ = _; simp},fun i => ?_,fun i => ?_⟩
  · change g _ = _
    rw [h _ (by rw [show 55=5*11 from rfl,pow_mul,z_five,one_pow]),z_pow]
  · change g _ = _
    rw [h _ (by rw [show 55=11*5 from rfl,pow_mul,x_eleven,one_pow]),x_pow,he]

lemma exists_shift : ∃ g, Shift g 1 := liftShift 46 (by decide) rfl
lemma exists_turn : ∃ g, Shift g 2 := liftShift 2 (by decide) rfl

variable {g : Gal(ℂ/ℚ)} {r : Five}

lemma Shift.beta_step (h : Shift g r) (i : Five) : g (beta i) = beta (i+1) := by
  have a : (2 : Eleven) ≠ 0 := by decide
  have e := beta_ind (mul_ne_zero (digit_ne i) a)
  rw [ind_mul _ _ (digit_ne i) a, ind_digit, show ind 2 = 1 from rfl] at e
  rw [e,beta,map_add,h.doubles,h.doubles,mul_neg,mul_comm]

lemma Shift.alpha_step (h : Shift g r) (i : Five) : g (alpha i) = alpha (i+1) := by
  simp only [alpha,map_mul,map_add,map_sub,map_ofNat,h.beta_step]
  simp only [add_right_comm i 3 1,add_right_comm i 4 1]

lemma Shift.step (h : Shift g r) (j : Five) : g (d j) = z (r*j) * d (r*j) := by
  simp only [d,fft,map_sum,map_mul,h.alpha_step,h.turns, ← mul_assoc, mul_neg]
  simpa only [mul_one,fft] using fft_add (r*j) 1 alpha

lemma Shift.d_step (h : Shift g 1) (j : Five) : g (d j) = z j * d j := by simpa using h.step j

lemma ratios {i j : Five} (hi : i ≠ 0) (hj : j ≠ 0) (h : i ≠ j) :
    (d i / d j).im ≠ 0 := by
  intro eq
  have a := Complex.conj_eq_iff_im.mpr eq
  rw [map_div₀,d_conj,d_conj] at a
  obtain ⟨g,t⟩ := exists_shift
  have act (i j) : g (d i / d j) = z (i + -j) * (d i / d j) := by
    rw [map_div₀,t.d_step,t.d_step,mul_div_mul_comm,z.map_add_eq_mul,z.map_neg_eq_inv]
    rfl
  have b := congrArg g a
  rw [act,act,a] at b
  have k := z_inj (mul_right_cancel₀ (div_ne_zero (d_ne hi) (d_ne hj)) b)
  exact h ((show ∀ i j : Five, -i + - -j = i + -j → i = j from by decide) i j k)


open IntermediateField

def k : IntermediateField ℚ ℂ := ℚ⟮ζ⟯

lemma z_mem (i : Five) : z i ∈ k := by
  rw [z_val]
  exact k.pow_mem (mem_adjoin_simple_self ℚ _) i.val

lemma Shift.fixed (h : Shift g 1) (c : k) : g c = c := by
  have a : g.toAlgHom.comp k.val = k.val :=
    adjoin_algHom_ext ℚ (by rintro x rfl;exact h.turns 1)
  exact DFunLike.congr_fun a c

/-- The putative basis of Hk/k, extended by 1 in slot zero. -/
def period (i : Five) : ℂ := if i = 0 then 1 else d i

lemma periods_independent : LinearIndependent k period := by
  obtain ⟨g,h⟩ := exists_shift
  let f : Module.End k ℂ :=
    { g with
      map_smul' := fun a b => by
        change g (a*b) = (a : ℂ)*g b
        rw [map_mul,h.fixed] }
  refine f.eigenvectors_linearIndependent' (fun i => ⟨_,z_mem i⟩)
    (fun _ _ e => z_inj (congrArg (fun a : k => (a:ℂ)) e)) _ (fun i => ?_)
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    change g (period i) = z i * period i
    by_cases hi : i = 0
    · simp [period,hi]
    · rw [period,_root_.ite_eq_right hi,h.d_step]
  · rw [period]
    split
    · exact one_ne_zero
    · exact d_ne ‹_›

lemma d_independent {a : ℂ} (ha : a ≠ 0) :
    LinearIndependent k (fun i : {i : Five // i ≠ 0} => a * d i) := by
  have p : LinearIndependent k (fun i : {i : Five // i ≠ 0} => d i) := by
    have e : (period ∘ Subtype.val) = fun i : {i : Five // i ≠ 0} => d i :=
      funext (fun i => _root_.ite_eq_right i.property)
    rw [← e]
    exact periods_independent.comp _ Subtype.val_injective
  exact p.map' (LinearMap.mulLeft k a) (LinearMap.ker_eq_bot.mpr fun _ _ => mul_left_cancel₀ ha)

/-- Consequences of the common positive normalization `C j = t dⱼ`. -/
structure Phase (C : Five → ℂ) : Prop where
  ne {j} : j ≠ 0 → C j ≠ 0
  argument {j} : j ≠ 0 → (C j).arg = (d j).arg
  conjugate {j} : j ≠ 0 → C (-j) = conj (C j)
  norm_ratio : ‖C 1‖ / ‖C 2‖ = (11 + 5 * Real.sqrt 5) / 2
  angles (a b f : ℤ) :
    a * (C 1).arg + b * (C 2).arg + f * pi = 0 → a = 0 ∧ b = 0 ∧ f = 0
  ratio {i j} : i ≠ 0 → j ≠ 0 → i ≠ j → (C i / C j).im ≠ 0
  independent : LinearIndependent k (fun i : {i : Five // i ≠ 0} => C i)

lemma phase {C : Five → ℂ} {t : ℝ} (ht : 0 < t) (h : ∀ j, j ≠ 0 → C j = t * d j)
    (angles : ∀ a b f : ℤ, a * (C 1).arg + b * (C 2).arg + f * pi = 0 →
        a = 0 ∧ b = 0 ∧ f = 0) :
    Phase C := by
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  constructor
  · intro j hj; rw [h _ hj]; exact mul_ne_zero ne (d_ne hj)
  · intro j hj; rw [h _ hj,Complex.arg_real_mul _ ht]
  · intro j hj; rw [h _ (neg_ne_zero.mpr hj), h _ hj, map_mul, Complex.conj_ofReal,d_conj]
  · rw [h1,h2,norm_mul,norm_mul,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ne), d_ratio]
  · exact angles
  · intro i j hi hj hij
    rw [h _ hi,h _ hj,mul_div_mul_left _ _ ne]
    exact ratios hi hj hij
  · have e : (fun i : {i : Five // i ≠ 0} => C i) =
        fun i : {i : Five // i ≠ 0} => t * d i :=
      funext fun (i : {i : Five // i ≠ 0}) => h i i.property
    rw [e]
    exact d_independent ne

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
