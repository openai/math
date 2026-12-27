module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Insertion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Class
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Elliptic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SeedAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.DropsRigid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Hub


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed

variable {E : EC ℚ} {S : Finset Primes} {p : Primes} {n : ℕ} {y : E.cofShape → ℤ}
variable {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}
variable {D : Screen (Λ p) (Γ × E.cofShape)} {c h : Λ p}
variable {x : Symbol (E.cof.shift n)}

lemma premium_ne (E : EC ℚ) (S : Finset Primes) (hn : 2 ≤ n) :
    E.premium S n ≠ 0 := by
  have hc := E.conductor_pos
  exact div_ne_zero (E.dues_ne S (by omega)) (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (E.dues_ne S (by omega)) (by positivity)) (by positivity))
    (by positivity))

lemma leaf_ne (E : EC ℚ) (S : Finset Primes) (hn : 2 ≤ n) (p : Primes) :
    E.leaf S n p ≠ 0 := by
  unfold leaf
  split
  · exact one_ne_zero
  · exact E.eulerCompatible.pFactor_ne_zero _ (by omega)

private lemma local_bill (E : EC ℚ) (S : Finset Primes) (p : Primes)
    {ι : Type} (w : ι → Γ → E.cofShape → ℚ_[p]) (hn : 2 ≤ n) :
    padicValRat p (E.premium S n) -
        (E.cof.shift n).drop ((ell E).δ n) S p w ((ell E).bp n p) =
      (E.cof.shift n).Mag (insert p S) p w + padicValRat p (E.leaf S n p) := by
  have eq : (E.cof.shift n).drop ((ell E).δ n) (insert p S) p w ((ell E).bp n p) =
      - (E.cof.shift n).Mag (insert p S) p w + padicValRat p (E.premium (insert p S) n) :=
    E.drop n hn _ p (Finset.mem_insert_self ..) w
  by_cases hp : p ∈ S
  · rw [Finset.insert_eq_of_mem hp] at eq ⊢
    rw [eq, leaf, _root_.ite_eq_left hp, padicValRat.one]
    abel
  rw [Coeff.drop_insert_self_of_notMem _ _ _ _ _ _ hp] at eq
  have hd : (ell E).δ n p = E.pFactor p n :=
    congrFun (congrFun (ell E).pFactor_eq p) n
  have hr : E.premium (insert p S) n =
      (ell E).δ n p / E.leaf S n p * E.premium S n := by
    rw [hd,leaf,_root_.ite_eq_right hp,premium,premium,dues,dues,dues,dues,
      Finset.prod_insert hp, Finset.prod_insert hp]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have nd := ((ell E).δ_pos n p).ne'
  have nl := E.leaf_ne S hn p
  rw [hr, padicValRat.mul (div_ne_zero nd nl) (E.premium_ne S hn), padicValRat.div nd nl] at eq
  omega

open scoped _root_.Matrix in
/-- The fullness criterion and index identity; `c` is an
additional denominator for the cyclotomic determinant (`h`
represents `c` times the wedge, and the Kato cocycle in the window
is scaled by `b`). -/
theorem Window.invoice (f : E.Window (insert p S) n y D b z c h) (hc : weight p n c ≠ 0)
    (hn : 2 ≤ n) (hx : E.Peal p y n S x) :
    (LinearIndependent ℚ_[p] (fun i => (E.couple y n x i).z p) ↔
      (E.cof.shift n).Full p ∧ weight p n h ≠ 0) ∧
    (LinearIndependent ℚ_[p] (fun i => (E.couple y n x i).z p) →
      padicValRat p (E.premium S n) -
          (E.cof.shift n).drop ((ell E).δ n) S p
            (fun i => (E.couple y n x i).z p) ((ell E).bp n p) =
        (cash p n h).valuation - (cash p n c * b).valuation) := by
  have hp := f.kato.eligible.mem
  have hs := f.kato.eligible.mild n
  have hr := E.rigid_positive hn p
  obtain ⟨read,mag⟩ := f.readback hc hr
  have nd := E.leaf_ne S hn p
  have eq := f.kato.awake hx nd
  refine ⟨eq.trans read,fun li => ?_⟩
  have hi := eq.mp li
  have hf := (read.mp hi).1
  have hz := hr.based hp hs hf rfl
    (fun i => (f.kato.vane_power.couple_backed hx.backed i).strict p) li
  -- Read in the original marked basis.
  obtain ⟨r,h₀,h₁⟩ := f.kato.relation hx
  let M := !![(1 : ℚ_[p]),r; 0,b * E.leaf S n p]
  have hm : M.det = (b : ℚ_[p]) * E.leaf S n p := by simp [M,Matrix.det_fin_two]
  have hw (j) : E.carried (insert p S) n y z j = ∑ i, M i j • prints y x p i := by
    fin_cases j <;> simp [Fin.sum_univ_two, M, h₀, h₁, add_comm]
  have nd' : (E.leaf S n p : ℚ_[p]) ≠ 0 := by exact_mod_cast nd
  have nb : (b : ℚ_[p]) ≠ 0 := by simpa using f.kato.ne
  have nc : cash p n c ≠ 0 := by
    change (weight p n c : ℚ_[p]) ≠ 0
    simpa using hc
  rw [local_bill _ _ _ _ hn, ← mag hi,
    Coeff.Mag_change hs (hz.reindex E.scope) M hw (hm.symm ▸ mul_ne_zero nb nd'), hm,
    Coeff.Mag_eq_weight _ _ _ _ hs, Coeff.Mag_eq_weight _ _ _ _ hs,
    hz.weight_reindex, Padic.valuation_mul nb nd', Padic.valuation_mul nc nb,
    Padic.valuation_ratCast]
  abel!

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
