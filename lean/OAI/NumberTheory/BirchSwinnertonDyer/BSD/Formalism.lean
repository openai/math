module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Xi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArtinArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Induce
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.ArtinConductor

/-!
# Formalism on the right
-/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped ComplexConjugate

namespace BSD.Common.ArtinRep

variable {K : Type} [Field K] [NumberField K] [Places K]
  {ι : Type} [Fintype ι] {s : ℂ}

theorem euler_tr (A : ArtinRep K) (v : FPlace K) (n : ℕ) :
    A.euler.tr v n = (inertiaRep A.ρ v.inertia).character ((v.frob false) ^ n) := by
  rw [Euler.tr_eq_trace (show A.euler v = _ from frobPoly_eq ..), Representation.character,
    map_pow (inertiaRep A.ρ v.inertia)]
  rfl

theorem Combo.euler_tr {A : ArtinRep K} {B : ι → ArtinRep K} {c : ι → ℤ}
    (h : Combo A B c) (v : FPlace K) (n : ℕ) :
    A.euler.tr v n = ∑ i, (c i : ℂ) * (B i).euler.tr v n := by
  simp_rw [ArtinRep.euler_tr]; exact h.inertia ..

theorem Conj.euler_tr {A B : ArtinRep K} (h : Conj A B) (v : FPlace K) (n : ℕ) :
    A.euler.tr v n = conj (B.euler.tr v n) := by
  rw [ArtinRep.euler_tr, ArtinRep.euler_tr]; exact h.inertia ..

theorem Combo.L {A : ArtinRep K} {B : ι → ArtinRep K} {c : ι → ℤ}
    (h : Combo A B c) (hs : 1 < s.re) :
    A.euler.L s = ∏ i, (B i).euler.L s ^ c i :=
  euler_relation_of_tr _ _ _ h.euler_tr hs

theorem Conj.L {A B : ArtinRep K} (h : Conj A B) (hs : 1 < s.re) :
    A.euler.L s = conj (B.euler.L (conj s)) :=
  euler_conj_of_tr _ _ h.euler_tr hs

variable (K) {F : Type} [Field F] [NumberField F] [Places F] [Algebra K F]

theorem L_coind (A : ArtinRep F) (hs : 1 < s.re) :
    (A.coind K).euler.L s = A.euler.L s := by
  have e : (A.coind K).euler = Euler.induce K A.euler := by
    funext v
    exact frobPoly_coind false (GalAbs.lift K F) A.ρ v
  rw [e]
  exact A.euler_good.L_induce K (by simpa)

end BSD.Common.ArtinRep

namespace BSD.P1
open Common ArtinRep

variable {A : ArtinRep ℚ} {ι : Type} [Fintype ι] {B : ι → ArtinRep ℚ} {c : ι → ℤ} {s : ℂ}

private lemma mul_ne (hs : 1 < s.re) : s * (s-1) ≠ 0 := by
  refine mul_ne_zero ?_ (sub_ne_zero.mpr ?_) <;> rintro rfl <;> norm_num at hs

theorem raw_ne (A : ArtinRep ℚ) (hs : 1 < s.re) : raw A s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne hs)) (arch_ne _ _ _ (by linarith))) (A.euler_ne hs)

theorem raw_combo (h : Combo A B c) (hs : 1 < s.re) :
    raw A s = ∏ i, raw (B i) s ^ c i := by
  unfold raw Y
  rw [pow_combo (mul_ne hs) h.invDim, arch_combo h.dPlus h.dMinus h.logConductor (by linarith),
    h.L hs]
  simp [mul_zpow, Finset.prod_mul_distrib]

theorem raw_conj {A' : ArtinRep ℚ} (h : Conj A A') (hs : 1 < s.re) :
    raw A s = conj (raw A' (conj s)) := by
  unfold raw Y
  rw [h.invDim, h.dPlus, h.dMinus, h.logConductor, h.L hs, arch_conj]
  simp

theorem raw_coind {K : Type} [Field K] [NumberField K] [Places K]
    (R : ArtinRep K) (hs : 1 < s.re) :
    raw (R.coind ℚ) s = (s * (s-1)) ^ R.invDim * Y (R.coind ℚ) s * R.euler.L s := by
  rw [raw, R.L_coind ℚ hs, invDim_coind]

open MFunc

theorem match_combo (h : Combo A B c) (f : ι → MFunc) (hf : ∀ i, Matches (raw (B i)) (f i)) :
    Matches (raw A) (∏ i, f i ^ c i) := by
  intro z hz
  have he (i) : (f i).ord z = 0 := ord_zero.mpr ((hf i z hz).trans_ne (raw_ne _ hz))
  rw [raw_combo h hz, prod_apply]
  · exact Finset.prod_congr rfl fun i _ => by rw [zpow_apply, hf i z hz]
  · intros; simp [he]

end BSD.P1

end OAI.NumberTheory.BirchSwinnertonDyer
