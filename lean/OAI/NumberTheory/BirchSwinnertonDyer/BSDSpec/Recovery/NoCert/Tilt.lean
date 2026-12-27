module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert.Parade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Prescribe
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Volume

/-!
# Volumes of two rank-zero twists of the same sign
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
open BSD.Common Set Filter
open scoped Topology

open Ratio NumberField InfinitePlace Abelian

variable {E T : EC ℚ} {d : ℤ}

private lemma ell (E : EC ℚ) : Elliptic E.spec :=
  ⟨E.spec_isAV,(lieBasis_iff _ _).mpr E.dim_eq_one⟩

set_option backward.isDefEq.respectTransparency false in
private lemma twist (h : E.DiscTwist T d) (hd : (d:ℚ) ≠ 0) :
    Twist E.spec T.spec d := by
  obtain ⟨i,g⟩ := h
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap ℚ (AlgebraicClosure ℚ) d) (by decide : 0 < 2)
  refine ⟨ell T, hd, r,(Points.homEquiv _ _).symm i.hom, hr,
    fun f => (GS.isoPt i f).bijective, fun σ e he x => ?_⟩
  change E.pts (AlgebraicClosure ℚ) at x
  change σ • EC.twistPoints i x = e • EC.twistPoints i (σ • x)
  rw [g r (by simpa using hr), he, mul_eq_right₀ (root_ne_zero hd hr)]
  rcases sign_root hd hr he with rfl|rfl <;> norm_num

private def real : RealPlace ℚ :=
  ⟨default, IsTotallyReal.isReal _⟩

private lemma total (A : Curve ℚ) (U : Target)
    (e : A.spec = U.A) (r : U.A.rank = 0) :
    Scaled ℚ U.X.B (A.realFiber real).width := by
  have v := A.reportValues.value
  rw [e] at v
  have : IsEmpty (Fin U.A.rank) := by rw [r]; infer_instance
  have hv := (v U.X).1
  rw [HeightData.regulator,Matrix.det_isEmpty,abs_one,div_one] at hv
  have t := A.reportValues.total
  rw [e,hv,rootDisc,discr_rat,Curve.total,Fintype.prod_eq_single real.val,
    Curve.mass_real] at t
  · simpa using t
  · exact fun u ne => (ne (Subsingleton.elim ..)).elim

private def base (E : EC ℚ) : Curve ℚ :=
  Curve.of _ (ell E).1 (ell E).2.some

private lemma scale (h : E.DiscTwist T d) (hd : Squarefree d.natAbs)
    (r : (read T).A.rank = 0) :
    Scaled ℚ (Real.sqrt d.natAbs * (read T).X.B)
      (if d.sign = -1 then ((base E).realFiber real).rise
       else ((base E).realFiber real).width) := by
  have nz : (d:ℚ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp hd.ne_zero
  obtain ⟨A,e,m⟩ := (base E).match_twist (twist h nz)
  rw [← read_A] at e
  refine ((total A _ e r).mul_left _).trans ?_
  have a := m.twist_width nz (realMap real)
  rw [map_intCast] at a
  simpa [Int.sign_eq_neg_one_iff_neg, Curve.realFiber] using a

private lemma const {m n : ℕ} (hm : Squarefree m) (hn : Squarefree n)
    (h : Scaled ℚ (Real.sqrt m) (Real.sqrt n)) : m = n := by
  obtain ⟨q,-,e⟩ := Scaled.rat_iff.mp h
  have hs : IsSquare (m*n) := by
    apply of_not_not
    intro t
    refine irrational_sqrt_natCast_iff.mpr t ⟨q*n, ?_⟩
    push_cast
    rw [Real.sqrt_mul (by positivity), e, mul_assoc,Real.mul_self_sqrt (by positivity)]
  obtain ⟨a, ha⟩ := hs
  have u := Squarefree.dvd_of_squarefree_of_mul_dvd_mul_left hn ha.symm.dvd
  have v := Squarefree.dvd_of_squarefree_of_mul_dvd_mul_right hm ha.symm.dvd
  have f : m ∣ a :=
    (hm.dvd_pow_iff_dvd (n:=2) (by decide)).mp (by rw [sq,← ha]; exact dvd_mul_right ..)
  have g : n ∣ a :=
    (hn.dvd_pow_iff_dvd (n:=2) (by decide)).mp (by rw [sq,← ha]; exact dvd_mul_left ..)
  exact Nat.dvd_antisymm (f.trans v) (g.trans u)

theorem tilt {T' d'} (h : E.DiscTwist T d) (hd : Squarefree d.natAbs)
    (r : (read T).A.rank = 0) (h' : E.DiscTwist T' d') (hd' : Squarefree d'.natAbs)
    (r' : (read T').A.rank = 0) (e : d.sign = d'.sign) (ne : d.natAbs ≠ d'.natAbs) :
    Irrational ((read T).X.B / (read T').X.B) := by
  rintro ⟨q,hq⟩
  have a := scale h hd r
  rw [e] at a
  exact ne (const hd hd' ((a.trans (scale h' hd' r').symm).mul_cancel
    (Ratio.IsRat.scaled_of_div ⟨q,hq.symm⟩ (read T).B_pos.ne' (read T').B_pos.ne')
    (read T').B_pos.ne'))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
