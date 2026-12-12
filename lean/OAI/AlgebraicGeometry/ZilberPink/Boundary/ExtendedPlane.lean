module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Coordinates

/-!
# Adding a plane

Extend a seed by an orthogonal symplectic plane, with type (−1,0) on the line
through (1,−i). This is the big symplectic group.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Tri

def bigE : LinearMap.BilinForm ℂ (Three n → ℂ) :=
  S.E.comp midC midC + (botC.smulRight topC - topC.smulRight botC)

lemma bigE_tri (x v y z w t) :
    S.bigE (tri x v y) (tri z w t) = S.E v w + (y*z-x*t) := rfl

lemma bigE_eig (x v y z w t) :
    S.bigE (eig x v y) (eig z w t) = S.E v w + (2*Complex.I)*(y*z-x*t) := by
  rw [eig,eig,bigE_tri]
  ring

def hh (s : SDel) : Module.End ℂ (Three n → ℂ) where
  toFun w := eig ((s.1:ℂ)*fstC w) (run (S.h.rep s) (midC w)) ((s.2:ℂ)*sndC w)
  map_add' := by intros; simp [mul_add]
  map_smul' := by intro c w; simp [mul_left_comm _ c]

lemma hh_eig (s x v y) :
    S.hh s (eig x v y) = eig ((s.1:ℂ)*x) (run (S.h.rep s) v) ((s.2:ℂ)*y) := by
  simp [hh]

lemma hh_inj (s) : Function.Injective (S.hh s) := by
  rw [injective_iff_map_eq_zero]
  intro w
  induction w using casesEig with | _ x v y =>
  simp [hh_eig, (run_inj _).eq_iff' (map_zero _)]

def bigHom : SDel →* GL (Three n) ℂ where
  toFun s := ofInj _ (S.hh_inj s)
  map_one' := by
    refine run_ext fun w => ?_
    induction w using casesEig
    rw [run_ofInj, hh_eig, map_one, run_one, run_one]
    simp
  map_mul' s t := by
    refine run_ext fun w => ?_
    induction w using casesEig
    rw [run_mul, run_ofInj, run_ofInj, run_ofInj,
      hh_eig, hh_eig, hh_eig, map_mul, run_mul]
    simp [mul_assoc]

lemma run_bigHom (s x v y) :
    run (S.bigHom s) (eig x v y) =
      eig ((s.1:ℂ)*x) (run (S.h.rep s) v) ((s.2:ℂ)*y) := by
  change run (ofInj _ (S.hh_inj s)) _ = _
  rw [run_ofInj, hh_eig]

lemma bigHom_reg : Regular S.bigHom := by
  refine regular_run fun w => ?_
  induction w using casesEig
  simp_rw [run_bigHom]
  exact eig_regular (regular_fst.units_val.mul regular_const)
    (run_regular S.h.regular.subtype_val regular_const)
    (regular_snd.units_val.mul regular_const)

def bigH : Hodge (QGrp.gl (Three n)) where
  hom := S.bigHom.codRestrict _ (fun _ => trivial)
  regular := S.bigHom_reg.subtype_mk _

lemma bigReal : S.bigH.Real := by
  intro s
  refine Subtype.ext (run_ext ?_)
  change ∀ w, run (twist cc (S.bigHom s)) w = run (S.bigHom (twist cc s.swap)) w
  suffices ∀ w, twist cc (run (S.bigHom s) w) =
      run (S.bigHom (twist cc s.swap)) (twist cc w) by
    intro w
    rw [← twist_twist_symm cc w, ← twist_run, this]
  have h : twist cc (S.h.rep s) = S.h.rep (twist cc s.swap) :=
    congrArg Subtype.val (S.real s)
  intro w
  induction w using casesEig
  rw [run_bigHom, cc_eig, cc_eig, run_bigHom, twist_run, h, map_mul, map_mul]
  rfl

lemma bigPol (w) (hw : w ≠ 0) :
    S.bigE (twist cc w) (run (S.bigHom iDel) w) < 0 := by
  induction w using casesEig with | _ x v y =>
  rw [cc_eig, run_bigHom, bigE_eig]
  have e : (2*Complex.I) *
      (cc x * ((iDel.1:ℂ)*x) - cc y * ((iDel.2:ℂ)*y)) =
      -(2*(cc x * x + cc y * y)) := by
    change _ * (_ * (Complex.I*x) - _ * (-Complex.I*y)) = _
    linear_combination (2*(cc x * x + cc y * y)) * Complex.I_sq
  rw [e, ← sub_eq_add_neg, sub_neg]
  have nn (z) : 0 ≤ cc z * z := star_mul_self_nonneg z
  have pos {z} (hz : z ≠ 0) : 0 < cc z * z := star_mul_self_pos (IsRegular.of_ne_zero hz)
  by_cases hv : v = 0
  · rw [hv, map_zero, map_zero]
    apply mul_pos (by norm_num)
    by_cases hx : x = 0
    · exact add_pos_of_nonneg_of_pos (nn _) (pos fun hy =>
        hw ((eig_eq_zero ..).mpr ⟨hx,hv,hy⟩))
    · exact add_pos_of_pos_of_nonneg (pos hx) (nn _)
  · exact (S.pol v hv).trans_le (mul_nonneg (by norm_num) (add_nonneg (nn _) (nn _)))

/-- Larger seed. -/
def big : Seed (Three n) where
  nonempty := ⟨.inl ()⟩
  E := S.bigE
  skew v w := by
    induction v using casesTri
    induction w using casesTri
    rw [bigE_tri,bigE_tri,S.skew]
    ring
  rat σ v w := by
    induction v using casesTri
    induction w using casesTri
    rw [twist_tri,twist_tri,bigE_tri,bigE_tri,S.rat,map_add,map_sub,map_mul,map_mul]
  h := S.bigH
  real := S.bigReal
  types w := by
    induction w using casesEig with | _ x v y =>
    obtain ⟨a,b,rfl,ha,hb⟩ := S.types v
    refine ⟨eig x a 0, eig 0 b y, by simp, fun s => ?_, fun s => ?_⟩
    · change run (S.bigHom _) _ = _
      rw [run_bigHom,ha,eig_smul,mul_zero,mul_zero]
    · change run (S.bigHom _) _ = _
      rw [run_bigHom,hb,eig_smul,mul_zero,mul_zero]
  sim s v w := by
    induction v using casesEig
    induction w using casesEig
    change S.bigE (run (S.bigHom _) _) (run (S.bigHom _) _) = _
    rw [run_bigHom,run_bigHom,bigE_eig,bigE_eig,S.sim]
    ring
  pol := S.bigPol

lemma big_E (x v y z w t) :
    S.big.E (tri x v y) (tri z w t) = S.E v w + (y*z-x*t) := rfl

lemma run_big (s x v y) :
    run (S.big.hG s).val (eig x v y) =
      eig ((s.1:ℂ)*x) (run (S.hG s).val v) ((s.2:ℂ)*y) :=
  S.run_bigHom ..

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
