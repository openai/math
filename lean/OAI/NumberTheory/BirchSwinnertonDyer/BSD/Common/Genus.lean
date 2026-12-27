module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Translate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PuncturedImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The geometric genus of an elliptic curve

Work over algebraically closed fields, using compatibility of genus with base change.
An effective line of degree 1 can't be invariant by a nonzero translation: an
eigensection for that translation would have invariant degree-1 zero divisor.
So genus isn't zero (in genus zero all degree-1 lines are isomorphic).

To bound genus by one, use the theorem of the cube for the origin line: the
sum of any `n ≥ 2` translates with translating points adding to zero
represents the n'th power of the line; we can avoid the origin in such a sum.
Hence the dimension of sections of the n'th power is at least n by induction.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open LineBundle

variable {K : Type} [Field K]

namespace GenusOne

open Sch

/-! ### The genus is nonzero -/

attribute [local instance] integral_curve proper_curve smooth_dim_curve in
private lemma unique_zero {X : Sch K} [X.IsCurve]
    {L : LineBundle X} (d : L.degree = 1)
    {s : L.Section} (hs : s ≠ 0) {x y : X.pts K} (hx : s.app x = 0) (hy : s.app y = 0) :
    x = y := by
  by_contra h
  have q := Cartier.coeff_point_of_ne h
  rw [← cDiv_eq_point hs hy d, cDiv_eq_point hs hx d, Cartier.coeff_point_same] at q
  exact one_ne_zero q

open CategoryTheory in
private lemma deg_pull_iso {X : Sch K} [X.IsCurve] {L : LineBundle X} (d : L.degree = 1)
    (u : X ≅ X) : (L.pull u.hom).degree = 1 := by
  have h := L.degree_pull (u.hom ≫ u.inv)
  rw [d,mul_one,NatHom.curveDegree_comp,u.hom_inv_id] at h
  change L.degree = _ at h
  rw [d] at h
  have h' : u.hom.curveDegree * u.inv.curveDegree = 1 := by exact_mod_cast h.symm
  rw [L.degree_pull, d, (mul_eq_one.mp h').1, Nat.cast_one, one_mul]

private lemma iso_of_degree {X : Sch K} [X.IsCurve] (g : X.genus = 0)
    {L M : LineBundle X} (d : L.degree = M.degree) : Nonempty (L.Iso M) := by
  obtain ⟨R,⟨e⟩⟩ := M.exists_residual L
  have dr := e.degree_eq
  rw [degree_mul] at dr
  have := R.finrank_lower
  have : Nontrivial R.Section := (Module.finrank_pos_iff (R := K)).mp (by omega)
  obtain ⟨s,hs⟩ := exists_ne (0 : R.Section)
  have hR : R.cl = (1 : LineBundle X).cl :=
    cl_eq.mpr ⟨(Section.frame_of_degree_zero hs (by omega)).trivialize⟩
  apply cl_eq.mp
  simpa [hR] using e.cl

section Closed

variable [IsAlgClosed K] (A : AV K) [A.space.IsCurve]

private lemma stabilizer_effective {L : LineBundle A.space}
    (d : L.degree = 1) [Nontrivial L.Section]
    (x : A.pts K) (e : L.Iso (L.pull (A.translate x))) : x = 0 := by
  let f : Module.End K L.Section :=
    e.symm.sections.toLinearMap.comp (L.pullSection (A.translate x))
  obtain ⟨μ,hμ⟩ := f.exists_eigenvalue
  obtain ⟨s,hs⟩ := hμ.exists_hasEigenvector
  obtain ⟨y,hy⟩ := s.exists_zero (by omega)
  have h : (s.pull (A.translate x)).app y = 0 := by
    rw [← Section.one_le_order_iff, ← e.symm.order_sections]
    change 1 ≤ (f s).order y
    rw [hs.apply_eq_smul,Section.one_le_order_iff,Section.smul_app,hy,smul_zero]
  have hz : (A.translate x).onPts K y = y := unique_zero d hs.2 h hy
  rw [GS.translate_onPts,GS.extend_self] at hz
  exact add_eq_left.mp hz

private lemma genus_ne_zero : A.space.genus ≠ 0 := by
  intro g
  have : Infinite (A.pts K) := infinite_points (X := A.space)
  obtain ⟨x,hx⟩ := exists_ne (0 : A.pts K)
  obtain ⟨L,s,hs,d,-⟩ := exists_single (X := A.space) x
  have : Nontrivial L.Section := ⟨_,_,hs⟩
  have d' : (L.pull (A.translate x)).degree = 1 := deg_pull_iso d (A.translateIso x)
  exact hx (stabilizer_effective A d x (iso_of_degree g (d.trans d'.symm)).some)

/-! ### The genus is at most 1 -/

-- If s cuts out zero then its translates by nonzero points are nonzero at zero.
-- Multiplication and induction produce sections avoiding zero.
private lemma avoid
    (L : LineBundle A.space) {s : L.Section}
    (hs : ∀ y : A.pts K, s.app y = 0 ↔ y = 0)
    (n : ℕ) (x : A.pts K) (hx : x ≠ 0 ∨ n ≠ 0) :
    ∃ t : (L^n * L.pull (A.translate x)).Section,
      t.order (0 : A.pts K) = 0 := by
  have aux (z : A.pts K) (hz : z ≠ 0) :
      (s.pull (A.translate z)).order (0 : A.pts K) = 0 := by
    rw [Section.order_eq_zero]
    change s.app ((A.translate z).onPts K (0 : A.pts K)) ≠ 0
    rw [GS.translate_onPts,GS.extend_self,zero_add]
    exact mt (hs z).mp hz
  induction n generalizing x with
  | zero =>
    rw [LineBundle.pow_zero]
    refine ⟨(Iso.lid _).symm.sections (s.pull (A.translate x)),?_⟩
    rw [Iso.order_sections, aux _ (by simpa using hx)]
  | succ n ih =>
    classical
    have : Infinite (A.pts K) := infinite_points (X := A.space)
    obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset ({0,x} : Finset (A.pts K))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
    obtain ⟨t,ht⟩ := ih (x-z) (Or.inl (sub_ne_zero.mpr (Ne.symm hz.2)))
    have cls :
        ((L^n * L.pull (A.translate (x-z))) * L.pull (A.translate z)).cl =
        (L^(n+1) * L.pull (A.translate x)).cl := by
      have h :
          A.atCls A.toGS (x-z) (A.crossCls L.cl) =
          A.atCls A.toGS x (A.crossCls L.cl) - A.atCls A.toGS z (A.crossCls L.cl) :=
        map_sub (A.cubical L.cl).biPrimitive.eval x z
      simp only [GS.at_cross_local] at h
      simp only [LineBundle.pow_succ,cl_mul,cl_pull]
      linear_combination (norm := abel) h
    obtain ⟨e⟩ := cl_eq.mp cls
    refine ⟨e.sections (t.mul (s.pull (A.translate z))), ?_⟩
    rw [Iso.order_sections,Section.order_mul,ht,aux _ hz.1,zero_add]

private lemma many
    (L : LineBundle A.space) {s : L.Section} (hs : s ≠ 0)
    (h : ∀ y : A.pts K, s.app y = 0 ↔ y = 0)
    (n : ℕ) :
    n ≤ Module.finrank K (L^n).Section := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [LineBundle.pow_succ]
    let f : (L^n).Section →ₗ[K] (L^n * L).Section := Section.mulLinear.flip s
    have inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro u (hu : u.mul s = 0)
      exact ((Section.mul_eq_zero _ _).mp hu).resolve_right hs
    have le := LinearMap.finrank_le_finrank_of_injective inj
    by_cases hn : n = 0
    · subst n
      rw [LineBundle.pow_zero,finrank_one] at le
      exact le
    apply Nat.succ_le_of_lt
    refine ih.trans_lt (le.lt_of_ne fun he => ?_)
    have ht := avoid A L h n 0 (.inr hn)
    rw [GS.translate_zero] at ht
    obtain ⟨t,ht⟩ : ∃ t : (L^n * L).Section, t.order (0 : A.pts K) = 0 := ht
    obtain ⟨u,rfl⟩ := (f.injective_iff_surjective_of_finrank_eq_finrank he).mp inj t
    change (u.mul s).order _ = 0 at ht
    rw [Section.order_mul,add_eq_zero,Section.order_eq_zero (s := s)] at ht
    exact ht.2 ((h 0).mpr rfl)

private lemma genus_one_ac :
    A.space.genus = 1 := by
  obtain ⟨L,s,hs,d,_,h⟩ := exists_single (X := A.space) (0 : A.pts K)
  let n := 2*A.space.genus
  have := many A L hs h n
  have d' : (L^n).degree = n := by rw [degree_pow,d,mul_one]
  have := (L^n).finrank_large (by omega)
  have := genus_ne_zero A
  omega

end Closed
end GenusOne

public theorem AV.genus_eq_one (A : AV K) [A.space.IsCurve] : A.space.genus = 1 := by
  let i := algebraMap K (AlgebraicClosure K)
  rw [← Sch.genus_bc i]
  have : (A.bc i).space.IsCurve := inferInstanceAs (A.space.bc i).IsCurve
  exact GenusOne.genus_one_ac (A.bc i)

public theorem EC.genus_eq_one (E : EC K) : E.space.genus = 1 :=
  E.toAV.genus_eq_one

public theorem AV.stabilizer_degree_one [IsAlgClosed K] (A : AV K) [A.space.IsCurve]
    {L : LineBundle A.space} (d : L.degree = 1)
    (x : A.pts K) (e : L.Iso (L.pull (A.translate x))) : x = 0 := by
  have := A.genus_eq_one
  have := L.finrank_lower
  have : Nontrivial L.Section := (Module.finrank_pos_iff (R := K)).mp (by omega)
  exact GenusOne.stabilizer_effective A d x e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
