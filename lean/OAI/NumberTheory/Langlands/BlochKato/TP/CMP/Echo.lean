module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Quote
public import OAI.NumberTheory.Langlands.MotionProjection
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.PlacesRational

/-! Small time stabilizer projects into inertia. -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [StabProjection K]

open LocalWeil

theorem echo : Echo K := by
  intro q x h z hz lt
  obtain ⟨P,rfl⟩ := Prolong.exists_pt (.id ℚ) _ x h
  let y : P.D := ⟨(ZF.rational K (.id ℚ)).symm z,hz⟩
  have m := (P.times z.1.toAdd).mpr ⟨y.1,y.2,rfl⟩
  have t : z.1.toAdd = 0 := by
    have p := (abs_nonneg _).trans_lt lt
    rw [Place.finite_times,FinPlace.q_rat,AddSubgroup.mem_zmultiples_iff] at m
    obtain ⟨k,km⟩ := m
    rw [← km,zsmul_eq_mul,abs_mul,abs_of_pos p,
      mul_lt_iff_lt_one_left p] at lt
    have lk : |k| < 1 := by exact_mod_cast lt
    rw [← km,show k = 0 by rw [abs_lt] at lk; omega,zero_smul]
  obtain ⟨g,e⟩ := ClosureHom.exists_auto q.loc P.loc (Subsingleton.elim ..)
  refine ⟨g⁻¹,P.toGal y,?_,?_⟩
  · rw [AbsGal.mem_inertia,← P.toGalois_toWeil y]
    apply Multiplicative.toAdd.injective
    have ρ : 0 < Real.log (resCard q.Comp) := Real.log_pos (by
      exact_mod_cast one_lt_resCard q.Comp)
    have b : (ntime _ (P.toWeil y)).toAdd = 0 := by rw [P.ntime_toWeil]; exact t
    rw [ntime_apply_na, mul_eq_zero_iff_right ρ.ne', Int.cast_eq_zero] at b
    rw [degree_toGalois,b, Int.cast_zero]; rfl
  · have j := ZF.galMap_gal _ _ y.1
    rw [ClosureHom.id_galMap_apply,← P.galMap_toGal, ← e] at j
    simp only [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply] at j
    rw [inv_inv]
    exact j.symm

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
