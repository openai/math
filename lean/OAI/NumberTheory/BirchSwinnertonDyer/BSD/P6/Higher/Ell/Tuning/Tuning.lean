module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Ell.Tine.AbHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geometric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Ell.Tuning.Teeth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Gact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Shift

/-!
# Elliptic H¹
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped _root_.Topology Common.Analytic

open Common Sing Function
namespace Ell.Tuning

/-! ## Oddness -/

section

variable {V : Type} [AddCommGroup V] [Module ℚ V] (X : Rzn V)

/-- In H¹ we have a complementary pair of conjugate Hodge subspaces;
the first and its conjugate are lines. If complex conjugation belongs
to the group of action, it interchanges these lines and makes X odd. -/
private theorem places (rank : finrank ℚ V = 2) (pure : X.H.IsPure 1)
    (bar : X.H.Into X.H.swap (changeV (starRingEnd ℂ))) :
    finrank ℂ (X.F 1) = 1 ∧
      (∀ G, X.Acts G → qbarConj ∈ G → X.RealGood → OddPlane X) := by
  have := X.finite
  have dim : finrank ℂ (ℂ ⊗[ℚ] V) = 2 := by rw [finrank_baseChange,rank]
  have sep : X.F 1 ⊓ X.H.G 1 = ⊥ := pure.sep_iff.mp X.good.sep 1
  have opp : X.F 1 ⊔ X.H.G 1 = ⊤ := pure.opp_iff.mp X.good.opp 1
  have := Module.nontrivial_of_finrank_pos (dim.symm ▸ (by decide : 0 < 2))
  have nz : X.F 1 ≠ ⊥ := by
    intro e
    rw [e,bot_sup_eq] at opp
    obtain ⟨x,hx⟩ := exists_ne (0 : ℂ ⊗[ℚ] V)
    have h : (changeV (starRingEnd ℂ) x) ∈ X.F 1 :=
      bar.g 1 (opp.symm ▸ trivial)
    rw [e,Submodule.mem_bot] at h
    exact hx ((map_eq_zero_iff _ (changeV_injective _)).mp h)
  obtain ⟨x,hx,xn⟩ := (Submodule.ne_bot_iff _).mp nz
  have outside : changeV (starRingEnd ℂ) x ∉ X.F 1 := by
    intro hm
    have h : changeV (starRingEnd ℂ) x ∈ X.F 1 ⊓ X.H.G 1 := ⟨hm,bar.f _ hx⟩
    rw [sep,Submodule.mem_bot] at h
    exact xn ((map_eq_zero_iff _ (changeV_injective _)).mp h)
  constructor
  · have nt : X.F 1 ≠ ⊤ := fun e => outside (e.symm ▸ trivial)
    have := Submodule.finrank_lt nt
    have := Submodule.one_le_finrank_iff.mpr nz
    omega
  rintro G hg hm ⟨c,hc⟩
  have invol (v : V) : c (c v) = v := by
    apply emb_injective ℂ
    have e := hg.rhoC_mul hm hm
    rw [hc.rhoC,qbarConj_mul_qbarConj,rhoC_one] at e
    simpa using DFunLike.congr_fun e.symm (emb ℂ v)
  have h := hc.filtration 1 hx
  refine ⟨rank,?_,?_⟩
  · have : ∃ v, c v + v ≠ 0 := by
      by_contra! hn
      have e : c = -LinearMap.id := LinearMap.ext fun v => eq_neg_of_add_eq_zero_left (hn v)
      exact outside (by simpa [e] using h)
    obtain ⟨v,n⟩ := this
    refine ⟨_,n,?_⟩
    rw [hc.rhoC]
    simp [invol,add_comm]
  · have : ∃ v, c v - v ≠ 0 := by
      by_contra! hn
      have e : c = LinearMap.id := LinearMap.ext fun v => sub_eq_zero.mp (hn v)
      exact outside (by simpa [e] using h)
    obtain ⟨v,n⟩ := this
    refine ⟨_,n,?_⟩
    rw [hc.rhoC]
    simp [invol]

end

variable {K : Type} [Field K] (E : EC K) (b : K →+* Qbar)

private theorem pair :
    HolPlane (page E.toAV b) ∧
      ((starRingEnd ℂ).comp (arch b) = arch b → OddPlane (page E.toAV b)) := by
  have dim : finrank ℚ (Space E.toAV b) = 2 :=
    ((E.bc (arch b)).finrank_slice_one ℚ).trans (by
      rw [GS.finrank_lattice_av, Complex.finrank_real_complex,
        E.dim_bc (arch b), E.dim_eq_one,mul_one])
  obtain ⟨hol,odd⟩ := places (page E.toAV b) dim
    (QP.Estimates.pure E.qp b _ E.qp_proj) (E.qp.bar_realizeN b _)
  exact ⟨⟨E.qp.realizeN_eligible b _,dim,page_weight _ _,hol⟩, fun hb =>
    odd _ (E.qp.realizeN_acts_fixer b _) ((Dia.conj_mem_fixer_iff b).mpr hb)
      ⟨_, E.qp.isRealOp_conjN b hb _⟩⟩

theorem page_odd (hb : (starRingEnd ℂ).comp (arch b) = arch b) :
    OddPlane (page E.toAV b) :=
  (pair E b).2 hb

private theorem tuned (e : Basis (Fin 1) K E.Lie) :
    ∃ s : Tine E b, s.lin (E.lieBaseChange (arch b) (e 0)) = 1 ∧
      s.row = tooth (E.bc (arch b)) := by
  obtain ⟨v,hd,hf,h⟩ := ensign E.toAV b (e.coord 0)
  let l := (E.lieBasisBC (arch b) e).equivFun.trans (LinearEquiv.funUnique ..)
  have eq (x) : l x = E.lieDualBC (arch b) (e.coord 0) x := by
    rw [←GS.lieBasisBC_coord]
    simp [l]
  simp_rw [←eq] at h
  have e0 : l (E.lieBaseChange (arch b) (e 0)) = 1 := by
    rw [eq]
    simp
  have ne : v ≠ 0 := by
    intro zv
    have : l.toLinearMap = 0 := by
      apply LinearMap.ext_on (E.bc (arch b)).span_lattice_complex
      intro x hx
      simpa [zv] using (h ⟨x,hx⟩).symm
    exact one_ne_zero (e0.symm.trans (DFunLike.congr_fun this _))
  exact ⟨⟨(pair E b).1,_,tooth_sep (E.bc (arch b)),l,v,ne,hd,hf,h⟩,e0,rfl⟩

theorem normalized (e : Basis (Fin 1) K E.Lie) :
    ∃ s : Tine E b, s.lin (E.lieBaseChange (arch b) (e 0)) = 1 :=
  (tuned E b e).imp fun _ h => h.1

private theorem tooth_apply (y x) :
    tooth (E.bc (arch b)) y x = (E.bc (arch b)).evalLattice ℚ x.val y := by
  rw [←GS.evalLatticeEquiv_apply]
  rfl

theorem exists_tine (E F : EC K) (b : K →+* Qbar) :
    ∃ (s : Tine E b) (t : Tine F b), s.Natural t := by
  let e (G : EC K) := finBasisOfFinrankEq K G.Lie (G.finrank_lie.trans G.dim_eq_one)
  obtain ⟨s,_,hs⟩ := tuned E b (e E)
  obtain ⟨t,_,ht⟩ := tuned F b (e F)
  refine ⟨s,t,fun u y => LinearMap.ext (fun x => ?_)⟩
  erw [hs, ht, LinearMap.comp_apply, tooth_apply E b, tooth_apply F b]
  exact (E.bc (arch b)).evalLattice_app (u.bc qbarComplex.toRingHom) x.val y

end Ell.Tuning

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
