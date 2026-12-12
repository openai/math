module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistGeometry
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.RationalSections
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineMap
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberTopology

/-!
# Choosing the rational punctures and check points
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace SignTwist

open Transport Polynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {P : Plain E ι}

private lemma four {S : Set ℚ} (h : S.Finite) :
    ∃ p q c d : ℚ, (-p)*(-q)*(-c)=1 ∧
      p ∉ S ∧ q ∉ S ∧ c ∉ S ∧ d ∉ S ∧
      p ≠ q ∧ c ≠ p ∧ c ≠ q ∧ c ≠ d ∧ d ≠ p ∧ d ≠ q := by
  have hi := Set.Ioi_infinite (0 : ℚ)
  obtain ⟨p,hp,ps⟩ := hi.exists_notMem_finite h
  change 0 < p at hp
  let f (q : ℚ) := -(p*q)⁻¹
  have inj : Function.Injective f := fun _ _ e =>
    mul_left_cancel₀ hp.ne' (inv_injective (neg_injective e))
  obtain ⟨q,hq,qs⟩ := hi.exists_notMem_finite ((h.union (h.preimage inj.injOn)).insert p)
  change 0 < q at hq
  simp only [Set.mem_insert_iff,Set.mem_union,Set.mem_preimage,not_or] at qs
  have c : f q < 0 := neg_lt_zero.mpr (by positivity)
  obtain ⟨d,hd,ds⟩ := hi.exists_notMem_finite ((h.insert q).insert p)
  simp only [Set.mem_insert_iff,not_or] at ds
  refine ⟨p,q,f q,d, ?_, ps,qs.2.1,qs.2.2,ds.2.2,Ne.symm qs.1,
    (c.trans hp).ne,(c.trans hq).ne,(c.trans hd).ne,ds.1,ds.2.1⟩
  unfold f
  rw [neg_mul_neg,neg_neg,mul_inv_cancel₀ (by positivity)]

lemma pattern (D : MobiusBoundary P) (mon : D.full.poly.Monic) (sep : D.out.poly.Separable) :
    ∃ (m : Pattern D) (x : P.H.Pt) (v : BedIx ι → E),
      v none = 1 ∧ P.coord x = algebraMap E ℂ ∘ v ∘ i₀ ∧
      m.Allowed x (algebraMap E ℂ ∘ v) ∧
      m.Allowed x (splice (parts (P.coord x) m.c 1) 0) := by
  obtain ⟨a,ha⟩ := P.exists_field
  let x := P.point _ ha
  have h : {p : ℚ | ¬ D.out.Good x p}.Finite :=
    (D.out.finite_bad (p := x) (((D.out_mon mon).map x.toRingHom).ne_zero)).preimage
      (Rat.cast_injective (α := ℂ)).injOn
  obtain ⟨p,q,c,d,k,hp,hq,hc,hd,pq,cp,cq,cd,dp,dq⟩ := four h
  simp only [Set.mem_ofPred_eq,not_not] at hp hq hc hd
  let m : Pattern D := ⟨mon,sep,p,q,c,(Rat.cast_injective (α := ℂ)).ne pq,k⟩
  let v := splice (parts a (algebraMap ℚ E c) (algebraMap ℚ E d)) 1
  have e {a b : ℚ} : a ≠ b → (a : ℂ) ≠ b := (Rat.cast_injective (α := ℂ)).ne
  refine ⟨m,x,v,rfl,P.coord_point _ ha,?_,?_⟩
  · simp only [Pattern.Allowed,Function.comp_apply,v,splice,parts,t,u,cast_q,map_one,mul_one]
    obtain ⟨d0,d1⟩ := (D.good ..).mp hd
    exact ⟨d0,⟨hp,hq,d1,e dp,e dq⟩, hc,e cp,e cq,e cd⟩
  · simp only [Pattern.Allowed,splice,parts,t,u,mul_zero]
    exact ⟨one_ne_zero,
      ⟨hp,hq,D.zero x,((D.good ..).mp hp).1.symm,((D.good ..).mp hq).1.symm⟩,
      hc,e cp,e cq,((D.good ..).mp hc).1⟩
