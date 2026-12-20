module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.Chart

/-! # Special point and basis property of coefficient chart -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.HilbertProof

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {X : SchFT A} {Y : SchFT R} {p : R →+* A} {i : X.X ⟶ Y.X}

namespace Chart

variable (d : Chart Y)

def point (p : R →+* A) (c : Fin d.m → Fin d.n → A) : d.P →+* A :=
  MvPolynomial.eval₂Hom p (fun x => c x.1 x.2)

lemma point_f (p : R →+* A) (c : Fin d.m → Fin d.n → A) :
    (d.point p c).comp d.f = p :=
  RingHom.ext (fun _ => MvPolynomial.eval₂Hom_C ..)

lemma point_coeff (p : R →+* A) (c : Fin d.m → Fin d.n → A) (l k) :
    d.point p c (d.coeff l k) = c l k :=
  MvPolynomial.eval₂Hom_X' ..

/-- Basis after restriction. -/
def Based {W : SchFT A} (j : W.X ⟶ Y.X) : Prop :=
  S.Based (fun h => S.pull (q := W.π) j rfl (d.t h))

lemma unique_solution (sq : i ≫ Y.π = X.π ≫ Sp.map p) (h : d.Based i) :
    ∃! x : d.P →+* A, x.comp d.f = p ∧ d.Sat x X.π i := by
  obtain ⟨_,b,bv⟩ := h
  let c (l) := b.equivFun (S.pull i rfl (d.s l))
  have ev (x : d.P →+* A) (l) : d.eqn i (X.π ≫ Sp.map x) l = 0 ↔
      (fun k => x (d.coeff l k)) = c l := by
    rw [d.eqn_sections, map_eq_zero_iff _ (fun _ _ => S.ext), sub_eq_zero,
      ← b.equivFun.symm.injective.eq_iff (a := fun k => x (d.coeff l k))]
    unfold c
    rw [b.equivFun.symm_apply_apply, b.equivFun_symm_apply]
    simp_rw [bv]
    exact eq_comm
  refine ⟨d.point p c, ⟨d.point_f .., ⟨by rw [d.point_f]; exact sq, fun l =>
    (ev _ l).mpr (funext (d.point_coeff p c l))⟩⟩, ?_⟩
  rintro x ⟨e,s⟩
  refine MvPolynomial.ringHom_ext
    (RingHom.congr_fun (e.trans (d.point_f p c).symm)) ?_
  rintro ⟨l,k⟩
  exact (congrFun ((ev x l).mp (s.zero l)) k).trans (d.point_coeff ..).symm

lemma zero_cut [IsProjective X.π] [IsClosedImmersion i]
    (surj : Function.Surjective p)
    (sq : i ≫ Y.π = X.π ≫ Sp.map p)
    (gen : ∀ y, i.ker.stalk y = Ideal.span (Set.range fun l => S.raw (d.s l) y)) :
    d.Cut (d.point p 0) i := by
  have : IsClosedImmersion (Sp.map p) := .spec_of_surjective _ surj
  have crit {W : Scheme.{0}} (π : W ⟶ Sp A) (j : W ⟶ Y.X) :
      i.ker ≤ j.ker ↔ ∀ l, d.eqn j (π ≫ Sp.map (d.point p 0)) l = 0 := by
    -- cf. IsHypersurface.le_ker_iff
    simp only [eqn_sections, point_coeff, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, sub_zero, S.raw_pull,
      Scheme.Hom.le_ker_iff_stalk, gen, Ideal.span_le, Set.range_subset_iff,
      SetLike.mem_coe, RingHom.mem_ker, funext_iff, Scheme.Hom.rawMap_apply]
    exact forall_comm
  refine ⟨⟨by rw [d.point_f]; exact sq, (crit X.π i).mp le_rfl⟩,
    fun e _ => (cancel_mono i).mp e, ?_, inferInstance⟩
  intro W π j hj
  refine ⟨IsClosedImmersion.lift i j ((crit π j).mpr hj.zero),
    IsClosedImmersion.lift_fac .., ?_⟩
  rw [← cancel_mono (Sp.map p), Category.assoc, ← sq, ← Category.assoc,
    IsClosedImmersion.lift_fac, hj.sq, d.point_f]

lemma exists_chart [IsProjective Y.π] [Flat X.π] [IsClosedImmersion i]
    [IsNoetherianRing R] [IsDomain A] [IsPrincipalIdealRing A]
    (surj : Function.Surjective p)
    (sq : i ≫ Y.π = X.π ≫ Sp.map p) :
    ∃ (d : Chart Y) (v : d.P →+* A),
      v.comp d.f = p ∧ d.Cut v i ∧ d.Based i := by
  have := IsProjective.of_isClosedImmersion i
  have hv := IsProjective.comp i Y.π
  rw [sq] at hv
  have : IsClosedImmersion (Sp.map p) := .spec_of_surjective _ surj
  have := IsProjective.of_comp X.π (Sp.map p)
  have := IsProjective.isProper X.π
  have := IsProjective.isProper Y.π
  have := Y.π.noetherian_dom
  obtain ⟨L,ha⟩ := IsProjective.exists_isAmple Y.π
  obtain ⟨n,⟨a,s,gen⟩,b,t,based⟩ :=
    ((S.eventually_cut i Y.π ha).and (eventually_based sq ha)).exists
  let d : Chart Y := ⟨_,a,b,s,t⟩
  exact ⟨d,d.point p 0,d.point_f ..,d.zero_cut surj sq gen,based⟩

end Chart
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift.HilbertProof
