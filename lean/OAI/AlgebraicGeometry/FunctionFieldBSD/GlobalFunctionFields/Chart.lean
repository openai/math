module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Line
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Compactification

/-! # Charts for the Laurent open -/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry ProjectiveLine CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Line

variable (R : Type) [CommRing R]

def toLaur (v : Bool) : Polynomial R →+* LaurentPolynomial R :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (La.sgn v))

lemma toLaur_X (v : Bool) :
    toLaur R v Polynomial.X = LaurentPolynomial.T (La.sgn v) :=
  Polynomial.eval₂_X ..

lemma toLaur_C (v : Bool) :
    (toLaur R v).comp Polynomial.C = LaurentPolynomial.C :=
  RingHom.ext (fun _ => Polynomial.eval₂_C ..)

lemma chart_j (v : Bool) :
    Sp.map (toLaur R v) ≫ ofPoly R (idx v) = Gm.j R := by
  rw [map_comp_ofPoly,toLaur_X,toLaur_C,Gm.j_eq_mk]
  cases v
  · rfl
  · refine (mk_eq_iff one_ne_zero ..).mpr ⟨rfl, ?_⟩
    rw [Gm.coord_val, ← map_mul, ← LaurentPolynomial.T_add]
    simp [La.sgn]

instance (v : Bool) : IsOpenImmersion (Sp.map (toLaur R v)) := by
  have : IsOpenImmersion (Sp.map (toLaur R v) ≫ ofPoly R (idx v)) := by
    rw [chart_j]; infer_instance
  exact IsOpenImmersion.of_comp _ (ofPoly R (idx v))

lemma chart_pullback :
    IsPullback (Sp.map (toLaur R false)) (Sp.map (toLaur R true))
      (ofPoly R (idx false)) (ofPoly R (idx true)) := by
  apply IsOpenImmersion.isPullback
  · rw [chart_j,chart_j]
  · apply (ofPoly R (idx true)).image_injective
    beta_reduce
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, ← Scheme.Hom.opensRange_comp,
      opensRange_ofPoly, opensRange_ofPoly, inf_comm]
    refine (Gm.opensRange_j R).symm.trans (TopologicalSpace.Opens.ext ?_)
    exact congrArg (fun f => Set.range f) (congrArg (fun (f : Sp (LaurentPolynomial R) ⟶ _) => ⇑f) (chart_j R true).symm)

variable {R} {S : Type} [CommRing S]

lemma map_toLaur (f : R →+* S) (v : Bool) :
    (La.Gmap f).comp (toLaur R v) = (toLaur S v).comp (Polynomial.mapRingHom f) := by
  apply Polynomial.ringHom_ext
  · intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_C, ← RingHom.comp_apply (toLaur R v),
      ← RingHom.comp_apply (toLaur S v), toLaur_C, toLaur_C]
    exact AddMonoidAlgebra.mapRingHom_single f 0 x
  · rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_X, toLaur_X,toLaur_X]
    exact (AddMonoidAlgebra.mapRingHom_single f (La.sgn v) 1).trans (by rw [map_one]; rfl)

lemma map_pullback (f : R →+* S) :
    IsPullback (Sp.map (La.Gmap f)) (Gm.j S) (Gm.j R)
      (ProjectiveLine.map (Sp.map f)) := by
  apply IsOpenImmersion.isPullback
  · rw [← chart_j S false, Category.assoc, ofPoly_map, ← Category.assoc,
      ← Sp.map_comp, ← map_toLaur, Sp.map_comp, Category.assoc, chart_j]
  · rw [Gm.opensRange_j, Scheme.Hom.preimage_inf,
      map_preimage_chart,map_preimage_chart,Gm.opensRange_j]

variable (R)

lemma iota_toLaur (v : Bool) :
    (La.ι v).comp (toLaur R v) =
      (algebraMap (PowerSeries R) _).comp Polynomial.coeToPowerSeries.ringHom := by
  apply Polynomial.ringHom_ext'
  · rw [RingHom.comp_assoc, toLaur_C]
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    change La.ι v (AddMonoidAlgebra.single 0 x) =
      (algebraMap _ _) ((Polynomial.C x : Polynomial R) : PowerSeries R)
    rw [La.ι_single,mul_zero, Polynomial.coe_C]
    exact (PowerSeries.coe_C _).symm
  · rw [RingHom.comp_apply, RingHom.comp_apply, toLaur_X]
    change La.ι v (AddMonoidAlgebra.single (La.sgn v) 1) =
      (algebraMap _ _) ((Polynomial.X : Polynomial R) : PowerSeries R)
    rw [La.ι_single, show La.sgn v * La.sgn v = 1 by cases v <;> rfl, Polynomial.coe_X]
    exact PowerSeries.coe_X.symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Line
