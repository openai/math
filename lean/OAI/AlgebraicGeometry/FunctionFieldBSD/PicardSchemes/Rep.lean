module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.RepSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Desc
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Weil
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Spread
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Closed
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Projective
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Morph
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension

/-!
# Existence of Pic⁰

We combine:
* over algebraic closure, proper representability (`Closed`);
* proper to projective (`Projective`);
* spread to finite extension (`Spread`);
* descent of representability and universal property (`Weil`, `Descent`).
-/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

section

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

attribute [local implicit_reducible] SFT.prod SFT.baseChange

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
variable {A D : AGp (Sp k)} {D' : AGp (Sp K)} {P : Lines X (over D.alg)}

private lemma geometry [IsIntegralHom i] {x' : star K ⟶ X'}
    (c : SFT.Cart i X' X) (hx : x'.hom ≫ c.hom = i ≫ x.hom)
    [IsProper D'.alg.π] [GeometricallyConnected D'.alg.π]
    {P' : Lines X' (over D'.alg)} (r' : RepresentsZero X' x' D' P')
    (r : RepresentsZero X x D P) :
    IsProjective D.alg.π ∧ GeometricallyConnected D.alg.π := by
  obtain ⟨e,-⟩ := r'.exists_iso (r.base c (D.cart i) hx)
  have d : Cart i D' D := by simpa using (Cart.ofIso e).comp (D.cart i)
  have : Surjective d.alg.hom := MorphismProperty.of_isPullback d.alg.pb.flip inferInstance
  have : UniversallyClosed (d.alg.hom ≫ D.alg.π) := by rw [d.alg.pb.w]; infer_instance
  have := UniversallyClosed.of_comp_surjective d.alg.hom D.alg.π
  have : IsProper D.alg.π := {}
  have geo := descent_geomConnected d.alg.pb inferInstance
  exact ⟨proper_projective D, geo⟩

variable [IsProjective X.π] [Smooth X.π] [GeometricallyConnected X.π]

private lemma presents [IsIntegralHom i] {x' : star K ⟶ X'}
    (c : SFT.Cart i X' X) (hx : x'.hom ≫ c.hom = i ≫ x.hom)
    (d : SFT.Cart i Y' Y) (Q : Lines X (over Y))
    (r : Presents X' x' Y' (baseLine c d Q)) :
    Presents X x Y (normalize x Q) := by
  have : ConnectedSpace X.X := GeometricallyConnected.connectedSpace_of_subsingleton X.π
  apply presents_of_base c d hx (based_normalize ..)
  rw [baseLine_eq] at r ⊢
  rwa [specialize_normalize, ((based_promote hx _).mp r.mem.2).normalize_eq]

private lemma integral (k K : Type) [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] :
    IsIntegralHom (Sp.map (algebraMap k K)) :=
  IsIntegralHom.SpecMap_iff.mpr (Algebra.IsIntegral.isIntegral (R := k))

variable [FPQC] [WeilTheory] [Resolution.Available]

private lemma build (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    [IsAlgClosed Ω] (x : star k ⟶ X) :
    ∃ D : AGp (Sp k), ∃ P,
      IsProjective D.alg.π ∧ GeometricallyConnected D.alg.π ∧ RepresentsZero X x D P := by
  let v := Sp.map (algebraMap k Ω)
  have : IsIntegralHom v := integral ..
  let x' := (SFT.Cart.base v).liftMap (X.cart v) x
  have hx' : x'.hom ≫ (X.cart v).hom = v ≫ x.hom :=
    (SFT.Cart.base v).comm_liftMap (X.cart v) x
  have : Smooth (X.baseChange v).π := inferInstanceAs (Smooth (pullback.snd X.π v))
  have : IsProjective (X.baseChange v).π := inferInstanceAs (IsProjective (pullback.snd X.π v))
  have : ConnectedSpace (X.baseChange v).X := inferInstanceAs (ConnectedSpace (pullback X.π v : Scheme))
  obtain ⟨D',P',prop,geo,r'⟩ := exists_closed (X.baseChange v) x'
  have := proper_projective D'
  obtain ⟨K,W,c,d,Q,finite,pj,comp,base⟩ := spread_pair X D'.alg P'
  let i := Sp.map (algebraMap k K)
  let j := Sp.map (algebraMap K Ω)
  have : IsFinite i :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr finite)
  have : IsIntegralHom j := integral ..
  have ij : j ≫ i = v := by unfold i j; rw [← Sp.map_comp]; rfl
  let y := (SFT.Cart.base i).liftMap (X.cart i) x
  have hy : y.hom ≫ (X.cart i).hom = i ≫ x.hom :=
    (SFT.Cart.base i).comm_liftMap (X.cart i) x
  have hy' : x'.hom ≫ c.hom = j ≫ y.hom := by
    apply (X.cart i).pb.hom_ext
    · rw [Category.assoc, comp, hx', Category.assoc, hy, ← Category.assoc, ij]
    · rw [Category.assoc, c.pb.w, ← Category.assoc, x'.over, Category.assoc, y.over]
      exact (Category.id_comp j).trans (Category.comp_id _).symm
  have : Smooth (X.baseChange i).π := inferInstanceAs (Smooth (pullback.snd X.π i))
  have : IsProjective (X.baseChange i).π := inferInstanceAs (IsProjective (pullback.snd X.π i))
  have : GeometricallyConnected (X.baseChange i).π :=
    inferInstanceAs (GeometricallyConnected (pullback.snd X.π i))
  have t := presents c hy' d Q (by rw [base]; exact r'.presents)
  have : IsProjective t.agp.alg.π := pj
  have : ConnectedSpace X.X := GeometricallyConnected.connectedSpace_of_subsingleton X.π
  obtain ⟨D,P,r⟩ := exists_of_finite (X.cart i) hy t.represents
  obtain ⟨a,b⟩ := geometry (X.cart v) hx' r' r
  exact ⟨D,P,a,b,r⟩

end

public instance picard [FPQC] [WeilTheory] [Resolution.Available] : Picard where
  exists_rep {k} _ _ _ _ _ x := build (AlgebraicClosure k) x

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
