module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Finite
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Cover
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Compactification
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.Extension
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Etale.Field

/-!
# Mapping to the Laurent line

A separating coordinate x on a dense open gives an étale map to
affine space there. Take a sufficiently high Frobenius power and
postcompose to get a finite morphism with coordinate x^q − x. All
the points outside the open now lie over 0 and ∞!
-/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Polynomial ProjectiveLine

namespace OAI.AlgebraicGeometry.FunctionFieldBSD
namespace Belyi

def AS (p n : ℕ) : (ZMod p)[X] →+* (ZMod p)[X] :=
  eval₂RingHom C (X ^ (p ^ n) - X)

variable {p : ℕ} [Fact p.Prime]

lemma AS_etale (n : ℕ) (hn : n ≠ 0) : Etale (Sp.map (AS p n)) := by
  rw [Scheme.Hom.etale_iff_forall_etaleAt]
  intro x
  refine Scheme.Hom.Chart.etaleAt_of_comp ?_ (Sp.chart_polynomial _)
  rw [← Sp.map_comp, show (AS p n).comp C = C from Subsingleton.elim ..]
  change Scheme.Hom.Chart _ _ (fun _ : Unit => (Sp.map (AS p n)).rawMap (Sp.raw X) x)
  have e : (Sp.map (AS p n)).rawMap (Sp.raw X) = Sp.raw ((AS p n) X) := by
    simpa [Scheme.Hom.spCoord_def] using Scheme.Hom.spCoord_comp_map (𝟙 _) (AS p n) X
  rw [e, AS, coe_eval₂RingHom, eval₂_X]
  apply Sp.chart_polynomial_of_derivative
  simp [derivative_X_pow, hn]
  exact (show PrimeSpectrum _ from x).isPrime.one_notMem

variable (B : Base)

lemma absolute :
    ∃ a : B.X ⟶ Sp (ZMod B.p), SmoothOfRelativeDimension 1 a ∧ IsProper a := by
  let := ZMod.algebra B.k B.p
  have : Module.Finite (ZMod B.p) B.k := Module.Finite.of_finite
  have : Algebra.FormallyEtale (ZMod B.p) B.k := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FinitePresentation (ZMod B.p) B.k := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale (ZMod B.p) B.k := {}
  let f := algebraMap (ZMod B.p) B.k
  have : Etale (Sp.map f) := (Sp.etale_map_iff _).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have : IsFinite (Sp.map f) := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  refine ⟨B.π ≫ Sp.map f, Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr
    ⟨inferInstance, fun x => ?_⟩, inferInstance⟩
  have h := (B.π ≫ Sp.map f).rdim_eq x
  rw [← B.π.rdim_eq, B.rdim] at h
  exact_mod_cast h

variable {B}

lemma chart (a : B.X ⟶ Sp (ZMod B.p)) [SmoothOfRelativeDimension 1 a] :
    ∃ (V : B.X.Opens) (_ : genericPoint B.X ∈ V)
      (j : V.toScheme ⟶ Sp ((ZMod B.p)[X])),
      Etale j ∧ j ≫ Sp.map C = V.ι ≫ a := by
  have ⟨_,hd⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
    (inferInstance : SmoothOfRelativeDimension 1 a)
  obtain ⟨z,hz⟩ := (a.smoothAt (genericPoint _)).exists_chart
  obtain ⟨V,h,g,_,e,-⟩ := (hz.reindex (κ:=Unit) (Fintype.equivOfCardEq (by simp [hd]))).exists_affineSpace
  refine ⟨V,h,g ≫ inv (Sp.polyToAffine _),inferInstance,?_⟩
  rw [← Sp.polyToAffine_over,Category.assoc,IsIso.inv_hom_id_assoc,e]

lemma misses {n : ℕ} (hn : 0 < n)
    (f : B.X ⟶ (Line.B B.p).X)
    (j : Sp B.K ⟶ Sp ((ZMod B.p)[X]))
    (e : B.η.hom ≫ f = j ≫ Sp.map (AS B.p n) ≫ ofPoly _ 0)
    (v : B.V) (hd : v.deg ∣ n) :
    f v.x ∉ Set.range (Line.j B.p) := by
  intro hm
  let l := v.localPt
  have h : Set.range (l.hom ≫ f) ⊆ Set.range (Line.j B.p) := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map
      (l.hom ≫ f).continuous).mem_open (Line.j B.p).opensRange.isOpen (by
        change f v.localPt.support ∈ _
        rwa [v.support_localPt])
  let s := IsOpenImmersion.lift _ _ h
  have eq :
      Sp.map v.incl ≫ s ≫ Sp.map toLaurent = j ≫ Sp.map (AS B.p n) := by
    rw [← cancel_mono (ofPoly _ 0)]
    simp only [Category.assoc]
    change Sp.map v.incl ≫ s ≫ Line.j B.p = _
    exact (by rw [show s ≫ Line.j B.p = _ from IsOpenImmersion.lift_fac ..,
      ← Category.assoc, ← e]; congr 1; exact congrArg Scheme.pt.hom v.localPt_incl)
  have hr : v.incl.comp ((Sp.pre s).comp toLaurent) = (Sp.pre j).comp (AS B.p n) := by
    simpa only [← Sp.map_comp,Sp.pre_map] using
      congrArg Sp.pre (by rw [Sp.map_pre, Sp.map_pre]; exact eq :
        Sp.map v.incl ≫ Sp.map (Sp.pre s) ≫ Sp.map toLaurent = Sp.map (Sp.pre j) ≫ Sp.map (AS B.p n))


  let y := (Sp.pre s) (toLaurent X)
  let x := (Sp.pre j) X
  have hxy : algebraMap v.O B.K y = x ^ (B.p ^ n) - x := by
    simpa only [AS, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, map_sub, map_pow] using!
      DFunLike.congr_fun hr X
  have hx : _root_.IsIntegral v.O x := by
    have hq : 1 < B.p ^ n := one_lt_pow₀ B.prime.one_lt hn.ne'
    refine ⟨X ^ (B.p ^ n) - (X + C y), monic_X_pow_sub ?_, ?_⟩
    · rw [degree_X_add_C]; exact_mod_cast hq
    · simp [hxy]
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  have e' : y = z ^ (B.p ^ n) - z := IsFractionRing.injective v.O B.K (by
    rw [hxy,map_sub,map_pow,hz])
  have hy : IsUnit y := (show IsUnit (toLaurent (R := ZMod B.p) X) by simp; exact LaurentPolynomial.isUnit_T _).map _
  obtain ⟨m,rfl⟩ := hd
  rw [pow_mul, ← v.q_eq] at e'
  have := hy.map v.res
  let ff := Fintype.ofFinite v.k
  rw [e',map_sub,map_pow,Base.V.q,Nat.card_eq_fintype_card, FiniteField.pow_card_pow,sub_self] at this
  exact this.ne_zero rfl


end Belyi

open Belyi

public instance : BaseTools where
  high := Base.high_V
  belyi B U h := by
    obtain ⟨a,_,_⟩ := absolute B
    obtain ⟨V,hv,j,_,hj⟩ := chart a
    have hu : genericPoint B.X ∈ U :=
      ((genericPoint_spec B.X).mem_open_set_iff U.isOpen).mpr (by rwa [Set.univ_inter])
    let Z := (Base.finite_V_compl (V ⊓ U).isOpen ⟨_,hv,hu⟩).toFinset
    let n := ∏ v ∈ Z, v.deg
    have hn : 0 < n := Finset.prod_pos fun v _ => v.deg_pos
    let d : _ ⟶ (Line.B B.p).X := j ≫ Sp.map (AS B.p n) ≫ ofPoly _ 0
    have : Etale d := by
      have := AS_etale (p := B.p) n hn.ne'
      unfold d; infer_instance
    have hd : d ≫ (Line.B B.p).π = V.ι ≫ a := by
      unfold d
      rw [Category.assoc, Category.assoc,ofPoly_π,← Sp.map_comp]
      rwa [Subsingleton.elim ((AS B.p n).comp C) C]
    have : Nonempty V.toScheme := ⟨⟨_,hv⟩⟩
    have : IsDominant V.ι := ⟨V.ι.opensRange.isOpen.dense (Set.range_nonempty _)⟩
    obtain ⟨f,e,over⟩ :=
      OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve.extend a _ V.ι d hd
    have : IsProper f := by
      have : IsProper (f ≫ (Line.B B.p).π) := over.symm ▸ inferInstanceAs (IsProper a)
      exact IsProper.of_comp f (Line.B B.p).π

    have : PreirreducibleSpace (Line.B B.p).X := (show ∀ C : Base, PreirreducibleSpace C.X from fun _ => inferInstance) _
    have : Surjective f :=
      ⟨fun x => closure_minimal (show Set.range d ⊆ Set.range f from by rw [← e]; exact Set.range_comp_subset_range V.ι f)
        f.isClosedMap.isClosed_range (d.isOpenMap.isOpen_range.dense (Set.range_nonempty _) x)⟩
    obtain ⟨g,rfl⟩ := Base.cover_of_surjective f
    let k := Line.j B.p
    let p := Limits.pullback.fst g.hom k
    let q := Limits.pullback.snd g.hom k
    have hsq : IsPullback p q g.hom k := IsPullback.of_hasPullback g.hom k
    have : Nonempty (Limits.pullback g.hom k : Scheme) := q.surjective.nonempty
    have hsu : Set.range p ⊆ ↑(V ⊓ U) := by
      rintro _ ⟨x,rfl⟩
      by_contra h
      let v : B.V := ⟨p x,(B.closed_iff _).mpr fun e => h (e.symm ▸ And.intro hv hu)⟩
      let l := IsOpenImmersion.lift _ _ (B.η_subset V.ι)
      refine misses hn g.hom (l ≫ j) ?_ v (Finset.dvd_prod_of_mem _ ?_) ?_
      · rw [← IsOpenImmersion.lift_fac _ _ (B.η_subset V.ι),Category.assoc,e,Category.assoc]
      · exact (Set.Finite.mem_toFinset _).mpr h
      · exact ⟨q x, congrArg (fun f : _ ⟶ (Line.B B.p).X => f x) hsq.w.symm⟩
    refine ⟨g, Base.window p, ⟨q,hsq⟩, ?_, fun x h => (hsu h).2⟩
    have hs : Set.range p ⊆ Set.range V.ι := fun x h => ⟨⟨x,(hsu h).1⟩, rfl⟩
    let r := IsOpenImmersion.lift _ _ hs
    have er : r ≫ V.ι = p := IsOpenImmersion.lift_fac ..
    have : Etale (r ≫ V.ι) := by rw [er]; infer_instance
    have := Etale.of_comp r V.ι
    have : Etale (q ≫ k) := by
      rw [← hsq.w,← er,Category.assoc,e]
      infer_instance
    exact Etale.of_comp q k

end OAI.AlgebraicGeometry.FunctionFieldBSD
