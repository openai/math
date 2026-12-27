module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Perennial.Ladder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.Pure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Perennial.Obverse.Recover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ResolveAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Hom

/-!
# Purity of certified periods

The period fields using explicit affine-integral presentations agree with
those using Plate. And elimination: any such purity-certified period
is a projective period, presented on the incidence affine bundle.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher

/-!
## Jouanolou with rank-one projector models

From a system of sections presenting a projective, use Plate's incidence plane.
Product coordinates give rank-one projectors, obviously saturated
among projectors with given image. We check also generation of
the coordinate ring, by descending the universal point locally.
-/

namespace Perennial

open BSDSpec.Periods Plate Common AlgebraicGeometry CategoryTheory Function
open LineBundle Plate.Incidence

namespace Obverse

variable {A : Type} [CommRing A]

lemma matrix_projector {X : Sch Ω} {L : LineBundle X} {m : ℕ} {s : Fin m → L.Section}
    {E} (hs : Presents s E) {ι : Ω →+* A} (hi : ι.Smooth)
    (g : Sch.spec ι ⟶ plane s) (hg : IsIso g) (σ : Ω →+* ℂ) :
    ProjectorModel (locus ι σ) := by
  refine ⟨ι, σ, m, matrix g, hi, rfl, generates_matrix g hg hs, fun x hx => ?_⟩
  obtain ⟨u, v, ht, h, hsat⟩ := saturated hs.generated (g.app _ ⟨x, hx⟩)
  refine ⟨u, v, ht, fun i j => (eval_matrix g x hx i j).trans (h i j),
    fun w hw => ?_⟩
  obtain ⟨z, hz⟩ := hsat w hw
  obtain ⟨⟨y, hy⟩, rfl⟩ := ((Sch.isIso_iff_app _).mp hg _).surjective z
  exact ⟨y, hy, fun i j => (eval_matrix g y hy i j).trans (hz i j)⟩

end Obverse

lemma projector_bundle (X : QP Ω) (hp : X.Proj) (σ : Ω →+* ℂ) :
    ∃ (A : Type) (_ : CommRing A) (ι : Ω →+* A) (hi : ι.Smooth)
      (f : QP.spec ι hi ⟶ X) (d : ℕ),
      ProjectorModel (locus ι σ) ∧ QP.LocallyProd f (QP.affine Ω (Fin d)) := by
  obtain ⟨L, hL⟩ := X.qp.exists_veryAmple hp
  obtain ⟨m, s, E, hs⟩ := hL
  let u := X.incidenceProj s hs.generated
  obtain ⟨A, _, ι, hi, ⟨e⟩⟩ := exists_spec_iso (X.incidence s hs.generated)
    (Incidence.affine s hs.generated fun _ => hs.isVeryAmpleClosed.isAffineOpen _)
  have hg : IsIso e.inv.hom := inferInstance
  have hb : QP.PB e.inv (e.inv ≫ u) u (𝟙 _) :=
    Sch.PtPullback.of <| IsPullback.of_horiz_isIso ⟨rfl⟩
  exact ⟨A, _, ι, hi, _, _, Obverse.matrix_projector hs hi e.inv.hom hg σ,
    (X.incidence_locallyProd s hs.generated).pb hb⟩

end Perennial

/-!
## Minimum weight comes from projective cohomology

Deletion induction from projectives: for any quotient realization of degree n
cohomology with sharp upper weight bound, it's a quotient realization of some
degree n projective cohomology.

Indeed sharp upper and (unconditional) lower bounds separate spectra of the quotient
and the target of the residue, respectively. Thus old cohomology surjects onto
the quotient.
-/

namespace Perennial

open Plate CategoryTheory Function Weight Filter Module
open scoped Common.Analytic

namespace Reverse

/-! ### Geometry: deletion induction -/

variable {k : Type} [Field k] {X : QP k}

private lemma deletion [CharZero k] (P : QP k → Prop)
    (iso : ∀ {X U : QP k}, (U ≅ X) → P X → P U)
    (base : ∀ X, X.Proj → P X)
    (step : ∀ {X Y U : QP k} {i : Y ⟶ X} {j : U ⟶ X},
      QP.ClosedCodim i 1 → QP.Complement i j → P X → P U)
    (U : QP k) : P U := by
  classical
  obtain ⟨X,hp,D,u,hu,-⟩ := U.exists_snc
    (Y := fun _ : Empty => U) (fun i => nomatch i) (fun i => nomatch i)
  have aux (s : Finset D.I) :
      ∃ (Y : QP k) (j : Y ⟶ X), (D.sub s).Complement j ∧ P Y := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨X, 𝟙 X, ⟨inferInstance,
        fun x => ⟨fun _ i => False.elim (Finset.notMem_empty _ i.prop),
          fun _ => ⟨x, rfl⟩⟩⟩, base X hp⟩
    | @insert i s _ ih =>
      obtain ⟨Y,j,hj,h⟩ := ih
      have := hj.isOpen
      let c := (D.cut i).pull j.hom
      have hc : c.Regular := (D.cross.regular i).pull _
      refine ⟨_, Y.basicι c ≫ j, ⟨?_,?_⟩, step (Y.zero_codim c hc) (Y.zero_complement c hc) h⟩
      · have := hj.mono
        have := (Y.basic_complement c hc).mono
        rw [QP.comp_hom]
        infer_instance
      · intro S _ a x
        constructor
        · rintro ⟨⟨y,hy⟩,rfl⟩ ⟨t,ht⟩
          rcases Finset.mem_insert.mp ht with rfl|ht
          · exact hy
          exact hj.good y ⟨t,ht⟩
        · intro hx
          obtain ⟨y,rfl⟩ := (hj.range x).mpr
            (fun t => hx ⟨t.val, Finset.mem_insert_of_mem t.prop⟩)
          exact ⟨⟨y,hx ⟨i,Finset.mem_insert_self ..⟩⟩,rfl⟩
  let := Fintype.ofFinite D.I
  obtain ⟨Y,j,hj,h⟩ := aux Finset.univ
  refine iso (hu.iso (i := j) ⟨hj.mono, fun x => (hj.range x).trans ?_⟩) h
  exact ⟨fun hx i => hx ⟨i,Finset.mem_univ _⟩, fun hx i => hx i.val⟩

/-! ### Linear algebra -/

section

open Polynomial

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
variable [Module ℂ U] [Module ℂ V] [Module ℂ W]
variable {t : Module.End ℂ U} {v : Module.End ℂ V} {w : Module.End ℂ W}

private lemma inter {f : U →ₗ[ℂ] V} (h : ∀ x, f (t x) = v (f x))
    (p : Polynomial ℂ) (x : U) : f (aeval t p x) = aeval v p (f x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a =>
    rw [aeval_C, aeval_C]
    exact map_smul f a x
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    rw [map_mul, map_mul (aeval v), aeval_X, aeval_X, Module.End.mul_apply, Module.End.mul_apply,
      ih, h]

private lemma across [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {B : Type} {b : B → U} {r : U →ₗ[ℂ] V} {g : U →ₗ[ℂ] W}
    (e : Exact b r) (sur : Function.Surjective g)
    (hr : ∀ x, r (t x) = v (r x)) (hg : ∀ x, g (t x) = w (g x))
    (h : ∀ z, v.HasEigenvalue z → ¬ w.HasEigenvalue z) :
    Function.Surjective (g ∘ b) := by
  have cop : IsCoprime (minpoly ℂ v) (minpoly ℂ w) := by
    refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ ..).mpr (fun z => ?_)
    by_contra! hf
    exact h z (Module.End.hasEigenvalue_iff_isRoot.mpr hf.1)
      (Module.End.hasEigenvalue_iff_isRoot.mpr hf.2)
  obtain ⟨p,q,eq⟩ := cop
  let d := p * minpoly ℂ v
  have hv : aeval v d = 0 := by simp [d]
  have hw : aeval w d = 1 := by
    simpa [d] using congrArg (aeval w) eq
  intro y
  obtain ⟨x,rfl⟩ := sur y
  obtain ⟨z,hz⟩ := (e (aeval t d x)).mp (by rw [inter hr, hv]; rfl)
  exact ⟨z, by rw [Function.comp_apply, hz, inter hg, hw]; rfl⟩

end

section

variable {A B V W : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup V] [AddCommGroup W]
  [Module ℚ A] [Module ℚ B] [Module ℚ V] [Module ℚ W]

private lemma pass {s : Rzn A} {t : Rzn B} {v : Rzn V} {w : Rzn W}
    {i : A →ₗ[ℚ] B} {r : B →ₗ[ℚ] V} (hi : s.Hom t i)
    (hr : t.Hom v r) (e : Exact i r)
    {m a b : ℝ} (hv : RangeWt v (m+1) b) (hw : RangeWt w a m)
    (h : ∃ g, t.Hom w g ∧ Function.Surjective g) :
    ∃ g, s.Hom w g ∧ Function.Surjective g := by
  obtain ⟨g,hg,sur⟩ := h
  have := v.finite
  have := w.finite
  refine ⟨_, hg.comp hi, (BC.surjective_bc ℂ).mp ?_⟩
  rw [LinearMap.baseChange_comp]
  obtain ⟨f,hr',hg',lo,hi⟩ := ((Fr.tendsto_g.eventually hr.galC).and
    ((Fr.tendsto_g.eventually hg.galC).and
      ((hv (1/4) (by norm_num)).and (hw (1/4) (by norm_num))))).exists
  have e' : Exact (i.baseChange ℂ) (r.baseChange ℂ) := Flat.lTensor_exact ℂ e
  exact (across e' ((BC.surjective_bc ℂ).mpr sur) hr' hg'
    (fun z hv hw => by linarith [(lo z hv).1, (hi z hw).2]) :)

end

/-! ### Obtaining the projective -/

variable {V : Type} [AddCommGroup V] [Module ℚ V]

def Receives (w : Rzn V) (b : k →+* Qbar) (n : ℤ) (U : QP k) : Prop :=
  ∃ g, (U.realizeN b n).Hom w g ∧ Function.Surjective g

variable {w : Rzn V} {b : k →+* Qbar} {n : ℤ} {U : QP k}

private lemma via_step {Y : QP k} {i : Y ⟶ X} {j : U ⟶ X}
    (hi : QP.ClosedCodim i 1) (hc : QP.Complement i j)
    (hw : RangeWt w n n) (hu : Receives w b n U) :
    Receives w b n X := by
  have ev := DG.exact_sliceMap (hi.gysin_les hc (arch b) ℚ).right n n (n-1)
    (add_zero _) (by norm_num; omega)
  have hv : RangeWt ((Y.realizeN b (n-1)).twist (-1)) (n+1) (2*n) :=
    ((range_smooth Y b (n-1)).twist (-1)).mono
      (by push_cast; linarith) (by push_cast; linarith)
  exact (pass (j.hom_seat_slice b n).of_seat
    (hi.hom_residue_seat_slice hc b n (n-1) (by norm_num; omega)).of_seat ev hv hw hu :)

private lemma via_iso (e : U ≅ X) (hu : Receives w b n U) :
    Receives w b n X := by
  obtain ⟨g,hg,sur⟩ := hu
  have bij := (DG.Hom.bijective_iff_slice _).mp (e.hom.B_bijective (arch b) ℚ) n
  exact ⟨_, hg.comp (e.hom.hom_seat_slice b n).of_seat, (sur.comp bij.surjective :)⟩

/-- Sharp weight quotient of smooth cohomology comes from smooth projective. -/
theorem Receives.from_projective [CharZero k]
    (hu : Receives w b n U) (hw : RangeWt w n n) :
    ∃ X, X.Proj ∧ Receives w b n X := by
  let S := ∃ X, X.Proj ∧ Receives w b n X
  refine deletion (fun U => Receives w b n U → S)
    (fun e ih h => ih (via_iso e h)) (fun X p h => ⟨X,p,h⟩)
    (fun hi hc ih h => ih (via_step hi hc hw h)) U hu

end Reverse
end Perennial

/-! ## The period field equalities and elimination -/

public section

open Plate BSDSpec.Periods

namespace Perennial

open scoped Common.Analytic TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {D : Set (ℂ ⊗[ℚ] V)} {n : ℕ} {z : ℂ}

lemma projective_period (h : Presented D n) (hc : Certified D n) (hz : Period D z) :
    ∃ X : QP Qbar, X.Proj ∧ (X.realizeN base n).Period z := by
  obtain ⟨W,rfl,hw,r,U,_,hf,sur⟩ := realized h
  have hr := vista.sharp hw r hc
  have hr' : RangeWt W (n : ℤ) (n : ℤ) := by rwa [Int.cast_natCast]
  have hu : Reverse.Receives W base n U := ⟨_, hf, sur.surjective⟩
  obtain ⟨X,p,_,hg,sg⟩ := hu.from_projective hr'
  exact ⟨X,p,hg.period_of_surj sg (Rzn.period_spec.mpr hz)⟩

/-- Every certified period is an integral on a Jouanolou model. -/
theorem elimination : Elimination := by
  intro V _ _ D n z h hc hz
  obtain ⟨X,p,hz⟩ := projective_period h hc hz
  obtain ⟨A,_,i,hi,f,_,hm,hf⟩ := projector_bundle _ (p.bc base) complex
  have a := (recognition_of_bundle _ _ f hf n).factors
  obtain ⟨w,hw⟩ := a.row_mem_span (Rzn.period_spec.mp hz)
  exact ⟨A,_,_,w,hm,hw⟩

theorem pure_image (h : Presented D n) (hc : Certified D n) (hz : Period D z) :
    z ∈ platePure := by
  obtain ⟨X,p,hz⟩ := projective_period h hc hz
  exact (PurePeriod.variety X base n p hz).mem

end Perennial

open Perennial

theorem platePure_eq_certified : platePure = certifiedField := by
  refine le_antisymm platePure_le (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro z (hz|⟨V,_,_,D,n,h,hc,hz⟩)
  · exact alg_le_platePure (mem_alg.mpr hz)
  · exact pure_image h hc hz

/-- P6: also for the field including low degrees and mixed Tate. -/
theorem plateField_eq {b : ℕ} (hb : 2 ≤ b) : plateField b = field b := by
  refine le_antisymm (covered hb) (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro z (hz|rfl|⟨V,_,_,D,n,h,hz⟩)
  · exact alg_le_plateField b (mem_alg.mpr hz)
  · exact pi_mem_plateField b
  obtain ⟨W,rfl,hw,_,X,_,hf,sur⟩ := realized h
  rcases hz with ⟨hz,hn|hc⟩ | hz
  · exact (PlatePeriod.variety X base n (.inr hn)
      (hf.period_of_surj sur.surjective (Rzn.period_spec.mpr hz))).mem
  · exact platePure_le_plateField b (pure_image h hc hz)
  · exact (PlatePeriod.mixed W hw hz).mem

end

namespace Perennial

open BSDSpec.Periods Plate Common CategoryTheory

variable {A : Type} [CommRing A]

-- Change the embedding while retaining an affine bundle from Spec(A).
lemma shift_bundle {i : Ω →+* A} {hi : i.Smooth} {Y : QP Ω} {d : ℕ}
    (q : QP.spec i hi ⟶ Y) (h : QP.LocallyProd q (QP.affine Ω (Fin d))) (r : Ω →+* ℂ) :
    ∃ (i' : Ω →+* A) (hi' : i'.Smooth) (s : Ω →+* Ω) (q' : QP.spec i' hi' ⟶ Y.bc s),
      locus i r = locus i' complex ∧ QP.LocallyProd q' (QP.affine Ω (Fin d)) := by
  obtain ⟨e, he, hi', hh⟩ := change_locus i hi r complex
  let s := (RingEquiv.ofBijective e he).symm.toRingHom
  have eq (T : Type) [CommRing T] (a : Ω →+* T) (x : A →+* T) :
      x.comp (i.comp e) = a ↔ x.comp i = a.comp s := by
    rw [← RingHom.comp_assoc]
    constructor
    · rintro rfl
      exact RingHom.ext fun z =>
        congrArg (x.comp i) ((RingEquiv.ofBijective e he).apply_symm_apply z).symm
    · intro h
      rw [h]
      exact RingHom.ext fun z => congrArg a ((RingEquiv.ofBijective e he).symm_apply_apply z)
  let f : QP.spec _ hi' ⟶ (QP.spec i hi).bc s :=
    ⟨⟨fun a x => ⟨x.val, (eq _ _ _).mp x.prop⟩, fun _ _ _ => rfl⟩⟩
  have pb : QP.PB f (f ≫ q.bc s) (q.bc s) (𝟙 _) := by
    refine ⟨rfl, fun h _ => (let e := congrArg Subtype.val h; Subtype.ext e), fun x y hy => ?_⟩
    exact ⟨⟨x.val, (eq _ _ _).mpr x.prop⟩, rfl, hy⟩
  exact ⟨_, hi', s, _, hh, (h.bc s).pb pb⟩

lemma integral_projector {X : Set (A →+* ℂ)} (hX : ProjectorModel X) {n : ℕ}
    (c : Cycle X n) (w : {w : Form A n // Closed w}) :
    integral c w ∈ platePure := by
  obtain ⟨i, r, m, e, hi, hl, he, h⟩ := hX
  obtain ⟨Y, q, _, p, hb⟩ := Obverse.recover i hi e he h
  obtain ⟨_, _, s, q', hl', hb'⟩ := shift_bundle q hb r
  replace hl := hl.trans hl'
  subst X
  obtain ⟨u, v, ev, ran, -⟩ := (recognition_of_bundle Y s q' hb' n).factors
  exact (PurePeriod.variety Y s n p (Rzn.period_spec.mpr
    ⟨u c, v w, ran ▸ ⟨w, rfl⟩, ev c w⟩)).mem

end Perennial

open Plate BSDSpec.Periods Perennial

/-- Pure period field via Plate agrees with the explicit Jouanolou integrals. -/
public theorem platePure_eq : platePure = pureField := by
  apply le_antisymm
  · rw [platePure_eq_certified]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z (hz|⟨V, _, _, D, n, h, hc, hz⟩)
    · exact IntermediateField.subset_adjoin _ _ (.inl hz)
    obtain ⟨A, _, X, w, hX, hw⟩ := elimination D n z h hc hz
    refine (Submodule.span_le (p := pureField.toSubmodule) |>.mpr ?_) hw
    rintro _ ⟨c, rfl⟩
    exact IntermediateField.subset_adjoin _ _ (.inr ⟨A, _, X, n, c, w, hX, rfl⟩)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z (hz|⟨_, _, _, _, c, w, hX, rfl⟩)
    · exact alg_le_platePure (mem_alg.mpr hz)
    exact integral_projector hX c w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
