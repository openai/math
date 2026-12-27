module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Poly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Principal open geometry

Strict point identification and base change.
Coordinate algebra (`Sch.Func`) is a localization; coordinate functions
have strict formulas on points (variation in this algebra is by `Sch.funcBc`).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate MvPolynomial

namespace BSD.P6.PoGeo

noncomputable section

variable {I R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace U
variable (σ : Poly I R)

private abbrev L := Localization.Away σ.val
private abbrev j := algebraMap (MvPolynomial I R) (L σ)
private abbrev tuple (i : I) := j σ (X i)
private abbrev pt (a : R →+* S) := {x : I → S // IsUnit ((σ.bc a).eval x)}


private lemma eval_tuple :
    eval₂Hom (algebraMap R (L σ)) (tuple σ) = j σ :=
  ringHom_ext (fun _ => by simp; rfl) (fun _ => by simp)

private lemma unit_tuple : IsUnit ((σ.bc (algebraMap R (L σ))).eval (tuple σ)) := by
  rw [Poly.eval_bc]
  change IsUnit (eval₂Hom _ _ _)
  rw [eval_tuple]
  exact IsLocalization.Away.algebraMap_isUnit σ.val

private def coordinates (a : R →+* S)
    (f : (Sch.spec (algebraMap R (L σ))).pt a) : pt σ a :=
  ⟨fun i => f.val (tuple σ i), by
    rw [← Poly.map_eval_bc _ _ f.property]
    exact (unit_tuple σ).map _⟩

private lemma bijective_coordinates (a : R →+* S) : Function.Bijective (coordinates σ a) := by
  constructor
  · intro f g h
    refine Subtype.ext (IsLocalization.ringHom_ext (Submonoid.powers σ.val)
      (ringHom_ext ?_ ?_))
    · exact fun r => DFunLike.congr_fun (f.property.trans g.property.symm) r
    · exact fun i => congr($(h).val i)
  · rintro ⟨x,hx⟩
    rw [Poly.eval_bc] at hx
    change IsUnit (eval₂Hom a x σ.val) at hx
    let f : L σ →+* S := IsLocalization.Away.lift σ.val hx
    have hf : f.comp (j σ) = eval₂Hom a x := IsLocalization.Away.lift_comp ..
    refine ⟨⟨f, ?_⟩, Subtype.ext (funext fun i => ?_)⟩
    · apply RingHom.ext
      intro r
      exact (DFunLike.congr_fun hf (C r)).trans (by simp)
    · exact (DFunLike.congr_fun hf (X i)).trans (by simp)


private def cor (a : R →+* S) :=
  Equiv.ofBijective (coordinates σ a) (bijective_coordinates σ a)

@[instance_reducible, expose] public def space : Sch R where
  pt a := {x // IsUnit ((σ.bc a).eval x)}
  map b h x := ⟨fun i => b (x.val i), by
    rw [← Poly.map_eval_bc _ _ h]
    exact x.property.map _⟩
  representable := by
    refine ⟨.affine _ (fun a => (cor σ a).symm) ?_⟩
    intro S T _ _ a c b h x
    obtain ⟨f,rfl⟩ := (cor σ a).surjective x
    erw [(cor σ a).symm_apply_apply f]
    exact congrArg Subtype.val ((cor σ c).symm_apply_apply
      ((Sch.spec _).map b h f))

private def gen : (space σ).pt (algebraMap R (L σ)) := ⟨tuple σ, unit_tuple σ⟩

private theorem univ_gen : Sch.Univ (gen σ) :=
  Sch.univ_iff.mpr fun a => bijective_coordinates σ a

private theorem aff_space : (space σ).Aff := (univ_gen σ).aff

@[expose] public def incl : space σ ⟶ Sch.affineSpace R I where
  app _ x := x.val
  naturality := by intros; rfl

private instance : IsOpenImmersion (incl σ).scheme.left := by
  have : IsIso ((space σ).probe (gen σ)) := by
    rw [Sch.prop_probe_iff (@IsIso _ _), Sch.isIso_scheme_iff]
    exact univ_gen σ
  rw [← MorphismProperty.cancel_left_of_respectsIso (@IsOpenImmersion)
    ((space σ).probe (gen σ)), ← Sch.probe_app, Sch.AffineSpace.probe_eq]
  rw [show (incl σ).app _ (gen σ) = tuple σ from rfl, eval_tuple]
  have : IsOpenImmersion (spMap (j σ)) := by
    unfold spMap j L
    infer_instance
  infer_instance

private theorem dim_space [Finite I] :
    SmoothOfRelativeDimension (Nat.card I) (space σ).scheme.hom := by
  rw [← Over.w (incl σ).scheme]
  apply IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension _)
  infer_instance

end U

public section

variable [Finite I] (σ : Poly I R)

@[instance_reducible, expose] def U : QP R where
  space := U.space σ
  qc := by have := (U.aff_space σ).scheme; infer_instance
  qp := by exact (QProj.affine R I).of_immersion (U.incl σ)
  smooth := by have := U.dim_space σ; exact SmoothOfRelativeDimension.smooth (Nat.card I) _

namespace U

lemma bc (a : R →+* S) : (U σ).bc a = U (σ.bc a) := rfl

/-- Inclusion of the principal open into affine space. -/
@[expose] def ι : U σ ⟶ QP.affine R I := ⟨incl σ⟩

instance : IsOpenImmersion (ι σ).hom.scheme.left :=
  inferInstanceAs (IsOpenImmersion (incl σ).scheme.left)

@[simp] lemma ι_app {a : R →+* S} (p : (U σ).space.pt a) :
    (ι σ).hom.app a p = p.val := rfl

lemma map_val {a : R →+* S} {b : R →+* T}
    (i : S →+* T) (h : i.comp a = b) (p : (U σ).space.pt a) :
    ((U σ).space.map i h p).val = fun k => i (p.val k) := rfl

instance : (U σ).space.Aff := aff_space σ

instance : IsAffine (U σ).space.scheme.left := (aff_space σ).scheme

instance : SmoothOfRelativeDimension (Nat.card I) (U σ).space.scheme.hom := dim_space σ

instance {n} (σ : Poly (Fin n) R) :
    SmoothOfRelativeDimension n (U σ).space.scheme.hom := by
  have h := dim_space σ
  rw [Nat.card_fin] at h
  exact h

@[reducible, expose] def Reg := (U σ).space.Func

def x (i : I) : Reg σ := (U σ).space.gpt.val i

@[expose] def eval : MvPolynomial I R →ₐ[R] Reg σ := aeval (x σ)

@[simp] lemma eval_X (i : I) : eval σ (X i) = x σ i := aeval_X _ _

@[simp] lemma eval_C (r : R) : eval σ (C r) = algebraMap R (Reg σ) r := aeval_C ..

variable {σ} {a : R →+* S}

@[simp] lemma eval_x (p : (U σ).space.pt a) (i : I) :
    (U σ).space.eval p (x σ i) = p.val i := by
  exact congr($(Sch.map_eval_gpt p).val i)

lemma eval_eval (p : (U σ).space.pt a) (P : MvPolynomial I R) :
    (U σ).space.eval p (eval σ P) = eval₂ a p.val P := by
  have : ((U σ).space.eval p).comp (eval σ).toRingHom = eval₂Hom a p.val :=
    ringHom_ext (by simp) (by simp)
  exact DFunLike.congr_fun this P

lemma eval_poly (p : (U σ).space.pt a) (P : Poly I R) :
    (U σ).space.eval p (eval σ P.val) = (P.bc a).eval p.val := by
  rw [Poly.eval_bc, eval_eval]

variable (σ)

@[expose] def den : Reg σ := eval σ σ.val

@[simp] lemma eval_den (p : (U σ).space.pt a) :
    (U σ).space.eval p (den σ) = (σ.bc a).eval p.val := eval_poly p σ

lemma isUnit_den : IsUnit (den σ) := by
  simpa using (show IsUnit ((U σ).space.eval (U σ).space.gpt (den σ)) by
    rw [eval_den]
    exact (U σ).space.gpt.property)

@[expose] def inv : Reg σ := Ring.inverse (den σ)

@[simp] lemma den_inv : den σ * inv σ = 1 := Ring.mul_inverse_cancel _ (isUnit_den σ)

@[simp] lemma inv_den : inv σ * den σ = 1 := (mul_comm ..).trans (den_inv σ)

lemma eval_inv (p : (U σ).space.pt a) :
    (U σ).space.eval p (inv σ) = Ring.inverse ((σ.bc a).eval p.val) := by
  apply p.property.mul_left_cancel
  rw [Ring.mul_inverse_cancel _ p.property, ← eval_den, ← map_mul, den_inv, map_one]

/-- Coordinate algebra base change. -/
@[expose] def regBc (f : R →+* S) : Reg σ →+* Reg (σ.bc f) :=
  (U σ).space.funcBc f

lemma eval_regBc (f : R →+* S) {b : S →+* T}
    (p : (U (σ.bc f)).space.pt b) (y : Reg σ) :
    (U (σ.bc f)).space.eval p (regBc σ f y) =
      (U σ).space.eval (f := b.comp f) p y :=
  Sch.eval_funcBc f p y

@[simp] lemma regBc_x (f : R →+* S) (i) :
    regBc σ f (x σ i) = x (σ.bc f) i := by
  apply Sch.func_ext
  intros
  rw [eval_regBc, eval_x, eval_x]

@[simp] lemma regBc_den (f : R →+* S) :
    regBc σ f (den σ) = den (σ.bc f) := by
  apply Sch.func_ext
  intros
  rw [eval_regBc, eval_den, eval_den]
  rfl

@[simp] lemma regBc_inv (f : R →+* S) :
    regBc σ f (inv σ) = inv (σ.bc f) := by
  apply Sch.func_ext
  intros
  rw [eval_regBc, eval_inv, eval_inv]
  rfl

lemma regBc_poly (f : R →+* S) (P : Poly I R) :
    regBc σ f (eval σ P.val) = eval (σ.bc f) (P.bc f).val := by
  apply Sch.func_ext
  intros
  rw [eval_regBc, eval_poly, eval_poly]
  rfl

lemma regBc_eval (f : R →+* S) (P : MvPolynomial I R) :
    regBc σ f (eval σ P) = eval (σ.bc f) (MvPolynomial.map f P) := by
  simpa using regBc_poly σ f (Poly.of P)

lemma localization :
    letI := (eval σ).toRingHom.toAlgebra
    IsLocalization.Away σ.val (Reg σ) := by
  let := (eval σ).toRingHom.toAlgebra
  let e : Reg σ ≃ₐ[MvPolynomial I R] L σ :=
    { RingEquiv.ofBijective ((U σ).space.eval (gen σ)) (univ_gen σ).bijective with
      commutes' := fun p => (eval_eval (σ:=σ) (gen σ) p).trans
        (DFunLike.congr_fun (eval_tuple σ) p) }
  exact IsLocalization.isLocalization_of_algEquiv _ e.symm

lemma fraction (y : Reg σ) :
    ∃ n : ℕ, ∃ P, y = eval σ P * inv σ ^ n := by
  let := (eval σ).toRingHom.toAlgebra
  have := localization σ
  obtain ⟨n,P,h⟩ := IsLocalization.Away.surj σ.val y
  change y * den σ ^ n = eval σ P at h
  exact ⟨n,P,by rw [← h, mul_assoc, ← mul_pow, den_inv, one_pow, mul_one]⟩

open TrivSqZeroExt in
lemma exists_derivation (z : I → Reg σ) :
    ∃ D : Derivation R (Reg σ) (Reg σ), ∀ i, D (x σ i) = z i := by
  let f := (fstHom R (Reg σ) (Reg σ)).toRingHom
  have fc : f.comp (algebraMap R _) = algebraMap R _ := rfl
  let p : (U σ).space.pts (TrivSqZeroExt (Reg σ) (Reg σ)) :=
    ⟨fun i => ⟨x σ i, z i⟩, by
      rw [isUnit_iff_isUnit_fst]
      change IsUnit (f _)
      rw [Poly.map_eval_bc σ f fc]
      exact (U σ).space.gpt.property⟩
  let g := (U σ).space.evalPts p
  have hg (y) : (g y).fst = y := by
    change f ((U σ).space.eval p y) = y
    rw [← Sch.eval_map_apply f fc,
      show (U σ).space.map f fc p = (U σ).space.gpt from rfl, Sch.eval_gpt]
    rfl
  refine ⟨{
    toFun y := (g y).snd
    map_add' := by intros; simp
    map_smul' := by intros; simp
    map_one_eq_zero' := by simp
    leibniz' := by intros; simp [hg]; exact mul_comm ..
  }, fun i => ?_⟩
  change ((U σ).space.eval p (x σ i)).snd = _
  rw [eval_x]
  rfl

open Classical in
def diff (i : I) : Derivation R (Reg σ) (Reg σ) :=
  (exists_derivation σ (fun j => if i = j then 1 else 0)).choose

@[simp] lemma diff_x [DecidableEq I] (i j : I) :
    diff σ i (x σ j) = if i = j then 1 else 0 :=
  ((exists_derivation σ
    (fun j => @ite _ (i = j) (Classical.propDecidable _) 1 0)).choose_spec j).trans (by split_ifs <;> rfl)

lemma diff_eval (i : I) (P : MvPolynomial I R) :
    diff σ i (eval σ P) = eval σ (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add => simp [*]
  | mul_X _ j _ =>
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, eq_comm (a:=j), *, apply_ite]

lemma diff_inv (i : I) :
    diff σ i (inv σ) = -(inv σ ^ 2 * diff σ i (den σ)) := by
  have := congrArg (diff σ i) (den_inv σ)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero,
    add_eq_zero_iff_eq_neg] at this
  rw [sq, mul_assoc, ← mul_neg, ← this, ← mul_assoc, inv_den, one_mul]

end U
end

end

end BSD.P6.PoGeo

end OAI.NumberTheory.BirchSwinnertonDyer
