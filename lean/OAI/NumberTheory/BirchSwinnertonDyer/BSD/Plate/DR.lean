module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgebraicTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ev
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Inside

/-!
# Algebraic de Rham realization

Basic notation and extension of scalars.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {D E K : Dia (QP R)} {k l : ℤ}
variable {C C' : Dia (SNC R)} {X Y Z : QP R} {P Q : SNC R}

namespace Dia

/-- Algebraic de Rham cohomology. -/
abbrev dR (D : Dia (QP R)) : DG := D.ev (Alg R)

/-- Pullback. -/
abbrev Hom.dR (f : D.Hom E k) : E.dR.Hom D.dR k := f.ev (Alg R)

lemma Hom.dR_linear (f : D.Hom E k) : f.dR.Linear R :=
  f.ev_linear _ _

section
variable (D)

/-- Extension of scalars. -/
@[instance_reducible] def extDR (a : R →+* S) : D.dR.Hom (D.bc a).dR :=
  (Alg.bc a).ev D

lemma extDR_semilinear (a : R →+* S) : (D.extDR a).Semilinear a :=
  (Alg.bc_semilinear a).ev D

@[simp] lemma extDR_smul (a : R →+* S) (r : R) (x) :
    D.extDR a (r • x) = a r • D.extDR a x :=
  D.extDR_semilinear a r x

lemma extDR_cl (a : R →+* S) (x) (h : (D.eval (Alg R)).Cycle x) :
    D.extDR a ((D.eval (Alg R)).cl x h) =
      ((D.bc a).eval (Alg S)).cl ((Alg.bc a).eval D x) (((Alg.bc a).eval D).cycle h) :=
  (Alg.bc a).ev_cl D x h

@[simp] lemma extDR_id : D.extDR (.id R) = D.dR.id := by
  unfold extDR
  rw [Alg.bc_id]
  exact Theory.Hom.ev_id _ _

lemma extDR_comp (b : S →+* T) (a : R →+* S) :
    D.extDR (b.comp a) = ((D.bc a).extDR b).comp (D.extDR a) := by
  unfold extDR
  rw [Alg.bc_comp]
  exact Theory.Hom.ev_comp ..

lemma extDR_extDR (a : R →+* S) (b : S →+* T) (x) :
    (D.bc a).extDR b (D.extDR a x) = D.extDR (b.comp a) x := by
  rw [extDR_comp]
  rfl

lemma dR_bcTransport_extDR {a b : R →+* S} (h : a = b) (x) :
    (D.bcTransport h).hom.dR (D.extDR b x) = D.extDR a x := by
  subst b; simp

lemma extDR_bijective_id {a : R →+* R} (h : a = .id R) :
    Function.Bijective (D.extDR a) := by
  subst a
  rw [extDR_id]
  exact Function.bijective_id

lemma extDR_bijective_comp (a : R →+* S) (b : S →+* R) (h : b.comp a = .id R) :
    Function.Bijective ((D.bc a).extDR b ∘ D.extDR a) := by
  have h' := D.extDR_bijective_id h
  rw [extDR_comp] at h'
  exact h'

lemma extDR_bijective_inv (a : R →+* S) (b : S →+* R)
    (h : b.comp a = .id R) (g : a.comp b = .id S) :
    Function.Bijective (D.extDR a) := by
  have h' := D.extDR_bijective_comp _ _ h
  have g' := ((D.bc a).extDR_bijective_comp _ _ g).injective.of_comp
  refine ⟨h'.injective.of_comp, fun y => ?_⟩
  obtain ⟨x,e⟩ := h'.surjective ((D.bc a).extDR b y)
  exact ⟨x,g' e⟩

lemma extDR_bijective (a : R →+* S) (h : Function.Bijective a) :
    Function.Bijective (D.extDR a) :=
  let e := RingEquiv.ofBijective a h
  D.extDR_bijective_inv a e.symm.toRingHom
    (RingHom.ext fun x => e.symm_apply_apply x)
    (RingHom.ext fun x => e.apply_symm_apply x)

end

lemma extDR_dR (f : D.Hom E k) (a : R →+* S) (x) :
    D.extDR a (f.dR x) = (f.bc a).dR (E.extDR a x) :=
  (Alg.bc a).ev_natural f x

/-- Algebraic logarithmic de Rham cohomology. -/
abbrev logDR (C : Dia (SNC R)) : DG := C.ev (AlgLog R)

/-- Pullback. -/
abbrev Hom.logDR (f : C.Hom C' k) : C'.logDR.Hom C.logDR k := f.ev (AlgLog R)

lemma Hom.logDR_linear (f : C.Hom C' k) : f.logDR.Linear R :=
  f.ev_linear _ _

section
variable (C)

@[instance_reducible] def fromLog : C.logDR.Hom C.inside.dR :=
  (AlgLog.restrict R).ev C

@[instance_reducible] def extLogDR (a : R →+* S) :
    C.logDR.Hom (C.cbc a).logDR :=
  (AlgLog.bc a).ev C

lemma fromLog_linear : C.fromLog.Linear R :=
  (AlgLog.restrict_linear R).ev C

@[simp] lemma fromLog_smul (r : R) (x) :
    C.fromLog (r • x) = r • C.fromLog x :=
  C.fromLog_linear r x

lemma extLogDR_semilinear (a : R →+* S) : (C.extLogDR a).Semilinear a :=
  (AlgLog.bc_semilinear a).ev C

@[simp] lemma extLogDR_smul (a : R →+* S) (r : R) (x) :
    C.extLogDR a (r • x) = a r • C.extLogDR a x :=
  C.extLogDR_semilinear a r x

lemma extDR_fromLog (a : R →+* S) (x) :
    C.inside.extDR a (C.fromLog x) = (C.cbc a).fromLog (C.extLogDR a x) := by
  have h := congrArg (fun α => Theory.Hom.ev α C x) (AlgLog.bc_restrict a)
  simp only [Theory.Hom.ev_comp] at h
  exact h

end

lemma fromLog_logDR (f : C.Hom C' k) (x) :
    C.fromLog (f.logDR x) = f.inside.dR (C'.fromLog x) :=
  (AlgLog.restrict R).ev_natural f x

lemma extLogDR_logDR (f : C.Hom C' k) (a : R →+* S) (x) :
    C.extLogDR a (f.logDR x) = (f.cbc a).logDR (C'.extLogDR a x) :=
  (AlgLog.bc a).ev_natural f x

end Dia

namespace QP

/-- Algebraic de Rham cohomology. -/
abbrev dR (X : QP R) : DG := ((Alg R).obj X).H

lemma dR_ge (X : QP R) : X.dR.GE 0 :=
  (Alg.ge X).H

/-- Unit. -/
@[instance_reducible] def dOne (X : QP R) : X.dR :=
  ((Alg R).obj X).cl _ (Alg.cycle_one X)

lemma deg_dOne (X : QP R) : X.dR.Deg 0 X.dOne :=
  (Alg.deg_one X).cl _

namespace Hom

/-- Pullback. -/
@[instance_reducible] def dR (f : X ⟶ Y) : Y.dR.Hom X.dR :=
  ((Alg R).pull f).H

lemma dR_linear (f : X ⟶ Y) : f.dR.Linear R :=
  ((Alg R).pull_linear R f).H

@[simp] lemma dR_smul (f : X ⟶ Y) (r : R) (x) :
    f.dR (r • x) = r • f.dR x :=
  f.dR_linear r x

@[simp] lemma dR_id (X : QP R) : dR (𝟙 X) = X.dR.id := by
  have h : (Alg R).pull (𝟙 X) = ((Alg R).obj X).id :=
    DG.Hom.ext ((Alg R).pull_id X)
  simp [dR, h]

@[simp] lemma dR_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).dR = f.dR.comp g.dR := by
  have h : (Alg R).pull (f ≫ g) = ((Alg R).pull f).comp ((Alg R).pull g) :=
    DG.Hom.ext ((Alg R).pull_comp f g)
  simp [dR, h]

lemma dR_cl (f : X ⟶ Y) (x) (h : ((Alg R).obj Y).Cycle x) :
    f.dR (((Alg R).obj Y).cl x h) =
      ((Alg R).obj X).cl ((Alg R).pull f x) (((Alg R).pull f).cycle h) :=
  DG.Hom.H_cl ..

@[simp] lemma dR_dOne (f : X ⟶ Y) : f.dR Y.dOne = X.dOne := by
  rw [dOne, dR_cl]
  exact DG.cl_congr (Alg.pull_one f)

end Hom

section
variable (X)

/-- Extension of scalars. -/
@[instance_reducible] def extDR (a : R →+* S) : X.dR.Hom (X.bc a).dR :=
  ((Alg.bc a).app X).H

lemma extDR_semilinear (a : R →+* S) : (X.extDR a).Semilinear a :=
  (Alg.bc_semilinear a X).H

@[simp] lemma extDR_smul (a : R →+* S) (r : R) (x) :
    X.extDR a (r • x) = a r • X.extDR a x :=
  X.extDR_semilinear a r x

lemma extDR_cl (a : R →+* S) (x) (h : ((Alg R).obj X).Cycle x) :
    X.extDR a (((Alg R).obj X).cl x h) =
      ((Alg S).obj (X.bc a)).cl ((Alg.bc a).app X x) (((Alg.bc a).app X).cycle h) :=
  DG.Hom.H_cl ..

@[simp] lemma extDR_dOne (a : R →+* S) : X.extDR a X.dOne = (X.bc a).dOne := by
  rw [dOne, extDR_cl]
  exact DG.cl_congr (Alg.bc_one a X)

@[simp] lemma extDR_id : X.extDR (.id R) = X.dR.id := by
  unfold extDR
  rw [Alg.bc_id]
  exact DG.Hom.H_id _

lemma extDR_comp (b : S →+* T) (a : R →+* S) :
    X.extDR (b.comp a) = ((X.bc a).extDR b).comp (X.extDR a) := by
  unfold extDR
  rw [Alg.bc_comp]
  exact DG.Hom.H_comp _ _

lemma extDR_extDR (a : R →+* S) (b : S →+* T) (x) :
    (X.bc a).extDR b (X.extDR a x) = X.extDR (b.comp a) x := by
  rw [extDR_comp]
  rfl

lemma dR_bcTransport_extDR {a b : R →+* S} (h : a = b) (x) :
    (X.bcTransport h).hom.dR (X.extDR b x) = X.extDR a x := by
  subst b; simp

lemma extDR_bijective (a : R →+* S) (h : Function.Bijective a) :
    Function.Bijective (X.extDR a) :=
  (Dia.of X).extDR_bijective a h

end

lemma extDR_dR (f : X ⟶ Y) (a : R →+* S) (x) :
    X.extDR a (f.dR x) = (f.bc a).dR (Y.extDR a x) :=
  Dia.extDR_dR (Dia.ofHom f) a x

end QP

namespace Dia

lemma dR_of (X : QP R) : (of X).dR = X.dR := rfl

lemma dR_ofHom (f : X ⟶ Y) : (ofHom f).dR = f.dR := rfl

lemma extDR_of (X : QP R) (a : R →+* S) : (of X).extDR a = X.extDR a := rfl

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
