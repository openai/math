module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.AG.QSubtype
public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs
import OAI.AlgebraicGeometry.ZilberPink.AG.QDescent

/-!
# Galois action compatibility with `OAI.NumberTheory.Transcendence.Groups`
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open OAI.NumberTheory.Transcendence.Groups

class TwistCompat (X : Type) [Var X] [QForm X] [HasSigma X] : Prop where
  qconj_eq_twist (σ : QGal) : (qconj σ : X → X) = twist σ.toRingEquiv

export TwistCompat (qconj_eq_twist)

variable {X Y : Type} [Var X] [QForm X] [HasSigma X] [TwistCompat X]
  [Var Y] [QForm Y] [HasSigma Y] [TwistCompat Y]

instance : TwistCompat ℂ := ⟨fun _ => funext fun _ => qconj_complex ..⟩

instance : TwistCompat (X × Y) where
  qconj_eq_twist σ := by
    ext1 ⟨x,y⟩
    rw [qconj_prodMk,qconj_eq_twist,qconj_eq_twist]
    rfl

instance {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Var (A i)] [∀ i, QForm (A i)]
    [∀ i, HasSigma (A i)] [∀ i, TwistCompat (A i)] : TwistCompat (∀ i, A i) where
  qconj_eq_twist σ := by
    ext x i
    rw [qconj_pi_apply,qconj_eq_twist]
    rfl

instance {m n : Type} [Finite m] [Finite n] : TwistCompat (Matrix m n ℂ) :=
  inferInstanceAs (TwistCompat (m → n → ℂ))

lemma forall_fixes_qbar {P : GalC → Prop} :
    (∀ σ, Fixes σ qbar → P σ) ↔ ∀ σ : QGal, P σ.toRingEquiv :=
  ⟨fun h σ => h _ σ.commutes, fun h σ k => h {σ with commutes' := k}⟩

lemma qpt_iff_isRationalPoint {x : X} : QPt x ↔ IsRationalPoint qbar x := by
  simp only [QPt, qconj_eq_twist, IsRationalPoint, forall_fixes_qbar]

lemma defined_iff_definedOver {s : Set X} : Defined s ↔ DefinedOver qbar s := by
  simp only [Defined, qconj_eq_twist, DefinedOver, forall_fixes_qbar]

lemma qmorph_iff_equivariantOver {f : X → Y} : QMorph f ↔ Morph f ∧ EquivariantOver qbar f := by
  simp only [qmorph_iff, qconj_eq_twist, EquivariantOver, forall_fixes_qbar]

lemma qmorph_iff_rationalOn {s : Set X} [Fact (ZLC s)] [Fact (Defined s)] {f : s → Y} :
    QMorph f ↔ Morph f ∧ RationalOn qbar f := by
  rw [qmorph_iff,RationalOn,forall_fixes_qbar]
  simp only [← qconj_eq_twist]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h σ x hx hx'
    rw [h]; exact congrArg _ (Subtype.ext (qconj_val ..))
  · intro h σ x
    have k : qconj σ x.val ∈ s := (Fact.out : Defined s) σ x.prop
    exact (h σ x.val x.prop k).trans (congrArg _ (Subtype.ext (qconj_val ..).symm))

end OAI.AlgebraicGeometry.ZilberPink.AG
