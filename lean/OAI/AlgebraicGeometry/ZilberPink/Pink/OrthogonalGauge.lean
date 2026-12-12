module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureAction
import OAI.AlgebraicGeometry.ZilberPink.Pink.EllipticNeighborhood
import Mathlib.Analysis.Matrix.Order

/-!
# Orthogonal gauge on pure group
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain
variable {m : PointedDomain}

def mirror (x : m.dom) : m.moves :=
  ⟨_,m.warm_moves ((m.D.varnish x.val).warm_mem _ iDel_cc)⟩

lemma mirror_smul (g : m.moves) (x : m.dom) :
    mirror (g • x) = g * mirror x * g⁻¹ :=
  Subtype.ext (h_act g.property x _)

lemma continuous_mirror : Continuous (mirror (m := m)) :=
  ((m.D.continuous_h _).comp continuous_subtype_val).subtype_mk _

abbrev model (O : GL m.P.n ℂ) : m.moves →* GL m.P.n ℂ :=
  ((MulAut.conj O).toMonoidHom.comp m.P.std).comp m.moves.subtype

/-- The coordinates transform O, from the original ones to orthonormal ones. -/
structure OrthogonalGauge (x : m.dom) where
  prime : m.Prime
  O : GL m.P.n ℂ
  ad (g : m.moves) : star (model O g) = model O (mirror x * g⁻¹ * mirror x)

namespace Prime
variable (p : m.Prime)
include p

lemma sq (x : m.dom) : mirror x * mirror x = 1 := Subtype.ext (p.J_sq x)

lemma fix (x : m.dom) : mirror x • x = x :=
  p.fixed _ _ (fun _ => (Commute.all _ _).map (m.h x).hom)

open scoped MatrixOrder ComplexOrder in
lemma optic (x : m.dom) : Nonempty (OrthogonalGauge x) := by
  obtain ⟨l⟩ := p.lens
  obtain ⟨o,u,e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    (l.pos x).isStrictlyPositive
  let O := u.unit
  let B := l.isUnit.unit
  let J := (mirror x).val.val
  have sq : J * J = 1 := congrArg (fun g : m.moves => g.val.val) (p.sq x)
  have gram : star O * O = B * J := Units.ext e.symm
  refine ⟨⟨p,O,fun g => ?_⟩⟩
  let G := g.val.val
  have pair : star G * B = B * G⁻¹ := by
    refine eq_mul_inv_iff_mul_eq.mpr (Units.ext ?_)
    change (m.P.mat g.val)ᴴ * _ * _ = _
    rw [p.herm]
    exact l.paired g.val
  change star (O * G * O⁻¹) = O * (J * G⁻¹ * J) * O⁻¹
  rw [star_mul,star_mul,star_inv,inv_mul_eq_iff_eq_mul, ← mul_assoc (star O),
    eq_mul_inv_iff_mul_eq, mul_assoc,← mul_assoc (star O),gram,← mul_assoc, pair]
  simp only [← mul_assoc]
  rw [mul_assoc B J,sq,mul_one]

end Prime
namespace OrthogonalGauge
variable {x : m.dom} (s : OrthogonalGauge x)

abbrev f := model s.O

lemma inj : Function.Injective s.f :=
  (MulAut.conj s.O).injective.comp (Subtype.val_injective.comp Subtype.val_injective)

lemma continuous : Continuous s.f :=
  (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const

lemma unit {g} (h : g • x = x) : star (s.f g) = (s.f g)⁻¹ := by
  rw [s.ad, ← map_inv]
  have t := mirror_smul g x
  rw [h] at t
  congr 1
  nth_rw 2 [t]
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel_right,s.prime.sq,one_mul]
