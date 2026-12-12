module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Chart
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.PrincipalOpen
public import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryPair
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Substitution

/-!
# A deformation chart on which to follow tangent paths

Monomial substitution in an étale chart.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} (W : AffineChart E) (z : ι → W.A) (b : Finset ι) (rate : ι → ℕ)

open Transport

structure DeltaCore (A : Type) [CommRing A] [Algebra E A] where
  v : W.A →ₐ[E] A
  t : A
  w : ι → A
  eqn (i) : v (z i) = t ^ rate i * w i
  unit : ∀ i ∈ b, IsUnit (w i)
  chart : Charted E (splice w t)
  uniq {T : Type} [CommRing T] [Algebra E T] (f g : A →ₐ[E] T)
    (ev : ∀ x, f (v x) = g (v x))
    (et : f t = g t) (ew : ∀ i, f (w i) = g (w i)) : f = g
  lift {T : Type} [CommRing T] [Algebra E T] (a : W.A →ₐ[E] T) (p : T) (r : ι → T)
    (h : ∀ i, a (z i) = p ^ rate i * r i) (u : ∀ i ∈ b, IsUnit (r i)) :
    ∃ f : A →ₐ[E] T, (∀ x, f (v x) = a x) ∧ f t = p ∧ ∀ i, f (w i) = r i

structure Delta where
  R : AffineChart E
  core : DeltaCore W z b rate R.A
  foundation : Charted E z
  star : AffineChart.Away R core.t

variable {W z}

open MvPolynomial

lemma Charted.deltaCore (h : Charted E z) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra E A), Nonempty (DeltaCore W z b rate A) := by
  obtain ⟨r,l⟩ := h.fork (fun i => X (R := E) none ^ rate i * X (some i))
  obtain ⟨c⟩ := trim E (∏ i ∈ b, r.a (X (some i)))
  let y := c.a ∘ (r.a ∘ X)
  refine ⟨c.D,_,_,⟨⟨c.a.comp r.s,y none,y ∘ some,fun i => ?_,?_,?_,?_,?_⟩⟩⟩
  · simp [r.eqn,y]
  · simpa [IsUnit.prod_iff,y] using c.unit
  · rw [show splice (y ∘ some) (y none) = y from funext (by rintro (_|_) <;> rfl)]
    exact ((charted_X _).map r.a r.et).map c.a c.et
  · intro T _ _ f g ev et ew
    refine c.uniq f g (DFunLike.congr_fun (r.uniq (f.comp c.a) (g.comp c.a)
      (DFunLike.congr_fun (show (f.comp c.a).comp r.a = (g.comp c.a).comp r.a from
        MvPolynomial.algHom_ext ?_)) ev))
    rintro (_|i)
    · exact et
    · exact ew i
  · intro T _ _ a p w hw u
    obtain ⟨f,hx,hv⟩ := l (aeval (splice w p)) a (by simp [hw,splice])
    obtain ⟨g,gf⟩ := c.lift f (by simpa [hx,IsUnit.prod_iff,splice] using u)
    exact ⟨g,by simp [gf,hx,hv,splice,y]⟩

variable {b rate} {A : Type} [CommRing A] [Algebra E A] (d : DeltaCore W z b rate A)

lemma DeltaCore.exterior {T : Type} [CommRing T] [Algebra E T]
    (f g : A →ₐ[E] T) (ev : ∀ x, f (d.v x) = g (d.v x))
    (et : f d.t = g d.t) (unit : IsUnit (f d.t)) : f = g := by
  refine d.uniq f g ev et (fun i => (unit.pow (rate i)).mul_right_inj.mp ?_)
  rw [← map_pow,← map_mul, ← d.eqn,ev,d.eqn,map_mul,map_pow,map_pow,et]

variable (D : Delta W z b rate)

abbrev Delta.t := D.core.t
abbrev Delta.w := D.core.w
def Delta.v : Hom D.R.H W.H := AffineChart.hom D.core.v

lemma Delta.eqn (i) : D.v.ψ (z i) = D.t ^ rate i * D.w i := D.core.eqn i

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
