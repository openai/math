module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSD.Common BSDSpec.P8.VII CategoryTheory Polynomial

opaque surface : SurfaceData := Classical.choice exists_surface

def J : AV ℚ := surface.jac

namespace J

/-- Abel–Jacobi, base point at infinity. -/
def α : Abel J.spec := surface.α

theorem isJac : α.IsJac := surface.isJac

theorem dim_eq : J.dim = 2 := surface.dim_eq

def pol : SymPol J := surface.pol

theorem principal : IsIso pol.φ := surface.principal

def descent : SignData J.toGS α := surface.descent

def chart : pair ℚ ⟶ J.space := surface.chart

theorem chart_open : AlgebraicGeometry.IsOpenImmersion chart.scheme.left := surface.chart_open

theorem chart_app {K : Type} [Field K] [IsAlgClosed K] (f : ℚ →+* K) (p : PairPt K) :
    chart.app f p = α.mum f p.u p.v :=
  surface.chart_app f p

def θ : pol.L.Section := surface.θ

theorem theta_chart {K : Type} [Field K] (f : ℚ →+* K) (x : J.pt f) :
    θ.app x ≠ 0 ↔ ∃ p : PairPt K, chart.app f p = x :=
  surface.theta_chart f x

theorem transverse {S : Type} [CommRing S] [IsLocalRing S] (f : ℚ →+* S) (p q r : Cpt S)
    (u : IsUnit (p.x - q.x)) (v : IsUnit (r.x - q.x))
    (hx : θ.app (α.app f p + α.app f q + α.app f r) = 0) :
    r = p.flip :=
  surface.transverse f p q r u v hx

theorem reduction {F : Type} [NontriviallyNormedField F] [LocalFld F] (f : ℚ →+* F)
    (h : Healthy (LocalRes F)) :
    (J.bc f).Good ∧ ∃ e : Abel (J.bc f).special.spec, e.IsJac :=
  surface.reduction f h

end J

theorem Healthy.of_charP (k : Type) [Field k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (h₂ : p ≠ 2) (h : p ≠ 2297) : Healthy k := by
  have hu (q : ℕ) (hq : q.Prime) (hne : p ≠ q) : IsUnit (q : k) := by
    rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff k p, Nat.prime_dvd_prime_iff_eq hp hq]
    exact hne
  exact ⟨by simpa using hu _ (by norm_num) h₂, by simpa using hu _ (by norm_num) h⟩

theorem Healthy.localRes {K : Type} [Field K] [NumberField K] [Places K]
    (v : FPlace K) (h₂ : v.p.val ≠ 2) (h : v.p.val ≠ 2297) :
    Healthy (LocalRes v.Completion) := by
  have := v.charP_localRes
  exact Healthy.of_charP _ v.p.prop h₂ h

theorem J.goodAt (v : FPlace ℚ) (h₂ : v.p.val ≠ 2) (h : v.p.val ≠ 2297) : J.GoodAt v :=
  (J.reduction _ (Healthy.localRes v h₂ h)).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
