module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SymPol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSD.Common BSDSpec.P8.VII CategoryTheory Polynomial

/-- Identification of the two-torsion and associated Kummer evaluations.
The `evaluate` field gives a root `z` of the regularized descent value and its
transformation law in terms of the sign, for any Mumford presentation and
any choice of half; in particular this applies to the `IsJac` canonical form. -/
structure SignData (A : GS ℚ) (e : Abel A.spec) where
  sign {K : Type} [Field K] [IsAlgClosed K] (f : ℚ →+* K) :
    ntors (A.pt f) 2 →+ (Branch K → ZMod 2)
  sign_injective {K : Type} [Field K] [IsAlgClosed K] (f : ℚ →+* K) :
    Function.Injective (sign f)
  sign_image {K : Type} [Field K] [IsAlgClosed K] (f : ℚ →+* K) (s : Branch K → ZMod 2) :
    (∃ t, sign f t = s) ↔ ∑ θ, s θ = 0
  sign_map {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
      {f : ℚ →+* K} {g : ℚ →+* L} (i : K →+* L) (h : i.comp f = g)
      (t : ntors (A.pt f) 2) (θ : Branch K) :
    sign g (ntors.map 2 (A.map i h) t) (θ.map i) = sign f t θ
  evaluate {K : Type} [Field K] [IsAlgClosed K] (f : ℚ →+* K) (θ : Branch K)
      (u v : K[X]) (h : u ∣ quintic K - v ^ 2) (q : A.pt f) (hq : (2 : ℕ) • q = e.mum f u v) :
    ∃ z : K, z ^ 2 = delta θ u ∧
      ∀ (σ : K →+* K), σ θ.x = θ.x → u.map σ = u → v.map σ = v →
        ∀ (t : ntors (A.pt f) 2), (t : A.pt f) = A.map σ (Subsingleton.elim _ _) q - q →
          (σ z = z ↔ sign f t θ = 0)

/-- The geometric construction and the properties used here. -/
structure SurfaceData where
  jac : AV ℚ
  α : Abel jac.spec
  isJac : α.IsJac
  dim_eq : jac.dim = 2
  pol : SymPol jac
  principal : IsIso pol.φ
  descent : SignData jac.toGS α
  chart : pair ℚ ⟶ jac.space
  chart_open : AlgebraicGeometry.IsOpenImmersion chart.scheme.left
  chart_app {K : Type} [Field K] [IsAlgClosed K] (f : ℚ →+* K) (p : PairPt K) :
    chart.app f p = α.mum f p.u p.v
  θ : pol.L.Section
  theta_chart {K : Type} [Field K] (f : ℚ →+* K) (x : jac.pt f) :
    θ.app x ≠ 0 ↔ ∃ p : PairPt K, chart.app f p = x
  transverse {S : Type} [CommRing S] [IsLocalRing S] (f : ℚ →+* S) (p q r : Cpt S)
      (u : IsUnit (p.x - q.x)) (v : IsUnit (r.x - q.x))
      (hx : θ.app (α.app f p + α.app f q + α.app f r) = 0) :
    r = p.flip
  reduction {F : Type} [NontriviallyNormedField F] [LocalFld F] (f : ℚ →+* F)
      (h : Healthy (LocalRes F)) :
    (jac.bc f).Good ∧ ∃ e : Abel (jac.bc f).special.spec, e.IsJac

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
