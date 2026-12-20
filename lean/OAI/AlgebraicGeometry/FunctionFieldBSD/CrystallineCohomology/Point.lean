module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Model

/-!
# Pointwise data and laws

Written separately from mod-p comparison and variation in the model for
clarity. Clients can eventually use `m.C`, a package which includes these
data and laws.

The three-term syntomic complex is
`
 M --(D − Pσ, ∇D)--> M ⊕ M --(∇, −1 + PEσ)--> M
`.
Here the degree-0 coordinate module represents N rather than M (the
comparison to M is D, multiplying the Lie coordinates by p).
The point evaluation lands in degree 1 cycles via `(d, θ)` on lift torsors Q.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer Function
open scoped Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k]
  {π : R →+* k} {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}

/-- Our clients will use torsion-free weakly complete test rings. -/
structure GoodTest (p : ℕ) (T : Type) [CommRing T] : Prop where
  wc : WC p T
  regular : IsRegular (p : T)

lemma GoodTest.wTest {T : Type} [CommRing T] (h : GoodTest p T) : WTest p T :=
  ⟨h.wc, Or.inr h.regular⟩

lemma Model.good (m : Model p π U) : GoodTest p R :=
  ⟨m.wc, m.regular⟩

structure QCData (m : Model p π U) where
  Q {T : Type} [CommRing T] (s : R →+* T) : AddCommGrpCat.{0}
  ins {T : Type} [CommRing T] (s : R →+* T) : (m.Idx → T) →+ Q s
  map {T T' : Type} [CommRing T] [CommRing T'] {s : R →+* T} {s' : R →+* T'}
    (φ : T →+* T') (h : φ.comp s = s') : Q s →+ Q s'
  red {T S : Type} [CommRing T] [CommRing S] {s : R →+* T}
    (ρ : T →+* S) (r : k →+* S) (h : ρ.comp s = r.comp π) :
    Q s →+ U.E.atPt r

  G {T : Type} [CommRing T] (s : R →+* T) (δ : Derivation ℤ T T) :
    Matrix m.Idx m.Idx T
  θ {T : Type} [CommRing T] (s : R →+* T) (δ : Derivation ℤ T T) :
    Q s →+ (m.Idx → T)

  P {T : Type} [CommRing T] (s : R →+* T) (σ : T →+* T) :
    Matrix m.Idx m.Idx T
  d {T : Type} [CommRing T] (s : R →+* T) (σ : T →+* T) :
    Q s →+ (m.Idx → T)

namespace QCData

variable (c : QCData m)
variable {T T' S : Type} [CommRing T] [CommRing T'] [CommRing S]

def point {s : R →+* T} (ρ : T →+* S) (r : k →+* S) (h : ρ.comp s = r.comp π) :
    c.Q s →+ A.atPt r :=
  (U.p.pt _).comp (c.red ρ r h)

/-- ∇. -/
def nabla (s : R →+* T) (δ : Derivation ℤ T T) (x : m.Idx → T) : m.Idx → T :=
  δ ∘ x + c.G s δ *ᵥ x

/-- Matrix of linearized F, i.e., Verschiebung. -/
def V (s : R →+* T) (σ : T →+* T) : Matrix m.Idx m.Idx T :=
  c.P s σ * E (i := Fin U.n) (R := T) p

structure LocalLaw (s : R →+* T) : Prop where
  ins_injective : Injective (c.ins s)
  map_id (y : c.Q s) :
    c.map (.id T) (RingHom.id_comp s) y = y
  P_unit {σ : T →+* T} (h : FrobLift p σ) : IsUnit (c.P s σ)
  d_ins {σ : T →+* T} (h : FrobLift p σ) (x : m.Idx → T) :
    c.d s σ (c.ins s x) = D p *ᵥ x - c.P s σ *ᵥ (σ ∘ x)
  θ_ins (δ : Derivation ℤ T T) (x : m.Idx → T) :
    c.θ s δ (c.ins s x) = c.nabla s δ (D p *ᵥ x)
  nabla_d (δ : Derivation ℤ T T) {σ : T →+* T} (h : FrobLift p σ)
    (rel : ∀ a, δ (σ a) = p * σ (δ a)) (y : c.Q s) :
    c.nabla s δ (c.d s σ y) =
      c.θ s δ y - c.V s σ *ᵥ (σ ∘ c.θ s δ y)
  nabla_P (δ : Derivation ℤ T T) {σ : T →+* T} (h : FrobLift p σ)
    (rel : ∀ a, δ (σ a) = p * σ (δ a)) (x : m.Idx → T) :
    c.nabla s δ (c.P s σ *ᵥ (σ ∘ x)) =
      c.V s σ *ᵥ (σ ∘ c.nabla s δ (D p *ᵥ x))

structure RedLaw {s : R →+* T} (ρ : T →+* S) (r : k →+* S)
    (e : ρ.comp s = r.comp π) : Prop where
  red_ins (x : m.Idx → T) :
    c.red ρ r e (c.ins s x) = U.i _ (ρ ∘ x ∘ Sum.inr)
  red_surjective : Surjective (c.red ρ r e)
  exact : Exact (c.ins s) (c.point ρ r e)
  point_surjective : Surjective (c.point ρ r e)

structure MapLaw {s : R →+* T} {s' : R →+* T'}
    (φ : T →+* T') (h : φ.comp s = s') : Prop where
  map_ins (x : m.Idx → T) : c.map φ h (c.ins s x) = c.ins s' (φ ∘ x)
  P_map {σ : T →+* T} {σ' : T' →+* T'}
    (hσ : FrobLift p σ) (hσ' : FrobLift p σ') (e : φ.comp σ = σ'.comp φ) :
    (c.P s σ).map φ = c.P s' σ'
  d_map {σ : T →+* T} {σ' : T' →+* T'}
    (hσ : FrobLift p σ) (hσ' : FrobLift p σ') (e : φ.comp σ = σ'.comp φ)
    (y : c.Q s) : c.d s' σ' (c.map φ h y) = φ ∘ c.d s σ y
  G_map (δ : Derivation ℤ T T) (δ' : Derivation ℤ T' T')
    (e : ∀ a, φ (δ a) = δ' (φ a)) :
    (c.G s δ).map φ = c.G s' δ'
  θ_map (δ : Derivation ℤ T T) (δ' : Derivation ℤ T' T')
    (e : ∀ a, φ (δ a) = δ' (φ a))
    (y : c.Q s) : c.θ s' δ' (c.map φ h y) = φ ∘ c.θ s δ y
  red_map {S S' : Type} [CommRing S] [CommRing S']
    (ρ : T →+* S) (r : k →+* S) (e : ρ.comp s = r.comp π)
    (ρ' : T' →+* S') (r' : k →+* S') (e' : ρ'.comp s' = r'.comp π)
    (ψ : S →+* S') (hψ : ψ.comp r = r') (w : ψ.comp ρ = ρ'.comp φ)
    (y : c.Q s) : c.red ρ' r' e' (c.map φ h y) =
      U.E.mapPt ψ hψ (c.red ρ r e y)
  map_map {T'' : Type} [CommRing T''] (g'' : GoodTest p T'') {s'' : R →+* T''}
    (ψ : T' →+* T'') (hψ : ψ.comp s' = s'') (y : c.Q s) :
    c.map ψ hψ (c.map φ h y) =
      c.map (ψ.comp φ) (by rw [RingHom.comp_assoc,h,hψ]) y

structure Law : Prop where
  localLaw {T : Type} [CommRing T] (g : GoodTest p T) (s : R →+* T) :
    c.LocalLaw s
  redLaw {T S : Type} [CommRing T] [CommRing S] (g : GoodTest p T)
    {s : R →+* T} {ρ : T →+* S} (hr : Reduction p ρ) {r : k →+* S}
    (e : ρ.comp s = r.comp π) :
    c.RedLaw ρ r e
  mapLaw {T T' : Type} [CommRing T] [CommRing T']
    (g : GoodTest p T) (g' : GoodTest p T') {s : R →+* T} {s' : R →+* T'}
    (φ : T →+* T') (h : φ.comp s = s') :
    c.MapLaw φ h

end QCData
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
