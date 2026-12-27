module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOverDef

/-!
# Fixed abelian variety
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

open CategoryTheory

/-- Every infinite subgroup is Zariski-dense. -/
def AbsSimple {K : Level} (A : AV K) : Prop :=
  ∀ P : AddSubgroup ((A.bc (algebraMap K Qbar)).pts Qbar),
    Infinite P → Dense ((A.bc (algebraMap K Qbar)).space.support ''
      (P : Set ((A.bc (algebraMap K Qbar)).pts Qbar)))

structure Surface where
  K : Level
  A : AV K
  pos : 0 < A.dim
  simple : AbsSimple A
  P : Biext A.toGS A.toGS
  m : ℕ
  n : ℕ
  npos : 0 < n
  s : Fin n → ((P.diagonal (𝟙 _)) ^ m).Section
  gen : LineBundle.Generated s
  closed : AlgebraicGeometry.IsClosedImmersion gen.toPS.scheme.left
  dup : Fin n → MvPolynomial (Fin n) K
  dup_degree i : (dup i).IsHomogeneous 4
  dup_coords {R : Type} [CommRing R] [IsLocalRing R]
      (f : K →+* R) {x : A.pt f} {z : Fin n → R} :
    (gen.toPS.app f x).Coords z →
    (gen.toPS.app f (2 • x)).Coords (fun i => (dup i).eval₂ f z)

abbrev Above (q : Nat.Primes) := PlaceOver (.finite (ratPlace q))

abbrev Gal (K : Level) : Subgroup GQ := K.toIntermediateField.fixingSubgroup

lemma mem_gal_iff {K : Level} {σ : GQ} : σ ∈ Gal K ↔ K.res σ = 1 := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => AlgEquiv.ext fun x => Subtype.ext ?_, fun h x hx => ?_⟩
  · rw [Level.coe_res]
    exact h _ x.property
  · rw [← Level.coe_res σ (⟨x,hx⟩ : K), h]
    rfl

namespace Surface

variable (X : Surface)

abbrev g := X.A.dim

abbrev I := Fin X.n

instance : NeZero X.n := ⟨X.npos.ne'⟩

abbrev emb : X.A.space ⟶ PS X.K X.I := LineBundle.Generated.toPS X.gen

abbrev Pt := X.A.pts Qbar

def act (σ : Gal X.K) : X.Pt →+ X.Pt :=
  X.A.map σ.val.toRingHom (RingHom.ext fun x =>
    (IntermediateField.mem_fixingSubgroup_iff ..).mp σ.property x x.property)

abbrev image (x : X.Pt) : PS.Point X.I Qbar :=
  X.emb.app (algebraMap X.K Qbar) x

abbrev Coords (x : X.Pt) (z : X.I → Qbar) := (X.image x).Coords z

lemma exists_coords (x : X.Pt) : ∃ z, X.Coords x z := by
  obtain ⟨_,h⟩ := (X.image x).exists_inChart
  exact ⟨_,h.coords⟩

/-- Arbitrarily chosen coordinates (not normalized or equivariant). -/
def coords (x : X.Pt) := (X.exists_coords x).choose

lemma coords_spec (x : X.Pt) : X.Coords x (X.coords x) :=
  (X.exists_coords x).choose_spec

/-- Defined over an intermediate field (or its compositum with X.K). -/
def Over (E : IntermediateField ℚ Qbar) (x : X.Pt) : Prop :=
  ∀ σ : Gal X.K, σ.val ∈ E.fixingSubgroup → X.act σ x = x

structure Normal (u : AbsPlace) (x : X.Pt) (z : X.I → Qbar) : Prop where
  coords : X.Coords x z
  small (i) : u.abs (z i) ≤ 1
  some : ∃ i, u.abs (z i) = 1

def Close (u : AbsPlace) (r : ℝ) (x y : X.Pt) : Prop :=
  ∀ ⦃z w⦄, X.Normal u x z → X.Normal u y w →
    ∀ i j, u.abs (z i * w j - z j * w i) ≤ r

structure Good (q : Nat.Primes) : Prop where
  sub {u : Above q} {r : ℝ} {x y x' y' : X.Pt} :
    X.Close u r x x' → X.Close u r y y' → X.Close u r (x-y) (x'-y')
  tors {u : Above q} {r : ℝ} {x : X.Pt} {m : ℕ} :
    r < 1 → X.Close u r x 0 → m • x = 0 → ¬ q.val ∣ m → x = 0

end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
