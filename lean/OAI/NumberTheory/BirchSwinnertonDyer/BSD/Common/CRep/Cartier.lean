module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1

/-!
# Finite Cartier dual coefficients

Here `M.cartier Y` is the group of additive maps, not linear maps.
Both representations are over `ℤ`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep
open CategoryTheory Topology

variable {G : Type} [Group G] [TopologicalSpace G]

abbrev discreteAdd {W : Type} [AddCommGroup W] [IsTopologicalGroup G]
    (ρ : G → (W →+ W)) (h1 : ∀ x, ρ 1 x = x)
    (hmul : ∀ g h x, ρ (g*h) x = ρ g (ρ h x))
    (hcont : ∀ x, ∀ᶠ g in 𝓝 (1 : G), ρ g x = x) :
    CRep ℤ G :=
  discrete {
    toFun := fun g => (ρ g).toIntLinearMap
    map_one' := LinearMap.ext h1
    map_mul' := fun g h => LinearMap.ext (hmul g h)
  } hcont

variable (M Y : CRep ℤ G)

def cartierAction (g : G) : (M →+ Y) →+ (M →+ Y) :=
  (AddMonoidHom.compHom (Y.ρ g).toAddMonoidHom).comp
    (M.ρ g⁻¹).toAddMonoidHom.compHom'

lemma cartierAction_apply (g : G) (f) (x : M) :
    cartierAction M Y g f x = Y.ρ g (f (M.ρ g⁻¹ x)) := rfl


variable [IsTopologicalGroup G] [DiscreteTopology M] [Finite M] [DiscreteTopology Y]

/-- The Cartier dual with target `Y`. -/
def cartier : CRep ℤ G :=
  discreteAdd (cartierAction M Y)
    (by intro; ext; simp [cartierAction_apply])
    (by intros; ext; simp [cartierAction_apply])
    (by
      intro f
      suffices ∀ᶠ g in 𝓝 (1 : G), ∀ x, cartierAction M Y g f x = f x from
        this.mono fun _ h => DFunLike.ext _ _ h
      rw [Filter.eventually_all]
      intro x
      filter_upwards [M.eventually_fixed x, Y.eventually_fixed (f x)] with g hx hy
      have : M.ρ g⁻¹ x = x := by simpa using congrArg (M.ρ g⁻¹) hx.symm
      rw [cartierAction_apply, this, hy])

def cartierEquiv : M.cartier Y ≃+ (M →+ Y) :=
  AddEquiv.refl _

instance : DiscreteTopology (M.cartier Y) := ⟨rfl⟩

instance [Finite Y] : Finite (M.cartier Y) :=
  Finite.of_injective _ (DFunLike.coe_injective.comp (M.cartierEquiv Y).injective)

instance : FunLike (M.cartier Y) M Y where
  coe f := M.cartierEquiv Y f
  coe_injective := DFunLike.coe_injective.comp (M.cartierEquiv Y).injective

instance : AddMonoidHomClass (M.cartier Y) M Y where
  map_zero f := map_zero (M.cartierEquiv Y f)
  map_add f := map_add (M.cartierEquiv Y f)

section
variable {M Y}

@[ext]
lemma cartier_ext {f g : M.cartier Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp] lemma cartier_zero_apply (x : M) : (0 : M.cartier Y) x = 0 := rfl
@[simp] lemma cartier_add_apply (f g : M.cartier Y) (x : M) : (f + g) x = f x + g x := rfl
@[simp] lemma cartier_neg_apply (f : M.cartier Y) (x : M) : (-f) x = -f x := rfl
@[simp] lemma cartier_sub_apply (f g : M.cartier Y) (x : M) : (f - g) x = f x - g x := rfl
@[simp] lemma cartier_nsmul_apply (n : ℕ) (f : M.cartier Y) (x : M) :
    (n • f) x = n • f x := rfl

@[simp]
lemma cartierEquiv_apply (f : M.cartier Y) (x : M) : M.cartierEquiv Y f x = f x := rfl
@[simp]
lemma cartierEquiv_symm_apply (f : M →+ Y) (x : M) :
    (M.cartierEquiv Y).symm f x = f x := rfl

lemma cartier_ρ (g : G) (f : M.cartier Y) (x : M) :
    (M.cartier Y).ρ g f x = Y.ρ g (f (M.ρ g⁻¹ x)) := rfl

@[simp]
lemma cartier_ρ_apply_ρ (g : G) (f : M.cartier Y) (x : M) :
    (M.cartier Y).ρ g f (M.ρ g x) = Y.ρ g (f x) := by
  simp [cartier_ρ]

end

variable {n : ℕ}

lemma card_cartier (h : CyclicOf n Y) (k : KilledBy n M) :
    Nat.card (M.cartier Y) = Nat.card M :=
  (Nat.card_congr (M.cartierEquiv Y).toEquiv).trans (h.card_hom k)

lemma killed_cartier (k : KilledBy n M) : KilledBy n (M.cartier Y) := by
  intro f
  ext x
  rw [cartier_nsmul_apply, ← map_nsmul, k, map_zero]
  rfl

lemma admissible_cartier [Finite Y] {S : Finset Nat.Primes}
    (h : Admissible S M) : Admissible S (M.cartier Y) :=
  (M.killed_cartier Y (KilledBy.card M)).admissible h.supported

lemma mem_cartier_invariants (f : M.cartier Y) :
    f ∈ (M.cartier Y).invariants ↔ ∀ g x, f (M.ρ g x) = Y.ρ g (f x) := by
  constructor
  · intro h g x
    simpa only [h g] using cartier_ρ_apply_ρ g f x
  · intro h g
    ext
    simp [cartier_ρ, h]

/-- Invariant Cartier dual = equivariant maps. -/
def cartierInvariants : (M.cartier Y).invariants ≃+ (M ⟶ Y) where
  toFun f := Hom.ofAdd (M.cartierEquiv Y f)
    ((M.mem_cartier_invariants Y _).mp f.2) continuous_of_discreteTopology
  invFun u := ⟨(M.cartierEquiv Y).symm u.hom.toAddMonoidHom,
    (M.mem_cartier_invariants Y _).mpr u.comm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma cartierInvariants_apply (f : (M.cartier Y).invariants) (x : M) :
    M.cartierInvariants Y f x = f.1 x := rfl

@[simp]
lemma cartierInvariants_symm_apply (f : M ⟶ Y) (x : M) :
    ((M.cartierInvariants Y).symm f).1 x = f x := rfl

section
variable [Finite Y]

def cartierEval : M ⟶ (M.cartier Y).cartier Y :=
  Hom.ofAdd (AddMonoidHom.eval (M := M) (N := Y))
    (by
      intro g x
      ext f
      rw [cartier_ρ]
      change f (M.ρ g x) = Y.ρ g ((M.cartier Y).ρ g⁻¹ f x)
      simp [cartier_ρ])
    continuous_of_discreteTopology

@[simp]
lemma cartierEval_apply (x : M) (f : M.cartier Y) : M.cartierEval Y x f = f x := rfl

def cartierEvalIso (h : CyclicOf n Y) (k : KilledBy n M) :
    M ≅ (M.cartier Y).cartier Y :=
  have := (M.cartierEval Y).isIso_of_bijective_discrete (h.eval_bijective k)
  asIso (M.cartierEval Y)

end

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

def resCartier (φ : H →ₜ* G) :
    (M.cartier Y).res φ ≅ (M.res φ).cartier (Y.res φ) := by
  have c (g : H) (f : M.cartier Y) :
      (M.cartier Y).ρ (φ g) f =
      (((M.res φ).cartier (Y.res φ)).ρ g f : M.cartier Y) := by
    ext x
    rw [cartier_ρ, ← map_inv]
    rfl
  exact
    { hom := Hom.ofAdd (AddMonoidHom.id _) c continuous_of_discreteTopology
      inv := Hom.ofAdd (AddMonoidHom.id _) (fun g f => (c g f).symm) continuous_of_discreteTopology
      hom_inv_id := rfl
      inv_hom_id := rfl }

@[simp]
lemma resCartier_apply (φ : H →ₜ* G) (f : M.cartier Y) (x : M) :
    (M.resCartier Y φ).hom f x = f x := rfl

end

variable {Z : CRep ℤ G} [DiscreteTopology Z]

section Push
variable {Y}

def cartierPush (u : Y ⟶ Z) : M.cartier Y ⟶ M.cartier Z :=
  Hom.ofAdd (AddMonoidHom.compHom u.hom.toAddMonoidHom)
    (by
      intro g f
      ext x
      exact u.comm g (f (M.ρ g⁻¹ x)))
    continuous_of_discreteTopology

@[simp]
lemma cartierPush_apply (u : Y ⟶ Z) (f : M.cartier Y) (x : M) :
    M.cartierPush u f x = u (f x) := rfl

def cartierPushIso (e : Y ≅ Z) : M.cartier Y ≅ M.cartier Z where
  hom := M.cartierPush e.hom
  inv := M.cartierPush e.inv
  hom_inv_id := congrArg M.cartierPush e.hom_inv_id
  inv_hom_id := congrArg M.cartierPush e.inv_hom_id

end Push

variable {M} {N P : CRep ℤ G} [DiscreteTopology N] [Finite N]
    [DiscreteTopology P] [Finite P]

def Hom.cartier (u : M ⟶ N) : N.cartier Y ⟶ M.cartier Y :=
  Hom.ofAdd u.hom.toAddMonoidHom.compHom'
    (by
      intro g f
      ext x
      exact congrArg (fun t => Y.ρ g (f t)) (u.comm g⁻¹ x).symm)
    continuous_of_discreteTopology

@[simp]
lemma Hom.cartier_apply (u : M ⟶ N) (f : N.cartier Y) (x : M) :
    u.cartier Y f x = f (u x) := rfl

def cartierIso (e : M ≅ N) : N.cartier Y ≅ M.cartier Y where
  hom := e.hom.cartier Y
  inv := e.inv.cartier Y
  hom_inv_id := congrArg (Hom.cartier Y) e.inv_hom_id
  inv_hom_id := congrArg (Hom.cartier Y) e.hom_inv_id

lemma StrictSES.cartier {u : M ⟶ N} {v : N ⟶ P}
    (e : StrictSES u v) (h : CyclicOf n Y) (k : KilledBy n N) :
    StrictSES (v.cartier Y) (u.cartier Y) := by
  apply StrictSES.of_discrete
  · intro f g hf
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact DFunLike.congr_fun hf y
  · intro f
    constructor
    · intro hf
      exact h.factor (k.of_surjective v.hom e.surjective)
        v.hom.toAddMonoidHom (N.cartierEquiv Y f) (by
          intro x hx
          obtain ⟨y,rfl⟩ := (e.exact x).mp hx
          exact DFunLike.congr_fun hf y)
    · rintro ⟨g,rfl⟩
      ext x
      rw [Hom.cartier_apply, Hom.cartier_apply, (e.exact _).mpr ⟨x,rfl⟩, map_zero,
        cartier_zero_apply]
  · intro f
    exact h.extend k u.hom.toAddMonoidHom e.injective (M.cartierEquiv Y f)

end BSD.Common.CRep

namespace BSD.Common.CRep
open CategoryTheory

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {M N : CRep R G} {n : ℕ}

instance [Finite M] [Finite N] : Finite (M ⟶ N) :=
  Finite.of_injective (fun f => (f.hom : M → N))
    (fun _ _ he => hom_ext (congrFun he))

lemma card_end_cyclic (h : CyclicOf n M) :
    Nat.card (M ⟶ M) = n := by
  have := h.cyclic
  obtain ⟨x,hx⟩ := IsAddCyclic.exists_generator (α := M)
  have he : Function.Bijective (fun f : M ⟶ M => f x) := by
    constructor
    · intro f g he
      change f x = g x at he
      ext y
      obtain ⟨k,rfl⟩ := hx y
      rw [map_zsmul, map_zsmul, he]
    · intro y
      obtain ⟨k,rfl⟩ := hx y
      exact ⟨k • 𝟙 M, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ he)).trans h.card

end BSD.Common.CRep

end OAI.NumberTheory.BirchSwinnertonDyer
