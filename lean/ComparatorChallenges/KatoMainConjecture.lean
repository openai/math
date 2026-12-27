module

public import Mathlib

@[expose] public noncomputable section

set_option autoImplicit false

-- Use the category instance of the étale site.
attribute [-instance] CategoryTheory.catToReflQuiver

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec

local instance Fontaine.prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

namespace Fontaine

/-- Element of the tilt. -/
def Compatible (p : Nat.Primes) {C : Type} [NormedField C] (x : ℕ → C) : Prop :=
  ‖x 0‖ ≤ 1 ∧ ∀ n, x (n+1) ^ (p : ℕ) = x n

/-- Pins A_inf via ghost coordinates θφ^(-n).
Indeed reduction mod p identifies A/p with the tilt via these coordinates:
kernel by `integral` and `detect`, image by `digit` and `lift`.
So A is the Witt ring by strictness (p-torsionfreeness by inclusion in D).
Legs characterized by evaluating on Teichmüller representatives. -/
structure Source (p : Nat.Primes) where
  C : Type
  [fieldC : NormedField C]
  complete : CompleteSpace C
  emb : PadicAlgCl p →+* C
  isometry : Isometry emb
  dense : DenseRange emb

  A : Type
  [ringA : CommRing A]
  adic : IsAdicComplete (Ideal.span {(p : A)}) A
  leg (n : ℕ) : A →+* C
  integral (a : A) (n : ℕ) : ‖leg n a‖ ≤ 1
  detect (a : A) : (∀ n, ‖leg n a‖ ≤ ‖(p : C)‖) → (p : A) ∣ a
  leg_surj (x : C) : ‖x‖ ≤ 1 → ∃ a, leg 0 a = x
  lift (x : ℕ → C) : Compatible p x → ∃ a : A, ∀ n, leg n a = x n
  digit (a : A) : ∃ b : A, Compatible p (fun n => leg n b) ∧ (p : A) ∣ a - b

attribute [instance] Source.fieldC Source.ringA

/-- A_cris, inside D = B_dR. p-adic completion (strict density of divided
powers); inclusion in D is also pinned. For concreteness we specify
the image by an explicit set formula: take the closure of the divided power ring
for the filtration; then within that closure, take its p-adic closure instead. -/
structure IsEnvelope (p : Nat.Primes) {A D : Type} [CommRing A] [Field D]
    (plus : Subring D) (f : A →+* D) (ξ : D) (dp acris : Subring D) : Prop where
  divided : dp = f.range ⊔ Subring.closure (Set.range fun n : ℕ => ξ^n / n.factorial)
  completion : IsAdicComplete (Ideal.span {(p : acris)}) acris
  incl : dp ≤ acris
  density : ∀ x ∈ acris, ∀ n : ℕ, ∃ y ∈ dp, (x - y) / p^n ∈ acris
  strict : ∀ x ∈ acris, (p : D) * x ∈ dp → x ∈ dp
  formula (x : D) : x ∈ acris ↔
    ∀ m : ℕ, ∃ y ∈ dp, ∀ n : ℕ, ∃ z ∈ dp, ((x - y) / p^m - z) / ξ^n ∈ plus

end Fontaine

open Fontaine in
/-- Fontaine rings, in a cyclotomic coordinate (ζ(n) primitive p^n-th roots of unity in a
compatible system). This is a *criterion*: the data and laws suffice to identify the rings. -/
structure Fontaine (p : Nat.Primes) (ζ : ℕ → PadicAlgCl p) extends Source p where
  /-- B_dR. -/
  D : Type
  [fieldD : Field D]
  plus : Subring D
  ι : PadicAlgCl p →+* D
  ι_plus (x) : ι x ∈ plus

  f : A →+* D
  injective : Function.Injective f
  ι_int (x : ℚ_[p]) : ‖x‖ ≤ 1 → ι (algebraMap _ _ x) ∈ f.range
  f_plus (a) : f a ∈ plus

  /-- [ε^(1/p)]. -/
  u : A
  leg_u (n : ℕ) : leg n u = emb (ζ (n+1))
  ξ : A
  ξ_eq : ξ = ∑ i ∈ Finset.range p, u^i
  ξ_ne : f ξ ≠ 0
  ker_leg (a : A) : leg 0 a = 0 ↔ ξ ∣ a

  /- Thus D^+ is the ξ-adic completion of A[1/p]. -/
  θ : plus →+* C
  θ_ι (x) : θ ⟨_, ι_plus x⟩ = emb x
  θ_f (a) : θ ⟨_, f_plus a⟩ = leg 0 a
  ker_θ (x : plus) : θ x = 0 ↔ (⟨_, f_plus ξ⟩ : plus) ∣ x
  plus_adic : IsAdicComplete (Ideal.span {(⟨_, f_plus ξ⟩ : plus)}) plus
  approx : ∀ x ∈ plus, ∀ n : ℕ, ∃ (m : ℕ) (a : A), (x - f a / p^m) / f ξ ^ n ∈ plus
  invert (x : D) : ∃ n : ℕ, f ξ ^ n * x ∈ plus

  t : D
  t_ne : t ≠ 0
  log (n : ℕ) : (t + ∑ i ∈ Finset.range n, (1 - f u ^ (p : ℕ))^(i+1) / (i+1 : D))
      / f ξ ^ (n+1) ∈ plus

  /- Galois action (compatibility tested by distances, by density). -/
  gal (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : D →+* D
  gal_plus (g) : ∀ x ∈ plus, gal g x ∈ plus
  gal_ι (g x) : gal g (ι x) = ι (g x)
  gal_f (g a) : ∃ b, gal g (f a) = f b ∧
    ∀ n x, dist (leg n b) (emb (g x)) = dist (leg n a) (emb x)

  dp : Subring D
  acris : Subring D
  envelope : IsEnvelope p plus f (f ξ) dp acris

  cris : Subring D
  mem_cris (x : D) : x ∈ cris ↔ ∃ n : ℕ, t^n * x ∈ acris

  /-- Frobenius (only meaningful on B_cris). -/
  φ : D → D
  φ_cris : ∃ F : cris →+* cris, ∀ x : cris, φ x = F x
  φ_acris : ∀ x ∈ acris, φ x ∈ acris
  φ_f (a) : Compatible p (fun n => leg n a) → φ (f a) = f a ^ (p : ℕ)
  φ_t : t ∈ acris ∧ φ t = p * t

attribute [instance] Fontaine.fieldD

namespace Fontaine

variable {p : Nat.Primes} {ζ : ℕ → PadicAlgCl p}

def scalar (M : Fontaine p ζ) : ℚ_[p] →+* M.D :=
  M.ι.comp (algebraMap _ _)

end Fontaine
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
open Nat (Primes)
open scoped ComplexConjugate

scoped instance fact_prime (p : Primes) : Fact p.1.Prime := ⟨p.2⟩

abbrev Galois (K : Type) [Field K] := Gal(AlgebraicClosure K/K)
abbrev Γ := Galois ℚ
def Inertia (q : Primes) (g : Galois ℚ_[q]) : Prop :=
  ∀ x, spectralNorm ℚ_[q] _ x ≤ 1 → spectralNorm ℚ_[q] _ (g x - x) < 1

/-- Chosen places, complex conjugation and maps of decomposition groups. -/
structure Places where
  ιInf : AlgebraicClosure ℚ →+* ℂ
  c : Γ
  conjugation (x) : ιInf (c x) = conj (ιInf x)
  ι (q : Primes) : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ_[q]
  loc (q : Primes) : Galois ℚ_[q] →ₜ* Γ
  restriction (q g x) : ι q (loc q g x) = g (ι q x)

section Cocycles
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  [TopologicalSpace M] (σ : G → M → M)

def IsCrossed (z : G → M) : Prop :=
  Continuous z ∧ ∀ g h, z (g*h) = z g + σ g (z h)

end Cocycles

/-- Presentation of the module of cycles (`good`) modulo boundaries (`bad`).
We use this existentially so no proofs are needed to state lengths etc. -/
structure Presentation (R : Type) [CommRing R] {A : Type} [AddCommGroup A] [Module R A]
    (good bad : A → Prop) where
  Z : Submodule R A
  mem_Z (z) : z ∈ Z ↔ good z
  H : Type
  [add : AddCommGroup H]
  [moduleH : Module R H]
  classOf : Z →ₗ[R] H
  onto : Function.Surjective classOf
  kernel (z) : classOf z = 0 ↔ bad z.val

attribute [instance] Presentation.add Presentation.moduleH

variable {p : Primes}
    {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix

def Twist {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    (ρ : Γ →* Matrix ι ι ℤ_[p]) (χ : Γ → R) (g : Γ) : Matrix ι ι R :=
  χ g • (ρ g).map (algebraMap ℤ_[p] R)

/-- Containment and length equality for an inclusion of cohomology modules.
C is the companion H² module. -/
def Contains {R X Y V : Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (i : X →ₗ[R] Y) (b : R) (z : V → Y)
    (C : Type) [AddCommGroup C] [Module R C] : Prop :=
  Nonempty (X ≃ₗ[R] R) ∧ Module.length R C ≠ ⊤ ∧
    ∃ w : V → X, (∀ v x, b • i x = z v ↔ x = w v) ∧
      Module.length R (X ⧸ Submodule.span R (Set.range w)) = Module.length R C

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)

scoped instance layerAlg (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Algebra ℤ_[ℓ] (ZMod (ℓ ^ n)) :=
  (PadicInt.toZModPow n).toAlgebra

variable (p : Primes)

abbrev Deck (n : ℕ) := (ZMod (p.val ^ n))ˣ
abbrev Layer (n : ℕ) := MonoidAlgebra (ZMod (p.val ^ n)) (Deck p n)
abbrev Labels (n : ℕ) := MonoidAlgebra ℤ_[p] (Deck p n)

def reduce (n : ℕ) : ℤ_[p]ˣ →* Deck p n :=
  Units.map (PadicInt.toZModPow n).toMonoidHom

/-- Ω is the full ℤp⟦ℤpˣ⟧, **deck-transformation variable**.
Since the surjective π at all precisions separate points and respect step,
compactness identifies Ω with the projective limit.
ψ(a)=a⁻¹[a⁻¹] (undoing Tate twist and inverting tower action).
evalLabel is specialization in the embedding-label variable. -/
structure Tower where
  Ω : Type
  [ring : CommRing Ω]
  [alg : Algebra ℤ_[p] Ω]
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [t2 : T2Space Ω]
  [topRing : IsTopologicalRing Ω]
  [smul : ContinuousSMul ℤ_[p] Ω]
  π (n : ℕ) : Ω →ₐ[ℤ_[p]] Layer p n
  step {m n : ℕ} (h : m ≤ n) : Layer p n →ₐ[ℤ_[p]] Layer p m
  step_spec {m n} (h : m ≤ n) (a) :
    step h (MonoidAlgebra.single (reduce p n a) 1) = MonoidAlgebra.single (reduce p m a) 1
  step_π {m n} (h : m ≤ n) (x) : step h (π n x) = π m x
  lc_π (n) : IsLocallyConstant (π n)
  surj_π (n) : Function.Surjective (π n)
  separate {x y} : (∀ n, π n x = π n y) → x = y
  ψ : ℤ_[p]ˣ →* Ωˣ
  continuous_ψ : Continuous ψ
  π_ψ (n a) : π n (ψ a).val =
    MonoidAlgebra.single (reduce p n a⁻¹) (reduce p n a⁻¹).val
  evalLabel (n : ℕ) : Ω →ₐ[ℤ_[p]] Labels p n
  continuous_evalLabel (n g) : Continuous fun x => (evalLabel n x).coeff g
  evalLabel_ψ (n a) : evalLabel n (ψ a).val = MonoidAlgebra.single (reduce p n a) 1

attribute [instance] Tower.ring Tower.alg Tower.top Tower.compact Tower.t2 Tower.topRing Tower.smul

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
open CategoryTheory Limits AlgebraicGeometry
open Nat (Primes)

namespace Shelf

abbrev Base (p : Primes) := Spec (.of (Localization.Away (p.1 : ℤ)))
abbrev Site (p : Primes) := Scheme.AffineEtale (Base p)
abbrev topology (p : Primes) := Scheme.AffineEtale.topology (Base p)

variable {p : Primes}

/-- Generic geometric fiber. (Any ring hom here is automatically a ℤ[1/p]-hom.) -/
abbrev geometric (A : Site p) := A.left.unop →+* AlgebraicClosure ℚ

variable {M : Type} [AddCommGroup M]

def sections (ρ : Γ → M →+ M) (A : Site p) : AddSubgroup (geometric A → M) where
  carrier := {s | ∀ g : Γ, ∀ x, s (g.toRingEquiv.toRingHom.comp x) = ρ g (s x)}
  add_mem' hs ht g x := by rw [Pi.add_apply, Pi.add_apply, hs, ht, map_add]
  neg_mem' hs g x := by rw [Pi.neg_apply, Pi.neg_apply, hs, map_neg]
  zero_mem' g x := (map_zero (ρ g)).symm

def presheaf (p : Primes) (ρ : Γ → M →+ M) : (Site p)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj A := .of (sections ρ A.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := fun s => ⟨fun x => s.val (x.comp f.unop.left.unop.hom),
        fun g x => s.property g (x.comp f.unop.left.unop.hom)⟩
      map_add' := fun _ _ => rfl
      map_zero' := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

end Shelf

def Shelf (p : Primes) : Prop :=
  ∀ {M : Type} [AddCommGroup M] (ρ : Γ → M →+ M),
    Presheaf.IsSheaf (Shelf.topology p) (Shelf.presheaf p ρ)

namespace Shelf

variable {p : Primes} {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- For ρ a discrete Galois module action, direct image. -/
def sheaf (s : Shelf p) (ρ : Γ → M →+ M) : Sheaf (topology p) AddCommGrpCat.{0} :=
  ⟨presheaf p ρ, s ρ⟩

def H (s : Shelf p) (ρ : Γ → M →+ M) (i : ℕ) : Type :=
  (s.sheaf ρ).H i

instance (s : Shelf p) (ρ : Γ → M →+ M) (i : ℕ) : AddCommGroup (s.H ρ i) :=
  inferInstanceAs (AddCommGroup ((s.sheaf ρ).H i))

def hom (s : Shelf p) {ρ : Γ → M →+ M} {σ : Γ → N →+ N} (f : M →+ N)
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) : s.sheaf ρ ⟶ s.sheaf σ where
  hom := {
    app := fun _ => AddCommGrpCat.ofHom
      { toFun := fun t => ⟨fun x => f (t.val x), fun g x =>
          (congrArg f (t.property g x)).trans (hf g _)⟩
        map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add f _ _)
        map_zero' := Subtype.ext (funext fun _ => map_zero f) }
    naturality := fun _ _ _ => rfl }

def map (s : Shelf p) {ρ : Γ → M →+ M} {σ : Γ → N →+ N}
    (i : ℕ) (f : M →+ N)
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) : s.H ρ i →+ s.H σ i :=
  Sheaf.H.map (s.hom f hf) i

def upper (ρ : Γ → M →+ M) (z : Γ → M) (g : Γ) : M × ℤ →+ M × ℤ where
  toFun v := (ρ g v.1 + v.2 • z g, v.2)
  map_zero' := by simp
  map_add' x y := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
    exact add_add_add_comm _ _ _ _

def trivialAction : Γ → ℤ →+ ℤ := fun _ => .id _

def row (s : Shelf p) (ρ : Γ → M →+ M) (z : Γ → M) :
    ShortComplex (Sheaf (topology p) AddCommGrpCat.{0}) where
  X₁ := s.sheaf ρ
  X₂ := s.sheaf (upper ρ z)
  X₃ := s.sheaf trivialAction
  f := s.hom (AddMonoidHom.inl M ℤ) (by intros; simp [upper])
  g := s.hom (AddMonoidHom.snd M ℤ) (by intros; rfl)
  zero := rfl

def one (s : Shelf p) {T : Site p} (ht : IsTerminal T) : (s.sheaf trivialAction).H 0 :=
  (Sheaf.H.equiv₀ _ ht).symm ⟨fun _ => 1, fun _ _ => rfl⟩

def Records (s : Shelf p) (ρ : Γ → M →+ M) (z : Γ → M) (x : s.H ρ 1) : Prop :=
  ∃ h : (s.row ρ z).ShortExact, ∃ (T : Site p) (ht : IsTerminal T),
    (s.one ht).comp h.extClass (zero_add 1) = x

end Shelf

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)
open scoped Matrix

variable {p : Primes} {ι : Type} [Fintype ι]

namespace Tower

variable (W : Tower p) (s : Shelf p) (σ : Γ → Matrix ι ι W.Ω)

/-- Action at a finite layer, for direct image. -/
def atLevel (n : ℕ) (g : Γ) : (ι → Layer p n) →+ (ι → Layer p n) :=
  ((σ g).map (W.π n)).mulVecLin.toAddMonoidHom

def lower (n : ℕ) : (ι → Layer p (n+1)) →+ (ι → Layer p n) where
  toFun v j := W.step (Nat.le_succ n) (v j)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_zero' := funext fun _ => map_zero _

def scale (n : ℕ) (r : W.Ω) : (ι → Layer p n) →+ (ι → Layer p n) where
  toFun v := W.π n r • v
  map_add' _ _ := smul_add _ _ _
  map_zero' := smul_zero _

def Compatible (i : ℕ) (v : ∀ n, s.H (W.atLevel σ n) i) : Prop :=
  ∀ n, ∃ proof, s.map i (W.lower n) proof (v (n+1)) = v n

/-- Identifies a module with the inverse limit. -/
def IsLimit (i : ℕ) {H : Type} [AddCommGroup H] [Module W.Ω H]
    (proj : ∀ n, H →+ s.H (W.atLevel σ n) i) : Prop :=
  (∀ x, W.Compatible s σ i (fun n => proj n x)) ∧
  (∀ v, W.Compatible s σ i v → ∃! x, ∀ n, proj n x = v n) ∧
  ∀ (n : ℕ) (r : W.Ω) (x : H), ∃ proof,
    s.map i (W.scale n r) proof (proj n x) = proj n (r • x)

def Cycle (P : Places) (z : Γ → ι → W.Ω) : Prop :=
  IsCrossed (fun g x => σ g *ᵥ x) z ∧
    ∀ q, q ≠ p → ∃ x, ∀ g, Inertia q g →
      z (P.loc q g) = σ (P.loc q g) *ᵥ x - x

def Principal (z : Γ → ι → W.Ω) : Prop :=
  ∃ x, ∀ g, z g = σ g *ᵥ x - x

/-- H¹ including cocycle presentation. -/
structure One (P : Places) extends Presentation W.Ω (W.Cycle σ P) (W.Principal σ) where
  proj (n : ℕ) : H →+ s.H (W.atLevel σ n) 1
  limit : W.IsLimit s σ 1 proj
  records (z : Z) (n) : s.Records (W.atLevel σ n) (fun g j => W.π n (z.val g j))
    (proj n (classOf z))

/-- H². -/
structure Two where
  H : Type
  [add : AddCommGroup H]
  [mod : Module W.Ω H]
  proj (n : ℕ) : H →+ s.H (W.atLevel σ n) 2
  limit : W.IsLimit s σ 2 proj

attribute [instance] Two.add Two.mod

variable [DecidableEq ι]

def induced (κ : Γ → ℤ_[p]ˣ) (ρ : Γ →* Matrix ι ι ℤ_[p]) :
    Γ → Matrix ι ι W.Ω :=
  Twist ρ (fun g => (W.ψ (κ g)).val)

def inclusion (A : Matrix ι ι ℤ_[p]) (n : ℕ) :
    (ι → Layer p n) →+ (ι → Layer p n) :=
  (A.map (algebraMap ℤ_[p] (Layer p n))).mulVecLin.toAddMonoidHom

end Tower

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)
open Filter

-- Use the normed field and algebraic closure instances for the analytic and Tate coordinates.
attribute [-instance] CommCStarAlgebra.toNormedCommRing IsDomain.of_isSimpleRing PadicAlgCl.charZero
attribute [local instance 2000] NormedSpace.complexToReal NormedField.toNormedSpace

open scoped Matrix ComplexConjugate Classical

/-! ### Betti and Tate coordinates -/
variable (E : WeierstrassCurve ℚ)

abbrev Points (K : Type) [Field K] [CharZero K] :=
  (E.baseChange K).toAffine.Point

variable {E}

/-- Apply a field map to a point. -/
def mapPoint {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (f : K →+* L) (x : Points E K) : Points E L :=
  WeierstrassCurve.Affine.Point.map f.toRatAlgHom x

/-- The chart coordinates −X/Y, Z/Y (or none if off the chart). -/
def chart {K : Type} [Field K] [CharZero K] : Points E K → Option (K × K)
  | .zero => some (0, 0)
  | .some x y _ => if y = 0 then none else some (-x/y, 1/y)

attribute [local instance 2000] instPolynormableSpace in
/-- Exponential in Lie coordinate for the local parameter −X/Y. -/
def IsExp (speed : ℚ) (f : ℂ →+ Points E ℂ) : Prop :=
  Function.Surjective f ∧
  ∀ a : ℂ, ∃ u v : ℝ → ℂ, HasDerivAt u (speed * a) 0 ∧ HasDerivAt v 0 0 ∧
    ∀ᶠ t in nhds (0 : ℝ), chart (f (t • a)) = some (u t, v t)

def κ (p : Primes) (g : Γ) : ℤ_[p]ˣ :=
  cyclotomicCharacter _ p g.toRingEquiv

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Qbar := AlgebraicClosure ℚ
abbrev Closure (p : Primes) := AlgebraicClosure ℚ_[p]

/-- Betti coordinates and corresponding Tate coordinates. `period`
identifies the integral lattice with the kernel of the exponential.
`torsion v n` is the exp of the period for v mod pⁿ divided by pⁿ. -/
structure Betti (E : WeierstrassCurve ℚ) (p : Primes) (P : Places)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  two : Fintype.card ι = 2
  J : Matrix ι ι ℤ
  alternating : Jᵀ = -J
  unimodular : IsUnit J.det
  exp : ℂ →+ Points E ℂ
  speed : ℚ
  speed_ne : speed ≠ 0
  isExp : IsExp speed exp
  period : (ι → ℤ) →+ ℂ
  injective : Function.Injective period
  lattice (w : ℂ) : w ∈ period.range ↔ exp w = 0
  torsion : (ι → ℤ_[p]) → ℕ → Points E Qbar
  formula (v n) : ∃ y : ι → ℤ, (∀ i, PadicInt.toZModPow n (v i) = y i) ∧
    mapPoint P.ιInf (torsion v n) = exp (period y / p.val ^ n)
  ρ : Γ →* Matrix ι ι ℤ_[p]
  continuous (i j : ι) : Continuous (fun g => ρ g i j)
  action (g v n) : mapPoint g.toAlgHom.toRingHom (torsion v n) = torsion (ρ g *ᵥ v) n
  pairing (g) :
    let j := J.map (Int.castRingHom ℤ_[p])
    (ρ g)ᵀ * j * ρ g = (κ p g).val • j

variable (W : WeierstrassCurve ℤ)

/-- Global minimal Weierstrass hypothesis (ellipticity is stated separately). -/
def IsMinimal : Prop :=
  ∀ q : Primes, ((W.baseChange ℚ).baseChange ℚ_[q]).IsMinimal ℤ_[q]

open Polynomial in
/-- Usual Euler polynomial from reduction (minimal equation). -/
def euler (q : Primes) : Polynomial ℤ :=
  let U := W.baseChange (ZMod q)
  let N : ℤ := Nat.card U.toAffine.Point
  if U.Δ ≠ 0 then
    1 - C (q.val + 1 - N) * X + C (q.val : ℤ) * X^2
  else
    1 - C (q.val - N) * X

/-- Value of a character at q. Only used for q ≠ p. -/
def atPrime {R : Type} [Zero R] (f : ℤ_[p]ˣ → R) (q : Primes) : R :=
  if h : IsUnit (q.val : ℤ_[p]) then f h.unit else 0

/-- Twist L-function omitting p. -/
def Continues {n : ℕ} (χ : Deck p n →* ℂ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ s : ℂ, 3/2 < s.re →
    F s ≠ 0 ∧
    HasProd (fun q => if q = p then 1 else
      (Polynomial.aeval (atPrime (χ ∘ reduce p n) q / (q.val : ℂ)^s) (euler W q))⁻¹) (F s)

/-- Coordinates and normalizations in common to the tower:
* Betti/Tate and pairing (`Betti`)
* one Kummer cocycle v via a point of nonzero log s in same Lie coordinate
* Betti vectors y,X of sign e,−e, pairing to 2, y primitive (for each sign e)
* L-values via analytic continuation
-/
structure Frame (W : WeierstrassCurve ℤ) (p : Primes) (P : Places)
    (ι : Type) [Fintype ι] [DecidableEq ι] extends Betti (W.baseChange ℚ) p P ι where
  ζ : ℕ → Closure p
  positive (n) : ∃ x, P.ιInf x = Complex.exp (2 * Real.pi * Complex.I / (p.val : ℂ)^n) ∧
    ζ n = P.ι p x
  sample : Points (W.baseChange ℚ) ℚ_[p]
  s : ℚ_[p]
  nonzero : s ≠ 0
  limit : ∃ m : ℕ, 0 < m ∧ ∃ u w : ℕ → ℚ_[p],
    Tendsto (fun n => u n / p.val^n) atTop (nhds (m * (speed * s))) ∧
    Tendsto (fun n => w n / p.val^n) atTop (nhds 0) ∧
    ∀ᶠ n in atTop, chart (p.val^n • m • sample) = some (u n, w n)
  v : Galois ℚ_[p] → ι → ℤ_[p]
  division : ∃ d : ℕ → Points (W.baseChange ℚ) (Closure p),
    d 0 = mapPoint (algebraMap ℚ_[p] _) sample ∧
    ∀ n, p.val • d (n+1) = d n ∧
      ∀ g : Galois ℚ_[p], mapPoint g.toAlgHom.toRingHom (d n) - d n =
        mapPoint (P.ι p) (torsion (v g) n)
  y : ℤ → ι → ℤ
  X : ℤ → ι → ℤ
  signs (e) : e = 1 ∨ e = -1 →
    conj (period (y e)) = e * period (y e) ∧
    conj (period (X e)) = -e * period (X e) ∧
    y e ⬝ᵥ (J *ᵥ X e) = 2 ∧ ∃ w, w ⬝ᵥ y e = 1
  L (n) (χ : Deck p n →* ℂ) : ℂ
  value (n χ) : ∃ F, Continues W χ F ∧ L n χ = F 1

variable {W}

def Frame.pair {P : Places} (F : Frame W p P ι) (a b : ι → ℤ) : ℤ :=
  a ⬝ᵥ (F.J *ᵥ b)

/-- Global minimal models exist. -/
def HasModels : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ (c : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      W.baseChange ℚ = c • E ∧ (W.baseChange ℚ).IsElliptic ∧ IsMinimal W

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
open Nat (Primes)
open Filter Topology
open scoped Matrix

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Diagonal action on V ⊗ B_dR. -/
def diagonal (P : Places) (ρ : Γ →* Matrix ι ι ℤ_[p])
    {ζ : ℕ → PadicAlgCl p} (B : Fontaine p ζ)
    (g : Galois ℚ_[p]) (a : ι → B.D) : ι → B.D :=
  ((ρ (P.loc p g)).map (fun c => B.scalar c)) *ᵥ (B.gal g ∘ a)

/-- The period vector ω in Fil⁰, normalized by Kummer and the pairing.
* `x` is the D_dR tangent unit (mod Fil⁰) via positive-boundary exp,
  calibrated by one Kummer cocycle v of a point with nonzero logarithm s.
* ζ is the compatible system of roots corresponding to positive 2πi.
* J is the matrix of the alternating pairing (columns; Tate generator ζ).
* κ is cyclotomic. -/
structure Pin (P : Places) (κ : Γ → ℤ_[p]ˣ) (ρ : Γ →* Matrix ι ι ℤ_[p])
    (J : Matrix ι ι ℤ) (ζ : ℕ → PadicAlgCl p)
    (v : Galois ℚ_[p] → ι → ℤ_[p]) (s : ℚ_[p]) where
  B : Fontaine p ζ
  x : ι → B.D
  inv_x (g) : diagonal P ρ B g x = x
  exp : ∃ b : ι → B.D,
    (∀ i, b i ∈ B.cris ∧ B.φ (b i) = b i ∧ b i - B.scalar s * x i ∈ B.plus) ∧
    ∀ g i, diagonal P ρ B g b i - b i = B.scalar (v g i)
  ω : ι → B.D
  inv_ω (g) : diagonal P ρ B g ω = ω
  plus_ω (i) : ω i ∈ B.plus
  pair : B.t * (x ⬝ᵥ ((J.map (Int.castRingHom B.D)) *ᵥ ω)) = 1
  log : Galois ℚ_[p] → ℚ_[p]
  log_spec (g) :
    let a : ℚ_[p] := ((κ (P.loc p g)) : ℤ_[p])
    Tendsto (fun n : ℕ => (a ^ n.factorial - 1) / n.factorial) atTop (𝓝 (log g))

variable {P : Places} {κ : Γ → ℤ_[p]ˣ} {ρ : Γ →* Matrix ι ι ℤ_[p]}
    {J : Matrix ι ι ℤ} {ζ : ℕ → PadicAlgCl p}
    {v : Galois ℚ_[p] → ι → ℤ_[p]} {s : ℚ_[p]}

/-- Dual exponential of z equals a • ω (a defined over ℚp(ζ n)).
Uses the coboundary criterion via the logarithm of cyclotomic,
in B_dR^+. Values of z off the subgroup don't matter. -/
def Pin.Read (d : Pin P κ ρ J ζ v s)
    (n : ℕ) (z : Galois ℚ_[p] → ι → ℚ_[p]) (a : PadicAlgCl p) : Prop :=
  ∃ b : ι → d.B.D, (∀ i, b i ∈ d.B.plus) ∧
    ∀ g : Galois ℚ_[p], g (ζ n) = ζ n → ∀ i,
      d.B.scalar (z g i) =
        d.B.scalar (d.log g) * (d.B.ι a * d.ω i) + (diagonal P ρ d.B g b i - b i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
open Nat (Primes)

variable {W : WeierstrassCurve ℤ} {p : Primes} {P : Places}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Cyclotomic-field element (as list of conjugates d(a)=a(d(1))),
prescribed by its Fourier coefficients. -/
structure Ratio (F : Frame W p P ι) (v : ι → ℤ) (n : ℕ) (d : Deck p n → Qbar) : Prop where
  covariance (g : Γ) (a) : g (d a) = d (reduce p n (κ p g) * a)
  fourier (χ : Deck p n →* ℂ) (e : ℤ) : χ (-1) = e →
    F.period (F.y e) * (∑ a, χ a * P.ιInf (d a)) = F.pair (F.y e) v * F.L n χ

/-- Specialize a tower cocycle z to level n in the label variable (includes
untwisting), take coefficient at a, and restrict to a decomposition group.
Only used over ℚp(ζ_{p^n}), where still a cocycle. -/
def label (P : Places) (T : Tower p) (z : Γ → ι → T.Ω) (n : ℕ) (a : Deck p n)
    (g : Galois ℚ_[p]) (i : ι) : ℚ_[p] :=
  (T.evalLabel n (z (P.loc p g) i)).coeff a

/-- Period law on input v. The numerator cocycle z and denominator b are
intended to represent z/b (assume b nonzero). Use ζ the system of roots
corresponding to positive 2πi, as in the frame.
-/
def PeriodLaw (F : Frame W p P ι) {ζ : ℕ → Closure p}
    (pin : Pin P (κ p) F.ρ F.J ζ F.v F.s)
    (T : Tower p) (v : ι → ℤ) (b : ℤ_[p]) (z : Γ → ι → T.Ω) : Prop :=
  ∀ n, ∃ d, Ratio F v n d ∧
    pin.Read n (label P T z n 1)
      (algebraMap ℚ_[p] _ b * P.ι p (d 1))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)
open Filter Topology
open scoped Classical

variable {W : WeierstrassCurve ℤ} {p : Primes} {P : Places}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Frame W p P ι)

/-- Kummer-coordinate property over a field.

At some p-power multiple of any parameter `s`, there is a point
`x` with the prescribed logarithm and elements `u` in the multiplicative
group (one for each coordinate) whose Kummer characters agree with the
coordinates of the Kummer class of `x`. Moreover their logarithms are
given by the same parameter times the coefficients `c`. Test this
over a complete algebraically closed field `H`, on automorphisms fixing
Cₚ and `s`. -/
def KummerCoordinates {H : Type} [NontriviallyNormedField H] [CharZero H]
    (i : Closure p →+* H) (c : ι → H) : Prop :=
  ∀ s : H, ∃ (m : ℕ) (x : Points (W.baseChange ℚ) H) (u : ι → H),
    let a : H := p.val ^ m * s
    (∃ f g : ℕ → H,
      Tendsto (fun j => f j / p.val^j) atTop (𝓝 (F.speed * a)) ∧
      Tendsto (fun j => g j / p.val^j) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, chart (p.val^j • x) = some (f j, g j)) ∧
    (∀ k, u k ≠ 0 ∧
      Tendsto (fun j : ℕ => (u k ^ (p.val^j) - 1) / p.val^j) atTop (𝓝 (c k * a))) ∧
    ∀ n : ℕ, ∃ y, p.val^n • y = x ∧
      ∃ v : ι → H, (∀ k, v k ^ (p.val^n) = u k) ∧
        ∀ σ : H ≃+* H, Isometry σ → (∀ b, σ (i b) = i b) → σ s = s →
          ∃ z, mapPoint σ.toRingHom y - y =
              mapPoint (i.comp (P.ι p)) (F.torsion z n) ∧
            ∀ k, σ (v k) / v k = i (F.ζ n) ^ (PadicInt.toZModPow n (z k)).val

/-- The principal part of `x` gives Kummer coordinates. -/
def KummerPin (d : Pin P (κ p) F.ρ F.J F.ζ F.v F.s) : Prop :=
  ∃ h : ∀ k, d.B.t * d.x k ∈ d.B.plus,
    ∀ (H : Type) [NontriviallyNormedField H] [CharZero H] [IsUltrametricDist H]
        [CompleteSpace H] [IsAlgClosed H] (e : d.B.C →+* H), Isometry e →
      KummerCoordinates F (e.comp d.B.emb) (fun k => e (d.B.θ ⟨_, h k⟩))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)
open scoped Matrix

variable {W : WeierstrassCurve ℤ} {p : Primes} {P : Places}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Frame W p P ι)
    (pin : Pin P (κ p) F.ρ F.J F.ζ F.v F.s)
    {T : Tower p} {s : Shelf p}
    (h : T.One s (T.induced (κ p) F.ρ) P)

def lift (v : ι → ℤ) : ι → ℤ_[p] := fun i => v i

/-- Zeta system by its period law on Betti inputs. Use a common
denominator and linear lifts to cocycles vanishing at conjugation. -/
structure System where
  b : ℤ_[p]
  ne : b ≠ 0
  z : (ι → ℤ_[p]) →ₗ[ℤ_[p]] (Γ → ι → T.Ω)
  mem (v) : z v ∈ h.Z
  vanishes (v) : z v P.c = 0
  rule (v : ι → ℤ) : PeriodLaw F pin T v b (z (lift v))

variable {F pin h}

/-- Numerator of the class. -/
def System.value (Z : System F pin h) (v : ι → ℤ_[p]) : h.H :=
  h.classOf ⟨Z.z v, Z.mem v⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)

open scoped Matrix

namespace Tower

variable {p : Primes} {ι : Type} [Fintype ι] (W : Tower p) (s : Shelf p) [DecidableEq ι]

/-- Length assertion on all lattices, given the classes with common denominator b. -/
def lengthFormula (κ : Γ → ℤ_[p]ˣ) (ρ : Γ →* Matrix ι ι ℤ_[p]) (P : Places)
    (h : W.One s (W.induced κ ρ) P)
    (b : ℤ_[p]) (z : (ι → ℤ_[p]) → h.H) : Prop :=
  ∀ (ρ' : Γ →* Matrix ι ι ℤ_[p]) (A : Matrix ι ι ℤ_[p]),
    A.det ≠ 0 → (∀ g, A * ρ' g = ρ g * A) →
    ∃ (h' : W.One s (W.induced κ ρ') P) (k' : W.Two s (W.induced κ ρ'))
      (f : h'.H →ₗ[W.Ω] h.H),
      (∀ x n, ∃ proof, s.map 1 (inclusion A n) proof (h'.proj n x) = h.proj n (f x)) ∧
        letI : AddCommGroup k'.H := k'.add
        letI : Module W.Ω k'.H := k'.mod
        ∀ (v : Ideal W.Ω) [v.IsPrime], v.height = 1 → (↑(2 : ℕ) : W.Ω) ∉ v →
          Contains (LocalizedModule.map v.primeCompl f)
            (algebraMap W.Ω _ (algebraMap ℤ_[p] W.Ω b))
            (fun x => LocalizedModule.mk (z (A *ᵥ x)) 1)
            (LocalizedModule v.primeCompl k'.H)

end Tower

/-- Kato's cyclotomic main conjecture for elliptic curves over ℚ.
The period law determines the zeta classes after inverting p. For every
Galois-stable lattice, containment and equality of lengths hold at every
height-one prime not containing 2. -/
theorem kato_main_conjecture :
    HasModels ∧ ∀ W : WeierstrassCurve ℤ, (W.baseChange ℚ).IsElliptic →
      IsMinimal W → ∀ p : Primes,
      ∃ (P : Places) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (F : Frame W p P ι)
        (pin : Pin P (κ p) F.ρ F.J F.ζ F.v F.s)
        (T : Tower p) (s : Shelf p) (h : T.One s (T.induced (κ p) F.ρ) P),
        KummerPin F pin ∧
        Nonempty (System F pin h) ∧
        (∀ (Z Z' : System F pin h) v, ∃ c : ℤ_[p], c ≠ 0 ∧
          algebraMap ℤ_[p] T.Ω (c * Z'.b) • Z.value v =
            algebraMap ℤ_[p] T.Ω (c * Z.b) • Z'.value v) ∧
        ∀ Z : System F pin h,
          T.lengthFormula s (κ p) F.ρ P h Z.b Z.value := by
  sorry

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

end
