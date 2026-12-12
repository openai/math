import OAI.Geometry.ExoticSphere.Holonomy.ConnectedOperations
import OAI.RepresentationTheory.Algebraic.ReductiveProducts
import OAI.RepresentationTheory.EquivariantMatrices
import OAI.RepresentationTheory.Graded.Slots

/-!
We specify equivariant coordinate modules and the projections onto invariants needed to assemble
disk diagrams.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.EquivariantModules
open OAI.CategoryTheory.DG OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  Holonomy
open _root_.CategoryTheory Function
open scoped Classical TensorProduct

section API

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {G : Type} [Group G] {O : CoordinateRing G}
variable {x y : J}

local notation "L" => SlotSystem.slots J

/-- Coordinates at arity x. -/
abbrev productCoordinates (O : CoordinateRing G) (x : J) : CoordinateRing (Slot x → G) :=
  CoordinateRing.pi fun _ => O

theorem regularProduct (r : RegularGroup O) (x : J) : RegularGroup (productCoordinates O x) :=
  RegularGroup.pi fun _ => r

omit [Group G] in
theorem reg_reindex (e : Slot x → Slot y) :
    IsRegular (productCoordinates O y) (productCoordinates O x) (fun g => g ∘ e) :=
  IsRegular.pi fun _ => IsRegular.eval _ _

/-- Coordinates push along arbitrary slot map. -/
def reindex (O : CoordinateRing G) (e : Slot x → Slot y) :
    productCoordinates O x →ₐ[ℂ] productCoordinates O y :=
  (reg_reindex e).pull

/-- Coordinates push along active map. -/
abbrev push (O : CoordinateRing G) {f : x ⟶ y} (hf : Active f) :
    productCoordinates O x →ₐ[ℂ] productCoordinates O y :=
  reindex O ((L).targetSlot hf)

omit [Group G] in
theorem ev_push {f : x ⟶ y} (hf : Active f) (φ : productCoordinates O x) (g : Slot y → G) :
    ev g (push O hf φ) = ev ((L).pull hf g) φ := rfl

/-- Coordinates extend along projection. -/
abbrev fill (O : CoordinateRing G) {p : x ⟶ y} (hp : Projects p) :
    productCoordinates O y →ₐ[ℂ] productCoordinates O x :=
  reindex O ((L).sourceSlot hp)

variable {r : RegularGroup O}
variable {K : J → Type} [∀ x, AddCommGroup (K x)] [∀ x, Module ℂ (K x)]

/-- Equivariant diagram of modules (via binary joins) over coordinates. -/
structure EquivariantDiagram (r : RegularGroup O) (K : J → Type)
    [∀ x, AddCommGroup (K x)] [∀ x, Module ℂ (K x)] where
  act (x : J) : RationalRep ((productCoordinates O x).prod (productCoordinates O x)) (K x)
  map {x y : J} {f : x ⟶ y} (hf : Active f) : K x →ₗ[ℂ] K y
  join {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    K a →ₗ[ℂ] productCoordinates O b →ₗ[ℂ] K x
  map_id (x : J) (k : K x) : map (Active.id x) k = k
  map_comp {x y z : J} {f : x ⟶ y} {g : y ⟶ z}
      (hf : Active f) (hg : Active g) (k : K x) :
    map (hf.comp hg) k = map hg (map hf k)
  map_act {x y : J} {f : x ⟶ y} (hf : Active f)
      (g h : Slot y → G) (k : K x) :
    map hf (act x ((L).pull hf g, (L).pull hf h) k) =
      act y (g, h) (map hf k)
  join_act {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      (g h : Slot x → G) (k : K a) (φ : productCoordinates O b) :
    join c (act a ((L).part c.fst g, (L).part c.fst h) k)
        ((regularProduct r b).twoSided ((L).part c.snd g, (L).part c.snd h) φ) =
      act x (g, h) (join c k φ)
  natural {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {m : b ⟶ b'}
      {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
      (cx : Cuts p q) (cy : Cuts p' q')
      (hf : Active f) (hl : Active l) (hm : Active m)
      (el : f ≫ p' = p ≫ l) (em : f ≫ q' = q ≫ m)
      (k : K a) (φ : productCoordinates O b) :
    map hf (join cx k φ) = join cy (map hl k) (push O hm φ)
  unit {x b : J} {q : x ⟶ b} (c : Cuts (𝟙 x) q)
      (hb : IsEmpty (Slot b)) (k : K x) :
    join c k 1 = k
  assoc {x a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
      {p : ab ⟶ a} {q : ab ⟶ b} {r' : bc ⟶ b} {s : bc ⟶ c}
      {l : x ⟶ a} {h : x ⟶ c} (d : Cuts p q) (e : Cuts r' s)
      (f : Cuts i h) (g : Cuts l j) (e₁ : i ≫ p = l)
      (e₂ : i ≫ q = j ≫ r') (e₃ : j ≫ s = h)
      (k : K a) (φ : productCoordinates O b) (ψ : productCoordinates O c) :
    join f (join d k φ) ψ = join g k (fill O e.fst φ * fill O e.snd ψ)

namespace EquivariantDiagram

variable (s : EquivariantDiagram r K)

/-- Two-sided join, via tensor product and direct sum. -/
def joins {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    ((K a ⊗[ℂ] productCoordinates O b) × (K b ⊗[ℂ] productCoordinates O a)) →ₗ[ℂ] K x :=
  (TensorProduct.lift (s.join c)).coprod (TensorProduct.lift (s.join c.flip))

/-- Segal isomorphisms in homogeneous degree one. -/
structure Linear : Prop where
  subsingleton_empty {x : J} (hx : IsEmpty (Slot x)) : Subsingleton (K x)
  bijective {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    Bijective (s.joins c)

end EquivariantDiagram

theorem regular_comp {z : G →* G} (hz : IsRegular O O z) (x : J) :
    IsRegular (productCoordinates O x) (productCoordinates O x) (fun g => z ∘ g) :=
  IsRegular.pi fun _ => hz.comp (IsRegular.eval _ _)

structure EquivariantDiagram.RespectsAutomorphism (s : EquivariantDiagram r K) {z : G →* G}
    (hz : IsRegular O O z)
    (S : ∀ x, K x →ₗ[ℂ] K x) : Prop where
  act (x : J) (g h : Slot x → G) (k : K x) :
    S x (s.act x (z ∘ g, z ∘ h) k) = s.act x (g, h) (S x k)
  map {x y : J} {f : x ⟶ y} (hf : Active f) (k : K x) :
    S y (s.map hf k) = s.map hf (S x k)
  join {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (k : K a) (φ : productCoordinates O b) :
    S x (s.join c k φ) = s.join c (S a k) ((regular_comp hz b).pull φ)

/-! ## Reading off representations -/

variable {V : Type} [AddCommGroup V] [Module ℂ V]

section Night

variable (κ : RationalRep (O.prod O) V)

/-- Second-factor invariants. -/
def rightInvariants : Submodule ℂ V where
  carrier := { k | ∀ h : G, κ (1,h) k = k }
  add_mem' hk hk' h := by rw [map_add, hk, hk']
  zero_mem' h := map_zero _
  smul_mem' c k hk h := by rw [map_smul, hk]

/-- First-factor action on invariants. -/
def diagonalAction : RationalRep O (rightInvariants κ) where
  act g := {
    toFun k := ⟨κ (g, 1) k, by
      intro h
      have e : ((1, h) : G × G) * (g, 1) = (g, 1) * (1, h) := Prod.ext (by simp) (by simp)
      rw [← κ.mul, e, κ.mul, k.prop h]⟩
    map_add' k l := Subtype.ext (map_add (κ (g, 1)) k.val l.val)
    map_smul' c k := Subtype.ext (map_smul (κ (g, 1)) c k.val)
  }
  one k := Subtype.ext (κ.one k.val)
  mul g h k := Subtype.ext (by
    change κ (g*h, 1) k.val = κ (g, 1) (κ (h, 1) k.val)
    rw [← κ.mul]; simp)
  poly k := by
    apply IsPolynomial.subtype
    exact (κ.poly k.val).comp (IsRegular.id.pair (IsRegular.const _))

end Night

/-- Equivariant coordinate-module structure. -/
structure CoordinateModule (r : RegularGroup O) (κ : RationalRep (O.prod O) V) where
  mul : V →ₗ[ℂ] O →ₗ[ℂ] V
  one (k : V) : mul k 1 = k
  assoc (k : V) (φ ψ : O) : mul (mul k φ) ψ = mul k (φ * ψ)
  act (g h : G) (k : V) (φ : O) :
    mul (κ (g, h) k) (r.twoSided (g, h) φ) = κ (g, h) (mul k φ)

/-- Equivariant coordinate-module with evaluation at the identity. -/
structure InvariantProjection (r : RegularGroup O)
    (κ : RationalRep (O.prod O) V) extends CoordinateModule r κ where
  π : V →ₗ[ℂ] rightInvariants κ
  retract (v : rightInvariants κ) : π v.val = v
  equivariantExtension : InducedAction κ (diagonalAction κ) π
  π_mul (k : V) (φ : O) : π (mul k φ) = ev 1 φ • π k
  ker_induction {P : V → Prop} (add : ∀ k l, P k → P l → P (k + l))
      (gen : ∀ (k : V) (φ : O), ev 1 φ = 0 → P (mul k φ))
      (k : V) (h : π k = 0) : P k

structure ProjectedDiagram (s : EquivariantDiagram r K) (bit : ∀ ⦃x y : J⦄, (x ⟶ y) → Bool) where
  invariantProjection (x : J) : InvariantProjection (regularProduct r x) (s.act x)
  map_mul {x y : J} {f : x ⟶ y} (hf : Active f) (k : K x) (φ : productCoordinates O x) :
    s.map hf ((invariantProjection x).mul k φ) = (invariantProjection y).mul (s.map hf k) (push O hf φ)
  map_π {x y : J} {f : x ⟶ y} (hf : Active f) (k : K x) :
    s.map hf ((invariantProjection x).π k).val = ((invariantProjection y).π (s.map hf k)).val
  join_eq {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {f : a ⟶ x} (hf : Active f) (hb : bit f = false)
      (he : ∀ i, (L).targetSlot hf i = (L).sourceSlot c.fst i)
      (k : K a) (φ : productCoordinates O b) :
    s.join c k φ = (invariantProjection x).mul (s.map hf k) (fill O c.snd φ)
  twist_π {z : G →* G} {hz : IsRegular O O z} {S : ∀ x, K x →ₗ[ℂ] K x}
      (b : s.RespectsAutomorphism hz S) (x : J) (k : K x) :
    S x ((invariantProjection x).π k).val = ((invariantProjection x).π (S x k)).val
  flip (x : J) : rightInvariants (s.act x) →ₗ[ℂ] rightInvariants (s.act x)
  flip_involutive (x : J) : Involutive (flip x)
  flip_act (x : J) (g : Slot x → G) (v : rightInvariants (s.act x)) :
    flip x (diagonalAction (s.act x) g v) = diagonalAction (s.act x) g (flip x v)
  π_map_self {x : J} {f : x ⟶ x} (hf : Active f)
      (he : ∀ i, (L).targetSlot hf i = i) (k : K x) :
    (invariantProjection x).π (s.map hf k) =
      if bit f then flip x ((invariantProjection x).π k) else (invariantProjection x).π k

/-- Action on arity x invariants, along the constant map. Used on arity 1. -/
def diagonalRep (s : EquivariantDiagram r K) (x : J) :
    RationalRep O (rightInvariants (s.act x)) where
  act g := diagonalAction (s.act x) (fun _ => g)
  one v := (diagonalAction (s.act x)).one v
  mul _ _ v := (diagonalAction (s.act x)).mul _ _ v
  poly v := ((diagonalAction (s.act x)).poly v).comp (IsRegular.pi fun _ => IsRegular.id)

/-- Pointwise action for varying group elements by slot. -/
def pointwise (ρ : RationalRep O V) (x : J) :
    RationalRep (productCoordinates O x) (Slot x → V) where
  act g := {
    toFun v i := ρ (g i) (v i)
    map_add' v w := funext fun i => map_add (ρ (g i)) (v i) (w i)
    map_smul' c v := funext fun i => map_smul (ρ (g i)) c (v i)
  }
  one v := funext fun i => ρ.one (v i)
  mul g h v := funext fun i => ρ.mul (g i) (h i) (v i)
  poly v := IsPolynomial.pi fun i => (ρ.poly (v i)).comp (IsRegular.eval _ i)

variable {s : EquivariantDiagram r K} {bit : ∀ ⦃x y : J⦄, (x ⟶ y) → Bool}

structure Evaluation (p : ProjectedDiagram s bit) (o : J) where
  read (x : J) : K x →ₗ[ℂ] (Slot x → rightInvariants (s.act o))
  equivariantExtension (x : J) : InducedAction (s.act x) (pointwise (diagonalRep s o) x) (read x)
  single (k : K o) (i : Slot o) : read o k i = (p.invariantProjection o).π k
  map {x y : J} [Fintype (Slot x)] {f : x ⟶ y}
      (hf : Active f) (k : K x) (j : Slot y) :
    read y (s.map hf k) j = ∑ i : Slot x, if (L).targetSlot hf i = j then
      (if bit f then p.flip o (read x k i) else read x k i) else 0
  fst {x a b : J} {f : x ⟶ a} {g : x ⟶ b} (c : Cuts f g)
      (k : K a) (φ : productCoordinates O b) (i : Slot a) :
    read x (s.join c k φ) ((L).sourceSlot c.fst i) = ev 1 φ • read a k i
  snd {x a b : J} {f : x ⟶ a} {g : x ⟶ b} (c : Cuts f g)
      (k : K a) (φ : productCoordinates O b) (i : Slot b) :
    read x (s.join c k φ) ((L).sourceSlot c.snd i) = 0
  twist {z : G →* G} {hz : IsRegular O O z} {S : ∀ x, K x →ₗ[ℂ] K x}
      (b : s.RespectsAutomorphism hz S) (x : J) (k : K x) (i : Slot x) :
    S o (read x k i).val = (read x (S x k) i).val

def AdmitsProjection (s : EquivariantDiagram r K) (bit : ∀ ⦃x y : J⦄, (x ⟶ y) → Bool) : Prop :=
  ∃ p : ProjectedDiagram s bit,
    s.Linear → ∀ o : J, Unique (Slot o) → Nonempty (Evaluation p o)

section

variable {D : AtlasContexts diskAtlas → Type} [∀ x, AddCommGroup (D x)] [∀ x, Module ℂ (D x)]

def EquivariantDiagram.DiskStable (s : EquivariantDiagram r D) : Prop :=
  ∀ x P (f : P ⟶ AtlasContexts.prism x.underlying),
    Bijective (s.map (AtlasContexts.reparametrize x f).active)

end

section

variable {N : ReflectionContexts diskReflections → Type} [∀ x, AddCommGroup (N x)]
  [∀ x, Module ℂ (N x)]

def EquivariantDiagram.TwistedStable (s : EquivariantDiagram r N) : Prop :=
  ∀ x P (f : P ⟶ AtlasContexts.prism x.underlying),
    Bijective (s.map (ReflectionContexts.includeDirectPart.map
          (AtlasContexts.reparametrize x f)).active)

end

def DiskAssembly : Prop :=
  ∀ {G : Type} [Group G] {O : CoordinateRing G} {r : RegularGroup O}
    {D : AtlasContexts diskAtlas → Type} [∀ x, AddCommGroup (D x)] [∀ x, Module ℂ (D x)]
    (s : EquivariantDiagram r D), s.DiskStable → AdmitsProjection s (fun _ _ _ => false)

def TwistedAssembly : Prop :=
  ∀ {G : Type} [Group G] {O : CoordinateRing G} {r : RegularGroup O}
    {N : ReflectionContexts diskReflections → Type} [∀ x, AddCommGroup (N x)] [∀ x, Module ℂ (N x)]
    (s : EquivariantDiagram r N), s.TwistedStable → AdmitsProjection s
      (fun _ _ f => ReflectionContexts.flip f)

end API

/-! ## Hopf-module trivialization -/

variable {G : Type} [Group G] {O : CoordinateRing G} {r : RegularGroup O}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {κ : RationalRep (O.prod O) V}

namespace CoordinateModule

variable (s : CoordinateModule r κ)

/-- Substitute a polynomial-map input using multiplication. Only significant on the polynomial
subspace. -/
def μ : (G → V) →ₗ[ℂ] V :=
  (TensorProduct.lift s.mul.flip).comp (tensorOfFun O)

theorem μ_gen (φ : O) (k : V) :
    s.μ (fun g => ev g φ • k) = s.mul k φ := by
  rw [μ, LinearMap.comp_apply, tensorOfFun_gen, TensorProduct.lift.tmul, LinearMap.flip_apply]

theorem μ_const (k : V) : s.μ (fun _ => k) = k := by
  simpa [s.one] using s.μ_gen 1 k

theorem μ_smul (φ : O) {f : G → V} (hf : IsPolynomial O f) :
    s.μ (fun g => ev g φ • f g) = s.mul (s.μ f) φ := by
  induction hf with
  | @gen c hc k =>
    let ψ : O := ⟨c, hc⟩
    change s.μ (fun g => ev g φ • (ev g ψ • k))
      = s.mul (s.μ (fun g => ev g ψ • k)) φ
    simp_rw [← mul_smul, ← map_mul]
    rw [s.μ_gen, s.μ_gen, s.assoc, mul_comm]
  | add _ _ ih ih' =>
    simp only [smul_add, map_add_fun, ih, ih', map_add, LinearMap.add_apply]

theorem μ_mul {f : G → V} (hf : IsPolynomial O f) {Φ : G → O} (hp : IsPolynomial O Φ) :
    s.μ (fun g => s.mul (f g) (Φ g)) = s.μ (fun g => ev g (Φ g) • f g) := by
  induction hf with
  | @gen c hc k =>
    induction hp with
    | @gen d hd p =>
      let φ : O := ⟨c, hc⟩
      let ψ : O := ⟨d, hd⟩
      have l (g : G) :
          s.mul (c g • k) (d g • p) = ev g (ψ * φ) • s.mul k p := by
        rw [map_smul, map_smul, LinearMap.smul_apply, map_mul, mul_smul]
        rfl
      have rr (g : G) :
          ev g (d g • p) • c g • k = ev g (p * (ψ * φ)) • k := by
        rw [map_smul, smul_eq_mul, mul_comm (d g), mul_smul, map_mul, map_mul, mul_smul, mul_smul]
        rfl
      simp_rw [l, rr]
      rw [s.μ_gen, s.μ_gen, s.assoc]
    | add _ _ ih ih' =>
      simp only [map_add, add_smul, map_add_fun, ih, ih']
  | add _ _ ih ih' =>
    simp only [map_add, LinearMap.add_apply, smul_add, map_add_fun, ih, ih']

theorem act_μ (a b : G) {f : G → V} (hf : IsPolynomial O f) :
    κ (a, b) (s.μ f) = s.μ (fun g => κ (a, b) (f (a⁻¹ * g * b))) := by
  induction hf with
  | @gen c hc k =>
    simp only [map_smul]
    let φ : O := ⟨c, hc⟩
    change κ (a, b) (s.μ (fun g => ev g φ • k)) =
      s.μ (fun g => ev g (r.twoSided (a, b) φ) • κ (a, b) k)
    rw [s.μ_gen, s.μ_gen, s.act]
  | add _ _ ih ih' => simp only [map_add, map_add_fun, ih, ih']

theorem μ_induction {P : V → Prop}
    (add : ∀ k l, P k → P l → P (k + l))
    (gen : ∀ (k : V) (φ : O), ev 1 φ = 0 → P (s.mul k φ))
    {f : G → V} (hf : IsPolynomial O f) : P (f 1 - s.μ f) := by
  induction hf with
  | @gen c hc k =>
    let φ : O := ⟨c, hc⟩
    change P (ev 1 φ • k - s.μ (fun g => ev g φ • k))
    rw [s.μ_gen]
    simpa only [map_sub, map_smul, s.one] using
      gen k (ev 1 φ • (1 : O) - φ) (by simp)
  | add _ _ ih ih' =>
    rw [map_add_fun, add_sub_add_comm]
    exact add _ _ ih ih'

/-- Substitute the inverse right orbit. -/
def project : V →ₗ[ℂ] V :=
  s.μ.comp (LinearMap.pi fun g => κ (1, g⁻¹))

theorem project_apply (k : V) : s.project k = s.μ (fun g => κ (1, g⁻¹) k) := rfl

private theorem polynomial_orbit (r : RegularGroup O) (κ : RationalRep (O.prod O) V) (k : V) :
    IsPolynomial O (fun g => κ (1, g⁻¹) k) :=
  (κ.poly k).comp ((IsRegular.const 1).pair r.reg_inv)

theorem project_act (a b : G) (k : V) :
    κ (a, b) (s.project k) = s.project (κ (a, a) k) := by
  rw [s.project_apply, s.act_μ _ _ (polynomial_orbit r κ k), s.project_apply]
  refine congrArg s.μ (funext fun g => ?_)
  rw [← κ.mul, ← κ.mul]
  have : (a, b) * (1, (a⁻¹ * g * b)⁻¹) = (1, g⁻¹) * (a, a) :=
    Prod.ext (by simp) (by simp)
  rw [this]

theorem project_mem (k : V) : s.project k ∈ rightInvariants κ := by
  intro b
  rw [s.project_act]
  exact congrArg s.project (κ.one _)

theorem project_on (k : V) (hk : k ∈ rightInvariants κ) :
    s.project k = k := by
  have h : (fun g => κ (1, g⁻¹) k) = fun _ : G => k := funext fun _ => hk _
  rw [s.project_apply, h, s.μ_const]

theorem project_mul (k : V) (φ : O) :
    s.project (s.mul k φ) = ev 1 φ • s.project k := by
  rw [s.project_apply]
  simp_rw [← s.act]
  rw [s.μ_mul (polynomial_orbit r κ k) (polynomial_orbit r r.twoSided φ)]
  have h (g : G) : ev g (r.twoSided (1, g⁻¹) φ) = ev 1 φ := by
    change ev (1⁻¹ * g * g⁻¹) φ = _
    simp
  simp_rw [h]
  rw [map_smul_fun, s.project_apply]

theorem μ_project {f : G → V} (hf : IsPolynomial O f) :
    s.μ (fun g => s.project (f g)) = s.μ (fun g => κ (1, g⁻¹) (f g)) := by
  induction hf with
  | @gen c hc k =>
    simp only [map_smul]
    let φ : O := ⟨c, hc⟩
    change s.μ (fun g => ev g φ • s.project k) =
      s.μ (fun g => ev g φ • κ (1, g⁻¹) k)
    rw [s.μ_gen, s.μ_smul φ (polynomial_orbit r κ k), s.project_apply]
  | add _ _ ih ih' =>
    simp only [map_add, map_add_fun, ih, ih']

theorem reconstruct (k : V) : s.μ (fun g => s.project (κ (1, g) k)) = k := by
  have h : IsPolynomial O (fun g => κ (1, g) k) :=
    (κ.poly k).comp ((IsRegular.const 1).pair IsRegular.id)
  have hh (g : G) : κ (1, g⁻¹) (κ (1, g) k) = k := by
    rw [← κ.mul, show (1, g⁻¹) * (1, g) = (1 : G × G) by simp, κ.one]
  rw [s.μ_project h]
  simp_rw [hh]
  exact s.μ_const k

theorem lift {f : G → rightInvariants κ} (hf : IsPolynomial O f) :
    ∃ k : V, ∀ g, s.project (κ (1, g) k) = (f g).val := by
  induction hf with
  | @gen c hc v =>
    let φ : O := ⟨c, hc⟩
    refine ⟨s.mul v φ, fun g => ?_⟩
    rw [← s.act, s.project_mul, v.prop g, s.project_on _ v.prop]
    change ev (1⁻¹ * 1 * g) φ • v.val = ev g φ • v.val
    simp
  | add _ _ ih ih' =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hl⟩ := ih'
    refine ⟨k+l, fun g => ?_⟩
    rw [map_add, map_add, hk, hl]
    rfl

/-- An equivariant module yields evaluation. -/
def invariantProjection : InvariantProjection r κ where
  toCoordinateModule := s
  π := s.project.codRestrict _ s.project_mem
  retract v := Subtype.ext (s.project_on _ v.prop)
  π_mul k φ := Subtype.ext (s.project_mul k φ)
  ker_induction add gen k h := by
    have hh : s.project k = 0 := congrArg Subtype.val h
    have hh' := s.μ_induction add gen (polynomial_orbit r κ k)
    rw [← s.project_apply, hh, sub_zero, inv_one,
      show ((1,1) : G × G) = 1 by rfl, κ.one] at hh'
    exact hh'
  equivariantExtension := {
    intertwinesAlong := fun g k => Subtype.ext (s.project_act g 1 k).symm
    detect := by
      intro k h
      have hz : (fun g => s.project (κ (1, g) k)) = (0 : G → V) :=
        funext fun g => congrArg Subtype.val (h g)
      rw [← s.reconstruct k, hz, map_zero]
    lift := by
      intro f hf
      obtain ⟨k, hk⟩ := s.lift hf
      exact ⟨k, fun g => Subtype.ext (hk g)⟩
  }

end CoordinateModule

namespace InvariantProjection

variable {H : Type} [Group H] {P : CoordinateRing H} {r' : RegularGroup P}
variable {W : Type} [AddCommGroup W] [Module ℂ W] {τ : RationalRep (P.prod P) W}

/-- Naturality of π for semilinear maps preserving augmentation and second-factor invariants. -/
theorem natural (p : InvariantProjection r κ) (q : InvariantProjection r' τ)
    (F : V →ₗ[ℂ] W) (α : O → P) (aug : ∀ φ, ev 1 (α φ) = ev 1 φ)
    (mul : ∀ k φ, F (p.mul k φ) = q.mul (F k) (α φ))
    (inv : ∀ k, k ∈ rightInvariants κ → F k ∈ rightInvariants τ)
    (k : V) : F (p.π k).val = (q.π (F k)).val := by
  let v := p.π k
  have hk : p.π (k - v.val) = 0 := by
    rw [map_sub, p.retract, sub_eq_zero]
  have hh : q.π (F (k - v.val)) = 0 := by
    refine p.ker_induction (P := fun x => q.π (F x) = 0) ?_ ?_ _ hk
    · intro a b ha hb
      rw [map_add, map_add, ha, hb, add_zero]
    · intro x φ hφ
      rw [mul, q.π_mul, aug, hφ, zero_smul]
  rw [map_sub, map_sub, sub_eq_zero] at hh
  rw [hh]
  exact (congrArg Subtype.val (q.retract ⟨_, inv _ v.prop⟩)).symm

end InvariantProjection

end Disk.EquivariantModules

end

end OAI.Geometry.ExoticSphere
