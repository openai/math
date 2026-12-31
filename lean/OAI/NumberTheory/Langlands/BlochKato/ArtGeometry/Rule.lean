module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Pairs
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cohomology
public import OAI.NumberTheory.Langlands.BlochKato.Poly.Family

/-!
# The projector data and single Chern term laws
-/

@[expose] public section

noncomputable section

/-!
## A projector and a group action
-/

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

set_option autoImplicit false

variable {k G : Type} [Field k] [Group G]

/-- Projector data on an ambient representation X. No laws yet. -/
structure Cut (H : Type) (X : FRep k G) where
  e : Module.End k X
  op : H → Module.End k X

namespace Cut

variable {X : FRep k G} {H : Type} (c : Cut H X)

structure Equivariant : Prop where
  e (g : G) (x : X) : c.e (X.ρ g x) = X.ρ g (c.e x)
  op (h : H) (g : G) (x : X) : c.op h (X.ρ g x) = X.ρ g (c.op h x)

variable [Group H]

/-- e is a projector; the operators e⋅h restricted to its image
give a group action. -/
structure Projector : Prop where
  idem (x : X) : c.e (c.e x) = c.e x
  one (x : X) : c.e (c.op 1 (c.e x)) = c.e x
  mul (h h' : H) (x : X) :
    c.e (c.op (h*h') (c.e x)) = c.e (c.op h (c.e (c.op h' (c.e x))))

variable {c} (p : c.Projector) (q : c.Equivariant)

namespace Projector

include p in
lemma fixes (x : LinearMap.range c.e) : c.e x = x := by
  rcases x with ⟨_,y,rfl⟩
  exact p.idem y

/-- The image representation. -/
@[instance_reducible]
def rep (p : c.Projector) (q : c.Equivariant) : FRep k (H × G) where
  V := LinearMap.range c.e
  ρ := {
    toFun g := c.e.rangeRestrict ∘ₗ c.op g.1 ∘ₗ X.ρ g.2 ∘ₗ (LinearMap.range c.e).subtype
    map_one' := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      change c.e (c.op 1 (X.ρ 1 x.val)) = x.val
      rw [map_one,Module.End.one_apply]
      simpa only [p.fixes] using p.one x
    map_mul' g g' := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      change c.e (c.op (g.1*g'.1) (X.ρ (g.2*g'.2) x.val)) =
        c.e (c.op g.1 (X.ρ g.2 (c.e (c.op g'.1 (X.ρ g'.2 x.val)))))
      rw [← q.e, ← q.op, ← Module.End.mul_apply (X.ρ g.2), ← map_mul]
      have z := p.mul g.1 g'.1 (X.ρ (g.2*g'.2) x)
      rw [q.e, p.fixes] at z
      exact z
  }

def inc : p.rep q →ₗ[k] X := (LinearMap.range c.e).subtype
def proj : X →ₗ[k] p.rep q := c.e.rangeRestrict

@[simp] lemma inc_proj (x : X) : p.inc q (p.proj q x) = c.e x := rfl

@[simp] lemma proj_inc (x : p.rep q) : p.proj q (p.inc q x) = x :=
  Subtype.ext (p.fixes x)

lemma rho (h : H) (g : G) (x : p.rep q) :
    (p.rep q).ρ (h,g) x = p.proj q (c.op h (X.ρ g (p.inc q x))) :=
  rfl

lemma gal (g : G) (x : p.rep q) :
    p.inc q ((p.rep q).ρ (1,g) x) = X.ρ g (p.inc q x) := by
  have t : c.e (p.inc q x) = p.inc q x := p.fixes x
  rw [rho,inc_proj]
  have z := p.one (X.ρ g (p.inc q x))
  rw [q.e, t] at z
  exact z

theorem embeds : ((p.rep q).comp (MonoidHom.inr ..)).Embeds X :=
  ⟨⟨p.inc q, fun g => LinearMap.ext (p.gal q g)⟩, Subtype.val_injective⟩

theorem trace (h : H) (g : G) :
    (p.rep q).char (h,g) = LinearMap.trace k X (c.e * c.op h * X.ρ g) := by
  change LinearMap.trace k _ ((p.proj q ∘ₗ c.op h ∘ₗ X.ρ g) ∘ₗ p.inc q) = _
  rw [LinearMap.trace_comp_comm']
  rfl

end Projector

end Cut
end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

/-!
## Acting by matrices of correspondences

As yet, we have an abstract `Rule` interpreting the action on
geometric cohomology of a single Chern term. Here we describe
the resulting projector problem.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

variable {F : Type} [Field F]

/-- A single summand. Variety and degree may both vary. -/
structure Piece (F : Type) [Field F] where
  X : Over (spec F)
  d : ℕ
  spd : SPD X d
  j : ℕ
  pos : 0 < j

def Piece.i (x : Piece F) := 2*x.j - 1

lemma Piece.eq (x : Piece F) : x.i + 1 = 2*x.j := by
  have := x.pos
  unfold Piece.i
  omega

abbrev Piece.var (x : Piece F) := x.spd.toSP.var

/-- A Chern term (degree `2*a` of the Chern character
of the bundle `V`). The degree condition ensures it's suitable
for mapping from piece x to piece y via the correspondence. -/
structure Wire (x y : Piece F) where
  a : ℕ
  degree : a + x.j = x.d + y.j
  V : QC (Box x.X y.X).left
  r : ℕ
  rank : V.HasRank r

variable {ι : Type}

/-- Elementary matrix: single arrow with coefficient. -/
structure Edge (E : Type) (x : ι → Piece F) where
  s : ι
  t : ι
  wire : Wire (x s) (x t)
  coeff : E

/-- Matrix: sum of edges. -/
abbrev Matrices (E : Type) (x : ι → Piece F) := List (Edge E x)

/-- Matrix data of a projector and group action on its image. -/
structure SystemData (E H : Type) (x : ι → Piece F) where
  e : Matrices E x
  op : H → Matrices E x

variable [NumberField F] [Cohomology] [FiniteDimensionality]
variable (p : ℕ) [Fact p.Prime]

/-- Geometric cohomology representation with twist. -/
@[instance_reducible]
def Piece.rep (x : Piece F) : FRep ℚ_[p] (AbsGal F) :=
  (x.var.realization p x.i (AlgClosure F)).twist (cycloPowOver F p ℚ_[p] x.j)

variable (F) in
structure Rule where
  act (p : ℕ) [Fact p.Prime] {x y : Piece F} (w : Wire x y) :
    x.rep p →ₗ[ℚ_[p]] y.rep p

namespace Rule

variable [Finite ι]

abbrev total (x : ι → Piece F) : FRep ℚ_[p] (AbsGal F) :=
  FRep.pi (fun i => (x i).rep p)

open Classical in
def insert (x : ι → Piece F) (i : ι) :
    (x i).rep p →ₗ[ℚ_[p]] total p x :=
  LinearMap.single ℚ_[p] (fun i => (x i).rep p) i

def proj (x : ι → Piece F) (i : ι) :
    total p x →ₗ[ℚ_[p]] (x i).rep p :=
  LinearMap.proj i

variable (R : Rule F) {x : ι → Piece F} {E : Type}

/-- Action on direct sum, without its scalar. -/
def block (e : Edge E x) : Module.End ℚ_[p] (total p x) :=
  insert p x e.t ∘ₗ R.act p e.wire ∘ₗ proj p x e.s

variable [Field E] [NumberField E] (v : FinPlace E)

/-- Total representation over E_v. -/
abbrev ambient (x : ι → Piece F) : FRep v.Comp (AbsGal F) :=
  (total v.p.val x).baseChange v.Comp

/-- Action of a matrix over E_v. -/
def eval (m : Matrices E x) : Module.End v.Comp (ambient v x) :=
  (m.map fun e =>
    algebraMap E v.Comp e.coeff • (R.block v.p.val e).baseChange v.Comp).sum

lemma eval_nil :
    R.eval v ([] : Matrices E x) = 0 := rfl

lemma eval_cons (e : Edge E x) (m : Matrices E x) :
    R.eval v (e :: m) =
      algebraMap E v.Comp e.coeff • (R.block v.p.val e).baseChange v.Comp + R.eval v m := by
  simp [eval]

variable {H : Type}

def cut (M : SystemData E H x) : Cut H (ambient v x) :=
  ⟨R.eval v M.e,fun h => R.eval v (M.op h)⟩

/-- Projector and group action equations at every v. -/
def Projector [Group H] (M : SystemData E H x) : Prop :=
  ∀ v, (R.cut v M).Projector

end Rule
end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

/-!
## Desired facts for single Chern terms

`Rule.Laws`: equivariance of each term,
trace compatibility for composite pairs, and
polarizing data on complex scalar extension.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

/-- Polarizing data on a complex representation with given multiplier. -/
structure Polar {G : Type} [Group G] (X : FRep ℂ G) (χ : G →* ℂ) where
  J : X →ₗ⋆[ℂ] X
  Q : X →ₗ[ℂ] X →ₗ[ℂ] ℂ
  alt (x : X) : Q x x = 0
  action (g : G) (x y : X) :
    Q (X.ρ g x) (X.ρ g y) = χ g * Q x y
  pos (x : X) : x ≠ 0 → 0 < (Q x (J x)).re

namespace Rule

open Filter

variable {F : Type} [Field F] [NumberField F]
variable [Cohomology] [FiniteDimensionality]
variable (R : Rule F)

def Commutes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {x y : Piece F} (w : Wire x y)
    (g : AbsGal F) (z : x.rep p),
    R.act p w ((x.rep p).ρ g z) = (y.rep p).ρ g (R.act p w z)

def trace (p : ℕ) [Fact p.Prime] {x y : Piece F}
    (w : Wire x y) (u : Wire y x) (g : AbsGal F) : ℚ_[p] :=
  LinearMap.trace ℚ_[p] (x.rep p) (R.act p u ∘ₗ R.act p w ∘ₗ (x.rep p).ρ g)

def Compatible : Prop :=
  ∀ (p p' : ℕ) [Fact p.Prime] [Fact p'.Prime] {x y : Piece F} (w : Wire x y) (u : Wire y x),
    ∀ᶠ v : FinPlace F in cofinite, ∀ n : ℕ, 0 < n → ∃ a : ℚ,
      R.trace p w u (v.gFrob ^ n) = a ∧ R.trace p' w u (v.gFrob ^ n) = a

def Polarized : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] ℂ],
    ∃ b : ∀ x : Piece F,
        Polar ((x.rep p).baseChange ℂ) (cycloPowOver F p ℂ 1),
      ∀ (x y : Piece F) (w : Wire x y) (z : (x.rep p).baseChange ℂ),
        (b y).J ((R.act p w).baseChange ℂ z) =
          (R.act p w).baseChange ℂ ((b x).J z)

structure Laws : Prop where
  commutes : R.Commutes
  compatible : R.Compatible
  polarized : R.Polarized

/-! ## Equivariance on matrices -/

variable {E ι : Type} [Finite ι]
variable (p : ℕ) [Fact p.Prime] (x : ι → Piece F)

@[simp] lemma proj_insert (i : ι) (z : (x i).rep p) :
    proj p x i (insert p x i z) = z := by
  classical
  exact Pi.single_eq_same (M := fun j => (x j).rep p) i z

lemma proj_insert_ne {i j : ι} (h : i ≠ j) (z : (x j).rep p) :
    proj p x i (insert p x j z) = 0 := by
  classical
  exact Pi.single_eq_of_ne h _

lemma total_ext {a b : total p x}
    (h : ∀ i, proj p x i a = proj p x i b) : a = b :=
  funext h

lemma proj_rho (i : ι) (g : AbsGal F) (z) :
    proj p x i ((total p x).ρ g z) =
      ((x i).rep p).ρ g (proj p x i z) :=
  rfl

lemma rho_insert (i : ι) (g : AbsGal F) (z) :
    (total p x).ρ g (insert p x i z) =
      insert p x i (((x i).rep p).ρ g z) := by
  refine total_ext p x fun j => ?_
  rw [proj_rho]
  by_cases h : j = i
  · subst j; simp
  · rw [proj_insert_ne _ _ h, proj_insert_ne _ _ h, map_zero]

variable {R x} (hc : R.Commutes)
include hc

lemma Commutes.block (e : Edge E x) (g : AbsGal F) :
    (R.block p e).comp ((total p x).ρ g) =
      ((total p x).ρ g).comp (R.block p e) := by
  apply LinearMap.ext
  intro z
  change insert _ _ _ (R.act _ _ (proj _ _ _ _)) =
    (total p x).ρ g (insert _ _ _ (R.act _ _ (proj _ _ _ _)))
  rw [proj_rho,rho_insert,hc]

variable [Field E] [NumberField E]

lemma Commutes.eval (v : FinPlace E) (m : Matrices E x) (g : AbsGal F) (z) :
    R.eval v m ((ambient v x).ρ g z) =
      (ambient v x).ρ g (R.eval v m z) := by
  induction m with
  | nil => simp [eval_nil]
  | cons e m ih =>
    rw [eval_cons, LinearMap.add_apply, LinearMap.add_apply, map_add, ih,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    congr 2
    change (LinearMap.baseChange _ _) (LinearMap.baseChange _ _ z) =
      LinearMap.baseChange _ _ (LinearMap.baseChange _ _ z)
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hc.block v.p.val e g,
      LinearMap.baseChange_comp]
    rfl

variable {H : Type}

lemma Commutes.cut (v : FinPlace E) (M : SystemData E H x) :
    (R.cut v M).Equivariant :=
  ⟨hc.eval v _, fun _ => hc.eval v _⟩

omit hc

/-- Family of image representations. -/
def family [Group H] (hc : R.Commutes)
    {M : SystemData E H x} (hp : R.Projector M) : Poly.Family E F H where
  M v := (hp v).rep (hc.cut v M)

end Rule
end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
