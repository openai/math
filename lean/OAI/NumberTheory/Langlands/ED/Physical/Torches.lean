module

public import OAI.NumberTheory.Langlands.ED.AnomalyDefs

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type}

/-- Quaternion z − w j, so w is ω for a form. -/
structure Label where
  z : ℂ
  w : ℂ

def Label.Unit (q : Label) : Prop := ‖q.z‖^2 + ‖q.w‖^2 = 1

instance : Star Label := ⟨fun q => ⟨conj q.z, -q.w⟩⟩

instance : Mul Label := ⟨fun p q => ⟨p.z*q.z - p.w*conj q.w, p.z*q.w + p.w*conj q.z⟩⟩

def Label.halo (q : Label) : ℝ := -2 * q.z.re

abbrev MP (d : Type) := Matrix d d ℂ → ℂ

/-- Mixed derivative, negative off-diagonal. -/
def edge (x y : d → ℂ) (P : MP d) : MP d :=
  - (dxy x y P + dxy y x P)

abbrev Trail (d : Type) := List ((d → ℂ) × (d → ℂ))

def follow : Trail d → MP d → MP d
| [], P => P
| (x,y)::r, P => edge x y (follow r P)

def slide (i : (d → ℂ) → (e → ℂ)) (r : Trail d) : Trail e :=
  r.map (Prod.map i i)

variable [Fintype d] [Fintype e]
variable [Division] {R : Arith}

structure Cargo (R : Arith) (d : Type) [Fintype d] where
  D : Set (Width d)
  A : Diagram d R.B

def Cargo.rk (X : Cargo R d) : MP d := euler brank X.D X.A
def Cargo.deg (X : Cargo R d) : MP d := euler bdeg X.D X.A

def pair (s : Scalar R) (X : Cargo R d) (Y : Cargo R e) : Cargo R (d ⊕ e) :=
  ⟨joint X.D Y.D,s.prod X.D Y.D X.A Y.A⟩

structure Torch (R : Arith) (d : Type) [Fintype d] where
  cargo : Cargo R d
  a : d → ℂ
  b : d → ℂ
  q : Label

def Torch.back (X : Torch R d) : Torch R d :=
  ⟨X.cargo,X.b,X.a,star X.q⟩

def snoc (s : Scalar R) (X : Torch R d) (Y : Torch R e) : Torch R (d ⊕ e) :=
  ⟨pair s X.cargo Y.cargo,leftRow X.a,rightRow Y.b,Y.q * X.q⟩

def stitch (r : Trail d) (x : d → ℂ) (y : e → ℂ) : Trail (d ⊕ e) :=
  (leftRow x,rightRow y) :: slide leftRow r

/-- Nonempty chain. Encodes left association of the product and placing
of all rows. Labels accumulated by successive left multiplications. -/
inductive Relay (s : Scalar R) (S : Set (Torch R Bool)) :
    {d : Type} → [Fintype d] → Torch R d → Trail d → Prop where
| one {X} : X ∈ S → Relay s S X []
| more {d : Type} [Fintype d] {X : Torch R d} {Y r} :
    Relay s S X r → Y ∈ S → Relay s S (snoc s X Y) (stitch r X.b Y.a)

def Cycles (s : Scalar R) (S : Set (Torch R Bool)) : Prop :=
  ∀ {d} [Fintype d] {X : Torch R d} {r}, Relay s S X r →
    edge X.b X.a (follow r X.cargo.rk) 0 = X.q.halo

end OAI.NumberTheory.Langlands.ED.Physical
