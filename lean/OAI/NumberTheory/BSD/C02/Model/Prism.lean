module
public import OAI.NumberTheory.RankCircuits.Prism

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open RankCircuits NumberField IsLocalRing
open RankCircuits.WPrism (Shift Node)

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F]

/-- Underlying local ring for several compatible finite prism extensions. -/
structure RingPrism (p : Nat.Primes) where
  J : ℤ
  R : Type
  [ring : CommRing R]
  [isDomain : IsDomain R]
  [localRing : IsLocalRing R]
  u : R
  μ : ℝ
  map : R →+* Ainf p
  e : Shift J → ℕ
  Xi : Shift J → R
  residue : 1 < Nat.card (R ⧸ maximalIdeal R)
  p_prime : Prime (p.val : R)
  u_prime : Prime u
  p_ndvd : ¬ (p.val : R) ∣ u
  u_ndvd : ¬ u ∣ (p.val : R)
  maximal : maximalIdeal R = Ideal.span {(p.val : R), u}
  μ_pos : 0 < μ
  teich : W.IsTeich (map u)
  teich_norm : ‖W.ghost 0 (map u)‖ = Real.exp (-μ)
  e_pos (j) : 0 < e j
  e_mul (j) : e j * μ = (p.val : ℝ) ^ (-j.val) * Real.log p.val
  Xi_eq (j) : ∃ a b : R, IsUnit a ∧ IsUnit b ∧
    Xi j = p.val * a - u ^ e j * b

namespace RingPrism

attribute [instance] ring isDomain localRing

variable (P : RingPrism p)

abbrev q := Nat.card (P.R ⧸ maximalIdeal P.R)

lemma q_gt : 1 < P.q := P.residue

abbrev T (F : Type) [Field F] [NumberField F] := Over F P.R
abbrev U (F : Type) [Field F] [NumberField F] : P.T F := Over.ofL F P.u

def ζ (j : Shift P.J) : P.R →+* Cp p := (W.ghost j.val).comp P.map

def eval (v : FinEmb F p) (i : Node F P.J) : P.T F →+* Cp p :=
  Over.lift (P.ζ i.1) ((PrismRaw.changeColor v i.2).comp (algebraMap _ _))

end RingPrism

/-- Branch data giving a full `RankCircuits.WPrism` over the common base. -/
structure BranchPacket (P : RingPrism p) (v : FinEmb F p) where
  β : Node F P.J → P.T F
  c : Node F P.J → Node F P.J → ℕ
  ζ_lifts (j : Shift P.J) (x : F) (hx : ‖v x‖ ≤ 1) : ∃ r, P.ζ j r = v x
  prod_beta (j) : ∏ σ, β (j,σ) = Over.ofL F (P.Xi j)
  beta_reg (i) : IsRegular (β i)
  beta_dvd (i x) : β i ∣ x ↔ P.eval v i x = 0
  U_not (i) : ¬ β i ∣ P.U F
  p_not (i) : ¬ β i ∣ (p.val : P.T F)
  beta_unit (i x) (h : ‖P.eval v i x‖ = 1) :
    ∃ y, β i ∣ x*y - 1
  beta_card (i) : Nat.card (P.T F ⧸ Ideal.span {β i, P.U F}) = P.q
  c_eq {i k} (hne : i ≠ k) : ∃ a : P.R, IsUnit a ∧
    β i ∣ β k - P.U F ^ c i k * Over.ofL F a
  c_symm (i k) : c i k = c k i
  c_self (i) : c i i = 0
  c_sum (j σ) : (∑ τ, (c (j,σ) (j,τ) : ℝ)) * P.μ =
    (p.val : ℝ) ^ (-j.val) * diffLog F p
  c_sum_ne (j σ j') (hne : j ≠ j') :
    ∑ τ, c (j,σ) (j',τ) = P.e (max j j')
  c_residue {i k} (h : 0 < c i k) (m : ℕ) (hm : k.1.val = i.1.val + m)
    (x : F) (hx : ‖v (i.2 x)‖ ≤ 1) :
    ‖v (k.2 x) - v (i.2 x) ^ (p.val ^ m)‖ < 1
  c_norm {i k} (h : 0 < c i k) (x : F) : ‖v (k.2 x)‖ = ‖v (i.2 x)‖
  c_frob (hu : Unram F p) {i k} (h : 0 < c i k) (m : ℕ) (hm : k.1.val = i.1.val + m) :
    k.2 = frobeniusAt v ^ m * i.2
  ram_lb (h : ¬ Unram F p) : Real.log p.val / 2 ≤ diffLog F p

/-- Reassemble a legacy prism. Ring, map and packet fields are definitional. -/
abbrev BranchPacket.bp {P : RingPrism p} {v : FinEmb F p}
    (B : BranchPacket P v) : WPrism v P.J :=
  { P, B with q_gt := P.q_gt }

/-! ### Length normalization -/

variable {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]

/-- Finiteness convention for `dlen U V`: the image of U in the ambient
mod V is finite. -/
def DFin (U V : Submodule R M) : Prop :=
  V.toAddSubgroup.relIndex U.toAddSubgroup ≠ 0

namespace RingPrism

variable (P : RingPrism p)

/-- Directed length of U modulo V, in valuation units. Only used at
finite index; otherwise zero by convention on log zero. Defined for modules
over a general ring (e.g. P.R or P.T F). -/
def dlen (U V : Submodule R M) : ℝ :=
  Real.log (V.toAddSubgroup.relIndex U.toAddSubgroup) * P.μ / Real.log P.q

/-- Length with finiteness. -/
def DLen (U V : Submodule R M) (a : ℝ) : Prop :=
  DFin U V ∧ P.dlen U V = a

/-! ### Branch kernels -/

end RingPrism

namespace BranchPacket
variable {P : RingPrism p} {v : FinEmb F p}
variable (B : BranchPacket P v)

/-- Branch test ideal with thickness m, duration truncation parameter n. -/
def idealB (i : Node F P.J) (m n : ℕ) : Ideal (P.T F) :=
  Ideal.span {B.β i ^ m, P.U F ^ n}

/-- Branch test as a base submodule. -/
def kernelB (i : Node F P.J) (m n : ℕ) : Submodule P.R (P.T F) :=
  (B.idealB i m n).restrictScalars P.R

/-- Complementary-factor congruence. -/
def RectComp (i : Node F P.J) (m k : ℕ) (c : P.T F) (N : ℕ) : Prop :=
  P.U F ^ N ∣ B.β i ^ m * c - p.val ^ k

end BranchPacket

end OAI.NumberTheory.BSD.C02
