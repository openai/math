module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Poly
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Token

/-!
# Scales interface for operator estimates

L and N are certificate scales. N ≥ L^100. All parameters here with their
constraints; existence with good costs separately.

Reference choice for large L:

* Ordinary atom order budget a=L^-99, per-letter budget β=L·a,
  order gain d=L^-97.
* Clip ordinary atoms to cubes of radius D=L^-31 (drivers), P=L^-3
  (passengers); widened by 2g=2L^-25 in the latter case to buy a shell.
* Clip special atoms within their slots padded η (small but fixed).
  Width of a paid inner shell 2γ=2/L.
* Along each face (ray) buy tail estimates up to frequency displacement
  M=L^(C+100), starting at displacement D (drivers), W=L^64 (special).
  Geometric progression of length n+1 (n=C+200), ratio L,
  buy an order gain of rate α=L^-64.
* Power amplification exponent m=L^(C+100) to overcome remainders.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


/-- Geometric and budget knobs. Also aspect e and a fixed clearance
ζ for keeping special shells away from the origin. -/
structure Dial where
  e : Aspect
  η : ℝ
  ζ : ℝ
  a : ℝ
  d : ℝ
  D : ℝ
  P : ℝ
  g : ℝ
  γ : ℝ
  W : ℝ
  r : Rate
  n : ℕ
  m : ℕ

variable {ι T : Type}

def caption (B : T → Band ι) (K : ℕ) (η : ℝ) (t : T) (j : Face ι) : ℝ :=
  edges 0 0 (B t + offset K) j + η

namespace Dial

variable [Fintype ι]

def β (p : Dial) (L : ℕ) : ℝ := L * p.a

structure Tuned (p : Dial) (B : T → Band ι) (wide : Set T) (K C L N : ℕ) (δ : ℝ) :
    Prop where
  /- Positive scales -/
  L_one : 1 ≤ (L:ℝ)
  N_pos : 0 < N
  tol : 0 < δ
  tol_le : δ ≤ 1
  eta : 0 < p.η
  ζ : 0 < p.ζ
  a : 0 < p.a
  D : 0 < p.D
  g : 0 < p.g
  γ : 0 < p.γ
  m : 0 < p.m
  /- Placement and order budgets -/
  shift : K*(axes ι * δ) ≤ p.η
  narrow : δ + C*(axes ι * δ) + L*p.P + 2*p.γ ≤ p.η
  price : L*(axes ι * δ)/N ≤ p.a
  special : C*(axes ι * δ) ≤ p.η/8
  gain : p.a < p.d
  /- Ordinary clipping and shell -/
  DP : p.D ≤ p.P
  floor : 2*p.d ≤ p.P
  drift : axes ι * (L*(2/N)) + L*p.D < p.g
  /- Tail estimates -/
  rate : 2*(p.r.α*L) ≤ 1
  driver : p.d ≤ p.r.α*L*p.D
  DW : p.D ≤ p.W
  far : p.η/4 ≤ p.r.α*L*p.W
  reach : p.r.M ≤ p.D*L^(p.n+1)
  /- Special shell -/
  shell : 2*p.γ ≤ p.η/2
  shell_charge : p.r.α*(2*p.γ) ≤ p.η/4
  clearance (t : wide) (j) : p.ζ + 2*p.γ ≤ |caption B K p.η t.val j|
  /- Power argument -/
  within (t : wide) (j) : -(caption B K p.η t.val j - 2*p.γ) ≤ p.W
  many : (L:ℝ)^C * (2*p.W) ≤ p.m*p.γ
  trunc : p.m*p.γ ≤ p.r.M
  win : p.d ≤ p.r.α*p.γ

namespace Tuned

variable {p : Dial} {B : T → Band ι} {wide : Set T} {K C L N : ℕ} {δ : ℝ}
    (h : p.Tuned B wide K C L N δ)

include h

theorem P : 0 < p.P := h.D.trans_le h.DP

theorem W : 0 < p.W := h.D.trans_le h.DW

theorem d : 0 < p.d := h.a.trans h.gain

theorem L_pos : 0 < (L:ℝ) := zero_lt_one.trans_le h.L_one

theorem β_pos : 0 < p.β L := mul_pos h.L_pos h.a

theorem reach_W : p.r.M ≤ p.W*L^(p.n+1) :=
  h.reach.trans (mul_le_mul_of_nonneg_right h.DW (by positivity))

end Tuned

/-! Model fees. -/

def stairs (p : Dial) (L : ℕ) (M : ℝ) : ℝ :=
  (p.n + (1:ℝ)) * (M * (2*(p.r.α*L))^2)

def passenger (p : Dial) (M : ℝ) : ℝ :=
  M * (2*p.d)^2 * (2*p.g) / p.P^3

def wideShell (p : Dial) (M : ℝ) : ℝ :=
  M * (2*(p.η/4))^2 * (2*p.γ) / p.ζ^3

def cost (p : Dial) (ι : Type) [Fintype ι] (wide : Set T) (L : ℕ) (M : ℝ) : ℝ :=
  Fintype.card (Face ι) *
    (((L:ℝ)^120 * p.stairs L M + (L:ℝ)^203 * p.passenger M) +
      Nat.card wide * (p.stairs L M + p.wideShell M))

end Dial
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
