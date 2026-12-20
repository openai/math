module
public import OAI.NumberTheory.BSD.C04.GRW
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

abbrev GRW.D (b : GRW) : ℕ := b.g + 1

namespace G

/-- A round is one value of the base parameter, pre scale-choice. -/
structure Round (b : GRW) where
  k : ℕ
  n : ℕ
  N : ℕ
  T : ℕ
  d : ℕ
  mu : ℝ
  nu : ℝ
  k_big : Real.exp (1e60) ≤ (k:ℝ)
  data_small :
    (b.D:ℝ) ≤ (k:ℝ)^ (0.001:ℝ) ∧
    (b.R:ℝ) ≤ (k:ℝ)^ (0.001:ℝ) ∧
    (b.W:ℝ) ≤ (k:ℝ)^ (0.001:ℝ)
  mu_bounds : (k:ℝ)^(-0.001:ℝ) ≤ mu ∧ mu ≤ 1
  nu_bounds : (k:ℝ)^(-0.001:ℝ) ≤ nu ∧ nu ≤ 1
  d_bounds : 1 ≤ d ∧ d ≤ n
  n_def : n = 2 ^ (k^2)
  N_def : N = n ^ (2*n^2)
  T_def : T = N ^ (100*b.D)

namespace Round

variable {b : GRW} (r : Round b)

/-- Independent choice from 1,...,n for each axis (represented by choice minus 1). -/
abbrev J := Fin b.D → Fin r.n

def eps : ℝ := (r.n:ℝ)⁻¹

def U : ℝ := (r.T:ℝ) ^ b.D

def q : ℝ := Real.exp (- (r.T:ℝ)^2 / 2) / (r.T:ℝ)

def thresh (z : ℝ) : ℝ := r.T + z / r.T

def copies : ℕ := r.T^6

/-- Initial list counts. -/
def count (i : Fin b.D) : ℕ := if i = 0 then r.T^2 * r.N^4 else r.T^2 * r.N

def gridN : ℕ := r.n^5 * r.T^2
abbrev Grid := Fin r.gridN

/-- Normalized band start relative to group center; u∈(0,1). -/
def start (bin : Fin r.n) (u : ℝ) : ℝ :=
  -1 + r.eps + (1 - 2*r.eps) * ((bin:ℕ):ℝ) * r.eps + u * r.eps * (1 - 4*r.eps)

def offset (bin : Fin r.n) (i : r.Grid) : ℝ :=
  r.start bin ((((i:ℕ):ℝ) + 1/2) / r.gridN)


/-- Scale factor. -/
def scale (t : Fin r.n) : ℝ := (r.n:ℝ) ^ (4 * ((t:ℕ)+1))

/-- Small age aperture at the given scale on one axis.
On axis zero also the band length. -/
def aperture (i : Fin b.D) (t : Fin r.n) : ℝ :=
  if i = 0 then r.scale t / (r.N:ℝ)^2 else r.scale t / r.N

variable (j : r.J)

/-- Small band length and age aperture on axis zero. -/
def ell : ℝ := r.aperture 0 (j 0)

/-- Small age aperture on a positive axis. -/
def ap (i : Fin b.g) : ℝ := r.aperture i.succ (j i.succ)

def v (i : Fin b.D) : ℝ :=
  Fin.cases ((r.ell j)^2 / (b.W * (r.d:ℝ))) (fun l => r.ap j l / b.R) i

def vprod : ℝ := ∏ i, r.v j i

def m : ℝ := r.mu * r.vprod j

def sigma : ℝ := Real.sqrt (r.nu * r.vprod j)

def lam : ℝ := r.T * r.m j / r.sigma j

def K (i : Fin b.D) : ℝ :=
  (r.T:ℝ)^2 * r.mu / (r.nu * r.v j i)

def mult (i : ℕ) : ℝ := ∏ l : Fin b.D with i ≤ Fin.val l, r.K j l

end Round
end G
end OAI.NumberTheory.BSD.C04
