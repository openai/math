module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDODefs

/-!
# Symbols on packets (V.D1.1): definitions

For calculations at frequency `p` (`High p`), with x-frequency `q`
(`Scale q`, `q ≺ₛ p`), use symbols with

* global `SymReg q`: polynomial bounds with x differentiation cost `q`.
* local `Band`: better bounds on the packet. Or use just `BandNear` at
  each relevant frequency. Then ξ differentiation pays off `1/p`.

Symbols on a **spacetime** packet are just symbols in one dimension
higher (with time first). There are also time families of spatial symbols.

We always quantize on the torus with a distant hard spectral cutoff
`K := capFreq`. See `Micro` for conventions (in particular, symbol
argument is *angular* frequency).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra Micro
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {n : ℕ} {ι κ : Type}

/-! ## Symbol bounds -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized symbol bounds at a point, with budget `b` for losses. -/
def GoodAt (b : Budget) (p q B : Hy ℝ) (a : Hy (PS n → E))
    (x ξ : Hy (V n)) : Prop :=
  AllJetAt b B
    (fun z : PS n => a (x + q⁻¹ • z.1, ξ + p • z.2)) 0

variable [Freq]

/-- Localized-frequency hypothesis used e.g. for product expansions. -/
def BandNear (p q B : Hy ℝ) (a : Hy (PS n → E)) (ξ : Hy (V n)) : Prop :=
  ∀ x η : Hy (V n), ‖η - ξ‖ ≺ₛ p → GoodAt subpow p q B a x η

/-- Regularity baseline. No control except periodicity in x is required
at frequencies far beyond `capFreq`. -/
structure SymReg (q : Hy ℝ) (a : Hy (PS n → E)) : Prop where
  per : Ev (∀ ξ, TPer (fun x => a (x, ξ)))
  reg : ∃ A : Hy ℝ, Tame A ∧ ∀ x ξ : Hy (V n), ‖ξ‖ ≲ capFreq →
    GoodAt subpow 1 q A a x ξ

/-- Band symbol of size `B` at packet frequency `p`. -/
structure Band (p q B : Hy ℝ) (a : Hy (PS n → E)) : Prop where
  reg : SymReg q a
  good (x ξ : Hy (V n)) : ‖ξ‖ ≐ₛ p → GoodAt subpow p q B a x ξ

/-- Symbol supported in the frequency packet. -/
structure CompactBand (p q B : Hy ℝ) (a : Hy (PS n → E)) : Prop where
  per : Ev (∀ ξ, TPer (fun x => a (x, ξ)))
  good (x ξ : Hy (V n)) : GoodAt subpow p q B a x ξ
  supp ⦃x ξ : Hy (V n)⦄ : Ev (a (x, ξ) ≠ 0) → ‖ξ‖ ≐ₛ p

/-- Supported in the packet, up to negligible errors.
As for `Band`, no control is required far beyond `capFreq`. -/
def Concentrated (p : Hy ℝ) (a : Hy (PS n → E)) : Prop :=
  ∀ x ξ : Hy (V n), ‖ξ‖ ≲ capFreq → ¬ Tiny ‖a (x, ξ)‖ → ‖ξ‖ ≐ₛ p

end

section Time

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symbol bounds including time derivatives; time scale `1/r`. -/
def TGoodAt (b : Budget) (r p q B : Hy ℝ) (a : Hy (ℝ → PS n → E))
    (t : Hy ℝ) (x ξ : Hy (V n)) : Prop :=
  AllJetAt b B (fun z : ℝ × PS n =>
    a (t + r⁻¹ * z.1) (x + q⁻¹ • z.2.1, ξ + p • z.2.2)) 0

variable [Freq]

/-- Regularity baseline at time `t`. Periodicity required at all times.
Time derivatives cost `q` up to subpower losses, like space derivatives. -/
structure TSymReg (q : Hy ℝ) (a : Hy (ℝ → PS n → E)) (t : Hy ℝ) : Prop where
  per : Ev (∀ s ξ, TPer (fun x => a s (x, ξ)))
  reg : ∃ A : Hy ℝ, Tame A ∧ ∀ x ξ : Hy (V n), ‖ξ‖ ≲ capFreq →
    TGoodAt subpow q 1 q A a t x ξ

/-- Band hypothesis at time `t`. -/
structure TBand (p q B : Hy ℝ) (a : Hy (ℝ → PS n → E)) (t : Hy ℝ) : Prop where
  reg : TSymReg q a t
  good (x ξ : Hy (V n)) : ‖ξ‖ ≐ₛ p → TGoodAt subpow q p q B a t x ξ

/-- Compact band hypothesis at time `t`. -/
structure TCompactBand (p q B : Hy ℝ) (a : Hy (ℝ → PS n → E)) (t : Hy ℝ) : Prop where
  per : Ev (∀ s ξ, TPer (fun x => a s (x, ξ)))
  good (x ξ : Hy (V n)) : TGoodAt subpow q p q B a t x ξ
  supp ⦃x ξ : Hy (V n)⦄ :
    Ev ((t, x, ξ) ∈ tsupport (Function.uncurry a)) → ‖ξ‖ ≐ₛ p

end Time

/-- Include a time family of spatial symbols as a spacetime symbol. -/
def asJoint {E : Type} (a : ℝ → PS n → E) (z : PS (n + 1)) : E :=
  a (z.1 0) (sp z.1, sp z.2)

/-! ## Quantization -/

section
variable {A B C D : Type} [AddCommMonoid A] [AddCommMonoid B]
  [AddCommMonoid C] [AddCommMonoid D]
  [Module ℂ A] [Module ℂ B] [Module ℂ C] [Module ℂ D]

def sandwich (l : C →ₗ[ℂ] D) (r : A →ₗ[ℂ] B) : (B →ₗ[ℂ] C) →ₗ[ℂ] (A →ₗ[ℂ] D) where
  toFun m := l ∘ₗ m ∘ₗ r
  map_add' _ _ := LinearMap.ext fun _ => map_add l _ _
  map_smul' _ _ := LinearMap.ext fun _ => map_smul l _ _
end

def portBox (K : ℝ) : Set (Λ n × ι) := {k | ‖freq k.1‖ ≤ K}

def hard (K : ℝ) : FOp n ι ι := projOp (portBox K)

def realize : FOp n ι κ →ₗ[ℂ] ((V n → ι → ℂ) →ₗ[ℂ] (V n → κ → ℂ)) :=
  sandwich vsynth vanalyze

/-- Quantize with hard mode cutoff `K` (both sides).
`θ = 0` is left quantization; `θ = 1/2` is Weyl. -/
def op [Fintype ι] (K θ : ℝ) : MSym n ι κ →ₗ[ℂ] FOp n ι κ :=
  sandwich (hard K) (hard K) ∘ₗ qt θ

/-- Quantized action on fields. -/
def act [Fintype ι] (K θ : ℝ) :
    MSym n ι κ →ₗ[ℂ] ((V n → ι → ℂ) →ₗ[ℂ] (V n → κ → ℂ)) :=
  realize ∘ₗ op K θ

/-- ξ Fourier series coefficient on centered cube of side L:
the oscillation for this coefficient is `osc k (L⁻¹ • ξ)`. -/
def atom (L : ℝ) (a : MSym n ι κ) (k : Λ n) (x : V n) : Matrix κ ι ℂ :=
  let o : V n := fun _ => 1 / 2
  osc k o • manalyze (fun y => a (x, L • (y - o))) k

attribute [irreducible] hard realize op act atom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
