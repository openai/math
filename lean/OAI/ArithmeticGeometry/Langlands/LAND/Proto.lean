module

public import OAI.ArithmeticGeometry.Langlands.LAND.CertificateAPI
public import OAI.ArithmeticGeometry.Langlands.LAND.Area

/-! # A preliminary certificate, with finite cutoffs and prior to clipping -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands Probability.Langlands


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type} [Finite I] {n : ℕ}
variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] {S : LMS C} {A : Row C}


structure Proto (r : Ruler E) (y : I → E) (G : Finset (MatIso (Word n I) (Word n I)))
    (H δ cap h : ℝ) (w v : S (A.reps (Word n I))) : Prop where
  lo : shift 0 (-(cap*h)) ≤ w
  hi : w ≤ shift 0 (cap*h)
  mono : w ≤ v
  near : gap v w ≤ δ * h
  blank (g) : Local (fun i ↦ y i = 0) g → S.gate g w = w
  gate : ∀ g ∈ G, (∃ a, Local (fun i ↦ y i = a) g) → ccall h w (S.gate g w) 0 ≤ δ
  cut (σ) : S.gate (move n σ) v ≤ shift v (H*h)
  tail (σ t) (ht : 0 ≤ t) (ht' : t ≤ 4*H) :
    ccall h w (S.gate (move n σ) w) t ≤ roof (r.C/2 * travel y σ + δ) t + δ
  normal (σ : Equiv.Perm I) (hσ : Function.Involutive σ) (t) (ht : 0 ≤ t) (ht' : t ≤ 4*H) :
    ccall h w (S.gate (move n σ) w) t ≤
      normalCall (dist v (S.gate (move n σ) v) / h) t + δ
  swaps (σ k a b) (hs : Swaps y σ k a b) :
    ccall h w (S.gate (move n σ) w) 0 ≤ r.s k (b-a) * normalCall 1 0 + δ ∧
    r.s k (b-a) * normalCall 1 0 ≤ normalCall (dist v (S.gate (move n σ) v) / h) 0 + δ

end OAI.ArithmeticGeometry.Langlands.LAND
