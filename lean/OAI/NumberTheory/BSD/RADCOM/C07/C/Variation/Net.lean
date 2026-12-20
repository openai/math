module
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Labels

/-!
# Variation networks

Given a finite family (I) of Pen maps from a source to a target,
bound the sum of the rank increments in terms of edge charges.
Each map has to factor through a given set of edges. We further
assume a separation property.

The version needed has quaternions in the row labels and accordingly
uses the quaternionic Gram on the edge terms. We state the estimate
for growth along a single coordinate. Internal interface for the
proof of the crossing law.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankVar

open Sheet Eul

universe u v

/-- Variation network data.
I indexes maps, E indexes edges. -/
structure Net (T : Tower) (C : Sheet) (I : Type u) (E : Type v) where
  /-- Support. -/
  S : Finset ℕ
  /-- Domain. -/
  D : Set (HMat ℕ)
  src : Pen T C
  tgt : Pen T C
  node : E → Pen T C
  /-- Auxiliary. -/
  aux : Pen T C
  /-- Maps to test. -/
  f : I → HMat ℕ → C.Arr
  /-- Quotient maps from src to edge nodes. -/
  q : E → HMat ℕ → C.Arr
  /-- Maps witnessing separation. -/
  r : HMat ℕ → C.Arr
  sep : I → HMat ℕ → C.Arr

variable {T : Tower} {C : Sheet}

structure Good [C.Linear KB] (ℓ : C.LocLen) (S : Finset ℕ) (D : Set (HMat ℕ))
    (F : Pen T C) : Prop extends F.Sound (fun X => ℓ.Local X.full) where
  supp : F.supp = S
  dom : F.dom = D

namespace Net

variable {I : Type u} {E : Type v} (N : Net T C I E)

/-- Validity. -/
structure Valid [C.Linear KB] (ℓ : C.LocLen) (σ : I → Finset E) : Prop where
  color {i} : i ∈ N.S → color i = .E
  src : Good ℓ N.S N.D N.src
  tgt : Good ℓ N.S N.D N.tgt
  node (e) : Good ℓ N.S N.D (N.node e)
  aux : Good ℓ N.S N.D N.aux
  f (i) : N.src.HomOn N.tgt (N.f i) N.D
  q (e) : N.src.HomOn (N.node e) (N.q e) N.D
  r : N.aux.HomOn N.src N.r N.D
  sep (i) : N.aux.HomOn N.src (N.sep i) N.D
  epi_q {d} : d ∈ N.D → ∀ e, (N.q e d).Epi
  epi_r {d} : d ∈ N.D → (N.r d).Epi
  on_diag {d} : d ∈ N.D → ∀ i, N.f i d ⊚ N.sep i d = N.f i d ⊚ N.r d
  off_diag {d} : d ∈ N.D → ∀ {i j}, i ≠ j →
    N.f i d ⊚ N.sep j d = (N.aux.obj d).zero (N.tgt.obj d)
  factor {i e} : e ∈ σ i → ∀ {d}, d ∈ N.D → (N.q e d).ker ≤ (N.f i d).ker

def rankSum [Fintype I] (ℓ : C.LocLen) (d : HMat ℕ) : ℝ :=
  ∑ i, ℓ.arr (N.f i d)

/-- Growth bound. -/
def Bound [C.Tensor] [Fintype I] [Fintype E] (ℓ : C.LocLen) (Y : Tests T C) (x : ℕ)
    (row : E → QRow ℕ) (b : ℚ) : Prop :=
  ∀ d ∈ N.D, ∀ t : ℚ, 0 < t →
  N.rankSum ℓ (d + t • HMat.diagId {x}) - N.rankSum ℓ d ≤
    (t : ℝ) * b * ∑ e, ((N.node e).gram Y ℓ.obj d).quad (row e).adj

end Net

/-- Interface to variation, fixed sheet and length+tests.
Polymorphic in the index types at a given pair of universe levels. -/
structure HasVariation [C.Tensor] [C.Linear KB] (ℓ : C.LocLen) (Y : Tests T C) : Prop where
  bound {I : Type u} {E : Type v} [Fintype I] [Fintype E]
    {N : Net T C I E} {σ} {x} {row} {b} :
    N.Valid ℓ σ → x ∈ N.S → 0 < b → (∀ e, Label N.S (row e)) →
    (∀ i, QPays (QMat.unitRow x) row (σ i) b) →
    N.Bound ℓ Y x row (b * 4)

end OAI.NumberTheory.BSD.RADCOM.RankVar
