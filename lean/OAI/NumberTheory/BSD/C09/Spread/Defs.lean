module
public import OAI.NumberTheory.BSD.C09.Center.API
public import OAI.NumberTheory.BSD.C09.Spread.Transfer

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.C09.Numerics

open Sum Function Filter

variable {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (N : Numerics) (P : WGraph ι) (D : QHerm (ι ⊕ κ))

@[irreducible] def mixedV : ℝ := by
  classical
  exact if (D.submatrix inr).PD then
    (D.submatrix inr).det ^ N.a * N.V P (D.schur inr inl) else 0

variable {D}

theorem mixedV_of_PD (h : (D.submatrix inr).PD) :
    N.mixedV P D = (D.submatrix inr).det ^ N.a * N.V P (D.schur inr inl) := by
  rw [mixedV, ite_eq_left h]

theorem mixedV_of_not_PD (h : ¬ (D.submatrix inr).PD) :
    N.mixedV P D = 0 := by rw [mixedV, ite_eq_right h]

variable (D)

def exitBound (b : κ) (r x : ℝ) : ℝ :=
  r ^ N.a * N.mixedV (P.join 0) (D.exitTest b r x)

def exitError [DecidableEq κ] (b : κ) (r : ℝ) (n : ℕ) : ℝ :=
  ∑ k : Fin n, N.V (P.join 0) (D.shorten N.a b r k) *
    ∏ j ∈ Finset.Ioi k, exitLength N.a r j

end

class SpreadBase (N : Numerics) : Prop where
  mixedV_lipschitz (N) {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : WGraph ι) :
    LocallyLipschitz (N.mixedV (κ := κ) P)
  mixedV_mono (N) {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : WGraph ι) :
    Monotone (N.mixedV (κ := κ) P)
  V_tendsto_expand (N) {ι κ α : Type} [Fintype ι] [Fintype κ]
    (P : WGraph ι)
    {D : α → QHerm (ι ⊕ κ)} {D₀} {n : α → ℕ} {l : Filter α}
    (hD : Tendsto D l (𝓝 D₀)) (hn : Tendsto n l atTop) :
    Tendsto (fun i => N.V (P.join 0) ((D i).expand N.a (n i)))
      l (𝓝 (N.mixedV P D₀))
  mixedV_tendsto_expandMixed (N) {ι κ η σ α : Type}
    [Fintype ι] [Fintype κ] [Fintype η] [Fintype σ]
    (P : WGraph ι) {f : η → κ} {g : σ → κ} (h : Bijective (Sum.elim f g))
    {D : α → QHerm (ι ⊕ κ)} {D₀} {n : α → ℕ} {l : Filter α}
    (hD : Tendsto D l (𝓝 D₀)) (hn : Tendsto n l atTop) :
    Tendsto (fun i => N.mixedV (P.join 0) ((D i).expandMixed N.a (n i) f g))
      l (𝓝 (N.mixedV P D₀))

class Spread (N : Numerics) : Prop extends SpreadBase N where
  exitError_asymptotic (N) {ι κ α : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (P : WGraph ι) (b : κ)
    {D : α → QHerm (ι ⊕ κ)} {D₀} {r : α → ℝ} {r₀} {n : α → ℕ} {l : Filter α}
    (hD : Tendsto D l (𝓝 D₀)) (hr₀ : 0 < r₀) (hr : Tendsto r l (𝓝 r₀)) (hn : Tendsto n l atTop) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      N.exitError P (D i) b (r i) (n i) ≤ N.exitBound P D₀ b r₀ x + ε

export SpreadBase (mixedV_lipschitz mixedV_mono V_tendsto_expand mixedV_tendsto_expandMixed)
export Spread (exitError_asymptotic)

end OAI.NumberTheory.BSD.C09.Numerics
