module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose.BoseAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mask.Symbols

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Flat Filter MeasureTheory
open scoped RealInnerProductSpace

variable {E F I K P Q R Λ : Type}

namespace Mask

/-! ### Raw identities -/
section
variable [Field K] [Fintype I] (t : ℝ) (M : Mask E I) (f : E → P) (z : Λ → K)

theorem raw_tent (a b : Pair E) :
    (tent a b).raw t f z = Factor.of
      ((Layout.leg (f a.1) (fun m : ℕ => a.2 / t * m)).prod
       (Layout.leg (f b.1) (fun n : ℕ => -b.2 / t * n)))
      (fun l i => ((Polynomial.X + Polynomial.C (z l)) ^ i.1).coeff i.2) := by
  exact raw_tent_impl t f z a b

theorem map_raw (g : P → Q) :
    Factor.map g (M.raw t f z) = M.raw t (fun x => g (f x)) z := by
  exact map_raw_impl t M f z g

theorem raw_mapX (g : E → F) (v : F → P) :
    (M.map (Pair.mapX g)).raw t v z = M.raw t (fun x => v (g x)) z := by
  exact raw_mapX_impl t M z g v

theorem raw_interp [PseudoMetricSpace P] {u : ℝ}
    {M N L : Mask E I} {f g h : E → P}
    (hi : Interp u (M.map (Pair.mapX f)) (N.map (Pair.mapX g)) (L.map (Pair.mapX h))) :
    Factor.Interp u (M.raw t f z) (N.raw t g z) (L.raw t h z) := by
  exact raw_interp_impl t z hi

theorem taps_const (ρ : R → Pair P) {r}
    (hi : Function.Injective r) (hr : ∀ i, ρ (r i) = M.loc f i) :
    Bose.fac t ρ (M.taps f r (Signal.C z)) = M.raw t f z := by
  exact taps_const_impl t M f z ρ hi hr

variable (r : I → R) (w : Signal R K Λ)

theorem vars_taps :
    Bose.vars (M.taps f r w) ⊆ Set.range r ∪ w.vars := by
  exact vars_taps_impl M f r w

@[simp] theorem pull_taps {Γ : Type} (g : Γ → Λ) :
    Bose.pull g (M.taps f r w) = M.taps f r (Signal.pull g w) := by
  exact pull_taps_impl M f r w g

@[simp] theorem rename_taps {S : Type} (g : R → S) :
    Bose.rename g (M.taps f r w) = M.taps f (fun i => g (r i)) (Signal.rename g w) := by
  exact rename_taps_impl M f r w g

theorem move_taps (g : P → Q) :
    Bose.move (Pair.mapX g) (M.taps f r w) = M.taps (fun x => g (f x)) r w := by
  exact move_taps_impl M f r w g

end

theorem Proper.mapX {M : Mask E I} (h : M.Proper) (g : E → F) :
    (M.map (Pair.mapX g)).Proper := by
  exact Proper.mapX_impl h g

end Mask

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

namespace Mask

/-! ### Normalized identities -/

section
variable [Fintype I] (t : ℝ) (M : Mask E I)

-- uniform ambient space assumptions
@[simp] theorem profile_shift {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] (M : Mask E I) (d q) :
    (M.shift d).profile q = M.profile q + ⟪d,q⟫ := by
  exact profile_shift_impl M d q
@[simp] theorem base_shift (d) : (M.shift d).base t = M.base t := by
  exact base_shift_impl t M d

-- uniform ambient space assumptions
theorem profile_mapX {E F I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Fintype I] (M : Mask E I) (g : E →ₗᵢ[ℝ] F) (q) :
    (M.map (Pair.mapX g)).profile q = M.profile (adj g q) := by
  exact profile_mapX_impl M g q

theorem Proper.integrable_beta {t} {M : Mask E I} (hp : M.Proper) (ht : 0 < t) :
    Integrable M.beta (nu t) := by
  exact Proper.integrable_beta_impl hp ht

theorem base_mapX (g : E →ₗᵢ[ℝ] F) (hp : M.Proper) (ht : 0 < t) :
    (M.map (Pair.mapX g)).base t = M.base t := by
  exact base_mapX_impl t M g hp ht

variable [Field K] (f : E → P) (z : Λ → K)

theorem map_fac (g : P → Q) :
    Factor.map g (M.fac t f z) = M.fac t (fun x => g (f x)) z := by
  exact map_fac_impl t M f z g

theorem pull_fac {Γ : Type} (g : Γ → Λ) :
    Factor.pull g (M.fac t f z) = M.fac t f (fun l => z (g l)) := by
  exact pull_fac_impl t M f z g

theorem mapCoeff_fac {L : Type} [Field L] (g : K →+* L) :
    Factor.mapCoeff g (M.fac t f z) = M.fac t f (fun l => g (z l)) := by
  exact mapCoeff_fac_impl t M f z g

theorem fac_shift (d : E) :
    (M.shift d).fac t f z = M.fac t (fun x => f (x + d)) z := by
  exact fac_shift_impl t M f z d

theorem fac_mapX (g : E →ₗᵢ[ℝ] F) (v : F → P) (hp : M.Proper) (ht : 0 < t) :
    (M.map (Pair.mapX g)).fac t v z = M.fac t (fun x => v (g x)) z := by
  exact fac_mapX_impl t M z g v hp ht

theorem fac_on {U : Set P}
    (h : ∀ i, ∀ a ∈ (M.clause i).pairs, f a.1 ∈ U) :
    (M.fac t f z).On U := by
  exact fac_on_impl t M f z h

theorem interp_base {u : ℝ} {M N L : Mask E I}
    (hm : M.Proper) (hn : N.Proper) (hl : L.Proper) (ht : 0 < t)
    (hc : ∀ i q, (L.clause i).profile q =
      (1-u) * (M.clause i).profile q + u * (N.clause i).profile q)
    (hp : ∀ q, L.profile q = (1-u) * M.profile q + u * N.profile q) :
    L.base t = (1-u) * M.base t + u * N.base t := by
  exact interp_base_impl t hm hn hl ht hc hp

theorem fac_interp [PseudoMetricSpace P] {u : ℝ}
    {M N L : Mask E I} {f g h : E → P}
    (hi : Interp u (M.map (Pair.mapX f)) (N.map (Pair.mapX g)) (L.map (Pair.mapX h)))
    (hb : L.base t = (1-u) * M.base t + u * N.base t) :
    Factor.Interp u (M.fac t f z) (N.fac t g z) (L.fac t h z) := by
  exact fac_interp_impl t z hi hb

end

-- uniform ambient space assumptions
theorem read {E I K P R Λ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [Field K]
    (M : Mask E I) (f : E → P) (r : I → R) (z : Signal R K Λ)
    (s : Bose P R K Λ) (htaps : M.taps f r z ⊆ s)
    (hrows : ∀ i, (Signal.X (r i), M.loc f i) ∈ s)
    (q : E) {h : ℝ} (hq : h ≤ M.profile q) :
    z ∈ Bose.span s f q h := by
  exact read_impl M f r z s htaps hrows q hq

end Mask

/-! ### Price inequalities -/

variable [Field K] [Finite Λ] [MetricSpace P] [Nontrivial E]
variable {p : TF P K} {t : ℝ} {f : E → P}
    (hp : p.Realizes) (ht : 0 < t) (hf : Isometry f)

include hp ht hf

theorem Bose.price_read
    (A : Factor P K Λ) (ρ : R → Pair P)
    {s : Bose P R K Λ} {z : Signal R K Λ} {a : Pair E} {g : E → ℝ}
    (hg : Integrable g (nu t))
    (hr : ∀ᵐ q ∂nu t, 0 ≤ g q ∧ z ∈ span s f q (a.eval q - g q)) :
    (A * fac t ρ ((z,a.mapX f) :: s)).price p ≤
      (A * fac t ρ s).price p + ↑(∫ q, g q ∂nu t) := by
  exact Bose.price_read_impl hp ht hf A ρ hg hr

namespace Mask

variable [Fintype I] {M : Mask E I} (hm : M.Proper)
include hm

section
variable (A : Factor P K Λ) (ρ : R → Pair P)
    {s : Bose P R K Λ} {z : Signal R K Λ} {r : I → R}
    (hi : Function.Injective r)
    (hl : ∀ i, ρ (r i) = M.loc f i)
    (hs : ∀ i, r i ∉ Bose.vars s)
    (hz : ∀ i, r i ∉ z.vars)

include hi hl hs

include hz in
theorem le_price_taps :
    (A * Bose.fac t ρ s).price p + ↑(M.base t) ≤
      (A * Bose.fac t ρ (M.taps f r z ++ s)).price p := by
  exact Mask.lower A ρ hp ht hf hm r hi hl hs z hz

-- retain parallel premises for both bounds
theorem price_taps_le :
    (hz : ∀ i, r i ∉ z.vars) →
    {g : E → ℝ} → (hg : Integrable g (nu t)) →
    (hr : ∀ᵐ q ∂nu t, 0 ≤ g q ∧ z ∈ Bose.span s f q (M.profile q - g q)) →
    (A * Bose.fac t ρ (M.taps f r z ++ s)).price p ≤
      (A * Bose.fac t ρ s).price p + ↑(M.base t) + ↑(∫ q, g q ∂nu t) :=
  fun _ _ hg hr => Mask.upper A ρ hp ht hf hm hi hl hs hg hr

end

theorem le_price_fac (A : Factor P K Λ) (z : Λ → K) :
    A.price p ≤ (A * M.fac t f z).price p := by
  exact le_price_fac_impl hp ht hf hm A z

theorem price_fac_le
    {A : Factor P K Λ} {z : Λ → K} {g : E → ℝ} (hg : Integrable g (nu t))
    (V : List (E → ℝ)) (hv : ∀ v ∈ V, Avail p t f A z v)
    (hr : ∀ᵐ q ∂nu t, 0 ≤ g q ∧ ∃ v ∈ V, M.profile q - g q ≤ v q) :
    (A * M.fac t f z).price p ≤ A.price p + ↑(∫ q, g q ∂nu t) := by
  exact price_fac_le_impl hp ht hf hm hg V hv hr

end Mask
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
