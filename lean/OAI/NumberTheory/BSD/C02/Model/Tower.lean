module
public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.BSD.C02.Model.Prism

/-!
# Shared choices of the local models

We vary a discrete prism through the levels. Its step size μ tends to
zero and its Frobenius shift cutoff tends to infinity; as a result
the model can support arbitrary translations and bands without
developing coherence of an infinite prism. We use the same prism
for all colors and subfields.

* `SimPrism v`: one level (over a measured place v of K)
* `Cell n`: the frequency grid at level n
* `Tower v`: choice of shared prisms and rounded duration shifts
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open Filter NumberField RankCircuits
open scoped Topology

variable {K : NF}

/-- Extension on coefficients of R ⊗ O. -/
def RingPrism.coeffMap {p : Nat.Primes} (P : RingPrism p) {F K : NF}
    (f : F →ₐ[ℚ] K) : P.T F →+* P.T K :=
  Over.lift (Over.ofL K) ((Over.ofR P.R).comp (RingOfIntegers.mapRingHom f.toRingHom))

/-- Shared prism with branch packets on all subfields. -/
structure SimPrism (v : K.Pl) extends RingPrism v.1 where
  packet {F : NF} (leF : F ≤ K) : BranchPacket toRingPrism (v.restrict leF).2
  equivariance {F : NF} (leF : F ≤ K) (σ τ : F.Gal) (j) :
    toRingPrism.coeffMap τ.toAlgHom ((packet leF).β (j,σ)) =
      (packet leF).β (j,σ * τ⁻¹)
  cluster {F E : NF} (leFE : F ≤ E) (leE : E ≤ K) (j) (σ : F.Gal)
      (s : Finset E.Gal)
      (hs : ∀ τ : E.Gal, τ ∈ s ↔
        ∀ x, τ (NF.inclusion leFE x) = NF.inclusion leFE (σ x)) :
    toRingPrism.coeffMap (NF.inclusion leFE) ((packet (leFE.trans leE)).β (j,σ)) =
      ∏ τ ∈ s, (packet leE).β (j,τ)

/-- Frequency cells, on `[1,p)`. -/
abbrev Cell (n : ℕ+) := Fin n.val

namespace Cell

variable (p : Nat.Primes) {n : ℕ+}

def left (c : Cell n) : ℝ := 1 + c.val * ((p.val : ℝ) - 1) / n

def right (c : Cell n) : ℝ := 1 + (c.val + 1 : ℝ) * ((p.val : ℝ) - 1) / n

/-- The weight of dr/r² on the cell. -/
def wt (c : Cell n) : ℝ := (c.left p)⁻¹ - (c.right p)⁻¹

end Cell

/-- Shared prism tower and duration rounding.
Depth d in lattice steps corresponds to the valuation parameter d • μ.
The slight undershoot in `d_short` allows us to impose crossings at
exact endpoints without additional continuity arguments.
-/
structure Tower (v : K.Pl) where
  sim : ℕ+ → SimPrism v
  tendsto_J : Tendsto (fun n => (sim n).J) divF atTop
  tendsto_μ : Tendsto (fun n => (sim n).μ) divF (𝓝 0)
  d (h : ℝ) (n : ℕ+) (c : Cell n) : ℕ
  d_nonpos (h) (hh : h ≤ 0) (n c) : d h n c = 0
  d_add (h k) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    ∀ᶠ n in divF, ∀ c, d (h+k) n c = d h n c + d k n c
  d_short (h) (hh : 0 < h) (C : ℝ) :
    ∀ᶠ n in divF, ∀ c, d h n c * (sim n).μ + C ≤ n * c.left v.1 * h
  d_approx (h) (hh : 0 ≤ h) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in divF, ∀ c, |d h n c * (sim n).μ - n * c.left v.1 * h| ≤ n * ε

namespace Tower

variable {v : K.Pl} (T : Tower v)

abbrev P (n : ℕ+) := (T.sim n).toRingPrism
abbrev R (n : ℕ+) := (T.P n).R
abbrev packet (n : ℕ+) {F : NF} (leF : F ≤ K) := (T.sim n).packet leF

@[simp] lemma d_zero (n c) : T.d 0 n c = 0 := T.d_nonpos _ le_rfl n c

lemma d_max_zero (h n c) : T.d (max h 0) n c = T.d h n c := by
  rcases le_total 0 h with e|e
  · rw [max_eq_left e]
  · rw [max_eq_right e, d_zero, T.d_nonpos _ e]

lemma d_mono {h k : ℝ} (e : h ≤ k) :
    ∀ᶠ n in divF, ∀ c, T.d h n c ≤ T.d k n c := by
  rcases le_total h 0 with a|a
  · exact .of_forall fun n c => by rw [T.d_nonpos _ a]; apply Nat.zero_le
  filter_upwards [T.d_add _ _ (sub_nonneg.mpr e) a] with n hdn c
  rw [sub_add_cancel] at hdn
  rw [hdn]
  exact Nat.le_add_left _ _

end Tower
end OAI.NumberTheory.BSD.C02
